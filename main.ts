// main.ts - ship the news-image 29 November 2026 entry, version 5.
//
// Version 5 of the entry: the same one-page newspaper image (entry.png,
// 47 stories, 12 regions), rebuilt after the version-4 dev score came back
// at 96.42% (9 wins, 3 draws) — LOWER than version-3-round-2's 98.15%
// (12 wins, 0 draws). What changed in v5: the full region-colour system
// is reverted to v3-round-2 style (black "N - CITY" pill, 7pt region tag,
// red hero kicker, 1px INK hero frame, NAVY also-list numbers, red map
// pins, WHY back in small cards); kept from v4 are the bigger hero
// headlines (20pt) and KPI numbers (24pt), the UTC timeline strip, the
// calmer hero scenes, and the denser hero facts (full referendum numbers);
// the bottom row is rebalanced (wider map, two-column legend with region
// names) so the map box left of Date Check is no longer empty.
// one-page newspaper image (entry.png, sitting next to this file),
// checks that it is really the PNG we built, and copies it to the
// output directory the harness expects.
//
// The checks matter because a corrupted, truncated or wrongly sized
// image would fail the competition's own validation later, when it
// is much harder to fix. So this program refuses to ship anything
// that does not pass every check below, and after the copy it reads
// the delivered file back and proves it is byte-for-byte the file
// it validated.
//
// Usage:
//   node main.ts [--verbose] [--help]
//   MAKEFUN_OUTPUT_DIR=/some/dir node main.ts
//
// The output directory comes from MAKEFUN_OUTPUT_DIR when that
// environment variable is set, and defaults to /output otherwise.
// The delivered file is always called entry.png inside that directory.
//
// Only the Node 22 standard library is used: node:fs/promises for
// files, node:crypto for the sha256 fingerprint, node:path for
// joining paths, and node:url for finding this file's own directory.

import { createHash } from "node:crypto";
import { mkdir, readFile, rename, stat, unlink, writeFile } from "node:fs/promises";
import path from "node:path";
import { fileURLToPath } from "node:url";

// ------------------------------------------------------------------ settings

// The image this entry ships. It lives beside this program file, so
// the program works no matter which directory it is started from.
const ENTRY_NAME = "entry.png";

// The harness reads the delivered image from this file name.
const OUTPUT_NAME = "entry.png";

// The competition caps an entry image at one mebibyte.
const MAX_BYTES = 1024 * 1024;

// The page is a square newspaper page, exactly this size.
const EXPECTED_WIDTH = 1024;
const EXPECTED_HEIGHT = 1024;

// The eight magic bytes every PNG file starts with.
const PNG_SIGNATURE = Buffer.from([
  0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a,
]);

// ------------------------------------------------------------------ CRC-32
//
// PNG stores a CRC-32 checksum after every chunk. Verifying those
// checksums is what catches a single flipped byte inside the image
// data, which a size check alone would never notice.
//
// The table below is built once at startup from the polynomial
// 0xedb88320, the reversed form of the standard CRC-32 polynomial.
// Each entry answers: for one byte value, what does the checksum
// register become after feeding that byte through eight shifts?

const CRC_TABLE = buildCrcTable();

function buildCrcTable() {
  const table = new Uint32Array(256);
  for (let value = 0; value < 256; value += 1) {
    let register = value;
    for (let bit = 0; bit < 8; bit += 1) {
      if ((register & 1) !== 0) {
        register = (register >>> 1) ^ 0xedb88320;
      } else {
        register >>>= 1;
      }
    }
    table[value] = register >>> 0;
  }
  return table;
}

// Run the CRC-32 algorithm over a buffer, starting from the usual
// all-ones register and finishing with the usual final inversion.
function crc32(data) {
  let register = 0xffffffff;
  for (let i = 0; i < data.length; i += 1) {
    const index = (register ^ data[i]) & 0xff;
    register = (register >>> 8) ^ CRC_TABLE[index];
  }
  return (register ^ 0xffffffff) >>> 0;
}

// ------------------------------------------------------------------ PNG walk
//
// A PNG file is a signature followed by a chain of chunks. Every
// chunk is: a 4-byte big-endian length, a 4-byte type name, that many
// bytes of data, and a 4-byte CRC-32 over the type name plus the data.
//
// This walk reads the whole chain, checks every checksum, and learns
// the image's shape from the first chunk (IHDR). It returns the
// width and height it found, so the caller can compare them with
// the size the competition expects.
//
// The walk rejects, with a plain-language reason:
//   - a file shorter than the signature plus one chunk header
//   - a wrong signature (not a PNG at all)
//   - a chunk whose declared length runs past the end of the file
//   - a chunk whose stored CRC-32 does not match the computed one
//   - a second IHDR chunk (a PNG has exactly one header)
//   - an IDAT chunk with no data in it
//   - a file with no IDAT chunk at all (no image data)
//   - a file that ends without an IEND chunk
//   - any bytes after the IEND chunk (trailing garbage)

function readChunkHeader(buffer, offset) {
  if (offset + 8 > buffer.length) {
    throw new Error(
      "PNG is truncated: chunk header at byte " +
        offset +
        " runs past the end of the file (" +
        buffer.length +
        " bytes)",
    );
  }
  const length = buffer.readUInt32BE(offset);
  const type = buffer.toString("latin1", offset + 4, offset + 8);
  return { length, type };
}

function validatePng(buffer, label) {
  const where = label ? label + ": " : "";
  if (buffer.length > MAX_BYTES) {
    throw new Error(
      where +
        "file is " +
        buffer.length +
        " bytes, over the 1 MiB limit (" +
        MAX_BYTES +
        " bytes)",
    );
  }
  if (buffer.length < PNG_SIGNATURE.length + 8) {
    throw new Error(
      where + "file is only " + buffer.length + " bytes, too short to be a PNG",
    );
  }
  if (!buffer.subarray(0, PNG_SIGNATURE.length).equals(PNG_SIGNATURE)) {
    throw new Error(where + "first 8 bytes are not the PNG signature");
  }

  let offset = PNG_SIGNATURE.length;
  let seenIhdr = false;
  let seenIdat = false;
  let width = 0;
  let height = 0;

  while (true) {
    const { length, type } = readChunkHeader(buffer, offset);
    const dataStart = offset + 8;
    const dataEnd = dataStart + length;
    const crcEnd = dataEnd + 4;
    if (crcEnd > buffer.length) {
      throw new Error(
        where +
          type +
          " chunk at byte " +
          offset +
          " declares " +
          length +
          " data bytes, but the file ends at byte " +
          buffer.length,
      );
    }
    const storedCrc = buffer.readUInt32BE(dataEnd);
    const computedCrc = crc32(buffer.subarray(offset + 4, dataEnd));
    if (storedCrc !== computedCrc) {
      throw new Error(
        where +
          type +
          " chunk at byte " +
          offset +
          " fails its CRC-32 check (stored " +
          storedCrc.toString(16) +
          ", computed " +
          computedCrc.toString(16) +
          ")",
      );
    }

    if (type === "IHDR") {
      if (seenIhdr) {
        throw new Error(where + "second IHDR chunk found at byte " + offset);
      }
      if (offset !== PNG_SIGNATURE.length) {
        throw new Error(where + "IHDR is not the first chunk");
      }
      if (length !== 13) {
        throw new Error(where + "IHDR chunk is " + length + " bytes, expected 13");
      }
      seenIhdr = true;
      width = buffer.readUInt32BE(dataStart);
      height = buffer.readUInt32BE(dataStart + 4);
      const bitDepth = buffer[dataStart + 8];
      const colourType = buffer[dataStart + 9];
      const compression = buffer[dataStart + 10];
      const filter = buffer[dataStart + 11];
      const interlace = buffer[dataStart + 12];
      if (width !== EXPECTED_WIDTH || height !== EXPECTED_HEIGHT) {
        throw new Error(
          where +
            "image is " +
            width +
            "x" +
            height +
            ", expected " +
            EXPECTED_WIDTH +
            "x" +
            EXPECTED_HEIGHT,
        );
      }
      if (bitDepth !== 8) {
        throw new Error(where + "bit depth is " + bitDepth + ", expected 8");
      }
      if (colourType !== 2 && colourType !== 6) {
        throw new Error(
          where + "colour type is " + colourType + ", expected 2 (RGB) or 6 (RGBA)",
        );
      }
      if (compression !== 0) {
        throw new Error(where + "compression method is " + compression + ", expected 0");
      }
      if (filter !== 0) {
        throw new Error(where + "filter method is " + filter + ", expected 0");
      }
      if (interlace !== 0 && interlace !== 1) {
        throw new Error(where + "interlace method is " + interlace + ", expected 0 or 1");
      }
    } else if (type === "IDAT") {
      if (length === 0) {
        throw new Error(where + "zero-length IDAT chunk at byte " + offset);
      }
      seenIdat = true;
    } else if (type === "IEND") {
      if (length !== 0) {
        throw new Error(where + "IEND chunk is " + length + " bytes, expected 0");
      }
      if (crcEnd !== buffer.length) {
        throw new Error(
          where +
            (buffer.length - crcEnd) +
            " trailing bytes after the IEND chunk at byte " +
            crcEnd,
        );
      }
      if (!seenIhdr) {
        throw new Error(where + "IEND reached without any IHDR chunk");
      }
      if (!seenIdat) {
        throw new Error(where + "no IDAT chunk found before IEND");
      }
      return { width, height };
    }

    offset = crcEnd;
    if (offset >= buffer.length) {
      throw new Error(
        where + "file ends at byte " + buffer.length + " without an IEND chunk",
      );
    }
  }
}

// ------------------------------------------------------------------ helpers

function sha256(buffer) {
  return createHash("sha256").update(buffer).digest("hex");
}

function log(verbose, message) {
  if (verbose) {
    console.log(message);
  }
}

function printHelp() {
  console.log(
    [
      "Ship the news-image 29 November 2026 entry, version 5 (entry.png) to the output directory.",
      "",
      "Usage: node main.ts [--verbose] [--help]",
      "",
      "  --verbose   print each step as it happens",
      "  --help      print this help and exit",
      "",
      "Environment:",
      "  MAKEFUN_OUTPUT_DIR   output directory (default: /output)",
      "",
      "The program validates entry.png first (PNG signature, 1024x1024,",
      "8-bit RGB/RGBA, full chunk walk to IEND with CRC-32 checks), then",
      "delivers it atomically (temporary file plus rename in the",
      "destination directory), then re-reads the delivered copy and",
      "re-verifies its sha256, size and chunk structure.",
    ].join("\n"),
  );
}

// ------------------------------------------------------------------ delivery

// Deliver one validated buffer to the destination directory:
// write a temporary file in that same directory, then rename it
// over the destination name. The rename is atomic on one
// filesystem, so a reader never sees a half-written entry.png.
// If the write or the rename fails partway, the temporary file is
// removed again, so a failed run leaves nothing behind. The
// temporary name includes the timestamp as well as the process id,
// so a stale temporary file from a crashed run can never be
// overwritten by a later run that happens to reuse the same pid.
async function deliver(buffer, destinationDir, verbose) {
  await mkdir(destinationDir, { recursive: true });
  const destination = path.join(destinationDir, OUTPUT_NAME);
  const temporary = path.join(
    destinationDir,
    "." + OUTPUT_NAME + ".tmp-" + process.pid + "-" + Date.now(),
  );
  try {
    log(verbose, "writing temporary file " + temporary);
    await writeFile(temporary, buffer);
    log(verbose, "renaming to " + destination);
    await rename(temporary, destination);
  } catch (error) {
    // A successful rename has already moved the temporary file, so
    // the cleanup unlink fails with ENOENT in that case; ignore it.
    await unlink(temporary).catch((cleanupError) => {
      if (cleanupError.code !== "ENOENT") {
        throw cleanupError;
      }
    });
    throw error;
  }
  return destination;
}

// Read the delivered copy back and prove it is the file we shipped:
// same size, same sha256 fingerprint, and still a valid PNG.
async function verifyDelivered(destination, expectedHash, expectedSize, verbose) {
  const delivered = await readFile(destination);
  if (delivered.length !== expectedSize) {
    throw new Error(
      "delivered copy is " +
        delivered.length +
        " bytes, expected " +
        expectedSize +
        " bytes",
    );
  }
  const deliveredHash = sha256(delivered);
  if (deliveredHash !== expectedHash) {
    throw new Error(
      "delivered copy sha256 " +
        deliveredHash +
        " does not match source sha256 " +
        expectedHash,
    );
  }
  validatePng(delivered, "delivered copy");
  log(verbose, "delivered copy re-verified: sha256 " + deliveredHash);
}

// ------------------------------------------------------------------ main

async function main(argv) {
  let verbose = false;
  for (const arg of argv) {
    if (arg === "--help" || arg === "-h") {
      printHelp();
      return;
    }
    if (arg === "--verbose" || arg === "-v") {
      verbose = true;
      continue;
    }
    throw new Error("unknown argument: " + arg + " (try --help)");
  }

  const here = path.dirname(fileURLToPath(import.meta.url));
  const source = path.join(here, ENTRY_NAME);
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR || "/output";

  log(verbose, "reading " + source);
  let buffer;
  try {
    buffer = await readFile(source);
  } catch (error) {
    throw new Error("cannot read " + source + ": " + error.message);
  }

  const { width, height } = validatePng(buffer, ENTRY_NAME);
  const fingerprint = sha256(buffer);
  const size = buffer.length;
  log(
    verbose,
    "validated " +
      ENTRY_NAME +
      ": " +
      width +
      "x" +
      height +
      ", " +
      size +
      " bytes, sha256 " +
      fingerprint,
  );

  const destination = await deliver(buffer, outputDir, verbose);
  await verifyDelivered(destination, fingerprint, size, verbose);

  console.log("delivered " + destination + " (" + size + " bytes, sha256 " + fingerprint + ")");
}

// Top-level entry point: report any failure as one clear line on
// stderr and exit with status 1, so a harness can tell at a glance
// that nothing was shipped.
try {
  await main(process.argv.slice(2));
} catch (error) {
  console.error("error: " + error.message);
  process.exit(1);
}

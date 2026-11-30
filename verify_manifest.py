"""Verify the SHA-256 digests for all listed research files."""

from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def main():
    files = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        expected, path = line.split("  ", 1)
        local = ROOT / path
        if path in files or not local.resolve().is_relative_to(ROOT):
            raise SystemExit(f"Invalid manifest entry: {path}")
        if sha256(local.read_bytes()).hexdigest() != expected:
            raise SystemExit(f"SHA-256 mismatch: {path}")
        files.add(path)
    if not files:
        raise SystemExit("Empty manifest")
    print(f"SHA-256 verified for {len(files)} files")


if __name__ == "__main__":
    main()

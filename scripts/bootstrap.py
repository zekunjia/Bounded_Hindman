#!/usr/bin/env python3

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
import urllib.request


ROOT = Path(__file__).resolve().parent.parent
PACKAGES = ROOT / ".lake" / "packages"
SPEC = json.loads((ROOT / "dependencies" / "source-closure.json").read_text())


def run(args: list[str], *, cwd: Path = ROOT, env=None) -> str:
    print("+ " + " ".join(args), flush=True)
    result = subprocess.run(args, cwd=cwd, env=env, check=True)
    return "" if result.stdout is None else result.stdout


def captured(args: list[str], *, cwd: Path = ROOT, env=None) -> str:
    return subprocess.check_output(args, cwd=cwd, env=env, text=True).strip()


def checkout(name: str, url: str, revision: str) -> None:
    target = PACKAGES / name
    if not target.exists():
        target.mkdir(parents=True)
        run(["git", "init", "--quiet", str(target)])
        run(["git", "remote", "add", "origin", url], cwd=target)
        run(["git", "fetch", "--depth", "1", "origin", revision], cwd=target)
        run(["git", "checkout", "--quiet", "--detach", "FETCH_HEAD"], cwd=target)
    actual = captured(["git", "rev-parse", "HEAD"], cwd=target)
    if actual != revision:
        raise RuntimeError(f"{name}: expected {revision}, found {actual}; "
                           "use a fresh checkout or fix this dependency explicitly")


def download_source(row: dict) -> None:
    package = row["package"]
    rel = row["path"]
    destination = "lakefile.upstream.toml" if rel == "lakefile.toml" else row.get("installed_path", rel)
    target = PACKAGES / package / destination
    expected = row["sha256"]
    if target.exists() and hashlib.sha256(target.read_bytes()).hexdigest() == expected:
        return
    pin = SPEC["packages"][row.get("source_package", package)]
    url = f"https://raw.githubusercontent.com/{pin['repository']}/{pin['revision']}/{rel}"
    for attempt in range(4):
        try:
            data = urllib.request.urlopen(url, timeout=60).read()
            if hashlib.sha256(data).hexdigest() != expected:
                raise RuntimeError(f"Source checksum mismatch: {url}")
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
            return
        except Exception:
            if attempt == 3:
                raise
            time.sleep(attempt + 1)


def main() -> None:
    parser = argparse.ArgumentParser(description="Install and verify the pinned Lean dependencies.")
    parser.add_argument("--lean-bin", type=Path,
                        help="directory containing the Lean 4.36.0 lean and lake executables")
    parser.add_argument("--skip-cache", action="store_true",
                        help="build Mathlib dependencies from source instead of its official cache")
    parser.add_argument("--sources-only", action="store_true",
                        help="fetch and verify sources without downloading cache or compiling")
    args = parser.parse_args()
    env = os.environ.copy()
    if args.lean_bin:
        env["PATH"] = str(args.lean_bin.resolve()) + os.pathsep + env.get("PATH", "")
    lean = shutil.which("lean", path=env.get("PATH"))
    lake = shutil.which("lake", path=env.get("PATH"))
    if not lean or not lake:
        raise RuntimeError("Lean and Lake 4.36.0 are required; see BUILD.md")
    version = captured([lean, "--version"], env=env)
    if "version 4.36.0" not in version:
        raise RuntimeError(f"Expected Lean 4.36.0; found {version}")
    print(version, flush=True)
    PACKAGES.mkdir(parents=True, exist_ok=True)
    mathlib = SPEC["packages"]["mathlib"]
    checkout("mathlib", "https://github.com/" + mathlib["repository"], mathlib["revision"])
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    for package in manifest["packages"]:
        if package["type"] == "git":
            checkout(package["name"], package["url"], package["rev"])
    with ThreadPoolExecutor(max_workers=8) as pool:
        list(pool.map(download_source, SPEC["sources"]))
    for package in ("PaperLib", "TauCeti"):
        shutil.copyfile(ROOT / "scripts" / "configs" / f"{package}.lakefile.toml",
                        PACKAGES / package / "lakefile.toml")
    package_link = PACKAGES / "mathlib" / ".lake" / "packages"
    package_link.parent.mkdir(parents=True, exist_ok=True)
    if not package_link.exists():
        package_link.symlink_to(PACKAGES, target_is_directory=True)
    elif package_link.resolve() != PACKAGES.resolve():
        raise RuntimeError(f"Unexpected Mathlib dependency directory: {package_link}")
    print(f"Verified {len(SPEC['sources'])} pinned PaperLib/TauCeti source files.", flush=True)
    if args.sources_only:
        return
    if not args.skip_cache:
        run([lake, "exe", "cache", "get", *SPEC["mathlib_roots"]],
            cwd=PACKAGES / "mathlib", env=env)
    run([lake, "build", *SPEC["roots"]], env=env)
    print("Dependencies ready. Run `lake build`.", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError, subprocess.CalledProcessError) as error:
        print(f"bootstrap: {error}", file=sys.stderr)
        raise SystemExit(1)

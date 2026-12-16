"""Verify the external proof-source bytes against the reviewed immutable revision."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    args = parser.parse_args()
    pins = json.loads(Path(__file__).with_name("upstream.json").read_bytes())
    for name, expected in pins["sha256"].items():
        assert sha256((args.checkout / name).read_bytes()).hexdigest() == expected, name
    print(f'{len(pins["sha256"])} Chang proof files match {pins["commit"]}')

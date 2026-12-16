"""Run the finite checks accompanying the comparison with Loader's number."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import accumulator_check
import translation_check

if __name__ == '__main__':
    accumulator_check.main()
    translation_check.main()

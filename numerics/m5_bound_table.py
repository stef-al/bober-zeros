"""Print the reciprocal-zero bound table from Step 5 of PROOF.md."""
from m3_checks import A, check_blaschke, check_sequences


if __name__ == "__main__":
    print(f"A = {A:.4f}")
    check_blaschke(check_sequences())

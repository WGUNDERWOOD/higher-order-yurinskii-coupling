all: lean axioms

lean:
    lake build --wfail

axioms:
    lake env lean Axioms.lean

cache:
    lake exe cache get

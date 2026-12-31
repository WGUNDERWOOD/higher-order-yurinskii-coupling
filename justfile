default: lean

lean:
    lake build

cache:
    lake exe cache get

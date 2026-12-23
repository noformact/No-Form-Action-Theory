import NFAT

open NFAT.Groups NFAT.ThueMorse NFAT.IsolationLogic NFAT.GeneticCode

def main : IO Unit := do
  IO.println "[OK] NFAT Layer-1 Lean 4 formalization compiled cleanly."
  IO.println s!"  - Thue-Morse tm[0..7] = {[tm 0, tm 1, tm 2, tm 3, tm 4, tm 5, tm 6, tm 7]}"
  IO.println s!"  - Isolation Logic: unify(T, F) = {repr (unify .T .F)}, pi(Ind) = {repr (pi .Ind)}"
  IO.println s!"  - Genetic Code (n=3): dimBulk 3 = {dimBulk 3}, mult1 = {mult1A4 3}, mult3 = {mult3A4 3}"
  IO.println "  - Verified modules: NFAT.Groups, NFAT.ThueMorse, NFAT.IsolationLogic, NFAT.GeneticCode"
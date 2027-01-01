module

public import SymPlGH.Hardness.Sorted.CyclesAugMain
public import SymPlGH.Hardness.Sorted.CyclesExtractMain

/-!
# The factorization of plane networks and the matchgate extraction

See Theorem 27.6 and Lemma 27.12. Every plane network
whose constraint functions are the Walsh transforms of normalized members
of a class with cut binaries has a factorization (`planeFactorization`,
from `Cycles.nonempty_factorization`); hence the one-bit signatures of the
normalized members are matchgates (`matchgateExtraction`).
-/

@[expose] public section

namespace SymPlGH.Hardness.Sorted.Cycles.Extract

/-- **Factorization of plane networks over a class with cut binaries**
(Theorem 27.6). -/
theorem planeFactorization : PlaneFactorization :=
  fun _ K hcut he _ _ _ _ _ _ _ N P A hQ hA => nonempty_factorization (K := K) hcut he N P A hQ hA

/-- **(Lemma 27.12)**: the one-bit signatures of the normalized members of a
class with base access to a non-hard host and with cut binaries are
matchgates. -/
theorem matchgateExtraction : MatchgateExtraction :=
  matchgateExtraction_of_planeFactorization planeFactorization

end SymPlGH.Hardness.Sorted.Cycles.Extract

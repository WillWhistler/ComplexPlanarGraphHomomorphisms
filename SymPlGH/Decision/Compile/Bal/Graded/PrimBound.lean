module

public import SymPlGH.Decision.Compile.Bal.Graded.OddInst
public import SymPlGH.Decision.Branch.PrimBounded
public import SymPlGH.Decision.Branch.PrimFullComplete
public import SymPlGH.Decision.Bounded.NormPrimrec

/-!
# The certificate of Lemma 45.1 of a certificate of the sorted odd branch

Lemma 45.1 (in the sorted case the primary checks come first), with the bound of Theorem
45.2. The size of a value of a code type
is primitive recursive (`tyNorm_primrec`), so the largest size of the computed candidates of Lemma 45.1,
`primSize c`, is computable, and every candidate has size at most `primSize c` (`le_primSize`). This bounds the
certificate of Lemma 45.1 of a certificate of the sorted odd branch, a candidate passing the full check
(`oddGSpec_completeB_of_supply`).
-/

@[expose] public section

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Branch SymPlGH.Decision.Bounded SymPlGH.Decision.Run SymPlGH.Algorithm.Language
open SymPlGH.Assembly

/-- **The largest size of the candidates of Lemma 45.1.** -/
def primSize (c : SheetCode) : ℕ :=
  ((primCands c).map (tyNorm SymPlGH.Decision.Even.primCertT)).foldr max 0

/-- The function `primSize` is computable. -/
theorem primSize_computable : Computable primSize := by
  have hp : Primrec fun n : ℕ =>
      ((tyEnum Prog.certT n).map (tyNorm SymPlGH.Decision.Even.primCertT)).foldr max 0 :=
    Primrec.list_foldr (Primrec.list_map (tyEnum_primrec Prog.certT) ((tyNorm_primrec _).comp Primrec.snd).to₂)
      (Primrec.const 0) (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact (hp.to_comp.comp primBound_computable).of_eq fun _ => rfl

/-- Every candidate certificate of Lemma 45.1 at a code has norm at most `primSize c`. -/
theorem le_primSize {c : SheetCode} {w : PrimCert} (hw : w ∈ primCands c) :
    tyNorm SymPlGH.Decision.Even.primCertT w ≤ primSize c :=
  le_foldr_max (List.mem_map.2 ⟨w, hw, rfl⟩)

end SymPlGH.Decision.Compile.Bal.Graded

module

public import SymPlGH.Evaluation.Odd.Record.Obligations
public import SymPlGH.Evaluation.Odd.Record.LegRoot

/-!
# The numerical obligation from the family of the record datum

Lemma 15.19, Section 12, Lemma 13.27 and Theorem 13.30.

Code legs of the record datum give blocks of labels for the kinds of the record terms
(`RecordCodeLegs.legKinds`): a kind is read on the blocks of legs of its labels
(`kindWidth`, `kindBlocks`), and a code tuple where a record is nonzero is the code tuple of
labels, whose codes are blocks (`termBlocks_isSome`). The block record of every record lies in the
scaled family of planar maps with free code legs (`record_mem_planarFamily`), so the numerical
obligation of Lemma 15.19 holds as soon as this family has finitely many rays at `q · q`
(`OddRecordInputs.numerical_of_planarFamily`), for both parities.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q d : ℕ}

namespace RecordCodeLegs

variable (CL : RecordCodeLegs R laws q) (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

include hr in
/-- At a code tuple where the record of a closed expression is nonzero, every code is a block of
legs of the kind of its position. -/
theorem kindBlocks_support (e : Expr R.signature [] []) (z : Fin (Expr.arity e) → Fin d)
    (hz : Expr.tupleRecord code (R.recordOf laws e) z ≠ 0) (j : Fin (Expr.arity e)) :
    ∃ b, CL.kindBlocks code (Expr.kindAt e j) (z j) = some b := by
  classical
  rw [Expr.tupleRecord_eq_sum code hr] at hz
  obtain ⟨ℓ, hℓ, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  have hzℓ : Expr.codeTuple code hr e ℓ = z := (Finset.mem_filter.mp hℓ).2
  subst hzℓ
  exact Option.isSome_iff_exists.mp (CL.termBlocks_isSome code hr e ℓ j)

/-- **Blocks of labels of a record datum from its code legs.** -/
def legKinds (hq : 0 < q) : RecordLegKinds R laws code where
  q := q
  hq := hq
  width := CL.kindWidth
  decode := CL.kindBlocks code
  decode_injective κ := CL.atomBlock_injective code (Expr.kindShape κ)
  support e z hz j := CL.kindBlocks_support code hr e z hz j

end RecordCodeLegs

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Paper.Section44PresentationThinning
public import SymPlGH.Decision.Compile.Bal.CornerShape
public import SymPlGH.Decision.Loops.Cut.GradingDims
public import SymPlGH.Decision.Spaces.Graded.Realization

/-!
# (VB2) at the balanced dimension (Section 41.4; Theorem 44.4)

Rule (VB2) bounds the terms of a presentation of a wire `X` by `(dim X)²`, with `dim X` the dimension of the
realized wire, the balanced dimension `M`; the listed size of a shape, the product of the recorded dimensions of its
letters, is at least `M`. Every presented object of a realized category has a presentation with at most `M²` terms,
each an old term (`exists_pres_terms_le_bdim`): thin it to at most `dim End X ≤ M²` terms
(`exists_thin_pres`, `finrank_hom_le`). At `M = 0` that presentation has no terms. For the realization of the graded
data, this holds at the conjugates `F_s(1)`, `F_s(A)` (Condition (PC6)), at the objects `B_r` and at the objects
`A_Z` (`GradedRealization.vb2_balanced`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.PrintedRows

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (Gb : BimFunctor d F)
  {τ : Type} {L : τ → C} {T : WordCat L d}

/-- The presentation of a presented object. -/
def PObj.toPres (P : PObj T) : Pres T P.X :=
  ⟨P.ι, P.P, P.j, P.w, P.w_pos, P.iso, P.proj⟩

/-- **(VB2) at the balanced dimension**: a presented object `X` of a realized category has a presentation with at
most `M²` terms, `M` the dimension of the realized `X`, and at most as many as the given one, each on a word of the
given one. -/
theorem exists_pres_terms_le_bdim (P : PObj T) :
    ∃ q : Pres T P.X, Fintype.card q.ι ≤ Fintype.card (Gb.obj P.X).bim.ι ^ 2 ∧
      Fintype.card q.ι ≤ Fintype.card P.ι ∧ ∀ i', ∃ i, q.P i' = P.P i := by
  have := SymPlGH.Decision.Loops.Cut.finiteDimensional_hom_of_bim Gb P.X P.X
  obtain ⟨q, hq1, hq2, hqP⟩ := exists_thin_pres (PObj.toPres P)
  refine ⟨q, hq2.trans ?_, hq1, hqP⟩
  rw [sq]
  exact SymPlGH.Decision.Compile.Bal.finrank_hom_le Gb P.X P.X

/-- At balanced dimension zero the presentation has no terms. -/
theorem exists_pres_empty_of_bdim (P : PObj T) (h : Fintype.card (Gb.obj P.X).bim.ι = 0) :
    ∃ q : Pres T P.X, IsEmpty q.ι ∧ ∀ i', ∃ i, q.P i' = P.P i := by
  obtain ⟨q, hq, -, hqP⟩ := exists_pres_terms_le_bdim Gb P
  rw [h] at hq
  exact ⟨q, Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (by simpa using hq)), hqP⟩

variable {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-- **(VB2) on the presented objects of a realization of the graded data, at the balanced dimension**: the
conjugates `F_s(1)` and `F_s(A)` (Condition (PC6)), the objects `B_r` and the objects `A_Z` each have a presentation
with at most `M²` terms, `M` the dimension of the realized object, each on a word of the listed presentation. -/
theorem GradedRealization.vb2_balanced {fac : List ℕ} {N W Wo E Dm : ℕ}
    (GR : GradedRealization d R D G Gb fac N W Wo E Dm) :
    (∀ a, ∃ q : Pres (genWordCat d G) (GR.gc.ltr a).W.unit.obj.X,
        Fintype.card q.ι ≤ bdim d Gb (GR.gc.ltr a).W.unit.obj.X ^ 2 ∧
        ∀ i', ∃ i, q.P i' = (GR.gc.ltr a).W.unit.obj.P i) ∧
      (∀ a l, ∃ q : Pres (genWordCat d G) ((GR.gc.ltr a).W.letter l).obj.X,
        Fintype.card q.ι ≤ bdim d Gb ((GR.gc.ltr a).W.letter l).obj.X ^ 2 ∧
        ∀ i', ∃ i, q.P i' = ((GR.gc.ltr a).W.letter l).obj.P i) ∧
      (∀ r h, ∃ q : Pres (genWordCat d G) (GR.gc.Rs.B r h).X,
        Fintype.card q.ι ≤ bdim d Gb (GR.gc.Rs.B r h).X ^ 2 ∧ ∀ i', ∃ i, q.P i' = (GR.gc.Rs.B r h).P i) ∧
      (∀ z, ∃ q : Pres (genWordCat d G) (GR.inp.A z).X,
        Fintype.card q.ι ≤ bdim d Gb (GR.inp.A z).X ^ 2 ∧ ∀ i', ∃ i, q.P i' = (GR.inp.A z).P i) := by
  refine ⟨fun a => ?_, fun a l => ?_, fun r h => ?_, fun z => ?_⟩ <;>
  · obtain ⟨q, h1, -, h3⟩ := exists_pres_terms_le_bdim Gb _
    exact ⟨q, h1, h3⟩

end SymPlGH.Paper.PrintedRows

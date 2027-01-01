module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreProbeSlice
public import SymPlGH.Evaluation.Odd.Record.Row.RowLineBank
public import SymPlGH.Evaluation.Odd.Record.RootColumn
public import SymPlGH.Evaluation.Odd.Record.UnitComponents

/-!
# The column of the doubled test determines the zero rows and the left blocks

Section 14 (the test `M_λ = t_λ* S_λ t_λ`: on nonzero rows positive exactly for parallel rows
of one summand), Lemma 14.37.

At a node `e` of top label `τ`, an output selected word `sv` of lines and an output column `c`, write `D_1 r_c` for the
column of the doubled test at the twist `1` at the first matrix unit of `c`.

* `MultLines.prowAt_eq_zero_of_col`: **a zero column makes the probe row zero at every twist**
  (`x x̄ = n⁻¹ Φ(D_1 r_c)`).
* `MultLines.leftOf_eq_of_col_smul`: **parallel nonzero columns of two readings of one top label have the same left
  block at the column**: `D_1 r_c` is fixed by the left multiplication by the block unit of its left block moved by
  `α_τ⁻¹`, and the moved block units of distinct blocks multiply to zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace MultLines

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **A zero column of the doubled test makes the probe row zero** (Section 14 and Lemma 14.37): at every twist, the
doubled
readings of the probe row are those of the column. -/
theorem prowAt_eq_zero_of_col {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v)
    (hv : ∀ s ∈ sv, M.isLine s.1) (c b' : Fin M.blocks) (hb : M.leftOf sv c = some b')
    (hcol : R.doubledTest laws e ℓ 1 sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
        (M.corner c) = 0) :
    M.prowAt u (ML.prow e ℓ h sv ev c) = 0 := by
  have h0 : R.doubledTest laws e ℓ 1 sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
      (M.corner c) = (0 : L.K) • (R.doubledTest laws e ℓ 1 sv *
        passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c)) := by
    rw [hcol, smul_zero]
  funext i
  have e1 := ML.prowAt_doubled e ℓ h sv ev hv c b' hb i i
  rw [M.doubledRead_smul_of_col hsize e ℓ ℓ (R.topLabel e ℓ) h sv sv c b' 0 h0 i i, zero_mul, mul_zero] at e1
  rcases mul_eq_zero.mp e1 with h1 | h1
  · exact h1
  · exact R.conj.injective (h1.trans (map_zero R.conj).symm)

/-- **A nonzero coordinate of a probe row sits at the left block of the line at the column.** -/
theorem leftOf_of_prowAt_ne_zero {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v) (c : Fin M.blocks)
    (i : M.BasisIdx u × M.UnitIdx × M.UnitIdx) (hi : M.prowAt u (ML.prow e ℓ h sv ev c) i ≠ 0) :
    M.leftOf sv c = some i.2.1.1 := by
  obtain ⟨-, hq, hb⟩ := ML.prow_ne_zero e ℓ h sv ev c ⟨u, i.1⟩ i.2.1 i.2.2 hi
  rw [← hq]
  exact hb

/-- A nonzero probe row has a nonzero coordinate. -/
theorem exists_prowAt_ne_zero {u : List (Fin R.letters)} {x : M.PRow} (hx : M.prowAt u x ≠ 0) :
    ∃ i, M.prowAt u x i ≠ 0 := by
  by_contra hc
  exact hx (funext fun i => not_not.mp fun hi => hc ⟨i, hi⟩)

include ML in
/-- **Without a line of the selected word at the column, the right action of the column kills the selection.** -/
theorem corner_sel_eq_zero (sv : SelWord R) (hv : ∀ s ∈ sv, M.isLine s.1) (c : Fin M.blocks)
    (hb : M.leftOf sv c = none) (w : R.Reg × WordIdx R.letterDim sv.letters → L.K) :
    passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) sv.letters) (M.corner c) *ᵥ
      (selProj R laws sv *ᵥ w) = 0 := by
  have hL : ∀ (b c' : Fin M.blocks) (ι : M.MIdx sv b c') (j : Fin (M.size b)) (k : Fin (M.size c')),
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) sv.letters) (M.corner c) *ᵥ
        M.mline hsize sv b c' ι j k = 0 := by
    intro b c' ι j k
    rw [ML.line_right sv b c' ι j k c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩]
    split_ifs with h1 h2
    · subst h1
      exact absurd ((M.leftOf_eq_some_iff sv b _).mpr ⟨ι, M.leftIdx_of_isLine sv hv b _ ι⟩) (by rw [hb]; simp)
    · simp
    · simp
  rw [ML.sel_expand sv w]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hL, smul_zero, Finset.sum_const_zero]

include ML in
/-- **Without a line of the selected word at the column, the column of the doubled test is zero.** -/
theorem col_eq_zero_of_leftOf_none {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (sv : SelWord R) (ev : sv.letters = v) (hv : ∀ s ∈ sv, M.isLine s.1)
    (c : Fin M.blocks) (hb : M.leftOf sv c = none) :
    R.doubledTest laws e ℓ 1 sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
      (M.corner c) = 0 := by
  subst ev
  have h1 : R.slotAction 1 ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K) = 1 := by
    rw [laws.slotAction_one, Matrix.one_kronecker_one]
  unfold RecordDatum.doubledTest
  rw [h1, Matrix.mul_one, Matrix.mul_assoc, R.selNode_rightLin laws e ℓ sv (M.corner c)]
  have h0 : passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) sv.letters) (M.corner c) *
      (R.selAt laws sv.letters (R.posOf sv) * R.unitOf laws e ℓ) = 0 := by
    refine mat_ext_mulVec fun w => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← R.selProj_eq_selAt laws sv,
      ML.corner_sel_eq_zero sv hv c hb, Matrix.zero_mulVec]
  rw [h0, Matrix.mul_zero]

/-- **A probe row of a node is determined by its restriction to the input word**: two probe rows supported on one input
word are proportional exactly when their restrictions are. -/
theorem prow_eq_smul_of_prowAt {u : List (Fin R.letters)} {x x' : M.PRow}
    (hx : ∀ p o q, x p o q ≠ 0 → p.1 = u) (hx' : ∀ p o q, x' p o q ≠ 0 → p.1 = u) {μ : L.K}
    (h : M.prowAt u x = μ • M.prowAt u x') : x = μ • x' := by
  funext p o q
  obtain ⟨w, i⟩ := p
  by_cases hw : w = u
  · subst hw
    exact congrFun h (i, o, q)
  · have h1 : x ⟨w, i⟩ o q = 0 := by
      by_contra hne
      exact hw (hx _ _ _ hne)
    have h2 : x' ⟨w, i⟩ o q = 0 := by
      by_contra hne
      exact hw (hx' _ _ _ hne)
    simp [h1, h2]

/-- The probe rows of a node are supported on its input word. -/
theorem prow_support {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v) (c : Fin M.blocks) :
    ∀ p o q, ML.prow e ℓ h sv ev c p o q ≠ 0 → p.1 = u :=
  fun p o q hne => (ML.prow_ne_zero e ℓ h sv ev c p o q hne).1

/-- **Probe rows of a node are proportional exactly when their restrictions to the input word are.** -/
theorem prow_smul_iff_prowAt {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ ℓ' : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (sv sv' : SelWord R) (ev : sv.letters = v)
    (ev' : sv'.letters = v) (c : Fin M.blocks) (μ : L.K) :
    ML.prow e ℓ h sv ev c = μ • ML.prow e ℓ' h sv' ev' c ↔
      M.prowAt u (ML.prow e ℓ h sv ev c) = μ • M.prowAt u (ML.prow e ℓ' h sv' ev' c) := by
  constructor
  · intro hx
    rw [hx]
    rfl
  · exact prow_eq_smul_of_prowAt (ML.prow_support e ℓ h sv ev c) (ML.prow_support e ℓ' h sv' ev' c)

/-- **A probe row of a node is zero exactly when its restriction to the input word is.** -/
theorem prow_eq_zero_iff_prowAt {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v) (c : Fin M.blocks) :
    ML.prow e ℓ h sv ev c = 0 ↔ M.prowAt u (ML.prow e ℓ h sv ev c) = 0 := by
  have h0 := ML.prow_smul_iff_prowAt e ℓ ℓ h sv sv ev ev c 0
  simp only [zero_smul] at h0
  exact h0

include ML in
/-- **The column of the doubled test is nonzero exactly when the probe row is**, at every twist
(Lemma 12.7: `G(λ, λ) > 0`
exactly for a nonzero row): a zero row gives a zero column by the partial trace, a zero column a zero row by the doubled
readings, and without a line at the column both vanish. -/
theorem col_ne_zero_iff_prowAt {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v)
    (hv : ∀ s ∈ sv, M.isLine s.1) (c : Fin M.blocks) :
    R.doubledTest laws e ℓ 1 sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
        (M.corner c) ≠ 0 ↔
      M.prowAt u (ML.prow e ℓ h sv ev c) ≠ 0 := by
  constructor
  · intro hz h0
    rcases hb : M.leftOf sv c with _ | b
    · exact hz (ML.col_eq_zero_of_leftOf_none e ℓ sv ev hv c hb)
    · have h0' : M.prowAt u (ML.prow e ℓ h sv ev c) = (0 : L.K) • M.prowAt u (ML.prow e ℓ h sv ev c) := by
        rw [h0, smul_zero]
      apply hz
      rw [ML.col_smul_of_prow e ℓ ℓ rfl h sv sv ev ev hv hv c b hb hb 0 h0']
      simp
  · intro hx h0
    obtain ⟨i, hi⟩ := MultLines.exists_prowAt_ne_zero hx
    exact hx (ML.prowAt_eq_zero_of_col e ℓ h sv ev hv c _ (ML.leftOf_of_prowAt_ne_zero e ℓ h sv ev c i hi) h0)

end MultLines

end SymPlGH.Evaluation.Odd.Record

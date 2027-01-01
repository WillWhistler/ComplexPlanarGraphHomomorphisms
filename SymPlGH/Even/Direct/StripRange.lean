module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeRows

/-!
# The range condition of a gate at its far and dual letters

Lemma 14.32.

A probe row `G` on the basis of an opened word `v`, composed with the local matrix of a node `e : u → v`, is
`compP v (lmat e ℓ h) G`: at an input basis index `p` it is `∑_r G_r · coef_r (U_h b_p)`, with `U_h` the value at the
unit of `e` after the twist `h`. Let `E` be the sum of the readers of the selected words of `v` satisfying a predicate
`P` (`RecordDatum.selOn`). When the image of `e` covers the range of `E`, in the form `E (U Z) = E` for some map `Z`,
no nonzero row supported on the basis indices of those selected words is killed by the node
(`MultLines.compProgram_eq_zero_of_range`): for a target index `r₀`, the input `α_h⁻¹ Z b_(r₀)` has the coefficients of
`b_(r₀)` at the supported indices. No block condition is used.

For a gate of a letter the selected words are those with the far letter at the slot `sf` and the dual letter at the
slot `sd` (`EndSelP`, `MultLines.compP_eq_zero_of_endRange`): the form of Lemma 14.32 at one letter of a word
subdivision, the right block of the column being free.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordDatum

variable (R laws) in
open Classical in
/-- **The readers of the selected words of `v` satisfying `P`**, summed. -/
def selOn (v : List (Fin R.letters)) (P : SelOver R v → Prop) :
    Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim v) L.K :=
  ∑ s : SelOver R v, if P s then R.selAt laws v (R.posOf s.1) else 0

end RecordDatum

/-- **The selected words with the far letter `y` at the slot `sf` and the dual letter `y'` at the slot `sd`**: the
first letter is read at `sf`, the last at `sd`, the letters between at any slots. -/
def EndSelP (y y' : Fin R.letters) (sf : Fin (R.readerCount y)) (sd : Fin (R.readerCount y'))
    (v : List (Fin R.letters)) (s : SelOver R v) : Prop :=
  ∃ σ : SelWord R, s.1 = ⟨y, sf⟩ :: (σ ++ [⟨y', sd⟩])

namespace MultLines

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

include ML in
open Classical in
/-- **The summed readers keep the basis vectors of the selected words they read** and kill the others. -/
theorem selOn_basisVec {v : List (Fin R.letters)} (P : SelOver R v → Prop) (p : M.BasisIdx v) :
    R.selOn laws v P *ᵥ M.basisVec hsize p = if P p.1 then M.basisVec hsize p else 0 := by
  classical
  unfold RecordDatum.selOn
  rw [Matrix.sum_mulVec, Finset.sum_eq_single p.1]
  · by_cases hP : P p.1
    · rw [ite_eq_left hP, ite_eq_left hP, ML.selAt_basisVec p]
    · rw [ite_eq_right hP, ite_eq_right hP, Matrix.zero_mulVec]
  · intro s _ hs
    by_cases hP : P s
    · rw [ite_eq_left hP, ML.selAt_basisVec_ne p hs]
    · rw [ite_eq_right hP, Matrix.zero_mulVec]
  · intro h
    exact absurd (Finset.mem_univ _) h

open Classical in
/-- **The coefficients after the summed readers**: those of the vector at the basis indices of the selected words
read, zero at the others. -/
theorem basisCoef_selOn {v : List (Fin R.letters)} (P : SelOver R v → Prop) (q : M.BasisIdx v)
    (x : R.Reg × WordIdx R.letterDim v → L.K) :
    ML.basisCoef q (R.selOn laws v P *ᵥ x) = if P q.1 then ML.basisCoef q x else 0 := by
  classical
  have e : R.selOn laws v P *ᵥ x =
      ∑ p : M.BasisIdx v, (if P p.1 then ML.basisCoef p x else 0) • M.basisVec hsize p := by
    conv_lhs => rw [ML.basis_expand x]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mulVec_smul, ML.selOn_basisVec P p]
    by_cases hP : P p.1
    · rw [ite_eq_left hP, ite_eq_left hP]
    · rw [ite_eq_right hP, ite_eq_right hP, smul_zero, zero_smul]
  rw [e, ML.basisCoef_sum]

/-- The row of a twisted node at a combination of the basis is the coefficient of the image of the combination. -/
theorem sum_basisCoef_mul_trow {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (x : R.Reg × WordIdx R.letterDim u → L.K)
    (r : M.BasisIdx v) :
    ∑ p : M.BasisIdx u, ML.basisCoef p x * ML.trow e ℓ h p r =
      ML.basisCoef r ((R.unitOf laws e ℓ *
        (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) *ᵥ x) := by
  conv_rhs => rw [ML.basis_expand x]
  rw [Matrix.mulVec_sum, ML.basisCoef_finsetSum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mulVec_smul, ML.basisCoef_smul]
  rfl

omit ML in
/-- **The twist of a node is undone on its input**: `α_h α_(h⁻¹) = 1` beside the identity of the word. -/
theorem slotAction_kron_mul_inv (laws : R.Laws) (h : R.Perms) (u : List (Fin R.letters)) :
    (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
      (R.slotAction h⁻¹ ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) = 1 := by
  rw [← Matrix.mul_kronecker_mul, ← laws.slotAction_mul, mul_inv_cancel, laws.slotAction_one, Matrix.mul_one,
    Matrix.one_kronecker_one]

/-- **The range condition** (Lemma 14.32: the update is linear on the whole column, and no nonzero row cancels):
when the
image of the node covers the range of the summed readers of the selected words satisfying `P`
(`E (U Z) = E`), a probe row supported on the basis indices of those selected words and killed by the local matrix
of the node at any twist is zero on the basis of the output word. -/
theorem compProgram_eq_zero_of_range {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (P : SelOver R v → Prop)
    (Z : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim v) L.K)
    (hZ : R.selOn laws v P * (R.unitOf laws e ℓ * Z) = R.selOn laws v P) (G : M.PRow)
    (hG : ∀ r o q, G ⟨v, r⟩ o q ≠ 0 → P r.1) (h0 : M.compP v (ML.lmat e ℓ h) G = 0) :
    ∀ r o q, G ⟨v, r⟩ o q = 0 := by
  intro r₀ o q
  by_contra hne
  have hP₀ : P r₀.1 := hG r₀ o q hne
  set x₀ : R.Reg × WordIdx R.letterDim u → L.K :=
    (R.slotAction h⁻¹ ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ
      (Z *ᵥ M.basisVec hsize r₀) with hx₀
  have hU : (R.unitOf laws e ℓ *
      (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) *ᵥ x₀ =
      R.unitOf laws e ℓ *ᵥ (Z *ᵥ M.basisVec hsize r₀) := by
    rw [hx₀, Matrix.mulVec_mulVec, Matrix.mul_assoc, slotAction_kron_mul_inv laws, Matrix.mul_one]
  have hcoef : ∀ r : M.BasisIdx v, P r.1 →
      ML.basisCoef r (R.unitOf laws e ℓ *ᵥ (Z *ᵥ M.basisVec hsize r₀)) = if r₀ = r then 1 else 0 := by
    intro r hr
    have hsel := ML.basisCoef_selOn P r (R.unitOf laws e ℓ *ᵥ (Z *ᵥ M.basisVec hsize r₀))
    rw [ite_eq_left hr] at hsel
    rw [← hsel, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hZ, ML.selOn_basisVec P r₀,
      ite_eq_left hP₀,
      ML.basisCoef_basisVec]
  have hzero : ∑ p : M.BasisIdx u, ML.basisCoef p x₀ * M.compP v (ML.lmat e ℓ h) G ⟨u, p⟩ o q = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [h0]
    exact mul_zero _
  have hsum : ∑ p : M.BasisIdx u, ML.basisCoef p x₀ * M.compP v (ML.lmat e ℓ h) G ⟨u, p⟩ o q =
      G ⟨v, r₀⟩ o q := by
    unfold MoritaLines.compP
    simp only [ML.lmat_mk, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ r : M.BasisIdx v, ∑ p : M.BasisIdx u, ML.basisCoef p x₀ * (G ⟨v, r⟩ o q * ML.trow e ℓ h p r)
        = ∑ r : M.BasisIdx v, G ⟨v, r⟩ o q * ∑ p : M.BasisIdx u, ML.basisCoef p x₀ * ML.trow e ℓ h p r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
      _ = ∑ r : M.BasisIdx v, if r₀ = r then G ⟨v, r⟩ o q else 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [ML.sum_basisCoef_mul_trow e ℓ h x₀ r, hU]
          by_cases hr : P r.1
          · rw [hcoef r hr]
            split_ifs <;> simp
          · have hG0 : G ⟨v, r⟩ o q = 0 := by
              by_contra hG0
              exact hr (hG r o q hG0)
            rw [hG0, zero_mul]
            split_ifs <;> rfl
      _ = G ⟨v, r₀⟩ o q := by
          rw [Finset.sum_ite_eq]
          simp
  exact hne (hsum.symm.trans hzero)

end MultLines

end SymPlGH.Evaluation.Odd.Record

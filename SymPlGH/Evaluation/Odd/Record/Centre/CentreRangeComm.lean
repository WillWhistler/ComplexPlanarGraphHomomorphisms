module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreSelector
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreSelectorSupport

/-!
# The centre cut commutes with the old three-place reader (Lemma 15.17)

Lemma 15.17 (the first position map kept by the comparison code; the old junction
`p_a B^R_v B^L_u`), Lemma 13.19.

Let `D` be the old three-place reader `D_3 = D^L D^R Θ` of a fused letter on the opening `K ⊗ Y` of the frame and `C`
a place cut of the centre, both orthogonal projections. When the slices of the centre are controlled by the joint
slices of the old reader, the selector identity `C D = (R(g) ⊗ 1) D` holds with `R(g)` a right multiplication of the
frame (`CentreSelector.joint_selector`). The partial trace `P = ptr_Y D` commutes with the right multiplications (the
reader passes the right action through the inverse passage) and with the left multiplications (the reader is left
linear), and `R(g) P = ptr_Y (C D)` commutes with the right multiplications for the same reason. Comparing at the unit
gives `R(g) P = L(g) P` (`SelectorSupport.via_unit`), hence `C D = (L(g) ⊗ 1) D` on the range of `D`
(`SelectorSupport.on_range`; `CentreRange.selector_left`). As `L(g) ⊗ 1` commutes with `D`, the two projections
commute: `D C = C D` (`CentreSelector.reverse`; `CentreRange.comm_of_selector`). No idempotence of the partial traces
and no centrality of `g` in the frame is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.CentreRange

open Matrix SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open scoped Kronecker

variable {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]

/-- **Right multiplication applied to a left unit** is the multiplier: `R(x) u = u x = x`. -/
theorem rightMulM_mulVec_leftUnit (m : Matrix G (G × G) ℂ) (u : G → ℂ)
    (hu : ∀ i b, ∑ a, u a * m i (a, b) = if i = b then 1 else 0) (x : G → ℂ) : rightMulM m x *ᵥ u = x := by
  funext i
  simp only [Matrix.mulVec, dotProduct, rightMulM, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ s, ∑ k, m i (k, s) * x s * u k = ∑ s, x s * ∑ k, u k * m i (k, s) :=
        Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = x i := by simp only [hu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Left multiplication applied to a right unit** is the multiplier: `L(x) u = x u = x`. -/
theorem leftMulM_mulVec_rightUnit (m : Matrix G (G × G) ℂ) (u : G → ℂ)
    (hu : ∀ i a, ∑ b, u b * m i (a, b) = if i = a then 1 else 0) (x : G → ℂ) : leftMulM m x *ᵥ u = x := by
  funext i
  simp only [Matrix.mulVec, dotProduct, leftMulM, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ a, ∑ k, m i (a, k) * x a * u k = ∑ a, x a * ∑ k, u k * m i (a, k) :=
        Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = x i := by simp only [hu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **A map passing the right action through `cᴴ` has a partial trace commuting with the right multiplications**
(Lemma 13.19), for `c` unitary with unitary frame swap. -/
theorem ptrOpen_comm_rightMulM_of_right (m : Matrix G (G × G) ℂ) (c : Matrix (Y × G) (G × Y) ℂ) (hu : cᴴ * c = 1)
    (hsw : frameSwap c * (frameSwap c)ᴴ = 1) (M : Matrix (G × Y) (G × Y) ℂ)
    (hM : M * rightActThrough m cᴴ = rightActThrough m cᴴ * (M ⊗ₖ (1 : Matrix G G ℂ))) (w : G → ℂ) :
    ptrOpen M * rightMulM m w = rightMulM m w * ptrOpen M :=
  ptrOpen_comm_rightMulM m c hu hsw M (fun a => comm_rightActM_single m cᴴ M hM a) w

/-- **A left linear map has a partial trace commuting with the left multiplications.** -/
theorem ptrOpen_comm_leftMulM_of_left (m : Matrix G (G × G) ℂ) (M : Matrix (G × Y) (G × Y) ℂ) (w : G → ℂ)
    (hM : (leftMulM m w ⊗ₖ (1 : Matrix Y Y ℂ)) * M = M * (leftMulM m w ⊗ₖ (1 : Matrix Y Y ℂ))) :
    ptrOpen M * leftMulM m w = leftMulM m w * ptrOpen M := by
  rw [← ptrOpen_kron_one_mul, ← ptrOpen_mul_kron_one, hM]

/-- **The selector on the range of the old reader is a left multiplication** (Lemmas 15.17 and 13.19): for an
associative product with a two-sided unit `u`, a unitary passage `c` with unitary frame swap, an orthogonal projection
`D` that is left linear and passes the right action through `cᴴ`, and `C` passing the right action through `cᴴ`, a
selector identity `C D = (S ⊗ 1) D` with `S` commuting with `ptr_Y D` (for instance `S` in the algebra of the right
multiplications, `S = R(g)`) gives `C D = (L(g) ⊗ 1) D` with `g = S u`. -/
theorem selector_left (m : Matrix G (G × G) ℂ)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d)) (u : G → ℂ)
    (hRu : ∀ x, rightMulM m x *ᵥ u = x) (hLu : ∀ x, leftMulM m x *ᵥ u = x)
    (c : Matrix (Y × G) (G × Y) ℂ) (hu : cᴴ * c = 1) (hsw : frameSwap c * (frameSwap c)ᴴ = 1)
    (C D : Matrix (G × Y) (G × Y) ℂ) (hD : Dᴴ = D) (hDD : D * D = D)
    (hDl : ∀ w, (leftMulM m w ⊗ₖ (1 : Matrix Y Y ℂ)) * D = D * (leftMulM m w ⊗ₖ (1 : Matrix Y Y ℂ)))
    (hDr : D * rightActThrough m cᴴ = rightActThrough m cᴴ * (D ⊗ₖ (1 : Matrix G G ℂ)))
    (hCr : C * rightActThrough m cᴴ = rightActThrough m cᴴ * (C ⊗ₖ (1 : Matrix G G ℂ)))
    (S : Matrix G G ℂ) (hPS : ptrOpen D * S = S * ptrOpen D)
    (hsel : C * D = (S ⊗ₖ (1 : Matrix Y Y ℂ)) * D) :
    C * D = (leftMulM m (S *ᵥ u) ⊗ₖ (1 : Matrix Y Y ℂ)) * D := by
  have hCDr : (C * D) * rightActThrough m cᴴ = rightActThrough m cᴴ * ((C * D) ⊗ₖ (1 : Matrix G G ℂ)) := by
    rw [Matrix.mul_assoc, hDr, ← Matrix.mul_assoc, hCr, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
  have hGP : S * ptrOpen D = ptrOpen (C * D) := by rw [hsel, ptrOpen_kron_one_mul]
  have hPR := ptrOpen_comm_rightMulM_of_right m c hu hsw D hDr
  have hPL : ∀ w, ptrOpen D * leftMulM m w = leftMulM m w * ptrOpen D := fun w =>
    ptrOpen_comm_leftMulM_of_left m D w (hDl w)
  have hv : S * ptrOpen D = leftMulM m (S *ᵥ u) * ptrOpen D :=
    SelectorSupport.via_unit (rightMulM m) u hRu S (leftMulM m (S *ᵥ u)) (ptrOpen D)
      (hLu (S *ᵥ u)).symm hPS (hPL (S *ᵥ u))
      (fun x => by rw [hGP]; exact ptrOpen_comm_rightMulM_of_right m c hu hsw (C * D) hCDr x)
      (fun x => by
        rw [Matrix.mul_assoc, hPR x, ← Matrix.mul_assoc, commute_leftMulM_rightMulM m hm, Matrix.mul_assoc])
  exact hsel.trans (SelectorSupport.on_range D hD hDD S (leftMulM m (S *ᵥ u)) hv)

/-- **The centre cut commutes with the old three-place reader** (Lemma 15.17): under the hypotheses
of `selector_left`, with `C` self-adjoint, `C D = D C`. -/
theorem comm_of_selector (m : Matrix G (G × G) ℂ)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d)) (u : G → ℂ)
    (hRu : ∀ x, rightMulM m x *ᵥ u = x) (hLu : ∀ x, leftMulM m x *ᵥ u = x)
    (c : Matrix (Y × G) (G × Y) ℂ) (hu : cᴴ * c = 1) (hsw : frameSwap c * (frameSwap c)ᴴ = 1)
    (C D : Matrix (G × Y) (G × Y) ℂ) (hC : Cᴴ = C) (hD : Dᴴ = D) (hDD : D * D = D)
    (hDl : ∀ w, (leftMulM m w ⊗ₖ (1 : Matrix Y Y ℂ)) * D = D * (leftMulM m w ⊗ₖ (1 : Matrix Y Y ℂ)))
    (hDr : D * rightActThrough m cᴴ = rightActThrough m cᴴ * (D ⊗ₖ (1 : Matrix G G ℂ)))
    (hCr : C * rightActThrough m cᴴ = rightActThrough m cᴴ * (C ⊗ₖ (1 : Matrix G G ℂ)))
    (S : Matrix G G ℂ) (hPS : ptrOpen D * S = S * ptrOpen D)
    (hsel : C * D = (S ⊗ₖ (1 : Matrix Y Y ℂ)) * D) :
    C * D = D * C := by
  have h := selector_left m hm u hRu hLu c hu hsw C D hD hDD hDl hDr hCr S hPS hsel
  have hr := CentreSelector.reverse C D (leftMulM m (S *ᵥ u) ⊗ₖ (1 : Matrix Y Y ℂ)) hC hD hDD h
    (hDl (S *ᵥ u)).symm
  rw [hr, ← hDl (S *ᵥ u), h]

/-- **A product of three commuting orthogonal projections is an orthogonal projection.** -/
theorem prod3_herm_idem {n : Type} [Fintype n] [DecidableEq n] (A B C : Matrix n n ℂ) (hA : Aᴴ = A) (hB : Bᴴ = B)
    (hC : Cᴴ = C) (hAA : A * A = A) (hBB : B * B = B) (hCC : C * C = C) (hAB : A * B = B * A)
    (hAC : A * C = C * A) (hBC : B * C = C * B) :
    (A * B * C)ᴴ = A * B * C ∧ A * B * C * (A * B * C) = A * B * C := by
  have hABC : A * B * C = C * (A * B) := by
    rw [Matrix.mul_assoc, hBC, ← Matrix.mul_assoc, hAC, Matrix.mul_assoc]
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA, hB, hC, ← hAB, ← hABC]
  · calc A * B * C * (A * B * C) = A * B * (C * (A * B)) * C := by simp only [Matrix.mul_assoc]
      _ = A * B * (A * B) * (C * C) := by rw [← hABC]; simp only [Matrix.mul_assoc]
      _ = A * B * C := by
        rw [hCC, Matrix.mul_assoc A B (A * B), ← Matrix.mul_assoc B A B, ← hAB, Matrix.mul_assoc A B B, hBB,
          ← Matrix.mul_assoc, hAA]

open SymPlGH.Evaluation.Odd.Codes in
/-- The frame operator read by a point of a code through a reader with the reversed product law: `Σ_b (e_a)♯_b B_b`. -/
abbrev pointOp (K : FrobCode) (B : K.H → Matrix G G ℂ) (a : K.H) : Matrix G G ℂ :=
  ∑ b, K.starVec (Matrix.of fun b' (_ : Unit) => if b' = a then (1 : ℂ) else 0) b () • B b

open SymPlGH.Evaluation.Odd.Codes in
/-- A matrix commuting with every reading operator of a code commutes with each of its point operators. -/
theorem commute_pointOp (P : Matrix G G ℂ) (K : FrobCode) (B : K.H → Matrix G G ℂ) (h : ∀ b, Commute P (B b))
    (a : K.H) : Commute P (pointOp K B a) :=
  Commute.sum_right _ _ _ fun b _ => (h b).smul_right _

open SymPlGH.Evaluation.Odd.Codes in
/-- **A slice of a place action pulls through a piece absorbed by its reader** (Lemma 13.19): if
`(Σ_a B_a ⊗ ρ_aᴴ) D = D` then `(1 ⊗ ρ_aᴴ) D = (pointOp a ⊗ 1) D`. -/
theorem pull_slice (K : FrobCode) (ρ : Matrix Y (K.H × Y) ℂ) (B : K.H → Matrix G G ℂ) (hρ : K.PlaceAction ρ)
    (hB : ∀ b k, B b * B k = ∑ a, K.m a (k, b) • B a) (D : Matrix (G × Y) (G × Y) ℂ)
    (hs : (∑ a, B a ⊗ₖ (placeSlice ρ a)ᴴ) * D = D) (a : K.H) :
    ((1 : Matrix G G ℂ) ⊗ₖ (placeSlice ρ a)ᴴ) * D = (pointOp K B a ⊗ₖ (1 : Matrix Y Y ℂ)) * D := by
  have h := CentreSelector.pull_sub K ρ B hρ hB D hs (Matrix.of fun b' (_ : Unit) => if b' = a then (1 : ℂ) else 0)
  have e : ∑ b, (Matrix.of fun b' (_ : Unit) => if b' = a then (1 : ℂ) else 0) b () • placeSlice ρ b =
      placeSlice ρ a := by
    simp only [Matrix.of_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [e] at h
  exact h

open SymPlGH.Evaluation.Odd.Codes in
/-- **The selector of a controlled first marginal on the old three-place piece** (Lemma 15.17
(A)): for three place actions `ρ_J, ρ_L, ρ_R` read by right multiplications with the reversed product law, a piece `D`
absorbed by each of the three readers, and slices of the centre `r_z = Σ_t F(t, z) p_(t_J) (q^L_(t_L) q^R_(t_R))`, the
reader `Σ_z A_z ⊗ r_zᴴ` acts on `D` as `(S ⊗ 1)` with `S = Σ_(z,t) conj F(t, z) A_z (b_J b_L b_R)`. -/
theorem selector_of_marginal {Z : Type} [Fintype Z] (KJ KL KR : FrobCode)
    (ρJ : Matrix Y (KJ.H × Y) ℂ) (ρL : Matrix Y (KL.H × Y) ℂ) (ρR : Matrix Y (KR.H × Y) ℂ)
    (BJ : KJ.H → Matrix G G ℂ) (BL : KL.H → Matrix G G ℂ) (BR : KR.H → Matrix G G ℂ)
    (hρJ : KJ.PlaceAction ρJ) (hρL : KL.PlaceAction ρL) (hρR : KR.PlaceAction ρR)
    (hBJ : ∀ b k, BJ b * BJ k = ∑ a, KJ.m a (k, b) • BJ a) (hBL : ∀ b k, BL b * BL k = ∑ a, KL.m a (k, b) • BL a)
    (hBR : ∀ b k, BR b * BR k = ∑ a, KR.m a (k, b) • BR a) (D : Matrix (G × Y) (G × Y) ℂ)
    (hJ : (∑ a, BJ a ⊗ₖ (placeSlice ρJ a)ᴴ) * D = D) (hL : (∑ a, BL a ⊗ₖ (placeSlice ρL a)ᴴ) * D = D)
    (hR : (∑ a, BR a ⊗ₖ (placeSlice ρR a)ᴴ) * D = D) (A : Z → Matrix G G ℂ) (r : Z → Matrix Y Y ℂ)
    (F : KJ.H × (KL.H × KR.H) → Z → ℂ)
    (hr : ∀ z, r z = ∑ t, F t z • (placeSlice ρJ t.1 * (placeSlice ρL t.2.1 * placeSlice ρR t.2.2))) :
    (∑ z, A z ⊗ₖ (r z)ᴴ) * D =
      ((∑ z, ∑ t, star (F t z) • (A z * (pointOp KJ BJ t.1 * (pointOp KL BL t.2.1 * pointOp KR BR t.2.2)))) ⊗ₖ
        (1 : Matrix Y Y ℂ)) * D := by
  have hLR : ∀ (l : KL.H) (r' : KR.H), ((1 : Matrix G G ℂ) ⊗ₖ (placeSlice ρL l * placeSlice ρR r')ᴴ) * D =
      ((pointOp KL BL l * pointOp KR BR r') ⊗ₖ (1 : Matrix Y Y ℂ)) * D := fun l r' =>
    CentreSelector.pull_prod D (placeSlice ρL l) (placeSlice ρR r') (pointOp KL BL l) (pointOp KR BR r')
      (pull_slice KL ρL BL hρL hBL D hL l) (pull_slice KR ρR BR hρR hBR D hR r')
  have hb : ∀ t : KJ.H × (KL.H × KR.H),
      ((1 : Matrix G G ℂ) ⊗ₖ (placeSlice ρJ t.1 * (placeSlice ρL t.2.1 * placeSlice ρR t.2.2))ᴴ) * D =
        ((pointOp KJ BJ t.1 * (pointOp KL BL t.2.1 * pointOp KR BR t.2.2)) ⊗ₖ (1 : Matrix Y Y ℂ)) * D := fun t =>
    CentreSelector.pull_prod D (placeSlice ρJ t.1) (placeSlice ρL t.2.1 * placeSlice ρR t.2.2) (pointOp KJ BJ t.1)
      (pointOp KL BL t.2.1 * pointOp KR BR t.2.2) (pull_slice KJ ρJ BJ hρJ hBJ D hJ t.1) (hLR t.2.1 t.2.2)
  have h := CentreSelector.joint_selector (Z := Z) D
    (fun t : KJ.H × (KL.H × KR.H) => placeSlice ρJ t.1 * (placeSlice ρL t.2.1 * placeSlice ρR t.2.2))
    (fun t => pointOp KJ BJ t.1 * (pointOp KL BL t.2.1 * pointOp KR BR t.2.2)) hb A r F hr
  exact h

end SymPlGH.Evaluation.Odd.Record.CentreRange

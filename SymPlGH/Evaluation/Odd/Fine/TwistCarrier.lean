module

public import SymPlGH.Evaluation.Odd.Fine.CornerSlotAut
public import SymPlGH.Evaluation.Odd.Chains.BimTwistRange
public import SymPlGH.Evaluation.Odd.Fine.HostOpened
public import SymPlGH.Evaluation.Odd.Fine.CarrierTensorIso
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedTensorUnit

/-!
# The slot action on the opened carriers (Lemma 13.27)

See Lemma 13.27.

For a unitary automorphism `α` of the product of the reference moving through the passages of the carriers, and at a
slot resolution with a full corner (`V Vᴴ = 1`) for the slot action `α_g` and its action `a` on the corner
(`cornerSlotAut`):

* `rightMulR_slot`, `passRightAct_slot`, `jt_slot`, `tensorMap_slot`: `α` carries the right multiplications, the
  right actions transported through the passages and the multiplication maps of the openings, so `S ⊗ 1`,
  `S = Vᴴ α V`, commutes with the comparison `F(P) ⊗ F(Q) → F(P ⊗ Q)`;
* `pre_eq_of_full`: the preimage of an element `x` of the corner is `V x Vᴴ`;
* `carrierTwist`: **the slot action on an opened carrier**, `(Vᴴ α_g V) ⊗ 1`, a unitary twisted by `a`: on the left
  it conjugates `x ⊗ 1`, on the right it moves through the passage of the carrier (`openedRight_conj`);
  `twistCarrier`: the opened carrier as a twisted correspondence;
* `twistCarrierHom`: the opening `1 ⊗ f` of a natural map of carriers commutes with the slot action;
  `twistCarrierTensor`: the comparison `F(P) ⊗ F(Q) ≅ F(P ⊗ Q)` as a map of twisted correspondences;
* `twistPos`: the positions of a point at the slots `i` and `g(i)` as an endomorphism of the twisted unit
  (`cornerSlotAut_cornerPos`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Kronecker

section Generic

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {α : Matrix X X ℂ} (hmul : α * m = m * (α ⊗ₖ α))

include hmul in
/-- **The automorphism carries right multiplications**: `α R_z = R_(α z) α`. -/
theorem rightMulR_slot (z : X → ℂ) :
    α * Record.rightMulR (refRegAlgebra laws) z = Record.rightMulR (refRegAlgebra laws) (α *ᵥ z) * α := by
  ext i a'
  have h : ∀ b, ∑ j, α i j * m j (a', b) = ∑ x, ∑ b', m i (x, b') * (α x a' * α b' b) := fun b => by
    have e := congrFun (congrFun hmul i) (a', b)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply] at e
    exact e
  change ∑ j, α i j * ∑ b, m j (a', b) * z b = ∑ x, (∑ b', m i (x, b') * ∑ b, α b' b * z b) * α x a'
  calc ∑ j, α i j * ∑ b, m j (a', b) * z b = ∑ b, (∑ j, α i j * m j (a', b)) * z b := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ b, (∑ x, ∑ b', m i (x, b') * (α x a' * α b' b)) * z b := by simp only [h]
    _ = ∑ x, (∑ b', m i (x, b') * ∑ b, α b' b * z b) * α x a' := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => by ring

variable {Y : Type} [Fintype Y] [DecidableEq Y] {c : Matrix (Y × X) (X × Y) ℂ}

include hmul in
/-- **The automorphism moves through the transported right action**: `(α ⊗ 1) ρ_z = ρ_(α z) (α ⊗ 1)` when it moves
through the passage. -/
theorem passRightAct_slot (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1)
    (hc : c * (α ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ α) * c) (z : X → ℂ) :
    (α ⊗ₖ (1 : Matrix Y Y ℂ)) * Record.passRightAct (refRegAlgebra laws) (refPassageOf c cu cu') z =
      Record.passRightAct (refRegAlgebra laws) (refPassageOf c cu cu') (α *ᵥ z) * (α ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hcα : (α ⊗ₖ (1 : Matrix Y Y ℂ)) * cᴴ = cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ α) := by
    calc (α ⊗ₖ (1 : Matrix Y Y ℂ)) * cᴴ = cᴴ * (c * (α ⊗ₖ (1 : Matrix Y Y ℂ))) * cᴴ := by
          rw [← Matrix.mul_assoc cᴴ c, cu, Matrix.one_mul]
      _ = cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ α) := by
          rw [hc, Matrix.mul_assoc, Matrix.mul_assoc, cu', Matrix.mul_one]
  change (α ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ Record.rightMulR (refRegAlgebra laws) z) * c) =
    cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ Record.rightMulR (refRegAlgebra laws) (α *ᵥ z)) * c *
      (α ⊗ₖ (1 : Matrix Y Y ℂ))
  calc (α ⊗ₖ (1 : Matrix Y Y ℂ)) * (cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ Record.rightMulR (refRegAlgebra laws) z) * c)
      = cᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ α) * ((1 : Matrix Y Y ℂ) ⊗ₖ Record.rightMulR (refRegAlgebra laws) z)) * c := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcα]; simp only [Matrix.mul_assoc]
    _ = cᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ Record.rightMulR (refRegAlgebra laws) (α *ᵥ z)) *
          ((1 : Matrix Y Y ℂ) ⊗ₖ α)) * c := by
        rw [← mul_kronecker_mul, ← mul_kronecker_mul]
        simp only [Matrix.one_mul]
        rw [rightMulR_slot hmul]
    _ = _ := by simp only [Matrix.mul_assoc]; rw [← hc]

variable {Y' : Type} [Fintype Y'] [DecidableEq Y']

/-- Entry formula for `α` tensored with the identity, applied to the tensor comparison matrix of a
    reference passage. -/
theorem kron_mul_jt (A : Record.RegAlgebra X ℂ) (P : Record.RefPassage X Y ℂ) :
    (α ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') ℂ)) * Record.jt A P Y' =
      Matrix.of fun p q => ((α ⊗ₖ (1 : Matrix Y Y ℂ)) * Record.passRightAct A P (Pi.single q.2.1 1))
        (p.1, p.2.1) q.1 * if p.2.2 = q.2.2 then 1 else 0 := by
  ext ⟨x, y, y'⟩ ⟨⟨x₁, y₁⟩, x₂, y₂⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, Record.jt, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x' _ => ?_
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_ite, ite_mul]

/-- Entry formula for the tensor comparison matrix of a reference passage, applied to the tensor of
    two copies of `α` with the identity. -/
theorem jt_mul_kron (A : Record.RegAlgebra X ℂ) (P : Record.RefPassage X Y ℂ) :
    Record.jt A P Y' * ((α ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (α ⊗ₖ (1 : Matrix Y' Y' ℂ))) =
      Matrix.of fun p q => (Record.passRightAct A P (α *ᵥ Pi.single q.2.1 1) * (α ⊗ₖ (1 : Matrix Y Y ℂ)))
        (p.1, p.2.1) q.1 * if p.2.2 = q.2.2 then 1 else 0 := by
  ext ⟨x, y, y'⟩ ⟨⟨x₁, y₁⟩, x₂, y₂⟩
  simp only [Matrix.of_apply]
  rw [Record.passRightAct_eq_sum A P (α *ᵥ Pi.single x₂ 1)]
  simp only [Matrix.mul_apply, Record.jt, Matrix.of_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec, dotProduct, Pi.single_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  by_cases h : y' = y₂
  · simp only [h, ite_true]
    refine Finset.sum_congr rfl fun x₁' _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun x₃ _ => by ring
  · simp [h]

/-- **The multiplication map of the openings commutes with `α`** when `α` moves through the transported right
actions: `(α ⊗ 1) J = J ((α ⊗ 1) ⊗ (α ⊗ 1))`. -/
theorem jt_slot (A : Record.RegAlgebra X ℂ) (P : Record.RefPassage X Y ℂ)
    (hP : ∀ z, (α ⊗ₖ (1 : Matrix Y Y ℂ)) * Record.passRightAct A P z =
      Record.passRightAct A P (α *ᵥ z) * (α ⊗ₖ (1 : Matrix Y Y ℂ))) :
    (α ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') ℂ)) * Record.jt A P Y' =
      Record.jt A P Y' * ((α ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (α ⊗ₖ (1 : Matrix Y' Y' ℂ))) := by
  rw [kron_mul_jt, jt_mul_kron]
  ext p q
  simp only [Matrix.of_apply]
  rw [hP]

end Generic

section Opened

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws} (D₁ D₂ : OpenedCarrierData laws std hV hp)
  {α : Matrix X X ℂ} (hmul : α * m = m * (α ⊗ₖ α))
  (hc₁ : D₁.c * (α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) = ((1 : Matrix D₁.Y D₁.Y ℂ) ⊗ₖ α) * D₁.c)

include hmul hc₁ in
/-- The multiplication map of two openings commutes with `α`. -/
theorem jMat_slot :
    (α ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * OpenedCarrierData.jMat D₁ D₂ =
      OpenedCarrierData.jMat D₁ D₂ * ((α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ⊗ₖ (α ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ))) :=
  jt_slot _ _ fun z => passRightAct_slot hmul D₁.cu D₁.cu' hc₁ z

include hmul hc₁ in
/-- **The comparison of two openings commutes with the slot action of a full corner**:
`(S ⊗ 1) t = t ((S ⊗ 1) ⊗ (S ⊗ 1))` for `S = Vᴴ α V`. -/
theorem tensorMap_slot (h_vv : V * Vᴴ = 1) :
    ((Vᴴ * α * V) ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * OpenedCarrierData.tensorMap D₁ D₂ =
      OpenedCarrierData.tensorMap D₁ D₂ *
        (((Vᴴ * α * V) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ⊗ₖ ((Vᴴ * α * V) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ))) := by
  have h1 : ((Vᴴ * α * V) ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) *
      (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) =
      (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * (α ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_assoc (Vᴴ * α) V Vᴴ, h_vv]
    simp only [Matrix.mul_one]
  have hw : ∀ (Z : Type) [Fintype Z] [DecidableEq Z], (α ⊗ₖ (1 : Matrix Z Z ℂ)) * (V ⊗ₖ (1 : Matrix Z Z ℂ)) =
      (V ⊗ₖ (1 : Matrix Z Z ℂ)) * ((Vᴴ * α * V) ⊗ₖ (1 : Matrix Z Z ℂ)) := by
    intro Z _ _
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← Matrix.mul_assoc V, ← Matrix.mul_assoc V, h_vv]
    simp only [Matrix.one_mul]
  have h2 : ((α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ⊗ₖ (α ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ))) * (D₁.W ⊗ₖ D₂.W) =
      (D₁.W ⊗ₖ D₂.W) *
        (((Vᴴ * α * V) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ⊗ₖ ((Vᴴ * α * V) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ))) := by
    unfold OpenedCarrierData.W
    rw [← mul_kronecker_mul (α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) (V ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))
      (α ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) (V ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)), hw D₁.Y, hw D₂.Y,
      mul_kronecker_mul (V ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ((Vᴴ * α * V) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))
        (V ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) ((Vᴴ * α * V) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ))]
  unfold OpenedCarrierData.tensorMap
  calc ((Vᴴ * α * V) ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) *
        ((Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * OpenedCarrierData.jMat D₁ D₂ * (D₁.W ⊗ₖ D₂.W))
      = (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) *
          ((α ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * OpenedCarrierData.jMat D₁ D₂) *
            (D₁.W ⊗ₖ D₂.W) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1]; simp only [Matrix.mul_assoc]
    _ = (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * OpenedCarrierData.jMat D₁ D₂ *
          (((α ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) ⊗ₖ (α ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ))) * (D₁.W ⊗ₖ D₂.W)) := by
        rw [jMat_slot D₁ D₂ hmul hc₁]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h2]; simp only [Matrix.mul_assoc]

end Opened

section Resolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg) (h_vv : V * Vᴴ = 1)
  (g : SlotPerm (F.slotCount sort))

include h_vv in
/-- On a full corner the preimage of an element of the corner is `V x Vᴴ`. -/
theorem pre_eq_of_full (x : cornerAlg hV) :
    ((Supported.pre x : R.refAlg) : Matrix (Fin k) (Fin k) ℂ) = V * (x : Matrix (Fin r) (Fin r) ℂ) * Vᴴ := by
  have h : Vᴴ * ((Supported.pre x : R.refAlg) : Matrix (Fin k) (Fin k) ℂ) * V = x := Supported.pre_spec x
  rw [← h]
  calc ((Supported.pre x : R.refAlg) : Matrix (Fin k) (Fin k) ℂ)
      = V * Vᴴ * ((Supported.pre x : R.refAlg) : Matrix (Fin k) (Fin k) ℂ) * (V * Vᴴ) := by
        rw [h_vv, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The slot action on an opened carrier** (Lemma 13.27): `(Vᴴ α_g V) ⊗ 1`, a unitary twisted by the slot action of
the corner. -/
def carrierTwist (P : F.Carrier Y) (pP : CPass R V P) :
    TwistIso (cornerSlotAut R hV h_vv g) (FO R hV hp P pP) (FO R hV hp P pP) where
  U := cornerSlotMat R V g ⊗ₖ (1 : Matrix Y Y ℂ)
  adj_mul := by
    change (cornerSlotMat R V g ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * (cornerSlotMat R V g ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (1 : Matrix (Fin r × Y) (Fin r × Y) ℂ)
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, cornerSlotMat_adj_mul R hV h_vv,
      Matrix.one_mul, one_kronecker_one]
  mul_adj := by
    change (cornerSlotMat R V g ⊗ₖ (1 : Matrix Y Y ℂ)) * (cornerSlotMat R V g ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ =
      (1 : Matrix (Fin r × Y) (Fin r × Y) ℂ)
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, cornerSlotMat_mul_adj R hV h_vv,
      Matrix.one_mul, one_kronecker_one]
  left_comm x := by
    have hx : Vᴴ * ((Supported.pre x : R.refAlg) : Matrix (Fin k) (Fin k) ℂ) * V = x := Supported.pre_spec x
    have hax : Vᴴ * ((Supported.pre (cornerSlotAut R hV h_vv g x) : R.refAlg) : Matrix (Fin k) (Fin k) ℂ) * V =
        cornerSlotMat R V g * (x : Matrix (Fin r) (Fin r) ℂ) * (cornerSlotMat R V g)ᴴ :=
      Supported.pre_spec (cornerSlotAut R hV h_vv g x)
    change (cornerSlotMat R V g ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((Vᴴ * ((Supported.pre x : R.refAlg) : Matrix (Fin k) (Fin k) ℂ) * V) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((Vᴴ * ((Supported.pre (cornerSlotAut R hV h_vv g x) : R.refAlg) : Matrix (Fin k) (Fin k) ℂ) * V) ⊗ₖ
        (1 : Matrix Y Y ℂ)) * (cornerSlotMat R V g ⊗ₖ (1 : Matrix Y Y ℂ))
    rw [hx, hax, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_assoc (cornerSlotMat R V g * (x : Matrix (Fin r) (Fin r) ℂ)), cornerSlotMat_adj_mul R hV h_vv]
    simp only [Matrix.mul_one]
  right_comm x := by
    have hT : ((Supported.pre (cornerSlotAut R hV h_vv g x) : R.refAlg) : Matrix (Fin k) (Fin k) ℂ) =
        R.α g * ((Supported.pre x : R.refAlg) : Matrix (Fin k) (Fin k) ℂ) * (R.α g)ᴴ := by
      rw [pre_eq_of_full R hV h_vv, pre_eq_of_full R hV h_vv, cornerSlotAut_apply]
      unfold cornerSlotMat
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V Vᴴ, h_vv, Matrix.one_mul, Matrix.mul_one]
    have hc : F.compPass P sort R.ι * (R.α g ⊗ₖ (1 : Matrix Y Y ℂ)) =
        ((1 : Matrix Y Y ℂ) ⊗ₖ R.α g) * F.compPass P sort R.ι := slotAct_pass R P g
    have conj : ∀ T : Matrix (Fin k) (Fin k) ℂ,
        openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (R.α g * T * (R.α g)ᴴ) *
          (R.α g ⊗ₖ (1 : Matrix Y Y ℂ)) =
        (R.α g ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) T := by
      intro T
      have h := openedRight_conj (slotAct_adj_mul R g) (R.α_unitary g) (slotAct_mul_hom R g) (slotAct_unit R g) hc
        (R.α g * T * (R.α g)ᴴ)
      have e : (R.α g)ᴴ * (R.α g * T * (R.α g)ᴴ) * R.α g = T := by
        rw [← Matrix.mul_assoc (R.α g)ᴴ, ← Matrix.mul_assoc (R.α g)ᴴ (R.α g), slotAct_adj_mul R g, Matrix.one_mul,
          Matrix.mul_assoc, slotAct_adj_mul R g, Matrix.mul_one]
      rw [e] at h
      calc openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (R.α g * T * (R.α g)ᴴ) *
            (R.α g ⊗ₖ (1 : Matrix Y Y ℂ))
          = (R.α g ⊗ₖ (1 : Matrix Y Y ℂ)) * ((R.α g ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ *
              openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (R.α g * T * (R.α g)ᴴ) *
                (R.α g ⊗ₖ (1 : Matrix Y Y ℂ))) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kron_mul_adj (R.α_unitary g), Matrix.one_mul]
        _ = _ := by rw [h]
    have hSV : (cornerSlotMat R V g ⊗ₖ (1 : Matrix Y Y ℂ)) * (Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) =
        (Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (R.α g ⊗ₖ (1 : Matrix Y Y ℂ)) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul]
      unfold cornerSlotMat
      rw [Matrix.mul_assoc (Vᴴ * R.α g) V Vᴴ, h_vv]
      simp only [Matrix.mul_one]
    have hVS : (V ⊗ₖ (1 : Matrix Y Y ℂ)) * (cornerSlotMat R V g ⊗ₖ (1 : Matrix Y Y ℂ)) =
        (R.α g ⊗ₖ (1 : Matrix Y Y ℂ)) * (V ⊗ₖ (1 : Matrix Y Y ℂ)) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul]
      unfold cornerSlotMat
      rw [← Matrix.mul_assoc V, ← Matrix.mul_assoc V, h_vv]
      simp only [Matrix.one_mul, Matrix.mul_one]
    change (cornerSlotMat R V g ⊗ₖ (1 : Matrix Y Y ℂ)) * ((Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
        openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι)
          ((Supported.pre x : R.refAlg) : Matrix (Fin k) (Fin k) ℂ) * (V ⊗ₖ (1 : Matrix Y Y ℂ))) =
      ((Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι)
          ((Supported.pre (cornerSlotAut R hV h_vv g x) : R.refAlg) : Matrix (Fin k) (Fin k) ℂ) *
            (V ⊗ₖ (1 : Matrix Y Y ℂ))) * (cornerSlotMat R V g ⊗ₖ (1 : Matrix Y Y ℂ))
    rw [hT]
    calc (cornerSlotMat R V g ⊗ₖ (1 : Matrix Y Y ℂ)) * ((Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
          openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι)
            ((Supported.pre x : R.refAlg) : Matrix (Fin k) (Fin k) ℂ) * (V ⊗ₖ (1 : Matrix Y Y ℂ)))
        = (Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * ((R.α g ⊗ₖ (1 : Matrix Y Y ℂ)) *
            openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι)
              ((Supported.pre x : R.refAlg) : Matrix (Fin k) (Fin k) ℂ)) * (V ⊗ₖ (1 : Matrix Y Y ℂ)) := by
          simp only [← Matrix.mul_assoc]; rw [hSV]
      _ = (Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι)
            (R.α g * ((Supported.pre x : R.refAlg) : Matrix (Fin k) (Fin k) ℂ) * (R.α g)ᴴ) *
              (R.α g ⊗ₖ (1 : Matrix Y Y ℂ))) * (V ⊗ₖ (1 : Matrix Y Y ℂ)) := by rw [conj]
      _ = _ := by simp only [Matrix.mul_assoc]; rw [← hVS]

/-- **An opened carrier as a twisted correspondence** under the slot action. -/
def twistCarrier (P : F.Carrier Y) (pP : CPass R V P) :
    Twisted (cornerRefFrobenius hV) (cornerSlotAut R hV h_vv g) :=
  ⟨FO R hV hp P pP, FO R hV hp P pP, carrierTwist R hV hp h_vv g P pP⟩

variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- **The opening of a natural map of carriers commutes with the slot action.** -/
def twistCarrierHom {P : F.Carrier Y} {Q : F.Carrier Z} {f : Matrix Z Y ℂ} (hf : CodeFamily.Carrier.Hom P Q f)
    (pP : CPass R V P) (pQ : CPass R V Q) :
    twistCarrier R hV hp h_vv g P pP ⟶ twistCarrier R hV hp h_vv g Q pQ :=
  ⟨carrierHom R hV hp hf pP pQ, carrierHom R hV hp hf pP pQ, by
    change (cornerSlotMat R V g ⊗ₖ (1 : Matrix Z Z ℂ)) * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f) =
      ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f) * (cornerSlotMat R V g ⊗ₖ (1 : Matrix Y Y ℂ))
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]⟩

/-- **The comparison `F(P) ⊗ F(Q) → F(P ⊗ Q)` commutes with the slot action.** -/
theorem carrierTensor_comm (P : F.Carrier Y) (Q : F.Carrier Z) (pP : CPass R V P) (pQ : CPass R V Q)
    (pPQ : CPass R V (P.tensor Q)) :
    (carrierTwist R hV hp h_vv g (P.tensor Q) pPQ).U * mat (carrierTensorIso R P Q hV hp pP pQ pPQ).hom =
      mat (carrierTensorIso R P Q hV hp pP pQ pPQ).hom *
        ((carrierTwist R hV hp h_vv g P pP).tensor (carrierTwist R hV hp h_vv g Q pQ)).U := by
  obtain ⟨t, ht0⟩ : ∃ t : Matrix (Fin r × (Y × Z)) ((Fin r × Y) × (Fin r × Z)) ℂ,
      t = OpenedCarrierData.tensorMap (carrierData R P hV hp pP) (carrierData R Q hV hp pQ) := ⟨_, rfl⟩
  obtain ⟨E, hE0⟩ : ∃ E : Matrix ((Fin r × Y) × (Fin r × Z)) (Fin (bc (FO R hV hp P pP) (FO R hV hp Q pQ)).d) ℂ,
      E = (bc (FO R hV hp P pP) (FO R hV hp Q pQ)).E := ⟨_, rfl⟩
  obtain ⟨B, hB0⟩ : ∃ B : Matrix ((Fin r × Y) × (Fin r × Z)) ((Fin r × Y) × (Fin r × Z)) ℂ,
      B = (FO R hV hp P pP).bim.balancing (FO R hV hp Q pQ).bim (cornerRefFrobenius hV).toSeparability :=
    ⟨_, rfl⟩
  obtain ⟨W, hW0⟩ : ∃ W : Matrix ((Fin r × Y) × (Fin r × Z)) ((Fin r × Y) × (Fin r × Z)) ℂ,
      W = (cornerSlotMat R V g ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (cornerSlotMat R V g ⊗ₖ (1 : Matrix Z Z ℂ)) := ⟨_, rfl⟩
  have ht : (cornerSlotMat R V g ⊗ₖ (1 : Matrix (Y × Z) (Y × Z) ℂ)) * t = t * W := by
    rw [ht0, hW0]
    exact tensorMap_slot (carrierData R P hV hp pP) (carrierData R Q hV hp pQ) (slotAct_mul_hom R g)
      (slotAct_pass R P g) h_vv
  have hb : W * B = B * W := by
    rw [hW0, hB0]
    exact (carrierTwist R hV hp h_vv g P pP).balancing_comm (carrierTwist R hV hp h_vv g Q pQ)
      (cornerRefFrobenius hV).toSeparability
  have hE : E * Eᴴ = B := by rw [hE0, hB0]; exact (bc (FO R hV hp P pP) (FO R hV hp Q pQ)).range
  have hBE : B * E = E := by rw [hE0, hB0]; exact (bc (FO R hV hp P pP) (FO R hV hp Q pQ)).balancing_E
  have key : (cornerSlotMat R V g ⊗ₖ (1 : Matrix (Y × Z) (Y × Z) ℂ)) * (t * E) = t * E * (Eᴴ * W * E) := by
    calc (cornerSlotMat R V g ⊗ₖ (1 : Matrix (Y × Z) (Y × Z) ℂ)) * (t * E) = t * (W * (B * E)) := by
          rw [← Matrix.mul_assoc (cornerSlotMat R V g ⊗ₖ (1 : Matrix (Y × Z) (Y × Z) ℂ)) t E, ht, hBE,
            Matrix.mul_assoc]
      _ = t * (B * W * E) := by rw [← Matrix.mul_assoc W B E, hb]
      _ = _ := by rw [← hE]; simp only [Matrix.mul_assoc]
  rw [ht0, hE0, hW0] at key
  exact key

/-- **The comparison `F(P) ⊗ F(Q) → F(P ⊗ Q)` as a map of twisted correspondences.** -/
def twistCarrierTensor (P : F.Carrier Y) (Q : F.Carrier Z) (pP : CPass R V P) (pQ : CPass R V Q)
    (pPQ : CPass R V (P.tensor Q)) :
    twistCarrier R hV hp h_vv g P pP ⊗ twistCarrier R hV hp h_vv g Q pQ ⟶
      twistCarrier R hV hp h_vv g (P.tensor Q) pPQ :=
  ⟨(carrierTensorIso R P Q hV hp pP pQ pPQ).hom, (carrierTensorIso R P Q hV hp pP pQ pPQ).hom,
    carrierTensor_comm R hV hp h_vv g P Q pP pQ pPQ⟩

end Resolution

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.OuterOpening

open CategoryTheory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F) {r : ℕ}
  {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (h_vv : V * Vᴴ = 1)

end SymPlGH.Evaluation.Odd.OuterOpening

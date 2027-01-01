module

public import SymPlGH.Evaluation.Odd.Fine.CornerSlotAut
public import SymPlGH.Evaluation.Odd.Chains.KronCol
public import SymPlGH.Evaluation.Odd.Chains.BimTwist

@[expose] public section

attribute [local simp] Function.swap

/-!
# The units of the slot lines in the outer bimodule of the corner (Section 44)

Lemma 13.27 (the bimodule maps `π_g = m(I ⊗ α_g) : E → L_g` have `π_g π_h^* = [g = h] I` and
`∑_g π_g^* π_g = I`) and Section 44 (the columns of the slot parts sum to `j(σ)` since `π_g(η ⊗ η) = η`
and `∑_g π_g^* π_g = I`).

At a slot resolution `R`, in the coordinates of the reference:

* `SlotResolution.comulUnit`, `SlotResolution.comul`: the coefficients of `m^* η` and `m^* w`; left multiplication
  of the first factor and right multiplication of the second factor both move `m^* η` to `m^* w`
  (`leftAction_mul_comulUnit`, `comulUnit_mul_frobRight`, the Frobenius law with the unit law);
* `SlotResolution.slotCoeff`: **the coefficients of `π_g^* η`**, `(m (1 ⊗ α_g))ᴴ η`, the coefficients of `m^* η`
  with `α_g^{-1}` on the second factor (`slotCoeff_eq`); they satisfy `L_{α_g z} C_g = C_g R_zᵀ`
  (`slotCoeff_twist`) and sum to those of `η ⊗ η` (`sum_slotCoeff`, from `π_g(η ⊗ η) = η`, `compPi_mulVec_unit`).

At coordinates `V` of the full corner (`V Vᴴ = 1`):

* `cornerPoint`: a point `x` of the reference read in the corner, `Vᴴ L_x V`, linear, onto the corner
  (`exists_cornerPoint`) and injective (`cornerPoint_injective`), multiplying as the reference (`cornerPoint_mul`),
  taking the unit to `1` (`cornerPoint_unit`), the adjoint to the point adjoint (`star_cornerPoint`), and moved by the
  slot action as the points (`cornerSlotAut_cornerPoint`);
* `cornerRefFrobenius_τ_cornerPoint`: **the trace of the corner at a point is the unit value**, `τ(Vᴴ L_x V) = ηᴴ x`
  (the standard form of the reference); so the points of the basis columns are orthonormal for the trace form of the
  corner (`cornerPoint_orthonormal`) and expand each of its elements (`cornerPoint_span`);
* `cornerTensor`: a matrix of coefficients read in `K ⊗ K`, on which right multiplication of the second factor is
  `C ↦ C R_zᵀ` and left multiplication of the first factor is `C ↦ L_w C`;
* `slotUnit g = π_g^* η ∈ K ⊗ K`: **twisted by the slot action**, `e_g (1 ⊗ k) = (a_g(k) ⊗ 1) e_g`
  (`slotUnit_twist`), and **resolving the unit**, `∑_g e_g = 1 ⊗ 1` (`sum_slotUnit`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily.SlotResolution

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- **The comultiplied unit** `m^* η` of the reference: its coefficient at `δ_a ⊗ δ_t`. -/
def comulUnit : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun a t => ∑ i, star (F.compMulOf sort R.ι i (a, t)) * R.unitCol i ()

/-- **The comultiplication** `m^* w` of a point of the reference: its coefficient at `δ_a ⊗ δ_t`. -/
def comul (w : Matrix (Fin k) Unit ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun a t => ∑ s, w s () * star (F.compMulOf sort R.ι s (a, t))

/-- **Left multiplication of the first factor takes `m^* η` to `m^* w`** (the Frobenius law and the right unit law):
`(L_w ⊗ 1) m^* η = m^* w`. -/
theorem leftAction_mul_comulUnit (w : Matrix (Fin k) Unit ℂ) :
    frobeniusLeftAction (F.compMulOf sort R.ι) w * R.comulUnit = R.comul w := by
  ext a t
  have key : ∀ s, ∑ a', F.compMulOf sort R.ι a (s, a') * R.comulUnit a' t = star (F.compMulOf sort R.ι s (a, t)) := by
    intro s
    have fr : ∀ i, ∑ a', F.compMulOf sort R.ι a (s, a') * star (F.compMulOf sort R.ι i (a', t)) =
        ∑ t', star (F.compMulOf sort R.ι t' (a, t)) * F.compMulOf sort R.ι t' (s, i) := fun i => by
      simpa only [conjTranspose_apply] using R.compMulOf_frobenius a t s i
    calc ∑ a', F.compMulOf sort R.ι a (s, a') * R.comulUnit a' t
        = ∑ i, R.unitCol i () * ∑ a', F.compMulOf sort R.ι a (s, a') * star (F.compMulOf sort R.ι i (a', t)) := by
          simp only [comulUnit, of_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ t', star (F.compMulOf sort R.ι t' (a, t)) * ∑ i, R.unitCol i () * F.compMulOf sort R.ι t' (s, i) := by
          simp only [fr, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = star (F.compMulOf sort R.ι s (a, t)) := by
          simp only [unitCol, of_apply, R.compMulOf_mul_unit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true]
  calc (frobeniusLeftAction (F.compMulOf sort R.ι) w * R.comulUnit) a t
      = ∑ s, w s () * ∑ a', F.compMulOf sort R.ι a (s, a') * R.comulUnit a' t := by
        simp only [Matrix.mul_apply, SymPlGH.Evaluation.Odd.Structure.frobeniusLeftAction_apply, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = R.comul w a t := by simp only [key, comul, of_apply]

/-- **Right multiplication of the second factor takes `m^* η` to `m^* z`** (the adjoint Frobenius law and the left
unit law): `(1 ⊗ R_z) m^* η = m^* z`. -/
theorem comulUnit_mul_frobRight (z : Matrix (Fin k) Unit ℂ) :
    R.comulUnit * (frobRight (F.compMulOf sort R.ι) z)ᵀ = R.comul z := by
  ext a j
  have key : ∀ s, ∑ t', R.comulUnit a t' * F.compMulOf sort R.ι j (t', s) = star (F.compMulOf sort R.ι s (a, j)) := by
    intro s
    have fr : ∀ i, ∑ t', star (F.compMulOf sort R.ι i (a, t')) * F.compMulOf sort R.ι j (t', s) =
        ∑ t', F.compMulOf sort R.ι t' (i, s) * star (F.compMulOf sort R.ι t' (a, j)) := fun i => by
      have h := congrArg star (R.compMulOf_frobenius i s a j)
      simpa only [star_sum, star_mul', conjTranspose_apply, star_star] using h
    calc ∑ t', R.comulUnit a t' * F.compMulOf sort R.ι j (t', s)
        = ∑ i, R.unitCol i () * ∑ t', star (F.compMulOf sort R.ι i (a, t')) * F.compMulOf sort R.ι j (t', s) := by
          simp only [comulUnit, of_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ t', star (F.compMulOf sort R.ι t' (a, j)) * ∑ i, R.unitCol i () * F.compMulOf sort R.ι t' (i, s) := by
          simp only [fr, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = star (F.compMulOf sort R.ι s (a, j)) := by
          simp only [unitCol, of_apply, R.compMulOf_unit_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true]
  calc (R.comulUnit * (frobRight (F.compMulOf sort R.ι) z)ᵀ) a j
      = ∑ s, z s () * ∑ t', R.comulUnit a t' * F.compMulOf sort R.ι j (t', s) := by
        simp only [Matrix.mul_apply, transpose_apply, frobRight, of_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = R.comul z a j := by simp only [key, comul, of_apply]

/-- **The coefficients of `π_g^* η`** (Lemma 13.27): the coefficient at `δ_a ⊗ δ_b` of `(m (1 ⊗ α_g))ᴴ η`. -/
def slotCoeff (g : SlotPerm (F.slotCount sort)) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun a b => ((F.compPi sort R.ι R.α g)ᴴ *ᵥ F.compUnit sort R.ι) (a, b)

/-- `π_g^* η = (1 ⊗ α_gᴴ) m^* η`. -/
theorem slotCoeff_eq (g : SlotPerm (F.slotCount sort)) : R.slotCoeff g = R.comulUnit * ((R.α g)ᴴ)ᵀ := by
  ext a b
  simp only [slotCoeff, comulUnit, unitCol, CodeFamily.compUnit, of_apply, mulVec, dotProduct, conjTranspose_apply,
    CodeFamily.compPi, CodeFamily.compMul_eq_compMulOf, Matrix.mul_apply, transpose_apply, star_sum, star_mul',
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **`π_g^* η` is twisted by the slot action** (Lemma 13.27, `π_g` a bimodule map onto `L_g`), in coordinates:
`(L_{α_g z} ⊗ 1) π_g^* η = (1 ⊗ R_z) π_g^* η`. -/
theorem slotCoeff_twist (g : SlotPerm (F.slotCount sort)) (z : Matrix (Fin k) Unit ℂ) :
    frobeniusLeftAction (F.compMulOf sort R.ι) (R.α g * z) * R.slotCoeff g =
      R.slotCoeff g * (frobRight (F.compMulOf sort R.ι) z)ᵀ := by
  have e : (R.α g)ᴴ * (R.α g * z) = z := by rw [← Matrix.mul_assoc, slotAct_adj_mul R g, Matrix.one_mul]
  have h := frobRight_conj (slotAct_adj_mul R g) (R.α_unitary g) (slotAct_mul_hom R g) (R.α g * z)
  rw [e] at h
  have conj : (R.α g)ᴴ * frobRight (F.compMulOf sort R.ι) (R.α g * z) =
      frobRight (F.compMulOf sort R.ι) z * (R.α g)ᴴ := by
    calc (R.α g)ᴴ * frobRight (F.compMulOf sort R.ι) (R.α g * z)
        = (R.α g)ᴴ * frobRight (F.compMulOf sort R.ι) (R.α g * z) * (R.α g * (R.α g)ᴴ) := by
          rw [R.α_unitary g, Matrix.mul_one]
      _ = (R.α g)ᴴ * frobRight (F.compMulOf sort R.ι) (R.α g * z) * R.α g * (R.α g)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = frobRight (F.compMulOf sort R.ι) z * (R.α g)ᴴ := by rw [h]
  rw [slotCoeff_eq, ← Matrix.mul_assoc, leftAction_mul_comulUnit, ← comulUnit_mul_frobRight, Matrix.mul_assoc,
    ← Matrix.transpose_mul, conj, Matrix.transpose_mul, Matrix.mul_assoc]

/-- **`π_g(η ⊗ η) = η`** Section 44: `α_g` fixes the unit, and the unit is the unit of the product. -/
theorem compPi_mulVec_unit (g : SlotPerm (F.slotCount sort)) :
    F.compPi sort R.ι R.α g *ᵥ (fun p : Fin k × Fin k => F.compUnit sort R.ι p.1 * F.compUnit sort R.ι p.2) =
      F.compUnit sort R.ι := by
  have hα : ∀ t, ∑ b, R.α g t b * F.compUnit sort R.ι b = F.compUnit sort R.ι t := fun t => congrFun (R.α_unit g) t
  have h1 : ∀ i a t, ∑ b, F.compMulOf sort R.ι i (a, t) * R.α g t b *
      (F.compUnit sort R.ι a * F.compUnit sort R.ι b) =
      F.compUnit sort R.ι a * F.compMulOf sort R.ι i (a, t) * F.compUnit sort R.ι t := by
    intro i a t
    rw [← hα t, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  ext i
  calc (F.compPi sort R.ι R.α g *ᵥ fun p => F.compUnit sort R.ι p.1 * F.compUnit sort R.ι p.2) i
      = ∑ a, ∑ t, F.compUnit sort R.ι a * F.compMulOf sort R.ι i (a, t) * F.compUnit sort R.ι t := by
        simp only [mulVec, dotProduct, CodeFamily.compPi, of_apply, Fintype.sum_prod_type,
          CodeFamily.compMul_eq_compMulOf, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => h1 i a t
    _ = ∑ t, (∑ a, F.compUnit sort R.ι a * F.compMulOf sort R.ι i (a, t)) * F.compUnit sort R.ι t := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ = F.compUnit sort R.ι i := by
        simp only [CodeFamily.compUnit, R.compMulOf_unit_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]

/-- **The coefficients of the `π_g^* η` sum to those of `η ⊗ η`** (Section 44: `π_g(η ⊗ η) = η` and
`∑_g π_g^* π_g = I`). -/
theorem sum_slotCoeff : ∑ g, R.slotCoeff g = Matrix.of fun a b => R.unitCol a () * R.unitCol b () := by
  set uu : Fin k × Fin k → ℂ := fun p => F.compUnit sort R.ι p.1 * F.compUnit sort R.ι p.2 with huu
  have h : ∑ g, (F.compPi sort R.ι R.α g)ᴴ *ᵥ F.compUnit sort R.ι = uu := by
    calc ∑ g, (F.compPi sort R.ι R.α g)ᴴ *ᵥ F.compUnit sort R.ι
        = ∑ g, (F.compPi sort R.ι R.α g)ᴴ *ᵥ (F.compPi sort R.ι R.α g *ᵥ uu) := by
          simp only [huu, R.compPi_mulVec_unit]
      _ = (∑ g, (F.compPi sort R.ι R.α g)ᴴ * F.compPi sort R.ι R.α g) *ᵥ uu := by
          rw [Matrix.sum_mulVec]
          simp only [Matrix.mulVec_mulVec]
      _ = uu := by rw [R.pi_complete, Matrix.one_mulVec]
  ext a b
  have e := congrFun h (a, b)
  simp only [Finset.sum_apply] at e
  rw [Matrix.sum_apply]
  simp only [slotCoeff, of_apply]
  rw [e, huu]
  rfl

end SymPlGH.Evaluation.Frames.CodeFamily.SlotResolution

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames TensorProduct
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (h_vv : V * Vᴴ = 1)

/-- **A point of the reference read in the corner**: `x ↦ Vᴴ L_x V`. -/
def cornerPoint : Matrix (Fin k) Unit ℂ →ₗ[ℂ] cornerAlg hV where
  toFun x := ⟨Vᴴ * frobeniusLeftAction (F.compMulOf sort R.ι) x * V,
    (mem_cornerAlg hV).mpr ⟨_, frobeniusLeftAction_intertwines _ x R.specialDaggerFrobenius.assoc, rfl⟩⟩
  map_add' x y := Subtype.ext (by
    change Vᴴ * frobeniusLeftAction (F.compMulOf sort R.ι) (x + y) * V =
      Vᴴ * frobeniusLeftAction (F.compMulOf sort R.ι) x * V + Vᴴ * frobeniusLeftAction (F.compMulOf sort R.ι) y * V
    have e : frobeniusLeftAction (F.compMulOf sort R.ι) (x + y) =
        frobeniusLeftAction (F.compMulOf sort R.ι) x + frobeniusLeftAction (F.compMulOf sort R.ι) y := by
      ext i j
      simp only [Structure.frobeniusLeftAction_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    rw [e, Matrix.mul_add, Matrix.add_mul])
  map_smul' c x := Subtype.ext (by
    change Vᴴ * frobeniusLeftAction (F.compMulOf sort R.ι) (c • x) * V =
      c • (Vᴴ * frobeniusLeftAction (F.compMulOf sort R.ι) x * V)
    have e : frobeniusLeftAction (F.compMulOf sort R.ι) (c • x) = c • frobeniusLeftAction (F.compMulOf sort R.ι) x := by
      ext i j
      simp only [Structure.frobeniusLeftAction_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e, Matrix.mul_smul, Matrix.smul_mul])

/-- The corner point of `x` is the compressed left action of `x`. -/
theorem cornerPoint_coe (x : Matrix (Fin k) Unit ℂ) :
    ((cornerPoint R hV x : cornerAlg hV) : Matrix (Fin r) (Fin r) ℂ) =
      Vᴴ * frobeniusLeftAction (F.compMulOf sort R.ι) x * V := rfl

/-- A point expanded in the basis columns. -/
theorem cornerPoint_expand (x : Matrix (Fin k) Unit ℂ) :
    cornerPoint R hV x = ∑ a, x a () • cornerPoint R hV (Chains.basisCol a) := by
  have e : x = ∑ a, x a () • Chains.basisCol a := by
    ext i u
    simp only [Matrix.sum_apply, Matrix.smul_apply, Chains.basisCol, of_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  conv_lhs => rw [e]
  rw [map_sum]
  simp only [map_smul]

include h_vv in
/-- **The points multiply as the reference**: `(Vᴴ L_x V)(Vᴴ L_y V) = Vᴴ L_(x y) V`. -/
theorem cornerPoint_mul (x y : Matrix (Fin k) Unit ℂ) :
    cornerPoint R hV x * cornerPoint R hV y = cornerPoint R hV (frobeniusLeftAction (F.compMulOf sort R.ι) x * y) := by
  apply Subtype.ext
  change Vᴴ * frobeniusLeftAction (F.compMulOf sort R.ι) x * V *
      (Vᴴ * frobeniusLeftAction (F.compMulOf sort R.ι) y * V) =
    Vᴴ * frobeniusLeftAction (F.compMulOf sort R.ι) (frobeniusLeftAction (F.compMulOf sort R.ι) x * y) * V
  rw [leftAction_leftAction R.specialDaggerFrobenius]
  calc Vᴴ * frobeniusLeftAction (F.compMulOf sort R.ι) x * V *
        (Vᴴ * frobeniusLeftAction (F.compMulOf sort R.ι) y * V)
      = Vᴴ * frobeniusLeftAction (F.compMulOf sort R.ι) x * (V * Vᴴ) *
          frobeniusLeftAction (F.compMulOf sort R.ι) y * V := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h_vv, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- **The unit of the reference is the unit of the corner.** -/
theorem cornerPoint_unit : cornerPoint R hV R.unitCol = 1 := by
  apply Subtype.ext
  change Vᴴ * frobeniusLeftAction (F.compMulOf sort R.ι) R.unitCol * V = 1
  rw [show frobeniusLeftAction (F.compMulOf sort R.ι) R.unitCol = 1 from R.specialDaggerFrobenius.leftUnit,
    Matrix.mul_one, hV.iso]

include h_vv in
/-- **The slot action moves the points as the reference**: `a_g(Vᴴ L_x V) = Vᴴ L_(α_g x) V`. -/
theorem cornerSlotAut_cornerPoint (g : SlotPerm (F.slotCount sort)) (x : Matrix (Fin k) Unit ℂ) :
    cornerSlotAut R hV h_vv g (cornerPoint R hV x) = cornerPoint R hV (R.α g * x) := by
  apply Subtype.ext
  rw [cornerSlotAut_apply, cornerPoint_coe, cornerPoint_coe, cornerSlotMat_conj R h_vv,
    leftAction_conj (R.α_unitary g) (slotAct_mul_hom R g)]

/-- **Every element of the corner is a point**: `y = Vᴴ T V` with `T = L_(T η)`. -/
theorem exists_cornerPoint (y : cornerAlg hV) : ∃ x, cornerPoint R hV x = y := by
  obtain ⟨T, hT, hy⟩ := (mem_cornerAlg hV).mp y.2
  refine ⟨T * R.unitCol, Subtype.ext ?_⟩
  rw [cornerPoint_coe, ← IntertwinesRightProduct.eq_leftAction R.specialDaggerFrobenius.leftUnit (Matrix.mul_one T) hT,
    hy]

include h_vv in
/-- **The points are injective at the full corner**: `V (Vᴴ L_x V) Vᴴ = L_x` and `L_x η = x`. -/
theorem cornerPoint_injective : Function.Injective (cornerPoint R hV) := by
  intro x y h
  have hL : ∀ z, V * (Vᴴ * frobeniusLeftAction (F.compMulOf sort R.ι) z * V) * Vᴴ =
      frobeniusLeftAction (F.compMulOf sort R.ι) z := fun z => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h_vv, Matrix.one_mul, Matrix.mul_assoc, h_vv, Matrix.mul_one]
  have h' := congrArg (fun w : cornerAlg hV => V * (w : Matrix (Fin r) (Fin r) ℂ) * Vᴴ) h
  simp only [cornerPoint_coe, hL] at h'
  rw [← leftAction_unit R.specialDaggerFrobenius x, h', leftAction_unit R.specialDaggerFrobenius y]

/-- **The adjoint of a point is the point of the point adjoint**: `(Vᴴ L_x V)ᴴ = Vᴴ L_(x♯) V`. -/
theorem star_cornerPoint (x : Matrix (Fin k) Unit ℂ) :
    star (cornerPoint R hV x) =
      cornerPoint R hV (frobeniusPointAdjoint (F.compMulOf sort R.ι) R.unitCol x) := by
  apply Subtype.ext
  change star (Vᴴ * frobeniusLeftAction (F.compMulOf sort R.ι) x * V) =
    Vᴴ * frobeniusLeftAction (F.compMulOf sort R.ι) (frobeniusPointAdjoint (F.compMulOf sort R.ι) R.unitCol x) * V
  rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    leftAction_conjTranspose R.specialDaggerFrobenius, Matrix.mul_assoc]

include h_vv in
/-- **The trace of the corner at a point is the unit value** (the standard form of the reference):
`τ(Vᴴ L_x V) = ηᴴ x`. Both are the trace of the left multiplication by `x`: `τ` is the trace of the left
multiplication of the corner in its orthonormal basis (`∑ b_i² = 1`), and the points of the basis columns are a second
basis of the corner, in which the left multiplication by the point of `x` is `L_x`. -/
theorem cornerRefFrobenius_τ_cornerPoint (x : Matrix (Fin k) Unit ℂ) :
    (cornerRefFrobenius hV).τ (cornerPoint R hV x) = (R.unitColᴴ * x) () () := by
  set F₀ := cornerRefFrobenius hV
  choose q hq using fun i => exists_cornerPoint R hV (F₀.b i)
  have hQP : ∀ a c, ∑ i, F₀.τ (F₀.b i * cornerPoint R hV (Chains.basisCol a)) * q i c () =
      Chains.basisCol a c () := by
    intro a c
    have h : ∑ i, F₀.τ (F₀.b i * cornerPoint R hV (Chains.basisCol a)) • q i = Chains.basisCol a := by
      apply cornerPoint_injective R hV h_vv
      rw [map_sum]
      simp only [map_smul, hq]
      exact F₀.expand _
    have e := congrFun (congrFun h c) ()
    rw [Matrix.sum_apply] at e
    simpa only [Matrix.smul_apply, smul_eq_mul] using e
  have htr : F₀.τ (cornerPoint R hV x) = ∑ i, F₀.τ (F₀.b i * (cornerPoint R hV x * F₀.b i)) :=
    (Chains.RefFrobenius.trace_leftMat F₀ _).symm
  rw [R.unitValue_eq_leftTrace, htr]
  calc ∑ i, F₀.τ (F₀.b i * (cornerPoint R hV x * F₀.b i))
      = ∑ i, ∑ a, (frobeniusLeftAction (F.compMulOf sort R.ι) x * q i) a () *
          F₀.τ (F₀.b i * cornerPoint R hV (Chains.basisCol a)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← hq i, cornerPoint_mul R hV h_vv,
          cornerPoint_expand R hV (frobeniusLeftAction (F.compMulOf sort R.ι) x * q i), hq i]
        rw [Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_smul_comm, map_smul, smul_eq_mul]
    _ = ∑ a, ∑ c, frobeniusLeftAction (F.compMulOf sort R.ι) x a c *
          ∑ i, F₀.τ (F₀.b i * cornerPoint R hV (Chains.basisCol a)) * q i c () := by
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by ring
    _ = (frobeniusLeftAction (F.compMulOf sort R.ι) x).trace := by
        simp only [hQP]
        simp only [Chains.basisCol, of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true, Matrix.trace, Matrix.diag_apply]

include h_vv in
/-- **The points of the basis columns are orthonormal for the trace form of the corner**: `τ(x_aᴴ x_c) = [a = c]`,
since `τ(x_aᴴ x_c) = ηᴴ L_aᴴ δ_c = (L_a η)ᴴ δ_c`. -/
theorem cornerPoint_orthonormal (a c : Fin k) :
    (cornerRefFrobenius hV).τ (star (cornerPoint R hV (Chains.basisCol a)) * cornerPoint R hV (Chains.basisCol c)) =
      if a = c then 1 else 0 := by
  rw [star_cornerPoint, cornerPoint_mul R hV h_vv, cornerRefFrobenius_τ_cornerPoint R hV h_vv,
    ← leftAction_conjTranspose R.specialDaggerFrobenius, ← Matrix.mul_assoc, ← conjTranspose_mul,
    leftAction_unit R.specialDaggerFrobenius, Matrix.mul_apply, Finset.sum_eq_single a]
  · simp [Chains.basisCol]
  · intro i _ hi
    simp [Chains.basisCol, hi]
  · simp

include h_vv in
/-- **The points of the basis columns expand every element of the corner in its trace form**:
`y = ∑_a τ(x_aᴴ y) x_a`. -/
theorem cornerPoint_span (y : cornerAlg hV) :
    ∑ a, (cornerRefFrobenius hV).τ (star (cornerPoint R hV (Chains.basisCol a)) * y) •
      cornerPoint R hV (Chains.basisCol a) = y := by
  obtain ⟨x, rfl⟩ := exists_cornerPoint R hV y
  conv_rhs => rw [cornerPoint_expand R hV x]
  refine Finset.sum_congr rfl fun a _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  rw [cornerPoint_expand R hV x, Finset.mul_sum, map_sum]
  simp only [mul_smul_comm, map_smul, smul_eq_mul, cornerPoint_orthonormal R hV h_vv, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **A matrix of coefficients read in `K ⊗ K`**: `∑_{a b} C_{ab} x_a ⊗ x_b`, for the points `x_a` of the basis
columns. -/
def cornerTensor : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] cornerAlg hV ⊗[ℂ] cornerAlg hV where
  toFun C := ∑ a, ∑ b, C a b • (cornerPoint R hV (Chains.basisCol a) ⊗ₜ cornerPoint R hV (Chains.basisCol b))
  map_add' C C' := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c C := by simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- The corner tensor of a matrix `C` is the sum over rows of the tensors of the corner points of
    the basis and of the rows of `C`. -/
theorem cornerTensor_rows (C : Matrix (Fin k) (Fin k) ℂ) :
    cornerTensor R hV C =
      ∑ a, cornerPoint R hV (Chains.basisCol a) ⊗ₜ cornerPoint R hV (Matrix.of fun b (_ : Unit) => C a b) := by
  change ∑ a, ∑ b, C a b • (cornerPoint R hV (Chains.basisCol a) ⊗ₜ cornerPoint R hV (Chains.basisCol b)) = _
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cornerPoint_expand R hV (Matrix.of fun b (_ : Unit) => C a b), tmul_sum]
  simp only [of_apply, tmul_smul]

/-- The corner tensor as a sum over columns. -/
theorem cornerTensor_cols (C : Matrix (Fin k) (Fin k) ℂ) :
    cornerTensor R hV C =
      ∑ b, cornerPoint R hV (Matrix.of fun a (_ : Unit) => C a b) ⊗ₜ cornerPoint R hV (Chains.basisCol b) := by
  change ∑ a, ∑ b, C a b • (cornerPoint R hV (Chains.basisCol a) ⊗ₜ cornerPoint R hV (Chains.basisCol b)) = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [cornerPoint_expand R hV (Matrix.of fun a (_ : Unit) => C a b), sum_tmul]
  simp only [of_apply, smul_tmul']

include h_vv in
/-- **Right multiplication of the second factor**: `(∑ C_{ab} x_a ⊗ x_b)(1 ⊗ x_z) = ∑ (C R_zᵀ)_{ab} x_a ⊗ x_b`. -/
theorem map_mulRight_cornerTensor (z : Matrix (Fin k) Unit ℂ) (C : Matrix (Fin k) (Fin k) ℂ) :
    TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ (cornerPoint R hV z)) (cornerTensor R hV C) =
      cornerTensor R hV (C * (frobRight (F.compMulOf sort R.ι) z)ᵀ) := by
  rw [cornerTensor_rows, cornerTensor_rows, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : frobRight (F.compMulOf sort R.ι) z * (Matrix.of fun b (_ : Unit) => C a b) =
      Matrix.of fun b (_ : Unit) => (C * (frobRight (F.compMulOf sort R.ι) z)ᵀ) a b := by
    ext b u
    simp only [Matrix.mul_apply, transpose_apply, of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mulRight_apply, cornerPoint_mul R hV h_vv,
    leftAction_mul_eq_frobRight_mul, e]

include h_vv in
/-- **Left multiplication of the first factor**: `(x_w ⊗ 1)(∑ C_{ab} x_a ⊗ x_b) = ∑ (L_w C)_{ab} x_a ⊗ x_b`. -/
theorem map_mulLeft_cornerTensor (w : Matrix (Fin k) Unit ℂ) (C : Matrix (Fin k) (Fin k) ℂ) :
    TensorProduct.map (LinearMap.mulLeft ℂ (cornerPoint R hV w)) LinearMap.id (cornerTensor R hV C) =
      cornerTensor R hV (frobeniusLeftAction (F.compMulOf sort R.ι) w * C) := by
  rw [cornerTensor_cols, cornerTensor_cols, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : frobeniusLeftAction (F.compMulOf sort R.ι) w * (Matrix.of fun a (_ : Unit) => C a b) =
      Matrix.of fun a (_ : Unit) => (frobeniusLeftAction (F.compMulOf sort R.ι) w * C) a b := by
    ext a u
    simp only [Matrix.mul_apply, of_apply]
  rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mulLeft_apply, cornerPoint_mul R hV h_vv, e]

/-- The coefficients of `η ⊗ η` read in `K ⊗ K` are `1 ⊗ 1`. -/
theorem cornerTensor_unit :
    cornerTensor R hV (Matrix.of fun a b => R.unitCol a () * R.unitCol b ()) = 1 ⊗ₜ 1 := by
  have hrow : ∀ a, (Matrix.of fun b (_ : Unit) => (Matrix.of fun a b => R.unitCol a () * R.unitCol b ()) a b) =
      R.unitCol a () • R.unitCol := fun a => by
    ext b u
    simp only [of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [cornerTensor_rows, ← cornerPoint_unit R hV]
  simp only [hrow, map_smul, tmul_smul, smul_tmul']
  rw [← sum_tmul, ← cornerPoint_expand]

/-- **`π_g^* η` in `K ⊗ K`** (Lemma 13.27): the element of the outer bimodule of the corner at the unit of the line of
the slot permutation `g`. -/
def slotUnit (g : SlotPerm (F.slotCount sort)) : cornerAlg hV ⊗[ℂ] cornerAlg hV :=
  cornerTensor R hV (R.slotCoeff g)

include h_vv in
/-- **`π_g^* η` is twisted by the slot action** (Lemma 13.27): `e_g (1 ⊗ k) = (a_g(k) ⊗ 1) e_g` for every `k` of the
corner, so its slot parts are vectors of the line of `g`. -/
theorem slotUnit_twist (g : SlotPerm (F.slotCount sort)) (y : cornerAlg hV) :
    TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ y) (slotUnit R hV g) =
      TensorProduct.map (LinearMap.mulLeft ℂ (cornerSlotAut R hV h_vv g y)) LinearMap.id (slotUnit R hV g) := by
  obtain ⟨z, rfl⟩ := exists_cornerPoint R hV y
  rw [cornerSlotAut_cornerPoint R hV h_vv, slotUnit, map_mulRight_cornerTensor R hV h_vv,
    map_mulLeft_cornerTensor R hV h_vv, R.slotCoeff_twist]

/-- **The units of the slot lines resolve the unit** (Section 44: `π_g(η ⊗ η) = η` and `∑_g π_g^* π_g = I`):
`∑_g e_g = 1 ⊗ 1`. -/
theorem sum_slotUnit : ∑ g, slotUnit R hV g = 1 ⊗ₜ 1 := by
  simp only [slotUnit]
  rw [← map_sum, R.sum_slotCoeff, cornerTensor_unit]

end SymPlGH.Evaluation.Odd.Fine

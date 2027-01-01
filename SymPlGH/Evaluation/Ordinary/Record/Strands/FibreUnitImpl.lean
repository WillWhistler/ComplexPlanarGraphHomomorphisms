module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreLinePass
public import SymPlGH.Evaluation.Ordinary.Record.Strands.UnitImplCoeffs
public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.SiteBasis

/-!
# The implementer of an isomorphism of neutral fibres on matrix-unit vectors

See Lemma 17.19.

Let `x_{ipq}` be matrix-unit vectors of the fibre of `N` at every label (`VecUnits`) whose combinations `chart X = Σ
X_{ipq} x_{ipq}` are all of the fibre and independent (`chart` bijective). The chart is then a star algebra isomorphism
from the sum of the blocks `BlockAlg Blk B` onto the fibre (`chart_mul`, `chart_one`, `chart_star`). A linear bijection
of the fibres at two labels that is multiplicative, unital and preserves the star is read through the two charts as a
star automorphism of the blocks, whose implementer (`blockAutImpl`) carries the units at the first label to the units at
the second (`exists_unitImpl_of_iso`); the same holds for injective charts and an injective map carrying the span of the
units into the span (`exists_unitImpl_of_injective`): `φ x_{ipq} = Σ_{rs} W_{rp} W⁻¹_{qs} x_{blk i, rs}`. When the units
have the degrees `π_{ip} + π_{iq}` and `φ` is even, the implementer is homogeneous: `W_{rp} W⁻¹_{qs} ≠ 0` only if
`π_{blk i, r} + π_{ip} = π_{blk i, s} + π_{iq}`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open SymPlGH.Evaluation.Ordinary.TypedRecord (UnitImpl BlockAlg blockAutImpl blockAutImpl_spec)
open RegularFermionFibre (relTensorVec_smul_left relTensorVec_smul_right)
open scoped Matrix Kronecker BigOperators

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {N : Word L} {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}

/-! ## Bilinearity of the product -/

/-- The vector product is linear in its left argument. -/
theorem vecProd_sum_smul_left (m : R.Fam (.tensor N N) N) {a b c : Lab} {κ : Type} [Fintype κ]
    (w : κ → ℂ) (u : κ → R.Idx N a b → ℂ) (v : R.Idx N b c → ℂ) :
    R.vecProd m (∑ k, w k • u k) v = ∑ k, w k • R.vecProd m (u k) v := by
  simp only [vecProd, RegularFermionFibre.relTensorVec_sum_left, relTensorVec_smul_left, mulVec_sum, mulVec_smul]

/-- The vector product is linear in its right argument. -/
theorem vecProd_sum_smul_right (m : R.Fam (.tensor N N) N) {a b c : Lab} {κ : Type} [Fintype κ]
    (w : κ → ℂ) (u : R.Idx N a b → ℂ) (v : κ → R.Idx N b c → ℂ) :
    R.vecProd m u (∑ k, w k • v k) = ∑ k, w k • R.vecProd m u (v k) := by
  have e : relTensorVec (I₁ := fun m => R.Idx N a m) (I₂ := fun m => R.Idx N m c) b u (∑ k, w k • v k) =
      ∑ k, w k • relTensorVec (I₁ := fun m => R.Idx N a m) (I₂ := fun m => R.Idx N m c) b u (v k) := by
    funext p
    simp only [relTensorVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    · simp
  simp only [vecProd, e, mulVec_sum, mulVec_smul]

/-- The star is conjugate-linear. -/
theorem starL_sum_smul (κ' : ∀ a : Lab, R.Idx (.tensor N N) a a → ℂ) {a b : Lab} {ι : Type} [Fintype ι]
    (w : ι → ℂ) (u : ι → R.Idx N a b → ℂ) :
    R.starL κ' (∑ k, w k • u k) = ∑ k, star (w k) • R.starL κ' (u k) := by
  funext j
  simp only [starL, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul', Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

/-! ## The chart of the units -/

/-- The entry of a family of blocks. -/
def bEnt (X : BlockAlg Blk B) (i : Blk) (p q : Fin B) : ℂ := X i p q

/-- The entries of a product of block algebra elements. -/
theorem bEnt_mul (X Y : BlockAlg Blk B) (i : Blk) (p q : Fin B) :
    bEnt (X * Y) i p q = ∑ r, bEnt X i p r * bEnt Y i r q := Matrix.mul_apply

variable (x : Blk → Fin B → Fin B → ∀ a : Lab, R.Idx N a a → ℂ)

/-- **The chart of the units at a label**: `X ↦ Σ X_{ipq} x_{ipq}`. -/
def unitChart (a : Lab) : BlockAlg Blk B →ₗ[ℂ] (R.Idx N a a → ℂ) where
  toFun X := ∑ i, ∑ p, ∑ q, bEnt X i p q • x i p q a
  map_add' X Y := by
    simp only [bEnt, Pi.add_apply, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [bEnt, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

/-- The unit chart sends a block algebra element to the combination of the matrix-unit vectors. -/
theorem unitChart_apply (a : Lab) (X : BlockAlg Blk B) :
    R.unitChart x a X = ∑ i, ∑ p, ∑ q, bEnt X i p q • x i p q a := rfl

/-- The unit chart sends a matrix unit to its vector. -/
theorem unitChart_single (a : Lab) (i : Blk) (p q : Fin B) :
    R.unitChart x a (Pi.single i (Matrix.single p q 1)) = x i p q a := by
  rw [unitChart_apply, Finset.sum_eq_single i (fun j _ hj => by simp [bEnt, hj]) (by simp)]
  rw [Finset.sum_eq_single p (fun p' _ hp => by simp [bEnt, Ne.symm hp]) (by simp)]
  rw [Finset.sum_eq_single q (fun q' _ hq => by simp [bEnt, Ne.symm hq]) (by simp)]
  simp [bEnt]

/-- The unit chart as a flat sum. -/
theorem unitChart_flat (a : Lab) (X : BlockAlg Blk B) :
    R.unitChart x a X = ∑ k : Blk × Fin B × Fin B, bEnt X k.1 k.2.1 k.2.2 • x k.1 k.2.1 k.2.2 a := by
  rw [unitChart_apply]
  simp only [Fintype.sum_prod_type]

variable {x} {μ : F.homSpan (.tensor N N) N} {η : F.homSpan .empty N}
  (hx : VecUnits (R.mulFam μ) (R.cupVec μ η) (R.unitVec η) x)

include hx in
/-- **The chart is multiplicative.** -/
theorem unitChart_mul (a : Lab) (X Y : BlockAlg Blk B) :
    R.unitChart x a (X * Y) = R.vecProd (R.mulFam μ) (R.unitChart x a X) (R.unitChart x a Y) := by
  have e : R.vecProd (R.mulFam μ) (R.unitChart x a X) (R.unitChart x a Y) =
      ∑ i, ∑ p, ∑ q, ∑ q', (bEnt X i p q * bEnt Y i q q') • x i p q' a := by
    rw [R.unitChart_flat x a X, R.unitChart_flat x a Y, R.vecProd_sum_smul_left]
    simp only [R.vecProd_sum_smul_right, hx.mul, smul_ite, smul_zero]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    rw [Finset.sum_eq_single q (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp only [true_and, ite_true, Finset.smul_sum, smul_smul]
  rw [e, unitChart_apply]
  simp only [bEnt_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
  exact Finset.sum_comm

include hx in
/-- **The chart is unital.** -/
theorem unitChart_one (a : Lab) : R.unitChart x a 1 = R.unitVec η a := by
  rw [unitChart_apply, ← hx.sum a]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single p (fun q _ hq => by simp [bEnt, Ne.symm hq]) (by simp)]
  simp [bEnt]

include hx in
/-- **The chart carries the star of the blocks to the star through the cup.** -/
theorem unitChart_star (a : Lab) (X : BlockAlg Blk B) :
    R.unitChart x a (star X) = R.starL (R.cupVec μ η) (R.unitChart x a X) := by
  rw [R.unitChart_flat x a X, R.starL_sum_smul]
  simp only [hx.starL, unitChart_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  rfl

/-! ## The implementer -/

/-- The parity of a pair of matrix indices. -/
theorem zmod2_pair_swap' {r p q s : ZMod 2} (h : r + s = p + q) : r + p = s + q := by
  have two : (2 : ZMod 2) = 0 := rfl
  linear_combination h + (p - s) * two

/-- The sign map on `ZMod 2` is injective. -/
alias sgn_injective_zmod2 := SymPlGH.Evaluation.Odd.Overlap.ShiftClock.sgn_inj

variable (par : ∀ W a b, R.Idx W a b → ZMod 2) (upar : Blk → Fin B → ZMod 2)

include hx in
/-- **A map of the neutral parts of the fibres is implemented on the units** (Section 17): an injective linear map
from the fibre at `m` to the fibre at `a`, multiplicative, unital and preserving the star, carrying the span of the
units at `m` into the span of the units at `a`, both charts injective, carries every unit to its conjugate by an
implementer, which is homogeneous when the units have the degrees `π_{ip} + π_{iq}` and the map is even. -/
theorem exists_unitImpl_of_injective (hB : 0 < B) (m a : Lab)
    (hbm : Function.Injective (R.unitChart x m)) (hba : Function.Injective (R.unitChart x a))
    (φ : (R.Idx N m m → ℂ) →ₗ[ℂ] (R.Idx N a a → ℂ)) (hφ : Function.Injective φ)
    (hrange : ∀ X, ∃ Y, φ (R.unitChart x m X) = R.unitChart x a Y)
    (hmul : ∀ y y', φ (R.vecProd (R.mulFam μ) y y') = R.vecProd (R.mulFam μ) (φ y) (φ y'))
    (hone : φ (R.unitVec η m) = R.unitVec η a)
    (hstar : ∀ y, φ (R.starL (R.cupVec μ η) y) = R.starL (R.cupVec μ η) (φ y))
    (hxpar : ∀ b i p q, gradingOp (par N b b) *ᵥ x i p q b = sgn (upar i p + upar i q) • x i p q b)
    (hφpar : ∀ y, gradingOp (par N a a) *ᵥ φ y = φ (gradingOp (par N m m) *ᵥ y)) :
    ∃ I : UnitImpl Blk B, (∀ i p q, φ (x i p q m) = I.conj (fun j r s => x j r s a) i p q) ∧
      ∀ i r p q s, I.W i r p * I.Wi i q s ≠ 0 → upar (I.blk i) r + upar i p = upar (I.blk i) s + upar i q := by
  classical
  -- the chart at `a` onto its range, and the map read through the two charts
  let ca := LinearEquiv.ofInjective (R.unitChart x a) hba
  have hmem : ∀ X, φ (R.unitChart x m X) ∈ LinearMap.range (R.unitChart x a) := fun X => by
    obtain ⟨Y, hY⟩ := hrange X
    exact ⟨Y, hY.symm⟩
  let φr : BlockAlg Blk B →ₗ[ℂ] LinearMap.range (R.unitChart x a) :=
    LinearMap.codRestrict _ (φ ∘ₗ R.unitChart x m) hmem
  let Φl : BlockAlg Blk B →ₗ[ℂ] BlockAlg Blk B := ca.symm.toLinearMap ∘ₗ φr
  have hΦ : ∀ X, R.unitChart x a (Φl X) = φ (R.unitChart x m X) := fun X => by
    have e := LinearEquiv.ofInjective_apply (R.unitChart x a) (h := hba) (ca.symm (φr X))
    rw [LinearEquiv.apply_symm_apply] at e
    exact e.symm
  have hinj : ∀ {X Y : BlockAlg Blk B}, R.unitChart x a X = R.unitChart x a Y → X = Y := fun h => hba h
  have hΦone : Φl 1 = 1 := hinj (by rw [hΦ, R.unitChart_one hx, R.unitChart_one hx, hone])
  have hΦmul : ∀ X Y, Φl (X * Y) = Φl X * Φl Y := fun X Y =>
    hinj (by rw [hΦ, R.unitChart_mul hx, R.unitChart_mul hx, hmul, hΦ, hΦ])
  have hΦbij : Function.Bijective Φl := by
    have hi : Function.Injective Φl := fun X Y h => hbm (hφ (by rw [← hΦ, ← hΦ, h]))
    exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let Φ : BlockAlg Blk B ≃ₐ[ℂ] BlockAlg Blk B :=
    AlgEquiv.ofBijective (AlgHom.ofLinearMap Φl hΦone hΦmul) hΦbij
  have hΦapp : ∀ X, Φ X = Φl X := fun _ => rfl
  have hΦstar : ∀ X, Φ (star X) = star (Φ X) := fun X =>
    hinj (by rw [hΦapp, hΦapp, hΦ, R.unitChart_star hx, R.unitChart_star hx, hstar, hΦ])
  refine ⟨blockAutImpl Φ hB hΦstar, fun i p q => ?_, fun i r p q s hne => ?_⟩
  · have h := congrArg (R.unitChart x a) (blockAutImpl_spec Φ hB hΦstar i p q)
    rw [hΦapp, hΦ, R.unitChart_single] at h
    rw [h, TypedRecord.UnitImpl.conj, TypedRecord.UnitImpl.conj, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [_root_.map_smul, R.unitChart_single]
  · -- the entries of the implementer are the entries of the image of the unit
    have hentry := congrFun (congrFun (congrFun (blockAutImpl_spec Φ hB hΦstar i p q)
      ((blockAutImpl Φ hB hΦstar).blk i)) r) s
    rw [TypedRecord.UnitImpl.conj_single_apply, ite_eq_left rfl] at hentry
    rw [← hentry] at hne
    -- the image of the unit is homogeneous of the degree `π_p + π_q`
    set Y := Φ (Pi.single i (Matrix.single p q 1)) with hY
    let Y' : BlockAlg Blk B := fun j => Matrix.of fun r s => sgn (upar j r + upar j s) * bEnt Y j r s
    have hcY' : R.unitChart x a Y' = gradingOp (par N a a) *ᵥ R.unitChart x a Y := by
      rw [unitChart_apply, unitChart_apply, mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mulVec_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mulVec_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mulVec_smul, hxpar, smul_smul]
      exact congrArg (· • x j r s a) (by simp only [Y', bEnt, Matrix.of_apply]; ring)
    have hgr : gradingOp (par N a a) *ᵥ R.unitChart x a Y =
        R.unitChart x a (sgn (upar i p + upar i q) • Y) := by
      rw [hY, hΦapp, hΦ, R.unitChart_single, hφpar, hxpar, _root_.map_smul, _root_.map_smul, hΦ, R.unitChart_single]
    have hYY := congrFun (congrFun (congrFun (hinj (hcY'.trans hgr)) ((blockAutImpl Φ hB hΦstar).blk i)) r) s
    simp only [Y', bEnt, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul] at hYY
    exact zmod2_pair_swap' (sgn_injective_zmod2 (mul_right_cancel₀ hne hYY))

end RegularFibre

end SymPlGH.Evaluation.Ordinary

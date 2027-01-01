module

public import SymPlGH.Evaluation.Odd.Structure.VacuumCentreFibre
public import SymPlGH.Algebra.SuperStar.Parts
public import SymPlGH.Algebra.SuperStar.GradingGenerator

/-!
# Blocks of dimension one: a special even Frobenius algebra with an actual diagram `G` is commutative

Lemma 15.17 (the diagram `G` and the powers rule).

* `FinSuperStarAlgebra.comm_of_powers_unitBlock`: in a special finite `*`-superalgebra whose diagram `G` (`centreG`)
  has finitely many power rays, all blocks have one dimension (`EvenBlocks.k_eq_of_powers`); an even central
  idempotent of trace one makes that dimension one, and then every vector is a combination of the block units, so the
  product is commutative.
* `map_centreDiagram_eq`: the reading of the diagram `G` of a special Frobenius algebra (`centreDiagram`) in a
  unitary super fibre is the diagram `G` of the reading of its product.
* `braided_comm_of_unitBlock`: **a special dagger Frobenius algebra of standard norm, read with trivial parity, whose
  diagram `G` has finitely many power rays in the fibre and which has a central idempotent point of trace one, is
  braided commutative**: `β ≫ m = m`, by faithfulness.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open _root_.Matrix SymPlGH.Evaluation.Frames
open scoped BigOperators Kronecker ComplexOrder

variable {A : FinSuperStarAlgebra}

/-- On a block of dimension one, the product by the block unit is a multiple of the block unit. -/
theorem EvenBlocks.mul_z_eq_smul (Z : A.EvenBlocks) (l : Fin Z.r) (hk : Z.k l = 1) (x : Fin A.N → ℂ) :
    ∃ a : ℂ, A.mul (Z.z l) x = a • Z.z l := by
  let j0 : Fin (Z.k l) := ⟨0, by omega⟩
  have hj : ∀ j : Fin (Z.k l), j = j0 := fun j => Fin.ext (by have := j.isLt; show j.val = 0; omega)
  have key : ∀ w, A.mul (Z.z l) w = ((Z.V l)ᴴ *ᵥ w) j0 • (fun i => Z.V l i j0) := by
    intro w
    rw [← leftMat_mulVec, ← Z.range l, ← mulVec_mulVec]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
    rw [Finset.sum_eq_single j0 (fun j _ hj' => absurd (hj j) hj') (by simp)]
    ring
  have hzl : Z.z l = ((Z.V l)ᴴ *ᵥ A.u) j0 • (fun i => Z.V l i j0) := by
    rw [← key, mul_one']
  have hc : ((Z.V l)ᴴ *ᵥ A.u) j0 ≠ 0 := by
    intro h
    apply Z.ne l
    rw [hzl, h, zero_smul]
  refine ⟨((Z.V l)ᴴ *ᵥ x) j0 / ((Z.V l)ᴴ *ᵥ A.u) j0, ?_⟩
  rw [key x]
  conv_rhs => rw [hzl]
  rw [smul_smul, div_mul_cancel₀ _ hc]

/-- The coordinate vectors read the columns of a matrix. -/
theorem mulVec_single_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (M *ᵥ Pi.single i 1) j = M j i := by
  simp [mulVec, dotProduct, Pi.single_apply]

/-- **A block on which the products by its unit are scalar has dimension one.** -/
theorem EvenBlocks.k_eq_one_of_scalar (Z : A.EvenBlocks) (hsp : A.m * A.mᴴ = 1) (l : Fin Z.r)
    (h : ∀ w, ∃ a : ℂ, A.mul (Z.z l) w = a • Z.z l) : Z.k l = 1 := by
  choose a ha using h
  have hcol : ∀ i j, A.leftMat (Z.z l) j i = a (Pi.single i 1) * Z.z l j := fun i j => by
    rw [show A.leftMat (Z.z l) j i = (A.leftMat (Z.z l) *ᵥ Pi.single i 1) j from (mulVec_single_apply _ i j).symm,
      leftMat_mulVec, ha, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i, a (Pi.single i 1) * Z.z l i = 1 := by
    obtain ⟨j, hj⟩ : ∃ j, Z.z l j ≠ 0 := by
      by_contra hne
      push Not at hne
      exact Z.ne l (funext hne)
    have e := congrFun (Z.idem l) j
    rw [← leftMat_mulVec] at e
    simp only [mulVec, dotProduct, hcol] at e
    have e' : Z.z l j * ∑ i, a (Pi.single i 1) * Z.z l i = Z.z l j * 1 := by
      rw [Finset.mul_sum, _root_.mul_one]
      conv_rhs => rw [← e]
      exact Finset.sum_congr rfl fun i _ => by ring
    exact mul_left_cancel₀ hj e'
  have htr : (A.leftMat (Z.z l)).trace = 1 := by
    rw [Matrix.trace, ← hsum]
    exact Finset.sum_congr rfl fun i _ => by rw [diag_apply, hcol]
  rw [trace_leftMat hsp, Z.τ_z hsp] at htr
  exact_mod_cast htr

/-- **Blocks of dimension one make the algebra even and commutative** (for Lemma 15.17): in a special finite
`*`-superalgebra whose diagram `G` has finitely many
power rays, one block of dimension one makes every block of dimension one, every vector is a combination of the
block units, so the parity is trivial and the product is commutative. -/
theorem EvenBlocks.even_comm_of_powers (Z : A.EvenBlocks) (hsp : A.m * A.mᴴ = 1) (hG : FinitePowerRays A.centreG)
    (l0 : Fin Z.r) (hk0 : Z.k l0 = 1) : A.γ = 1 ∧ ∀ x y, A.mul x y = A.mul y x := by
  have hk1 : ∀ l, Z.k l = 1 := fun l => (Z.k_eq_of_powers hsp hG l l0).trans hk0
  choose a ha using fun l w => Z.mul_z_eq_smul l (hk1 l) w
  have hx : ∀ w, w = ∑ l, a l w • Z.z l := fun w => by
    conv_lhs => rw [← one_mul' w, ← Z.sum, sum_mul]
    exact Finset.sum_congr rfl fun l _ => ha l w
  refine ⟨?_, fun x y => ?_⟩
  · have hγw : ∀ w, A.γ *ᵥ w = w := fun w => by
      conv_lhs => rw [hx w]
      rw [mulVec_sum]
      conv_rhs => rw [hx w]
      exact Finset.sum_congr rfl fun l _ => by rw [mulVec_smul, (Z.central l).1]
    ext i j
    rw [show A.γ i j = (A.γ *ᵥ Pi.single j 1) i from (mulVec_single_apply _ j i).symm, hγw]
    simp [Pi.single_apply, Matrix.one_apply]
  · rw [hx x, hx y, Z.mul_sum_sum, Z.mul_sum_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_comm]

/-- The coefficients of a central idempotent on the blocks are `0` or `1`. -/
theorem EvenBlocks.coeff_idem (Z : A.EvenBlocks) {z : Fin A.N → ℂ} {c : Fin Z.r → ℂ} (hc : z = ∑ l, c l • Z.z l)
    (hzz : A.mul z z = z) (l : Fin Z.r) : A.mul (Z.z l) z = c l • Z.z l ∧ (c l = 0 ∨ c l = 1) := by
  have hmz : ∀ l, A.mul (Z.z l) z = c l • Z.z l := fun l => by
    rw [hc, mul_sum]
    simp only [mul_smul, Z.orth, smul_ite, smul_zero]
    simp
  refine ⟨hmz l, ?_⟩
  have h2 : A.mul (Z.z l) (A.mul z z) = (c l * c l) • Z.z l := by
    rw [← mul_assoc', hmz, smul_mul, hmz, smul_smul]
  rw [hzz, hmz] at h2
  have hcl : c l * c l = c l := (smul_left_injective ℂ (Z.ne l) h2).symm
  have h : c l * (c l - 1) = 0 := by rw [_root_.mul_sub, _root_.mul_one, hcl, sub_self]
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

/-- An odd vector `o` with `- o o* = o* o` vanishes: the two traces are the squared norms of `o` and `o*`. -/
theorem eq_zero_of_odd_anticomm {o : Fin A.N → ℂ} (h : -A.mul o (A.sstar o) = A.mul (A.sstar o) o) : o = 0 := by
  have e1 : A.τ (A.mul (A.sstar o) o) = inner o o := A.τ_form o o
  have e2 : A.τ (A.mul o (A.sstar o)) = inner (A.sstar o) (A.sstar o) := by
    rw [← A.τ_form, sstar_sstar]
  have hτ : inner o o = -inner (A.sstar o) (A.sstar o) := by
    rw [← e1, ← e2, ← h, show -A.mul o (A.sstar o) = (-1 : ℂ) • A.mul o (A.sstar o) from (neg_one_smul ℂ _).symm,
      τ_smul, neg_one_mul]
  have h1 : 0 ≤ inner o o := dotProduct_star_self_nonneg o
  have h2 : 0 ≤ inner (A.sstar o) (A.sstar o) := dotProduct_star_self_nonneg _
  have h0 : inner o o = 0 := le_antisymm (by rw [hτ]; exact neg_nonpos.mpr h2) h1
  exact inner_self_eq_zero' h0

/-- **Even and commutative from a supercommutative ideal** (for Lemma 15.17): in a special finite
`*`-superalgebra whose
diagram `G` has finitely many power rays, a nonzero central idempotent `z` whose ideal `z A` is supercommutative
(`hsc`, the reading of the super flip) contains a block of dimension one, so the parity is trivial and the product is
commutative. -/
theorem even_comm_of_powers_superIdeal (hsp : A.m * A.mᴴ = 1) (hG : FinitePowerRays A.centreG)
    {z : Fin A.N → ℂ} (hz : A.EvenCentral z) (hzz : A.mul z z = z) (hz0 : z ≠ 0)
    (hsc : ∀ y y', A.mul (A.mul z y) (A.ev (A.mul z y')) + A.mul (A.γ *ᵥ A.mul z y) (A.od (A.mul z y')) =
      A.mul (A.mul z y') (A.mul z y)) :
    A.γ = 1 ∧ ∀ x y, A.mul x y = A.mul y x := by
  obtain ⟨Z⟩ := nonempty_evenBlocks A
  obtain ⟨c, hc⟩ := Z.span z hz
  obtain ⟨l0, hl0⟩ : ∃ l0, c l0 ≠ 0 := by
    by_contra h
    push Not at h
    apply hz0
    rw [hc]
    simp [h]
  have hc1 : c l0 = 1 := ((Z.coeff_idem hc hzz l0).2.resolve_left hl0)
  have hzl : A.mul z (Z.z l0) = Z.z l0 := by
    rw [(Z.central l0).2 z, (Z.coeff_idem hc hzz l0).1, hc1, one_smul]
  -- elements of the block `z_l0 A` lie in `z A`, so they supercommute
  have hin : ∀ v, A.mul z (A.mul (Z.z l0) v) = A.mul (Z.z l0) v := fun v => by rw [← mul_assoc', hzl]
  have hP : ∀ p q, A.mul (A.mul (Z.z l0) p) (A.ev (A.mul (Z.z l0) q)) +
      A.mul (A.γ *ᵥ A.mul (Z.z l0) p) (A.od (A.mul (Z.z l0) q)) =
      A.mul (A.mul (Z.z l0) q) (A.mul (Z.z l0) p) := fun p q => by
    have h := hsc (A.mul (Z.z l0) p) (A.mul (Z.z l0) q)
    rwa [hin, hin] at h
  have hγz : A.γ *ᵥ Z.z l0 = Z.z l0 := (Z.central l0).1
  have hγin : ∀ v, A.γ *ᵥ A.mul (Z.z l0) v = A.mul (Z.z l0) (A.γ *ᵥ v) := fun v => by rw [γ_mul, hγz]
  have hidl : ∀ v, A.mul (Z.z l0) (A.mul (Z.z l0) v) = A.mul (Z.z l0) v := fun v => by
    rw [← mul_assoc', Z.idem]
  refine Z.even_comm_of_powers hsp hG l0 (Z.k_eq_one_of_scalar hsp l0 fun w => ?_)
  set w' := A.mul (Z.z l0) w with hw'
  have hwl : A.mul (Z.z l0) w' = w' := by rw [hw', hidl]
  have hγwl : A.mul (Z.z l0) (A.γ *ᵥ w') = A.γ *ᵥ w' := by rw [hw', hγin, hidl]
  -- the odd part of `w'` vanishes
  have hoin : A.mul (Z.z l0) (A.od w') = A.od w' := by
    rw [od, mul_smul, FinSuperStarAlgebra.mul_sub, hwl, hγwl]
  have hγo : A.γ *ᵥ A.od w' = -A.od w' := γ_od w'
  have hso : A.mul (Z.z l0) (A.sstar (A.od w')) = A.sstar (A.od w') :=
    calc A.mul (Z.z l0) (A.sstar (A.od w')) = A.mul (A.sstar (A.od w')) (Z.z l0) :=
          ((Z.central l0).2 (A.sstar (A.od w'))).symm
      _ = A.mul (A.sstar (A.od w')) (A.sstar (Z.z l0)) := by rw [Z.sa]
      _ = A.sstar (A.mul (Z.z l0) (A.od w')) := (sstar_mul _ _).symm
      _ = A.sstar (A.od w') := by rw [hoin]
  have hγso : A.γ *ᵥ A.sstar (A.od w') = -A.sstar (A.od w') := by
    rw [γ_sstar, hγo, ← neg_one_smul ℂ (A.od w'), sstar_smul, star_neg, star_one, neg_one_smul]
  have hodd : A.od w' = 0 := by
    have h := hP (A.od w') (A.sstar (A.od w'))
    rw [hoin, hso, ev_of_odd hγso, od_of_odd hγso, mul_zero, zero_add, hγo, neg_mul] at h
    exact eq_zero_of_odd_anticomm h
  have hwe : A.γ *ᵥ w' = w' := by
    have := ev_add_od w'
    rw [hodd, add_zero] at this
    rw [← this, γ_ev]
  -- `w'` commutes with the block, hence is central
  have hcen : ∀ y, A.mul y w' = A.mul w' y := fun y => by
    have e := hP (A.mul y (Z.z l0)) w
    rw [← hw', ev_of_even hwe, od_of_even hwe, mul_zero, add_zero] at e
    have hy : A.mul (Z.z l0) (A.mul y (Z.z l0)) = A.mul y (Z.z l0) := by
      rw [← mul_assoc', ← (Z.central l0).2 y, mul_assoc', Z.idem]
    rw [hy] at e
    calc A.mul y w' = A.mul y (A.mul (Z.z l0) w') := by rw [hwl]
      _ = A.mul (A.mul y (Z.z l0)) w' := by rw [mul_assoc']
      _ = A.mul w' (A.mul y (Z.z l0)) := e
      _ = A.mul w' (A.mul (Z.z l0) y) := by rw [(Z.central l0).2 y]
      _ = A.mul w' y := by rw [← mul_assoc', (Z.central l0).2 w', hwl]
  obtain ⟨d, hd⟩ := Z.span w' ⟨hwe, hcen⟩
  refine ⟨d l0, ?_⟩
  rw [← hwl]
  conv_lhs => rw [hd]
  rw [mul_sum]
  simp only [mul_smul, Z.orth, smul_ite, smul_zero]
  simp

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory _root_.Matrix OrderedCoordinateMatrix
open SymPlGH.Evaluation.Symmetric SymPlGH.Algebra.SuperStar SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Kronecker

universe u v

/-- The coordinate vectors of a tensor square read the columns of a matrix. -/
theorem mulVec_vecTensor_single {ι : Type} {p q : ℕ} (Q : Matrix ι (Fin p × Fin q) ℂ) (i : Fin p) (j : Fin q) :
    Q *ᵥ vecTensor (Pi.single i 1) (Pi.single j 1) = fun k => Q k (i, j) := by
  have e : vecTensor (Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ)) = Pi.single (i, j) 1 := by
    funext ⟨a, b⟩
    by_cases ha : a = i <;> by_cases hb : b = j <;> simp [vecTensor, ha, hb]
  rw [e]
  funext k
  simp [mulVec, dotProduct, Pi.single_apply]

/-- The super flip of trivial parities is the flip. -/
theorem superFlipFin_one_mulVec {p q : ℕ} (x : Fin p → ℂ) (y : Fin q → ℂ) :
    superFlipFin (1 : Matrix (Fin p) (Fin p) ℂ) (1 : Matrix (Fin q) (Fin q) ℂ) *ᵥ vecTensor x y = vecTensor y x := by
  rw [superFlipFin_mulVec_vecTensor, one_mulVec, one_mulVec]
  funext ⟨i, j⟩
  simp only [vecTensor, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [Linear ℂ S]
  [MonoidalPreadditive S] [MonoidalLinear ℂ S] {e : MonoidalDagger S} (ω : UnitarySuperFibre S e)

/-- **The reading of the diagram `G`** of a special Frobenius algebra, in the coordinates of the reading `ω(m) J` of
its product. -/
theorem map_centreDiagram_eq (A : FrobeniusAlgebra e) :
    ω.map (centreDiagram A) = ω.map (sepMor e A.mul A.unit) * (ω.map A.mul * ω.J A.obj A.obj) *
      (ω.map (sepMor e A.mul A.unit) ⊗ₖ ω.map (sepMor e A.mul A.unit)) * (ω.map A.mul * ω.J A.obj A.obj)ᴴ *
        ω.map (sepMor e A.mul A.unit) := by
  have hJ1 := (ω.j_unitary A.obj A.obj).1
  have hJ2 := (ω.j_unitary A.obj A.obj).2
  have hadj : ω.map (e.adjoint A.mul) = ω.J A.obj A.obj * (ω.map A.mul * ω.J A.obj A.obj)ᴴ :=
    ω.map_adjoint_m_eq A.mul
  have htensor : ω.map (sepMor e A.mul A.unit ⊗ₘ sepMor e A.mul A.unit) = ω.J A.obj A.obj *
      (ω.map (sepMor e A.mul A.unit) ⊗ₖ ω.map (sepMor e A.mul A.unit)) * (ω.J A.obj A.obj)ᴴ := by
    rw [← ω.j_natural, Matrix.mul_assoc, hJ2, Matrix.mul_one]
  unfold centreDiagram
  simp only [ω.map_comp, hadj, htensor]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (ω.J A.obj A.obj)ᴴ (ω.J A.obj A.obj), hJ1, Matrix.one_mul]

/-- The left product by a point, read. -/
theorem reading_point_left {X : S} (m : X ⊗ X ⟶ X) (x : 𝟙_ S ⟶ X) (y : Fin (ω.n X) → ℂ) :
    (ω.map m * ω.J X X) *ᵥ vecTensor (ω.unitVec x) y = ω.map ((λ_ X).inv ≫ (x ▷ X) ≫ m) *ᵥ y := by
  simp only [ω.map_comp, ← mulVec_mulVec]
  rw [UnitarySuperFibre.map_leftUnitor_inv_mulVec, UnitarySuperFibre.map_whiskerRight_mulVec,
    kron_mulVec_vecTensor, one_mulVec, UnitarySuperFibre.map_unit_mulVec_one, UnitarySuperFibre.map_m_J]

/-- The right product by a point, read. -/
theorem reading_point_right {X : S} (m : X ⊗ X ⟶ X) (x : 𝟙_ S ⟶ X) (y : Fin (ω.n X) → ℂ) :
    (ω.map m * ω.J X X) *ᵥ vecTensor y (ω.unitVec x) = ω.map ((ρ_ X).inv ≫ (X ◁ x) ≫ m) *ᵥ y := by
  simp only [ω.map_comp, ← mulVec_mulVec]
  rw [UnitarySuperFibre.map_rightUnitor_inv_mulVec, UnitarySuperFibre.map_whiskerLeft_mulVec,
    kron_mulVec_vecTensor, one_mulVec, UnitarySuperFibre.map_unit_mulVec_one, UnitarySuperFibre.map_m_J]

/-- The reading of a point followed by an arrow. -/
theorem unitVec_comp {X Y : S} (x : 𝟙_ S ⟶ X) (f : X ⟶ Y) : ω.unitVec (x ≫ f) = ω.map f *ᵥ ω.unitVec x := by
  rw [← UnitarySuperFibre.map_unit_mulVec_one, ← UnitarySuperFibre.map_unit_mulVec_one, ω.map_comp, mulVec_mulVec]

/-- A nonzero point is read as a nonzero vector. -/
theorem unitVec_ne_zero {X : S} {x : 𝟙_ S ⟶ X} (hx : x ≠ 0) : ω.unitVec x ≠ 0 := by
  intro h
  apply hx
  apply ω.injective
  rw [map_zero]
  ext k j
  rw [ω.eq_unitIdx j]
  exact congrFun h k

/-- **The reading algebra** of a special dagger Frobenius algebra of standard norm: the finite `*`-superalgebra on
the fibre with the readings of the product, the unit and the parity. -/
@[reducible] def readAlg (A : FrobeniusAlgebra e)
    (hnorm : A.unit ≫ e.adjoint A.unit = (ω.n A.obj : ℂ) • 𝟙 (𝟙_ S)) : FinSuperStarAlgebra :=
  { ofFrobenius (ω.map A.mul * ω.J A.obj A.obj) (ω.unitVec A.unit) (ω.γ A.obj)
      (ω.specialDaggerFrobenius_reading A.mul A.unit A.mul_assoc A.unit_mul A.mul_unit A.special A.frobenius)
      (ω.involution A.obj) (ω.selfAdjoint A.obj) (ω.reading_even A.mul) (ω.reading_unit_even A.unit)
      (ω.trace_of_unitNorm A.mul_assoc A.unit_mul A.mul_unit A.special A.frobenius hnorm) with
    N := ω.n A.obj
    γ := ω.γ A.obj
    m := ω.map A.mul * ω.J A.obj A.obj
    u := ω.unitVec A.unit }

variable (A : FrobeniusAlgebra e) (hnorm : A.unit ≫ e.adjoint A.unit = (ω.n A.obj : ℂ) • 𝟙 (𝟙_ S))

/-- The product of the read algebra is the read product matrix applied to the tensor of the
    vectors. -/
theorem readAlg_mul (a b : Fin (readAlg ω A hnorm).N → ℂ) :
    (readAlg ω A hnorm).mul a b = (ω.map A.mul * ω.J A.obj A.obj) *ᵥ vecTensor a b := rfl

/-- The read algebra is special. -/
theorem readAlg_special : (readAlg ω A hnorm).m * (readAlg ω A hnorm).mᴴ = 1 :=
  (ω.specialDaggerFrobenius_reading A.mul A.unit A.mul_assoc A.unit_mul A.mul_unit A.special A.frobenius).special

include hnorm in
/-- The diagram `G` of the reading algebra is the reading of the diagram `G`. -/
theorem readAlg_centreG : (readAlg ω A hnorm).centreG = ω.map (centreDiagram A) := by
  have hsep : (readAlg ω A hnorm).sep = ω.map (sepMor e A.mul A.unit) := by
    ext k l
    have h := ω.sep_eq_map_sepMor A.mul A.unit (readAlg ω A hnorm) rfl (fun _ _ _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) k l
    exact h
  rw [map_centreDiagram_eq, FinSuperStarAlgebra.centreG, hsep]

/-- The reading of a central idempotent point of the algebra. -/
theorem readAlg_point (x : 𝟙_ S ⟶ A.obj)
    (hxc : (λ_ A.obj).inv ≫ (x ▷ A.obj) ≫ A.mul = (ρ_ A.obj).inv ≫ (A.obj ◁ x) ≫ A.mul)
    (hxx : x ≫ (λ_ A.obj).inv ≫ (x ▷ A.obj) ≫ A.mul = x) :
    (readAlg ω A hnorm).EvenCentral (ω.unitVec x) ∧
      (readAlg ω A hnorm).mul (ω.unitVec x) (ω.unitVec x) = ω.unitVec x := by
  refine ⟨⟨ω.reading_unit_even x, fun y => ?_⟩, ?_⟩
  · rw [readAlg_mul, readAlg_mul, reading_point_left, reading_point_right, hxc]
  · rw [readAlg_mul, reading_point_left, ← unitVec_comp, hxx]

/-- **Braided commutativity from the commutativity of the reading algebra with trivial parity.** -/
theorem braided_comm_of_readAlg (hγ : (readAlg ω A hnorm).γ = 1)
    (hcomm : ∀ a b, (readAlg ω A hnorm).mul a b = (readAlg ω A hnorm).mul b a) :
    (β_ A.obj A.obj).hom ≫ A.mul = A.mul := by
  have hγ' : ω.γ A.obj = 1 := hγ
  have hM : ω.map A.mul * ω.J A.obj A.obj * superFlipFin (ω.γ A.obj) (ω.γ A.obj) =
      ω.map A.mul * ω.J A.obj A.obj := by
    ext k ⟨i, j⟩
    have h1 := congrFun (mulVec_vecTensor_single
      (ω.map A.mul * ω.J A.obj A.obj * superFlipFin (ω.γ A.obj) (ω.γ A.obj)) i j) k
    rw [← h1, ← mulVec_mulVec, hγ', superFlipFin_one_mulVec, mulVec_vecTensor_single]
    have h2 := congrFun (hcomm (Pi.single j 1) (Pi.single i 1)) k
    rw [readAlg_mul, readAlg_mul, mulVec_vecTensor_single, mulVec_vecTensor_single] at h2
    exact h2
  apply ω.injective
  rw [ω.map_comp]
  calc ω.map A.mul * ω.map (β_ A.obj A.obj).hom =
        ω.map A.mul * ω.map (β_ A.obj A.obj).hom * (ω.J A.obj A.obj * (ω.J A.obj A.obj)ᴴ) := by
        rw [(ω.j_unitary A.obj A.obj).2, Matrix.mul_one]
    _ = ω.map A.mul * (ω.map (β_ A.obj A.obj).hom * ω.J A.obj A.obj) * (ω.J A.obj A.obj)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = ω.map A.mul * ω.J A.obj A.obj * superFlipFin (ω.γ A.obj) (ω.γ A.obj) * (ω.J A.obj A.obj)ᴴ := by
        rw [ω.braiding A.obj A.obj]; simp only [Matrix.mul_assoc]
    _ = ω.map A.mul := by rw [hM, Matrix.mul_assoc, (ω.j_unitary A.obj A.obj).2, Matrix.mul_one]

/-- The left product by a point as an endomorphism. -/
abbrev algPointMul (x : 𝟙_ S ⟶ A.obj) : A.obj ⟶ A.obj := (λ_ A.obj).inv ≫ (x ▷ A.obj) ≫ A.mul

include hnorm in
/-- **A special dagger Frobenius algebra with a braided commutative ideal is even and braided commutative**
(for Lemma 15.17): with the standard norm of the
unit, finitely many power rays of the reading of its diagram `G`, and a nonzero central idempotent point `x` whose
ideal is braided commutative, its fibre is even and `β ≫ m = m`. -/
theorem braided_comm_of_commIdeal (hG : FinitePowerRays (ω.map (centreDiagram A))) (x : 𝟙_ S ⟶ A.obj)
    (hxc : (λ_ A.obj).inv ≫ (x ▷ A.obj) ≫ A.mul = (ρ_ A.obj).inv ≫ (A.obj ◁ x) ≫ A.mul)
    (hxx : x ≫ (λ_ A.obj).inv ≫ (x ▷ A.obj) ≫ A.mul = x) (hx0 : x ≠ 0)
    (hideal : (algPointMul A x ⊗ₘ algPointMul A x) ≫ (β_ A.obj A.obj).hom ≫ A.mul =
      (algPointMul A x ⊗ₘ algPointMul A x) ≫ A.mul) :
    ω.γ A.obj = 1 ∧ (β_ A.obj A.obj).hom ≫ A.mul = A.mul := by
  obtain ⟨hz, hzz⟩ := readAlg_point ω A hnorm x hxc hxx
  have hpow : FinitePowerRays (readAlg ω A hnorm).centreG := by
    rw [readAlg_centreG]
    exact hG
  have hT : ∀ v, ω.map (algPointMul A x ⊗ₘ algPointMul A x) *ᵥ (ω.J A.obj A.obj *ᵥ v) =
      ω.J A.obj A.obj *ᵥ ((ω.map (algPointMul A x) ⊗ₖ ω.map (algPointMul A x)) *ᵥ v) := fun v => by
    rw [mulVec_mulVec, ω.j_natural, ← mulVec_mulVec]
  have hB : ∀ v, ω.map (β_ A.obj A.obj).hom *ᵥ (ω.J A.obj A.obj *ᵥ v) =
      ω.J A.obj A.obj *ᵥ (superFlipFin (ω.γ A.obj) (ω.γ A.obj) *ᵥ v) := fun v => by
    rw [mulVec_mulVec, ω.braiding, ← mulVec_mulVec]
  have hsc : ∀ y y', (readAlg ω A hnorm).mul ((readAlg ω A hnorm).mul (ω.unitVec x) y)
      ((readAlg ω A hnorm).ev ((readAlg ω A hnorm).mul (ω.unitVec x) y')) +
      (readAlg ω A hnorm).mul ((readAlg ω A hnorm).γ *ᵥ (readAlg ω A hnorm).mul (ω.unitVec x) y)
        ((readAlg ω A hnorm).od ((readAlg ω A hnorm).mul (ω.unitVec x) y')) =
      (readAlg ω A hnorm).mul ((readAlg ω A hnorm).mul (ω.unitVec x) y')
        ((readAlg ω A hnorm).mul (ω.unitVec x) y) := fun y y' => by
    have h := congrArg (fun f => ω.map f *ᵥ (ω.J A.obj A.obj *ᵥ vecTensor y' y)) hideal
    simp only [ω.map_comp, ← mulVec_mulVec] at h
    rw [hT, hB, kron_mulVec_vecTensor, superFlipFin_mulVec_vecTensor, mulVec_add, mulVec_add,
      UnitarySuperFibre.map_m_J, UnitarySuperFibre.map_m_J, UnitarySuperFibre.map_m_J] at h
    simp only [readAlg_mul, FinSuperStarAlgebra.ev, FinSuperStarAlgebra.od, reading_point_left]
    exact h
  obtain ⟨hγ, hcomm⟩ := FinSuperStarAlgebra.even_comm_of_powers_superIdeal (readAlg_special ω A hnorm) hpow hz hzz
    (unitVec_ne_zero ω hx0) hsc
  exact ⟨hγ, braided_comm_of_readAlg ω A hnorm hγ hcomm⟩

end SymPlGH.Evaluation.Odd.Structure

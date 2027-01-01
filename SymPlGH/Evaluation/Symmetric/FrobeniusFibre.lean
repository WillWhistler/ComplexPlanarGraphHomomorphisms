module

public import SymPlGH.Evaluation.Symmetric.SeparabilityOpposite
public import SymPlGH.Algebra.SuperStar.FrobeniusReading

/-!
# The reading of a special dagger Frobenius algebra object in a super fibre (Lemmas 15.21 and 15.17)

See Section 15: `X` is a special dagger Frobenius algebra of `E`, and `B` is a total-zero object of the symmetric
family, special with the actual product `mu` and unit `iota`.

For an object `X` with a product `m` and a unit `η` satisfying associativity, the unit laws, specialness
`m^† ≫ m = 1` and the Frobenius law, the reading `M = ω(m) J` with the unit `u = ω(η)` satisfies the special
dagger Frobenius matrix equations (`specialDaggerFrobenius_reading`), and `M` is even for the parity of `X`
(`reading_even`, `reading_unit_even`). With the ordinary trace property of the counit, `ofFrobenius` then gives
the finite `*`-superalgebra reading `X` (`exists_frobeniusReading`), in the form taken by
`gradedSimple_iff_sepMor`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Matrix OrderedCoordinateMatrix SymPlGH.CompactOpening
open SymPlGH.Algebra.SuperStar SymPlGH.Tensor.Symmetry SymPlGH.CopyPartition
open scoped Kronecker

universe u v

/-- A matrix on a triple tensor product is determined by its values on pure tensors. -/
theorem mat_ext_vecTensor3 {ι : Type} {p q r : ℕ}
    {M N : Matrix ι (Fin p × (Fin q × Fin r)) ℂ}
    (h : ∀ x y z, M *ᵥ vecTensor x (vecTensor y z) = N *ᵥ vecTensor x (vecTensor y z)) : M = N := by
  ext k ⟨i, j, l⟩
  have e : vecTensor (Pi.single i (1 : ℂ)) (vecTensor (Pi.single j (1 : ℂ)) (Pi.single l 1)) =
      Pi.single (i, (j, l)) 1 := by
    funext ⟨a, b, c⟩
    by_cases ha : a = i <;> by_cases hb : b = j <;> by_cases hc : c = l <;> simp [vecTensor, ha, hb, hc]
  have := congrFun (h (Pi.single i 1) (Pi.single j 1) (Pi.single l 1)) k
  rw [e] at this
  simpa [mulVec, dotProduct, Pi.single_apply] using this

/-- Multiplying the first pair of a tensor vector is the multiplication matrix applied on the first
    two indices. -/
theorem multiplyFirstPair_mulVec_eq {n : ℕ} (M : Matrix (Fin n) (Fin n × Fin n) ℂ)
    (w : Fin n × (Fin n × Fin n) → ℂ) :
    multiplyFirstPair M *ᵥ w = (M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ
      (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)).symm *ᵥ w) := by
  rw [mulVec_mulVec, mul_ofEquiv]
  rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace UnitarySuperFibre

variable {d : MonoidalDagger C} (ω : UnitarySuperFibre C d)

/-- The fibre of the inverse right unitor sends `z` to the tensor isometry applied to `z ⊗ 1`. -/
theorem map_rightUnitor_inv_mulVec (X : C) (z : Fin (ω.n X) → ℂ) :
    ω.map (ρ_ X).inv *ᵥ z = ω.J X (𝟙_ C) *ᵥ vecTensor z (fun _ => 1) := by
  set P := ofEquiv ((Equiv.prodCongr (Equiv.refl _) (finCongr ω.unit_dim)).trans
      (Equiv.prodUnique (Fin (ω.n X)) (Fin 1))) with hP
  have hl : ω.map (ρ_ X).hom * ω.J X (𝟙_ C) = P := ω.j_unitRight X
  have hinv : ω.map (ρ_ X).inv * ω.map (ρ_ X).hom = 1 := by
    rw [← ω.map_comp, Iso.hom_inv_id, ω.map_id]
  have hPP : P * Pᴴ = 1 := by
    rw [hP, ofEquiv_adj, ofEquiv_mul]
    ext a b
    simp [ofEquiv_apply, Matrix.one_apply]
  have e1 : ω.map (ρ_ X).inv = ω.J X (𝟙_ C) * Pᴴ := by
    calc ω.map (ρ_ X).inv = ω.map (ρ_ X).inv * (P * Pᴴ) := by rw [hPP, Matrix.mul_one]
      _ = ω.map (ρ_ X).inv * ω.map (ρ_ X).hom * ω.J X (𝟙_ C) * Pᴴ := by
        rw [← hl]; simp only [Matrix.mul_assoc]
      _ = ω.J X (𝟙_ C) * Pᴴ := by rw [hinv, Matrix.one_mul]
  rw [e1, ← mulVec_mulVec, hP, ofEquiv_adj]
  congr 1
  funext k
  rw [ofEquiv_mulVec_apply, Equiv.symm_symm]
  simp [vecTensor]

/-- The fibre of the inverse associator. -/
theorem map_associator_inv_mulVec (X Y Z : C) (w : Fin (ω.n X) × (Fin (ω.n Y) × Fin (ω.n Z)) → ℂ) :
    ω.map (α_ X Y Z).inv *ᵥ (ω.J X (Y ⊗ Z) *ᵥ ((1 ⊗ₖ ω.J Y Z) *ᵥ w)) =
      ω.J (X ⊗ Y) Z *ᵥ ((ω.J X Y ⊗ₖ 1) *ᵥ (ofEquiv (Equiv.prodAssoc _ _ _).symm *ᵥ w)) := by
  have h := ω.map_associator_mulVec X Y Z (ofEquiv (Equiv.prodAssoc _ _ _).symm *ᵥ w)
  have hw : ofEquiv (Equiv.prodAssoc (Fin (ω.n X)) (Fin (ω.n Y)) (Fin (ω.n Z))) *ᵥ
      (ofEquiv (Equiv.prodAssoc _ _ _).symm *ᵥ w) = w := by
    funext t
    rw [ofEquiv_mulVec_apply, ofEquiv_mulVec_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rw [hw] at h
  rw [← h, mulVec_mulVec, ← ω.map_comp, Iso.hom_inv_id, ω.map_id, one_mulVec]

section Frobenius

variable {X : C} (m : X ⊗ X ⟶ X) (η : 𝟙_ C ⟶ X)

/-- The reading of the unit as a vector. -/
abbrev unitVec : Fin (ω.n X) → ℂ := fun k => ω.map η k ω.unitIdx

/-- The fibre of the unit is the unit vector. -/
theorem map_unit_mulVec_one : ω.map η *ᵥ (fun _ => (1 : ℂ)) = ω.unitVec η := by
  funext k
  simp only [mulVec, dotProduct, mul_one]
  rw [Finset.sum_eq_single ω.unitIdx (fun j _ hj => absurd (ω.eq_unitIdx j) hj) (by simp)]

/-- The fibre of the multiplication through the tensor isometry. -/
theorem map_m_J (w : Fin (ω.n X) × Fin (ω.n X) → ℂ) :
    ω.map m *ᵥ (ω.J X X *ᵥ w) = (ω.map m * ω.J X X) *ᵥ w := mulVec_mulVec _ _ _

/-- The reading of an associative multiplication is associative. -/
theorem reading_assoc (hassoc : (m ▷ X) ≫ m = (α_ X X X).hom ≫ (X ◁ m) ≫ m) (x y z : Fin (ω.n X) → ℂ) :
    (ω.map m * ω.J X X) *ᵥ vecTensor ((ω.map m * ω.J X X) *ᵥ vecTensor x y) z =
      (ω.map m * ω.J X X) *ᵥ vecTensor x ((ω.map m * ω.J X X) *ᵥ vecTensor y z) := by
  set v := ω.J (X ⊗ X) X *ᵥ ((ω.J X X ⊗ₖ (1 : Matrix (Fin (ω.n X)) (Fin (ω.n X)) ℂ)) *ᵥ
    vecTensor (vecTensor x y) z) with hv
  have hL : ω.map (m ▷ X) *ᵥ v = ω.J X X *ᵥ vecTensor ((ω.map m * ω.J X X) *ᵥ vecTensor x y) z := by
    rw [hv, map_whiskerRight_mulVec, kron_mulVec_vecTensor, kron_mulVec_vecTensor, one_mulVec,
      one_mulVec, mulVec_mulVec]
  have hR1 : ω.map (α_ X X X).hom *ᵥ v =
      ω.J X (X ⊗ X) *ᵥ vecTensor x (ω.J X X *ᵥ vecTensor y z) := by
    rw [hv, map_associator_mulVec, FinSuperStarAlgebra.prodAssoc_vecTensor, kron_mulVec_vecTensor,
      one_mulVec]
  have hR2 : ω.map (X ◁ m) *ᵥ (ω.J X (X ⊗ X) *ᵥ vecTensor x (ω.J X X *ᵥ vecTensor y z)) =
      ω.J X X *ᵥ vecTensor x ((ω.map m * ω.J X X) *ᵥ vecTensor y z) := by
    rw [map_whiskerLeft_mulVec, kron_mulVec_vecTensor, one_mulVec, mulVec_mulVec]
  have h := congrArg (fun f => ω.map f *ᵥ v) hassoc
  simp only [ω.map_comp, ← mulVec_mulVec] at h
  rw [hL, hR1, hR2, map_m_J, map_m_J] at h
  exact h

/-- The reading of a unital multiplication is left unital on vectors. -/
theorem reading_unit_left (hunitL : (λ_ X).inv ≫ (η ▷ X) ≫ m = 𝟙 X) (x : Fin (ω.n X) → ℂ) :
    (ω.map m * ω.J X X) *ᵥ vecTensor (ω.unitVec η) x = x := by
  have h := congrArg (fun f => ω.map f *ᵥ x) hunitL
  simp only [ω.map_comp, ω.map_id, one_mulVec, ← mulVec_mulVec] at h
  rw [map_leftUnitor_inv_mulVec, map_whiskerRight_mulVec, kron_mulVec_vecTensor, one_mulVec,
    map_unit_mulVec_one, map_m_J] at h
  exact h

/-- The reading of a unital multiplication is right unital on vectors. -/
theorem reading_unit_right (hunitR : (ρ_ X).inv ≫ (X ◁ η) ≫ m = 𝟙 X) (x : Fin (ω.n X) → ℂ) :
    (ω.map m * ω.J X X) *ᵥ vecTensor x (ω.unitVec η) = x := by
  have h := congrArg (fun f => ω.map f *ᵥ x) hunitR
  simp only [ω.map_comp, ω.map_id, one_mulVec, ← mulVec_mulVec] at h
  rw [map_rightUnitor_inv_mulVec, map_whiskerLeft_mulVec, kron_mulVec_vecTensor, one_mulVec,
    map_unit_mulVec_one, map_m_J] at h
  exact h

/-- The reading of a special multiplication is a coisometry. -/
theorem reading_special (hsp : d.adjoint m ≫ m = 𝟙 X) :
    (ω.map m * ω.J X X) * (ω.map m * ω.J X X)ᴴ = 1 := by
  have h := congrArg ω.map hsp
  rw [ω.map_comp, ω.map_adjoint, ω.map_id] at h
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ω.J X X), (ω.j_unitary X X).2,
    Matrix.one_mul, h]

/-- The fibre of the comultiplication is `ω.J X X * (ω.map m * ω.J X X)ᴴ`. -/
theorem map_adjoint_m_eq : ω.map (d.adjoint m) = ω.J X X * (ω.map m * ω.J X X)ᴴ := by
  rw [ω.map_adjoint, conjTranspose_mul, ← Matrix.mul_assoc, (ω.j_unitary X X).2, Matrix.one_mul]

/-- The reading of a Frobenius multiplication satisfies the Frobenius law as matrices. -/
theorem reading_frobenius
    (hfrob : (X ◁ d.adjoint m) ≫ (α_ X X X).inv ≫ (m ▷ X) = m ≫ d.adjoint m) :
    (ω.map m * ω.J X X)ᴴ * (ω.map m * ω.J X X) =
      multiplyFirstPair (ω.map m * ω.J X X) * (1 ⊗ₖ (ω.map m * ω.J X X))ᴴ := by
  set M := ω.map m * ω.J X X with hM
  refine mat_ext_vecTensor fun x y => ?_
  have h := congrArg (fun f => ω.map f *ᵥ (ω.J X X *ᵥ vecTensor x y)) hfrob
  simp only [ω.map_comp, ← mulVec_mulVec] at h
  have hl1 : ω.map (X ◁ d.adjoint m) *ᵥ (ω.J X X *ᵥ vecTensor x y) =
      ω.J X (X ⊗ X) *ᵥ ((1 ⊗ₖ ω.J X X) *ᵥ vecTensor x (Mᴴ *ᵥ y)) := by
    rw [map_whiskerLeft_mulVec, kron_mulVec_vecTensor, one_mulVec, map_adjoint_m_eq, ← mulVec_mulVec,
      kron_mulVec_vecTensor, one_mulVec]
  have hl2 := ω.map_associator_inv_mulVec X X X (vecTensor x (Mᴴ *ᵥ y))
  have hl3 : ω.map (m ▷ X) *ᵥ (ω.J (X ⊗ X) X *ᵥ ((ω.J X X ⊗ₖ 1) *ᵥ
      (ofEquiv (Equiv.prodAssoc _ _ _).symm *ᵥ vecTensor x (Mᴴ *ᵥ y)))) =
      ω.J X X *ᵥ ((M ⊗ₖ 1) *ᵥ (ofEquiv (Equiv.prodAssoc _ _ _).symm *ᵥ vecTensor x (Mᴴ *ᵥ y))) := by
    rw [map_whiskerRight_mulVec]
    congr 1
    rw [mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hl1, hl2, hl3, map_m_J, map_adjoint_m_eq, ← mulVec_mulVec] at h
  have hJ : ∀ a b, ω.J X X *ᵥ a = ω.J X X *ᵥ b → a = b := fun a b hab => by
    have := congrArg ((ω.J X X)ᴴ *ᵥ ·) hab
    simpa only [mulVec_mulVec, (ω.j_unitary X X).1, one_mulVec] using this
  have h' := hJ _ _ h
  have goal : Mᴴ *ᵥ (M *ᵥ vecTensor x y) =
      multiplyFirstPair M *ᵥ (((1 : Matrix (Fin (ω.n X)) (Fin (ω.n X)) ℂ) ⊗ₖ M)ᴴ *ᵥ vecTensor x y) := by
    rw [conjTranspose_kronecker, conjTranspose_one, kron_mulVec_vecTensor, one_mulVec,
      multiplyFirstPair_mulVec_eq, h']
  simp only [mulVec_mulVec] at goal
  convert goal using 3
  rfl

/-- The reading of the multiplication is even. -/
theorem reading_even : ω.γ X * (ω.map m * ω.J X X) = (ω.map m * ω.J X X) * (ω.γ X ⊗ₖ ω.γ X) := by
  rw [← Matrix.mul_assoc, ← ω.even m, Matrix.mul_assoc, ω.J_even, Matrix.mul_assoc]

/-- The reading of the unit is even. -/
theorem reading_unit_even : ω.γ X *ᵥ ω.unitVec η = ω.unitVec η := by
  have h := ω.even η
  rw [ω.unit_even, Matrix.mul_one] at h
  funext k
  have := congrFun (congrFun h k) ω.unitIdx
  simp only [Matrix.mul_apply] at this
  simp only [mulVec, dotProduct, unitVec]
  exact this.symm

/-- **The reading of a special dagger Frobenius algebra object satisfies the special dagger
Frobenius matrix equations.** -/
theorem specialDaggerFrobenius_reading
    (hassoc : (m ▷ X) ≫ m = (α_ X X X).hom ≫ (X ◁ m) ≫ m)
    (hunitL : (λ_ X).inv ≫ (η ▷ X) ≫ m = 𝟙 X) (hunitR : (ρ_ X).inv ≫ (X ◁ η) ≫ m = 𝟙 X)
    (hsp : d.adjoint m ≫ m = 𝟙 X)
    (hfrob : (X ◁ d.adjoint m) ≫ (α_ X X X).inv ≫ (m ▷ X) = m ≫ d.adjoint m) :
    SpecialDaggerFrobeniusMatrix (ω.map m * ω.J X X) (colOf (ω.unitVec η)) 1 where
  leftUnit := FinSuperStarAlgebra.mat_ext_mulVec fun x => by
    rw [← mulVec_mulVec, insertLeftUnit_mulVec, ω.reading_unit_left m η hunitL, one_mulVec]
  rightUnit := FinSuperStarAlgebra.mat_ext_mulVec fun x => by
    rw [← mulVec_mulVec, insertRightUnit_mulVec, ω.reading_unit_right m η hunitR, one_mulVec]
  assoc := mat_ext_vecTensor3 fun x y z => by
    have goal : (ω.map m * ω.J X X) *ᵥ (multiplyFirstPair (ω.map m * ω.J X X) *ᵥ
        vecTensor x (vecTensor y z)) = (ω.map m * ω.J X X) *ᵥ
        ((1 ⊗ₖ (ω.map m * ω.J X X)) *ᵥ vecTensor x (vecTensor y z)) := by
      rw [multiplyFirstPair_mulVec, kron_mulVec_vecTensor, one_mulVec, ω.reading_assoc m hassoc]
    simpa only [mulVec_mulVec] using goal
  special := ω.reading_special m hsp
  frobenius := ω.reading_frobenius m hfrob

/-- **A special dagger Frobenius algebra object whose counit is an ordinary trace has a finite
`*`-superalgebra reading** (Lemmas 15.21 and 15.17), in the form taken by `gradedSimple_iff_sepMor`. -/
theorem exists_frobeniusReading
    (hassoc : (m ▷ X) ≫ m = (α_ X X X).hom ≫ (X ◁ m) ≫ m)
    (hunitL : (λ_ X).inv ≫ (η ▷ X) ≫ m = 𝟙 X) (hunitR : (ρ_ X).inv ≫ (X ◁ η) ≫ m = 𝟙 X)
    (hsp : d.adjoint m ≫ m = 𝟙 X)
    (hfrob : (X ◁ d.adjoint m) ≫ (α_ X X X).inv ≫ (m ▷ X) = m ≫ d.adjoint m)
    (htr : ∀ x y, star (ω.unitVec η) ⬝ᵥ ((ω.map m * ω.J X X) *ᵥ vecTensor x y) =
      star (ω.unitVec η) ⬝ᵥ ((ω.map m * ω.J X X) *ᵥ vecTensor y x)) :
    ∃ (B : FinSuperStarAlgebra) (hN : B.N = ω.n X),
      (∀ k i j, B.m k (i, j) = (ω.map m * ω.J X X) (Fin.cast hN k) (Fin.cast hN i, Fin.cast hN j)) ∧
      (∀ k, B.u k = ω.map η (Fin.cast hN k) ω.unitIdx) ∧
      (∀ k l, B.γ k l = ω.γ X (Fin.cast hN k) (Fin.cast hN l)) :=
  ⟨ofFrobenius (ω.map m * ω.J X X) (ω.unitVec η) (ω.γ X)
      (ω.specialDaggerFrobenius_reading m η hassoc hunitL hunitR hsp hfrob)
      (ω.involution X) (ω.selfAdjoint X) (ω.reading_even m) (ω.reading_unit_even η) htr,
    rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

end Frobenius

end UnitarySuperFibre

end SymPlGH.Evaluation.Symmetric

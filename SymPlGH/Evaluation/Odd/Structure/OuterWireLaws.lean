module

public import SymPlGH.Evaluation.Odd.Structure.OuterWireAct
public import SymPlGH.Evaluation.Odd.Fine.WordPassing
public import SymPlGH.Evaluation.Odd.Fine.HostOpened
public import SymPlGH.Evaluation.Odd.Fine.LetterProduct
public import SymPlGH.Evaluation.Odd.Fine.CarrierLetter
public import SymPlGH.Evaluation.Frames.CarrierHomOpened
public import SymPlGH.Evaluation.Odd.Chains.MoritaWire
public import SymPlGH.Evaluation.Odd.Structure.OuterWire

/-!
# The laws of the opened actions of `N = F(A_L)` on the wire (Lemma 15.16)

See Section 15.

For a carrier `A` with the carrier column law and row sums (a COPY carrier), the opened letter
`N = F(A)` has the product `Φ_(A,A) ≫ F(copyᴴ)` and the unit `U ≫ F(1)` (`carrierLetter_mul`,
`carrierLetter_unit`). For a carrier `P` on the same coordinates with natural pointwise products
`ρ : P ⊗ A → P` and `ν : A ⊗ P → P` (the matrix `copyᴴ`), the openings
`r = Φ_(P,A) ≫ F(ρ)` and `λ = Φ_(A,P) ≫ F(ν)` are a right and a left action of `N` on `F(P)`,
associative, unital and dagger (`wireRight_assoc`, `wireRight_unit`, `wireRight_dagger`,
`wireLeft_assoc`, `wireLeft_unit`, `wireLeft_dagger`): the tensor comparison is natural,
associative and unital (Lemma 13.19), so each law is the corresponding identity of the pointwise
product of functions on the coordinates. The opened seed of a natural state `w` is the opened state
after the unit comparison (`seed_eq_unitState`), so it is central for the two actions
(`wireSeed_central`: both sides open the diagonal of `w`).

At the wire of a support pair (`OuterOpening`): the laws of `r_W = wireRightAct` and
`λ_W = wireLeftAct` for `N = F(A_L)` (`OuterOpening.wireRightAct_assoc`, `_unit`, `_dagger`,
`OuterOpening.wireLeftAct_assoc`, `_unit`, `_dagger`) and the centrality of the seed of the wire
(`OuterOpening.wireSeed_central'`, the hypothesis `hcent` of `MoritaWire.seed_act`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

section Matrices

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The entry of the adjoint COPY at `(x, (u, v))` is `1` when `u = x` and `v = x`, and `0`
    otherwise. -/
theorem copyAdj_entry (x u v : Y) :
    (coordinateCopy (C := Y))ᴴ x (u, v) = if u = x ∧ v = x then (1 : ℂ) else 0 := by
  by_cases h1 : u = x <;> by_cases h2 : v = x <;> simp [coordinateCopy, conjTranspose_apply, h1, h2]

/-- Associativity of the pointwise product acting on the right. -/
theorem copyAdj_rightAssoc :
    (coordinateCopy (C := Y))ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ (coordinateCopy (C := Y))ᴴ) =
      (coordinateCopy (C := Y))ᴴ * ((coordinateCopy (C := Y))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
        CodeFamily.Carrier.assocMat Y Y Y := by
  ext x ⟨u, ⟨v, w⟩⟩
  rw [CodeFamily.Carrier.mul_assocMat_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    copyAdj_entry]
  by_cases h1 : u = x <;> by_cases h2 : v = x <;> by_cases h3 : w = x <;>
    simp [h1, h2, h3, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- The adjoint of the coordinate copy is associative: the two bracketings of the threefold merge
    agree. -/
theorem copyAdj_leftAssoc :
    (coordinateCopy (C := Y))ᴴ * ((coordinateCopy (C := Y))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
        CodeFamily.Carrier.assocMat Y Y Y =
      (coordinateCopy (C := Y))ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ (coordinateCopy (C := Y))ᴴ) :=
  copyAdj_rightAssoc.symm


/-- The adjoint COPY of the wire has entry `1` at `(x, p)` when both coordinates of `p` are `x`,
    and `0` otherwise. -/
theorem wireCopyAdj_eq : (coordinateCopy (C := Y))ᴴ =
    Matrix.of fun x (p : Y × Y) => if p.1 = x ∧ p.2 = x then (1 : ℂ) else 0 := by
  ext x ⟨u, v⟩
  by_cases h1 : u = x <;> by_cases h2 : v = x <;> simp [coordinateCopy, conjTranspose_apply, h1, h2]

/-- The COPY of the wire has entry `1` at `(p, x)` when both coordinates of `p` are `x`, and `0`
    otherwise. -/
theorem wireCopy_eq : (coordinateCopy (C := Y)) =
    Matrix.of fun (p : Y × Y) x => if p.1 = x ∧ p.2 = x then (1 : ℂ) else 0 := by
  ext ⟨u, v⟩ x
  by_cases h1 : u = x <;> by_cases h2 : v = x <;> simp [coordinateCopy, h1, h2, Prod.ext_iff]

/-- The adjoint right unitor matrix of the wire has entry `1` at `(p, x)` when `p.1 = x`, and `0`
    otherwise. -/
theorem wireRU_adj_eq : (CodeFamily.Carrier.rightUnitorMat Y)ᴴ =
    Matrix.of fun (p : Y × Unit) x => if p.1 = x then (1 : ℂ) else 0 := by
  ext ⟨u, ⟨⟩⟩ x
  by_cases h : x = u <;> simp [CodeFamily.Carrier.rightUnitorMat, conjTranspose_apply, h, eq_comm]

/-- The adjoint left unitor matrix of the wire has entry `1` at `(p, x)` when `p.2 = x`, and `0`
    otherwise. -/
theorem wireLU_adj_eq : (CodeFamily.Carrier.leftUnitorMat Y)ᴴ =
    Matrix.of fun (p : Unit × Y) x => if p.2 = x then (1 : ℂ) else 0 := by
  ext ⟨⟨⟩, u⟩ x
  by_cases h : x = u <;> simp [CodeFamily.Carrier.leftUnitorMat, conjTranspose_apply, h, eq_comm]

/-- Entries of the adjoint of the associator matrix are Kronecker deltas matching the coordinates. -/
theorem wireAssoc_adj_eq : (CodeFamily.Carrier.assocMat Y Y Y)ᴴ =
    Matrix.of fun (a : Y × (Y × Y)) (b : (Y × Y) × Y) =>
      if b.1.1 = a.1 ∧ b.1.2 = a.2.1 ∧ b.2 = a.2.2 then (1 : ℂ) else 0 := by
  ext a b
  simp only [conjTranspose_apply, CodeFamily.Carrier.assocMat, of_apply]
  split_ifs <;> simp

/-- The all-ones column is a right unit for the merge given by the adjoint of the coordinate copy. -/
theorem copyAdj_rightUnit :
    (coordinateCopy (C := Y))ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ onesCol Y) *
      (CodeFamily.Carrier.rightUnitorMat Y)ᴴ = 1 := by
  rw [wireCopyAdj_eq, wireRU_adj_eq]
  ext x y
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, onesCol,
    Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm]
  by_cases h : x = y <;> simp [h, Finset.filter_eq]

/-- The all-ones column is a left unit for the merge given by the adjoint of the coordinate copy. -/
theorem copyAdj_leftUnit :
    (coordinateCopy (C := Y))ᴴ * (onesCol Y ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (CodeFamily.Carrier.leftUnitorMat Y)ᴴ = 1 := by
  rw [wireCopyAdj_eq, wireLU_adj_eq]
  ext x y
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, onesCol,
    Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm]
  by_cases h : x = y <;> simp [h, Finset.filter_eq]

/-- The right Frobenius identity for the coordinate copy and its unit. -/
theorem copyAdj_rightDagger :
    ((coordinateCopy (C := Y))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * CodeFamily.Carrier.assocMat Y Y Y *
      ((1 : Matrix Y Y ℂ) ⊗ₖ ((coordinateCopy (C := Y))ᴴᴴ * onesCol Y)) *
      (CodeFamily.Carrier.rightUnitorMat Y)ᴴ = (coordinateCopy (C := Y))ᴴᴴ := by
  rw [conjTranspose_conjTranspose, wireCopyAdj_eq, wireCopy_eq, wireRU_adj_eq]
  ext ⟨u, v⟩ x
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, onesCol,
    CodeFamily.Carrier.assocMat, Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm, ite_and]
  by_cases h1 : u = x <;> by_cases h2 : v = x <;> simp_all [eq_comm]

/-- The left Frobenius identity for the coordinate copy and its unit. -/
theorem copyAdj_leftDagger :
    ((1 : Matrix Y Y ℂ) ⊗ₖ (coordinateCopy (C := Y))ᴴ) * (CodeFamily.Carrier.assocMat Y Y Y)ᴴ *
      (((coordinateCopy (C := Y))ᴴᴴ * onesCol Y) ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (CodeFamily.Carrier.leftUnitorMat Y)ᴴ = (coordinateCopy (C := Y))ᴴᴴ := by
  rw [conjTranspose_conjTranspose, wireCopyAdj_eq, wireCopy_eq, wireLU_adj_eq, wireAssoc_adj_eq]
  ext ⟨u, v⟩ x
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, onesCol,
    Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm, ite_and]
  by_cases h1 : u = x <;> by_cases h2 : v = x <;> simp_all

/-- Merging with a column `w` on the right equals merging with `w` on the left, since the
    coordinate merge is commutative. -/
theorem copyAdj_seed_right (w : Matrix Y Unit ℂ) :
    (coordinateCopy (C := Y))ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ w) * (CodeFamily.Carrier.rightUnitorMat Y)ᴴ =
      (coordinateCopy (C := Y))ᴴ * (w ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (CodeFamily.Carrier.leftUnitorMat Y)ᴴ := by
  rw [wireCopyAdj_eq, wireRU_adj_eq, wireLU_adj_eq]
  ext x y
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm, ite_and]

end Matrices

section Resolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {Y : Type} [Fintype Y] [DecidableEq Y]
  {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)

/-- The unit of ones is natural for a carrier with row sums. -/
theorem hom_onesCol (A : F.Carrier Y) (hU : ∀ t, CarrierRowUnit (A.pass t)) :
    CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) A (onesCol Y) := by
  have h := (CodeFamily.Carrier.hom_counit A hU).adjoint
  have e : (CodeFamily.Carrier.onesRow Y)ᴴ = onesCol Y := by
    ext i j
    simp [CodeFamily.Carrier.onesRow, onesCol]
  rwa [e] at h

section Right

variable (P A : F.Carrier Y) (hμ : CodeFamily.Carrier.Hom (A.tensor A) A (coordinateCopy (C := Y))ᴴ)
  (hu : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) A (onesCol Y))
  (hρ : CodeFamily.Carrier.Hom (P.tensor A) P (coordinateCopy (C := Y))ᴴ)
  (pP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V * Vᴴ))
  (pA : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass A sort R.ι) (V * Vᴴ))
  (pPA : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (P.tensor A) sort R.ι) (V * Vᴴ))

/-- The associativity of the opened right action, for a product read through the comparison. -/
theorem wireRight_assoc_of
    (mul : (carrierData R A hV hp pA).letter ⊗ (carrierData R A hV hp pA).letter ⟶
      (carrierData R A hV hp pA).letter)
    (hm : mul = (carrierTensorIso R A A hV hp pA pA (passesCarrier_tensor R hV hp A A pA pA)).hom ≫
      carrierHom R hV hp hμ (passesCarrier_tensor R hV hp A A pA pA) pA) :
    ((carrierData R P hV hp pP).letter ◁ mul) ≫
        (carrierTensorIso R P A hV hp pP pA pPA).hom ≫ carrierHom R hV hp hρ pPA pP =
      (α_ _ _ _).inv ≫
        (((carrierTensorIso R P A hV hp pP pA pPA).hom ≫ carrierHom R hV hp hρ pPA pP) ▷
          (carrierData R A hV hp pA).letter) ≫
        (carrierTensorIso R P A hV hp pP pA pPA).hom ≫ carrierHom R hV hp hρ pPA pP := by
  have pAA := passesCarrier_tensor R hV hp A A pA pA
  have pP_AA := passesCarrier_tensor R hV hp P (A.tensor A) pP pAA
  have pPA_A := passesCarrier_tensor R hV hp (P.tensor A) A pPA pA
  subst hm
  have nat1 := carrierTensorIso_natural R hV hp (CodeFamily.Carrier.Hom.id P) hμ pP pAA pP_AA pP pA pPA
  have nat2 := carrierTensorIso_natural R hV hp hρ (CodeFamily.Carrier.Hom.id A) pPA pA pPA_A pP pA pPA
  have as := carrierTensorIso_assoc' R hV hp P A A pP pA pA pPA pAA pPA_A pP_AA
  rw [carrierHom_id, MonoidalCategory.id_tensorHom] at nat1
  rw [carrierHom_id, MonoidalCategory.tensorHom_id] at nat2
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [← reassoc_of% nat1, ← reassoc_of% nat2, ← reassoc_of% as, Iso.inv_hom_id_assoc,
    carrierHom_comp, carrierHom_comp, carrierHom_comp]
  congr 2
  apply carrierHom_congr
  have h := copyAdj_rightAssoc (Y := Y)
  simp only [Matrix.mul_assoc] at h ⊢
  exact h

/-- The unit law of the opened right action, for a unit read through the comparison. -/
theorem wireRight_unit_of (unit : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ (carrierData R A hV hp pA).letter)
    (hn : unit = (unitCarrierIso R hV hp (passesCarrier_unitC R hV hp)).hom ≫
      carrierHom R hV hp hu (passesCarrier_unitC R hV hp) pA) :
    (ρ_ (carrierData R P hV hp pP).letter).inv ≫ ((carrierData R P hV hp pP).letter ◁ unit) ≫
        (carrierTensorIso R P A hV hp pP pA pPA).hom ≫ carrierHom R hV hp hρ pPA pP = 𝟙 _ := by
  have pU := passesCarrier_unitC R hV hp
  have pPU := passesCarrier_tensor R hV hp P (CodeFamily.Carrier.unitC F) pP pU
  subst hn
  have nat1 := carrierTensorIso_natural R hV hp (CodeFamily.Carrier.Hom.id P) hu pP pU pPU pP pA pPA
  rw [carrierHom_id, MonoidalCategory.id_tensorHom] at nat1
  have ru := carrierTensorIso_rightUnit' R hV hp P pU pP pPU
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← reassoc_of% nat1, reassoc_of% ru, carrierHom_comp, carrierHom_comp,
    carrierHom_congr R hV hp _ (CodeFamily.Carrier.Hom.id P), carrierHom_id]
  have h := copyAdj_rightUnit (Y := Y)
  simp only [Matrix.mul_assoc] at h ⊢
  exact h

/-- The dagger law of the opened right action, for a product and unit read through the
comparison. -/
theorem wireRight_dagger_of
    (mul : (carrierData R A hV hp pA).letter ⊗ (carrierData R A hV hp pA).letter ⟶
      (carrierData R A hV hp pA).letter)
    (hm : mul = (carrierTensorIso R A A hV hp pA pA (passesCarrier_tensor R hV hp A A pA pA)).hom ≫
      carrierHom R hV hp hμ (passesCarrier_tensor R hV hp A A pA pA) pA)
    (unit : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ (carrierData R A hV hp pA).letter)
    (hn : unit = (unitCarrierIso R hV hp (passesCarrier_unitC R hV hp)).hom ≫
      carrierHom R hV hp hu (passesCarrier_unitC R hV hp) pA) :
    (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
        ((carrierTensorIso R P A hV hp pP pA pPA).hom ≫ carrierHom R hV hp hρ pPA pP) =
      (ρ_ (carrierData R P hV hp pP).letter).inv ≫
        ((carrierData R P hV hp pP).letter ◁
          (unit ≫ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint mul)) ≫
        (α_ _ _ _).inv ≫
        (((carrierTensorIso R P A hV hp pP pA pPA).hom ≫ carrierHom R hV hp hρ pPA pP) ▷
          (carrierData R A hV hp pA).letter) := by
  have pU := passesCarrier_unitC R hV hp
  have pPU := passesCarrier_tensor R hV hp P (CodeFamily.Carrier.unitC F) pP pU
  have pAA := passesCarrier_tensor R hV hp A A pA pA
  have pP_AA := passesCarrier_tensor R hV hp P (A.tensor A) pP pAA
  have pPA_A := passesCarrier_tensor R hV hp (P.tensor A) A pPA pA
  subst hm hn
  have eL : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint ((carrierTensorIso R P A hV hp pP pA pPA).hom ≫ carrierHom R hV hp hρ pPA pP) =
      carrierHom R hV hp hρ.adjoint pP pPA ≫ (carrierTensorIso R P A hV hp pP pA pPA).inv := by
    rw [(BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint_comp, adj_carrierHom]
    rfl
  have eM : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint ((carrierTensorIso R A A hV hp pA pA pAA).hom ≫ carrierHom R hV hp hμ pAA pA) =
      carrierHom R hV hp hμ.adjoint pA pAA ≫ (carrierTensorIso R A A hV hp pA pA pAA).inv := by
    rw [(BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint_comp, adj_carrierHom]
    rfl
  rw [eL, eM, Iso.comp_inv_eq]
  have nat1 := carrierTensorIso_natural R hV hp (CodeFamily.Carrier.Hom.id P) (hu.comp hμ.adjoint)
    pP pU pPU pP pAA pP_AA
  rw [carrierHom_id, MonoidalCategory.id_tensorHom] at nat1
  have nat2 := carrierTensorIso_natural R hV hp hρ (CodeFamily.Carrier.Hom.id A) pPA pA pPA_A pP pA pPA
  rw [carrierHom_id, MonoidalCategory.tensorHom_id] at nat2
  have as := carrierTensorIso_assoc' R hV hp P A A pP pA pA pPA pAA pPA_A pP_AA
  have ru := carrierTensorIso_rightUnit' R hV hp P pU pP pPU
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [← carrierHom_comp R hV hp hu hμ.adjoint pU pA pAA, MonoidalCategory.whiskerLeft_comp,
    Category.assoc] at nat1
  rw [← nat2, ← reassoc_of% as, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_inv_hom_assoc,
    ← reassoc_of% nat1, reassoc_of% ru, carrierHom_comp, carrierHom_comp, carrierHom_comp]
  apply carrierHom_congr
  have h := copyAdj_rightDagger (Y := Y)
  simp only [Matrix.mul_assoc] at h ⊢
  exact h.symm

/-- **The opened right action is associative.** -/
theorem wireRight_assoc :
    ((carrierData R P hV hp pP).letter ◁
        (letterAlg R A coordinateCopy_specialDaggerFrobenius hV hp hμ hu pA).mul) ≫
        (carrierTensorIso R P A hV hp pP pA pPA).hom ≫ carrierHom R hV hp hρ pPA pP =
      (α_ _ _ _).inv ≫
        (((carrierTensorIso R P A hV hp pP pA pPA).hom ≫ carrierHom R hV hp hρ pPA pP) ▷
          (carrierData R A hV hp pA).letter) ≫
        (carrierTensorIso R P A hV hp pP pA pPA).hom ≫ carrierHom R hV hp hρ pPA pP :=
  wireRight_assoc_of R hV hp P A hμ hρ pP pA pPA _
    (letterMul_eq R A coordinateCopy_specialDaggerFrobenius hV hp hμ hu pA _)

/-- **The opened right action is unital.** -/
theorem wireRight_unit :
    (ρ_ (carrierData R P hV hp pP).letter).inv ≫ ((carrierData R P hV hp pP).letter ◁
        (letterAlg R A coordinateCopy_specialDaggerFrobenius hV hp hμ hu pA).unit) ≫
        (carrierTensorIso R P A hV hp pP pA pPA).hom ≫ carrierHom R hV hp hρ pPA pP = 𝟙 _ :=
  wireRight_unit_of R hV hp P A hu hρ pP pA pPA _
    (letterUnit_eq R A coordinateCopy_specialDaggerFrobenius hV hp hμ hu pA _)

/-- **The opened right action is a dagger action.** -/
theorem wireRight_dagger :
    ActDagger (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))
      (N := letterAlg R A coordinateCopy_specialDaggerFrobenius hV hp hμ hu pA)
      (carrierData R P hV hp pP).letter
      ((carrierTensorIso R P A hV hp pP pA pPA).hom ≫ carrierHom R hV hp hρ pPA pP) :=
  wireRight_dagger_of R hV hp P A hμ hu hρ pP pA pPA _
    (letterMul_eq R A coordinateCopy_specialDaggerFrobenius hV hp hμ hu pA _) _
    (letterUnit_eq R A coordinateCopy_specialDaggerFrobenius hV hp hμ hu pA _)

end Right

section LeftGeneral

variable {Z : Type} [Fintype Z] [DecidableEq Z] (P : F.Carrier Z) (A : F.Carrier Y)
  (hμ : CodeFamily.Carrier.Hom (A.tensor A) A (coordinateCopy (C := Y))ᴴ)
  (hu : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) A (onesCol Y))
  {ν : Matrix Z (Y × Z) ℂ} (hν : CodeFamily.Carrier.Hom (A.tensor P) P ν)
  (pP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V * Vᴴ))
  (pA : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass A sort R.ι) (V * Vᴴ))
  (pAP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (A.tensor P) sort R.ι) (V * Vᴴ))

/-- The associativity of the opened left action of a natural map `ν` with the associativity of its
matrix, for a product read through the comparison. -/
theorem leftAct_assoc_of
    (mul : (carrierData R A hV hp pA).letter ⊗ (carrierData R A hV hp pA).letter ⟶
      (carrierData R A hV hp pA).letter)
    (hm : mul = (carrierTensorIso R A A hV hp pA pA (passesCarrier_tensor R hV hp A A pA pA)).hom ≫
      carrierHom R hV hp hμ (passesCarrier_tensor R hV hp A A pA pA) pA)
    (assocM : ν * ((coordinateCopy (C := Y))ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) *
        CodeFamily.Carrier.assocMat Y Y Z = ν * ((1 : Matrix Y Y ℂ) ⊗ₖ ν)) :
    (mul ▷ (carrierData R P hV hp pP).letter) ≫
        (carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP =
      (α_ _ _ _).hom ≫ ((carrierData R A hV hp pA).letter ◁
        ((carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP)) ≫
        (carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP := by
  have pAA := passesCarrier_tensor R hV hp A A pA pA
  have pAA_P := passesCarrier_tensor R hV hp (A.tensor A) P pAA pP
  have pA_AP := passesCarrier_tensor R hV hp A (A.tensor P) pA pAP
  subst hm
  have nat1 := carrierTensorIso_natural R hV hp hμ (CodeFamily.Carrier.Hom.id P) pAA pP pAA_P pA pP pAP
  have nat2 := carrierTensorIso_natural R hV hp (CodeFamily.Carrier.Hom.id A) hν pA pAP pA_AP pA pP pAP
  rw [carrierHom_id, MonoidalCategory.tensorHom_id] at nat1
  rw [carrierHom_id, MonoidalCategory.id_tensorHom] at nat2
  have as := carrierTensorIso_assoc' R hV hp A A P pA pA pP pAA pAP pAA_P pA_AP
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [← reassoc_of% nat1, ← reassoc_of% nat2, ← reassoc_of% as, carrierHom_comp, carrierHom_comp,
    carrierHom_comp]
  congr 3
  apply carrierHom_congr
  simp only [Matrix.mul_assoc] at assocM ⊢
  exact assocM

/-- The unit law of the opened left action of a natural map `ν` with the unit law of its matrix, for a
unit read through the comparison. -/
theorem leftAct_unit_of (unit : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ (carrierData R A hV hp pA).letter)
    (hn : unit = (unitCarrierIso R hV hp (passesCarrier_unitC R hV hp)).hom ≫
      carrierHom R hV hp hu (passesCarrier_unitC R hV hp) pA)
    (unitM : ν * (onesCol Y ⊗ₖ (1 : Matrix Z Z ℂ)) * (CodeFamily.Carrier.leftUnitorMat Z)ᴴ = 1) :
    (λ_ (carrierData R P hV hp pP).letter).inv ≫ (unit ▷ (carrierData R P hV hp pP).letter) ≫
        (carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP = 𝟙 _ := by
  have pU := passesCarrier_unitC R hV hp
  have pUP := passesCarrier_tensor R hV hp (CodeFamily.Carrier.unitC F) P pU pP
  subst hn
  have nat1 := carrierTensorIso_natural R hV hp hu (CodeFamily.Carrier.Hom.id P) pU pP pUP pA pP pAP
  rw [carrierHom_id, MonoidalCategory.tensorHom_id] at nat1
  have lu := carrierTensorIso_leftUnit' R hV hp P pU pP pUP
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [← reassoc_of% nat1, reassoc_of% lu, carrierHom_comp, carrierHom_comp,
    carrierHom_congr R hV hp _ (CodeFamily.Carrier.Hom.id P), carrierHom_id]
  simp only [Matrix.mul_assoc] at unitM ⊢
  exact unitM

/-- The dagger law of the opened left action of a natural map `ν` with the dagger law of its matrix, for
a product and unit read through the comparison. -/
theorem leftAct_dagger_of
    (mul : (carrierData R A hV hp pA).letter ⊗ (carrierData R A hV hp pA).letter ⟶
      (carrierData R A hV hp pA).letter)
    (hm : mul = (carrierTensorIso R A A hV hp pA pA (passesCarrier_tensor R hV hp A A pA pA)).hom ≫
      carrierHom R hV hp hμ (passesCarrier_tensor R hV hp A A pA pA) pA)
    (unit : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ (carrierData R A hV hp pA).letter)
    (hn : unit = (unitCarrierIso R hV hp (passesCarrier_unitC R hV hp)).hom ≫
      carrierHom R hV hp hu (passesCarrier_unitC R hV hp) pA)
    (daggerM : ((1 : Matrix Y Y ℂ) ⊗ₖ ν) * (CodeFamily.Carrier.assocMat Y Y Z)ᴴ *
      (((coordinateCopy (C := Y))ᴴᴴ * onesCol Y) ⊗ₖ (1 : Matrix Z Z ℂ)) *
      (CodeFamily.Carrier.leftUnitorMat Z)ᴴ = νᴴ) :
    (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
        ((carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP) =
      (λ_ (carrierData R P hV hp pP).letter).inv ≫
        ((unit ≫ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint mul) ▷
          (carrierData R P hV hp pP).letter) ≫ (α_ _ _ _).hom ≫
        ((carrierData R A hV hp pA).letter ◁
          ((carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP)) := by
  have pU := passesCarrier_unitC R hV hp
  have pUP := passesCarrier_tensor R hV hp (CodeFamily.Carrier.unitC F) P pU pP
  have pAA := passesCarrier_tensor R hV hp A A pA pA
  have pAA_P := passesCarrier_tensor R hV hp (A.tensor A) P pAA pP
  have pA_AP := passesCarrier_tensor R hV hp A (A.tensor P) pA pAP
  subst hm hn
  have eL : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
      ((carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP) =
      carrierHom R hV hp hν.adjoint pP pAP ≫ (carrierTensorIso R A P hV hp pA pP pAP).inv := by
    rw [(BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint_comp, adj_carrierHom]
    rfl
  have eM : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
      ((carrierTensorIso R A A hV hp pA pA pAA).hom ≫ carrierHom R hV hp hμ pAA pA) =
      carrierHom R hV hp hμ.adjoint pA pAA ≫ (carrierTensorIso R A A hV hp pA pA pAA).inv := by
    rw [(BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint_comp, adj_carrierHom]
    rfl
  rw [eL, eM, Iso.comp_inv_eq]
  have nat1 := carrierTensorIso_natural R hV hp (hu.comp hμ.adjoint) (CodeFamily.Carrier.Hom.id P)
    pU pP pUP pAA pP pAA_P
  rw [carrierHom_id, MonoidalCategory.tensorHom_id] at nat1
  rw [← carrierHom_comp R hV hp hu hμ.adjoint pU pA pAA, MonoidalCategory.comp_whiskerRight,
    Category.assoc] at nat1
  have nat2 := carrierTensorIso_natural R hV hp (CodeFamily.Carrier.Hom.id A) hν pA pAP pA_AP pA pP pAP
  rw [carrierHom_id, MonoidalCategory.id_tensorHom] at nat2
  have as := carrierTensorIso_assoc R hV hp A A P pA pA pP pAA pAP pAA_P pA_AP
  have lu := carrierTensorIso_leftUnit' R hV hp P pU pP pUP
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [← nat2, ← reassoc_of% as, MonoidalCategory.inv_hom_whiskerRight_assoc,
    ← reassoc_of% nat1, reassoc_of% lu, carrierHom_comp, carrierHom_comp, carrierHom_comp]
  apply carrierHom_congr
  simp only [Matrix.mul_assoc] at daggerM ⊢
  exact daggerM.symm

end LeftGeneral

section Left

variable (P A : F.Carrier Y) (hμ : CodeFamily.Carrier.Hom (A.tensor A) A (coordinateCopy (C := Y))ᴴ)
  (hu : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) A (onesCol Y))
  (hν : CodeFamily.Carrier.Hom (A.tensor P) P (coordinateCopy (C := Y))ᴴ)
  (pP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V * Vᴴ))
  (pA : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass A sort R.ι) (V * Vᴴ))
  (pAP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (A.tensor P) sort R.ι) (V * Vᴴ))

/-- The associativity of the opened left action, for a product read through the comparison. -/
theorem wireLeft_assoc_of
    (mul : (carrierData R A hV hp pA).letter ⊗ (carrierData R A hV hp pA).letter ⟶
      (carrierData R A hV hp pA).letter)
    (hm : mul = (carrierTensorIso R A A hV hp pA pA (passesCarrier_tensor R hV hp A A pA pA)).hom ≫
      carrierHom R hV hp hμ (passesCarrier_tensor R hV hp A A pA pA) pA) :
    (mul ▷ (carrierData R P hV hp pP).letter) ≫
        (carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP =
      (α_ _ _ _).hom ≫ ((carrierData R A hV hp pA).letter ◁
        ((carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP)) ≫
        (carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP :=
  leftAct_assoc_of R hV hp P A hμ hν pP pA pAP mul hm copyAdj_leftAssoc

/-- The unit law of the opened left action, for a unit read through the comparison. -/
theorem wireLeft_unit_of (unit : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ (carrierData R A hV hp pA).letter)
    (hn : unit = (unitCarrierIso R hV hp (passesCarrier_unitC R hV hp)).hom ≫
      carrierHom R hV hp hu (passesCarrier_unitC R hV hp) pA) :
    (λ_ (carrierData R P hV hp pP).letter).inv ≫ (unit ▷ (carrierData R P hV hp pP).letter) ≫
        (carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP = 𝟙 _ :=
  leftAct_unit_of R hV hp P A hu hν pP pA pAP unit hn copyAdj_leftUnit

/-- The dagger law of the opened left action, for a product and unit read through the
comparison. -/
theorem wireLeft_dagger_of
    (mul : (carrierData R A hV hp pA).letter ⊗ (carrierData R A hV hp pA).letter ⟶
      (carrierData R A hV hp pA).letter)
    (hm : mul = (carrierTensorIso R A A hV hp pA pA (passesCarrier_tensor R hV hp A A pA pA)).hom ≫
      carrierHom R hV hp hμ (passesCarrier_tensor R hV hp A A pA pA) pA)
    (unit : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ (carrierData R A hV hp pA).letter)
    (hn : unit = (unitCarrierIso R hV hp (passesCarrier_unitC R hV hp)).hom ≫
      carrierHom R hV hp hu (passesCarrier_unitC R hV hp) pA) :
    (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
        ((carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP) =
      (λ_ (carrierData R P hV hp pP).letter).inv ≫
        ((unit ≫ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint mul) ▷
          (carrierData R P hV hp pP).letter) ≫ (α_ _ _ _).hom ≫
        ((carrierData R A hV hp pA).letter ◁
          ((carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP)) :=
  leftAct_dagger_of R hV hp P A hμ hu hν pP pA pAP mul hm unit hn copyAdj_leftDagger

/-- **The opened left action is associative.** -/
theorem wireLeft_assoc :
    ((letterAlg R A coordinateCopy_specialDaggerFrobenius hV hp hμ hu pA).mul ▷
        (carrierData R P hV hp pP).letter) ≫
        (carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP =
      (α_ _ _ _).hom ≫ ((carrierData R A hV hp pA).letter ◁
        ((carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP)) ≫
        (carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP :=
  wireLeft_assoc_of R hV hp P A hμ hν pP pA pAP _
    (letterMul_eq R A coordinateCopy_specialDaggerFrobenius hV hp hμ hu pA _)

/-- **The opened left action is unital.** -/
theorem wireLeft_unit :
    (λ_ (carrierData R P hV hp pP).letter).inv ≫
        ((letterAlg R A coordinateCopy_specialDaggerFrobenius hV hp hμ hu pA).unit ▷
          (carrierData R P hV hp pP).letter) ≫
        (carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP = 𝟙 _ :=
  wireLeft_unit_of R hV hp P A hu hν pP pA pAP _
    (letterUnit_eq R A coordinateCopy_specialDaggerFrobenius hV hp hμ hu pA _)

/-- **The opened left action is a dagger action.** -/
theorem wireLeft_dagger :
    MoritaWire.LeftDagger (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))
      (letterAlg R A coordinateCopy_specialDaggerFrobenius hV hp hμ hu pA)
      (W := (carrierData R P hV hp pP).letter)
      ((carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP) :=
  wireLeft_dagger_of R hV hp P A hμ hu hν pP pA pAP _
    (letterMul_eq R A coordinateCopy_specialDaggerFrobenius hV hp hμ hu pA _) _
    (letterUnit_eq R A coordinateCopy_specialDaggerFrobenius hV hp hμ hu pA _)

end Left

section Seed

/-- **The opened seed is the opened state after the unit comparison.** -/
theorem seed_eq_unitState (P : F.Carrier Y)
    (pP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V * Vᴴ))
    (pU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
      (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι) (V * Vᴴ))
    {w : Matrix Y Unit ℂ} (hw : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) P w)
    (lit : (carrierData R P hV hp pP).PassesLiterally w) :
    (carrierData R P hV hp pP).seed lit =
      (unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hw pU pP := by
  apply BimCat.mat_injective
  rw [BimCat.mat_comp]
  change Fine.unitColumns (cornerRefFrobenius hV) (carrierData R P hV hp pP).letter.bim
      ((carrierData R P hV hp pP).seedVec w) =
    BimCat.mat (carrierHom R hV hp hw pU pP) * Fine.unitColumns (cornerRefFrobenius hV)
      (carrierData R (CodeFamily.Carrier.unitC F) hV hp pU).letter.bim _
  rw [mat_comp_unitColumns]
  congr 1
  ext ⟨j, y⟩ ⟨⟩
  change ((Vᴴ * R.unitCol) ⊗ₖ w) (j, (y : Y)) ((), ()) =
    (((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ w) *
      ((Vᴴ * R.unitCol) ⊗ₖ (1 : Matrix Unit Unit ℂ)).submatrix id (fun _ => ((), ()))) (j, (y : Y)) ()
  rw [Matrix.mul_apply]
  simp [Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_comm]

variable (P A : F.Carrier Y)
  (hρ : CodeFamily.Carrier.Hom (P.tensor A) P (coordinateCopy (C := Y))ᴴ)
  (hν : CodeFamily.Carrier.Hom (A.tensor P) P (coordinateCopy (C := Y))ᴴ)
  (pP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V * Vᴴ))
  (pA : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass A sort R.ι) (V * Vᴴ))
  (pPA : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (P.tensor A) sort R.ι) (V * Vᴴ))
  (pAP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (A.tensor P) sort R.ι) (V * Vᴴ))

/-- **The seed is central for the two opened actions** (Lemma 15.16: `n v = v n`, by opening
the two coordinate actions on the old-natural seed): for a state `w` of `P` natural for the codes
and passed literally, `n v = v n` for the opened pointwise products. -/
theorem wireSeed_central {w : Matrix Y Unit ℂ}
    (hw : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) P w)
    (lit : (carrierData R P hV hp pP).PassesLiterally w) :
    (ρ_ (carrierData R A hV hp pA).letter).inv ≫
        ((carrierData R A hV hp pA).letter ◁ (carrierData R P hV hp pP).seed lit) ≫
        (carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP =
      (λ_ (carrierData R A hV hp pA).letter).inv ≫
        ((carrierData R P hV hp pP).seed lit ▷ (carrierData R A hV hp pA).letter) ≫
        (carrierTensorIso R P A hV hp pP pA pPA).hom ≫ carrierHom R hV hp hρ pPA pP := by
  have pU := passesCarrier_unitC R hV hp
  have pAU := passesCarrier_tensor R hV hp A (CodeFamily.Carrier.unitC F) pA pU
  have pUA := passesCarrier_tensor R hV hp (CodeFamily.Carrier.unitC F) A pU pA
  rw [seed_eq_unitState R hV hp P pP pU hw lit]
  have n1 := carrierTensorIso_natural R hV hp (CodeFamily.Carrier.Hom.id A) hw pA pU pAU pA pP pAP
  have n2 := carrierTensorIso_natural R hV hp hw (CodeFamily.Carrier.Hom.id A) pU pA pUA pP pA pPA
  rw [carrierHom_id, MonoidalCategory.id_tensorHom] at n1
  rw [carrierHom_id, MonoidalCategory.tensorHom_id] at n2
  have ru := carrierTensorIso_rightUnit' R hV hp A pU pA pAU
  have lu := carrierTensorIso_leftUnit' R hV hp A pU pA pUA
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [← reassoc_of% n1, ← reassoc_of% n2, reassoc_of% ru, reassoc_of% lu, carrierHom_comp,
    carrierHom_comp, carrierHom_comp, carrierHom_comp]
  apply carrierHom_congr
  have h := copyAdj_seed_right (Y := Y) w
  simp only [Matrix.mul_assoc] at h ⊢
  exact h

end Seed

end Resolution

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains

namespace OuterOpening

variable {q : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F)
  {L1 AL : F.Carrier (Fin q)}
  {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (hM : ∀ t, CarrierMagic (AL.pass t)) (hU : ∀ t, CarrierRowUnit (AL.pass t))
  (pass_l1 : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass L1 O.sort O.res.ι)
    (V * Vᴴ))
  (pass_al : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass AL O.sort O.res.ι)
    (V * Vᴴ))

section Right

variable (hρ : CodeFamily.Carrier.Hom (L1.tensor AL) L1 (coordinateCopy (C := Fin q))ᴴ)
  (passL1AL : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol
    (F.compPass (L1.tensor AL) O.sort O.res.ι) (V * Vᴴ))

/-- **`r_W` is associative** (Lemma 15.16): the law `ra` of the right action of
`N = F(A_L)` on the wire. -/
theorem wireRightAct_assoc :
    ((carrierData O.res L1 hV hp pass_l1).letter ◁
        (Decision.Spaces.Pair.BalObj.toBimFrobenius (openedFrobeniusAlgebra
          (fun _ : Unit => carrierLetterData O.res AL hV hp hM hU pass_al) ())).mul) ≫
        O.wireRightAct hV hp hρ pass_l1 pass_al passL1AL =
      (α_ _ _ _).inv ≫ (O.wireRightAct hV hp hρ pass_l1 pass_al passL1AL ▷
        (carrierData O.res AL hV hp pass_al).letter) ≫ O.wireRightAct hV hp hρ pass_l1 pass_al passL1AL :=
  wireRight_assoc O.res hV hp L1 AL (CodeFamily.Carrier.hom_copy_of_carrierMagic AL hM) (hom_onesCol AL hU) hρ
    pass_l1 pass_al passL1AL

/-- **`r_W` is unital** (the law `ru`). -/
theorem wireRightAct_unit :
    (ρ_ (carrierData O.res L1 hV hp pass_l1).letter).inv ≫ ((carrierData O.res L1 hV hp pass_l1).letter ◁
        (Decision.Spaces.Pair.BalObj.toBimFrobenius (openedFrobeniusAlgebra
          (fun _ : Unit => carrierLetterData O.res AL hV hp hM hU pass_al) ())).unit) ≫
        O.wireRightAct hV hp hρ pass_l1 pass_al passL1AL = 𝟙 _ :=
  wireRight_unit O.res hV hp L1 AL (CodeFamily.Carrier.hom_copy_of_carrierMagic AL hM) (hom_onesCol AL hU) hρ
    pass_l1 pass_al passL1AL

/-- **`r_W` is a dagger action** (the law `rd`). -/
theorem wireRightAct_dagger :
    ActDagger (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))
      (N := Decision.Spaces.Pair.BalObj.toBimFrobenius (openedFrobeniusAlgebra
          (fun _ : Unit => carrierLetterData O.res AL hV hp hM hU pass_al) ()))
      (carrierData O.res L1 hV hp pass_l1).letter (O.wireRightAct hV hp hρ pass_l1 pass_al passL1AL) :=
  wireRight_dagger O.res hV hp L1 AL (CodeFamily.Carrier.hom_copy_of_carrierMagic AL hM) (hom_onesCol AL hU) hρ
    pass_l1 pass_al passL1AL

end Right

section Left

variable (hl : CodeFamily.Carrier.Hom (AL.tensor L1) L1 (coordinateCopy (C := Fin q))ᴴ)
  (passALL1 : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol
    (F.compPass (AL.tensor L1) O.sort O.res.ι) (V * Vᴴ))

/-- **`λ_W` is associative** (Lemma 15.16, `W = Np ⊗_A M`): the law `la` of the left action. -/
theorem wireLeftAct_assoc :
    ((Decision.Spaces.Pair.BalObj.toBimFrobenius (openedFrobeniusAlgebra
          (fun _ : Unit => carrierLetterData O.res AL hV hp hM hU pass_al) ())).mul ▷
        (carrierData O.res L1 hV hp pass_l1).letter) ≫ O.wireLeftAct hV hp hl pass_l1 pass_al passALL1 =
      (α_ _ _ _).hom ≫ ((carrierData O.res AL hV hp pass_al).letter ◁
        O.wireLeftAct hV hp hl pass_l1 pass_al passALL1) ≫ O.wireLeftAct hV hp hl pass_l1 pass_al passALL1 :=
  wireLeft_assoc O.res hV hp L1 AL (CodeFamily.Carrier.hom_copy_of_carrierMagic AL hM) (hom_onesCol AL hU) hl
    pass_l1 pass_al passALL1

/-- **`λ_W` is unital** (the law `lu`). -/
theorem wireLeftAct_unit :
    (λ_ (carrierData O.res L1 hV hp pass_l1).letter).inv ≫
        ((Decision.Spaces.Pair.BalObj.toBimFrobenius (openedFrobeniusAlgebra
          (fun _ : Unit => carrierLetterData O.res AL hV hp hM hU pass_al) ())).unit ▷
          (carrierData O.res L1 hV hp pass_l1).letter) ≫
        O.wireLeftAct hV hp hl pass_l1 pass_al passALL1 = 𝟙 _ :=
  wireLeft_unit O.res hV hp L1 AL (CodeFamily.Carrier.hom_copy_of_carrierMagic AL hM) (hom_onesCol AL hU) hl
    pass_l1 pass_al passALL1

/-- **`λ_W` is a dagger action** (the law `ld`). -/
theorem wireLeftAct_dagger :
    MoritaWire.LeftDagger (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))
      (Decision.Spaces.Pair.BalObj.toBimFrobenius (openedFrobeniusAlgebra
          (fun _ : Unit => carrierLetterData O.res AL hV hp hM hU pass_al) ()))
      (W := (carrierData O.res L1 hV hp pass_l1).letter) (O.wireLeftAct hV hp hl pass_l1 pass_al passALL1) :=
  wireLeft_dagger O.res hV hp L1 AL (CodeFamily.Carrier.hom_copy_of_carrierMagic AL hM) (hom_onesCol AL hU) hl
    pass_l1 pass_al passALL1

end Left

/-- **The seed is central for `λ_W` and `r_W`** (Lemma 15.16, the hypothesis `hcent` of
`MoritaWire.seed_act`), for a state `w` of `V_(L,1)` natural for the codes and passed literally
by the opening. -/
theorem wireSeed_central (hρ : CodeFamily.Carrier.Hom (L1.tensor AL) L1 (coordinateCopy (C := Fin q))ᴴ)
    (hl : CodeFamily.Carrier.Hom (AL.tensor L1) L1 (coordinateCopy (C := Fin q))ᴴ)
    (passL1AL : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol
      (F.compPass (L1.tensor AL) O.sort O.res.ι) (V * Vᴴ))
    (passALL1 : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol
      (F.compPass (AL.tensor L1) O.sort O.res.ι) (V * Vᴴ))
    {w : Matrix (Fin q) Unit ℂ} (hw : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) L1 w)
    (lit : (carrierData O.res L1 hV hp pass_l1).PassesLiterally w) :
    (ρ_ (carrierData O.res AL hV hp pass_al).letter).inv ≫
        ((carrierData O.res AL hV hp pass_al).letter ◁ (carrierData O.res L1 hV hp pass_l1).seed lit) ≫
        O.wireLeftAct hV hp hl pass_l1 pass_al passALL1 =
      (λ_ (carrierData O.res AL hV hp pass_al).letter).inv ≫
        ((carrierData O.res L1 hV hp pass_l1).seed lit ▷ (carrierData O.res AL hV hp pass_al).letter) ≫
        O.wireRightAct hV hp hρ pass_l1 pass_al passL1AL :=
  Fine.wireSeed_central O.res hV hp L1 AL hρ hl pass_l1 pass_al passL1AL passALL1 hw lit

/-- A state passed literally by every block of the codes is a natural map from the unit carrier. -/
theorem hom_unitC_of_literal {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)
    {w : Matrix Y Unit ℂ}
    (hw : ∀ s (x x' : F.X s), passageBlock (P.pass s) x x' * w = if x = x' then w else 0) :
    CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) P w := by
  intro s a b
  rw [hw, CodeFamily.Carrier.unitC_block]
  split_ifs <;> simp

/-- **The seed of the wire is central for `λ_W` and `r_W`** (Lemma 15.16; the hypothesis
`hcent` of `MoritaWire.seed_act` at the wire `OuterOpening.wireData`). -/
theorem wireSeed_central' (hρ : CodeFamily.Carrier.Hom (L1.tensor AL) L1 (coordinateCopy (C := Fin q))ᴴ)
    (hl : CodeFamily.Carrier.Hom (AL.tensor L1) L1 (coordinateCopy (C := Fin q))ᴴ)
    (passL1AL : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol
      (F.compPass (L1.tensor AL) O.sort O.res.ι) (V * Vᴴ))
    (passALL1 : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol
      (F.compPass (AL.tensor L1) O.sort O.res.ι) (V * Vᴴ))
    {w : Matrix (Fin q) Unit ℂ}
    (hw : ∀ s (x x' : F.X s), passageBlock (L1.pass s) x x' * w = if x = x' then w else 0) :
    (ρ_ (carrierData O.res AL hV hp pass_al).letter).inv ≫
        ((carrierData O.res AL hV hp pass_al).letter ◁ O.wireSeed L1 hV hp pass_l1 hw) ≫
        O.wireLeftAct hV hp hl pass_l1 pass_al passALL1 =
      (λ_ (carrierData O.res AL hV hp pass_al).letter).inv ≫
        (O.wireSeed L1 hV hp pass_l1 hw ▷ (carrierData O.res AL hV hp pass_al).letter) ≫
        O.wireRightAct hV hp hρ pass_l1 pass_al passL1AL :=
  O.wireSeed_central hV hp pass_l1 pass_al hρ hl passL1AL passALL1 (hom_unitC_of_literal L1 hw) _

end OuterOpening

end SymPlGH.Evaluation.Odd

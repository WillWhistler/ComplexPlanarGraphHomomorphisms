module

public import SymPlGH.Evaluation.Odd.Structure.ShorePairCode
public import SymPlGH.Evaluation.Odd.Chains.PositionCutLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# The unit, product and cup laws of the cut of `P_DD` at a side (Lemmas 15.16 and 43.6)

Lemma 15.16 (the projection `P_DD` of the two letters of the probe fixes the tensor of the units, its sandwich by
the COPY product is `s⁻¹`, and it is closed under the reversal of grades).

The letter algebra `calA = F(D)` of a side is the opening of the COPY carrier `D` of its fine strand: its product is
`Φ F(μ)` and its unit `U F(η)` for the COPY product `μ = Δ^*` and the unit of ones `η` (`letterMul_eq`,
`letterUnit_eq`). On the openings:

* `opened_unit_pairMap`: the pair map `Φ F(A) Φ⁻¹` of a carrier map `A` fixing `η ⊗ η` fixes the tensor of the
  opened units;
* `opened_sandwich_pairMap`: the sandwich `(1 ⊗ m)(F(A) ⊗ 1)(1 ⊗ m^*)` is the pair map of `copySandwich A`
  (three-letter comparisons `tripleL`, `tripleR`, their associators and naturality);
* `opened_nestCup`: the nested Frobenius cup of the opened letter is the opening of the carrier nested cup, whose
  matrix is the vector `nestVec` of the copied outer and inner pairs (`nestCupMat_eq`); so a carrier map whose matrix
  is its own reversed transpose is its own mate under the nested cups (`nestVec_selfMate`,
  `opened_pairMap_selfMate`).

The probe of a side is the corner of `calA` at the position of the side (`positionSplit`), so the three laws pass to
the cut `P̂` of `P_DD` (`positionCut_unit`, `positionCut_sandwich`, `positionCut_selfMate`): `ShoreSide.pddUnit`,
`ShoreSide.pddProduct`, `ShoreSide.pddCup`, and `ShoreSide.shorePairCode` is the coordinate structure of the two
letters of the probe on the span of `1` and `P_DD` with any bank (`ShoreSide.pairCodePDD`);
`ShoreMatrices.shorePairCode` is the left shore with its total-zero pair (`leftPDD`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

/-- `assocᴴ B assoc` is `B` read on the right bracketing. -/
theorem carrierAssocMat_conj {X₁ X₂ X₃ : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    [Fintype X₃] [DecidableEq X₃] (B : Matrix ((X₁ × X₂) × X₃) ((X₁ × X₂) × X₃) ℂ) :
    (CodeFamily.Carrier.assocMat X₁ X₂ X₃)ᴴ * (B * CodeFamily.Carrier.assocMat X₁ X₂ X₃) =
      B.submatrix (Equiv.prodAssoc X₁ X₂ X₃).symm (Equiv.prodAssoc X₁ X₂ X₃).symm := by
  ext ⟨x, y, z⟩ ⟨x', y', z'⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single ((x, y), z)]
  · rw [CodeFamily.Carrier.mul_assocMat_apply]
    simp [CodeFamily.Carrier.assocMat]
  · rintro ⟨⟨a, b⟩, c⟩ _ h
    have hn : ¬(a = x ∧ b = y ∧ c = z) := by
      rintro ⟨rfl, rfl, rfl⟩
      exact h rfl
    simp only [conjTranspose_apply, CodeFamily.Carrier.assocMat, of_apply]
    rw [ite_eq_right hn, star_zero, zero_mul]
  · simp

section NestVec

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The nested cup vector** of `(Y × Y) × (Y × Y)`: the outer pair and the inner pair copied. -/
def nestVec (Y : Type) [DecidableEq Y] : Matrix ((Y × Y) × (Y × Y)) Unit ℂ :=
  Matrix.of fun q _ => if q.1.1 = q.2.2 ∧ q.1.2 = q.2.1 then 1 else 0

/-- Multiplying by the adjoint associator matrix rebrackets the row index. -/
theorem conjAssoc_mul_apply {X₁ X₂ X₃ V' : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    [Fintype X₃] [DecidableEq X₃] (B : Matrix ((X₁ × X₂) × X₃) V' ℂ) (x : X₁) (y : X₂) (z : X₃) (v : V') :
    ((CodeFamily.Carrier.assocMat X₁ X₂ X₃)ᴴ * B) (x, (y, z)) v = B ((x, y), z) v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((x, y), z)]
  · simp [CodeFamily.Carrier.assocMat]
  · rintro ⟨⟨a, b⟩, c⟩ _ h
    have hn : ¬(a = x ∧ b = y ∧ c = z) := by
      rintro ⟨rfl, rfl, rfl⟩
      exact h rfl
    simp only [conjTranspose_apply, CodeFamily.Carrier.assocMat, of_apply]
    rw [ite_eq_right hn, star_zero, zero_mul]
  · simp

/-- The COPY cup `Δ 1`: the identity of the pair. -/
theorem copyCup_apply (a b : Y) :
    ((coordinateCopy (C := Y))ᴴᴴ * onesCol Y) (a, b) () = if a = b then 1 else 0 := by
  rw [conjTranspose_conjTranspose, Matrix.mul_apply]
  simp only [coordinateCopy, onesCol, of_apply, mul_one]
  by_cases h : a = b
  · subst h
    rw [Finset.sum_eq_single a (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    simp
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun y _ => by
      rw [ite_eq_right]
      intro e
      exact h ((Prod.mk.injEq _ _ _ _).mp e |>.1.trans ((Prod.mk.injEq _ _ _ _).mp e).2.symm)

/-- Entries of the inner cup matrix are Kronecker deltas `[x = y][z = w]`. -/
theorem innerCupMat_apply (x y z w : Y) :
    (((CodeFamily.Carrier.assocMat Y Y Y)ᴴ * (((coordinateCopy (C := Y))ᴴᴴ * onesCol Y) ⊗ₖ (1 : Matrix Y Y ℂ))) *
      (CodeFamily.Carrier.leftUnitorMat Y)ᴴ) (x, (y, z)) w = if x = y ∧ z = w then 1 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [conjAssoc_mul_apply, kroneckerMap_apply, copyCup_apply, Matrix.one_apply, conjTranspose_apply,
    CodeFamily.Carrier.leftUnitorMat, of_apply, Fintype.univ_punit, Finset.sum_singleton]
  by_cases h1 : x = y <;> by_cases h2 : z = w <;> simp [h1, h2]

/-- **The matrix of the carrier nested cup is the nested cup vector.** -/
theorem nestCupMat_eq :
    CodeFamily.Carrier.assocMat Y Y (Y × Y) * (((1 : Matrix Y Y ℂ) ⊗ₖ
      (((CodeFamily.Carrier.assocMat Y Y Y)ᴴ * (((coordinateCopy (C := Y))ᴴᴴ * onesCol Y) ⊗ₖ (1 : Matrix Y Y ℂ))) *
        (CodeFamily.Carrier.leftUnitorMat Y)ᴴ)) * ((coordinateCopy (C := Y))ᴴᴴ * onesCol Y)) = nestVec Y := by
  ext ⟨⟨a, b⟩, c, e⟩ ⟨⟩
  rw [CodeFamily.Carrier.assocMat_mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, innerCupMat_apply, copyCup_apply, nestVec, of_apply]
  by_cases h1 : b = c <;> by_cases h2 : e = a <;> simp [h1, h2]

/-- **A matrix of a pair equal to its reversed transpose acts equally on both pairs of the nested cup**
(Lemma 15.16: the total-zero projection is closed under the reversal of grades). -/
theorem nestVec_selfMate (A : Matrix (Y × Y) (Y × Y) ℂ)
    (hrev : (Aᵀ).submatrix (Equiv.prodComm Y Y) (Equiv.prodComm Y Y) = A) :
    (A ⊗ₖ (1 : Matrix (Y × Y) (Y × Y) ℂ)) * nestVec Y = ((1 : Matrix (Y × Y) (Y × Y) ℂ) ⊗ₖ A) * nestVec Y := by
  ext ⟨⟨y₁, y₂⟩, y₃, y₄⟩ ⟨⟩
  have e1 : ((A ⊗ₖ (1 : Matrix (Y × Y) (Y × Y) ℂ)) * nestVec Y) ((y₁, y₂), (y₃, y₄)) () = A (y₁, y₂) (y₄, y₃) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ((y₄, y₃), (y₃, y₄))]
    · simp [nestVec]
    · rintro ⟨⟨a, b⟩, c, e⟩ _ h
      simp only [kroneckerMap_apply, Matrix.one_apply, nestVec, of_apply]
      by_cases hc : (y₃, y₄) = (c, e)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hc
        have hn : ¬(a = y₄ ∧ b = y₃) := by
          rintro ⟨rfl, rfl⟩
          exact h rfl
        rw [ite_eq_right hn, mul_zero]
      · rw [ite_eq_right hc, mul_zero, zero_mul]
    · simp
  have e2 : (((1 : Matrix (Y × Y) (Y × Y) ℂ) ⊗ₖ A) * nestVec Y) ((y₁, y₂), (y₃, y₄)) () = A (y₃, y₄) (y₂, y₁) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ((y₁, y₂), (y₂, y₁))]
    · simp [nestVec]
    · rintro ⟨⟨a, b⟩, c, e⟩ _ h
      simp only [kroneckerMap_apply, Matrix.one_apply, nestVec, of_apply]
      by_cases hc : (y₁, y₂) = (a, b)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hc
        have hn : ¬(y₁ = e ∧ y₂ = c) := by
          rintro ⟨rfl, rfl⟩
          exact h rfl
        rw [ite_eq_right hn, mul_zero]
      · rw [ite_eq_right hc, zero_mul, zero_mul]
    · simp
  rw [e1, e2]
  have h := congrFun (congrFun hrev (y₁, y₂)) (y₄, y₃)
  simp only [submatrix_apply, transpose_apply, Equiv.prodComm_apply, Prod.swap_prod_mk] at h
  exact h.symm

end NestVec

/-- A matrix fixing the vector of ones fixes the tensor of two columns of ones. -/
theorem mul_onesCol_kron {L : Type} [Fintype L] [DecidableEq L] {Q : Matrix (L × L) (L × L) ℂ}
    (fix : Q *ᵥ (fun _ => 1) = fun _ => 1) : Q * (onesCol L ⊗ₖ onesCol L) = onesCol L ⊗ₖ onesCol L := by
  ext p ⟨⟨⟩, ⟨⟩⟩
  have h := congrFun fix p
  simp only [Matrix.mulVec, dotProduct, mul_one] at h
  simp [Matrix.mul_apply, kroneckerMap_apply, onesCol, h]

section LetterLaws

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)
  (hμ : CodeFamily.Carrier.Hom (P.tensor P) P (coordinateCopy (C := Y))ᴴ)
  (hu : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) P (onesCol Y))
  (pU : CPass R V (CodeFamily.Carrier.unitC F)) (pP : CPass R V P) (pPP : CPass R V (P.tensor P))
  (uZ : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ FO R hV hp P pP)
  (huZ : uZ = (unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hu pU pP)
  (mZ : FO R hV hp P pP ⊗ FO R hV hp P pP ⟶ FO R hV hp P pP)
  (hmZ : mZ = (carrierTensorIso R P P hV hp pP pP pPP).hom ≫ carrierHom R hV hp hμ pPP pP)

include huZ in
/-- **A pair map fixing the tensor of the carrier units fixes the tensor of the opened units.** -/
theorem opened_unit_pairMap {A : Matrix (Y × Y) (Y × Y) ℂ}
    (hA : CodeFamily.Carrier.Hom (P.tensor P) (P.tensor P) A)
    (fix : A * (onesCol Y ⊗ₖ onesCol Y) = onesCol Y ⊗ₖ onesCol Y) :
    (uZ ⊗ₘ uZ) ≫ pairMap R hV hp P pP pPP hA = uZ ⊗ₘ uZ := by
  subst huZ
  have pUU := passesCarrier_tensor R hV hp _ _ pU pU
  have nat := carrierTensorIso_natural R hV hp hu hu pU pU pUU pP pP pPP
  rw [← MonoidalCategory.tensorHom_comp_tensorHom]
  unfold pairMap
  simp only [Category.assoc]
  rw [← reassoc_of% nat, carrierHom_comp_assoc,
    carrierHom_congr R hV hp ((hu.kron hu).comp hA) (hu.kron hu) fix, reassoc_of% nat, Iso.hom_inv_id,
    Category.comp_id]

include hmZ in
/-- **The sandwich of a pair map by the opened COPY product is the pair map of the copy sandwich**
(Lemma 43.6, on the openings). -/
theorem opened_sandwich_pairMap {A : Matrix (Y × Y) (Y × Y) ℂ}
    (hA : CodeFamily.Carrier.Hom (P.tensor P) (P.tensor P) A)
    (hC : CodeFamily.Carrier.Hom (P.tensor P) (P.tensor P) (copySandwich A))
    (pP_PP : CPass R V (P.tensor (P.tensor P))) (pPP_P : CPass R V ((P.tensor P).tensor P)) :
    (FO R hV hp P pP ◁ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint mZ) ≫
        (α_ (FO R hV hp P pP) (FO R hV hp P pP) (FO R hV hp P pP)).inv ≫
        (pairMap R hV hp P pP pPP hA ▷ FO R hV hp P pP) ≫
        (α_ (FO R hV hp P pP) (FO R hV hp P pP) (FO R hV hp P pP)).hom ≫ (FO R hV hp P pP ◁ mZ) =
      pairMap R hV hp P pP pPP hC := by
  subst hmZ
  have hadj : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
      ((carrierTensorIso R P P hV hp pP pP pPP).hom ≫ carrierHom R hV hp hμ pPP pP) =
      carrierHom R hV hp hμ.adjoint pP pPP ≫ (carrierTensorIso R P P hV hp pP pP pPP).inv := by
    rw [(BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint_comp, adj_carrierHom]
    rfl
  have h3 : (pairMap R hV hp P pP pPP hA ▷ FO R hV hp P pP) ≫ tripleL R hV hp P P P pP pP pP pPP pPP_P =
      tripleL R hV hp P P P pP pP pP pPP pPP_P ≫
        carrierHom R hV hp (hA.kron (CodeFamily.Carrier.Hom.id P)) pPP_P pPP_P :=
    push_whiskerRight P hA pP pP pPP pP pP pPP pP pPP_P pPP_P
  have h5 : (FO R hV hp P pP ◁ (carrierHom R hV hp hμ.adjoint pP pPP ≫
      (carrierTensorIso R P P hV hp pP pP pPP).inv)) ≫ tripleR R hV hp P P P pP pP pP pPP pP_PP =
      (carrierTensorIso R P P hV hp pP pP pPP).hom ≫
        carrierHom R hV hp ((CodeFamily.Carrier.Hom.id P).kron hμ.adjoint) pPP pP_PP := by
    unfold tripleR
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      nat_right P hμ.adjoint pP pP pPP pPP pP_PP]
  have key : ((FO R hV hp P pP ◁ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
        ((carrierTensorIso R P P hV hp pP pP pPP).hom ≫ carrierHom R hV hp hμ pPP pP)) ≫
        (α_ (FO R hV hp P pP) (FO R hV hp P pP) (FO R hV hp P pP)).inv ≫
        (pairMap R hV hp P pP pPP hA ▷ FO R hV hp P pP) ≫
        (α_ (FO R hV hp P pP) (FO R hV hp P pP) (FO R hV hp P pP)).hom ≫
        (FO R hV hp P pP ◁ ((carrierTensorIso R P P hV hp pP pP pPP).hom ≫ carrierHom R hV hp hμ pPP pP))) ≫
        (carrierTensorIso R P P hV hp pP pP pPP).hom =
      (carrierTensorIso R P P hV hp pP pP pPP).hom ≫ carrierHom R hV hp hC pPP pPP := by
    rw [hadj]
    simp only [Category.assoc]
    rw [push_mulRight P hμ pP pP pP pPP pP pP_PP pPP,
      reassoc_of% (push_assoc P P P pP pP pP pPP pPP pPP_P pP_PP), reassoc_of% h3,
      reassoc_of% (push_assocInv P P P pP pP pP pPP pPP pPP_P pP_PP), reassoc_of% h5]
    rw [carrierHom_comp_assoc, carrierHom_comp_assoc, carrierHom_comp_assoc, carrierHom_comp]
    congr 1
    apply carrierHom_congr
    unfold copySandwich
    rw [conjTranspose_conjTranspose, ← Matrix.mul_assoc (A ⊗ₖ (1 : Matrix Y Y ℂ)),
      ← Matrix.mul_assoc (CodeFamily.Carrier.assocMat Y Y Y)ᴴ, carrierAssocMat_conj, Matrix.mul_assoc]
  calc _ = (_ ≫ (carrierTensorIso R P P hV hp pP pP pPP).hom) ≫ (carrierTensorIso R P P hV hp pP pP pPP).inv := by
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = _ := by rw [key, Category.assoc]; rfl

variable (pUP : CPass R V ((CodeFamily.Carrier.unitC F).tensor P)) (pPP_P : CPass R V ((P.tensor P).tensor P))
  (pP_PP : CPass R V (P.tensor (P.tensor P))) (pPP_PP : CPass R V ((P.tensor P).tensor (P.tensor P)))
  (pP_P_PP : CPass R V (P.tensor (P.tensor (P.tensor P))))

/-- The carrier cup `μ^* η` of the COPY letter. -/
abbrev copyCupHom : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) (P.tensor P)
    ((coordinateCopy (C := Y))ᴴᴴ * onesCol Y) :=
  hu.comp hμ.adjoint

/-- The carrier map `x ↦ cup ⊗ x` read on `P ⊗ (P ⊗ P)`, the inner cup of the nested cup. -/
abbrev copyInnerCupHom : CodeFamily.Carrier.Hom P (P.tensor (P.tensor P))
    (((CodeFamily.Carrier.assocMat Y Y Y)ᴴ * (((coordinateCopy (C := Y))ᴴᴴ * onesCol Y) ⊗ₖ (1 : Matrix Y Y ℂ))) *
      (CodeFamily.Carrier.leftUnitorMat Y)ᴴ) :=
  (CodeFamily.Carrier.hom_unitor P).adjoint.comp (((copyCupHom P hμ hu).kron (CodeFamily.Carrier.Hom.id P)).comp
    (CodeFamily.Carrier.Hom.assoc P P P).adjoint)

/-- **The carrier nested cup** of `(P ⊗ P) ⊗ (P ⊗ P)`. -/
abbrev copyNestCupHom : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) ((P.tensor P).tensor (P.tensor P))
    (CodeFamily.Carrier.assocMat Y Y (Y × Y) * (((1 : Matrix Y Y ℂ) ⊗ₖ
      (((CodeFamily.Carrier.assocMat Y Y Y)ᴴ * (((coordinateCopy (C := Y))ᴴᴴ * onesCol Y) ⊗ₖ (1 : Matrix Y Y ℂ))) *
        (CodeFamily.Carrier.leftUnitorMat Y)ᴴ)) * ((coordinateCopy (C := Y))ᴴᴴ * onesCol Y))) :=
  ((copyCupHom P hμ hu).comp ((CodeFamily.Carrier.Hom.id P).kron (copyInnerCupHom P hμ hu))).comp
    (CodeFamily.Carrier.Hom.assoc P P (P.tensor P))

include huZ hmZ pUP pPP_P in
/-- The inner cup of the nested Frobenius cup, read on the openings. -/
theorem opened_innerCup :
    (λ_ (FO R hV hp P pP)).inv ≫ ((uZ ≫ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint mZ) ▷
        FO R hV hp P pP) ≫ (α_ (FO R hV hp P pP) (FO R hV hp P pP) (FO R hV hp P pP)).hom ≫
        tripleR R hV hp P P P pP pP pP pPP pP_PP =
      carrierHom R hV hp (copyInnerCupHom P hμ hu) pP pP_PP := by
  subst huZ hmZ
  have hadj : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
      ((carrierTensorIso R P P hV hp pP pP pPP).hom ≫ carrierHom R hV hp hμ pPP pP) =
      carrierHom R hV hp hμ.adjoint pP pPP ≫ (carrierTensorIso R P P hV hp pP pP pPP).inv := by
    rw [(BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint_comp, adj_carrierHom]
    rfl
  have hl := carrierTensorIso_leftUnit' R hV hp P pU pP pUP
  have hn := nat_left (hV := hV) (hp := hp) P (copyCupHom P hμ hu) pU pPP pP pUP pPP_P
  rw [hadj, push_assoc P P P pP pP pP pPP pPP pPP_P pP_PP]
  unfold tripleL
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [carrierHom_comp, comp_whiskerRight_assoc, reassoc_of% hn, reassoc_of% hl, carrierHom_comp, carrierHom_comp]

include huZ hmZ pUP pPP_P pP_PP pP_P_PP in
/-- **The nested Frobenius cup of the opened letter is the opening of the carrier nested cup.** -/
theorem opened_nestCup :
    nestCup (uZ ≫ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint mZ)
        (uZ ≫ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint mZ) ≫
        (((carrierTensorIso R P P hV hp pP pP pPP).hom ⊗ₘ (carrierTensorIso R P P hV hp pP pP pPP).hom) ≫
          (carrierTensorIso R (P.tensor P) (P.tensor P) hV hp pPP pPP pPP_PP).hom) =
      (unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp (copyNestCupHom P hμ hu) pU pPP_PP := by
  have hi := opened_innerCup R hV hp P hμ hu pU pP pPP uZ huZ mZ hmZ pUP pPP_P pP_PP
  have ha : (α_ (FO R hV hp P pP) (FO R hV hp P pP) (FO R hV hp P pP ⊗ FO R hV hp P pP)).inv ≫
      ((carrierTensorIso R P P hV hp pP pP pPP).hom ⊗ₘ (carrierTensorIso R P P hV hp pP pP pPP).hom) ≫
      (carrierTensorIso R (P.tensor P) (P.tensor P) hV hp pPP pPP pPP_PP).hom =
      (FO R hV hp P pP ◁ tripleR R hV hp P P P pP pP pP pPP pP_PP) ≫
        (carrierTensorIso R P (P.tensor (P.tensor P)) hV hp pP pP_PP pP_P_PP).hom ≫
        carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc P P (P.tensor P)) pP_P_PP pPP_PP := by
    have hp3 := push_assocInv (hV := hV) (hp := hp) P P (P.tensor P) pP pP pPP pPP pP_PP pPP_PP pP_P_PP
    unfold tripleL tripleR at hp3
    unfold tripleR
    rw [MonoidalCategory.tensorHom_def', Category.assoc, ← associator_inv_naturality_right_assoc, hp3]
    simp only [Category.assoc, whiskerLeft_comp]
  have hnr := nat_right (hV := hV) (hp := hp) P (copyInnerCupHom P hμ hu) pP pP pP_PP pPP pP_P_PP
  unfold nestCup
  simp only [Category.assoc]
  rw [ha, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
  simp only [Category.assoc]
  rw [hi, reassoc_of% hnr]
  subst huZ hmZ
  have hadj : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
      ((carrierTensorIso R P P hV hp pP pP pPP).hom ≫ carrierHom R hV hp hμ pPP pP) =
      carrierHom R hV hp hμ.adjoint pP pPP ≫ (carrierTensorIso R P P hV hp pP pP pPP).inv := by
    rw [(BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint_comp, adj_carrierHom]
    rfl
  rw [hadj]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [carrierHom_comp_assoc, carrierHom_comp_assoc, carrierHom_comp]

include huZ hmZ pUP pPP_P pP_PP pPP_PP pP_P_PP in
/-- **A pair map whose carrier matrix acts equally on both pairs of the carrier nested cup is its own mate** under
the nested Frobenius cups of the opened letter. -/
theorem opened_pairMap_selfMate {A : Matrix (Y × Y) (Y × Y) ℂ}
    (hA : CodeFamily.Carrier.Hom (P.tensor P) (P.tensor P) A)
    (hmat : (A ⊗ₖ (1 : Matrix (Y × Y) (Y × Y) ℂ)) *
        (CodeFamily.Carrier.assocMat Y Y (Y × Y) * (((1 : Matrix Y Y ℂ) ⊗ₖ
          (((CodeFamily.Carrier.assocMat Y Y Y)ᴴ * (((coordinateCopy (C := Y))ᴴᴴ * onesCol Y) ⊗ₖ (1 : Matrix Y Y ℂ))) *
            (CodeFamily.Carrier.leftUnitorMat Y)ᴴ)) * ((coordinateCopy (C := Y))ᴴᴴ * onesCol Y))) =
      ((1 : Matrix (Y × Y) (Y × Y) ℂ) ⊗ₖ A) *
        (CodeFamily.Carrier.assocMat Y Y (Y × Y) * (((1 : Matrix Y Y ℂ) ⊗ₖ
          (((CodeFamily.Carrier.assocMat Y Y Y)ᴴ * (((coordinateCopy (C := Y))ᴴᴴ * onesCol Y) ⊗ₖ (1 : Matrix Y Y ℂ))) *
            (CodeFamily.Carrier.leftUnitorMat Y)ᴴ)) * ((coordinateCopy (C := Y))ᴴᴴ * onesCol Y)))) :
    nestCup (uZ ≫ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint mZ)
        (uZ ≫ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint mZ) ≫
        (pairMap R hV hp P pP pPP hA ▷ (FO R hV hp P pP ⊗ FO R hV hp P pP)) =
      nestCup (uZ ≫ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint mZ)
        (uZ ≫ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint mZ) ≫
        ((FO R hV hp P pP ⊗ FO R hV hp P pP) ◁ pairMap R hV hp P pP pPP hA) := by
  have hN := opened_nestCup R hV hp P hμ hu pU pP pPP uZ huZ mZ hmZ pUP pPP_P pP_PP pPP_PP pP_P_PP
  have hpm : pairMap R hV hp P pP pPP hA ≫ (carrierTensorIso R P P hV hp pP pP pPP).hom =
      (carrierTensorIso R P P hV hp pP pP pPP).hom ≫ carrierHom R hV hp hA pPP pPP := by
    unfold pairMap
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hL : (pairMap R hV hp P pP pPP hA ▷ (FO R hV hp P pP ⊗ FO R hV hp P pP)) ≫
      ((carrierTensorIso R P P hV hp pP pP pPP).hom ⊗ₘ (carrierTensorIso R P P hV hp pP pP pPP).hom) ≫
        (carrierTensorIso R (P.tensor P) (P.tensor P) hV hp pPP pPP pPP_PP).hom =
      (((carrierTensorIso R P P hV hp pP pP pPP).hom ⊗ₘ (carrierTensorIso R P P hV hp pP pP pPP).hom) ≫
        (carrierTensorIso R (P.tensor P) (P.tensor P) hV hp pPP pPP pPP_PP).hom) ≫
        carrierHom R hV hp (hA.kron (CodeFamily.Carrier.Hom.id (P.tensor P))) pPP_PP pPP_PP := by
    rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp, hpm,
      ← Category.comp_id (carrierTensorIso R P P hV hp pP pP pPP).hom, ← MonoidalCategory.tensorHom_comp_tensorHom,
      Category.comp_id, MonoidalCategory.tensorHom_id, Category.assoc,
      nat_left (P.tensor P) hA pPP pPP pPP pPP_PP pPP_PP, Category.assoc]
  have hR : ((FO R hV hp P pP ⊗ FO R hV hp P pP) ◁ pairMap R hV hp P pP pPP hA) ≫
      ((carrierTensorIso R P P hV hp pP pP pPP).hom ⊗ₘ (carrierTensorIso R P P hV hp pP pP pPP).hom) ≫
        (carrierTensorIso R (P.tensor P) (P.tensor P) hV hp pPP pPP pPP_PP).hom =
      (((carrierTensorIso R P P hV hp pP pP pPP).hom ⊗ₘ (carrierTensorIso R P P hV hp pP pP pPP).hom) ≫
        (carrierTensorIso R (P.tensor P) (P.tensor P) hV hp pPP pPP pPP_PP).hom) ≫
        carrierHom R hV hp ((CodeFamily.Carrier.Hom.id (P.tensor P)).kron hA) pPP_PP pPP_PP := by
    rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp, hpm,
      ← Category.comp_id (carrierTensorIso R P P hV hp pP pP pPP).hom, ← MonoidalCategory.tensorHom_comp_tensorHom,
      Category.comp_id, MonoidalCategory.id_tensorHom, Category.assoc,
      nat_right (P.tensor P) hA pPP pPP pPP pPP_PP pPP_PP, Category.assoc]
  have hc : carrierHom R hV hp ((copyNestCupHom P hμ hu).comp (hA.kron (CodeFamily.Carrier.Hom.id (P.tensor P))))
      pU pPP_PP = carrierHom R hV hp
        ((copyNestCupHom P hμ hu).comp ((CodeFamily.Carrier.Hom.id (P.tensor P)).kron hA)) pU pPP_PP :=
    carrierHom_congr R hV hp _ _ hmat pU pPP_PP
  have key : (nestCup (uZ ≫ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint mZ)
        (uZ ≫ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint mZ) ≫
        (pairMap R hV hp P pP pPP hA ▷ (FO R hV hp P pP ⊗ FO R hV hp P pP))) ≫
      ((carrierTensorIso R P P hV hp pP pP pPP).hom ⊗ₘ (carrierTensorIso R P P hV hp pP pP pPP).hom) ≫
        (carrierTensorIso R (P.tensor P) (P.tensor P) hV hp pPP pPP pPP_PP).hom =
      (nestCup (uZ ≫ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint mZ)
        (uZ ≫ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint mZ) ≫
        ((FO R hV hp P pP ⊗ FO R hV hp P pP) ◁ pairMap R hV hp P pP pPP hA)) ≫
      ((carrierTensorIso R P P hV hp pP pP pPP).hom ⊗ₘ (carrierTensorIso R P P hV hp pP pP pPP).hom) ≫
        (carrierTensorIso R (P.tensor P) (P.tensor P) hV hp pPP pPP pPP_PP).hom := by
    have lhs : (nestCup (uZ ≫ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint mZ)
          (uZ ≫ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint mZ) ≫
          (pairMap R hV hp P pP pPP hA ▷ (FO R hV hp P pP ⊗ FO R hV hp P pP))) ≫
        (((carrierTensorIso R P P hV hp pP pP pPP).hom ⊗ₘ (carrierTensorIso R P P hV hp pP pP pPP).hom) ≫
          (carrierTensorIso R (P.tensor P) (P.tensor P) hV hp pPP pPP pPP_PP).hom) =
        (unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp
          ((copyNestCupHom P hμ hu).comp (hA.kron (CodeFamily.Carrier.Hom.id (P.tensor P)))) pU pPP_PP := by
      rw [Category.assoc, hL, ← Category.assoc, hN, Category.assoc, carrierHom_comp]
    have rhs : (nestCup (uZ ≫ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint mZ)
          (uZ ≫ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint mZ) ≫
          ((FO R hV hp P pP ⊗ FO R hV hp P pP) ◁ pairMap R hV hp P pP pPP hA)) ≫
        (((carrierTensorIso R P P hV hp pP pP pPP).hom ⊗ₘ (carrierTensorIso R P P hV hp pP pP pPP).hom) ≫
          (carrierTensorIso R (P.tensor P) (P.tensor P) hV hp pPP pPP pPP_PP).hom) =
        (unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp
          ((copyNestCupHom P hμ hu).comp ((CodeFamily.Carrier.Hom.id (P.tensor P)).kron hA)) pU pPP_PP := by
      rw [Category.assoc, hR, ← Category.assoc, hN, Category.assoc, carrierHom_comp]
    rw [lhs, rhs, hc]
  have hinv : (((carrierTensorIso R P P hV hp pP pP pPP).hom ⊗ₘ (carrierTensorIso R P P hV hp pP pP pPP).hom) ≫
        (carrierTensorIso R (P.tensor P) (P.tensor P) hV hp pPP pPP pPP_PP).hom) ≫
      ((carrierTensorIso R (P.tensor P) (P.tensor P) hV hp pPP pPP pPP_PP).inv ≫
        ((carrierTensorIso R P P hV hp pP pP pPP).inv ⊗ₘ (carrierTensorIso R P P hV hp pP pP pPP).inv)) = 𝟙 _ := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.tensorHom_comp_tensorHom, Iso.hom_inv_id,
      MonoidalCategory.id_tensorHom_id]
  calc _ = (_ ≫ (((carrierTensorIso R P P hV hp pP pP pPP).hom ⊗ₘ (carrierTensorIso R P P hV hp pP pP pPP).hom) ≫
        (carrierTensorIso R (P.tensor P) (P.tensor P) hV hp pPP pPP pPP_PP).hom)) ≫
      ((carrierTensorIso R (P.tensor P) (P.tensor P) hV hp pPP pPP pPP_PP).inv ≫
        ((carrierTensorIso R P P hV hp pP pP pPP).inv ⊗ₘ (carrierTensorIso R P P hV hp pP pP pPP).inv)) := by
        rw [Category.assoc, hinv, Category.comp_id]
    _ = _ := by
        rw [key, Category.assoc, hinv]
        erw [Category.comp_id]

end LetterLaws

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Detectors SymPlGH.TwoSorted
open scoped Kronecker

namespace ShoreSide

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ} (σ : ShoreSide F e pt q) (Pd : σ.PDD)
  (O : OuterOpening F) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W) (pWv : CPass O.res V σ.Wv)
  (hi : O.sort i = e σ.s)

/-- **The cut of `P_DD` fixes the tensor of the units of `D`** (Lemma 15.16). -/
theorem pddUnit : σ.PDDUnit Pd O hV hp i pD pA pW pWv hi := by
  have pU := passesCarrier_unitC O.res hV hp
  have pDD := passesCarrier_tensor O.res hV hp _ _ pD pD
  have hU0 := opened_unit_pairMap (R := O.res) (hV := hV) (hp := hp) (P := σ.D)
    (hu := hom_onesCol σ.D σ.D_rowUnit) (pU := pU) (pP := pD) (pPP := pDD)
    (uZ := (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.unit)
    (huZ := letterUnit_eq O.res σ.D coordinateCopy_specialDaggerFrobenius hV hp
      (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic) (hom_onesCol σ.D σ.D_rowUnit) pD pU)
    Pd.hom (mul_onesCol_kron Pd.fix)
  have h := positionCut_unit (σ.shoreHost O hV hp i pD pA pW pWv hi).cA
    (σ.shoreHost O hV hp i pD pA pW pWv hi).p (σ.shoreHost O hV hp i pD pA pW pWv hi).hpA
    (σ.shoreHost O hV hp i pD pA pW pWv hi).k (σ.shoreHost O hV hp i pD pA pW pWv hi).kiso
    (σ.shoreHost O hV hp i pD pA pW pWv hi).krange (σ.shoreProbe O hV hp i pD pA pW pWv hi).DF.unit rfl
    _ hU0
  unfold PDDUnit
  exact congrArg (fun t => (λ_ (𝟙_ _)).inv ≫ t) h

/-- **The sandwich of the cut of `P_DD` by the product of `D` is `s⁻¹`** (Lemma 43.6, on the cut). -/
theorem pddProduct : σ.PDDProduct Pd O hV hp i pD pA pW pWv hi := by
  have pDD := passesCarrier_tensor O.res hV hp _ _ pD pD
  have pD_DD := passesCarrier_tensor O.res hV hp _ _ pD pDD
  have pDD_D := passesCarrier_tensor O.res hV hp _ _ pDD pD
  have hC : Carrier.Hom (σ.D.tensor σ.D) (σ.D.tensor σ.D) (copySandwich Pd.P) := by
    rw [Pd.copy]
    exact (Carrier.Hom.id _).smul _
  have hS0 := opened_sandwich_pairMap (R := O.res) (hV := hV) (hp := hp) (P := σ.D)
    (hμ := Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic) (pP := pD) (pPP := pDD)
    (mZ := (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.mul)
    (hmZ := letterMul_eq O.res σ.D coordinateCopy_specialDaggerFrobenius hV hp
      (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic) (hom_onesCol σ.D σ.D_rowUnit) pD pDD)
    Pd.hom hC pD_DD pDD_D
  have hpm : pairMap O.res hV hp σ.D pD pDD hC = ((Pd.s : ℂ))⁻¹ • 𝟙 _ := by
    unfold pairMap
    rw [carrierHom_congr O.res hV hp hC ((Carrier.Hom.id _).smul ((Pd.s : ℂ))⁻¹) Pd.copy pDD pDD,
      Fine.carrierHom_smul O.res hV hp (Carrier.Hom.id _) _ _ pDD pDD, carrierHom_id, Linear.smul_comp,
      Category.id_comp, Linear.comp_smul, Iso.hom_inv_id]
  have h := positionCut_sandwich (σ.shoreHost O hV hp i pD pA pW pWv hi).cA
    (σ.shoreHost O hV hp i pD pA pW pWv hi).p (σ.shoreHost O hV hp i pD pA pW pWv hi).hpA
    (σ.shoreHost O hV hp i pD pA pW pWv hi).k (σ.shoreHost O hV hp i pD pA pW pWv hi).kiso
    (σ.shoreHost O hV hp i pD pA pW pWv hi).krange (σ.shoreProbe O hV hp i pD pA pW pWv hi).DF.mul rfl
    (pairMap O.res hV hp σ.D pD pDD Pd.hom)
  unfold PDDProduct
  refine h.trans ?_
  calc _ = ((σ.shoreHost O hV hp i pD pA pW pWv hi).k ⊗ₘ (σ.shoreHost O hV hp i pD pA pW pWv hi).k) ≫
        (((Pd.s : ℂ))⁻¹ • 𝟙 _) ≫
        ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (σ.shoreHost O hV hp i pD pA pW pWv hi).k ⊗ₘ
          (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (σ.shoreHost O hV hp i pD pA pW pWv hi).k) := by
        congr 2
        exact hS0.trans hpm
    _ = _ := Chains.positionCut_smul_id (σ.shoreHost O hV hp i pD pA pW pWv hi).k
          (σ.shoreHost O hV hp i pD pA pW pWv hi).kiso _

/-- **The cut of `P_DD` is its own mate under the nested Frobenius cup of `D D`** (Lemma 15.16: the total-zero
projection is closed under the reversal of grades). -/
theorem pddCup : σ.PDDCup Pd O hV hp i pD pA pW pWv hi := by
  have pU := passesCarrier_unitC O.res hV hp
  have pDD := passesCarrier_tensor O.res hV hp _ _ pD pD
  have pUD := passesCarrier_tensor O.res hV hp _ _ pU pD
  have pD_DD := passesCarrier_tensor O.res hV hp _ _ pD pDD
  have pDD_D := passesCarrier_tensor O.res hV hp _ _ pDD pD
  have pDD_DD := passesCarrier_tensor O.res hV hp _ _ pDD pDD
  have pD_D_DD := passesCarrier_tensor O.res hV hp _ _ pD pD_DD
  have hmat := nestVec_selfMate _ Pd.reversedTranspose
  rw [← nestCupMat_eq] at hmat
  have hC0 := opened_pairMap_selfMate (R := O.res) (hV := hV) (hp := hp) (P := σ.D)
    (hμ := Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic) (hu := hom_onesCol σ.D σ.D_rowUnit)
    (pU := pU) (pP := pD) (pPP := pDD) (uZ := (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.unit)
    (huZ := letterUnit_eq O.res σ.D coordinateCopy_specialDaggerFrobenius hV hp
      (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic) (hom_onesCol σ.D σ.D_rowUnit) pD pU)
    (mZ := (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.mul)
    (hmZ := letterMul_eq O.res σ.D coordinateCopy_specialDaggerFrobenius hV hp
      (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic) (hom_onesCol σ.D σ.D_rowUnit) pD pDD)
    (pUP := pUD) (pPP_P := pDD_D) (pP_PP := pD_DD) (pPP_PP := pDD_DD) (pP_P_PP := pD_D_DD)
    Pd.hom hmat
  have h := positionCut_selfMate (σ.shoreHost O hV hp i pD pA pW pWv hi).cA
    (σ.shoreHost O hV hp i pD pA pW pWv hi).p (σ.shoreHost O hV hp i pD pA pW pWv hi).hpA
    (σ.shoreHost O hV hp i pD pA pW pWv hi).k (σ.shoreHost O hV hp i pD pA pW pWv hi).kiso
    (σ.shoreHost O hV hp i pD pA pW pWv hi).krange (σ.shoreProbe O hV hp i pD pA pW pWv hi).DF.mul rfl
    (σ.shoreProbe O hV hp i pD pA pW pWv hi).DF.unit rfl
    (pairMap O.res hV hp σ.D pD pDD Pd.hom) hC0
  unfold PDDCup
  exact h

/-- **Coordinates of the two letters of the probe of a side on the span of `1` and `P_DD`** (Lemma 15.16), with the
unit, cup and product laws of the cut of `P_DD`, and any bank. -/
def shorePairCode (bank : Matrix (σ.S × σ.S) (σ.S × σ.S) ℂ → Prop) :
    PairCode (σ.shoreProbe O hV hp i pD pA pW pWv hi) BimCat.allMaps σ.S :=
  σ.pairCodePDD Pd O hV hp i pD pA pW pWv hi bank (σ.pddUnit Pd O hV hp i pD pA pW pWv hi)
    (σ.pddCup Pd O hV hp i pD pA pW pWv hi) (σ.pddProduct Pd O hV hp i pD pA pW pWv hi)

end ShoreSide

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

variable [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)
  {CL : MaskedHadamardClassNumbering (core D.presentation)ᵀ pair.leftSupport}
  (d : FineCodeData M.X charts.right CL)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1) (pLv : CPass O.res V M.Lv)
  (hi : O.sort i = true)

/-- **Coordinates of the two letters of the probe of the left shore on the span of `1` and `P_DD`** (Lemma 15.16): the
left shore with its total-zero pair. -/
def shorePairCode : PairCode (M.shoreProbe O hV hp i pDL pAR pL1 pLv hi) BimCat.allMaps pair.rightSupport :=
  M.leftSide.shorePairCode (M.leftPDD d) O hV hp i pDL pAR pL1 pLv hi fun _ => True

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd

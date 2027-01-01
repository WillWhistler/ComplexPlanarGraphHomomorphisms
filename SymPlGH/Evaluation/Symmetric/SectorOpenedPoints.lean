module

public import SymPlGH.Evaluation.Symmetric.OpenedCodeFibre
public import SymPlGH.Evaluation.Symmetric.CodeOpening
public import SymPlGH.Literature.CompactOpeningUnitCopies
public import SymPlGH.Literature.CompactOpeningBounded

/-!
# The opened points of a sector from an orthonormal basis of its fibre

See Theorem 17.5, Lemma 17.16 and Section 17: the object lies in the neutral part, so its even part splits into units
with trivial passage. In the opening of a category along a central functor `J` with a dagger
fibre `K`, let `b` be vectors of the fibre of a sector `A` orthonormal for the cap of `A` with the conjugate vectors,
`ε (b̄_i ⊗ b_j) = [i = j]`, such that the fibre cup of `A` expands in `b` and its conjugates. The adjoint of the sector
state of a vector is the costate of its conjugate (`sectorState_adjoint`), and so the sector states of `b` are
complete orthonormal opened points of the sector in the opening (`sectorPointsOfCup`): the object `A` splits into
copies of the unit. The cup of an exact pairing of modules expands in a basis and the vectors pairing with it to the
Kronecker delta (`cup_eq_sum_of_eval`), so a basis orthonormal for the cap has this property (`sector_cup`) and gives
such points (`sectorPoints`); so do the points of the code (`CodeOpeningData.openedCodePoints`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory SymPlGH.CompactOpening SymPlGH.ComplexDagger
open scoped TensorProduct

/-- **The cup of an exact pairing of modules expands in a basis and the vectors pairing with it to the
Kronecker delta**: if `ε (c_i ⊗ b_j) = [i = j]` for a basis `b` of `V`, then `η 1 = Σ_i b_i ⊗ c_i`. -/
theorem cup_eq_sum_of_eval {V W : ModuleCat.{0} ℂ} [ExactPairing V W] {m : Type*} [Fintype m]
    [DecidableEq m] (b : Module.Basis m ℂ V) (c : m → W)
    (evaluate : ∀ i j, (ε_ V W (c i ⊗ₜ[ℂ] b j) : ℂ) = if i = j then 1 else 0) :
    η_ V W (1 : ℂ) = ∑ i, b i ⊗ₜ[ℂ] c i := by
  let S : m → ((V : Type) ⊗[ℂ] (W : Type) →ₗ[ℂ] (W : Type)) := fun j =>
    TensorProduct.lift ((LinearMap.lsmul ℂ (W : Type)).comp (b.coord j))
  have S_tmul : ∀ j (v : V) (w : W), S j (v ⊗ₜ[ℂ] w) = b.coord j v • w := fun j v w => by
    change (TensorProduct.lift ((LinearMap.lsmul ℂ (W : Type)).comp (b.coord j))) (v ⊗ₜ[ℂ] w) = _
    rw [TensorProduct.lift.tmul]
    rfl
  have expand : ∀ x : (V : Type) ⊗[ℂ] (W : Type), x = ∑ j, b j ⊗ₜ[ℂ] S j x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul v w =>
      have e : ∀ j, b j ⊗ₜ[ℂ] S j (v ⊗ₜ[ℂ] w) = (b.repr v j • b j) ⊗ₜ[ℂ] w := fun j => by
        rw [S_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Module.Basis.coord_apply]
      simp only [e]
      rw [← TensorProduct.sum_tmul, b.sum_repr]
    | add x y hx hy =>
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) hx hy
  have read : ∀ i (x : (V : Type) ⊗[ℂ] (W : Type)),
      (λ_ W).hom ((ε_ V W ▷ W) ((α_ W V W).inv (c i ⊗ₜ[ℂ] x))) = S i x := by
    intro i x
    induction x using TensorProduct.inductionOn with
    | tmul v w =>
      rw [ModuleCat.MonoidalCategory.associator_inv_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
        ModuleCat.MonoidalCategory.leftUnitor_hom_apply, S_tmul]
      congr 1
      conv_lhs => rw [← b.sum_repr v]
      simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul, evaluate, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Module.Basis.coord_apply]
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add]
      exact congrArg₂ (· + ·) hx hy
  have snake : ∀ i, S i (η_ V W (1 : ℂ)) = c i := by
    intro i
    have h := congrArg (fun f : MonoidalCategory.tensorObj W (𝟙_ (ModuleCat.{0} ℂ)) ⟶
        MonoidalCategory.tensorObj (𝟙_ (ModuleCat.{0} ℂ)) W =>
      (λ_ W).hom (f (c i ⊗ₜ[ℂ] (1 : ℂ)))) (ExactPairing.coevaluation_evaluation V W)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply,
      ModuleCat.MonoidalCategory.rightUnitor_hom_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply, one_smul] at h
    rw [← read]
    exact h
  change (η_ V W (1 : ℂ) : (V : Type) ⊗[ℂ] (W : Type)) = _
  rw [expand (η_ V W (1 : ℂ))]
  exact Finset.sum_congr rfl fun j _ => by rw [snake]

universe uS vS uC vC

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [BraidedCategory S] [Preadditive S] [Linear ℂ S]
  [RightRigidCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {dS : MonoidalDagger S} {d : MonoidalDagger C} {J : S ⥤ Center C} [J.Braided]
  {F : S ⥤ ModuleCat.{0} ℂ} [F.Braided]
  (K : DaggerFibre dS d (centralImage J) F)
  (passageUnitary : ∀ (A : S) (W : C), d.adjoint (centralPassage J A W).hom = (centralPassage J A W).inv)

attribute [local instance] monoidalOpened monoidal_opened_preadditive monoidal_opened_linear

/-- **The fibre cup of a sector expands in a basis orthonormal for the cap and its conjugates.** -/
theorem sector_cup (A : S) {n : ℕ} (b : Module.Basis (Fin n) ℂ (F.obj A))
    (hb : ∀ i j, fibreCap (F := F) (ε_ A (Aᘁ)) (K.vectors.conjugate A (b i)) (b j) = if i = j then 1 else 0) :
    transportedCup (I := F) (η_ A (Aᘁ)) (1 : ℂ) = ∑ i, b i ⊗ₜ[ℂ] K.vectors.conjugate A (b i) := by
  let _ : ExactPairing (F.obj A) (F.obj (Aᘁ)) := transportedExactPairing (I := F) A (Aᘁ)
  refine cup_eq_sum_of_eval (V := F.obj A) (W := F.obj (Aᘁ)) b (fun i => K.vectors.conjugate A (b i))
    fun i j => ?_
  change fibreCap (F := F) (ε_ A (Aᘁ)) (K.vectors.conjugate A (b i)) (b j) = _
  exact hb i j

/-- **The adjoint of a sector state is the costate of the conjugate vector.** -/
theorem sectorState_adjoint (A : S) (x : F.obj A) :
    (daggerMonoidalOpened K passageUnitary).adjoint (sectorState (I := centralImage J) A x) =
      sectorCostate (ε_ A (Aᘁ)) (K.vectors.conjugate A x) :=
  openedAdjoint_sectorState K A x

/-- **Orthonormal vectors of the fibre of a sector expanding its cup give the opened points of the sector**
(Lemma 17.16 and Theorem 17.5): the sector states of vectors of its fibre orthonormal for the cap whose conjugates
expand the fibre cup are complete orthonormal opened points of the sector in the opening. -/
def sectorPointsOfCup (A : S) {n : ℕ} (b : Fin n → F.obj A)
    (hb : ∀ i j, fibreCap (F := F) (ε_ A (Aᘁ)) (K.vectors.conjugate A (b i)) (b j) = if i = j then 1 else 0)
    (cup : transportedCup (I := F) (η_ A (Aᘁ)) (1 : ℂ) = ∑ i, b i ⊗ₜ[ℂ] K.vectors.conjugate A (b i)) :
    OpenedPoints (daggerMonoidalOpened K passageUnitary) ((centralImage J).obj A) n where
  pt i := sectorState (I := centralImage J) A (b i)
  orth i j := by
    rw [sectorState_adjoint]
    change comp (sectorState (I := centralImage J) A (b j))
      (sectorCostate (ε_ A (Aᘁ)) (K.vectors.conjugate A (b i))) = _
    rw [sectorState_comp_costate, hb]
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte, one_smul]
      rfl
    · simp only [h, ↓reduceIte, zero_smul]
      exact (inclusion (centralImage J) F).map_zero _ _
  complete := by
    have cap : ∀ i j, fibreCap (F := F) (ε_ A (Aᘁ)) (K.vectors.conjugate A (b j)) (b i) =
        if i = j then 1 else 0 := by
      intro i j
      rw [hb]
      by_cases h : i = j
      · subst h
        simp
      · simp only [h, Ne.symm h, ↓reduceIte]
    have T := (unitCopiesOfPairedFibre J F (A := A) (D := Aᘁ) (fun i => b i)
      (fun i => K.vectors.conjugate A (b i)) cap cup).total
    simp only [unitCopiesOfPairedFibre] at T
    simp only [sectorState_adjoint]
    exact T

/-- **The opened points of a sector** (Lemma 17.16 and Theorem 17.5): for a basis of its fibre orthonormal for the cap,
the sector states are complete orthonormal opened points of the sector in the opening. -/
def sectorPoints (A : S) {n : ℕ} (b : Module.Basis (Fin n) ℂ (F.obj A))
    (hb : ∀ i j, fibreCap (F := F) (ε_ A (Aᘁ)) (K.vectors.conjugate A (b i)) (b j) = if i = j then 1 else 0) :
    OpenedPoints (daggerMonoidalOpened K passageUnitary) ((centralImage J).obj A) n :=
  sectorPointsOfCup K passageUnitary A b hb (sector_cup K A b hb)

end SymPlGH.Evaluation.Symmetric

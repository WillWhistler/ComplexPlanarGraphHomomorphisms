module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.AmbientDuals
public import SymPlGH.Decision.Spaces.Pair.UnitAction

/-!
# Scalars commuting with the probes act equally on both sides of the chains (Section 44)

Section 44 (every chain is diagonal at the old positions, by Section 15).

The products of the left and right positions, and every linear combination of them, commute with the probes
(`unitCommutes_of_span`, from the positions of the chains, Section 15). An endomorphism of the unit of the
ambient of words whose block commutes with the word of a one-summand object acts equally on both sides of that
object (`amb_lact_eq_ract`); at the old positions and the chains this is the field `chain_pass` of the detector data
(`liftChain_diag` in `Alpha/LiftData`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger
  SymPlGH.Decision.Spaces.Pair SymPlGH.MatrixEnvelope
open scoped Classical

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

/-! ### Commuting with an object -/

/-- Unit endomorphisms commuting with `Y` are closed under composition. -/
theorem unitCommutes_comp {z z' : 𝟙_ C ⟶ 𝟙_ C} {Y : C} (h : UnitCommutes z Y) (h' : UnitCommutes z' Y) :
    UnitCommutes (z ≫ z') Y := by
  unfold UnitCommutes at *
  calc (λ_ Y).inv ≫ (z ≫ z') ▷ Y ≫ (λ_ Y).hom
      = ((λ_ Y).inv ≫ z ▷ Y ≫ (λ_ Y).hom) ≫ ((λ_ Y).inv ≫ z' ▷ Y ≫ (λ_ Y).hom) := by simp
    _ = ((ρ_ Y).inv ≫ Y ◁ z ≫ (ρ_ Y).hom) ≫ ((ρ_ Y).inv ≫ Y ◁ z' ≫ (ρ_ Y).hom) := by rw [h, h']
    _ = _ := by simp

/-- Unit endomorphisms commuting with `Y` are closed under addition. -/
theorem unitCommutes_add {z z' : 𝟙_ C ⟶ 𝟙_ C} {Y : C} (h : UnitCommutes z Y) (h' : UnitCommutes z' Y) :
    UnitCommutes (z + z') Y := by
  unfold UnitCommutes at *
  rw [MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
    Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_add, h, h']

/-- Unit endomorphisms commuting with `Y` are closed under scalar multiplication. -/
theorem unitCommutes_smul (c : ℂ) {z : 𝟙_ C ⟶ 𝟙_ C} {Y : C} (h : UnitCommutes z Y) :
    UnitCommutes (c • z) Y := by
  unfold UnitCommutes at *
  rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    Linear.smul_comp, Linear.comp_smul, h]

/-- The zero unit endomorphism commutes with every object. -/
theorem unitCommutes_zero {Y : C} : UnitCommutes (0 : 𝟙_ C ⟶ 𝟙_ C) Y := by
  unfold UnitCommutes; simp

variable {act : ActualClass d} {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]

/-- The position scalars of both shores commute with the probes of both sides. -/
theorem side_positions : ∀ b, (∀ i, UnitCommutes (D.zL i) (S b).probe.obj) ∧
    ∀ j, UnitCommutes (D.zR j) (S b).probe.obj :=
  ChainData.FamilyLaws.positions

/-- **The products of positions commute with the probes**, hence so does their span (Section 15). -/
theorem unitCommutes_of_span (b : Pk) {z : 𝟙_ C ⟶ 𝟙_ C}
    (hz : z ∈ Submodule.span ℂ (Set.range fun ij : Fin D.hL × Fin D.hR => D.zL ij.1 ≫ D.zR ij.2)) :
    UnitCommutes z (S b).probe.obj := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hz
    exact unitCommutes_comp ((side_positions b).1 i) ((side_positions b).2 j)
  | zero => exact unitCommutes_zero
  | add z z' _ _ h h' => exact unitCommutes_add h h'
  | smul c z _ h => exact unitCommutes_smul c h

/-! ### One-summand maps of the ambient -/

section Generic

variable {L : Type} {f : L → C}

local notation "E" => Mat_.embedding (AWords f)

/-- A scalar acting equally on both sides of the block acts equally on both sides of the one-summand
object. -/
theorem amb_lact_eq_ract (g : 𝟙_ (AAmbient f) ⟶ 𝟙_ (AAmbient f)) (A : AWords f)
    (h : UnitCommutes (g () ()).hom (aread f A)) :
    lact g ((E).obj A) = ract g ((E).obj A) := by
  have hg : g = route (X := 𝟙_ (AAmbient f)) (Y := 𝟙_ (AAmbient f)) (Equiv.refl _) (fun _ => g () ()) := by
    apply Mat_.hom_ext
    rintro ⟨⟩ ⟨⟩
    exact (route_apply (X := 𝟙_ (AAmbient f)) (Y := 𝟙_ (AAmbient f)) (Equiv.refl _) (fun _ => g () ()) ()).symm
  have hlh : (λ_ ((E).obj A)).hom = route (X := 𝟙_ (AAmbient f) ⊗ (E).obj A) (Y := (E).obj A)
      (Equiv.uniqueProd ((E).obj A).ι Unit) (fun i => (λ_ A).hom) := rfl
  have hli : (λ_ ((E).obj A)).inv = route (X := (E).obj A) (Y := 𝟙_ (AAmbient f) ⊗ (E).obj A)
      (Equiv.uniqueProd ((E).obj A).ι Unit).symm
      (fun j => eqToHom (congrArg ((E).obj A).X
        ((Equiv.uniqueProd ((E).obj A).ι Unit).apply_symm_apply j).symm) ≫ (λ_ A).inv) := rfl
  have hrh : (ρ_ ((E).obj A)).hom = route (X := (E).obj A ⊗ 𝟙_ (AAmbient f)) (Y := (E).obj A)
      (Equiv.prodUnique ((E).obj A).ι Unit) (fun i => (ρ_ A).hom) := rfl
  have hri : (ρ_ ((E).obj A)).inv = route (X := (E).obj A) (Y := (E).obj A ⊗ 𝟙_ (AAmbient f))
      (Equiv.prodUnique ((E).obj A).ι Unit).symm
      (fun j => eqToHom (congrArg ((E).obj A).X
        ((Equiv.prodUnique ((E).obj A).ι Unit).apply_symm_apply j).symm) ≫ (ρ_ A).inv) := rfl
  unfold lact ract
  rw [hlh, hli, hrh, hri, hg, aWhiskerRight_route, aWhiskerLeft_route]
  simp only [route_trans]
  refine aRoute_congr _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨⟩
    rfl
  · rintro ⟨⟩
    apply heq_of_eq
    change (eqToHom rfl ≫ (λ_ A).inv) ≫ (g () () ⊗ₘ 𝟙 A) ≫ (λ_ A).hom =
      (eqToHom rfl ≫ (ρ_ A).inv) ≫ (𝟙 A ⊗ₘ g () ()) ≫ (ρ_ A).hom
    rw [eqToHom_refl, Category.id_comp, Category.id_comp, MonoidalCategory.tensorHom_id,
      MonoidalCategory.id_tensorHom]
    ext
    exact h

end Generic

end SymPlGH.Evaluation.Odd.Detectors.Alpha

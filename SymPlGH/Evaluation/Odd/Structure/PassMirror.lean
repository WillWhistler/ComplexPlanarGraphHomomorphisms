module

public import SymPlGH.Evaluation.Odd.Structure.MateAdjointMirror

/-!
# The mirror of the passage of a block through a letter (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

For a self-pairing of a block word `B` and a pairing `T' T` of two letters, passages `c : B ⊗ T ⟶ T ⊗ B` and
`c' : B ⊗ T' ⟶ T' ⊗ B` that are partial isometries onto a projection `e` of `B`, natural for the cap of `T T'` and
passing the cap of `B` cut by `e` (as the cable of two passages), with `e` its own mate for the cap of `B`: the adjoint
of the mate of the adjoint of `c'` is `c` (`passMirror`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] (d : MonoidalDagger C)

omit [Preadditive C] [Linear ℂ C] in
/-- A map `g` of the duals bending the evaluations as `f` does is the mate of `f`. -/
theorem passMirror_mate {X Y : C} [HasRightDual X] [HasRightDual Y] {f : X ⟶ Y}
    {g : Yᘁ ⟶ Xᘁ} (h : g ▷ X ≫ ε_ X Xᘁ = Yᘁ ◁ f ≫ ε_ Y Yᘁ) : g = fᘁ := by
  have h1 := tensorRightHomEquiv_whiskerRight_comp_evaluation (X := X) g
  rw [h, tensorRightHomEquiv_whiskerLeft_comp_evaluation] at h1
  exact (cancel_mono _).1 h1.symm

omit [Preadditive C] [Linear ℂ C] in
/-- Two caps on disjoint legs commute: `(X ◁ g) ρ f = (f ▷ Y) λ g`. -/
theorem passMirror_caps {X Y : C} (f : X ⟶ 𝟙_ C) (g : Y ⟶ 𝟙_ C) :
    (X ◁ g) ≫ (ρ_ X).hom ≫ f = (f ▷ Y) ≫ (λ_ Y).hom ≫ g := by
  rw [← rightUnitor_naturality, whisker_exchange_assoc, ← unitors_equal, leftUnitor_naturality]

variable {B T T' : C} (cT : B ⊗ T ⟶ T ⊗ B) (cT' : B ⊗ T' ⟶ T' ⊗ B) (e : B ⟶ B)

/-- **The two bends of the passages through the caps agree** (Lemmas 15.16 and 15.17): the evaluation form of the
mirror of the passage of a block through a letter, for a cap `εQ` of the letters and a cap `εB` of the block. -/
theorem passMirror_eval (εQ : T ⊗ T' ⟶ 𝟙_ C) (εB : B ⊗ B ⟶ 𝟙_ C) (hea : d.adjoint e = e) (hee : e ≫ e = e)
    (hself : (e ▷ B) ≫ εB = (B ◁ e) ≫ εB)
    (hu : d.adjoint cT ≫ cT = T ◁ e) (hu' : d.adjoint cT' ≫ cT' = T' ◁ e)
    (ha : (e ▷ T) ≫ cT = cT) (ha' : (e ▷ T') ≫ cT' = cT') (hb' : cT' ≫ (T' ◁ e) = cT')
    (hnat : (α_ B T T').inv ≫ (cT ▷ T') ≫ (α_ T B T').hom ≫ (T ◁ cT') ≫ (α_ T T' B).inv ≫
        (εQ ▷ B) = (B ◁ εQ) ≫ (ρ_ B).hom ≫ e ≫ (λ_ B).inv)
    (hflip : (α_ B B T').hom ≫ (B ◁ cT') ≫ (α_ B T' B).inv ≫ (cT' ▷ B) ≫ (α_ T' B B).hom ≫
        (T' ◁ εB) = (((e ⊗ₘ e) ≫ εB) ▷ T') ≫ (λ_ T').hom ≫ (ρ_ T').inv) :
    (d.adjoint cT ▷ (T' ⊗ B)) ≫ (𝟙 _ ⊗≫ B ◁ (εQ ▷ B) ⊗≫ εB) =
      ((T ⊗ B) ◁ d.adjoint cT') ≫ (𝟙 _ ⊗≫ T ◁ (εB ▷ T') ⊗≫ εQ) := by
  -- the adjoints of the passages are cut by `e` on the block
  have e1 : d.adjoint cT ≫ (e ▷ T) = d.adjoint cT := by
    have k := congrArg d.adjoint ha
    rwa [d.adjoint_comp, d.adjoint_whiskerRight, hea] at k
  have e1' : d.adjoint cT' ≫ (e ▷ T') = d.adjoint cT' := by
    have k := congrArg d.adjoint ha'
    rwa [d.adjoint_comp, d.adjoint_whiskerRight, hea] at k
  have ee : (B ◁ e) ≫ εB = (e ⊗ₘ e) ≫ εB := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, ← hself, ← comp_whiskerRight_assoc, hee, hself]
  -- the cap of the letters passes the block
  have key1 : (d.adjoint cT ▷ T') ≫ (α_ B T T').hom ≫ (B ◁ εQ) ≫ (ρ_ B).hom =
      (α_ T B T').hom ≫ (T ◁ cT') ≫ (α_ T T' B).inv ≫ (εQ ▷ B) ≫ (λ_ B).hom := by
    have k := congrArg (fun f => (d.adjoint cT ▷ T') ≫ (α_ B T T').hom ≫ f ≫ (λ_ B).hom) hnat
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] at k
    rw [← comp_whiskerRight_assoc, hu, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ha'] at k
    rw [k]
    calc d.adjoint cT ▷ T' ≫ (α_ B T T').hom ≫ B ◁ εQ ≫ (ρ_ B).hom
        = (d.adjoint cT ≫ (e ▷ T)) ▷ T' ≫ (α_ B T T').hom ≫ B ◁ εQ ≫ (ρ_ B).hom := by rw [e1]
      _ = d.adjoint cT ▷ T' ≫ (α_ B T T').hom ≫ B ◁ εQ ≫ (ρ_ B).hom ≫ e := by
          rw [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
            rightUnitor_naturality]
  -- the cap of the block passes the letter
  have key2 : (B ◁ d.adjoint cT') ≫ (α_ B B T').inv ≫ (εB ▷ T') ≫ (λ_ T').hom =
      (α_ B T' B).inv ≫ (cT' ▷ B) ≫ (α_ T' B B).hom ≫ (T' ◁ εB) ≫ (ρ_ T').hom := by
    have hf2 : (((e ⊗ₘ e) ≫ εB) ▷ T') ≫ (λ_ T').hom = (α_ B B T').hom ≫ (B ◁ cT') ≫ (α_ B T' B).inv ≫
        (cT' ▷ B) ≫ (α_ T' B B).hom ≫ (T' ◁ εB) ≫ (ρ_ T').hom := by
      have k := congrArg (· ≫ (ρ_ T').hom) hflip
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at k
      exact k.symm
    calc (B ◁ d.adjoint cT') ≫ (α_ B B T').inv ≫ (εB ▷ T') ≫ (λ_ T').hom
        = (B ◁ d.adjoint cT') ≫ (α_ B B T').inv ≫ (((e ⊗ₘ e) ≫ εB) ▷ T') ≫ (λ_ T').hom := by
          conv_lhs => rw [← e1']
          rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
            ← comp_whiskerRight_assoc, ee]
      _ = (B ◁ (T' ◁ e)) ≫ (α_ B T' B).inv ≫ (cT' ▷ B) ≫ (α_ T' B B).hom ≫ (T' ◁ εB) ≫ (ρ_ T').hom := by
          rw [hf2, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, hu']
      _ = (α_ B T' B).inv ≫ (cT' ▷ B) ≫ (α_ T' B B).hom ≫ (T' ◁ εB) ≫ (ρ_ T').hom := by
          rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
            ← whiskerLeft_comp_assoc T' (B ◁ e), ← hself, whiskerLeft_comp_assoc,
            ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, hb']
  have hL : (d.adjoint cT ▷ (T' ⊗ B)) ≫ (𝟙 _ ⊗≫ B ◁ (εQ ▷ B) ⊗≫ εB) =
      (α_ (T ⊗ B) T' B).inv ≫ (((d.adjoint cT ▷ T') ≫ (α_ B T T').hom ≫ (B ◁ εQ) ≫ (ρ_ B).hom) ▷ B) ≫ εB := by
    monoidal
  have hR : ((T ⊗ B) ◁ d.adjoint cT') ≫ (𝟙 _ ⊗≫ T ◁ (εB ▷ T') ⊗≫ εQ) =
      (α_ T B (T' ⊗ B)).hom ≫ (T ◁ ((B ◁ d.adjoint cT') ≫ (α_ B B T').inv ≫ (εB ▷ T') ≫ (λ_ T').hom)) ≫ εQ := by
    monoidal
  rw [hL, hR, key1, key2]
  have W1 : (α_ (T ⊗ B) T' B).inv ≫ (((α_ T B T').hom ≫ (T ◁ cT') ≫ (α_ T T' B).inv ≫ (εQ ▷ B) ≫
      (λ_ B).hom) ▷ B) ≫ εB =
      ((α_ T B (T' ⊗ B)).hom ≫ (T ◁ (α_ B T' B).inv) ≫ (T ◁ (cT' ▷ B)) ≫ (T ◁ (α_ T' B B).hom) ≫
        (α_ T T' (B ⊗ B)).inv) ≫ (εQ ▷ (B ⊗ B)) ≫ (λ_ _).hom ≫ εB := by
    monoidal
  have W2 : (α_ T B (T' ⊗ B)).hom ≫ (T ◁ ((α_ B T' B).inv ≫ (cT' ▷ B) ≫ (α_ T' B B).hom ≫ (T' ◁ εB) ≫
      (ρ_ T').hom)) ≫ εQ =
      ((α_ T B (T' ⊗ B)).hom ≫ (T ◁ (α_ B T' B).inv) ≫ (T ◁ (cT' ▷ B)) ≫ (T ◁ (α_ T' B B).hom) ≫
        (α_ T T' (B ⊗ B)).inv) ≫ ((T ⊗ T') ◁ εB) ≫ (ρ_ _).hom ≫ εQ := by
    monoidal
  rw [W1, W2, passMirror_caps]

end SymPlGH.Evaluation.Odd.Structure

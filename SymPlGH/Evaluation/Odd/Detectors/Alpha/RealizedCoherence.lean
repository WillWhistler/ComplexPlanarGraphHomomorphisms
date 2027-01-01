module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Lifted

/-!
# The realization of the structural maps of words over a realized alphabet (Section 15)

Lemma 15.16 (the probe is realized inside an independent word on `W` and `Wᵛ` by an
actual isometric inclusion), Lemma 13.19 (for a word take successive passages; successive tensorators agree
by associativity), Section 15 (the realisation of a lift at a pair of
slots).

For an alphabet realized in the words of a chain (`Realized`), a word is realized in its realization word by the
isometric inclusion `rincl`, with range projection `rproj`. The realization of the identity of a word is its range
projection (`realize_id`), and the realizations of the associator and of the unitors are the associator and the unitors
of the realization words between the append isomorphisms, after the range projections (`realize_associator_hom`,
`realize_associator_inv`, `realize_leftUnitor_inv`, `realize_rightUnitor_hom`, `realize_rightUnitor_inv`).

A word all of whose letters are realized by unitaries is realized by a unitary: its range projection is the identity
(`rproj_eq_id`). The words whose letters satisfy a property form a full monoidal subcategory of the words
(`lettersProp`). Over the realized alphabet of the detectors the letters `W`, `Wᵛ` are realized by the unitaries `ρ⁻¹`
into their one-letter words (`liftAlphabet_ι_inl_coiso`, `liftAlphabet_ι_coiso_of_isLeft`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-! ### Words whose letters satisfy a property -/

section Letters

variable {L : Type} (p : L → Prop)

/-- **A word all of whose letters satisfy a property.** -/
def AllLetters : FreeMonoidalCategory L → Prop
  | .of l => p l
  | .unit => True
  | .tensor U V => AllLetters U ∧ AllLetters V

/-- **The words over an alphabet whose letters satisfy a property.** -/
def lettersProp (f : L → C) : ObjectProperty (AWords f) := AllLetters p

/-- The words whose letters satisfy a property contain the empty word and the tensor products of their members: they
form a full monoidal subcategory of the words. -/
instance lettersProp_isMonoidal (f : L → C) : (lettersProp p f).IsMonoidal where
  prop_unit := trivial
  prop_tensor _ _ h₁ h₂ := ⟨h₁, h₂⟩

end Letters

/-! ### The realization of the structural maps -/

variable {d : MonoidalDagger C} {act : ActualClass d}

namespace Realized

variable {D : ChainData d act} {L : Type} (A : Realized D L)

/-- **The range projection of the realization of a word** in its realization word. -/
abbrev rproj (w : FreeMonoidalCategory L) : D.wordObj (A.rword w) ⟶ D.wordObj (A.rword w) :=
  d.adjoint (A.rincl w) ≫ A.rincl w

/-- **The realization of the identity of a word is its range projection.** -/
theorem realize_id (U : FreeMonoidalCategory L) : A.realize (𝟙 (aread A.obj U)) = A.rproj U := by
  show d.adjoint (A.rincl U) ≫ 𝟙 _ ≫ A.rincl U = _
  rw [Category.id_comp]

/-- **A word all of whose letters are realized by unitaries is realized by a unitary**: its range projection is the
identity of its realization word (the inclusion of a tensor product is the tensor product of the inclusions followed by
the unitary append isomorphism). -/
theorem rproj_eq_id {p : L → Prop} (hp : ∀ l, p l → d.adjoint (A.ι l) ≫ A.ι l = 𝟙 _) :
    ∀ U : FreeMonoidalCategory L, AllLetters p U → A.rproj U = 𝟙 _
  | .of l, h => hp l h
  | .unit, _ => by
    show d.adjoint (𝟙 (𝟙_ C)) ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C)
    rw [d.adjoint_id, Category.comp_id]
  | .tensor U V, h => by
    have hU : d.adjoint (A.rincl U) ≫ A.rincl U = 𝟙 _ := rproj_eq_id hp U h.1
    have hV : d.adjoint (A.rincl V) ≫ A.rincl V = 𝟙 _ := rproj_eq_id hp V h.2
    show d.adjoint ((A.rincl U ⊗ₘ A.rincl V) ≫ (D.appendIso _ _).inv) ≫
      ((A.rincl U ⊗ₘ A.rincl V) ≫ (D.appendIso _ _).inv) = 𝟙 _
    rw [adjoint_comp', D.appendIso_adjoint_inv, SymPlGH.Tensor.Symmetry.adjoint_tensorHom', Category.assoc,
      ← Category.assoc (d.adjoint (A.rincl U) ⊗ₘ d.adjoint (A.rincl V)), tensorHom_comp_tensorHom, hU, hV,
      id_tensorHom_id, Category.id_comp, Iso.hom_inv_id]

/-- **The realization of the associator** is the associator of the realization words between the append isomorphisms,
after the range projections. -/
theorem realize_associator_hom (U V W : FreeMonoidalCategory L) :
    A.realize (U := (U.tensor V).tensor W) (V := U.tensor (V.tensor W))
        (α_ (aread A.obj U) (aread A.obj V) (aread A.obj W)).hom =
      (D.appendIso (A.rword U ++ A.rword V) (A.rword W)).hom ≫
        ((D.appendIso (A.rword U) (A.rword V)).hom ▷ D.wordObj (A.rword W)) ≫
        ((A.rproj U ⊗ₘ A.rproj V) ⊗ₘ A.rproj W) ≫ (α_ _ _ _).hom ≫
        (D.wordObj (A.rword U) ◁ (D.appendIso (A.rword V) (A.rword W)).inv) ≫
        (D.appendIso (A.rword U) (A.rword V ++ A.rword W)).inv := by
  show d.adjoint ((((A.rincl U ⊗ₘ A.rincl V) ≫ (D.appendIso _ _).inv) ⊗ₘ A.rincl W) ≫
      (D.appendIso _ _).inv) ≫ (α_ (aread A.obj U) (aread A.obj V) (aread A.obj W)).hom ≫
      ((A.rincl U ⊗ₘ ((A.rincl V ⊗ₘ A.rincl W) ≫ (D.appendIso _ _).inv)) ≫ (D.appendIso _ _).inv) = _
  rw [adjoint_comp', D.appendIso_adjoint_inv, SymPlGH.Tensor.Symmetry.adjoint_tensorHom', adjoint_comp',
    D.appendIso_adjoint_inv, SymPlGH.Tensor.Symmetry.adjoint_tensorHom']
  simp only [Category.assoc]
  congr 1
  rw [← tensorHom_id, ← id_tensorHom]
  rw [show ((D.appendIso (A.rword U) (A.rword V)).hom ≫ (d.adjoint (A.rincl U) ⊗ₘ d.adjoint (A.rincl V))) ⊗ₘ
      d.adjoint (A.rincl W) = ((D.appendIso (A.rword U) (A.rword V)).hom ⊗ₘ 𝟙 _) ≫
        ((d.adjoint (A.rincl U) ⊗ₘ d.adjoint (A.rincl V)) ⊗ₘ d.adjoint (A.rincl W)) by
      rw [tensorHom_comp_tensorHom, Category.id_comp]]
  rw [show A.rincl U ⊗ₘ ((A.rincl V ⊗ₘ A.rincl W) ≫ (D.appendIso (A.rword V) (A.rword W)).inv) =
      (A.rincl U ⊗ₘ (A.rincl V ⊗ₘ A.rincl W)) ≫ (𝟙 _ ⊗ₘ (D.appendIso (A.rword V) (A.rword W)).inv) by
      rw [tensorHom_comp_tensorHom, Category.comp_id]]
  simp only [Category.assoc]
  congr 1
  simp only [associator_naturality_assoc, tensorHom_comp_tensorHom_assoc, rproj, Category.comp_id]

/-- **The realization of the inverse associator** is the inverse associator of the realization words between the
append isomorphisms, after the range projections. -/
theorem realize_associator_inv (U V W : FreeMonoidalCategory L) :
    A.realize (U := U.tensor (V.tensor W)) (V := (U.tensor V).tensor W)
        (α_ (aread A.obj U) (aread A.obj V) (aread A.obj W)).inv =
      (D.appendIso (A.rword U) (A.rword V ++ A.rword W)).hom ≫
        (D.wordObj (A.rword U) ◁ (D.appendIso (A.rword V) (A.rword W)).hom) ≫
        (A.rproj U ⊗ₘ (A.rproj V ⊗ₘ A.rproj W)) ≫ (α_ _ _ _).inv ≫
        ((D.appendIso (A.rword U) (A.rword V)).inv ▷ D.wordObj (A.rword W)) ≫
        (D.appendIso (A.rword U ++ A.rword V) (A.rword W)).inv := by
  show d.adjoint ((A.rincl U ⊗ₘ ((A.rincl V ⊗ₘ A.rincl W) ≫ (D.appendIso _ _).inv)) ≫ (D.appendIso _ _).inv) ≫
      (α_ (aread A.obj U) (aread A.obj V) (aread A.obj W)).inv ≫
      ((((A.rincl U ⊗ₘ A.rincl V) ≫ (D.appendIso _ _).inv) ⊗ₘ A.rincl W) ≫ (D.appendIso _ _).inv) = _
  rw [adjoint_comp', D.appendIso_adjoint_inv, SymPlGH.Tensor.Symmetry.adjoint_tensorHom', adjoint_comp',
    D.appendIso_adjoint_inv, SymPlGH.Tensor.Symmetry.adjoint_tensorHom']
  simp only [Category.assoc]
  congr 1
  rw [← tensorHom_id, ← id_tensorHom]
  rw [show d.adjoint (A.rincl U) ⊗ₘ ((D.appendIso (A.rword V) (A.rword W)).hom ≫
      (d.adjoint (A.rincl V) ⊗ₘ d.adjoint (A.rincl W))) = (𝟙 _ ⊗ₘ (D.appendIso (A.rword V) (A.rword W)).hom) ≫
        (d.adjoint (A.rincl U) ⊗ₘ (d.adjoint (A.rincl V) ⊗ₘ d.adjoint (A.rincl W))) by
      rw [tensorHom_comp_tensorHom, Category.id_comp]]
  rw [show ((A.rincl U ⊗ₘ A.rincl V) ≫ (D.appendIso (A.rword U) (A.rword V)).inv) ⊗ₘ A.rincl W =
      ((A.rincl U ⊗ₘ A.rincl V) ⊗ₘ A.rincl W) ≫ ((D.appendIso (A.rword U) (A.rword V)).inv ⊗ₘ 𝟙 _) by
      rw [tensorHom_comp_tensorHom, Category.comp_id]]
  simp only [Category.assoc]
  congr 1
  simp only [associator_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc, rproj, Category.comp_id]

/-- **The realization of the inverse left unitor** is the range projection (the append isomorphism with the empty word
on the left is the left unitor). -/
theorem realize_leftUnitor_inv (U : FreeMonoidalCategory L) :
    A.realize (U := U) (V := FreeMonoidalCategory.unit.tensor U) (λ_ (aread A.obj U)).inv = A.rproj U := by
  show d.adjoint (A.rincl U) ≫ (λ_ (aread A.obj U)).inv ≫ ((𝟙 (𝟙_ C) ⊗ₘ A.rincl U) ≫ (λ_ _).hom) = _
  rw [id_tensorHom, ← Category.assoc (λ_ (aread A.obj U)).inv, ← leftUnitor_inv_naturality, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- **The realization of the inverse right unitor** is the range projection followed by the inverse right unitor and
the inverse append isomorphism with the empty word. -/
theorem realize_rightUnitor_inv (U : FreeMonoidalCategory L) :
    A.realize (U := U) (V := U.tensor FreeMonoidalCategory.unit) (ρ_ (aread A.obj U)).inv =
      A.rproj U ≫ (ρ_ _).inv ≫ (D.appendIso (A.rword U) []).inv := by
  show d.adjoint (A.rincl U) ≫ (ρ_ (aread A.obj U)).inv ≫
    ((A.rincl U ⊗ₘ 𝟙 (𝟙_ C)) ≫ (D.appendIso (A.rword U) []).inv) = _
  rw [tensorHom_id]
  have h : (ρ_ (aread A.obj U)).inv ≫ (A.rincl U ▷ 𝟙_ C) = A.rincl U ≫ (ρ_ _).inv :=
    (rightUnitor_inv_naturality (A.rincl U)).symm
  erw [reassoc_of% h]
  simp only [rproj, Category.assoc]

/-- **The realization of the right unitor** is the append isomorphism with the empty word followed by the right
unitor and the range projection. -/
theorem realize_rightUnitor_hom (U : FreeMonoidalCategory L) :
    A.realize (U := U.tensor FreeMonoidalCategory.unit) (V := U) (ρ_ (aread A.obj U)).hom =
      (D.appendIso (A.rword U) []).hom ≫ (ρ_ _).hom ≫ A.rproj U := by
  have e : A.realize (U := U.tensor FreeMonoidalCategory.unit) (V := U) (ρ_ (aread A.obj U)).hom =
      d.adjoint (A.realize (U := U) (V := U.tensor FreeMonoidalCategory.unit) (ρ_ (aread A.obj U)).inv) := by
    show _ = d.adjoint (d.adjoint (A.rincl U) ≫ (ρ_ (aread A.obj U)).inv ≫ A.rincl (U.tensor .unit))
    rw [adjoint_comp', adjoint_comp', adjoint_adjoint', adjoint_rightUnitor_inv, Category.assoc]
    rfl
  rw [e, realize_rightUnitor_inv]
  erw [adjoint_comp', adjoint_comp', D.appendIso_adjoint_inv (A.rword U) [], adjoint_rightUnitor_inv]
  simp only [rproj, adjoint_comp', adjoint_adjoint', Category.assoc]
  rfl

end Realized

/-! ### The letters `W` and `Wᵛ` over the realized alphabet of the detectors -/

section Lifted

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)

/-- **The letters `W`, `Wᵛ` are realized by unitaries** over the realized alphabet of the detectors: the inverse right
unitor into their one-letter words (Section 15). -/
theorem liftAlphabet_ι_inl_coiso (b : Bool) :
    d.adjoint ((liftAlphabet real ru X hru fix).ι (Sum.inl b)) ≫ (liftAlphabet real ru X hru fix).ι (Sum.inl b) =
      𝟙 _ := by
  show d.adjoint (ρ_ (D.letter b)).inv ≫ (ρ_ (D.letter b)).inv = 𝟙 _
  rw [adjoint_rightUnitor_inv, Iso.hom_inv_id]

/-- The letters of the realized alphabet of the detectors on the left of the sum, `W` and `Wᵛ`, are realized by
unitaries. -/
theorem liftAlphabet_ι_coiso_of_isLeft :
    ∀ l, l.isLeft = true →
      d.adjoint ((liftAlphabet real ru X hru fix).ι l) ≫ (liftAlphabet real ru X hru fix).ι l = 𝟙 _
  | .inl b, _ => liftAlphabet_ι_inl_coiso real ru X hru fix b
  | .inr _, h => absurd h (by simp)

end Lifted

end SymPlGH.Evaluation.Odd.Detectors.Alpha

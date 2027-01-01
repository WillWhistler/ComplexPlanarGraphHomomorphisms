module

public import SymPlGH.Evaluation.Odd.Record.OpeningWords
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedTensorCoherence

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reading of tensor products of maps of chain words (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17 (the bundle product `X_ (x) Y_` is `U_K(X^1 (x)_K Y^2)` by an
actual unitary).

The chain word of a concatenation of words of indices is the tensor product of the chain words
(`OpeningWireFamily.chainWordAppend`), unitarily (`adj_chainWordAppend_hom`) and coherently with the
associators (`chainWordAppend_assoc`). The wire of a concatenation is the tensor product of the wires,
through the tensorators of the pullback and of the opened record words (`wireWord_append`). So reading
carries the tensor product of two maps of chain words to the balanced tensor product of their readings,
transported along the tensorators of the record (`realize_tensor`). Reading is linear (`realize_smul`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open PlanarCounting.Statement (ExactFieldPresentation)

/-- The adjoint of an identification of equal bimodules is the inverse identification. -/
theorem adj_eqToHom_bim {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {X Y : BimCat F}
    (h : X = Y) : BimCat.adj (eqToHom h) = eqToHom h.symm := by
  subst h
  exact bimDagger.adjoint_id _

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordDatum

/-- The tensorator of the opened record words is natural for the identifications of equal right words. -/
theorem whiskerLeft_eqToHom_openedTensorIso (u : List (Fin R.letters)) {v v' : List (Fin R.letters)}
    (h : v = v') :
    (R.openedObj laws u ◁ eqToHom (congrArg (R.openedObj laws) h)) ≫ (R.openedTensorIso laws u v').hom =
      (R.openedTensorIso laws u v).hom ≫ eqToHom (congrArg (fun w => R.openedObj laws (u ++ w)) h) := by
  subst h
  simp

namespace OpeningWireFamily

variable {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : RecordDatum.OpeningWireFamily laws π P) (hπ : Function.Surjective π)

/-- **The chain word of a concatenation** is the tensor product of the chain words. -/
def chainWordAppend : ∀ l l' : List Wf.ι, Wf.chainWord (l ++ l') ≅ Wf.chainWord l ⊗ Wf.chainWord l'
  | [], l' => (λ_ (Wf.chainWord l')).symm
  | i :: l, l' => whiskerLeftIso (Wf.obj i) (chainWordAppend l l') ≪≫
      (α_ (Wf.obj i) (Wf.chainWord l) (Wf.chainWord l')).symm

/-- The record word of a concatenation. -/
theorem letterWord_append (l l' : List Wf.ι) : Wf.letterWord (l ++ l') = Wf.letterWord l ++ Wf.letterWord l' :=
  List.map_append ..

/-- **The identification of the chain word of a concatenation is unitary.** -/
theorem adj_chainWordAppend_hom : ∀ l l' : List Wf.ι,
    BimCat.adj (Wf.chainWordAppend l l').hom = (Wf.chainWordAppend l l').inv
  | [], l' => by
    change BimCat.adj (λ_ (Wf.chainWord l')).inv = (λ_ (Wf.chainWord l')).hom
    rw [show (λ_ (Wf.chainWord l')).inv = BimCat.adj (λ_ (Wf.chainWord l')).hom from rfl, adj_adj_host]
  | i :: l, l' => by
    change BimCat.adj ((Wf.obj i ◁ (Wf.chainWordAppend l l').hom) ≫
        (α_ (Wf.obj i) (Wf.chainWord l) (Wf.chainWord l')).inv) =
      (α_ (Wf.obj i) (Wf.chainWord l) (Wf.chainWord l')).hom ≫ (Wf.obj i ◁ (Wf.chainWordAppend l l').inv)
    have hw : BimCat.adj (Wf.obj i ◁ (Wf.chainWordAppend l l').hom) =
        Wf.obj i ◁ BimCat.adj (Wf.chainWordAppend l l').hom :=
      (bimMonoidalDagger (F := Fo)).adjoint_whiskerLeft _ _
    rw [adj_comp_bim', hw, adj_chainWordAppend_hom l l',
      show (α_ (Wf.obj i) (Wf.chainWord l) (Wf.chainWord l')).inv =
        BimCat.adj (α_ (Wf.obj i) (Wf.chainWord l) (Wf.chainWord l')).hom from rfl, adj_adj_host]

/-- The adjoint of the inverse concatenation isomorphism is the forward map. -/
theorem adj_chainWordAppend_inv (l l' : List Wf.ι) :
    BimCat.adj (Wf.chainWordAppend l l').inv = (Wf.chainWordAppend l l').hom := by
  rw [← Wf.adj_chainWordAppend_hom l l', adj_adj_host]

/-- **The identifications of the chain words of concatenations are associative.** -/
theorem chainWordAppend_assoc : ∀ l₁ l₂ l₃ : List Wf.ι,
    (Wf.chainWordAppend (l₁ ++ l₂) l₃).hom ≫ ((Wf.chainWordAppend l₁ l₂).hom ▷ Wf.chainWord l₃) ≫
        (α_ (Wf.chainWord l₁) (Wf.chainWord l₂) (Wf.chainWord l₃)).hom =
      eqToHom (congrArg Wf.chainWord (List.append_assoc l₁ l₂ l₃)) ≫ (Wf.chainWordAppend l₁ (l₂ ++ l₃)).hom ≫
        (Wf.chainWord l₁ ◁ (Wf.chainWordAppend l₂ l₃).hom)
  | [], l₂, l₃ => by
    change (Wf.chainWordAppend l₂ l₃).hom ≫ ((λ_ (Wf.chainWord l₂)).inv ▷ Wf.chainWord l₃) ≫
        (α_ (𝟙_ _) (Wf.chainWord l₂) (Wf.chainWord l₃)).hom =
      eqToHom rfl ≫ (λ_ (Wf.chainWord (l₂ ++ l₃))).inv ≫ (𝟙_ _ ◁ (Wf.chainWordAppend l₂ l₃).hom)
    rw [eqToHom_refl, Category.id_comp, ← leftUnitor_inv_naturality, leftUnitor_tensor_inv]
  | i :: l, l₂, l₃ => by
    have ih := chainWordAppend_assoc l l₂ l₃
    change ((Wf.obj i ◁ (Wf.chainWordAppend (l ++ l₂) l₃).hom) ≫
        (α_ (Wf.obj i) (Wf.chainWord (l ++ l₂)) (Wf.chainWord l₃)).inv) ≫
        (((Wf.obj i ◁ (Wf.chainWordAppend l l₂).hom) ≫
          (α_ (Wf.obj i) (Wf.chainWord l) (Wf.chainWord l₂)).inv) ▷ Wf.chainWord l₃) ≫
        (α_ (Wf.obj i ⊗ Wf.chainWord l) (Wf.chainWord l₂) (Wf.chainWord l₃)).hom =
      eqToHom (congrArg (fun m => Wf.obj i ⊗ Wf.chainWord m) (List.append_assoc l l₂ l₃)) ≫
        ((Wf.obj i ◁ (Wf.chainWordAppend l (l₂ ++ l₃)).hom) ≫
          (α_ (Wf.obj i) (Wf.chainWord l) (Wf.chainWord (l₂ ++ l₃))).inv) ≫
        ((Wf.obj i ⊗ Wf.chainWord l) ◁ (Wf.chainWordAppend l₂ l₃).hom)
    have e4 : eqToHom (congrArg (fun m => Wf.obj i ⊗ Wf.chainWord m) (List.append_assoc l l₂ l₃)) =
        (Wf.obj i ◁ eqToHom (congrArg Wf.chainWord (List.append_assoc l l₂ l₃))) := by
      rw [whiskerLeft_eqToHom]
    have key : (α_ (Wf.obj i) (Wf.chainWord (l ++ l₂)) (Wf.chainWord l₃)).inv ≫
        (((Wf.obj i ◁ (Wf.chainWordAppend l l₂).hom) ≫
          (α_ (Wf.obj i) (Wf.chainWord l) (Wf.chainWord l₂)).inv) ▷ Wf.chainWord l₃) ≫
        (α_ (Wf.obj i ⊗ Wf.chainWord l) (Wf.chainWord l₂) (Wf.chainWord l₃)).hom =
        (Wf.obj i ◁ (((Wf.chainWordAppend l l₂).hom ▷ Wf.chainWord l₃) ≫
          (α_ (Wf.chainWord l) (Wf.chainWord l₂) (Wf.chainWord l₃)).hom)) ≫
        (α_ (Wf.obj i) (Wf.chainWord l) (Wf.chainWord l₂ ⊗ Wf.chainWord l₃)).inv := by
      monoidal
    rw [e4, Category.assoc, key, ← whiskerLeft_comp_assoc, ih]
    simp only [whiskerLeft_comp, Category.assoc, associator_inv_naturality_right]

/-- Reading is linear. -/
theorem realize_smul {l l' : List Wf.ι} (c : ℂ) (f : Wf.chainWord l ⟶ Wf.chainWord l') :
    Wf.realize hπ (c • f) = c • Wf.realize hπ f := by
  simp only [realize, pullHom_smul, Linear.smul_comp, Linear.comp_smul]

/-- **The wire of a concatenation** is the tensor product of the wires, through the tensorators of the pullback
and of the opened record words. -/
theorem wireWord_append : ∀ l₁ l₂ : List Wf.ι,
    pullHom (F := R.refFrobenius laws) (π := π) (Wf.chainWordAppend l₁ l₂).inv ≫ Wf.wireWord hπ (l₁ ++ l₂) =
      (pullTensor hπ (Wf.chainWord l₁) (Wf.chainWord l₂)).inv ≫ (Wf.wireWord hπ l₁ ⊗ₘ Wf.wireWord hπ l₂) ≫
        (R.openedTensorIso laws (Wf.letterWord l₁) (Wf.letterWord l₂)).hom ≫
          eqToHom (congrArg (R.openedObj laws) (Wf.letterWord_append l₁ l₂)).symm
  | [], l₂ => by
    change pullHom (F := R.refFrobenius laws) (π := π) (λ_ (Wf.chainWord l₂)).hom ≫ Wf.wireWord hπ l₂ =
      (pullTensor hπ (𝟙_ (BimCat Fo)) (Wf.chainWord l₂)).inv ≫
        ((pullUnit ≫ (R.openedUnitIso laws).hom) ⊗ₘ Wf.wireWord hπ l₂) ≫
        (R.openedTensorIso laws [] (Wf.letterWord l₂)).hom ≫ eqToHom rfl
    rw [pull_leftUnitor hπ P, eqToHom_refl, Category.comp_id, MonoidalCategory.tensorHom_def, comp_whiskerRight]
    simp only [Category.assoc]
    rw [← whisker_exchange_assoc, R.openedTensorIso_leftUnitor laws, ← MonoidalCategory.leftUnitor_naturality]
    rfl
  | i :: l, l₂ => by
    have ih := wireWord_append l l₂
    have hnat : pullHom (F := R.refFrobenius laws) (π := π) (Wf.obj i ◁ (Wf.chainWordAppend l l₂).inv) ≫
        (pullTensor hπ (Wf.obj i) (Wf.chainWord (l ++ l₂))).inv =
        (pullTensor hπ (Wf.obj i) (BimCat.tensorObj (Wf.chainWord l) (Wf.chainWord l₂))).inv ≫
          (BimCat.pullObj π (Wf.obj i) ◁ pullHom (Wf.chainWordAppend l l₂).inv) := by
      have h := pullTensor_natural (F := R.refFrobenius laws) (π := π) hπ (𝟙 (Wf.obj i))
        (Wf.chainWordAppend l l₂).inv
      rw [show pullHom (F := R.refFrobenius laws) (π := π) (Wf.obj i ◁ (Wf.chainWordAppend l l₂).inv) =
        pullHom (F := R.refFrobenius laws) (π := π) (BimCat.tensorHom (𝟙 (Wf.obj i)) (Wf.chainWordAppend l l₂).inv)
        from rfl, h]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, pullHom_id, id_tensorHom]
      rfl
    have hassoc := pullTensor_assoc (F := R.refFrobenius laws) (π := π) hπ (Wf.obj i) (Wf.chainWord l)
      (Wf.chainWord l₂)
    have hoti := R.openedTensorIso_assoc laws [Wf.letter i] (Wf.letterWord l) (Wf.letterWord l₂)
    have hoti' : ((R.openedTensorIso laws [Wf.letter i] (Wf.letterWord l)).hom ▷
        R.openedObj laws (Wf.letterWord l₂)) ≫
        (R.openedTensorIso laws ([Wf.letter i] ++ Wf.letterWord l) (Wf.letterWord l₂)).hom =
        (α_ _ _ _).hom ≫ (R.openedObj laws [Wf.letter i] ◁ (R.openedTensorIso laws (Wf.letterWord l)
          (Wf.letterWord l₂)).hom) ≫
          (R.openedTensorIso laws [Wf.letter i] (Wf.letterWord l ++ Wf.letterWord l₂)).hom ≫
          eqToHom (congrArg (R.openedObj laws) (List.append_assoc [Wf.letter i] (Wf.letterWord l)
            (Wf.letterWord l₂))).symm := by
      rw [← reassoc_of% hoti, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hW := R.whiskerLeft_eqToHom_openedTensorIso (laws := laws) [Wf.letter i]
      (Wf.letterWord_append l l₂).symm
    change pullHom (F := R.refFrobenius laws) (π := π)
        ((α_ (Wf.obj i) (Wf.chainWord l) (Wf.chainWord l₂)).hom ≫ (Wf.obj i ◁ (Wf.chainWordAppend l l₂).inv)) ≫
        (pullTensor hπ (Wf.obj i) (Wf.chainWord (l ++ l₂))).inv ≫ (Wf.wire i ⊗ₘ Wf.wireWord hπ (l ++ l₂)) ≫
        (R.openedTensorIso laws [Wf.letter i] (Wf.letterWord (l ++ l₂))).hom =
      (pullTensor hπ (BimCat.tensorObj (Wf.obj i) (Wf.chainWord l)) (Wf.chainWord l₂)).inv ≫
        (((pullTensor hπ (Wf.obj i) (Wf.chainWord l)).inv ≫ (Wf.wire i ⊗ₘ Wf.wireWord hπ l) ≫
          (R.openedTensorIso laws [Wf.letter i] (Wf.letterWord l)).hom) ⊗ₘ Wf.wireWord hπ l₂) ≫
        (R.openedTensorIso laws ([Wf.letter i] ++ Wf.letterWord l) (Wf.letterWord l₂)).hom ≫
          eqToHom (congrArg (R.openedObj laws)
            (show ([Wf.letter i] ++ Wf.letterWord l) ++ Wf.letterWord l₂ = [Wf.letter i] ++ Wf.letterWord (l ++ l₂) by
              rw [List.append_assoc, Wf.letterWord_append]))
    rw [pullHom_comp, Category.assoc, reassoc_of% hnat, hassoc]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [MonoidalCategory.tensorHom_def' (Wf.wire i)]
    simp only [Category.assoc]
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
    simp only [Category.assoc]
    rw [ih, Iso.hom_inv_id_assoc, whisker_exchange_assoc]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [hW]
    have hnat3 : ((Wf.wire i ⊗ₘ Wf.wireWord hπ l) ▷ BimCat.pullObj π (Wf.chainWord l₂)) ≫
        ((R.openedObj laws [Wf.letter i] ⊗ R.openedObj laws (Wf.letterWord l)) ◁ Wf.wireWord hπ l₂) ≫
        (α_ _ _ _).hom =
        (α_ _ _ _).hom ≫ (Wf.wire i ▷ (BimCat.pullObj π (Wf.chainWord l) ⊗ BimCat.pullObj π (Wf.chainWord l₂))) ≫
        (R.openedObj laws [Wf.letter i] ◁ (Wf.wireWord hπ l ⊗ₘ Wf.wireWord hπ l₂)) := by
      rw [← MonoidalCategory.tensorHom_def_assoc, MonoidalCategory.associator_naturality, MonoidalCategory.tensorHom_def (Wf.wire i)]
    conv_rhs =>
      rw [MonoidalCategory.tensorHom_def _ (Wf.wireWord hπ l₂), comp_whiskerRight, comp_whiskerRight]
      simp only [Category.assoc]
      rw [← whisker_exchange_assoc, reassoc_of% hoti', reassoc_of% hnat3]
    simp only [eqToHom_trans]

/-- **Reading carries tensor products** to the balanced tensor products of the readings, transported along the
tensorators of the opened record words. -/
theorem realize_tensor {l₁ l₂ l₁' l₂' : List Wf.ι} (f : Wf.chainWord l₁ ⟶ Wf.chainWord l₁')
    (g : Wf.chainWord l₂ ⟶ Wf.chainWord l₂') :
    Wf.realize hπ ((Wf.chainWordAppend l₁ l₂).hom ≫ (f ⊗ₘ g) ≫ (Wf.chainWordAppend l₁' l₂').inv) =
      eqToHom (congrArg (R.openedObj laws) (Wf.letterWord_append l₁ l₂)) ≫
        (R.openedTensorIso laws (Wf.letterWord l₁) (Wf.letterWord l₂)).inv ≫
        (Wf.realize hπ f ⊗ₘ Wf.realize hπ g) ≫
        (R.openedTensorIso laws (Wf.letterWord l₁') (Wf.letterWord l₂')).hom ≫
        eqToHom (congrArg (R.openedObj laws) (Wf.letterWord_append l₁' l₂')).symm := by
  have hin : BimCat.adj (Wf.wireWord hπ (l₁ ++ l₂)) ≫
      pullHom (F := R.refFrobenius laws) (π := π) (Wf.chainWordAppend l₁ l₂).hom =
      eqToHom (congrArg (R.openedObj laws) (Wf.letterWord_append l₁ l₂)) ≫
        (R.openedTensorIso laws (Wf.letterWord l₁) (Wf.letterWord l₂)).inv ≫
        (BimCat.adj (Wf.wireWord hπ l₁) ⊗ₘ BimCat.adj (Wf.wireWord hπ l₂)) ≫
        (pullTensor hπ (Wf.chainWord l₁) (Wf.chainWord l₂)).hom := by
    have h := congrArg BimCat.adj (Wf.wireWord_append hπ l₁ l₂)
    rw [adj_comp_bim', ← pullHom_adj, Wf.adj_chainWordAppend_inv] at h
    rw [h]
    simp only [adj_comp_bim', adj_eqToHom_bim, adj_openedTensorIso_hom, adj_tensorHom_bim, adj_pullTensor_inv,
      Category.assoc]
  have hnat : pullHom (F := R.refFrobenius laws) (π := π) (f ⊗ₘ g) =
      (pullTensor hπ (Wf.chainWord l₁) (Wf.chainWord l₂)).inv ≫ (pullHom f ⊗ₘ pullHom g) ≫
        (pullTensor hπ (Wf.chainWord l₁') (Wf.chainWord l₂')).hom :=
    pullTensor_natural hπ f g
  simp only [realize, pullHom_comp, Category.assoc]
  rw [reassoc_of% hin, hnat, Wf.wireWord_append hπ l₁' l₂']
  simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom_assoc]

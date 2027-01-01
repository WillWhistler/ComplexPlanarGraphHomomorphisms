module

public import SymPlGH.Evaluation.Odd.Chains.WordsCableTransport
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedTensor
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastRead

/-!
# Double crossings of realized words carried from a second chain datum (Section 15)

Lemma 15.16 and Section 15 (the crossings of the codes on their ranges are the crossings of the lifts).

A map of words over a realized alphabet is determined by its realization (`Realized.eq_of_realize_eq`). For two words
`U_t`, `U_s` and maps `Q_t`, `Q_g` on them with crossings `u`, `l` between them, the double crossing
`(Q_t ⊗ Q_g) u (Q_g ⊗ Q_t) l (Q_t ⊗ Q_g) = Q_t ⊗ Q_g` holds as soon as it holds for maps of the words of a second
chain datum, with letters of equal readings, that agree with the realizations along the equal readings
(`doubleCross_of_homTr`). A map of words with a given realization is `ι X ιᴴ` for words with unitary
realizations (`Realized.realize_mapOfRealize`, `Realized.rincl_tensor_unitary`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger

/-- Maps agreeing along the same equalities with two equal maps are equal. -/
theorem HomTr.eq_of_eq' {C : Type*} [Category C] {X₁ Y₁ X₂ Y₂ : C} {hX : X₁ = X₂} {hY : Y₁ = Y₂}
    {f₁ g₁ : X₁ ⟶ Y₁} {f₂ g₂ : X₂ ⟶ Y₂} (hf : HomTr hX hY f₁ f₂) (hg : HomTr hX hY g₁ g₂) (e : f₁ = g₁) :
    f₂ = g₂ := by
  subst hX hY
  exact (HomTr.eq hf).symm.trans (e.trans (HomTr.eq hg))

namespace Realized

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {L : Type} (A : Realized D L)

/-- **A map of words over a realized alphabet is determined by its realization.** -/
theorem eq_of_realize_eq {U V : FreeMonoidalCategory L} {f g : aread A.obj U ⟶ aread A.obj V}
    (h : A.realize f = A.realize g) : f = g := by
  have e : ∀ f : aread A.obj U ⟶ aread A.obj V, f = A.rincl U ≫ A.realize f ≫ d.adjoint (A.rincl V) := by
    intro f
    unfold realize
    simp only [Category.assoc]
    rw [reassoc_of% (A.rincl_iso U), A.rincl_iso V, Category.comp_id]
  rw [e f, e g, h]

/-- **The map of words with a given realization**, `ι X ιᴴ`, for words whose realizations are unitary. -/
def mapOfRealize {U V : FreeMonoidalCategory L} (X : D.wordObj (A.rword U) ⟶ D.wordObj (A.rword V)) :
    aread A.obj U ⟶ aread A.obj V :=
  A.rincl U ≫ X ≫ d.adjoint (A.rincl V)

/-- The realization of `ι X ιᴴ` is `X` when the realizations of the words are unitary. -/
theorem realize_mapOfRealize {U V : FreeMonoidalCategory L} (X : D.wordObj (A.rword U) ⟶ D.wordObj (A.rword V))
    (hU : d.adjoint (A.rincl U) ≫ A.rincl U = 𝟙 _) (hV : d.adjoint (A.rincl V) ≫ A.rincl V = 𝟙 _) :
    A.realize (A.mapOfRealize X) = X := by
  unfold realize mapOfRealize
  simp only [Category.assoc]
  rw [reassoc_of% hU, hV, Category.comp_id]

/-- **The realization of a tensor product of two words with unitary realizations is unitary.** -/
theorem rincl_tensor_unitary {U V : FreeMonoidalCategory L} (hU : d.adjoint (A.rincl U) ≫ A.rincl U = 𝟙 _)
    (hV : d.adjoint (A.rincl V) ≫ A.rincl V = 𝟙 _) :
    d.adjoint (A.rincl (FreeMonoidalCategory.tensor U V)) ≫ A.rincl (FreeMonoidalCategory.tensor U V) = 𝟙 _ := by
  show d.adjoint ((A.rincl U ⊗ₘ A.rincl V) ≫ (D.appendIso _ _).inv) ≫ (A.rincl U ⊗ₘ A.rincl V) ≫
    (D.appendIso _ _).inv = 𝟙 _
  rw [adjoint_comp', D.appendIso_adjoint_inv, SymPlGH.Tensor.Symmetry.adjoint_tensorHom']
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, hU, hV, id_tensorHom_id, Category.id_comp,
    Iso.hom_inv_id]

end Realized

section Transport

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {L₁ L₂ : Type} {read₁ : L₁ → BimCat F} {read₂ : L₂ → BimCat F}
  {act₁ : ActualClass (ReadWords.dagger read₁ (BimCat.bimMonoidalDagger (F := F)))}
  {act₂ : ActualClass (ReadWords.dagger read₂ (BimCat.bimMonoidalDagger (F := F)))}
  (D₁ : ChainData (ReadWords.dagger read₁ (BimCat.bimMonoidalDagger (F := F))) act₁)
  (D₂ : ChainData (ReadWords.dagger read₂ (BimCat.bimMonoidalDagger (F := F))) act₂)
  (hL : ∀ b, SymPlGH.Decision.Spaces.Words.real read₁ (D₁.letter b) =
    SymPlGH.Decision.Spaces.Words.real read₂ (D₂.letter b))
  {L : Type} (A : Realized D₂ L)

set_option hygiene false in
local notation "Tts" => FreeMonoidalCategory.tensor Ut Us
set_option hygiene false in
local notation "Tst" => FreeMonoidalCategory.tensor Us Ut

/-- **The double crossing of two realized words carried from a second chain datum** (Section 15): if the
realizations of `Q_t`, `Q_g` and of the crossings `u`, `l`, read on the products of the words through the append
isomorphisms, agree along the equal readings with maps `Π`, `Π'`, `l₁`, `l₁'` of the words of a chain datum with
letters of equal readings, and `(Π ⊗ Π') l₁ (Π' ⊗ Π) l₁' (Π ⊗ Π') = Π ⊗ Π'`, then
`(Q_t ⊗ Q_g) u (Q_g ⊗ Q_t) l (Q_t ⊗ Q_g) = Q_t ⊗ Q_g`. -/
theorem doubleCross_of_homTr {Ut Us : FreeMonoidalCategory L}
    (Qt : aread A.obj Ut ⟶ aread A.obj Ut) (Qg : aread A.obj Us ⟶ aread A.obj Us)
    (u : aread A.obj Ut ⊗ aread A.obj Us ⟶ aread A.obj Us ⊗ aread A.obj Ut)
    (l : aread A.obj Us ⊗ aread A.obj Ut ⟶ aread A.obj Ut ⊗ aread A.obj Us)
    (P₁ : D₁.wordObj (A.rword Ut) ⟶ D₁.wordObj (A.rword Ut)) (P₂ : D₁.wordObj (A.rword Us) ⟶ D₁.wordObj (A.rword Us))
    (l₁ : D₁.wordObj (A.rword Ut) ⊗ D₁.wordObj (A.rword Us) ⟶ D₁.wordObj (A.rword Us) ⊗ D₁.wordObj (A.rword Ut))
    (l₁' : D₁.wordObj (A.rword Us) ⊗ D₁.wordObj (A.rword Ut) ⟶ D₁.wordObj (A.rword Ut) ⊗ D₁.wordObj (A.rword Us))
    (hP₁ : HomTr (wordReal_eq D₁ D₂ hL (A.rword Ut)) (wordReal_eq D₁ D₂ hL (A.rword Ut)) P₁.hom (A.realize Qt).hom)
    (hP₂ : HomTr (wordReal_eq D₁ D₂ hL (A.rword Us)) (wordReal_eq D₁ D₂ hL (A.rword Us)) P₂.hom
      (A.realize Qg).hom)
    (hl : HomTr (congrArg₂ (· ⊗ ·) (wordReal_eq D₁ D₂ hL (A.rword Ut)) (wordReal_eq D₁ D₂ hL (A.rword Us)))
      (congrArg₂ (· ⊗ ·) (wordReal_eq D₁ D₂ hL (A.rword Us)) (wordReal_eq D₁ D₂ hL (A.rword Ut))) l₁.hom
      ((D₂.appendIso (A.rword Ut) (A.rword Us)).inv ≫
        A.realize (U := FreeMonoidalCategory.tensor Ut Us) (V := FreeMonoidalCategory.tensor Us Ut) u ≫
        (D₂.appendIso (A.rword Us) (A.rword Ut)).hom).hom)
    (hl' : HomTr (congrArg₂ (· ⊗ ·) (wordReal_eq D₁ D₂ hL (A.rword Us)) (wordReal_eq D₁ D₂ hL (A.rword Ut)))
      (congrArg₂ (· ⊗ ·) (wordReal_eq D₁ D₂ hL (A.rword Ut)) (wordReal_eq D₁ D₂ hL (A.rword Us))) l₁'.hom
      ((D₂.appendIso (A.rword Us) (A.rword Ut)).inv ≫
        A.realize (U := FreeMonoidalCategory.tensor Us Ut) (V := FreeMonoidalCategory.tensor Ut Us) l ≫
        (D₂.appendIso (A.rword Ut) (A.rword Us)).hom).hom)
    (hfam : (P₁ ⊗ₘ P₂) ≫ l₁ ≫ (P₂ ⊗ₘ P₁) ≫ l₁' ≫ (P₁ ⊗ₘ P₂) = P₁ ⊗ₘ P₂) :
    (Qt ⊗ₘ Qg) ≫ u ≫ (Qg ⊗ₘ Qt) ≫ l ≫ (Qt ⊗ₘ Qg) = Qt ⊗ₘ Qg := by
  have hb : (A.realize Qt ⊗ₘ A.realize Qg) ≫
      ((D₂.appendIso (A.rword Ut) (A.rword Us)).inv ≫
        A.realize (U := FreeMonoidalCategory.tensor Ut Us) (V := FreeMonoidalCategory.tensor Us Ut) u ≫
        (D₂.appendIso (A.rword Us) (A.rword Ut)).hom) ≫ (A.realize Qg ⊗ₘ A.realize Qt) ≫
      ((D₂.appendIso (A.rword Us) (A.rword Ut)).inv ≫
        A.realize (U := FreeMonoidalCategory.tensor Us Ut) (V := FreeMonoidalCategory.tensor Ut Us) l ≫
        (D₂.appendIso (A.rword Ut) (A.rword Us)).hom) ≫ (A.realize Qt ⊗ₘ A.realize Qg) =
      A.realize Qt ⊗ₘ A.realize Qg := by
    apply InducedCategory.hom_ext
    have hf := congrArg InducedCategory.Hom.hom hfam
    simp only [InducedCategory.comp_hom, ReadWords.tensorHom_hom] at hf ⊢
    exact HomTr.eq_of_eq' (HomTr.comp (HomTr.tensor hP₁ hP₂) (HomTr.comp hl (HomTr.comp (HomTr.tensor hP₂ hP₁)
      (HomTr.comp hl' (HomTr.tensor hP₁ hP₂))))) (HomTr.tensor hP₁ hP₂) hf
  apply A.eq_of_realize_eq (U := (Tts)) (V := (Tts))
  have e₁ := Realized.realize_comp A (U := (Tts)) (V := (Tts))
    (W := (Tts)) (Qt ⊗ₘ Qg) (u ≫ (Qg ⊗ₘ Qt) ≫ l ≫ (Qt ⊗ₘ Qg))
  have e₂ := Realized.realize_comp A (U := (Tts)) (V := (Tst))
    (W := (Tts)) u ((Qg ⊗ₘ Qt) ≫ l ≫ (Qt ⊗ₘ Qg))
  have e₃ := Realized.realize_comp A (U := (Tst)) (V := (Tst))
    (W := (Tts)) (Qg ⊗ₘ Qt) (l ≫ (Qt ⊗ₘ Qg))
  have e₄ := Realized.realize_comp A (U := (Tst)) (V := (Tts))
    (W := (Tts)) l (Qt ⊗ₘ Qg)
  have t₁ := Realized.realize_tensor A Qt Qg
  have t₂ := Realized.realize_tensor A Qg Qt
  refine (e₁.trans (congrArg (A.realize (U := (Tts)) (V := (Tts)) (Qt ⊗ₘ Qg) ≫ ·)
    (e₂.trans (congrArg (A.realize (U := (Tts)) (V := (Tst)) u ≫ ·)
      (e₃.trans (congrArg (A.realize (U := (Tst)) (V := (Tst))
        (Qg ⊗ₘ Qt) ≫ ·) e₄)))))).trans ?_
  erw [t₁, t₂]
  conv_rhs => rw [← hb]
  simp only [Category.assoc]
  repeat (erw [Category.assoc])
  rfl

end Transport

end SymPlGH.Evaluation.Odd.Detectors.Alpha

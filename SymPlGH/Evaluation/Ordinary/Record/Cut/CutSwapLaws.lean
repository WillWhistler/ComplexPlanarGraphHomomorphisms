module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutLineFields
public import SymPlGH.Evaluation.Ordinary.Record.GeneratedSwapRead
public import SymPlGH.Evaluation.Ordinary.Record.SwapTransport
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The laws of the generated exchange of the strand past a line at the cut

Lemmas 17.9 and 17.19 (the exchange is unitary).

At a reading the exchange of the strand past a line is the cup of the strand into the odd letter and its dual, the
exchanges of the line past both and the adjoint cup (`Palette.swapRead_eq`), and it carries the unit of the strand
through (`Palette.swapRead_unit`, from `lineSwap_natural₀`). At the cut the presented cup and exchanges are their
expanded generators (scale one), so their coupons read as the generators conjugated in the ranges of their letters
(`cutReadingB_G_cup_words`, `cutReadingB_G_exch_words`), and the generated maps of coupons read accordingly (`G_gen12`,
`G_gen22`). The composite read in the ranges is the exchange of the reading conjugated in the ranges
(`cutSwapRead_laws`, through `swap_conj`), hence natural against the product of the strand, carrying its unit through
and unitary. With `swapLaws_of_reading` the generated exchange at the cut satisfies the laws of an exchange as matrices,
against any generated product and unit reading as the product and the unit of the strand (`cutSwap_swapLaws`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- **The exchange of the strand past a line at a reading** is the cup of the strand into the odd letter and its dual,
the exchanges of the line past both, and the adjoint cup. -/
theorem swapRead_eq (ℓ : LineLetter L.period) (o : Bool) :
    swapRead R ℓ o = (_ ◁ cupReadX P words R o) ≫ (α_ _ _ _).inv ≫ (exchRead R ℓ o ▷ _) ≫ (α_ _ _ _).hom ≫
      (_ ◁ exchRead R ℓ (!o)) ≫ (α_ _ _ _).inv ≫ (d.adjoint (cupReadX P words R o) ▷ _) := by
  have he : ∀ X Y : Word (PLetter L.period), d.adjoint (R.e X Y).inv = (R.e X Y).hom := fun X Y => by
    rw [← R.e_unitary, d.adjoint_adjoint]
  simp only [swapRead, rd, lineSwapDiag, GeneratedReading.diag, cupReadX, exchRead, d.adjoint_comp, R.e_unitary, he,
    d.adjoint_whiskerRight, d.adjoint_whiskerLeft, d.adjoint_associator]
  simp

/-- **The exchange of the strand past a line carries the unit of the strand through** (Lemma 17.8 for a state). -/
theorem swapRead_unit (ℓ : LineLetter L.period) (o : Bool) :
    (ρ_ _).inv ≫ (_ ◁ unitReadA P words R) ≫ swapRead R ℓ o = (λ_ _).inv ≫ (unitReadA P words R ▷ _) := by
  have h := diag_eq_of_read' P words R (lineSwap_natural₀ P words ℓ o (.gen (unitAGen P words)))
  have h' := congrArg (fun t => (ρ_ _).inv ≫ (_ ◁ R.e₀.inv) ≫ (R.e _ _).inv ≫ t ≫ (R.e _ _).hom) h
  simp only [GeneratedReading.diag, d.adjoint_comp, R.e_unitary, d.adjoint_whiskerRight,
    d.adjoint_leftUnitor, R.e₀_unitary] at h'
  simp only [swapRead, rd, unitReadA, stateUnitA_eq]
  simp at h' ⊢
  exact h'

end SymPlGH.Evaluation.Ordinary.Palette

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric

universe u v

section Generic

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {L : Type} {F : Alphabet L} (Rd : GeneratedReading d F) {n : ℕ} (σ : Fin n → L)

/-- The reading of the one-letter coupon is the one-letter word isomorphism. -/
theorem G_oneRead' (x : Fin n) : Rd.G (oneRead σ x) = (wordOne Rd σ [x] x rfl).hom := by
  rw [oneRead, Rd.G_unitR]
  simp only [wordOne, Iso.trans_hom, whiskerLeftIso_hom]

/-- The reading of the two-letter coupon through the tensorator and the one-letter isomorphisms. -/
theorem G_twoRead (x y : Fin n) :
    Rd.G (twoRead σ x y) = (Rd.e _ _).hom ≫ (_ ◁ (wordOne Rd σ [y] y rfl).hom) ≫ (Rd.e _ _).inv := by
  rw [twoRead, GenHom.G_tensor, GenHom.G_id, G_oneRead', id_tensorHom]

/-- **A coupon on the words `[a]`, `[x, y]` reading as `g` gives the generated map reading as `g`.** -/
theorem G_gen12 (w₁ w₂ : List (Fin n)) (a x y : Fin n) (hw₁ : w₁ = [a]) (hw₂ : w₂ = [x, y])
    (c : F.homSpan (ofList σ w₁) (ofList σ w₂)) (g : Rd.w (.letter (σ a)) ⟶ Rd.w (.letter (σ x)) ⊗ Rd.w (.letter (σ y)))
    (hc : Rd.G c = (wordOne Rd σ w₁ a hw₁).hom ≫ g ≫ (wordTwo Rd σ w₂ x y hw₂).inv) :
    Rd.G (gen12 σ w₁ w₂ a x y hw₁ hw₂ c) = g ≫ (Rd.e _ _).inv := by
  subst hw₁ hw₂
  change Rd.G (GenHom.comp (GenHom.adj (oneRead σ a)) (GenHom.comp c (twoRead σ x y))) = _
  rw [GenHom.G_comp, GenHom.G_comp, GenHom.G_adj, hc, G_oneRead', G_twoRead]
  simp [wordOne, wordTwo, d.adjoint_comp, Rd.e_unitary, d.adjoint_whiskerLeft, Rd.e₀_unitary]

/-- **A coupon on the words `[l, x]`, `[x, l]` reading as `g` gives the generated map reading as `g`.** -/
theorem G_gen22 (w₁ w₂ : List (Fin n)) (l x : Fin n) (hw₁ : w₁ = [l, x]) (hw₂ : w₂ = [x, l])
    (c : F.homSpan (ofList σ w₁) (ofList σ w₂))
    (g : Rd.w (.letter (σ l)) ⊗ Rd.w (.letter (σ x)) ⟶ Rd.w (.letter (σ x)) ⊗ Rd.w (.letter (σ l)))
    (hc : Rd.G c = (wordTwo Rd σ w₁ l x hw₁).hom ≫ g ≫ (wordTwo Rd σ w₂ x l hw₂).inv) :
    Rd.G (gen22 σ w₁ w₂ l x hw₁ hw₂ c) = (Rd.e _ _).hom ≫ g ≫ (Rd.e _ _).inv := by
  subst hw₁ hw₂
  change Rd.G (GenHom.comp (GenHom.adj (twoRead σ l x)) (GenHom.comp c (twoRead σ x l))) = _
  rw [GenHom.G_comp, GenHom.G_comp, GenHom.G_adj, hc, G_twoRead, G_twoRead]
  simp [wordOne, wordTwo, d.adjoint_comp, Rd.e_unitary, d.adjoint_whiskerLeft, Rd.e₀_unitary, adjoint_e_inv]

end Generic

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Odd.Record LabelProp Strand CodeLegs
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette stateGenH statePaletteGen PalGen)
open PlanarCounting.Statement SymPlGH.GHStatement

namespace Ribbon

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (Rd : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

open scoped Notation.PD_PW

/-- The presented cup of an odd letter is its expanded generator (scale `1`). -/
theorem presRole_cup_of (o : Bool) (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hk : RoleParity k) (e : k = .cup o) :
    (Palette.presRoleMat (PD) (PW) P.field k).submatrix ⇑(Palette.wordTransport (PD) (PW) (k.output (PW))).symm
        ⇑(Palette.wordTransport (PD) (PW) k.input).symm = (1 : ℂ) • Palette.expandGen (PD) (PW) (PalGen.role k hk) := by
  subst e
  exact Palette.presRole_cup (PD) (PW) P.field o hk

/-- The presented exchange of a line past an odd letter is its expanded generator (scale `1`). -/
theorem presRole_exch_of (ℓ : LineLetter Lf.period) (o : Bool)
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (hk : RoleParity k) (e : k = .exch ℓ o) :
    (Palette.presRoleMat (PD) (PW) P.field k).submatrix ⇑(Palette.wordTransport (PD) (PW) (k.output (PW))).symm
        ⇑(Palette.wordTransport (PD) (PW) k.input).symm = (1 : ℂ) • Palette.expandGen (PD) (PW) (PalGen.role k hk) := by
  subst e
  exact Palette.presRole_exch (PD) (PW) P.field ℓ o hk

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- **The cup at the cut reads as the cup of the odd letter** conjugated in the ranges of its letters (scale `1`). -/
theorem cutReadingB_G_cup_words (o : Bool) (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o))))
    (hc₁ : cutSigIn T R (.cup o) = [(physRoles T R).letter .even])
    (hc₂ : cutSigOut T R (.cup o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.odd (!o))]) :
    (cutReadingB pd Rd).G ⟨gRZ T R pd.Z ((physRoles T R).coupon (.cup o)) h, (gRZ_rRealB pd T R _ h).mem⟩ =
      (wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ hc₁).hom ≫
        conjAt12 pd Rd (physLetterT T R ((physRoles T R).letter .even)) _ (cutL_eq .even) (physLetterT T R
          ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) (physLetterT T R ((physRoles T R).letter (.odd
          (!o)))) _ (cutL_eq (.odd (!o))) (Palette.cupReadX _ _ Rd o) ≫
        (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ hc₂).inv :=
  (cutReadingB_G_gRZ_of pd Rd T R _ h 1 (presRole_cup_of o _ h (physRoles_roleOf_coupon T R (.cup o)))).trans
    ((congrArg ((1 : ℂ) • ·) (cutCup_form_list pd Rd T R o _ _ hc₁ hc₂ _ (physRoles_roleOf_coupon T R (.cup o)) h
      _ _)).trans (one_smul _ _))

/-- **The exchange of a line past an odd letter at the cut reads as the exchange of the reading** conjugated in the
ranges of its letters (scale `1`). -/
theorem cutReadingB_G_exch_words (ℓ : LineLetter Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.exch ℓ o))))
    (he₁ : cutSigIn T R (.exch ℓ o) = [(physRoles T R).letter (.line ℓ.1 ℓ.2), (physRoles T R).letter (.odd o)])
    (he₂ : cutSigOut T R (.exch ℓ o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.line ℓ.1 ℓ.2)]) :
    (cutReadingB pd Rd).G ⟨gRZ T R pd.Z ((physRoles T R).coupon (.exch ℓ o)) h, (gRZ_rRealB pd T R _ h).mem⟩ =
      (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ he₁).hom ≫
        conjAt22 pd Rd (physLetterT T R ((physRoles T R).letter (.line ℓ.1 ℓ.2))) _ (cutL_eq (.line ℓ.1 ℓ.2))
          (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o))
          (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o))
          (physLetterT T R ((physRoles T R).letter (.line ℓ.1 ℓ.2))) _ (cutL_eq (.line ℓ.1 ℓ.2))
          (Palette.exchRead Rd ℓ o) ≫
        (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ he₂).inv :=
  (cutReadingB_G_gRZ_of pd Rd T R _ h 1 (presRole_exch_of ℓ o _ h (physRoles_roleOf_coupon T R (.exch ℓ o)))).trans
    ((congrArg ((1 : ℂ) • ·) (cutExch_form_list pd Rd T R ℓ o _ _ he₁ he₂ _
      (physRoles_roleOf_coupon T R (.exch ℓ o)) h _ _)).trans (one_smul _ _))

omit [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] in
/-- In the dagger Karoubi envelope, the dagger of a tensor product is the tensor product of the
    daggers. -/
theorem adjoint_tensorHom_dk {X Y X' Y' : DaggerKaroubi d.toComplexDagger} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (DaggerKaroubi.monoidalDagger d).adjoint (f ⊗ₘ g) =
      (DaggerKaroubi.monoidalDagger d).adjoint f ⊗ₘ (DaggerKaroubi.monoidalDagger d).adjoint g := by
  rw [MonoidalCategory.tensorHom_def, (DaggerKaroubi.monoidalDagger d).adjoint_comp,
    (DaggerKaroubi.monoidalDagger d).adjoint_whiskerRight, (DaggerKaroubi.monoidalDagger d).adjoint_whiskerLeft,
    MonoidalCategory.tensorHom_def']

/-- **The exchange of the strand past a line at the cut**: the composite of the cup and the exchanges read in the
ranges of their letters. -/
def cutSwapRead (ℓ : LineLetter Lf.period) (o : Bool) (cL cA cX cY : CompiledLetter Lf.period)
    (hL : cL = .line ℓ.1 ℓ.2) (hA : cA = .even) (hX : cX = .odd o) (hY : cY = .odd (!o)) :
    (cutReadingB pd Rd).w (.letter (some cL)) ⊗ (cutReadingB pd Rd).w (.letter (some cA)) ⟶
      (cutReadingB pd Rd).w (.letter (some cA)) ⊗ (cutReadingB pd Rd).w (.letter (some cL)) :=
  (_ ◁ conjAt12 pd Rd cA _ hA cX _ hX cY _ hY (Palette.cupReadX _ _ Rd o)) ≫ (α_ _ _ _).inv ≫
    (conjAt22 pd Rd cL _ hL cX _ hX cX _ hX cL _ hL (Palette.exchRead Rd ℓ o) ▷ _) ≫ (α_ _ _ _).hom ≫
    (_ ◁ conjAt22 pd Rd cL _ hL cY _ hY cY _ hY cL _ hL (Palette.exchRead Rd ℓ (!o))) ≫ (α_ _ _ _).inv ≫
    ((DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd cA _ hA cX _ hX cY _ hY (Palette.cupReadX _ _ Rd o)) ▷
      _)

/-- **The laws of the exchange of the strand past a line at the cut**: natural against the product of the strand,
carrying its unit through, and unitary Lemmas 17.8 and 17.9. -/
theorem cutSwapRead_laws (ℓ : LineLetter Lf.period) (o : Bool) (cL cA cX cY : CompiledLetter Lf.period)
    (hL : cL = .line ℓ.1 ℓ.2) (hA : cA = .even) (hX : cX = .odd o) (hY : cY = .odd (!o)) :
    ((_ ◁ mulCutAt pd Rd cA hA) ≫ cutSwapRead pd Rd ℓ o cL cA cX cY hL hA hX hY =
      (α_ _ _ _).inv ≫ (cutSwapRead pd Rd ℓ o cL cA cX cY hL hA hX hY ▷ _) ≫ (α_ _ _ _).hom ≫
        (_ ◁ cutSwapRead pd Rd ℓ o cL cA cX cY hL hA hX hY) ≫ (α_ _ _ _).inv ≫ (mulCutAt pd Rd cA hA ▷ _)) ∧
    ((ρ_ _).inv ≫ (_ ◁ unitCutAt pd Rd cA hA) ≫ cutSwapRead pd Rd ℓ o cL cA cX cY hL hA hX hY =
      (λ_ _).inv ≫ (unitCutAt pd Rd cA hA ▷ _)) ∧
    (cutSwapRead pd Rd ℓ o cL cA cX cY hL hA hX hY ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (cutSwapRead pd Rd ℓ o cL cA cX cY hL hA hX hY) = 𝟙 _) ∧
    ((DaggerKaroubi.monoidalDagger d).adjoint (cutSwapRead pd Rd ℓ o cL cA cX cY hL hA hX hY) ≫
        cutSwapRead pd Rd ℓ o cL cA cX cY hL hA hX hY = 𝟙 _) := by
  subst hL hA hX hY
  have io : ∀ c : CompiledLetter Lf.period, cutIncl pd Rd c ≫ cutOut pd Rd c = 𝟙 _ := fun c =>
    Rd.rangeIncl_out (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z) _
  have oi : ∀ c : CompiledLetter Lf.period, cutOut pd Rd c ≫ cutIncl pd Rd c = 𝟙 _ := fun c =>
    cutOut_incl (pd := pd) (Rd := Rd) c
  have key : cutSwapRead pd Rd ℓ o _ _ _ _ rfl rfl rfl rfl =
      (cutIncl pd Rd _ ⊗ₘ cutIncl pd Rd _) ≫ Palette.swapRead Rd ℓ o ≫ (cutOut pd Rd _ ⊗ₘ cutOut pd Rd _) := by
    have ha : (DaggerKaroubi.monoidalDagger d).adjoint (cutIncl pd Rd .even ≫ Palette.cupReadX _ _ Rd o ≫
        (cutOut pd Rd (.odd o) ⊗ₘ cutOut pd Rd (.odd (!o)))) = (cutIncl pd Rd (.odd o) ⊗ₘ cutIncl pd Rd (.odd (!o))) ≫
          (DaggerKaroubi.monoidalDagger d).adjoint (Palette.cupReadX _ _ Rd o) ≫ cutOut pd Rd .even := by
      rw [(DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_comp,
        adjoint_tensorHom_dk, adjoint_cutOut, adjoint_cutOut, adjoint_cutIncl, Category.assoc]
    change (_ ◁ (cutIncl pd Rd .even ≫ Palette.cupReadX _ _ Rd o ≫
        (cutOut pd Rd (.odd o) ⊗ₘ cutOut pd Rd (.odd (!o))))) ≫ (α_ _ _ _).inv ≫
      (((cutIncl pd Rd (.line ℓ.1 ℓ.2) ⊗ₘ cutIncl pd Rd (.odd o)) ≫ Palette.exchRead Rd ℓ o ≫
        (cutOut pd Rd (.odd o) ⊗ₘ cutOut pd Rd (.line ℓ.1 ℓ.2))) ▷ _) ≫ (α_ _ _ _).hom ≫
      (_ ◁ ((cutIncl pd Rd (.line ℓ.1 ℓ.2) ⊗ₘ cutIncl pd Rd (.odd (!o))) ≫ Palette.exchRead Rd ℓ (!o) ≫
        (cutOut pd Rd (.odd (!o)) ⊗ₘ cutOut pd Rd (.line ℓ.1 ℓ.2)))) ≫ (α_ _ _ _).inv ≫
      ((DaggerKaroubi.monoidalDagger d).adjoint (cutIncl pd Rd .even ≫ Palette.cupReadX _ _ Rd o ≫
        (cutOut pd Rd (.odd o) ⊗ₘ cutOut pd Rd (.odd (!o)))) ▷ _) = _
    rw [ha, swap_conj (cutIncl pd Rd _) (cutOut pd Rd _) (cutIncl pd Rd .even) (cutOut pd Rd .even) (io _) (oi _)
      (cutIncl pd Rd _) (cutOut pd Rd _) (cutIncl pd Rd _) (cutOut pd Rd _) (oi _) (oi _) (io _) (io _),
      ← Palette.swapRead_eq]
  obtain ⟨u₁, u₂⟩ := Palette.swapRead_unitary Rd ℓ o
  have hadj : (DaggerKaroubi.monoidalDagger d).adjoint ((cutIncl pd Rd (.line ℓ.1 ℓ.2) ⊗ₘ cutIncl pd Rd .even) ≫
      Palette.swapRead Rd ℓ o ≫ (cutOut pd Rd .even ⊗ₘ cutOut pd Rd (.line ℓ.1 ℓ.2))) =
      (cutIncl pd Rd .even ⊗ₘ cutIncl pd Rd (.line ℓ.1 ℓ.2)) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (Palette.swapRead Rd ℓ o) ≫
        (cutOut pd Rd (.line ℓ.1 ℓ.2) ⊗ₘ cutOut pd Rd .even) := by
    rw [(DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_comp,
      adjoint_tensorHom_dk, adjoint_tensorHom_dk, adjoint_cutOut, adjoint_cutOut, adjoint_cutIncl, adjoint_cutIncl,
      Category.assoc]
  rw [key]
  refine ⟨swap_nat_transport (cutIncl pd Rd _) (cutOut pd Rd _) (cutIncl pd Rd .even) (cutOut pd Rd .even) (io _)
    (oi _) (io _) (oi _) (Palette.swapRead Rd ℓ o) (Palette.mulReadA _ _ Rd) (Palette.swapRead_mul Rd ℓ o),
    swap_unit_transport (cutIncl pd Rd _) (cutOut pd Rd _) (cutIncl pd Rd .even) (cutOut pd Rd .even) (io _) (oi _)
      (Palette.swapRead Rd ℓ o) (Palette.unitReadA _ _ Rd) (Palette.swapRead_unit Rd ℓ o), ?_, ?_⟩
  · rw [hadj]
    simp only [Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc, oi, oi, id_tensorHom_id, Category.id_comp, reassoc_of% u₁,
      tensorHom_comp_tensorHom, io, io, id_tensorHom_id]
  · rw [hadj]
    simp only [Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc, oi, oi, id_tensorHom_id, Category.id_comp, reassoc_of% u₂,
      tensorHom_comp_tensorHom, io, io, id_tensorHom_id]

/-- **The generated exchange of the strand past a line at the cut satisfies the laws of an exchange** (Lemma 17.19,
the naturality of the line exchange, Lemma 17.16) against any generated product and unit reading as the product
and the unit of the strand in the range of `A`: the coupons of the cup and of the exchanges read at scale one, so the
generated exchange reads as the exchange of the reading conjugated in the ranges of its letters. -/
theorem cutSwap_swapLaws (ℓ : LineLetter Lf.period) (o : Bool)
    (hcu : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o))))
    (he : RoleParity (physRoleOf T R ((physRoles T R).coupon (.exch ℓ o))))
    (hf : RoleParity (physRoleOf T R ((physRoles T R).coupon (.exch ℓ (!o)))))
    (hc₁ : cutSigIn T R (.cup o) = [(physRoles T R).letter .even])
    (hc₂ : cutSigOut T R (.cup o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.odd (!o))])
    (he₁ : cutSigIn T R (.exch ℓ o) = [(physRoles T R).letter (.line ℓ.1 ℓ.2), (physRoles T R).letter (.odd o)])
    (he₂ : cutSigOut T R (.exch ℓ o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.line ℓ.1 ℓ.2)])
    (hf₁ : cutSigIn T R (.exch ℓ (!o)) =
      [(physRoles T R).letter (.line ℓ.1 ℓ.2), (physRoles T R).letter (.odd (!o))])
    (hf₂ : cutSigOut T R (.exch ℓ (!o)) =
      [(physRoles T R).letter (.odd (!o)), (physRoles T R).letter (.line ℓ.1 ℓ.2)])
    (μ : (cutPalB pd).homSpan (.tensor (.letter (cutL .even)) (.letter (cutL .even))) (.letter (cutL .even)))
    (η : (cutPalB pd).homSpan .empty (.letter (cutL .even)))
    (hGμ : (cutReadingB pd Rd).G μ = ((cutReadingB pd Rd).e _ _).hom ≫ mulCut pd Rd)
    (hGη : (cutReadingB pd Rd).G η = (cutReadingB pd Rd).e₀.hom ≫ unitCut pd Rd) :
    SwapLaws (genSwap (F := cutPalB pd) (someL (physLetterT T R)) _ _ _ _ _ _ _ _ _ _ hc₁ hc₂ he₁ he₂ hf₁ hf₂
      ⟨gRZ T R pd.Z ((physRoles T R).coupon (.cup o)) hcu, (gRZ_rRealB pd T R _ hcu).mem⟩
      ⟨gRZ T R pd.Z ((physRoles T R).coupon (.exch ℓ o)) he, (gRZ_rRealB pd T R _ he).mem⟩
      ⟨gRZ T R pd.Z ((physRoles T R).coupon (.exch ℓ (!o))) hf, (gRZ_rRealB pd T R _ hf).mem⟩) μ η := by
  obtain ⟨n₁, u₁, a₁, a₂⟩ := cutSwapRead_laws pd Rd ℓ o _ _ _ _ (cutL_eq (.line ℓ.1 ℓ.2)) (cutL_eq .even)
    (cutL_eq (.odd o)) (cutL_eq (.odd (!o)))
  refine swapLaws_of_reading (cutReadingB pd Rd) _ μ η (cutSwapRead pd Rd ℓ o _ _ _ _ (cutL_eq (.line ℓ.1 ℓ.2))
    (cutL_eq .even) (cutL_eq (.odd o)) (cutL_eq (.odd (!o)))) (mulCut pd Rd) (unitCut pd Rd) ?_ hGμ hGη n₁ u₁ a₁ a₂
  exact G_swapMat _ _ _ _ _ _ _ (G_gen12 _ _ _ _ _ _ _ _ _ _ _ (cutReadingB_G_cup_words pd Rd T R o hcu hc₁ hc₂))
    (G_gen22 _ _ _ _ _ _ _ _ _ _ (cutReadingB_G_exch_words pd Rd T R ℓ o he he₁ he₂))
    (G_gen22 _ _ _ _ _ _ _ _ _ _ (cutReadingB_G_exch_words pd Rd T R ℓ (!o) hf hf₁ hf₂))

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

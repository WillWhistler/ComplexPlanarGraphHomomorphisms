module

public import SymPlGH.Evaluation.Ordinary.Record.BlockRead
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCouponReads
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutMatrixUnits
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutUnitLawProps
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutActX

/-!
# The unit law of the collected block at the cut

Lemma 17.27 (a commuting map is the identity on the matrix indices times its restriction at `(1,1)`),
Lemmas 17.8 and 17.9.

At the cut the coupon of a collected block reads as a multiple of the block of the reading between the inclusion of
the range of its input word and the projection onto the range of its output word (`cutReadingB_G_block`). A family of
morphisms of the letters at the cut acting at the last letter passes the projection onto the range of a word and the
inclusion of the range, as the family read through the ranges (`wordOutC_wordLast`, `wordInclC_wordLast_one`), and it
passes the block of the reading (`Palette.blockRead_wordLast`), so it passes the coupon of the block
(`cutBlock_wordLast`, in particular the right units: `cutBlock_unitR`). On the fibres this is the field `hmBlock`
(`cutUnits_block`): no implementer is needed, the block is the state of its lines beside the strand.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette stateGenH statePaletteGen PalGen roleWord)
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The range identity of a block with one line. -/
theorem range_base_gen {TR TC a a' z z' : C} (eR : TR ≅ a ⊗ z) (eC : TC ≅ a' ⊗ z') (o : a ⟶ a') (oz : z ⟶ z')
    (h : a' ⟶ a') (hr : a ⟶ a) (hrel : o ≫ h = hr ≫ o) :
    (eR.hom ≫ (o ⊗ₘ oz) ≫ eC.inv) ≫ (eC.hom ≫ (h ⊗ₘ 𝟙 z') ≫ eC.inv) =
      (eR.hom ≫ (hr ⊗ₘ 𝟙 z) ≫ eR.inv) ≫ (eR.hom ≫ (o ⊗ₘ oz) ≫ eC.inv) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    Category.comp_id, hrel]

/-- The range identity of a block with more lines. -/
theorem range_cons_gen {TR TC a a' B B' : C} (eR : TR ≅ a ⊗ B) (eC : TC ≅ a' ⊗ B') (o : a ⟶ a') (oB : B ⟶ B')
    (LB : B' ⟶ B') (LR : B ⟶ B) (ih : oB ≫ LB = LR ≫ oB) :
    (eR.hom ≫ (o ⊗ₘ oB) ≫ eC.inv) ≫ (eC.hom ≫ (𝟙 a' ⊗ₘ LB) ≫ eC.inv) =
      (eR.hom ≫ (𝟙 a ⊗ₘ LR) ≫ eR.inv) ≫ (eR.hom ≫ (o ⊗ₘ oB) ≫ eC.inv) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    Category.comp_id, ih]

/-- A chain of passages through inclusions and outclusions. -/
theorem chain_pass_gen {A₀ A₁ A₂ B₂ B₁ B₀ : C} (I : A₀ ⟶ A₁) (E₁ : A₁ ⟶ A₂) (Gb : A₂ ⟶ B₂) (E₂ : B₂ ⟶ B₁)
    (O : B₁ ⟶ B₀) (L₀ : A₀ ⟶ A₀) (L₁ : A₁ ⟶ A₁) (L₂ : A₂ ⟶ A₂) (K₂ : B₂ ⟶ B₂) (K₁ : B₁ ⟶ B₁) (K₀ : B₀ ⟶ B₀)
    (hI : I ≫ L₁ = L₀ ≫ I) (hE₁ : E₁ ≫ L₂ = L₁ ≫ E₁) (hG : Gb ≫ K₂ = L₂ ≫ Gb) (hE₂ : E₂ ≫ K₁ = K₂ ≫ E₂)
    (hO : O ≫ K₀ = K₁ ≫ O) :
    (I ≫ E₁ ≫ Gb ≫ E₂ ≫ O) ≫ K₀ = L₀ ≫ (I ≫ E₁ ≫ Gb ≫ E₂ ≫ O) := by
  simp only [Category.assoc]
  rw [hO, reassoc_of% hE₂, reassoc_of% hG, reassoc_of% hE₁, reassoc_of% hI]

/-- Converting a passage through two inclusions. -/
theorem conv_pass_gen {A₀ A₁ A₁' A₂ B₂ B₁ B₁' B₀ : C} (ri : A₀ ⟶ A₁') (E : A₁' ⟶ A₂) (I : A₀ ⟶ A₁) (E₁ : A₁ ⟶ A₂)
    (hI : ri ≫ E = I ≫ E₁) (Gb : A₂ ⟶ B₂) (E' : B₂ ⟶ B₁') (ro : B₁' ⟶ B₀) (E₂ : B₂ ⟶ B₁) (O : B₁ ⟶ B₀)
    (hO : E' ≫ ro = E₂ ≫ O) : ri ≫ E ≫ Gb ≫ E' ≫ ro = I ≫ E₁ ≫ Gb ≫ E₂ ≫ O := by
  rw [reassoc_of% hI, hO]

end Generic

section Fibre

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {L : Type} {F : Alphabet L} (R : GeneratedReading d F)
  (H : ∀ a : L, R.w (.letter a) ⟶ R.w (.letter a)) {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (Pl : PointedLabels d Lab) {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Pp : PlainPalette (R.regularFibre Pl) line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)

/-- The operator at the last position of a word, for a word given as a list ending in a letter. -/
theorem shapeAt_wordLast_eq (w ls : List (Fin n)) (x : Fin n) (hw : w = ls ++ [x]) (k : ℕ) (hk : k = ls.length)
    (a c : Lab) :
    shapeAt Pp.fibre σ (fun y a b => R.fibreMor Pl (H (σ y)) a b) w k a c =
      R.fibreMor Pl (wordLast R H (ofList σ w)) a c := by
  subst hw hk
  exact shapeAt_wordLast R H Pl Pp σ x ls a c

end Fibre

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

/-- **A family of morphisms of the letters at the cut read through the ranges of the letters**, on the reading. -/
def cutLiftH (Hc : ∀ y : PLetter Lf.period, (cutReadingB pd Rd).w (.letter y) ⟶ (cutReadingB pd Rd).w (.letter y)) :
    ∀ a : PLetter Lf.period, Rd.w (.letter a) ⟶ Rd.w (.letter a)
  | some c => cutOut pd Rd c ≫ Hc (some c) ≫ cutIncl pd Rd c
  | none => 𝟙 _

/-- The cut inclusion followed by the cut outclusion is the identity. -/
alias cutRangeIncl_out := SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.cutIncl_out

variable (Hc : ∀ y : PLetter Lf.period, (cutReadingB pd Rd).w (.letter y) ⟶ (cutReadingB pd Rd).w (.letter y))

/-- The word outclusion of a letter intertwines `Hc` with the cut lift of `Hc`. -/
theorem cutOut_liftH (c : CompiledLetter Lf.period) :
    wordOutC pd Rd (.letter (some c)) (Option.some_ne_none _) ≫ Hc (some c) =
      cutLiftH pd Rd Hc (some c) ≫ wordOutC pd Rd (.letter (some c)) (Option.some_ne_none _) := by
  rw [wordOutC_letter, cutLiftH, Category.assoc, Category.assoc, cutRangeIncl_out, Category.comp_id]

/-- The word inclusion of a letter intertwines the cut lift of `Hc` with `Hc`. -/
theorem cutIncl_liftH (c : CompiledLetter Lf.period) :
    wordInclC pd Rd (.letter (some c)) (Option.some_ne_none _) ≫ cutLiftH pd Rd Hc (some c) =
      Hc (some c) ≫ wordInclC pd Rd (.letter (some c)) (Option.some_ne_none _) := by
  rw [wordInclC_letter, cutLiftH, ← Category.assoc, cutRangeIncl_out, Category.id_comp]

/-- **A family at the cut acting at the last letter passes the projection onto the range of a word** as the family read
through the ranges of the letters. -/
theorem wordOutC_wordLast {n : ℕ} (τ : Fin n → CompiledLetter Lf.period) :
    ∀ w : List (Fin n), w ≠ [] →
      wordOutC pd Rd (ofList (someL τ) w) (Palette.codeFree_ofList τ w) ≫
          wordLast (cutReadingB pd Rd) Hc (ofList (someL τ) w) =
        wordLast Rd (cutLiftH pd Rd Hc) (ofList (someL τ) w) ≫
          wordOutC pd Rd (ofList (someL τ) w) (Palette.codeFree_ofList τ w)
  | [], h => absurd rfl h
  | [x], _ => by
    have ho : wordOutC pd Rd (ofList (someL τ) [x]) (Palette.codeFree_ofList τ [x]) =
        (Rd.e _ _).hom ≫ (wordOutC pd Rd (.letter (some (τ x))) (Option.some_ne_none _) ⊗ₘ
          wordOutC pd Rd .empty trivial) ≫ ((cutReadingB pd Rd).e _ _).inv :=
      wordOutC_tensor pd Rd _ _ _ _
    rw [ho]
    exact range_base_gen _ _ _ _ _ _ (cutOut_liftH pd Rd Hc (τ x))
  | y :: z :: rest, _ => by
    have ho : wordOutC pd Rd (ofList (someL τ) (y :: z :: rest)) (Palette.codeFree_ofList τ (y :: z :: rest)) =
        (Rd.e _ _).hom ≫ (wordOutC pd Rd (.letter (some (τ y))) (Option.some_ne_none _) ⊗ₘ
          wordOutC pd Rd (ofList (someL τ) (z :: rest)) (Palette.codeFree_ofList τ (z :: rest))) ≫
            ((cutReadingB pd Rd).e _ _).inv :=
      wordOutC_tensor pd Rd _ _ _ _
    rw [ho]
    exact range_cons_gen _ _ _ _ _ _ (wordOutC_wordLast τ (z :: rest) (List.cons_ne_nil _ _))

/-- **A family at the cut acting at the last letter passes the inclusion of the range of a word of one letter.** -/
theorem wordInclC_wordLast_one {n : ℕ} (τ : Fin n → CompiledLetter Lf.period) (x : Fin n) :
    wordInclC pd Rd (ofList (someL τ) [x]) (Palette.codeFree_ofList τ [x]) ≫
        wordLast Rd (cutLiftH pd Rd Hc) (ofList (someL τ) [x]) =
      wordLast (cutReadingB pd Rd) Hc (ofList (someL τ) [x]) ≫
        wordInclC pd Rd (ofList (someL τ) [x]) (Palette.codeFree_ofList τ [x]) := by
  have hi : wordInclC pd Rd (ofList (someL τ) [x]) (Palette.codeFree_ofList τ [x]) =
      ((cutReadingB pd Rd).e _ _).hom ≫ (wordInclC pd Rd (.letter (some (τ x))) (Option.some_ne_none _) ⊗ₘ
        wordInclC pd Rd .empty trivial) ≫ (Rd.e _ _).inv :=
    wordInclC_tensor pd Rd _ _ _ _
  rw [hi]
  exact range_base_gen _ _ _ _ _ _ (cutIncl_liftH pd Rd Hc (τ x))

/-- **A family at the cut acting at the last letter passes the block read between the ranges of its words.** -/
theorem cutBlock_core {n : ℕ} (τ : Fin n → CompiledLetter Lf.period) (b : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (w₁ w₂ : List (Fin n)) (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hk : k = .block b) (hpar : RoleParity k) (x₀ : Fin n) (hw₁ : w₁ = [x₀]) (hw₂ : w₂ ≠ [])
    (hIn : ofList (someL τ) w₁ = roleWord k.input) (hOut : ofList (someL τ) w₂ = roleWord (k.output (PW))) :
    (wordInclC pd Rd (ofList (someL τ) w₁) (Palette.codeFree_ofList τ w₁) ≫ eqToHom (congrArg Rd.w hIn) ≫
        Rd.G (stateGenH (PD) (PW) (statePaletteGen (PD) (PW) (PalGen.role k hpar))) ≫
          eqToHom (congrArg Rd.w hOut).symm ≫ wordOutC pd Rd (ofList (someL τ) w₂) (Palette.codeFree_ofList τ w₂)) ≫
        wordLast (cutReadingB pd Rd) Hc (ofList (someL τ) w₂) =
      wordLast (cutReadingB pd Rd) Hc (ofList (someL τ) w₁) ≫
        (wordInclC pd Rd (ofList (someL τ) w₁) (Palette.codeFree_ofList τ w₁) ≫ eqToHom (congrArg Rd.w hIn) ≫
          Rd.G (stateGenH (PD) (PW) (statePaletteGen (PD) (PW) (PalGen.role k hpar))) ≫
            eqToHom (congrArg Rd.w hOut).symm ≫
              wordOutC pd Rd (ofList (someL τ) w₂) (Palette.codeFree_ofList τ w₂)) := by
  subst hk hw₁
  exact chain_pass_gen _ _ _ _ _ _ _ _ _ _ _ (wordInclC_wordLast_one pd Rd Hc τ x₀)
    (eqToHom_wordLast Rd (cutLiftH pd Rd Hc) hIn) (Palette.blockRead_wordLast (PD) (PW) Rd b hpar (cutLiftH pd Rd Hc))
    (eqToHom_wordLast Rd (cutLiftH pd Rd Hc) hOut.symm) (wordOutC_wordLast pd Rd Hc τ w₂ hw₂)

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- The input word of the block is the strand. -/
theorem lineSigIn_block (b : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) :
    cutSigIn T R (.block b) = [(physRoles T R).letter .even] := by
  rw [cutSigIn, (physRoles T R).input_eq]
  rfl

/-- The output word of the block is its lines and the strand. -/
theorem lineSigOut_block (b : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) :
    cutSigOut T R (.block b) =
      ((physRoles T R).words b).map (fun ℓ => (physRoles T R).letter (CompiledLetter.ofLine ℓ)) ++
        [(physRoles T R).letter .even] := by
  rw [cutSigOut, (physRoles T R).output_eq]
  show List.map _ (List.map CompiledLetter.ofLine _ ++ [CompiledLetter.even]) = _
  rw [List.map_append, List.map_map]
  rfl

/-- The output word of a block coupon is nonempty. -/
theorem lineSigOut_block_ne (b : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) : cutSigOut T R (.block b) ≠ [] := by
  rw [lineSigOut_block]
  simp

/-- The range inclusion followed by a cast. -/
theorem rangeIncl_eqToHom (X Y : Word (PLetter Lf.period)) (hX : Palette.codeFree X)
    (E : Rd.w ((Palette.stateZRealization (PD) (PW) pd.Z).realize X) = Rd.w Y) (hW : X = Y) :
    Rd.rangeIncl (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z) X ≫ eqToHom E =
      wordInclC pd Rd X hX ≫ eqToHom (congrArg Rd.w hW) :=
  (congrArg (_ ≫ ·) (eqToHom_trans _ _).symm).trans (Category.assoc _ _ _).symm

/-- A cast followed by the range outclusion. -/
theorem eqToHom_rangeOut (X Y : Word (PLetter Lf.period)) (hY : Palette.codeFree Y)
    (E : Rd.w X = Rd.w ((Palette.stateZRealization (PD) (PW) pd.Z).realize Y)) (hW : Y = X) :
    eqToHom E ≫ Rd.rangeOut (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z) Y =
      eqToHom (congrArg Rd.w hW).symm ≫ wordOutC pd Rd Y hY :=
  (congrArg (· ≫ _) (eqToHom_trans _ _).symm).trans (Category.assoc _ _ _)

/-- **The block at the cut reads as a multiple of the block of the reading** between the inclusion of the range of its
input word and the projection onto the range of its output word. -/
theorem cutReadingB_G_block (b : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.block b)))) :
    ∃ s : ℂ, (cutReadingB pd Rd).G ⟨gRZ T R pd.Z ((physRoles T R).coupon (.block b)) h, (gRZ_rRealB pd T R _ h).mem⟩ =
      s • (wordInclC pd Rd _ (Palette.codeFree_ofList (physLetterT T R) (cutSigIn T R (.block b))) ≫
        eqToHom (congrArg Rd.w (ofList_physσ_map Lf (physRoleOf T R ((physRoles T R).coupon (.block b))).input)) ≫
          Rd.G (stateGenH (PD) (PW) (statePaletteGen (PD) (PW) (PalGen.role _ h))) ≫
            eqToHom (congrArg Rd.w (ofList_physσ_map Lf ((physRoleOf T R ((physRoles T R).coupon (.block b))).output
              (PW)))).symm ≫
              wordOutC pd Rd _ (Palette.codeFree_ofList (physLetterT T R) (cutSigOut T R (.block b)))) := by
  obtain ⟨s, hs⟩ := cutReadingB_G_gRZ pd Rd T R _ h
  refine ⟨s, hs.trans (congrArg (s • ·) ?_)⟩
  exact conv_pass_gen _ _ _ _ (rangeIncl_eqToHom pd Rd (ofList (someL (physLetterT T R)) (cutSigIn T R (.block b)))
    _ (Palette.codeFree_ofList (physLetterT T R) _) _
    (ofList_physσ_map Lf (physRoleOf T R ((physRoles T R).coupon (.block b))).input)) _ _ _ _ _
    (eqToHom_rangeOut pd Rd _ (ofList (someL (physLetterT T R)) (cutSigOut T R (.block b)))
      (Palette.codeFree_ofList (physLetterT T R) _) _
      (ofList_physσ_map Lf ((physRoleOf T R ((physRoles T R).coupon (.block b))).output (PW))))

/-- **A family of morphisms of the letters at the cut acting at the last letter passes the coupon of a collected
block**: the block is the state of its lines beside the strand. -/
theorem cutBlock_wordLast (b : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.block b)))) :
    (cutReadingB pd Rd).G ⟨gRZ T R pd.Z ((physRoles T R).coupon (.block b)) h, (gRZ_rRealB pd T R _ h).mem⟩ ≫
        wordLast (cutReadingB pd Rd) Hc (ofList (someL (physLetterT T R)) (cutSigOut T R (.block b))) =
      wordLast (cutReadingB pd Rd) Hc (ofList (someL (physLetterT T R)) (cutSigIn T R (.block b))) ≫
        (cutReadingB pd Rd).G ⟨gRZ T R pd.Z ((physRoles T R).coupon (.block b)) h, (gRZ_rRealB pd T R _ h).mem⟩ := by
  obtain ⟨s, hs⟩ := cutReadingB_G_block pd Rd T R b h
  rw [hs]
  refine (Linear.smul_comp _ _ _ _ _ _).trans (Eq.trans ?_ (Linear.comp_smul _ _ _ _ _ _).symm)
  exact congrArg (s • ·) (cutBlock_core pd Rd Hc (physLetterT T R) b _ _ _ (physRoles_roleOf_coupon T R (.block b)) h
    _ (lineSigIn_block T R b) (lineSigOut_block_ne T R b)
    (ofList_physσ_map Lf (physRoleOf T R ((physRoles T R).coupon (.block b))).input)
    (ofList_physσ_map Lf ((physRoleOf T R ((physRoles T R).coupon (.block b))).output (PW))))

variable {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  {Blk : Type} {B : ℕ}

omit Hc in
/-- **The unit law of the block at the cut for any families of fibres of letter morphisms.** -/
theorem cutUnits_block_of (Hc : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B →
      ((cutReadingB pd Rd).w (.letter y) ⟶ (cutReadingB pd Rd).w (.letter y)))
    (b : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.block b)))) (i : Blk) (p q : Fin B) (a c : Lab) :
    cutShape T R (cutPlain pd Rd Pl) (fun y i p q a b => (cutReadingB pd Rd).fibreMor Pl (Hc y i p q) a b)
        (cutSigOut T R (.block b)) ((physRoles T R).words b).length i p q a c *
        cutRoleF T R (cutPlain pd Rd Pl) (.block b) h a c =
      cutRoleF T R (cutPlain pd Rd Pl) (.block b) h a c *
        cutShape T R (cutPlain pd Rd Pl) (fun y i p q a b => (cutReadingB pd Rd).fibreMor Pl (Hc y i p q) a b)
          (cutSigIn T R (.block b)) 0 i p q a c := by
  have hO := shapeAt_wordLast_eq (cutReadingB pd Rd) (fun y => Hc y i p q) Pl (cutPlain pd Rd Pl)
    (someL (physLetterT T R)) _ _ _ (lineSigOut_block T R b) _ (List.length_map _).symm a c
  have hI := shapeAt_wordLast_eq (cutReadingB pd Rd) (fun y => Hc y i p q) Pl (cutPlain pd Rd Pl)
    (someL (physLetterT T R)) _ [] _ (lineSigIn_block T R b) 0 rfl a c
  refine (congrArg (· * _) hO).trans (Eq.trans ?_ (congrArg (_ * ·) hI.symm))
  show (cutReadingB pd Rd).fibreMor Pl _ a c * (cutReadingB pd Rd).fibreMor Pl ((cutReadingB pd Rd).G ⟨_, _⟩) a c =
    (cutReadingB pd Rd).fibreMor Pl ((cutReadingB pd Rd).G ⟨_, _⟩) a c * (cutReadingB pd Rd).fibreMor Pl _ a c
  exact ((cutReadingB pd Rd).fibreMor_comp Pl _ _ a c).symm.trans ((congrArg
    (fun t => (cutReadingB pd Rd).fibreMor Pl t a c) (cutBlock_wordLast pd Rd (fun y => Hc y i p q) T R b h)).trans
    ((cutReadingB pd Rd).fibreMor_comp Pl _ _ a c))

/-- **The unit law of the block at the cut** (Lemma 17.19): the field `hmBlock` for the left and the right units of the
strand. The block is the state of its lines beside the strand, so no implementer is needed. -/
theorem cutUnits_block (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      Rd.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))) :
    UnitLawBlock T (cutPlain pd Rd Pl) (cutUnitL pd Rd Pl f) (cutUnitR pd Rd Pl f) :=
  fun R b h i p q a c => ⟨cutUnits_block_of pd Rd T R Pl (cutLetterUnitL pd Rd f) b h i p q a c,
    cutUnits_block_of pd Rd T R Pl (cutLetterUnitR pd Rd f) b h i p q a c⟩

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

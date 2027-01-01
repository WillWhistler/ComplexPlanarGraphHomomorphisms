module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutActX
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutLineFields
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLawsG
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPassRead
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutSwapRead

/-!
# The module laws of the line roles at the cut

See Lemmas 17.8 and 17.19.

The weights of a line are maps of right modules at every reading (`evenField_rmod_read`, `oddField_rmod_read`, the
right action on the odd letter being the adjoint split, `rightReadX_eq`). At the cut a weight reads as a multiple of
its reading conjugated in the ranges of its letters (`cutReadingB_G_evenField`, `cutReadingB_G_oddField`), so it is a
map of right modules there for the product of the strand on `A` and the adjoint split on the odd letter
(`cut_evenField_tail`, `cut_oddField_tail`).

The exchange of the strand past a line at the cut is the generated exchange of the coupons of the cup of the odd
letter and of the exchanges of the line past the odd letter and its dual (`strandSwap`); it reads as the exchange of the
reading in the ranges (`G_strandSwap`). On the letters of lines it is the exchange of the strand at the cut (`qPass`,
`qPass_line`). With the module laws of the weights and of the line exchange at the reading, read in the ranges
(`cut_evenField_pass_at`, `cut_oddField_pass_at`, `cut_exch_pass_at`, `cut_exch_out_at`), the weights carry the left
action after the exchange past their line to the left action on their output (`cut_evenField_passHead`,
`cut_oddField_passHead`), and the line exchange carries the left and the right action of its odd input to those of
its odd output after the exchange
(`cut_exch_passHead`, `cut_exch_passOut`).
-/

@[expose] public section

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

/-- The right action of the strand on an odd strand through the split is the adjoint of the split. -/
theorem rightReadX_eq (o : Bool) : rightReadX R o = d.adjoint (splitReadX P words R o) := by
  have he : d.adjoint (R.e (.letter (some (CompiledLetter.odd o))) (.letter (some CompiledLetter.even))).hom =
      (R.e _ _).inv := by
    rw [R.e_unitary]
  simp only [rightReadX, splitReadX, rd, d.adjoint_comp, he]

/-- **The even weight is a map of right modules at a reading**, for the product of the strand. -/
theorem evenField_rmod_read (r : Fin L.period)
    (hk : RoleParity (CompiledRole.evenField r : CompiledRole L.period W)) :
    (_ ◁ mulReadA P words R) ≫ evenFieldRead R r hk =
      (α_ _ _ _).inv ≫ (evenFieldRead R r hk ▷ _) ≫ mulReadA P words R := by
  have h := diag_eq_of_read' P words R (evenField_rightModule P words r hk)
  have he : ∀ X Y : Word (PLetter L.period), d.adjoint (R.e X Y).inv = (R.e X Y).hom := fun X Y => by
    rw [← R.e_unitary, d.adjoint_adjoint]
  simp only [GeneratedReading.diag, d.adjoint_comp, he, R.e_unitary, d.adjoint_whiskerRight,
    d.adjoint_whiskerLeft, d.adjoint_associator, Category.assoc, Iso.inv_hom_id_assoc, tensorHom_id,
    id_tensorHom] at h
  have h' := (cancel_epi _).mp h
  simp only [mulReadA, stateMulA_eq, evenFieldRead, rd, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  rw [h']
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- **The odd weight is a map of right modules at a reading**, into the right action through the split. -/
theorem oddField_rmod_read (r : Fin L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddField r o : CompiledRole L.period W)) :
    (_ ◁ mulReadA P words R) ≫ oddFieldRead R r o hk =
      (α_ _ _ _).inv ≫ (oddFieldRead R r o hk ▷ _) ≫ rightReadX R o := by
  have h := diag_eq_of_read' P words R (oddField_rightModule P words r o hk)
  have he : ∀ X Y : Word (PLetter L.period), d.adjoint (R.e X Y).inv = (R.e X Y).hom := fun X Y => by
    rw [← R.e_unitary, d.adjoint_adjoint]
  simp only [GeneratedReading.diag, d.adjoint_comp, he, R.e_unitary, d.adjoint_whiskerRight,
    d.adjoint_whiskerLeft, d.adjoint_associator, Category.assoc, Iso.inv_hom_id_assoc, tensorHom_id,
    id_tensorHom] at h
  have h' := (cancel_epi _).mp h
  simp only [mulReadA, stateMulA_eq, oddFieldRead, rightReadX, rd, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [h']
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

end SymPlGH.Evaluation.Ordinary.Palette

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette splitReadX mulReadA)
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

namespace Ribbon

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

/-- **The even weight at the cut is a map of right modules**, at letters equal to the line and `A`. -/
theorem cut_evenField_tail_at (r : Fin Lf.period)
    (hk : RoleParity (CompiledRole.evenField r :
      CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)))
    (cL : CompiledLetter Lf.period) (hL : cL = .line r false) (cA : CompiledLetter Lf.period) (hA : cA = .even) :
    (α_ _ _ _).hom ≫ (_ ◁ mulCutAt pd Rd cA hA) ≫
        conjAt21 pd Rd cL _ hL cA _ hA cA _ hA (Palette.evenFieldRead Rd r hk) =
      (conjAt21 pd Rd cL _ hL cA _ hA cA _ hA (Palette.evenFieldRead Rd r hk) ▷ _) ≫ mulCutAt pd Rd cA hA := by
  subst hL hA
  have h := Palette.evenField_rmod_read Rd r hk
  refine conj_tail21 (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutIncl pd Rd .even) (cutOut pd Rd .even)
    (cutIncl pd Rd _) (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutOut_incl' _) (cutIncl_out pd Rd .even)
    (cutOut_incl' _) (cutOut_incl' _) _ _ _ ?_
  rw [h, Iso.hom_inv_id_assoc]

/-- **The odd weight at the cut is a map of right modules**, at letters equal to the line, `A` and the odd letter,
into the adjoint split. -/
theorem cut_oddField_tail_at (r : Fin Lf.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddField r o :
      CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)))
    (cL : CompiledLetter Lf.period) (hL : cL = .line r (!o)) (cA : CompiledLetter Lf.period) (hA : cA = .even)
    (cX : CompiledLetter Lf.period) (hX : cX = .odd o) :
    (α_ _ _ _).hom ≫ (_ ◁ mulCutAt pd Rd cA hA) ≫
        conjAt21 pd Rd cL _ hL cA _ hA cX _ hX (Palette.oddFieldRead Rd r o hk) =
      (conjAt21 pd Rd cL _ hL cA _ hA cX _ hX (Palette.oddFieldRead Rd r o hk) ▷ _) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o)) := by
  subst hL hA hX
  have h := Palette.oddField_rmod_read Rd r o hk
  rw [Palette.rightReadX_eq] at h
  rw [adjoint_conj12]
  refine conj_tail21 (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutIncl pd Rd _) (cutOut pd Rd _)
    (cutIncl pd Rd _) (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutOut_incl' _) (cutIncl_out pd Rd .even)
    (cutOut_incl' _) (cutOut_incl' _) _ _ _ ?_
  rw [h, Iso.hom_inv_id_assoc]

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
  (actR : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.letter y))

include Rd in
/-- **The even weight at the cut is a map of right modules** (Lemma 17.8), when the right action of the
strand on `A` is its product. -/
theorem cut_evenField_tail (hRA : actR (cutL .even) = mulF pd) (r : Fin Lf.period)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.evenField r)))) :
    QTailNat T actR R (.evenField r) h := by
  obtain ⟨s, hk', hG⟩ := cutReadingB_G_evenField pd Rd T R r h
  have hGA : (cutReadingB pd Rd).G (actR (cutL .even)) = ((cutReadingB pd Rd).e _ _).hom ≫ mulCut pd Rd := by
    rw [hRA]; exact G_mulF pd Rd T R
  refine tail_nat21 (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ _ _ (lineSigIn_evenField T R r)
    (lineSigOut_evenField T R r) (cutCoupon (pd := pd) T R (.evenField r) h)
    (fun y => actR (someL (physLetterT T R) y)) _ (mulCut pd Rd)
    (s • conjAt21 pd Rd (physLetterT T R ((physRoles T R).letter (.line r false))) _ (cutL_eq (.line r false))
      (physLetterT T R ((physRoles T R).letter .even)) _ (cutL_eq .even)
      (physLetterT T R ((physRoles T R).letter .even)) _ (cutL_eq .even) (Palette.evenFieldRead Rd r hk'))
    hGA hGA ?_ ?_
  · refine hG.trans ?_
    simp only [Linear.smul_comp, Linear.comp_smul]
  · rw [Linear.comp_smul, Linear.comp_smul]
    erw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
    exact congrArg (s • ·) (cut_evenField_tail_at pd Rd r hk' _ (cutL_eq (.line r false)) _ (cutL_eq .even))

include Rd in
/-- **The odd weight at the cut is a map of right modules** (Lemma 17.8), when the right action of the
strand on `A` is its product and on the odd letter the adjoint split. -/
theorem cut_oddField_tail (hRA : actR (cutL .even) = mulF pd) (hRX : ∀ o, actR (cutL (.odd o)) = actRX pd o)
    (r : Fin Lf.period) (o : Bool) (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.oddField r o)))) :
    QTailNat T actR R (.oddField r o) h := by
  obtain ⟨s, hk', hG⟩ := cutReadingB_G_oddField pd Rd T R r o h
  have hGA : (cutReadingB pd Rd).G (actR (cutL .even)) = ((cutReadingB pd Rd).e _ _).hom ≫ mulCut pd Rd := by
    rw [hRA]; exact G_mulF pd Rd T R
  have hGX : (cutReadingB pd Rd).G (actR (cutL (.odd o))) = ((cutReadingB pd Rd).e _ _).hom ≫
      (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd _ _ (cutL_eq (.odd o)) _ _ (cutL_eq (.odd o)) _ _
        (cutL_eq .even) (splitReadX _ _ Rd o)) := by
    rw [hRX]; exact G_actRX pd Rd T R o
  refine tail_nat21 (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ _ _ (lineSigIn_oddField T R r o)
    (lineSigOut_oddField T R r o) (cutCoupon (pd := pd) T R (.oddField r o) h)
    (fun y => actR (someL (physLetterT T R) y)) _ (mulCut pd Rd)
    (s • conjAt21 pd Rd (physLetterT T R ((physRoles T R).letter (.line r (!o)))) _ (cutL_eq (.line r (!o)))
      (physLetterT T R ((physRoles T R).letter .even)) _ (cutL_eq .even)
      (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) (Palette.oddFieldRead Rd r o hk'))
    hGX hGA ?_ ?_
  · refine hG.trans ?_
    simp only [Linear.smul_comp, Linear.comp_smul]
  · rw [Linear.comp_smul, Linear.comp_smul]
    erw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
    exact congrArg (s • ·) (cut_oddField_tail_at pd Rd r o hk' _ (cutL_eq (.line r (!o))) _ (cutL_eq .even) _
      (cutL_eq (.odd o)))

section Exchange

/-- The parity of the exchange of a line past an odd letter. -/
theorem exch_parity (ℓ : LineLetter Lf.period) (o : Bool) : RoleParity (cutRole Lf hdiag scale frt hr₀ hrh₀ hW₀
    (qIdx Lf hdiag scale frt hr₀ hrh₀ hW₀ (.exch ℓ o))) := by
  rw [cutRole_qIdx]; trivial

/-- **The exchange of the strand past a line at the cut** (Lemma 17.19): the cup of the strand into the odd letter
and its dual, the exchanges of the line past both and the adjoint cup, from the coupons independent of the record
field. -/
def strandSwap (ℓ : LineLetter Lf.period) :
    (cutPalB pd).homSpan (.tensor (.letter (cutL (.line ℓ.1 ℓ.2))) (.letter (cutL .even)))
      (.tensor (.letter (cutL .even)) (.letter (cutL (.line ℓ.1 ℓ.2)))) :=
  genSwap cutLt _ _ _ _ _ _ (compiledLetterIdx Lf.period (.line ℓ.1 ℓ.2)) (compiledLetterIdx Lf.period .even)
    (compiledLetterIdx Lf.period (.odd false)) (compiledLetterIdx Lf.period (.odd true)) (qIdx_input (.cup false))
    (qIdx_output (.cup false)) (qIdx_input (.exch ℓ false)) (qIdx_output (.exch ℓ false))
    (qIdx_input (.exch ℓ true)) (qIdx_output (.exch ℓ true)) (qCoupon pd (.cup false) (cup_parity false))
    (qCoupon pd (.exch ℓ false) (exch_parity ℓ false)) (qCoupon pd (.exch ℓ true) (exch_parity ℓ true))

include T R in
/-- **The exchange of the strand past a line at the cut reads as the exchange of the reading** conjugated in the
ranges of its letters. -/
theorem G_strandSwap (ℓ : LineLetter Lf.period) :
    (cutReadingB pd Rd).G (strandSwap pd ℓ) = ((cutReadingB pd Rd).e _ _).hom ≫
      conjAt22 pd Rd _ _ (cutL_eq (.line ℓ.1 ℓ.2)) _ _ (cutL_eq .even) _ _ (cutL_eq .even) _ _
        (cutL_eq (.line ℓ.1 ℓ.2)) (Palette.swapRead Rd ℓ false) ≫ ((cutReadingB pd Rd).e _ _).inv :=
  cutReadingB_G_genSwap_of pd Rd (compiledLetterIdx Lf.period).symm ℓ false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (cutL_eq _) (cutL_eq _) (cutL_eq _) (cutL_eq _) _ _ _
    ((congrArg (cutReadingB pd Rd).G (Subtype.ext (cutCoupon_val pd T R (.cup false) (cup_parity false)).symm)).trans
      (cutReadingB_G_cup_words pd Rd T R false (cup_parity false) (cutSigIn_cup T R false) (cutSigOut_cup T R false)))
    ((congrArg (cutReadingB pd Rd).G
      (Subtype.ext (cutCoupon_val pd T R (.exch ℓ false) (exch_parity ℓ false)).symm)).trans
      (cutReadingB_G_exch_words pd Rd T R ℓ false (exch_parity ℓ false) (lineSigIn_exch T R ℓ false)
        (lineSigOut_exch T R ℓ false)))
    ((congrArg (cutReadingB pd Rd).G
      (Subtype.ext (cutCoupon_val pd T R (.exch ℓ true) (exch_parity ℓ true)).symm)).trans
      (cutReadingB_G_exch_words pd Rd T R ℓ true (exch_parity ℓ true) (lineSigIn_exch T R ℓ true)
        (lineSigOut_exch T R ℓ true)))

open Classical in
/-- **The exchange of the strand past a letter at the cut**: the exchange past a line on the letters of lines, zero on
the other letters. -/
def qPass (y : PLetter Lf.period) :
    (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.tensor (.letter qStrandL) (.letter y)) :=
  if h : ∃ ℓ : LineLetter Lf.period, cutL (.line ℓ.1 ℓ.2) = y then
    (congrArg (fun y => (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL))
      (.tensor (.letter qStrandL) (.letter y))) h.choose_spec).mp (strandSwap pd h.choose)
  else 0

/-- Line letters with the same cut letter are equal. -/
theorem cutL_line_inj {ℓ ℓ' : LineLetter Lf.period} (h : cutL (.line ℓ'.1 ℓ'.2) = cutL (.line ℓ.1 ℓ.2)) :
    ℓ' = ℓ := by
  have h1 := Option.some.inj h
  rw [cutL_eq, cutL_eq] at h1
  obtain ⟨r, d⟩ := ℓ
  obtain ⟨r', d'⟩ := ℓ'
  simp only [CompiledLetter.line.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  rfl

/-- The exchange of the strand at the letter of a line is the exchange past the line. -/
theorem qPass_line (ℓ : LineLetter Lf.period) : qPass pd (cutL (.line ℓ.1 ℓ.2)) = strandSwap pd ℓ := by
  have key : ∀ (ℓ' : LineLetter Lf.period) (e : cutL (.line ℓ'.1 ℓ'.2) = cutL (.line ℓ.1 ℓ.2)),
      (congrArg (fun y => (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL))
        (.tensor (.letter qStrandL) (.letter y))) e).mp (strandSwap pd ℓ') = strandSwap pd ℓ := by
    intro ℓ' e
    obtain rfl := cutL_line_inj e
    rfl
  unfold qPass
  split_ifs with h
  · exact key _ h.choose_spec
  · exact absurd ⟨ℓ, rfl⟩ h

end Exchange

section PassLaws

/-- **The module law of the even weight at the cut**, at letters equal to the line and `A`. -/
theorem cut_evenField_pass_at (r : Fin Lf.period)
    (hk : RoleParity (CompiledRole.evenField r :
      CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)))
    (cL : CompiledLetter Lf.period) (hL : cL = .line r false) (cA : CompiledLetter Lf.period) (hA : cA = .even) :
    (_ ◁ mulCutAt pd Rd cA hA) ≫ conjAt21 pd Rd cL _ hL cA _ hA cA _ hA (Palette.evenFieldRead Rd r hk) =
      (α_ _ _ _).inv ≫ (conjAt22 pd Rd cL _ hL cA _ hA cA _ hA cL _ hL (Palette.swapRead Rd (r, false) false) ▷ _) ≫
        (α_ _ _ _).hom ≫ (_ ◁ conjAt21 pd Rd cL _ hL cA _ hA cA _ hA (Palette.evenFieldRead Rd r hk)) ≫
          mulCutAt pd Rd cA hA := by
  subst hL hA
  exact conj_pass21 (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutIncl pd Rd .even) (cutOut pd Rd .even)
    (cutIncl pd Rd _) (cutOut pd Rd _) (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutOut_incl' _)
    (cutOut_incl' _) (cutOut_incl' _) (cutOut_incl' _) (cutIncl_out pd Rd _) _ _ _ _
    (Palette.evenField_lineSwap_read Rd r hk false)

/-- **The module law of the odd weight at the cut**, at letters equal to the line, `A` and the odd letter. -/
theorem cut_oddField_pass_at (r : Fin Lf.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddField r o :
      CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)))
    (cL : CompiledLetter Lf.period) (hL : cL = .line r (!o)) (cA : CompiledLetter Lf.period) (hA : cA = .even)
    (cX : CompiledLetter Lf.period) (hX : cX = .odd o) :
    (_ ◁ mulCutAt pd Rd cA hA) ≫ conjAt21 pd Rd cL _ hL cA _ hA cX _ hX (Palette.oddFieldRead Rd r o hk) =
      (α_ _ _ _).inv ≫ (conjAt22 pd Rd cL _ hL cA _ hA cA _ hA cL _ hL (Palette.swapRead Rd (r, !o) false) ▷ _) ≫
        (α_ _ _ _).hom ≫ (_ ◁ conjAt21 pd Rd cL _ hL cA _ hA cX _ hX (Palette.oddFieldRead Rd r o hk)) ≫
          conjAt21 pd Rd cA _ hA cX _ hX cX _ hX (Palette.leftReadX _ _ Rd o) := by
  subst hL hA hX
  exact conj_pass21 (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutIncl pd Rd _) (cutOut pd Rd _)
    (cutIncl pd Rd _) (cutOut pd Rd _) (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutOut_incl' _)
    (cutOut_incl' _) (cutOut_incl' _) (cutOut_incl' _) (cutIncl_out pd Rd _) _ _ _ _
    (Palette.oddField_lineSwap_read Rd r o hk false)

/-- **The module law of the line exchange at the cut**, left factor, at letters equal to the line and the odd
letter. -/
theorem cut_exch_pass_at (ℓ : LineLetter Lf.period) (o : Bool) (cL : CompiledLetter Lf.period)
    (hL : cL = .line ℓ.1 ℓ.2) (cA : CompiledLetter Lf.period) (hA : cA = .even) (cX : CompiledLetter Lf.period)
    (hX : cX = .odd o) :
    (_ ◁ conjAt21 pd Rd cA _ hA cX _ hX cX _ hX (Palette.leftReadX _ _ Rd o)) ≫
        conjAt22 pd Rd cL _ hL cX _ hX cX _ hX cL _ hL (Palette.exchRead Rd ℓ o) =
      (α_ _ _ _).inv ≫ (conjAt22 pd Rd cL _ hL cA _ hA cA _ hA cL _ hL (Palette.swapRead Rd ℓ false) ▷ _) ≫
        (α_ _ _ _).hom ≫ (_ ◁ conjAt22 pd Rd cL _ hL cX _ hX cX _ hX cL _ hL (Palette.exchRead Rd ℓ o)) ≫
          (α_ _ _ _).inv ≫ (conjAt21 pd Rd cA _ hA cX _ hX cX _ hX (Palette.leftReadX _ _ Rd o) ▷ _) := by
  subst hL hA hX
  exact conj_pass22 (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutIncl pd Rd _) (cutOut pd Rd _)
    (cutIncl pd Rd _) (cutOut pd Rd _) (cutIncl pd Rd _) (cutOut pd Rd _) (cutIncl pd Rd _) (cutOut pd Rd _)
    (cutOut_incl' _) (cutIncl_out pd Rd _) (cutOut_incl' _) (cutOut_incl' _) (cutIncl_out pd Rd _)
    (cutOut_incl' _) (cutOut_incl' _) (cutIncl_out pd Rd _) _ _ _ _ (Palette.exch_leftAct_read Rd ℓ o false)

/-- **The module law of the line exchange at the cut**, right factor, at letters equal to the line and the odd
letter. -/
theorem cut_exch_out_at (ℓ : LineLetter Lf.period) (o : Bool) (cL : CompiledLetter Lf.period)
    (hL : cL = .line ℓ.1 ℓ.2) (cA : CompiledLetter Lf.period) (hA : cA = .even) (cX : CompiledLetter Lf.period)
    (hX : cX = .odd o) :
    (_ ◁ (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o))) ≫
        conjAt22 pd Rd cL _ hL cX _ hX cX _ hX cL _ hL (Palette.exchRead Rd ℓ o) =
      (α_ _ _ _).inv ≫ (conjAt22 pd Rd cL _ hL cX _ hX cX _ hX cL _ hL (Palette.exchRead Rd ℓ o) ▷ _) ≫
        (α_ _ _ _).hom ≫ (_ ◁ conjAt22 pd Rd cL _ hL cA _ hA cA _ hA cL _ hL (Palette.swapRead Rd ℓ false)) ≫
          (α_ _ _ _).inv ≫ ((DaggerKaroubi.monoidalDagger d).adjoint
            (conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o)) ▷ _) := by
  subst hL hA hX
  have h := Palette.exch_rightAct_read Rd ℓ o false
  rw [Palette.rightReadX_eq] at h
  rw [adjoint_conj12]
  exact conj_out22 (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutIncl pd Rd _) (cutIncl pd Rd _) (cutOut pd Rd _)
    (cutIncl pd Rd _) (cutOut pd Rd _) (cutIncl pd Rd _) (cutOut pd Rd _) (cutOut_incl' _) (cutIncl_out pd Rd _)
    (cutOut_incl' _) (cutOut_incl' _) (cutIncl_out pd Rd _) (cutOut_incl' _) (cutIncl_out pd Rd _) _ _ _ _ h

end PassLaws

section PassProducers

variable (actL : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter qStrandL) (.letter y)) (.letter y))

include Rd in
/-- **The even weight at the cut carries the left action, after the exchange of the strand past its line, to the left
action on its output** Lemma 17.8, when the left action of the strand on `A` is its product. -/
theorem cut_evenField_passHead (hLA : actL (cutL .even) = mulF pd) (r : Fin Lf.period)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.evenField r)))) :
    QPassHead T actL (qPass pd) R (.evenField r) h := by
  obtain ⟨s, hk', hG⟩ := cutReadingB_G_evenField pd Rd T R r h
  have hGA : (cutReadingB pd Rd).G (actL (cutL .even)) = ((cutReadingB pd Rd).e _ _).hom ≫ mulCut pd Rd := by
    rw [hLA]; exact G_mulF pd Rd T R
  refine passHead21 (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ _ _ (lineSigIn_evenField T R r)
    (lineSigOut_evenField T R r) (cutCoupon (pd := pd) T R (.evenField r) h)
    (fun y => actL (someL (physLetterT T R) y)) (fun y => qPass pd (someL (physLetterT T R) y)) (mulCut pd Rd)
    (mulCut pd Rd) _
    (s • conjAt21 pd Rd (physLetterT T R ((physRoles T R).letter (.line r false))) _ (cutL_eq (.line r false))
      (physLetterT T R ((physRoles T R).letter .even)) _ (cutL_eq .even)
      (physLetterT T R ((physRoles T R).letter .even)) _ (cutL_eq .even) (Palette.evenFieldRead Rd r hk'))
    hGA hGA ((congrArg (cutReadingB pd Rd).G (qPass_line pd (r, false))).trans (G_strandSwap pd Rd T R (r, false)))
    ?_ ?_
  · refine hG.trans ?_
    simp only [Linear.smul_comp, Linear.comp_smul]
  · rw [Linear.comp_smul]
    erw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
    rw [Linear.comp_smul, Linear.comp_smul, Linear.comp_smul]
    exact congrArg (s • ·) (cut_evenField_pass_at pd Rd r hk' _ (cutL_eq (.line r false)) _ (cutL_eq .even))

include Rd in
/-- **The odd weight at the cut carries the left action, after the exchange of the strand past its line, to the left
action of the strand on its odd output** Lemma 17.8. -/
theorem cut_oddField_passHead (hLA : actL (cutL .even) = mulF pd) (hLX : ∀ o, actL (cutL (.odd o)) = actLX pd o)
    (r : Fin Lf.period) (o : Bool) (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.oddField r o)))) :
    QPassHead T actL (qPass pd) R (.oddField r o) h := by
  obtain ⟨s, hk', hG⟩ := cutReadingB_G_oddField pd Rd T R r o h
  have hGA : (cutReadingB pd Rd).G (actL (cutL .even)) = ((cutReadingB pd Rd).e _ _).hom ≫ mulCut pd Rd := by
    rw [hLA]; exact G_mulF pd Rd T R
  have hGX : (cutReadingB pd Rd).G (actL (cutL (.odd o))) = ((cutReadingB pd Rd).e _ _).hom ≫
      conjAt21 pd Rd _ _ (cutL_eq .even) _ _ (cutL_eq (.odd o)) _ _ (cutL_eq (.odd o))
        (Palette.leftReadX _ _ Rd o) := by
    rw [hLX]; exact G_actLX pd Rd T R o
  refine passHead21 (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ _ _ (lineSigIn_oddField T R r o)
    (lineSigOut_oddField T R r o) (cutCoupon (pd := pd) T R (.oddField r o) h)
    (fun y => actL (someL (physLetterT T R) y)) (fun y => qPass pd (someL (physLetterT T R) y)) _
    (mulCut pd Rd) _
    (s • conjAt21 pd Rd (physLetterT T R ((physRoles T R).letter (.line r (!o)))) _ (cutL_eq (.line r (!o)))
      (physLetterT T R ((physRoles T R).letter .even)) _ (cutL_eq .even)
      (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) (Palette.oddFieldRead Rd r o hk'))
    hGX hGA ((congrArg (cutReadingB pd Rd).G (qPass_line pd (r, !o))).trans (G_strandSwap pd Rd T R (r, !o)))
    ?_ ?_
  · refine hG.trans ?_
    simp only [Linear.smul_comp, Linear.comp_smul]
  · rw [Linear.comp_smul]
    erw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
    rw [Linear.comp_smul, Linear.comp_smul, Linear.comp_smul]
    exact congrArg (s • ·) (cut_oddField_pass_at pd Rd r o hk' _ (cutL_eq (.line r (!o))) _ (cutL_eq .even) _
      (cutL_eq (.odd o)))

include Rd in
/-- **The line exchange at the cut carries the left action of its odd input, after the exchange of the strand past
its line, to the left action on its odd output** (Lemma 17.8). -/
theorem cut_exch_passHead (hLX : ∀ o, actL (cutL (.odd o)) = actLX pd o) (ℓ : LineLetter Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.exch ℓ o)))) :
    QPassHead T actL (qPass pd) R (.exch ℓ o) h := by
  have hGX : (cutReadingB pd Rd).G (actL (cutL (.odd o))) = ((cutReadingB pd Rd).e _ _).hom ≫
      conjAt21 pd Rd _ _ (cutL_eq .even) _ _ (cutL_eq (.odd o)) _ _ (cutL_eq (.odd o))
        (Palette.leftReadX _ _ Rd o) := by
    rw [hLX]; exact G_actLX pd Rd T R o
  exact passHead22 (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ _ _ _ (lineSigIn_exch T R ℓ o)
    (lineSigOut_exch T R ℓ o) (cutCoupon (pd := pd) T R (.exch ℓ o) h)
    (fun y => actL (someL (physLetterT T R) y)) (fun y => qPass pd (someL (physLetterT T R) y)) _ _ _ _
    hGX hGX ((congrArg (cutReadingB pd Rd).G (qPass_line pd ℓ)).trans (G_strandSwap pd Rd T R ℓ))
    (cutReadingB_G_exch_words pd Rd T R ℓ o h (lineSigIn_exch T R ℓ o) (lineSigOut_exch T R ℓ o))
    (cut_exch_pass_at pd Rd ℓ o _ (cutL_eq (.line ℓ.1 ℓ.2)) _ (cutL_eq .even) _ (cutL_eq (.odd o)))

include Rd in
/-- **The line exchange at the cut carries the right action of its odd input to the right action of its odd output
after the exchange of the strand past its line** (Lemma 17.8). -/
theorem cut_exch_passOut (hRX : ∀ o, actR (cutL (.odd o)) = actRX pd o) (ℓ : LineLetter Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.exch ℓ o)))) :
    QPassOut T actR (qPass pd) R (.exch ℓ o) h := by
  have hGX : (cutReadingB pd Rd).G (actR (cutL (.odd o))) = ((cutReadingB pd Rd).e _ _).hom ≫
      (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd _ _ (cutL_eq (.odd o)) _ _ (cutL_eq (.odd o)) _ _
        (cutL_eq .even) (splitReadX _ _ Rd o)) := by
    rw [hRX]; exact G_actRX pd Rd T R o
  exact passOut22 (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ _ _ _ (lineSigIn_exch T R ℓ o)
    (lineSigOut_exch T R ℓ o) (cutCoupon (pd := pd) T R (.exch ℓ o) h)
    (fun y => actR (someL (physLetterT T R) y)) (fun y => qPass pd (someL (physLetterT T R) y)) _ _ _ _
    hGX hGX ((congrArg (cutReadingB pd Rd).G (qPass_line pd ℓ)).trans (G_strandSwap pd Rd T R ℓ))
    (cutReadingB_G_exch_words pd Rd T R ℓ o h (lineSigIn_exch T R ℓ o) (lineSigOut_exch T R ℓ o))
    (cut_exch_out_at pd Rd ℓ o _ (cutL_eq (.line ℓ.1 ℓ.2)) _ (cutL_eq .even) _ (cutL_eq (.odd o)))

end PassProducers

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

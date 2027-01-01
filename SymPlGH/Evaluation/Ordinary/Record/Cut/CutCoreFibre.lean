module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutReadProjRoles
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutMatrixUnits
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZTagsX
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZTagsA

/-!
# The fibre of the records assembly at the cut and its code fibre

Theorem 17.23 (the identity of a range is `p_T`; the reciprocal factor is kept if a different normalization
is used), Lemmas 17.15, 17.16 and 17.29.

The records assembly reads its plain palette only through the fibre, so the plain palette at the cut is the one
without line, neutral or even letters and without readers (`barePlain`, `cutPlain`) on the regular fibre of the
palette of the assembly read through the record palette at refined tags (`cutFibre`), and the code fibre is the code
fibre of the opened points there (`cutCodeFibre`, its components the fibres of the pinned readings,
`cutCodeFibre_comp`). A component at the cut is the component in the code fibre of the record palette at refined tags
over any plain palette (`cutCodeFibre_comp_record`), and so are the fibres of the maps (`cutFibre_map_record`), sums of
components (`cutCodeFibre_sum_of_record`) and scales (`cutCodeFibre_sq_of_record`). On a typed `X` or its dual the
components of the controlled projector sum to the fibre of the read projection (`cutRQ_sum_odd`) and are absorbed by it
(`cutRQ_projR_odd`). With the controlled projectors and read projections of the compiled letters the fields `hRQsum`,
`hRQP` and `hRQsq` follow from their values at the compiled letters (`cutRQ_sum_field`, `cutRQ_projR_field`,
`cutRQ_sq_field`), at the tags `Fin Dp` with `e` the identity.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word

/-- **The plain palette without line, neutral or even letters and without readers** on a regular fibre; the records
assembly reads a plain palette only through its fibre. -/
def barePlain {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFibre F J₀) :
    PlainPalette R (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => ∅) where
  lineDim _ h := h.elim
  gradeLabel _ _ h := h.elim
  neutralDiagonal _ h := h.elim
  leftAct _ h := h.elim
  rightAct _ h := h.elim
  neutralMul _ h := h.elim
  evenCommutant _ h := h.elim
  passage _ h := h.elim
  passageNatural _ h := h.elim
  passageFlip _ h := h.elim

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart recordZPalette recordZReading recordZReadProjX
  recordZReadProjX_real cutReadProj cutReadProj_real statePalette StateMatrixUnits lmulA rmulA leftActX splitActX
  pairOpenR pairCloseR stateZRealization stateZRealization_expands recordZ_rangeOut_incl recordZReading_G_readProjX)
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  {Dp : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)

/-- **The regular fibre of the palette of the assembly at the cut** over pointed labels Lemma 17.16. -/
abbrev cutFibre : RegularFibre (cutPalB pd) Lab := (cutReadingB pd R).regularFibre Pl

/-- **The plain palette of the assembly at the cut**, read only through its fibre. -/
abbrev cutPlain : PlainPalette (cutFibre pd R Pl) (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => ∅) :=
  barePlain (cutFibre pd R Pl)

/-- **The code fibre at the opened points** of the code letter at the cut Theorem 13.16. -/
def cutCodeFibre : CodeFibre (cutPlain pd R Pl).fibre Dp :=
  (cutReadingB pd R).openedCodeFibre Pl O (cutPlain pd R Pl)

/-- **The component of a map of the assembly at an opened point is the fibre of the pinned reading of the map in the
record palette at refined tags.** -/
theorem cutCodeFibre_comp {y : CompiledLetter Lf.period}
    (rd : (cutPalB pd).homSpan (.letter (some y)) (.tensor (.letter none) (.letter (some y)))) (a c : Lab)
    (t : Fin Dp) :
    codeCompOf (cutCodeFibre pd R Pl O) rd a c t =
      (cutReadingB pd R).fibreMor Pl ((cutReadingB pd R).pinned O rd t) a c :=
  GeneratedReading.codeCompOf_openedCodeFibre Pl (cutReadingB pd R) O (cutPlain pd R Pl) rd a c t

/-- **The components at the cut are those of the record palette at refined tags**: for a map of the palette of the
assembly, its component in the code fibre at the cut is its component in the code fibre of the record palette at
refined tags, over any plain palette there. -/
theorem cutCodeFibre_comp_record {y : CompiledLetter Lf.period}
    {line neutral evenSort : PLetter Lf.period → Prop}
    {reader : ∀ W : Word (PLetter Lf.period), Set (Mat (recordZPalette _ _ pd.Z).dim W W)}
    (PP : PlainPalette ((recordZReading pd.Z R).regularFibre Pl) line neutral evenSort reader)
    (M : Mat (recordZPalette _ _ pd.Z).dim (.letter (some y)) (.tensor (.letter none) (.letter (some y))))
    (hB : M ∈ (cutPalB pd).homSpan (.letter (some y)) (.tensor (.letter none) (.letter (some y))))
    (hZ : M ∈ (recordZPalette _ _ pd.Z).homSpan (.letter (some y)) (.tensor (.letter none) (.letter (some y))))
    (a c : Lab) (t : Fin Dp) :
    codeCompOf (cutCodeFibre pd R Pl O) ⟨M, hB⟩ a c t =
      codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl O PP) ⟨M, hZ⟩ a c t :=
  (cutCodeFibre_comp pd R Pl O ⟨M, hB⟩ a c t).trans
    (GeneratedReading.codeCompOf_openedCodeFibre Pl (recordZReading pd.Z R) O PP ⟨M, hZ⟩ a c t).symm

/-- **A scale of the components of a map in the record palette at refined tags is a scale of its components at the
cut.** -/
theorem cutCodeFibre_sq_of_record {y : CompiledLetter Lf.period}
    {line neutral evenSort : PLetter Lf.period → Prop}
    {reader : ∀ W : Word (PLetter Lf.period), Set (Mat (recordZPalette _ _ pd.Z).dim W W)}
    (PP : PlainPalette ((recordZReading pd.Z R).regularFibre Pl) line neutral evenSort reader)
    (M : Mat (recordZPalette _ _ pd.Z).dim (.letter (some y)) (.tensor (.letter none) (.letter (some y))))
    (hB : M ∈ (cutPalB pd).homSpan (.letter (some y)) (.tensor (.letter none) (.letter (some y))))
    (hZ : M ∈ (recordZPalette _ _ pd.Z).homSpan (.letter (some y)) (.tensor (.letter none) (.letter (some y))))
    (s : ℂ) (h : ∀ t (a c : Lab), codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl O PP) ⟨M, hZ⟩ a c t *
      codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl O PP) ⟨M, hZ⟩ a c t =
        s • codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl O PP) ⟨M, hZ⟩ a c t)
    (t : Fin Dp) (a c : Lab) :
    codeCompOf (cutCodeFibre pd R Pl O) ⟨M, hB⟩ a c t * codeCompOf (cutCodeFibre pd R Pl O) ⟨M, hB⟩ a c t =
      s • codeCompOf (cutCodeFibre pd R Pl O) ⟨M, hB⟩ a c t := by
  have e := cutCodeFibre_comp_record pd R Pl O PP M hB hZ a c t
  rw [e]
  exact h t a c

/-- **A sum of the components of a map in the record palette at refined tags is the sum of its components at the
cut.** -/
theorem cutCodeFibre_sum_of_record {y : CompiledLetter Lf.period}
    {line neutral evenSort : PLetter Lf.period → Prop}
    {reader : ∀ W : Word (PLetter Lf.period), Set (Mat (recordZPalette _ _ pd.Z).dim W W)}
    (PP : PlainPalette ((recordZReading pd.Z R).regularFibre Pl) line neutral evenSort reader)
    (M : Mat (recordZPalette _ _ pd.Z).dim (.letter (some y)) (.tensor (.letter none) (.letter (some y))))
    (hB : M ∈ (cutPalB pd).homSpan (.letter (some y)) (.tensor (.letter none) (.letter (some y))))
    (hZ : M ∈ (recordZPalette _ _ pd.Z).homSpan (.letter (some y)) (.tensor (.letter none) (.letter (some y))))
    (a c : Lab) {S : Matrix ((cutFibre pd R Pl).Idx (.letter (some y)) a c)
      ((cutFibre pd R Pl).Idx (.letter (some y)) a c) ℂ}
    (h : ∑ t, codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl O PP) ⟨M, hZ⟩ a c t = S) :
    ∑ t, codeCompOf (cutCodeFibre pd R Pl O) ⟨M, hB⟩ a c t = S :=
  (Finset.sum_congr rfl fun t _ => cutCodeFibre_comp_record pd R Pl O PP M hB hZ a c t).trans h

/-- The fibre of the identity at the cut is the identity. -/
theorem cutFibre_map_one (X : Word (PLetter Lf.period))
    (h : (1 : Mat (cutPalB pd).dim X X) ∈ (cutPalB pd).homSpan X X) (a c : Lab) :
    (cutFibre pd R Pl).map ⟨1, h⟩ a c = 1 :=
  (cutFibre pd R Pl).map_one X a c

/-- **The field `hRQsum` from its value at every compiled letter**: when the controlled projectors and the read
projections of the data at the cut are those of the compiled letters (`cutRQc`, `cutReadProj`), the components of the
controlled projector of every letter sum to the fibre of its read projection once they do so at every compiled
letter. -/
theorem cutRQ_sum_field (cA cX cV : ℂ)
    (h_rq : ∀ x, pd.RQ x = cutRQc _ _ pd.Z cA cX cV ((compiledLetterIdx Lf.period).symm x))
    (hRP : ∀ x, pd.RP x = cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    (hall : ∀ (c : CompiledLetter Lf.period)
      (hB : cutRQc _ _ pd.Z cA cX cV c ∈ (cutPalB pd).homSpan (.letter (some c))
        (.tensor (.letter none) (.letter (some c))))
      (hP : cutReadProj pd.Z c ∈ (cutPalB pd).homSpan (.letter (some c)) (.letter (some c))) (a b : Lab),
      ∑ t, codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t = (cutFibre pd R Pl).map ⟨_, hP⟩ a b)
    (x : Fin (Fintype.card (CompiledLetter Lf.period))) (a b : Lab) :
    ∑ v, codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ x, pd.RQ_memB x⟩ a b (Equiv.refl (Fin Dp) v) =
      (cutFibre pd R Pl).map ⟨pd.RP x, pd.RP_memB x⟩ a b := by
  have hB := pd.RQ_memB x
  have hP := pd.RP_memB x
  rw [h_rq] at hB
  rw [hRP] at hP
  have e1 : (⟨pd.RQ x, pd.RQ_memB x⟩ : (cutPalB pd).homSpan _ _) = ⟨_, hB⟩ := Subtype.ext (h_rq x)
  have e2 : (⟨pd.RP x, pd.RP_memB x⟩ : (cutPalB pd).homSpan _ _) = ⟨_, hP⟩ := Subtype.ext (hRP x)
  rw [e1, e2]
  exact hall _ hB hP a b

/-- **The field `hRQP` from its value at every compiled letter.** -/
theorem cutRQ_projR_field (cA cX cV : ℂ)
    (h_rq : ∀ x, pd.RQ x = cutRQc _ _ pd.Z cA cX cV ((compiledLetterIdx Lf.period).symm x))
    (hRP : ∀ x, pd.RP x = cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    (hall : ∀ (c : CompiledLetter Lf.period)
      (hB : cutRQc _ _ pd.Z cA cX cV c ∈ (cutPalB pd).homSpan (.letter (some c))
        (.tensor (.letter none) (.letter (some c))))
      (hP : cutReadProj pd.Z c ∈ (cutPalB pd).homSpan (.letter (some c)) (.letter (some c))) (t : Fin Dp)
      (a b : Lab),
      codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t * (cutFibre pd R Pl).map ⟨_, hP⟩ a b =
          codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t ∧
        (cutFibre pd R Pl).map ⟨_, hP⟩ a b * codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t =
          codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t)
    (x : Fin (Fintype.card (CompiledLetter Lf.period))) (v : Fin Dp) (a b : Lab) :
    codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ x, pd.RQ_memB x⟩ a b (Equiv.refl (Fin Dp) v) *
        (cutFibre pd R Pl).map ⟨pd.RP x, pd.RP_memB x⟩ a b =
      codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ x, pd.RQ_memB x⟩ a b (Equiv.refl (Fin Dp) v) ∧
    (cutFibre pd R Pl).map ⟨pd.RP x, pd.RP_memB x⟩ a b *
        codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ x, pd.RQ_memB x⟩ a b (Equiv.refl (Fin Dp) v) =
      codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ x, pd.RQ_memB x⟩ a b (Equiv.refl (Fin Dp) v) := by
  have hB := pd.RQ_memB x
  have hP := pd.RP_memB x
  rw [h_rq] at hB
  rw [hRP] at hP
  have e1 : (⟨pd.RQ x, pd.RQ_memB x⟩ : (cutPalB pd).homSpan _ _) = ⟨_, hB⟩ := Subtype.ext (h_rq x)
  have e2 : (⟨pd.RP x, pd.RP_memB x⟩ : (cutPalB pd).homSpan _ _) = ⟨_, hP⟩ := Subtype.ext (hRP x)
  rw [e1, e2]
  exact hall _ hB hP v a b

/-- **The field `hRQsq` from its value at the odd compiled letters**, with the scale of a letter that of its compiled
letter. -/
theorem cutRQ_sq_field (cA cX cV : ℂ) (sc : CompiledLetter Lf.period → ℂ)
    (h_rq : ∀ x, pd.RQ x = cutRQc _ _ pd.Z cA cX cV ((compiledLetterIdx Lf.period).symm x))
    (hsc : ∀ x, pd.rqScale x = sc ((compiledLetterIdx Lf.period).symm x))
    (hall : ∀ (o : Bool) (c : CompiledLetter Lf.period), c = .odd o →
      ∀ (hB : cutRQc _ _ pd.Z cA cX cV c ∈ (cutPalB pd).homSpan (.letter (some c))
        (.tensor (.letter none) (.letter (some c)))) (t : Fin Dp) (a b : Lab),
      codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t * codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t =
        sc c • codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t)
    (o : Bool) (v : Fin Dp) (a b : Lab) :
    codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b
        (Equiv.refl (Fin Dp) v) *
      codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b
        (Equiv.refl (Fin Dp) v) =
    pd.rqScale (compiledLetterIdx Lf.period (.odd o)) •
      codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b
        (Equiv.refl (Fin Dp) v) := by
  have hB := pd.RQ_memB (compiledLetterIdx Lf.period (.odd o))
  rw [h_rq] at hB
  have e1 : (⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ : (cutPalB pd).homSpan _ _) = ⟨_, hB⟩ :=
    Subtype.ext (h_rq _)
  rw [e1, hsc]
  exact hall o _ ((compiledLetterIdx Lf.period).symm_apply_apply _) hB v a b

section Odd

open SymPlGH.Evaluation.Ordinary.Palette (prodStates starStateR starState unitReadA stateLetterCross stateCodePassage
  stateReadA PassLiteral AddPassLiteral recordZReadX recordZReadX_real recordZPointsOf readXNorm rangeConjX)

variable {D m : ℕ} (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d)
    (R.w (Word.letter (none : PLetter Lf.period))) D)
  (z : Fin m → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
  (zr : ∀ i, z i ≫ R.G pd.Z.proj = z i)
  (zo : ∀ i j, z j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = if i = j then 𝟙 _ else 0)
  (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (z i) ≫ z i = R.G pd.Z.proj)

include zr zo zs in
/-- **The components of the controlled projector of a typed `X` or its dual at the cut sum to the fibre of its read
projection** (Theorem 17.23: the identity of a range is `p_T`): the field `hRQsum` on `X`. -/
theorem cutRQ_sum_odd (o : Bool)
    (hpass : ∀ b, R.PointPasses (z b)
      (R.G (stateLetterCross _ _ (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    {σ : ℂ} (hσ : σ ≠ 0) (bs : Fin m → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (hbs : ∀ i, bs i = σ • z i)
    (hbstar : ∀ i, starStateR _ _ R (bs i) = bs i)
    (hbstarL : ∀ i, starState _ _ R (bs i) = bs i) (hbsum : ∑ i, bs i = unitReadA _ _ R)
    (hpassA : PassLiteral _ _ R O₀ (.letter (some CompiledLetter.even)) (stateCodePassage _ _ (.letter (some .even))))
    {c : ℂ} (hc : c ≠ 0) {add : Fin D → Fin D → Fin D} (hadd : AddPassLiteral _ _ R O₀ c add) {a : ℂ} (ha : a ≠ 0)
    {gr : Fin D → (R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
    (hpin : ∀ g, R.pinned O₀ (stateReadA _ _) g = a • gr g) (htotal : ∑ g, gr g = 𝟙 _)
    (hB : recordZReadX _ _ pd.Z o (readXNorm c a σ) ∈
      (cutPalB pd).homSpan (.letter (some (CompiledLetter.odd o))) (.tensor (.letter none)
        (.letter (some (CompiledLetter.odd o)))))
    (hP : cutReadProj pd.Z (CompiledLetter.odd o) ∈
      (cutPalB pd).homSpan (.letter (some (CompiledLetter.odd o))) (.letter (some (CompiledLetter.odd o))))
    (b b' : Lab) :
    ∑ w, codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ z zr zo zs)) ⟨_, hB⟩ b b' w =
      (cutFibre pd R Pl).map ⟨_, hP⟩ b b' := by
  have hs := Palette.recordZReadX_codeComp_sum pd.Z R o O₀ z zr zo zs Pl (barePlain _) hpass hσ bs hbs hbstar
    hbstarL hbsum hpassA hc hadd ha hpin htotal b b'
  rw [show (cutFibre pd R Pl).map ⟨_, hP⟩ b b' =
      (recordZReading pd.Z R).fibreMor Pl (rangeConjX pd.Z R o (pairOpenR _ _ R o ≫ pairCloseR _ _ R o)) b b' from
    (GeneratedReading.fibreMap_eq_fibreMor Pl (cutReadingB pd R) ⟨_, hP⟩ b b').trans
      (congrArg (fun f => (recordZReading pd.Z R).fibreMor Pl f b b')
        (Palette.recordZReading_G_readProjX pd.Z R o)), ← hs]
  exact Finset.sum_congr rfl fun w _ => cutCodeFibre_comp_record pd R Pl _ (barePlain _) _ hB
    (recordZReadX_real _ _ pd.Z o _).mem b b' w

include zr zo zs in
/-- **The fibre of the read projection of a typed `X` or its dual absorbs the components at the cut on both sides**:
the field `hRQP` on `X`. -/
theorem cutRQ_projR_odd (o : Bool)
    (hpass : ∀ b, R.PointPasses (z b)
      (R.G (stateLetterCross _ _ (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    {σ : ℂ} (hσ : σ ≠ 0) (bs : Fin m → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (hbs : ∀ i, bs i = σ • z i)
    (hbmul : ∀ i j, prodStates _ _ R (bs i) (bs j) = if i = j then bs i else 0)
    (hbstar : ∀ i, starStateR _ _ R (bs i) = bs i)
    (hbstarL : ∀ i, starState _ _ R (bs i) = bs i) (hbsum : ∑ i, bs i = unitReadA _ _ R)
    (hpassA : PassLiteral _ _ R O₀ (.letter (some CompiledLetter.even)) (stateCodePassage _ _ (.letter (some .even))))
    {c : ℂ} (hc : c ≠ 0) {add : Fin D → Fin D → Fin D} (hadd : AddPassLiteral _ _ R O₀ c add) (a : ℂ)
    (hB : recordZReadX _ _ pd.Z o (readXNorm c a σ) ∈
      (cutPalB pd).homSpan (.letter (some (CompiledLetter.odd o))) (.tensor (.letter none)
        (.letter (some (CompiledLetter.odd o)))))
    (hP : cutReadProj pd.Z (CompiledLetter.odd o) ∈
      (cutPalB pd).homSpan (.letter (some (CompiledLetter.odd o))) (.letter (some (CompiledLetter.odd o))))
    (w : Fin (D * (m * m))) (b b' : Lab) :
    codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ z zr zo zs)) ⟨_, hB⟩ b b' w *
        (cutFibre pd R Pl).map ⟨_, hP⟩ b b' =
      codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ z zr zo zs)) ⟨_, hB⟩ b b' w ∧
    (cutFibre pd R Pl).map ⟨_, hP⟩ b b' *
        codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ z zr zo zs)) ⟨_, hB⟩ b b' w =
      codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ z zr zo zs)) ⟨_, hB⟩ b b' w := by
  have e : codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ z zr zo zs)) ⟨_, hB⟩ b b' w =
      codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl (recordZPointsOf pd.Z R O₀ z zr zo zs)
        (barePlain _)) (Palette.recordZReadXH _ _ pd.Z o (readXNorm c a σ)) b b' w :=
    cutCodeFibre_comp_record pd R Pl _ (barePlain _) _ hB (recordZReadX_real _ _ pd.Z o _).mem b b' w
  rw [e]
  exact Palette.recordZReadX_codeComp_projR pd.Z R o O₀ z zr zo zs Pl (barePlain _) hpass hσ bs hbs hbmul hbstar hbstarL
    hbsum hpassA hc hadd a w b b' _ ((GeneratedReading.fibreMap_eq_fibreMor Pl (cutReadingB pd R) ⟨_, hP⟩ b b').trans
      (congrArg (fun f => (recordZReading pd.Z R).fibreMor Pl f b b') (Palette.recordZReading_G_readProjX pd.Z R o)))

end Odd

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

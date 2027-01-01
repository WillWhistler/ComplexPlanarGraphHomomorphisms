module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionFibre
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreFibre
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutMatrixUnits
public import SymPlGH.Evaluation.Symmetric.OpenedCodeComponents

/-!
# The controlled projectors and the units at the fermionic cut from the fields at the chart

See Lemmas 17.27 and 17.16. The
fields of the controlled projectors at the chart, stated on the code fibre of the plain palette of the labels, give the
same facts on the code fibre of the regular fibre over the labels of the pairs: the components of a typed `X` lie under
the block units of their point (`cutRQX_blkR_of`), and the components of the controlled projectors of the compiled
letters commute with the units (`cutRQ_allComm_of`): the fields `hRQXblkR` and `hallComm` of the even units at the
cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter)
open PlanarCounting.Statement SymPlGH.GHStatement

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool))
  {Dp : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  (f : Blk → Fin B → Fin B → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))

/-- **The components of a typed `X` lie under the block units of their point** on the code fibre of the regular
fibre over the labels of the pairs, from the same fact on the code fibre of the plain palette. -/
theorem cutRQX_blkR_of (blk : Fin Dp → Blk × Blk)
    (hRQXblk : ∀ (o : Bool) (v : Fin Dp) (a b : J₀ × Bool),
      codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b
          (Equiv.refl (Fin Dp) v) =
        (∑ p, cutUnitL pd R Pl f (cutL (.odd o)) (blk v).1 p p a b) *
          (∑ q, cutUnitR pd R Pl f (cutL (.odd o)) (blk v).2 q q a b) *
          codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b
            (Equiv.refl (Fin Dp) v))
    (o : Bool) (v : Fin Dp) (b c : J₀ × Bool) :
    codeCompOf (cutCodeFibreR pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b c v =
      (∑ p, cutUnitL pd R Pl f (cutL (.odd o)) (blk v).1 p p b c) *
        (∑ q, cutUnitR pd R Pl f (cutL (.odd o)) (blk v).2 q q b c) *
        codeCompOf (cutCodeFibreR pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b c v := by
  have e : ∀ {y : CompiledLetter Lf.period} (rd : (cutPalB pd).homSpan (.letter (some y))
      (.tensor (.letter none) (.letter (some y)))),
      codeCompOf (cutCodeFibreR pd R Pl O) rd b c v = codeCompOf (cutCodeFibre pd R Pl O) rd b c v := fun rd =>
    (GeneratedReading.codeCompOf_openedCodeFibre Pl (cutReadingB pd R) O (cutPlainR pd R Pl) rd b c v).trans
      (GeneratedReading.codeCompOf_openedCodeFibre Pl (cutReadingB pd R) O (cutPlain pd R Pl) rd b c v).symm
  rw [e]
  exact hRQXblk o v b c

/-- **The components of the controlled projectors of the compiled letters commute with the units**, from the same
fact at the indices of the letters. -/
theorem cutRQ_allComm_of {cA cX cV : ℂ}
    (h_rq : ∀ x, pd.RQ x = cutRQc _ _ pd.Z cA cX cV ((compiledLetterIdx Lf.period).symm x))
    (hRQm : ∀ (x : CompiledLetter Lf.period), ActsOn x → ∀ (v : Fin Dp) (i : Blk) (p q : Fin B) (a b : J₀ × Bool),
      codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period x), pd.RQ_memB _⟩ a b
          (Equiv.refl (Fin Dp) v) * cutUnitL pd R Pl f (cutL x) i p q a b =
        cutUnitL pd R Pl f (cutL x) i p q a b *
          codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period x), pd.RQ_memB _⟩ a b
            (Equiv.refl (Fin Dp) v) ∧
      codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period x), pd.RQ_memB _⟩ a b
          (Equiv.refl (Fin Dp) v) * cutUnitR pd R Pl f (cutL x) i p q a b =
        cutUnitR pd R Pl f (cutL x) i p q a b *
          codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period x), pd.RQ_memB _⟩ a b
            (Equiv.refl (Fin Dp) v))
    (c : CompiledLetter Lf.period) (hc : ActsOn c)
    (hB : cutRQc _ _ pd.Z cA cX cV c ∈ (cutPalB pd).homSpan (.letter (some c))
      (.tensor (.letter none) (.letter (some c)))) (t : Fin Dp) (i : Blk) (p q : Fin B) (a b : J₀ × Bool) :
    codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t * cutUnitL pd R Pl f (some c) i p q a b =
        cutUnitL pd R Pl f (some c) i p q a b * codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t ∧
      codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t * cutUnitR pd R Pl f (some c) i p q a b =
        cutUnitR pd R Pl f (some c) i p q a b * codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t := by
  have key : ∀ c' (e : (compiledLetterIdx Lf.period).symm (compiledLetterIdx Lf.period c) = c')
      (hB' : cutRQc _ _ pd.Z cA cX cV c' ∈ (cutPalB pd).homSpan (.letter (some c'))
        (.tensor (.letter none) (.letter (some c')))),
      codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB'⟩ a b t * cutUnitL pd R Pl f (some c') i p q a b =
          cutUnitL pd R Pl f (some c') i p q a b * codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB'⟩ a b t ∧
        codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB'⟩ a b t * cutUnitR pd R Pl f (some c') i p q a b =
          cutUnitR pd R Pl f (some c') i p q a b * codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB'⟩ a b t := by
    intro c' e hB'
    subst e
    have e1 : (⟨_, hB'⟩ : (cutPalB pd).homSpan _ _) =
        ⟨pd.RQ (compiledLetterIdx Lf.period c), pd.RQ_memB _⟩ := Subtype.ext (h_rq _).symm
    rw [e1]
    exact hRQm c hc t i p q a b
  exact key _ (Equiv.symm_apply_apply _ _) hB

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

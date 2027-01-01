module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionCore
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The matrix units of the neutral algebra on the fermionic fibre from the regular fibre

Lemmas 17.16, 17.19 and 17.27.

Matrix-unit states `f` of the strand give matrix units on the regular fibre over the labels `(c, s)`, commuting with the
move of the fermion; read block by block in the exponent of the right label they are matrix units on the fibre over the
pairs. The facts of the units of the inputs at the cut (`OddUnitsF`) on the fibre over the pairs follow from the same
facts on the regular fibre, together with the implementers of the gates and their laws on the fibre over the pairs
(`EvenUnitsF`, `OddUnitsF.ofEven`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity StateMatrixUnits)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Matrix

universe u v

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
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)
  {Dp : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl]
  {Gy : PLetter Lf.period → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  (Tf : ∀ y, Gy y → ∀ a b : J₀ × Bool,
    Matrix ((cutFibreR pd R Pl).Idx (.letter y) a b) ((cutFibreR pd R Pl).Idx (.letter y) a b) ℂ)
  (M : PLetter Lf.period → ℕ) (grOf : ∀ y, Gy y → Gl) (μ : ℕ) [NeZero μ] (ιA : ∀ y, Gy y → Gy y)
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] (B : ℕ)
  (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))

open scoped Notation.Tu Notation.RgR_PpR Notation.CR Notation.mLR_mRR_etc Notation.RgF Notation.PpF_parF Notation.TfF_2

/-- **The matrix units of the neutral algebra from matrix-unit states of the strand**
Lemmas 17.19 and 17.27 and Theorem 17.23: for
tags `Tf` on the regular fibre over the labels `(c, s)`, the facts of the matrix units of the states `f` on the regular
fibre, with the parities of the matrix indices, the implementers of the gates and the laws of the edge, the fields, the
odd leaves and the line exchanges on the fibre over the pairs. -/
structure EvenUnitsF where
  [nB : NeZero B]
  hMA : M (cutL .even) = B * B * μ
  hmActAR : MatrixUnitActs mLR mRR (cutL .even)
  hmActXR : ∀ o : Bool, MatrixUnitActsP mLR mRR (cutL (.odd o))
    (fun l m => (RgR).map ⟨pd.RP (compiledLetterIdx Lf.period (.odd o)), pd.RP_memB _⟩ l m)
  blkOf : Gy (cutL .even) → Blk × Blk
  hιblk : ∀ g, blkOf (ιA _ g) = (blkOf g).swap
  blkXv : Bool → Fin Dp → Blk × Blk
  hRQXblkR : ∀ (o : Bool) (v : Fin Dp) (b c : J₀ × Bool),
    codeCompOf CR ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b c v =
      (∑ p, mLR (cutL (.odd o)) (blkXv o v).1 p p b c) * (∑ q, mRR (cutL (.odd o)) (blkXv o v).2 q q b c) *
        codeCompOf CR ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b c v
  hTagBlkR : ∀ (g : Gy (cutL .even)) (b c : J₀ × Bool), Tf (cutL .even) g b c =
    tagGradeSum Tf grOf (cutL .even) (grOf _ g) b c *
      (∑ p, mLR (cutL .even) (blkOf g).1 p p b c) * (∑ q, mRR (cutL .even) (blkOf g).2 q q b c)
  hGRmR : ∀ (g : Gl) i p q (b c : J₀ × Bool),
    tagGradeSum Tf grOf (cutL .even) g b c * mLR (cutL .even) i p q b c =
        mLR (cutL .even) i p q b c * tagGradeSum Tf grOf (cutL .even) g b c ∧
      tagGradeSum Tf grOf (cutL .even) g b c * mRR (cutL .even) i p q b c =
        mRR (cutL .even) i p q b c * tagGradeSum Tf grOf (cutL .even) g b c
  hRQmR : ∀ x : CompiledLetter Lf.period, ActsOn x → ∀ (v : Fin Dp) i p q (b c : J₀ × Bool),
    codeCompOf CR ⟨pd.RQ (compiledLetterIdx Lf.period x), pd.RQ_memB _⟩ b c v * mLR (cutL x) i p q b c =
        mLR (cutL x) i p q b c * codeCompOf CR ⟨pd.RQ (compiledLetterIdx Lf.period x), pd.RQ_memB _⟩ b c v ∧
      codeCompOf CR ⟨pd.RQ (compiledLetterIdx Lf.period x), pd.RQ_memB _⟩ b c v * mRR (cutL x) i p q b c =
        mRR (cutL x) i p q b c * codeCompOf CR ⟨pd.RQ (compiledLetterIdx Lf.period x), pd.RQ_memB _⟩ b c v
  impl : GateImpls Blk B Lf.period J₀
  upar : Blk → Fin B → ZMod 2
  hmParF : ∀ x : CompiledLetter Lf.period, ActsOn x → ∀ i p q (a b : J₀),
    gradingOp (parF (.letter (cutL x)) a b) * mLF (cutL x) i p q a b * gradingOp (parF (.letter (cutL x)) a b) =
        sgn (upar i p + upar i q) • mLF (cutL x) i p q a b ∧
      gradingOp (parF (.letter (cutL x)) a b) * mRF (cutL x) i p q a b * gradingOp (parF (.letter (cutL x)) a b) =
        sgn (upar i p + upar i q) • mRF (cutL x) i p q a b
  hupar2 : μ = 2 → ∀ i p, upar i p = 0
  implDeg : GateKey Lf.period J₀ → Blk → ZMod 2
  himplDeg : ∀ (k : GateKey Lf.period J₀) (i : Blk) (r p : Fin B),
    upar ((impl.at k).blk i) r ≠ upar i p + implDeg k i →
    (impl.at k).W i r p = 0 ∧ (impl.at k).Wi i p r = 0
  hmCopyR : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy))) i p q (a c : J₀ × Bool),
    cutShape Tu Rf PpR mLR (cutSigOut Tu Rf .copy) 0 i p q a c * cutRoleF Tu Rf PpR .copy h a c =
        cutRoleF Tu Rf PpR .copy h a c * cutShape Tu Rf PpR mLR (cutSigIn Tu Rf .copy) 0 i p q a c ∧
      cutShape Tu Rf PpR mRR (cutSigOut Tu Rf .copy) 1 i p q a c * cutRoleF Tu Rf PpR .copy h a c =
        cutRoleF Tu Rf PpR .copy h a c * cutShape Tu Rf PpR mRR (cutSigIn Tu Rf .copy) 0 i p q a c ∧
      cutShape Tu Rf PpR mRR (cutSigOut Tu Rf .copy) 0 i p q a c * cutRoleF Tu Rf PpR .copy h a c =
        cutShape Tu Rf PpR mLR (cutSigOut Tu Rf .copy) 1 i p q a c * cutRoleF Tu Rf PpR .copy h a c
  hmCounitR : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .counit))) i p q (a c : J₀ × Bool),
    cutRoleF Tu Rf PpR .counit h a c * cutShape Tu Rf PpR mLR (cutSigIn Tu Rf .counit) 0 i p q a c =
        cutRoleF Tu Rf PpR .counit h a c * cutShape Tu Rf PpR mRR (cutSigIn Tu Rf .counit) 0 i p q a c
  hmRootR : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root))) i p q (a c : J₀ × Bool),
    cutShape Tu Rf PpR mLR (cutSigOut Tu Rf .root) 0 i p q a c * cutRoleF Tu Rf PpR .root h a c =
        cutShape Tu Rf PpR mRR (cutSigOut Tu Rf .root) 0 i p q a c * cutRoleF Tu Rf PpR .root h a c
  hmSplitR : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.split o)))) i p q (a c : J₀ × Bool),
    cutShape Tu Rf PpR mLR (cutSigOut Tu Rf (.split o)) 0 i p q a c * cutRoleF Tu Rf PpR (.split o) h a c =
        cutRoleF Tu Rf PpR (.split o) h a c * cutShape Tu Rf PpR mLR (cutSigIn Tu Rf (.split o)) 0 i p q a c ∧
      cutShape Tu Rf PpR mRR (cutSigOut Tu Rf (.split o)) 1 i p q a c * cutRoleF Tu Rf PpR (.split o) h a c =
        cutRoleF Tu Rf PpR (.split o) h a c * cutShape Tu Rf PpR mRR (cutSigIn Tu Rf (.split o)) 0 i p q a c ∧
      cutShape Tu Rf PpR mRR (cutSigOut Tu Rf (.split o)) 0 i p q a c * cutRoleF Tu Rf PpR (.split o) h a c =
        cutShape Tu Rf PpR mLR (cutSigOut Tu Rf (.split o)) 1 i p q a c * cutRoleF Tu Rf PpR (.split o) h a c
  hmCupR : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cup o)))) i p q (a c : J₀ × Bool),
    cutShape Tu Rf PpR mLR (cutSigOut Tu Rf (.cup o)) 0 i p q a c * cutRoleF Tu Rf PpR (.cup o) h a c =
        cutRoleF Tu Rf PpR (.cup o) h a c * cutShape Tu Rf PpR mLR (cutSigIn Tu Rf (.cup o)) 0 i p q a c ∧
      cutShape Tu Rf PpR mRR (cutSigOut Tu Rf (.cup o)) 1 i p q a c * cutRoleF Tu Rf PpR (.cup o) h a c =
        cutRoleF Tu Rf PpR (.cup o) h a c * cutShape Tu Rf PpR mRR (cutSigIn Tu Rf (.cup o)) 0 i p q a c ∧
      cutShape Tu Rf PpR mRR (cutSigOut Tu Rf (.cup o)) 0 i p q a c * cutRoleF Tu Rf PpR (.cup o) h a c =
        cutShape Tu Rf PpR mLR (cutSigOut Tu Rf (.cup o)) 1 i p q a c * cutRoleF Tu Rf PpR (.cup o) h a c
  hmCapR : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cap o)))) i p q (a c : J₀ × Bool),
    cutRoleF Tu Rf PpR (.cap o) h a c * cutShape Tu Rf PpR mRR (cutSigIn Tu Rf (.cap o)) 0 i p q a c =
        cutRoleF Tu Rf PpR (.cap o) h a c * cutShape Tu Rf PpR mLR (cutSigIn Tu Rf (.cap o)) 1 i p q a c ∧
      cutRoleF Tu Rf PpR (.cap o) h a c * cutShape Tu Rf PpR mLR (cutSigIn Tu Rf (.cap o)) 0 i p q a c =
        cutRoleF Tu Rf PpR (.cap o) h a c * cutShape Tu Rf PpR mRR (cutSigIn Tu Rf (.cap o)) 1 i p q a c
  hmEdgeF : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) i p q (a c : J₀),
    cutRoleF Tu Rf PpF (.edge o) h a c * cutShape Tu Rf PpF mRF (cutSigIn Tu Rf (.edge o)) 0 i q p a c =
        sgn (upar i p * (upar i p + upar i q)) •
          (cutShape Tu Rf PpF (unitConjF (impl.edgeΨ o a c) mLF) (cutSigOut Tu Rf (.edge o)) 0 i p q a c *
            cutParPow Tu Rf PpF parF (upar i p + upar i q) (cutSigOut Tu Rf (.edge o)) a c *
              cutRoleF Tu Rf PpF (.edge o) h a c) ∧
      cutRoleF Tu Rf PpF (.edge o) h a c * cutShape Tu Rf PpF mLF (cutSigIn Tu Rf (.edge o)) 0 i q p a c =
        sgn (upar i p * (upar i p + upar i q)) •
          (cutShape Tu Rf PpF (unitConjF (impl.edgeΦ o a c) mRF) (cutSigOut Tu Rf (.edge o)) 0 i p q a c *
            cutParPow Tu Rf PpF parF (upar i p + upar i q) (cutSigOut Tu Rf (.edge o)) a c *
              cutRoleF Tu Rf PpF (.edge o) h a c)
  hmEvenFieldF : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (r : Fin Lf.period)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.evenField r)))) i p q (a c : J₀),
    cutShape Tu Rf PpF (unitConjF (impl.evenFieldL r a c) mLF) (cutSigOut Tu Rf (.evenField r)) 0 i p q a c *
        cutRoleF Tu Rf PpF (.evenField r) h a c =
      cutRoleF Tu Rf PpF (.evenField r) h a c *
        (cutParPow Tu Rf PpF parF (upar i p + upar i q) (cutSigIn Tu Rf (.evenField r)) a c *
            cutShape Tu Rf PpF mLF (cutSigIn Tu Rf (.evenField r)) 1 i p q a c) ∧
    cutShape Tu Rf PpF (unitConjF (impl.evenFieldR r a c) mRF) (cutSigOut Tu Rf (.evenField r)) 0 i p q a c *
        cutRoleF Tu Rf PpF (.evenField r) h a c =
      cutRoleF Tu Rf PpF (.evenField r) h a c * cutShape Tu Rf PpF mRF (cutSigIn Tu Rf (.evenField r)) 1 i p q a c
  hmOddFieldF : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (r : Fin Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.oddField r o)))) i p q (a c : J₀),
    cutShape Tu Rf PpF (unitConjF (impl.oddFieldL r o a c) mLF) (cutSigOut Tu Rf (.oddField r o)) 0 i p q a c *
        cutRoleF Tu Rf PpF (.oddField r o) h a c =
      cutRoleF Tu Rf PpF (.oddField r o) h a c *
        (cutParPow Tu Rf PpF parF (upar i p + upar i q) (cutSigIn Tu Rf (.oddField r o)) a c *
            cutShape Tu Rf PpF mLF (cutSigIn Tu Rf (.oddField r o)) 1 i p q a c) ∧
    cutShape Tu Rf PpF (unitConjF (impl.oddFieldR r o a c) mRF) (cutSigOut Tu Rf (.oddField r o)) 0 i p q a c *
        cutRoleF Tu Rf PpF (.oddField r o) h a c =
      cutRoleF Tu Rf PpF (.oddField r o) h a c * cutShape Tu Rf PpF mRF (cutSigIn Tu Rf (.oddField r o)) 1 i p q a c
  hmOddLeafF : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (r : Fin Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.oddLeaf r o)))) i p q (a c : J₀),
    cutRoleF Tu Rf PpF (.oddLeaf r o) h a c *
        (cutParPow Tu Rf PpF parF (upar i p + upar i q) (cutSigIn Tu Rf (.oddLeaf r o)) a c *
          cutShape Tu Rf PpF (unitConjF (impl.oddLeaf r o a c) mLF) (cutSigIn Tu Rf (.oddLeaf r o)) 1 i p q a c) =
      cutRoleF Tu Rf PpF (.oddLeaf r o) h a c * cutShape Tu Rf PpF mRF (cutSigIn Tu Rf (.oddLeaf r o)) 1 i p q a c
  hmExchF : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (ℓ : LineLetter Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.exch ℓ o)))) i p q (a c : J₀),
    cutShape Tu Rf PpF (unitConjF (impl.exchL ℓ o a c) mLF) (cutSigOut Tu Rf (.exch ℓ o)) 0 i p q a c *
        cutRoleF Tu Rf PpF (.exch ℓ o) h a c =
      cutRoleF Tu Rf PpF (.exch ℓ o) h a c *
        (cutParPow Tu Rf PpF parF (upar i p + upar i q) (cutSigIn Tu Rf (.exch ℓ o)) a c *
            cutShape Tu Rf PpF mLF (cutSigIn Tu Rf (.exch ℓ o)) 1 i p q a c) ∧
    cutShape Tu Rf PpF (unitConjF (impl.exchR ℓ o a c) mRF) (cutSigOut Tu Rf (.exch ℓ o)) 0 i p q a c *
        cutRoleF Tu Rf PpF (.exch ℓ o) h a c =
      cutRoleF Tu Rf PpF (.exch ℓ o) h a c *
        (cutParPow Tu Rf PpF parF (upar i p + upar i q) (cutSigIn Tu Rf (.exch ℓ o)) a c *
            cutShape Tu Rf PpF mRF (cutSigIn Tu Rf (.exch ℓ o)) 1 i p q a c)
  hmBlockR : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (w : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.block w)))) i p q (a c : J₀ × Bool),
    cutShape Tu Rf PpR mLR (cutSigOut Tu Rf (.block w)) ((physRoles Tu Rf).words w).length i p q a c *
      cutRoleF Tu Rf PpR (.block w) h a c =
        cutRoleF Tu Rf PpR (.block w) h a c * cutShape Tu Rf PpR mLR (cutSigIn Tu Rf (.block w)) 0 i p q a c ∧
      cutShape Tu Rf PpR mRR (cutSigOut Tu Rf (.block w)) ((physRoles Tu Rf).words w).length i p q a c *
        cutRoleF Tu Rf PpR (.block w) h a c =
        cutRoleF Tu Rf PpR (.block w) h a c * cutShape Tu Rf PpR mRR (cutSigIn Tu Rf (.block w)) 0 i p q a c
  hmBendR : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (x : CompiledLetter Lf.period),
    ActsOn x →
    ∀ i p q (l m : J₀ × Bool),
    mLR (someL (physLetterT Tu Rf) ((physRoles Tu Rf).letter (CompiledLetter.dualL x))) i p q l m *
        cupKB (physRoles Tu Rf) (PpR).fibre (physLetterT Tu Rf) (cutLB Tu Rf) x l m =
        cupKB (physRoles Tu Rf) (PpR).fibre (physLetterT Tu Rf) (cutLB Tu Rf) x l m *
          (mRR (someL (physLetterT Tu Rf) ((physRoles Tu Rf).letter x)) i p q m l)ᵀ ∧
      mRR (someL (physLetterT Tu Rf) ((physRoles Tu Rf).letter (CompiledLetter.dualL x))) i p q l m *
        cupKB (physRoles Tu Rf) (PpR).fibre (physLetterT Tu Rf) (cutLB Tu Rf) x l m =
        cupKB (physRoles Tu Rf) (PpR).fibre (physLetterT Tu Rf) (cutLB Tu Rf) x l m *
          (mLR (someL (physLetterT Tu Rf) ((physRoles Tu Rf).letter x)) i p q m l)ᵀ

/-- **The matrix units of the neutral algebra on the fibre over the pairs, read from the regular
fibre** (Lemmas 17.27 and 17.16): the units of the states `f` read block by block in the exponent of
the right label, with the
facts of the units read the same way. -/
def OddUnitsF.ofEven (tagTr : Fin Dp → Gl) (E : EvenUnitsF pd R Mv O Tf M grOf μ ιA B f) :
    OddUnitsF pd R Mv O tagTr (fun y g => (cutFermionFibre pd R Mv).liftPair (Tf y g)) M grOf μ ιA :=
  { B := B
    nB := E.nB
    hMA := E.hMA
    Blk := Blk
    mL := fun y i p r => (cutFermionFibre pd R Mv).liftPair (cutUnitL pd R Pl f y i p r)
    mR := fun y i p r => (cutFermionFibre pd R Mv).liftPair (cutUnitR pd R Pl f y i p r)
    hmActA := pair_matrixUnitActs (cutFermionFibre pd R Mv) E.hmActAR
    hmActX := fun o => pair_matrixUnitActsP (cutFermionFibre pd R Mv) (E.hmActXR o)
    upar := E.upar
    hmPar := E.hmParF
    blkOf := E.blkOf
    hιblk := E.hιblk
    blkXv := E.blkXv
    hRQXblk := fun o v b c => by
      rw [cutCodeFibreF_comp]
      exact (cutFermionFibre pd R Mv).liftPair_eq_sum_mul_sum_mul _ _ _ (fun a c => E.hRQXblkR o v a c) b c
    impl := E.impl
    hupar2 := E.hupar2
    implDeg := E.implDeg
    himplDeg := E.himplDeg
    hTagBlk := fun g b c => by
      erw [RegularFermionFibre.tagGradeSum_liftPair]
      exact (cutFermionFibre pd R Mv).liftPair_eq_mul_sum_mul_sum _ _ _ _ (fun a c => E.hTagBlkR g a c) b c
    hGRm := fun g i p q b c => by
      erw [RegularFermionFibre.tagGradeSum_liftPair]
      refine ⟨?_, ?_⟩
      · refine (cutFermionFibre pd R Mv).liftPair_mul_eq_mul (fun a c => ?_) b c
        exact (E.hGRmR g i p q a c).1
      · refine (cutFermionFibre pd R Mv).liftPair_mul_eq_mul (fun a c => ?_) b c
        exact (E.hGRmR g i p q a c).2
    hRQm := fun x hx v i p q b c => by
      rw [cutCodeFibreF_comp]
      refine ⟨?_, ?_⟩
      · refine (cutFermionFibre pd R Mv).liftPair_mul_eq_mul (fun a c => ?_) b c
        exact (E.hRQmR x hx v i p q a c).1
      · refine (cutFermionFibre pd R Mv).liftPair_mul_eq_mul (fun a c => ?_) b c
        exact (E.hRQmR x hx v i p q a c).2
    hmCopy := fun Rf h i p q a c => by
      simp only [cutShapeF_eq pd R Mv Rf _ (cutUnitL_moveEquivariant pd R Mv f),
        cutShapeF_eq pd R Mv Rf _ (cutUnitR_moveEquivariant pd R Mv f), cutRoleF_pair pd R Mv Rf]
      refine ⟨?_, ?_, ?_⟩
      · refine (cutFermionFibre pd R Mv).liftPair_mul_eq_mul (fun a c => ?_) a c
        exact (E.hmCopyR Rf h i p q a c).1
      · refine (cutFermionFibre pd R Mv).liftPair_mul_eq_mul (fun a c => ?_) a c
        exact (E.hmCopyR Rf h i p q a c).2.1
      · refine (cutFermionFibre pd R Mv).liftPair_mul_eq_mul (fun a c => ?_) a c
        exact (E.hmCopyR Rf h i p q a c).2.2
    hmCounit := fun Rf h i p q a c => by
      simp only [cutShapeF_eq pd R Mv Rf _ (cutUnitL_moveEquivariant pd R Mv f),
        cutShapeF_eq pd R Mv Rf _ (cutUnitR_moveEquivariant pd R Mv f), cutRoleF_pair pd R Mv Rf]
      refine (cutFermionFibre pd R Mv).liftPair_mul_eq_mul (fun a c => ?_) a c
      exact E.hmCounitR Rf h i p q a c
    hmRoot := fun Rf h i p q a c => by
      simp only [cutShapeF_eq pd R Mv Rf _ (cutUnitL_moveEquivariant pd R Mv f),
        cutShapeF_eq pd R Mv Rf _ (cutUnitR_moveEquivariant pd R Mv f), cutRoleF_pair pd R Mv Rf]
      refine (cutFermionFibre pd R Mv).liftPair_mul_eq_mul (fun a c => ?_) a c
      exact E.hmRootR Rf h i p q a c
    hmSplit := fun Rf o h i p q a c => by
      simp only [cutShapeF_eq pd R Mv Rf _ (cutUnitL_moveEquivariant pd R Mv f),
        cutShapeF_eq pd R Mv Rf _ (cutUnitR_moveEquivariant pd R Mv f), cutRoleF_pair pd R Mv Rf]
      refine ⟨?_, ?_, ?_⟩
      · refine (cutFermionFibre pd R Mv).liftPair_mul_eq_mul (fun a c => ?_) a c
        exact (E.hmSplitR Rf o h i p q a c).1
      · refine (cutFermionFibre pd R Mv).liftPair_mul_eq_mul (fun a c => ?_) a c
        exact (E.hmSplitR Rf o h i p q a c).2.1
      · refine (cutFermionFibre pd R Mv).liftPair_mul_eq_mul (fun a c => ?_) a c
        exact (E.hmSplitR Rf o h i p q a c).2.2
    hmCup := fun Rf o h i p q a c => by
      simp only [cutShapeF_eq pd R Mv Rf _ (cutUnitL_moveEquivariant pd R Mv f),
        cutShapeF_eq pd R Mv Rf _ (cutUnitR_moveEquivariant pd R Mv f), cutRoleF_pair pd R Mv Rf]
      refine ⟨?_, ?_, ?_⟩
      · refine (cutFermionFibre pd R Mv).liftPair_mul_eq_mul (fun a c => ?_) a c
        exact (E.hmCupR Rf o h i p q a c).1
      · refine (cutFermionFibre pd R Mv).liftPair_mul_eq_mul (fun a c => ?_) a c
        exact (E.hmCupR Rf o h i p q a c).2.1
      · refine (cutFermionFibre pd R Mv).liftPair_mul_eq_mul (fun a c => ?_) a c
        exact (E.hmCupR Rf o h i p q a c).2.2
    hmCap := fun Rf o h i p q a c => by
      simp only [cutShapeF_eq pd R Mv Rf _ (cutUnitL_moveEquivariant pd R Mv f),
        cutShapeF_eq pd R Mv Rf _ (cutUnitR_moveEquivariant pd R Mv f), cutRoleF_pair pd R Mv Rf]
      refine ⟨?_, ?_⟩
      · refine (cutFermionFibre pd R Mv).liftPair_mul_eq_mul (fun a c => ?_) a c
        exact (E.hmCapR Rf o h i p q a c).1
      · refine (cutFermionFibre pd R Mv).liftPair_mul_eq_mul (fun a c => ?_) a c
        exact (E.hmCapR Rf o h i p q a c).2
    hmEdge := E.hmEdgeF
    hmEvenField := E.hmEvenFieldF
    hmOddField := E.hmOddFieldF
    hmOddLeaf := E.hmOddLeafF
    hmExch := E.hmExchF
    hmBlock := fun Rf w h i p q a c => by
      simp only [cutShapeF_eq pd R Mv Rf _ (cutUnitL_moveEquivariant pd R Mv f),
        cutShapeF_eq pd R Mv Rf _ (cutUnitR_moveEquivariant pd R Mv f), cutRoleF_pair pd R Mv Rf]
      refine ⟨?_, ?_⟩
      · refine (cutFermionFibre pd R Mv).liftPair_mul_eq_mul (fun a c => ?_) a c
        exact (E.hmBlockR Rf w h i p q a c).1
      · refine (cutFermionFibre pd R Mv).liftPair_mul_eq_mul (fun a c => ?_) a c
        exact (E.hmBlockR Rf w h i p q a c).2
    hmBend := fun Rf x hx i p q l m =>
      ⟨pair_cupKB_intertwine (physRoles _ Rf) (cutFermionFibre pd R Mv) (cutPlainF pd R Mv) (cutPlainR pd R Pl)
          (cutLB _ Rf) x _ _ (cutUnitR_moveEquivariant pd R Mv f _ i p q)
          (fun l m => (E.hmBendR Rf x hx i p q l m).1) l m,
        pair_cupKB_intertwine (physRoles _ Rf) (cutFermionFibre pd R Mv) (cutPlainF pd R Mv) (cutPlainR pd R Pl)
          (cutLB _ Rf) x _ _ (cutUnitL_moveEquivariant pd R Mv f _ i p q)
          (fun l m => (E.hmBendR Rf x hx i p q l m).2) l m⟩ }

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

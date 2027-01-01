module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionFibre
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordInputs
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The units of the neutral algebra on the fermionic fibre at the cut

Homogeneous matrix units are used (Lemmas 17.19, 17.20 and 17.27).

Outside the plain case the records assembly at the cut reads the fermionic fibre over the pairs `J₀`. The facts of its
inputs that involve the matrix units of the blocks of the neutral algebra (`OddUnitsF`) are: the units on `A`, on the
typed `X` and its dual, homogeneous of the degrees `π_i(p) + π_i(q)` of a parity pattern of the indices of each block
`i`; the blocks of the tags and of the opened points; the implementers of the isomorphisms of the blocks at the gates,
homogeneous of their degrees; and the unit laws of the coupon maps, the edge, the fields, the odd leaves, the line
exchanges, the blocks and the pure bends. The balanced blocks of the fermionic case have odd units; the units of a plain
block are even.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity)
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

open scoped Notation.Tu Notation.RgF Notation.PpF_parF Notation.CF

/-- **The matrix units of the neutral algebra on the fermionic fibre at the cut**
Lemmas 17.19 and 17.27 and Theorem 17.23:
for the tags `Tf` of the fibre over the pairs with multiplicities `M`, grades `grOf` and involution `ιA`, and the
multiplicity `μ` of the corners of `A`, the matrix units of the blocks of a common size, homogeneous of the degrees of a
parity pattern of the indices of each block, with the blocks of the tags and the opened points, the implementers of the
gates and the unit laws of the coupon maps, the edge, the fields, the odd leaves, the line exchanges, the blocks and the
pure bends, at every record field. -/
structure OddUnitsF
    {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin Dp → Gl)
    {Gy : PLetter Lf.period → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
    (Tf : ∀ y, Gy y → ∀ a b : J₀, Matrix ((RgF).Idx (.letter y) a b) ((RgF).Idx (.letter y) a b) ℂ)
    (M : PLetter Lf.period → ℕ) (grOf : ∀ y, Gy y → Gl) (μ : ℕ) [NeZero μ]
    (ιA : ∀ y, Gy y → Gy y) : Type 1 where
  -- the common size of the blocks of the neutral algebra and the multiplicity of the corners of `A` (one for type M,
  -- two for type Q; Lemma 17.27): the tags of `A` have multiplicity the square of the size times it
  B : ℕ
  [nB : NeZero B]
  hMA : M (cutL .even) = B * B * μ
  -- the matrix units of the blocks of the neutral algebra in the fibre, multiplying `A` and the typed `X` and
  -- its dual on the left and on the right at every pair of labels (Lemma 17.27;
  -- Lemma 17.19): matrix units on `A` (`MatrixUnitActs`), on the typed `X` and its dual matrix units resolving
  -- their read projections (`MatrixUnitActsP`; Theorem 17.23), with algebraic
  -- entries (`MatrixUnitAlg`)
  Blk : Type
  [fBlk : Fintype Blk]
  [dBlk : DecidableEq Blk]
  mL : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ a b : J₀,
    Matrix ((RgF).Idx (.letter y) a b) ((RgF).Idx (.letter y) a b) ℂ
  mR : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ a b : J₀,
    Matrix ((RgF).Idx (.letter y) a b) ((RgF).Idx (.letter y) a b) ℂ
  hmActA : MatrixUnitActs mL mR (cutL .even)
  hmActX : ∀ o : Bool, MatrixUnitActsP mL mR (cutL (.odd o))
    (fun l m => (RgF).map ⟨pd.RP (compiledLetterIdx Lf.period (.odd o)), pd.RP_memB _⟩ l m)
  -- the parities of the matrix indices, a pattern `π_i` for each block `i` (Lemmas 17.8 and 17.27:
  -- pure and balanced blocks may both occur; the balanced blocks of the fermionic case have odd units, the blocks of
  -- the plain case are even): the unit `E_pq` of the block `i` on the letters `A`, `X` and its dual is homogeneous of
  -- the degree `π_i(p) + π_i(q)` for the grading of the fibre
  upar : Blk → Fin B → ZMod 2
  hmPar : ∀ x : CompiledLetter Lf.period, ActsOn x → ∀ i p q (a b : J₀),
    gradingOp (parF (.letter (cutL x)) a b) * mL (cutL x) i p q a b * gradingOp (parF (.letter (cutL x)) a b) =
        sgn (upar i p + upar i q) • mL (cutL x) i p q a b ∧
      gradingOp (parF (.letter (cutL x)) a b) * mR (cutL x) i p q a b * gradingOp (parF (.letter (cutL x)) a b) =
        sgn (upar i p + upar i q) • mR (cutL x) i p q a b
  -- the blocks of the tags of `A`, on the left and on the right; the tag involution reverses them
  blkOf : Gy (cutL .even) → Blk × Blk
  hιblk : ∀ g, blkOf (ιA _ g) = (blkOf g).swap
  -- the centre choices of the opened points on a typed `X` and its dual, a pair of blocks (Lemma 17.27: the
  -- output tags specify the block and k, and a tag specifies a full opened point, including the two centre
  -- choices)
  blkXv : Bool → Fin Dp → Blk × Blk
  -- the component of the controlled projector of a typed `X` at an opened point lies under the block units of the
  -- centre choices of the point
  hRQXblk : ∀ (o : Bool) (v : Fin Dp) (b c : J₀),
    codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b c v =
      (∑ p, mL (cutL (.odd o)) (blkXv o v).1 p p b c) * (∑ q, mR (cutL (.odd o)) (blkXv o v).2 q q b c) *
        codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b c v
  -- the tags of `A` are the grade readers between the block units of their two blocks (the `P_g L_i R_j` of
  -- Lemma 17.19), the grade readers of `A` commute with the matrix units, and so do the components of the
  -- controlled projectors of `A`, `X` and its dual at the opened points of the tags
  hTagBlk : ∀ (g : Gy (cutL .even)) (b c : J₀), Tf (cutL .even) g b c =
    tagGradeSum Tf grOf (cutL .even) (grOf _ g) b c *
      (∑ p, mL (cutL .even) (blkOf g).1 p p b c) * (∑ q, mR (cutL .even) (blkOf g).2 q q b c)
  hGRm : ∀ (g : Gl) i p q (b c : J₀),
    tagGradeSum Tf grOf (cutL .even) g b c * mL (cutL .even) i p q b c =
        mL (cutL .even) i p q b c * tagGradeSum Tf grOf (cutL .even) g b c ∧
      tagGradeSum Tf grOf (cutL .even) g b c * mR (cutL .even) i p q b c =
        mR (cutL .even) i p q b c * tagGradeSum Tf grOf (cutL .even) g b c
  hRQm : ∀ x : CompiledLetter Lf.period, ActsOn x → ∀ (v : Fin Dp) i p q (b c : J₀),
    codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period x), pd.RQ_memB _⟩ b c v * mL (cutL x) i p q b c =
        mL (cutL x) i p q b c * codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period x), pd.RQ_memB _⟩ b c v ∧
      codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period x), pd.RQ_memB _⟩ b c v * mR (cutL x) i p q b c =
        mR (cutL x) i p q b c * codeCompOf CF ⟨pd.RQ (compiledLetterIdx Lf.period x), pd.RQ_memB _⟩ b c v
  -- the implementers of the isomorphisms of the blocks at the gates (Lemmas 17.20 and 17.27 and Theorem 17.23,
  -- the transposition rule of a reversing gate, the module law of the line exchange): at a reversing gate the two
  -- super anti-isomorphisms, on the rows and on the columns of the output, at a line exchange the two sides, at a
  -- field and an odd leaf the line endpoint; each a block map with implementing matrices, at every orientation and
  -- pair of labels
  impl : GateImpls Blk B Lf.period J₀
  -- at multiplicity two all matrix indices are even (Lemma 17.27 Q)
  hupar2 : μ = 2 → ∀ i p, upar i p = 0
  -- the degree of each implementer at each block, and the implementers homogeneous of that degree
  implDeg : GateKey Lf.period J₀ → Blk → ZMod 2
  himplDeg : ∀ (k : GateKey Lf.period J₀) (i : Blk) (r p : Fin B),
    upar ((impl.at k).blk i) r ≠ upar i p + implDeg k i →
    (impl.at k).W i r p = 0 ∧ (impl.at k).Wi i p r = 0
  -- the fibres of the coupon maps are the identity on the matrix indices Lemma 17.27: at every pair of
  -- strands joined by a routing letter of the role the matrix units agree, the same unit between two rows or two
  -- columns and the reversed unit between a row and a column; the units are combinations of the opened points of the
  -- neutral sector, which pass the lines literally, so the line roles carry the same units; at every record field
  hmCopy : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy))) i p q (a c : J₀),
    cutShape Tu Rf (PpF) mL (cutSigOut Tu Rf .copy) 0 i p q a c * cutRoleF Tu Rf (PpF) .copy h a c =
        cutRoleF Tu Rf (PpF) .copy h a c * cutShape Tu Rf (PpF) mL (cutSigIn Tu Rf .copy) 0 i p q a c ∧
      cutShape Tu Rf (PpF) mR (cutSigOut Tu Rf .copy) 1 i p q a c * cutRoleF Tu Rf (PpF) .copy h a c =
        cutRoleF Tu Rf (PpF) .copy h a c * cutShape Tu Rf (PpF) mR (cutSigIn Tu Rf .copy) 0 i p q a c ∧
      cutShape Tu Rf (PpF) mR (cutSigOut Tu Rf .copy) 0 i p q a c * cutRoleF Tu Rf (PpF) .copy h a c =
        cutShape Tu Rf (PpF) mL (cutSigOut Tu Rf .copy) 1 i p q a c * cutRoleF Tu Rf (PpF) .copy h a c
  hmCounit : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .counit))) i p q (a c : J₀),
    cutRoleF Tu Rf (PpF) .counit h a c * cutShape Tu Rf (PpF) mL (cutSigIn Tu Rf .counit) 0 i p q a c =
        cutRoleF Tu Rf (PpF) .counit h a c * cutShape Tu Rf (PpF) mR (cutSigIn Tu Rf .counit) 0 i p q a c
  hmRoot : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root))) i p q (a c : J₀),
    cutShape Tu Rf (PpF) mL (cutSigOut Tu Rf .root) 0 i p q a c * cutRoleF Tu Rf (PpF) .root h a c =
        cutShape Tu Rf (PpF) mR (cutSigOut Tu Rf .root) 0 i p q a c * cutRoleF Tu Rf (PpF) .root h a c
  hmSplit : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.split o)))) i p q (a c : J₀),
    cutShape Tu Rf (PpF) mL (cutSigOut Tu Rf (.split o)) 0 i p q a c * cutRoleF Tu Rf (PpF) (.split o) h a c =
        cutRoleF Tu Rf (PpF) (.split o) h a c * cutShape Tu Rf (PpF) mL (cutSigIn Tu Rf (.split o)) 0 i p q a c ∧
      cutShape Tu Rf (PpF) mR (cutSigOut Tu Rf (.split o)) 1 i p q a c * cutRoleF Tu Rf (PpF) (.split o) h a c =
        cutRoleF Tu Rf (PpF) (.split o) h a c * cutShape Tu Rf (PpF) mR (cutSigIn Tu Rf (.split o)) 0 i p q a c ∧
      cutShape Tu Rf (PpF) mR (cutSigOut Tu Rf (.split o)) 0 i p q a c * cutRoleF Tu Rf (PpF) (.split o) h a c =
        cutShape Tu Rf (PpF) mL (cutSigOut Tu Rf (.split o)) 1 i p q a c * cutRoleF Tu Rf (PpF) (.split o) h a c
  hmCup : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cup o)))) i p q (a c : J₀),
    cutShape Tu Rf (PpF) mL (cutSigOut Tu Rf (.cup o)) 0 i p q a c * cutRoleF Tu Rf (PpF) (.cup o) h a c =
        cutRoleF Tu Rf (PpF) (.cup o) h a c * cutShape Tu Rf (PpF) mL (cutSigIn Tu Rf (.cup o)) 0 i p q a c ∧
      cutShape Tu Rf (PpF) mR (cutSigOut Tu Rf (.cup o)) 1 i p q a c * cutRoleF Tu Rf (PpF) (.cup o) h a c =
        cutRoleF Tu Rf (PpF) (.cup o) h a c * cutShape Tu Rf (PpF) mR (cutSigIn Tu Rf (.cup o)) 0 i p q a c ∧
      cutShape Tu Rf (PpF) mR (cutSigOut Tu Rf (.cup o)) 0 i p q a c * cutRoleF Tu Rf (PpF) (.cup o) h a c =
        cutShape Tu Rf (PpF) mL (cutSigOut Tu Rf (.cup o)) 1 i p q a c * cutRoleF Tu Rf (PpF) (.cup o) h a c
  hmCap : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cap o)))) i p q (a c : J₀),
    cutRoleF Tu Rf (PpF) (.cap o) h a c * cutShape Tu Rf (PpF) mR (cutSigIn Tu Rf (.cap o)) 0 i p q a c =
        cutRoleF Tu Rf (PpF) (.cap o) h a c * cutShape Tu Rf (PpF) mL (cutSigIn Tu Rf (.cap o)) 1 i p q a c ∧
      cutRoleF Tu Rf (PpF) (.cap o) h a c * cutShape Tu Rf (PpF) mL (cutSigIn Tu Rf (.cap o)) 0 i p q a c =
        cutRoleF Tu Rf (PpF) (.cap o) h a c * cutShape Tu Rf (PpF) mR (cutSigIn Tu Rf (.cap o)) 1 i p q a c
  -- the edge carries the units of its input to the reversed units of its output through the super
  -- anti-isomorphisms of its gate, with the sign `(-1)^(π_p (π_p + π_q))` of the supertranspose and the parity
  -- operator of the output to the power `π_p + π_q` (Lemmas 17.20 and 17.27)
  hmEdge : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) i p q (a c : J₀),
    cutRoleF Tu Rf (PpF) (.edge o) h a c * cutShape Tu Rf (PpF) mR (cutSigIn Tu Rf (.edge o)) 0 i q p a c =
        sgn (upar i p * (upar i p + upar i q)) •
          (cutShape Tu Rf (PpF) (unitConjF (impl.edgeΨ o a c) mL) (cutSigOut Tu Rf (.edge o)) 0 i p q a c *
            cutParPow Tu Rf (PpF) parF (upar i p + upar i q) (cutSigOut Tu Rf (.edge o)) a c *
              cutRoleF Tu Rf (PpF) (.edge o) h a c) ∧
      cutRoleF Tu Rf (PpF) (.edge o) h a c * cutShape Tu Rf (PpF) mL (cutSigIn Tu Rf (.edge o)) 0 i q p a c =
        sgn (upar i p * (upar i p + upar i q)) •
          (cutShape Tu Rf (PpF) (unitConjF (impl.edgeΦ o a c) mR) (cutSigOut Tu Rf (.edge o)) 0 i p q a c *
            cutParPow Tu Rf (PpF) parF (upar i p + upar i q) (cutSigOut Tu Rf (.edge o)) a c *
              cutRoleF Tu Rf (PpF) (.edge o) h a c)
  hmEvenField : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (r : Fin Lf.period)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.evenField r)))) i p q (a c : J₀),
    cutShape Tu Rf (PpF) (unitConjF (impl.evenFieldL r a c) mL) (cutSigOut Tu Rf (.evenField r)) 0 i p q a c *
        cutRoleF Tu Rf (PpF) (.evenField r) h a c =
      cutRoleF Tu Rf (PpF) (.evenField r) h a c *
        (cutParPow Tu Rf (PpF) parF (upar i p + upar i q) (cutSigIn Tu Rf (.evenField r)) a c *
            cutShape Tu Rf (PpF) mL (cutSigIn Tu Rf (.evenField r)) 1 i p q a c) ∧
    cutShape Tu Rf (PpF) (unitConjF (impl.evenFieldR r a c) mR) (cutSigOut Tu Rf (.evenField r)) 0 i p q a c *
        cutRoleF Tu Rf (PpF) (.evenField r) h a c =
      cutRoleF Tu Rf (PpF) (.evenField r) h a c * cutShape Tu Rf (PpF) mR (cutSigIn Tu Rf (.evenField r)) 1 i p q a c
  hmOddField : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (r : Fin Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.oddField r o)))) i p q (a c : J₀),
    cutShape Tu Rf (PpF) (unitConjF (impl.oddFieldL r o a c) mL) (cutSigOut Tu Rf (.oddField r o)) 0 i p q a c *
        cutRoleF Tu Rf (PpF) (.oddField r o) h a c =
      cutRoleF Tu Rf (PpF) (.oddField r o) h a c *
        (cutParPow Tu Rf (PpF) parF (upar i p + upar i q) (cutSigIn Tu Rf (.oddField r o)) a c *
            cutShape Tu Rf (PpF) mL (cutSigIn Tu Rf (.oddField r o)) 1 i p q a c) ∧
    cutShape Tu Rf (PpF) (unitConjF (impl.oddFieldR r o a c) mR) (cutSigOut Tu Rf (.oddField r o)) 0 i p q a c *
        cutRoleF Tu Rf (PpF) (.oddField r o) h a c =
      cutRoleF Tu Rf (PpF) (.oddField r o) h a c * cutShape Tu Rf (PpF) mR (cutSigIn Tu Rf (.oddField r o)) 1 i p q a c
  hmOddLeaf : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (r : Fin Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.oddLeaf r o)))) i p q (a c : J₀),
    cutRoleF Tu Rf (PpF) (.oddLeaf r o) h a c *
        (cutParPow Tu Rf (PpF) parF (upar i p + upar i q) (cutSigIn Tu Rf (.oddLeaf r o)) a c *
          cutShape Tu Rf (PpF) (unitConjF (impl.oddLeaf r o a c) mL) (cutSigIn Tu Rf (.oddLeaf r o)) 1 i p q a c) =
      cutRoleF Tu Rf (PpF) (.oddLeaf r o) h a c * cutShape Tu Rf (PpF) mR (cutSigIn Tu Rf (.oddLeaf r o)) 1 i p q a c
  hmExch : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (ℓ : LineLetter Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.exch ℓ o)))) i p q (a c : J₀),
    cutShape Tu Rf (PpF) (unitConjF (impl.exchL ℓ o a c) mL) (cutSigOut Tu Rf (.exch ℓ o)) 0 i p q a c *
        cutRoleF Tu Rf (PpF) (.exch ℓ o) h a c =
      cutRoleF Tu Rf (PpF) (.exch ℓ o) h a c *
        (cutParPow Tu Rf (PpF) parF (upar i p + upar i q) (cutSigIn Tu Rf (.exch ℓ o)) a c *
            cutShape Tu Rf (PpF) mL (cutSigIn Tu Rf (.exch ℓ o)) 1 i p q a c) ∧
    cutShape Tu Rf (PpF) (unitConjF (impl.exchR ℓ o a c) mR) (cutSigOut Tu Rf (.exch ℓ o)) 0 i p q a c *
        cutRoleF Tu Rf (PpF) (.exch ℓ o) h a c =
      cutRoleF Tu Rf (PpF) (.exch ℓ o) h a c *
        (cutParPow Tu Rf (PpF) parF (upar i p + upar i q) (cutSigIn Tu Rf (.exch ℓ o)) a c *
            cutShape Tu Rf (PpF) mR (cutSigIn Tu Rf (.exch ℓ o)) 1 i p q a c)
  hmBlock : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (w : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.block w)))) i p q (a c : J₀),
    cutShape Tu Rf (PpF) mL (cutSigOut Tu Rf (.block w)) ((physRoles Tu Rf).words w).length i p q a c *
      cutRoleF Tu Rf (PpF) (.block w) h a c =
        cutRoleF Tu Rf (PpF) (.block w) h a c * cutShape Tu Rf (PpF) mL (cutSigIn Tu Rf (.block w)) 0 i p q a c ∧
      cutShape Tu Rf (PpF) mR (cutSigOut Tu Rf (.block w)) ((physRoles Tu Rf).words w).length i p q a c *
        cutRoleF Tu Rf (PpF) (.block w) h a c =
        cutRoleF Tu Rf (PpF) (.block w) h a c * cutShape Tu Rf (PpF) mR (cutSigIn Tu Rf (.block w)) 0 i p q a c
  -- the pure bends of `A`, `X` and its dual carry the units of their first leg to the transposed units of their
  -- second (Lemma 17.27: a pure cup has entry `[J(a) = rev c]`), at every record field
  hmBend : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (x : CompiledLetter Lf.period),
    ActsOn x →
    ∀ i p q (l m : J₀),
    mL (someL (physLetterT Tu Rf) ((physRoles Tu Rf).letter (CompiledLetter.dualL x))) i p q l m *
        cupKB (physRoles Tu Rf) (PpF).fibre (physLetterT Tu Rf) (cutLB Tu Rf) x l m =
        cupKB (physRoles Tu Rf) (PpF).fibre (physLetterT Tu Rf) (cutLB Tu Rf) x l m *
          (mR (someL (physLetterT Tu Rf) ((physRoles Tu Rf).letter x)) i p q m l)ᵀ ∧
      mR (someL (physLetterT Tu Rf) ((physRoles Tu Rf).letter (CompiledLetter.dualL x))) i p q l m *
        cupKB (physRoles Tu Rf) (PpF).fibre (physLetterT Tu Rf) (cutLB Tu Rf) x l m =
        cupKB (physRoles Tu Rf) (PpF).fibre (physLetterT Tu Rf) (cutLB Tu Rf) x l m *
          (mL (someL (physLetterT Tu Rf) ((physRoles Tu Rf).letter x)) i p q m l)ᵀ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

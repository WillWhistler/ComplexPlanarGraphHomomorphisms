module

public import SymPlGH.Evaluation.Ordinary.Record.PhysAvgConds
public import SymPlGH.Evaluation.Ordinary.Record.PhysBlockHostZ
public import SymPlGH.Evaluation.Ordinary.Record.PhysGaugeConds
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CutGaugeTags
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelLoopBar
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GaugeGradeOps
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGaugeData
public import SymPlGH.Evaluation.Ordinary.Record.Assembly
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZBends
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreCode
public import SymPlGH.Evaluation.Symmetric.ReadingSub
public import SymPlGH.Evaluation.Ordinary.Record.PhysWordGen
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupStandardKron
public import SymPlGH.Evaluation.Ordinary.Record.Strands.WordMapKron
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GateImpls
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MultResolution
public import SymPlGH.Evaluation.Ordinary.Record.GeneratedProduct
public import SymPlGH.Evaluation.Ordinary.Record.GeneratedSwap
public import SymPlGH.Evaluation.Ordinary.Record.GeneratedAdjoint
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GateImplsKeys
public import SymPlGH.Evaluation.Ordinary.FibreLineAlpha
public import SymPlGH.Evaluation.Ordinary.FibreStarAction
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GradedPin
public import SymPlGH.Evaluation.Ordinary.FermionPairNeutralAlg
public import SymPlGH.Algebra.SuperStar.MatrixChartTrivial

@[expose] public section

attribute [local simp] Function.swap

/-!
# The inputs of the records assembly at the cut

See Lemmas 17.27 and 17.19.

The maps of the record palette the assembly at the cut reads (`CutPalData`): the coupon maps at refined tags (`gRZf`,
independent of the record field), the cups of the letters, the code maps, the controlled projectors, the cup of the loop
average and zero maps of the letters; they generate the palette of the assembly (`cutPalB`, with its code maps `cutOpsB`
and letter bends `cutLB`), finitely many generators (`CutGenIdx`), and the coupon maps at refined tags over every record
field are among them (`gRZ_rRealB`). The inputs of the records assembly at the cut for the tags `T` of the record tables
(`CutRecordCore`): the plain palette of the record on a regular fibre of that palette, with the opened points of its
code letter and the literal code maps, the lines, the tags of the letters, the blocks of the neutral algebra with their
matrix units (on the typed `X` resolving its read projection), the standard cups, the controlled projectors, the laws of
the coupon maps at the grade readers of the fibre (the sums of the tags of a grade, `tagGradeSum`, at positions:
`cutGrade`; Lemma 17.27), the laws of the matrix units at the coupon
maps and at the pure bends, and the loop average at a label, every fact an identity on finitely many tables; with the
finitely many tables of the fibre the assembly reads algebraic (`CutRecordInputs`, Theorem 17.1).
The records assembly at
the cut (`CutAssemblyStatement`) gives every presentation of the normal form with record tags and these inputs a typed
record evaluation; with it the records input of the frontier follows from the inputs at the cut (`RecordsFromCut`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity ZChart recordZPalette recordZCodeOps recordZLetterBends
  zIdxS codeFree_ofList)
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open SymPlGH.Evaluation.Symmetric (subPalette)
open Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)
open scoped Matrix Kronecker

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}

variable (Lf hdiag scale frt hr₀ hrh₀ hW₀) in
/-- The record palette at refined tags of a chart of the record code letter. -/
abbrev cutPal
    (Z : ZChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)) :
    Alphabet (PLetter Lf.period) :=
  recordZPalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) Z

/-- The palette letter of the letter of the record tables of a compiled letter. -/
abbrev cutL (x : CompiledLetter Lf.period) : PLetter Lf.period :=
  some ((compiledLetterIdx Lf.period).symm (compiledLetterIdx Lf.period x))

/-- The palette letter of `A` in the physical record tables. -/
abbrev cutA (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra)) : PLetter Lf.period :=
  someL (physLetterT T R) ((physRoles T R).letter .even)

/-- The input word of the coupon of a role of the physical record tables. -/
abbrev cutSigIn (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra))
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) :
    List (Fin (physTables T R).letters) :=
  (physTables T R).signature.input ((physRoles T R).coupon k)

/-- The output word of the coupon of a role of the physical record tables. -/
abbrev cutSigOut (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra))
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) :
    List (Fin (physTables T R).letters) :=
  (physTables T R).signature.output ((physRoles T R).coupon k)

/-- The palette letter of a letter of the record tables, independent of the record field. -/
abbrev cutLt {N : ℕ} : Fin (Fintype.card (CompiledLetter N)) → PLetter N :=
  someL (compiledLetterIdx N).symm

variable (Lf hdiag scale frt hr₀ hrh₀ hW₀) in
/-- The signature of the physical record tables, independent of the record field. -/
abbrev cutSig₀ : CouponSignature (Fintype.card (CompiledLetter Lf.period)) :=
  presSignature Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (Subtype.val : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀ → List (LineLetter Lf.period))

variable (Lf hdiag scale frt hr₀ hrh₀ hW₀) in
/-- The signature of the physical record tables with their readers, independent of the record field. -/
abbrev cutSig : CouponSignature (Fintype.card (CompiledLetter Lf.period)) :=
  withReaders (cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀)

variable (Lf hdiag scale frt hr₀ hrh₀ hW₀) in
/-- The role of a coupon of the physical record tables, independent of the record field. -/
abbrev cutRole (c : Fin (cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).coupons) :
    CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) :=
  (presRoleIdx Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)).symm c

variable (Lf hdiag scale frt hr₀ hrh₀ hW₀) in
/-- **The coupon maps at refined tags, independent of the record field**: the maps of the palette with field lines on
the states of the presented matrices of the roles, reindexed to the coordinates of the record at refined tags. -/
def gRZf (Z : ZChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (c : Fin (cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).coupons) :
    Mat (cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ Z).dim
      (ofList cutLt ((cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).input c))
      (ofList cutLt ((cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).output c)) :=
  (stateGenMat (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) cutLt
      (presDim Lf.period (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀)) (physLetterIdx Lf hdiag scale frt hr₀ hrh₀ hW₀)
      ((cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).input c) ((cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).output c)
      (physPres Lf hdiag scale frt hr₀ hrh₀ hW₀ (cutRole Lf hdiag scale frt hr₀ hrh₀ hW₀ c))).1.submatrix
    (zIdxS Z (ofList cutLt ((cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).output c))
      (codeFree_ofList (compiledLetterIdx Lf.period).symm _))
    (zIdxS Z (ofList cutLt ((cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).input c))
      (codeFree_ofList (compiledLetterIdx Lf.period).symm _))

variable (Lf hdiag scale frt hr₀ hrh₀ hW₀) in
/-- **The roles of the physical record tables without matrices**: the letters, coupons and words of the roles over the
coefficient field, independent of the record field. -/
abbrev cutRoles₀ :=
  presRoles P.field (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (Subtype.val : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀ → List (LineLetter Lf.period)) (fun _ => 0) (fun _ => 1)
    (fun _ _ => 1) (fun _ => Fin.sum_univ_one _)

variable (Lf hdiag scale frt hr₀ hrh₀ hW₀) in
/-- **The maps of the record palette read by the assembly at the cut**: the chart of the record code letter and the
normalizations of the code maps, the controlled projectors of the letters with their scales, the read projections of
the letters, the identity on the lines (a line keeps its word with the line projection, Lemma 17.27), and the cup of
the loop average, each a map of the record palette, and the coupon maps at refined tags ray-realized and sandwiched by
the read projections of their words (`wordMapOf`; for a role `h : S → T` the matrix `i_T h i_S^*` between the whole
words, supported on `p_S, p_T`); the chart has algebraic entries, and its projection is a multiple of a
compressed library diagram (as the centre projection of the strand is, `statePZ_hPz`). -/
structure CutPalData : Type 1 where
  Z : ZChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
  cCopy : ℂ
  cCounit : ℂ
  RQ : ∀ x : Fin (Fintype.card (CompiledLetter Lf.period)),
    Mat (cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ Z).dim (.letter (cutLt x)) (.tensor codeLetter (.letter (cutLt x)))
  h_rq : ∀ x, RReal (F := cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ Z) (RQ x)
  rqScale : Fin (Fintype.card (CompiledLetter Lf.period)) → ℂ
  Ab : Word (PLetter Lf.period)
  Aw : Word (PLetter Lf.period)
  ω : Mat (cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ Z).dim .empty (.tensor Ab Aw)
  hω : RReal (F := cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ Z) ω
  hgRZf : ∀ c, RoleParity (cutRole Lf hdiag scale frt hr₀ hrh₀ hW₀ c) →
    RReal (F := cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ Z) (gRZf Lf hdiag scale frt hr₀ hrh₀ hW₀ Z c)
  hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a)
  hPz : ∃ (F : Diagram (libAlphabet (classLibrary Lf)).Gen
      (Palette.rL (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (Word.letter (some CompiledLetter.even : Palette.PLetter Lf.period)))
      (Palette.rL (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (Word.letter (some CompiledLetter.even : Palette.PLetter Lf.period)))) (c : ℂ),
    Z.proj.1 = c • ((Palette.libChartX (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) Z.proj
        (Word.letter (some CompiledLetter.even : Palette.PLetter Lf.period)))ᴴ *
      Palette.libRead (classLibrary Lf) F * Palette.libChartX (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) Z.proj
          (Word.letter (some CompiledLetter.even : Palette.PLetter Lf.period)))
  RP : ∀ x : Fin (Fintype.card (CompiledLetter Lf.period)),
    Mat (cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ Z).dim (.letter (cutLt x)) (.letter (cutLt x))
  hRP : ∀ x, RReal (F := cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ Z) (RP x)
  hRPline : ∀ ℓ : LineLetter Lf.period, RP (compiledLetterIdx Lf.period (CompiledLetter.ofLine ℓ)) = 1
  hgRP : ∀ c, RoleParity (cutRole Lf hdiag scale frt hr₀ hrh₀ hW₀ c) →
    gRZf Lf hdiag scale frt hr₀ hrh₀ hW₀ Z c *
        wordMapOf cutLt RP ((cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).input c) =
      gRZf Lf hdiag scale frt hr₀ hrh₀ hW₀ Z c ∧
    wordMapOf cutLt RP ((cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).output c) *
        gRZf Lf hdiag scale frt hr₀ hrh₀ hW₀ Z c =
      gRZf Lf hdiag scale frt hr₀ hrh₀ hW₀ Z c

variable (Lf hdiag scale frt hr₀ hrh₀ hW₀) in
/-- **The generators of the record palette read by the assembly at the cut**: the coupon maps at refined tags, the cups
of the letters, the code maps, the controlled projectors, the cup of the loop average, a zero map from each letter and
the read projections of the letters. -/
inductive CutGenIdx : Type
  | coupon (c : Fin (cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).coupons)
  | cup (x : CompiledLetter Lf.period)
  | copy
  | counit
  | crossKK
  | crossKY (y : CompiledLetter Lf.period)
  | reader (x : Fin (Fintype.card (CompiledLetter Lf.period)))
  | loop
  | zero (y : PLetter Lf.period)
  | proj (x : Fin (Fintype.card (CompiledLetter Lf.period)))

/-- The source word of a generator. -/
def CutGenIdx.src :
    CutGenIdx Lf hdiag scale frt hr₀ hrh₀ hW₀ → Word (PLetter Lf.period)
  | .coupon c => ofList cutLt ((cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).input c)
  | .cup _ => .empty
  | .copy => codeLetter
  | .counit => codeLetter
  | .crossKK => .tensor codeLetter codeLetter
  | .crossKY y => .tensor codeLetter (.letter (some y))
  | .reader x => .letter (cutLt x)
  | .loop => .empty
  | .zero y => .letter y
  | .proj x => .letter (cutLt x)

/-- The target word of a generator. -/
def CutGenIdx.tgt (Ab Aw : Word (PLetter Lf.period)) :
    CutGenIdx Lf hdiag scale frt hr₀ hrh₀ hW₀ → Word (PLetter Lf.period)
  | .coupon c => ofList cutLt ((cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).output c)
  | .cup x => ofList cutLt [compiledLetterIdx Lf.period (CompiledLetter.dualL x), compiledLetterIdx Lf.period x]
  | .copy => .tensor codeLetter codeLetter
  | .counit => .empty
  | .crossKK => .tensor codeLetter codeLetter
  | .crossKY y => .tensor (.letter (some y)) codeLetter
  | .reader x => .tensor codeLetter (.letter (cutLt x))
  | .loop => .tensor Ab Aw
  | .zero _ => .empty
  | .proj x => .letter (cutLt x)

/-- The generators as a sum of finite types. -/
def CutGenIdx.toSum :
    CutGenIdx Lf hdiag scale frt hr₀ hrh₀ hW₀ →
      Fin (cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).coupons ⊕ CompiledLetter Lf.period ⊕ (Unit ⊕ Unit ⊕ Unit) ⊕
        CompiledLetter Lf.period ⊕ Fin (Fintype.card (CompiledLetter Lf.period)) ⊕ Unit ⊕ PLetter Lf.period ⊕
          Fin (Fintype.card (CompiledLetter Lf.period))
  | .coupon c => .inl c
  | .cup x => .inr (.inl x)
  | .copy => .inr (.inr (.inl (.inl ())))
  | .counit => .inr (.inr (.inl (.inr (.inl ()))))
  | .crossKK => .inr (.inr (.inl (.inr (.inr ()))))
  | .crossKY y => .inr (.inr (.inr (.inl y)))
  | .reader x => .inr (.inr (.inr (.inr (.inl x))))
  | .loop => .inr (.inr (.inr (.inr (.inr (.inl ())))))
  | .zero y => .inr (.inr (.inr (.inr (.inr (.inr (.inl y))))))
  | .proj x => .inr (.inr (.inr (.inr (.inr (.inr (.inr x))))))

/-- The generators from the sum of finite types. -/
def CutGenIdx.ofSum :
    (Fin (cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).coupons ⊕ CompiledLetter Lf.period ⊕ (Unit ⊕ Unit ⊕ Unit) ⊕
        CompiledLetter Lf.period ⊕ Fin (Fintype.card (CompiledLetter Lf.period)) ⊕ Unit ⊕ PLetter Lf.period ⊕
          Fin (Fintype.card (CompiledLetter Lf.period))) →
      CutGenIdx Lf hdiag scale frt hr₀ hrh₀ hW₀
  | .inl c => .coupon c
  | .inr (.inl x) => .cup x
  | .inr (.inr (.inl (.inl ()))) => .copy
  | .inr (.inr (.inl (.inr (.inl ())))) => .counit
  | .inr (.inr (.inl (.inr (.inr ())))) => .crossKK
  | .inr (.inr (.inr (.inl y))) => .crossKY y
  | .inr (.inr (.inr (.inr (.inl x)))) => .reader x
  | .inr (.inr (.inr (.inr (.inr (.inl ()))))) => .loop
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl y)))))) => .zero y
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))) => .proj x

/-- Converting a generator index to the sum type and back recovers it. -/
theorem CutGenIdx.ofSum_toSum (g : CutGenIdx Lf hdiag scale frt hr₀ hrh₀ hW₀) : CutGenIdx.ofSum g.toSum = g := by
  cases g <;> rfl

/-- The generators are finitely many. -/
instance CutGenIdx.finite : Finite (CutGenIdx Lf hdiag scale frt hr₀ hrh₀ hW₀) :=
  Finite.of_injective _ (Function.LeftInverse.injective CutGenIdx.ofSum_toSum)

/-- The generators as a finite type. -/
noncomputable instance CutGenIdx.fintype : Fintype (CutGenIdx Lf hdiag scale frt hr₀ hrh₀ hW₀) :=
  Fintype.ofFinite _

open Classical in
/-- **The reading of a generator** as a map of the record palette. -/
def cutGenRead [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀) :
    ∀ g : CutGenIdx Lf hdiag scale frt hr₀ hrh₀ hW₀,
      (cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ pd.Z).homSpan g.src (g.tgt pd.Ab pd.Aw)
  | .coupon c => if h : RoleParity (cutRole Lf hdiag scale frt hr₀ hrh₀ hW₀ c) then
      ⟨gRZf Lf hdiag scale frt hr₀ hrh₀ hW₀ pd.Z c, (pd.hgRZf c h).mem⟩ else 0
  | .cup x => ⟨(recordZLetterBends (cutRoles₀ Lf hdiag scale frt hr₀ hrh₀ hW₀) (compiledLetterIdx Lf.period).symm
      (fun x => (compiledLetterIdx Lf.period).symm_apply_apply x) pd.Z).cupF x,
      ((recordZLetterBends (cutRoles₀ Lf hdiag scale frt hr₀ hrh₀ hW₀) (compiledLetterIdx Lf.period).symm
        (fun x => (compiledLetterIdx Lf.period).symm_apply_apply x) pd.Z).cupF_real x).mem⟩
  | .copy => (recordZCodeOps (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) pd.Z pd.cCopy pd.cCounit).copyH
  | .counit => (recordZCodeOps (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) pd.Z pd.cCopy pd.cCounit).counitH
  | .crossKK => (recordZCodeOps (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) pd.Z pd.cCopy pd.cCounit).crossKKH
  | .crossKY y => (recordZCodeOps (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) pd.Z pd.cCopy pd.cCounit).crossKYH y
  | .reader x => ⟨pd.RQ x, (pd.h_rq x).mem⟩
  | .loop => ⟨pd.ω, pd.hω.mem⟩
  | .zero _ => 0
  | .proj x => ⟨pd.RP x, (pd.hRP x).mem⟩

/-- The generators of the record palette read by the assembly at the cut between two words. -/
abbrev CutGen (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀) (X Y : Word (PLetter Lf.period)) : Type :=
  {g : CutGenIdx Lf hdiag scale frt hr₀ hrh₀ hW₀ // g.src = X ∧ g.tgt pd.Ab pd.Aw = Y}

/-- The reading of a generator between two words. -/
def cutGen [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀) {X Y : Word (PLetter Lf.period)}
    (g : CutGen pd X Y) : (cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ pd.Z).homSpan X Y := by
  obtain ⟨g, rfl, rfl⟩ := g
  exact cutGenRead pd g

/-- **The record palette of the assembly at the cut** (Lemma 17.26): the record palette at refined tags generated by
the finitely many maps the assembly reads. -/
def cutPalB [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀) : Alphabet (PLetter Lf.period) :=
  subPalette (cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ pd.Z) (CutGen pd) (cutGen pd)

namespace CutPalData

variable [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)

/-- The controlled projectors are maps of the palette of the assembly. -/
theorem RQ_memB (x : Fin (Fintype.card (CompiledLetter Lf.period))) :
    pd.RQ x ∈ (cutPalB pd).homSpan (.letter (cutLt x)) (.tensor codeLetter (.letter (cutLt x))) :=
  (cutPalB pd).read_mem (.gen ⟨.reader x, rfl, rfl⟩)

/-- The cup of the loop average is a map of the palette of the assembly. -/
theorem ω_memB : pd.ω ∈ (cutPalB pd).homSpan .empty (.tensor pd.Ab pd.Aw) :=
  (cutPalB pd).read_mem (.gen ⟨.loop, rfl, rfl⟩)

/-- **The support control of a letter** (Lemma 17.27): the controlled projector divided by its scale. -/
def RQl (x : Fin (Fintype.card (CompiledLetter Lf.period))) :
    Mat (cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ pd.Z).dim (.letter (cutLt x))
      (.tensor codeLetter (.letter (cutLt x))) :=
  (pd.rqScale x)⁻¹ • pd.RQ x

/-- The support controls are maps of the palette of the assembly. -/
theorem RQl_memB (x : Fin (Fintype.card (CompiledLetter Lf.period))) :
    pd.RQl x ∈ (cutPalB pd).homSpan (.letter (cutLt x)) (.tensor codeLetter (.letter (cutLt x))) :=
  Submodule.smul_mem _ _ (pd.RQ_memB x)

/-- The read projections are maps of the palette of the assembly. -/
theorem RP_memB (x : Fin (Fintype.card (CompiledLetter Lf.period))) :
    pd.RP x ∈ (cutPalB pd).homSpan (.letter (cutLt x)) (.letter (cutLt x)) :=
  (cutPalB pd).read_mem (.gen ⟨.proj x, rfl, rfl⟩)

end CutPalData

/-- **The code maps of the palette of the assembly at the cut**: the copy, the counit and the passages of the code. -/
def cutOpsB [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀) : CodeOps (cutPalB pd) where
  copy := (cutPalB pd).read' (.gen ⟨.copy, rfl, rfl⟩)
  counit := (cutPalB pd).read' (.gen ⟨.counit, rfl, rfl⟩)
  crossKK := (cutPalB pd).read' (.gen ⟨.crossKK, rfl, rfl⟩)
  crossKY y := (cutPalB pd).read' (.gen ⟨.crossKY y, rfl, rfl⟩)
  copy_real := RReal.of_diagram _
  counit_real := RReal.of_diagram _
  crossKK_real := RReal.of_diagram _
  crossKY_real _ := RReal.of_diagram _

/-- **The letter bends of the palette of the assembly at the cut** on the physical record tables. -/
def cutLB [NeZero Lf.period] {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀}
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) :
    LetterBends (physRoles T R) (cutPalB pd) (physLetterT T R) where
  cupF x := (cutPalB pd).read' (.gen ⟨.cup x, rfl, rfl⟩)
  cupF_real _ := RReal.of_diagram _

/-- **The coupon maps at refined tags over a record field are the ones independent of the record field.** -/
theorem gRZ_eq_gRZf [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra))
    (Z : ZChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (c : Fin (physTables T R).signature.coupons) (h : RoleParity (physRoleOf T R c)) :
    gRZ T R Z c h = gRZf Lf hdiag scale frt hr₀ hrh₀ hW₀ Z c := by
  unfold gRZ gRZf
  have e : physMatC T R c = physPres Lf hdiag scale frt hr₀ hrh₀ hW₀ (physRoleOf T R c) := physTables_mat_map T R c
  rw [e]
  rfl

/-- The reading of the generator of a coupon of correct parity is its coupon map at refined tags. -/
theorem cutGenRead_coupon [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (c : Fin (cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).coupons)
    (h : RoleParity (cutRole Lf hdiag scale frt hr₀ hrh₀ hW₀ c)) :
    (cutGenRead pd (.coupon c)).1 = gRZf Lf hdiag scale frt hr₀ hrh₀ hW₀ pd.Z c := by
  unfold cutGenRead
  simp only [h, dite_true]
  rfl

/-- **The coupon maps at refined tags are ray-realized in the palette of the assembly**: they are its generators. -/
theorem gRZ_rRealB [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra)) (c : Fin (physTables T R).signature.coupons)
    (h : RoleParity (physRoleOf T R c)) : RReal (F := cutPalB pd) (gRZ T R pd.Z c h) :=
  ⟨1, .gen ⟨.coupon c, rfl, rfl⟩, ((gRZ_eq_gRZf T R pd.Z c h).trans (cutGenRead_coupon pd c h).symm).trans
    (one_smul ℂ _).symm⟩

/-- **A matrix unit at one position of a word of record letters in the fibre** (Lemma 17.19): the operator at the
position of the given family of the letters, beside the identities of the other letters (`shapeAt`). -/
abbrev cutShape (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra)) {F : Alphabet (PLetter Lf.period)}
    {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
    {reader : ∀ W : Word (PLetter Lf.period), Set (Mat F.dim W W)} {Rg : RegularFibre F J₀}
    (Pp : PlainPalette Rg line neutral evenSort reader)
    {Blk : Type} {B : ℕ}
    (mF : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ a b : J₀,
      Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ)
    (w : List (Fin (physTables T R).letters)) (k : ℕ) (i : Blk) (p q : Fin B) (a c : J₀) :
    Matrix (Pp.fibre.Idx (ofList (someL (physLetterT T R)) w) a c)
      (Pp.fibre.Idx (ofList (someL (physLetterT T R)) w) a c) ℂ :=
  shapeAt Pp.fibre (someL (physLetterT T R)) (fun x a b => mF (someL (physLetterT T R) x) i p q a b) w k a c

/-- The fibre of the coupon map at refined tags of a role. -/
abbrev cutRoleF [NeZero Lf.period] {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀}
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
    {reader : ∀ W : Word (PLetter Lf.period), Set (Mat (cutPalB pd).dim W W)} {Rg : RegularFibre (cutPalB pd) J₀}
    (Pp : PlainPalette Rg line neutral evenSort reader)
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon k))) (a c : J₀) :
    Matrix (Pp.fibre.Idx (ofList (someL (physLetterT T R)) (cutSigOut T R k)) a c)
      (Pp.fibre.Idx (ofList (someL (physLetterT T R)) (cutSigIn T R k)) a c) ℂ :=
  Pp.fibre.map ⟨gRZ T R pd.Z ((physRoles T R).coupon k) h, (gRZ_rRealB pd T R _ h).mem⟩ a c


/-- **A power of the parity operator of the letter at the head of a word of record letters in the fibre**: the
diagonal sign `(-1)^(e · par)` of the grading of the head letter beside the identity of the rest of the word, the
identity at `e = 0` and the parity operator of the letter at `e = 1`. -/
abbrev cutParPow (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra)) {F : Alphabet (PLetter Lf.period)}
    {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
    {reader : ∀ W : Word (PLetter Lf.period), Set (Mat F.dim W W)} {Rg : RegularFibre F J₀}
    (Pp : PlainPalette Rg line neutral evenSort reader) (par : ∀ W a b, Rg.Idx W a b → ZMod 2) (e : ZMod 2)
    (w : List (Fin (physTables T R).letters)) (a c : J₀) :
    Matrix (Pp.fibre.Idx (ofList (someL (physLetterT T R)) w) a c)
      (Pp.fibre.Idx (ofList (someL (physLetterT T R)) w) a c) ℂ :=
  shapeAt Pp.fibre (someL (physLetterT T R))
    (fun x a b => gradingOp fun s : Rg.Idx (.letter (someL (physLetterT T R) x)) a b => e * par _ a b s) w 0 a c

/-- **The identity at every position of a word is the identity.** -/
theorem shapeAt_one {L' : Type} {F' : Alphabet L'} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
    {line neutral evenSort : L' → Prop} {reader : ∀ W : Word L', Set (Mat F'.dim W W)}
    (Φ : LabelledSuperFibre F' J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L') :
    ∀ (u : List (Fin n)) (m : ℕ) (a c : J₀),
      shapeAt Φ σ (fun x a b => (1 : Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ)) u m a c = 1
  | [], _, _, _ => rfl
  | x :: u, 0, a, c => by
    have e : relKron Φ (fun a b => (1 : Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ))
        (fun a b => (1 : Matrix (Φ.Idx (ofList σ u) a b) (Φ.Idx (ofList σ u) a b) ℂ)) a c = 1 := by
      simp only [relKron, one_kronecker_one]
      exact Matrix.blockDiagonal'_one
    simp only [shapeAt]
    rw [e, Matrix.mul_one, (Φ.j_unitary _ _ a c).2]
  | x :: u, m + 1, a, c => by
    have ih : shapeAt Φ σ (fun x a b => (1 : Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ)) u m =
        fun _ _ => 1 := funext fun a => funext fun c => shapeAt_one Φ σ u m a c
    have e : relKron Φ (fun a b => (1 : Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ))
        (fun a b => (1 : Matrix (Φ.Idx (ofList σ u) a b) (Φ.Idx (ofList σ u) a b) ℂ)) a c = 1 := by
      simp only [relKron, one_kronecker_one]
      exact Matrix.blockDiagonal'_one
    simp only [shapeAt]
    rw [ih, e, Matrix.mul_one, (Φ.j_unitary _ _ a c).2]

/-- The zeroth power of the parity operator of a letter is the identity. -/
theorem cutParPow_zero (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra)) {F : Alphabet (PLetter Lf.period)}
    {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
    {reader : ∀ W : Word (PLetter Lf.period), Set (Mat F.dim W W)} {Rg : RegularFibre F J₀}
    (Pp : PlainPalette Rg line neutral evenSort reader) (par : ∀ W a b, Rg.Idx W a b → ZMod 2)
    (w : List (Fin (physTables T R).letters)) (a c : J₀) : cutParPow T R Pp par 0 w a c = 1 := by
  simp only [cutParPow, zero_mul, SymPlGH.Algebra.SuperStar.gradingOp_zero]
  exact shapeAt_one Pp.fibre _ w 0 a c

/-- On a fibre graded by zero every operator is even of the degree zero. -/
theorem unitPar_zero {m : Type} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ) :
    gradingOp (fun _ : m => (0 : ZMod 2)) * M * gradingOp (fun _ : m => (0 : ZMod 2)) = sgn ((0 : ZMod 2) + 0) • M := by
  rw [SymPlGH.Algebra.SuperStar.gradingOp_zero, add_zero, SymPlGH.Algebra.Super.sgn_zero, one_smul, Matrix.mul_one,
    Matrix.one_mul]

/-- **The edge law on even units**: with an even sign and the identity for the parity operator, the signed edge law
of the units is their plain intertwining. -/
theorem edgeLaw_even {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] {G : Matrix m n ℂ} {Sin : Matrix n n ℂ}
    {Sout Γ : Matrix m m ℂ} {s : ZMod 2} (hs : s = 0) (hΓ : Γ = 1) :
    G * Sin = sgn s • (Sout * Γ * G) ↔ Sout * G = G * Sin := by
  rw [hs, hΓ, SymPlGH.Algebra.Super.sgn_zero, one_smul, Matrix.mul_one]
  exact eq_comm

section ZeroGrading

variable {L' : Type} {F' : Alphabet L'} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Rf : RegularFibre F' Lab)

/-- On a fibre graded by zero every generated map is even. -/
theorem map_gradingZero {X Y : Word L'} (f : F'.homSpan X Y) (a b : Lab) :
    Rf.map f a b * gradingOp (fun _ : Rf.Idx X a b => (0 : ZMod 2)) =
      gradingOp (fun _ : Rf.Idx Y a b => (0 : ZMod 2)) * Rf.map f a b := by
  rw [SymPlGH.Algebra.SuperStar.gradingOp_zero, SymPlGH.Algebra.SuperStar.gradingOp_zero, Matrix.mul_one,
    Matrix.one_mul]

/-- On a fibre graded by zero the tensor structure multiplies the signs. -/
theorem J_gradingZero (X Y : Word L') (a c b : Lab) (x : Rf.Idx X a b → ℂ) (y : Rf.Idx Y b c → ℂ) (s t : ℂ)
    (hx : gradingOp (fun _ : Rf.Idx X a b => (0 : ZMod 2)) *ᵥ x = s • x)
    (hy : gradingOp (fun _ : Rf.Idx Y b c => (0 : ZMod 2)) *ᵥ y = t • y) :
    gradingOp (fun _ : Rf.Idx (.tensor X Y) a c => (0 : ZMod 2)) *ᵥ
        (Rf.J X Y a c *ᵥ relTensorVec b x y) = (s * t) • (Rf.J X Y a c *ᵥ relTensorVec b x y) := by
  rw [SymPlGH.Algebra.SuperStar.gradingOp_zero, Matrix.one_mulVec] at hx hy ⊢
  conv_lhs => rw [hx, hy, RegularFermionFibre.relTensorVec_smul_left, RegularFermionFibre.relTensorVec_smul_right,
    Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul]

end ZeroGrading

/-- **The generated product of the strand at the cut** (Lemma 17.27): the
adjoint of the copy between the right unitors, at given identifications of its words with `[A]` and `[A, A]`. -/
abbrev cutMulG [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy)))
    (hw₁ : cutSigIn T R .copy = [(physRoles T R).letter .even])
    (hw₂ : cutSigOut T R .copy = [(physRoles T R).letter .even, (physRoles T R).letter .even]) :
    (cutPalB pd).homSpan (.tensor (.letter (cutL .even)) (.letter (cutL .even))) (.letter (cutL .even)) :=
  genMul (someL (physLetterT T R)) _ _ _ hw₁ hw₂
    ⟨gRZ T R pd.Z ((physRoles T R).coupon .copy) h, (gRZ_rRealB pd T R _ h).mem⟩

/-- **The generated unit of the strand at the cut**: the root followed by the right unitor, at given identifications
of its words with `[]` and `[A]`. -/
abbrev cutUnitG [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .root)))
    (hw₀ : cutSigIn T R .root = []) (hw₁ : cutSigOut T R .root = [(physRoles T R).letter .even]) :
    (cutPalB pd).homSpan .empty (.letter (cutL .even)) :=
  genUnit (someL (physLetterT T R)) _ _ _ hw₀ hw₁
    ⟨gRZ T R pd.Z ((physRoles T R).coupon .root) h, (gRZ_rRealB pd T R _ h).mem⟩

/-- The coordinates of the letter of `A` in the palette of the assembly. -/
abbrev idxA [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀) : Type :=
  Index (cutPalB pd).dim (.letter (cutL .even))

/-- The identity of the letter of `A` in the palette of the assembly. -/
abbrev oneA [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀) :
    Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even)) := 1

/-- **The laws of a product of the strand with a unit** (for Lemma 17.27): associative, unital on both sides and
Frobenius, `m† m = (1 ⊗ m) α (m† ⊗ 1)`, as matrices. -/
def StrandLaws [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (m : (cutPalB pd).homSpan (.tensor (.letter (cutL .even)) (.letter (cutL .even))) (.letter (cutL .even)))
    (u : (cutPalB pd).homSpan .empty (.letter (cutL .even))) : Prop :=
  m.1 * (m.1 ⊗ₖ oneA pd) = m.1 * (oneA pd ⊗ₖ m.1) * ofEquiv (Equiv.prodAssoc (idxA pd) (idxA pd) (idxA pd)) ∧
    m.1 * (u.1 ⊗ₖ oneA pd) = ofEquiv (Equiv.uniqueProd (idxA pd) Unit) ∧
    m.1 * (oneA pd ⊗ₖ u.1) = ofEquiv (Equiv.prodUnique (idxA pd) Unit) ∧
    m.1ᴴ * m.1 = (oneA pd ⊗ₖ m.1) * (ofEquiv (Equiv.prodAssoc (idxA pd) (idxA pd) (idxA pd)) * (m.1ᴴ ⊗ₖ oneA pd))

/-- **The generated exchange of the strand past a line at the cut** (Lemma 17.19): the cup of the strand into the odd
letter and its dual, the exchanges of the line past both, and the adjoint cup, at given identifications of their
words. -/
abbrev cutSwapG [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (ℓ : LineLetter Lf.period) (o : Bool)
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
      [(physRoles T R).letter (.odd (!o)), (physRoles T R).letter (.line ℓ.1 ℓ.2)]) :
    (cutPalB pd).homSpan (.tensor (.letter (cutL (.line ℓ.1 ℓ.2))) (.letter (cutL .even)))
      (.tensor (.letter (cutL .even)) (.letter (cutL (.line ℓ.1 ℓ.2)))) :=
  genSwap (someL (physLetterT T R)) _ _ _ _ _ _ _ _ _ _ hc₁ hc₂ he₁ he₂ hf₁ hf₂
    ⟨gRZ T R pd.Z ((physRoles T R).coupon (.cup o)) hcu, (gRZ_rRealB pd T R _ hcu).mem⟩
    ⟨gRZ T R pd.Z ((physRoles T R).coupon (.exch ℓ o)) he, (gRZ_rRealB pd T R _ he).mem⟩
    ⟨gRZ T R pd.Z ((physRoles T R).coupon (.exch ℓ (!o))) hf, (gRZ_rRealB pd T R _ hf).mem⟩

/-- **The laws of a left action of the strand on a word** with a product and unit Lemma 17.16: a
module action, unital up to the read projection `Pr` of the word, Frobenius, `act† act = (1 ⊗ act) α (m† ⊗ 1)`, as
matrices, and absorbing `Pr`. -/
def LeftActLaws [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀) {Y : Word (PLetter Lf.period)}
    (act : (cutPalB pd).homSpan (.tensor (.letter (cutL .even)) Y) Y) (Pr : Mat (cutPalB pd).dim Y Y)
    (m : (cutPalB pd).homSpan (.tensor (.letter (cutL .even)) (.letter (cutL .even))) (.letter (cutL .even)))
    (u : (cutPalB pd).homSpan .empty (.letter (cutL .even))) : Prop :=
  act.1 * (m.1 ⊗ₖ (1 : Mat (cutPalB pd).dim Y Y)) =
      act.1 * (oneA pd ⊗ₖ act.1) * ofEquiv (Equiv.prodAssoc (idxA pd) (idxA pd) (Index (cutPalB pd).dim Y)) ∧
    act.1 * (u.1 ⊗ₖ (1 : Mat (cutPalB pd).dim Y Y)) = Pr * ofEquiv (Equiv.uniqueProd (Index (cutPalB pd).dim Y) Unit) ∧
    act.1ᴴ * act.1 = (oneA pd ⊗ₖ act.1) *
      (ofEquiv (Equiv.prodAssoc (idxA pd) (idxA pd) (Index (cutPalB pd).dim Y)) *
        (m.1ᴴ ⊗ₖ (1 : Mat (cutPalB pd).dim Y Y))) ∧
    Prᴴ * act.1 = act.1

/-- **The laws of a right action of the strand on a word** with a product and unit: a module action, unital up to
the read projection `Pr` of the word, Frobenius, `ν† ν = (ν ⊗ 1) α⁻¹ (1 ⊗ m†)`, as matrices, and absorbing `Pr`. -/
def RightActLaws [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀) {Y : Word (PLetter Lf.period)}
    (ν : (cutPalB pd).homSpan (.tensor Y (.letter (cutL .even))) Y) (Pr : Mat (cutPalB pd).dim Y Y)
    (m : (cutPalB pd).homSpan (.tensor (.letter (cutL .even)) (.letter (cutL .even))) (.letter (cutL .even)))
    (u : (cutPalB pd).homSpan .empty (.letter (cutL .even))) : Prop :=
  ν.1 * ((1 : Mat (cutPalB pd).dim Y Y) ⊗ₖ m.1) =
      ν.1 * (ν.1 ⊗ₖ oneA pd) * (ofEquiv (Equiv.prodAssoc (Index (cutPalB pd).dim Y) (idxA pd) (idxA pd)))ᴴ ∧
    ν.1 * ((1 : Mat (cutPalB pd).dim Y Y) ⊗ₖ u.1) = Pr * ofEquiv (Equiv.prodUnique (Index (cutPalB pd).dim Y) Unit) ∧
    ν.1ᴴ * ν.1 = (ν.1 ⊗ₖ oneA pd) *
      ((ofEquiv (Equiv.prodAssoc (Index (cutPalB pd).dim Y) (idxA pd) (idxA pd)))ᴴ *
        ((1 : Mat (cutPalB pd).dim Y Y) ⊗ₖ m.1ᴴ)) ∧
    Prᴴ * ν.1 = ν.1

/-- **The generated right action of the strand on an odd letter at the cut**: the adjoint of the split between the
right unitors, at given identifications of its words. -/
abbrev cutActRXG [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (o : Bool) (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o))))
    (hw₁ : cutSigIn T R (.split o) = [(physRoles T R).letter (.odd o)])
    (hw₂ : cutSigOut T R (.split o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter .even]) :
    (cutPalB pd).homSpan (.tensor (.letter (cutL (.odd o))) (.letter (cutL .even))) (.letter (cutL (.odd o))) :=
  adj12 (someL (physLetterT T R)) _ _ _ _ _ hw₁ hw₂
    ⟨gRZ T R pd.Z ((physRoles T R).coupon (.split o)) h, (gRZ_rRealB pd T R _ h).mem⟩

/-- **The generated left action of the strand on an odd letter at the cut**: the cup of the strand into the letter
and its dual contracted with the cap of the dual, between the right unitors, at given identifications of its words. -/
abbrev cutActLXG [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (o : Bool) (hcu : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o))))
    (hca : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap (!o)))))
    (h₁ : cutSigIn T R (.cup o) = [(physRoles T R).letter .even])
    (h₂ : cutSigOut T R (.cup o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.odd (!o))])
    (h₃ : cutSigIn T R (.cap (!o)) = [(physRoles T R).letter (.odd (!o)), (physRoles T R).letter (.odd o)])
    (h₄ : cutSigOut T R (.cap (!o)) = []) :
    (cutPalB pd).homSpan (.tensor (.letter (cutL .even)) (.letter (cutL (.odd o)))) (.letter (cutL (.odd o))) :=
  contract12 (someL (physLetterT T R)) _ _ _ _ _ _ _ h₁ h₂ h₃ h₄
    ⟨gRZ T R pd.Z ((physRoles T R).coupon (.cup o)) hcu, (gRZ_rRealB pd T R _ hcu).mem⟩
    ⟨gRZ T R pd.Z ((physRoles T R).coupon (.cap (!o))) hca, (gRZ_rRealB pd T R _ hca).mem⟩

/-- **The grade reader of a grade at one position of a word of record letters in the fibre**: the sums of the tags of
the grade at the letter of the position, beside the identities of the other letters (`shapeAt`). -/
abbrev cutGrade (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra)) {F : Alphabet (PLetter Lf.period)}
    {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
    {reader : ∀ W : Word (PLetter Lf.period), Set (Mat F.dim W W)} {Rg : RegularFibre F J₀}
    (Pp : PlainPalette Rg line neutral evenSort reader) {Gy : PLetter Lf.period → Type} [∀ y, Fintype (Gy y)]
    {G : Type} [DecidableEq G] (Tf : ∀ y, Gy y → ∀ a b, Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ)
    (grOf : ∀ y, Gy y → G) (h : G) (w : List (Fin (physTables T R).letters)) (k : ℕ) (a c : J₀) :
    Matrix (Pp.fibre.Idx (ofList (someL (physLetterT T R)) w) a c)
      (Pp.fibre.Idx (ofList (someL (physLetterT T R)) w) a c) ℂ :=
  shapeAt Pp.fibre (someL (physLetterT T R))
    (fun x a b => tagGradeSum Tf grOf (someL (physLetterT T R) x) h a b) w k a c

/-- **A map between words of one letter as a map of the letter**: the map between the right unitors. -/
def genLetter {L : Type} {F : Alphabet L} {n : ℕ} (σ : Fin n → L) (w₁ w₂ : List (Fin n)) (x : Fin n)
    (h₁ : w₁ = [x]) (h₂ : w₂ = [x]) (c : F.homSpan (ofList σ w₁) (ofList σ w₂)) :
    F.homSpan (.letter (σ x)) (.letter (σ x)) := by
  subst h₁ h₂
  exact ⟨(oneRead σ x).1 * (c.1 * (RegularFibre.unitRInv (.letter (σ x))).1),
    F.comp_mem (F.comp_mem (RegularFibre.unitRInv _).2 c.2) (oneRead σ x).2⟩

/-- **The generated edge of an odd letter at the cut**, as a map of the letter, at given identifications of its
words. -/
abbrev cutEdgeG [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (o : Bool) (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.edge o))))
    (he₁ : cutSigIn T R (.edge o) = [(physRoles T R).letter (.odd o)])
    (he₂ : cutSigOut T R (.edge o) = [(physRoles T R).letter (.odd o)]) :
    (cutPalB pd).homSpan (.letter (cutL (.odd o))) (.letter (cutL (.odd o))) :=
  genLetter (someL (physLetterT T R)) _ _ _ he₁ he₂
    ⟨gRZ T R pd.Z ((physRoles T R).coupon (.edge o)) h, (gRZ_rRealB pd T R _ h).mem⟩

/-- **The fibre identities of the edges for an odd generator of the strand** (Lemma 17.20): the left multiplication by
`v o a` passes the edge of the odd letter as the right multiplication by the generator after the grading of the
letter, and the right multiplication by `v' o c` as the left multiplication by the generator after the grading, on
`X(a, c)`. -/
def CutQEdgeLaws [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
    (Rg : RegularFibre (cutPalB pd) J₀) (par : ∀ W a b, Rg.Idx W a b → ZMod 2)
    (u : ∀ a : J₀, Rg.Idx (.letter (cutL .even)) a a → ℂ)
    (v v' : Bool → ∀ a : J₀, Rg.Idx (.letter (cutL .even)) a a → ℂ) : Prop :=
  ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (o : Bool)
    (he : RoleParity (physRoleOf T R ((physRoles T R).coupon (.edge o))))
    (he₁ : cutSigIn T R (.edge o) = [(physRoles T R).letter (.odd o)])
    (he₂ : cutSigOut T R (.edge o) = [(physRoles T R).letter (.odd o)])
    (hs : RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o))))
    (hs₁ : cutSigIn T R (.split o) = [(physRoles T R).letter (.odd o)])
    (hs₂ : cutSigOut T R (.split o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter .even])
    (hcu : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o))))
    (hca : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap (!o)))))
    (h₁ : cutSigIn T R (.cup o) = [(physRoles T R).letter .even])
    (h₂ : cutSigOut T R (.cup o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.odd (!o))])
    (h₃ : cutSigIn T R (.cap (!o)) = [(physRoles T R).letter (.odd (!o)), (physRoles T R).letter (.odd o)])
    (h₄ : cutSigOut T R (.cap (!o)) = []) (a c : J₀),
    Rg.leftMulMat (cutActLXG pd T R o hcu hca h₁ h₂ h₃ h₄) (v o a) c * Rg.map (cutEdgeG pd T R o he he₁ he₂) a c =
        Rg.map (cutEdgeG pd T R o he he₁ he₂) a c * (Rg.rightMulMat (cutActRXG pd T R o hs hs₁ hs₂) (u c) a *
          gradingOp (par (.letter (cutL (.odd o))) a c)) ∧
      Rg.rightMulMat (cutActRXG pd T R o hs hs₁ hs₂) (v' o c) a * Rg.map (cutEdgeG pd T R o he he₁ he₂) a c =
        Rg.map (cutEdgeG pd T R o he he₁ he₂) a c * (Rg.leftMulMat (cutActLXG pd T R o hcu hca h₁ h₂ h₃ h₄) (u a) c *
          gradingOp (par (.letter (cutL (.odd o))) a c))

/-- **The laws of a twist vector of the odd generator at the edges** (Lemma 17.20 and its proof: the maps
`Ψ` and `Φ` reverse products with the sign of the parities, so they carry the odd central involution to an odd
central element squaring to minus the unit): odd, central on the neutral fibre (the range of the
reader of the unit grade), squaring to minus the unit and of the trivial tag grade. -/
def CutQEdgeVecLaws [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
    (Rg : RegularFibre (cutPalB pd) J₀) (par : ∀ W a b, Rg.Idx W a b → ZMod 2)
    {Gy : PLetter Lf.period → Type} [∀ y, Fintype (Gy y)] {G : Type} [One G] [DecidableEq G]
    (Tf : ∀ y, Gy y → ∀ a b, Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ) (grOf : ∀ y, Gy y → G)
    (w : ∀ a : J₀, Rg.Idx (.letter (cutL .even)) a a → ℂ) : Prop :=
  ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (hc : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy)))
    (hr : RoleParity (physRoleOf T R ((physRoles T R).coupon .root)))
    (hw₁ : cutSigIn T R .copy = [(physRoles T R).letter .even])
    (hw₂ : cutSigOut T R .copy = [(physRoles T R).letter .even, (physRoles T R).letter .even])
    (hv₀ : cutSigIn T R .root = []) (hv₁ : cutSigOut T R .root = [(physRoles T R).letter .even]) (a : J₀),
    gradingOp (par _ a a) *ᵥ w a = -w a ∧
      (∀ x, tagGradeSum Tf grOf (cutL .even) 1 a a *ᵥ x = x →
        Rg.leftMul (cutMulG pd T R hc hw₁ hw₂) (w a) a x = Rg.leftMul (cutMulG pd T R hc hw₁ hw₂) x a (w a)) ∧
      Rg.leftMul (cutMulG pd T R hc hw₁ hw₂) (w a) a (w a) = -Rg.unitVec (cutUnitG pd T R hr hv₀ hv₁) a ∧
      tagGradeSum Tf grOf (cutL .even) 1 a a *ᵥ w a = w a

section Reading

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable (Lf hdiag scale frt hr₀ hrh₀ hW₀) in
/-- **A reading of the palette of the assembly**: a monoidal dagger category with finite-dimensional morphism spaces in
its dagger Karoubi envelope, and a reading of the palette with field lines on states there. -/
structure CutReadingAt [NeZero Lf.period] : Type 1 where
  Q : Type
  [cQ : Category.{0} Q]
  [pQ : Preadditive Q]
  [lQ : Linear ℂ Q]
  [mQ : MonoidalCategory Q]
  [mpQ : MonoidalPreadditive Q]
  [mlQ : MonoidalLinear ℂ Q]
  d : MonoidalDagger Q
  R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (Palette.statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
  [fd : ∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

end Reading

/-- **The laws of an odd central self-adjoint involution of the neutral fibre** (Lemma 17.19, Clifford summands; the
field `CutRecordCore.hqueer`): odd, central on the neutral fibre, squaring to the unit, self-adjoint, of the trivial
tag grade, sliding along the cup of `A`, commuting with the controlled projectors of the typed `X` and its grading
through the actions, the transport along a line mapping the neutral fibre onto the neutral fibre, and fibre identities
at the edges whose twist vectors are odd, central, of square minus the unit and of the trivial grade. -/
abbrev queerLawsAt [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
    (Rg : RegularFibre (cutPalB pd) J₀) {line neutral evenSort : PLetter Lf.period → Prop}
    {reader : ∀ W : Word (PLetter Lf.period), Set (Mat (cutPalB pd).dim W W)}
    (Pp : PlainPalette Rg line neutral evenSort reader) {D Dp : ℕ} (C : CodeFibre Pp.fibre Dp) (e : Fin D ≃ Fin Dp)
    (par : ∀ W a b, Rg.Idx W a b → ZMod 2)
    {Gy : PLetter Lf.period → Type} [∀ y, Fintype (Gy y)] {G : Type} [One G] [DecidableEq G]
    (Tf : ∀ y, Gy y → ∀ a b, Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ) (grOf : ∀ y, Gy y → G)
    (lineR : LineLetter Lf.period → Equiv.Perm J₀) (u : ∀ a : J₀, Rg.Idx (.letter (cutL .even)) a a → ℂ) : Prop :=
    (∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (hc : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy)))
    (hr : RoleParity (physRoleOf T R ((physRoles T R).coupon .root)))
    (hw₁ : cutSigIn T R .copy = [(physRoles T R).letter .even])
    (hw₂ : cutSigOut T R .copy = [(physRoles T R).letter .even, (physRoles T R).letter .even])
    (hv₀ : cutSigIn T R .root = []) (hv₁ : cutSigOut T R .root = [(physRoles T R).letter .even]) (a : J₀),
      gradingOp (par _ a a) *ᵥ u a = -u a ∧
      (∀ v, tagGradeSum Tf grOf (cutL .even) 1 a a *ᵥ v = v →
        Rg.leftMul (cutMulG pd T R hc hw₁ hw₂) (u a) a v =
          Rg.leftMul (cutMulG pd T R hc hw₁ hw₂) v a (u a)) ∧
      Rg.leftMul (cutMulG pd T R hc hw₁ hw₂) (u a) a (u a) =
          Rg.unitVec (cutUnitG pd T R hr hv₀ hv₁) a ∧
      Rg.fibreStar (cutMulG pd T R hc hw₁ hw₂) (cutUnitG pd T R hr hv₀ hv₁) (u a) = u a ∧
      tagGradeSum Tf grOf (cutL .even) 1 a a *ᵥ u a = u a ∧
      (∀ m, (show Matrix (Rg.Idx (.letter (cutA T R)) a m) (Rg.Idx (.letter (cutA T R)) a m) ℂ from
          Rg.leftMulMat (cutMulG pd T R hc hw₁ hw₂) (u a) m) *
              cupKBA (physRoles T R) Pp.fibre (physLetterT T R) (cutLB T R) a m =
        cupKBA (physRoles T R) Pp.fibre (physLetterT T R) (cutLB T R) a m *
          (show Matrix (Rg.Idx (.letter (cutA T R)) m a) (Rg.Idx (.letter (cutA T R)) m a) ℂ from
            Rg.rightMulMat (cutMulG pd T R hc hw₁ hw₂) (u a) m)ᵀ) ∧
      ∀ (o : Bool) (hs : RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o))))
        (hs₁ : cutSigIn T R (.split o) = [(physRoles T R).letter (.odd o)])
        (hs₂ : cutSigOut T R (.split o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter .even])
        (hcu : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o))))
        (hca : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap (!o)))))
        (h₁ : cutSigIn T R (.cup o) = [(physRoles T R).letter .even])
        (h₂ : cutSigOut T R (.cup o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.odd (!o))])
        (h₃ : cutSigIn T R (.cap (!o)) = [(physRoles T R).letter (.odd (!o)), (physRoles T R).letter (.odd o)])
        (h₄ : cutSigOut T R (.cap (!o)) = []) (b : J₀),
        ∀ v : Fin D,
            codeCompOf C ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b (e v) *
                Rg.leftMulMat (cutActLXG pd T R o hcu hca h₁ h₂ h₃ h₄) (u a) b =
              Rg.leftMulMat (cutActLXG pd T R o hcu hca h₁ h₂ h₃ h₄) (u a) b *
                codeCompOf C ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b (e v) ∧
            codeCompOf C ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b a (e v) *
                Rg.rightMulMat (cutActRXG pd T R o hs hs₁ hs₂) (u a) b =
              Rg.rightMulMat (cutActRXG pd T R o hs hs₁ hs₂) (u a) b *
                codeCompOf C ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b a (e v) ∧
            codeCompOf C ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b (e v) *
                gradingOp (par (.letter (cutL (.odd o))) a b) =
              gradingOp (par (.letter (cutL (.odd o))) a b) *
                codeCompOf C ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b (e v)) ∧
      (∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (ℓ : LineLetter Lf.period) (o : Bool)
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
        (a : J₀) (j : Rg.Idx (.letter (cutL (.line ℓ.1 ℓ.2))) a (lineR ℓ a))
        (z : Rg.Idx (.letter (cutL .even)) (lineR ℓ a) (lineR ℓ a) → ℂ),
        Rg.lineAlphaF (cutSwapG pd T R ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂) j
            (tagGradeSum Tf grOf (cutL .even) 1 (lineR ℓ a) (lineR ℓ a) *ᵥ z) =
          tagGradeSum Tf grOf (cutL .even) 1 a a *ᵥ
            Rg.lineAlphaF (cutSwapG pd T R ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂) j z) ∧
      ∃ v v' : Bool → ∀ a : J₀, Rg.Idx (.letter (cutL .even)) a a → ℂ, CutQEdgeLaws pd T Rg par u v v' ∧
        ∀ o, CutQEdgeVecLaws pd T Rg par Tf grOf (v o) ∧ CutQEdgeVecLaws pd T Rg par Tf grOf (v' o)

set_option maxHeartbeats 400000 in
/-- **The inputs of the records assembly at the cut**, for the tags `T` of the record tables, with the fibre of the
record on the palette of the maps the assembly reads Lemma 17.27: every fact an identity on finitely many
tables. -/
structure CutRecordCore [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) : Type 1
    extends CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀ where
  -- the tags of the tables are algebraic
  htag : ∀ a i x y, IsAlgebraic ℚ (T.tag a i x y)
  -- labels, grades, tags
  J₀ : Type
  [fJ : Fintype J₀]
  [dJ : DecidableEq J₀]
  Gl : Type
  [gG : CommGroup Gl]
  [fG : Fintype Gl]
  [dG : DecidableEq Gl]
  [aG : MulAction Gl J₀]
  D : ℕ
  [nD : NeZero D]
  tagTr : Fin D → Gl
  -- the plain palette of the record at the cut on a regular fibre
  line : PLetter Lf.period → Prop
  neutral : PLetter Lf.period → Prop
  evenSort : PLetter Lf.period → Prop
  reader : ∀ W : Word (PLetter Lf.period), Set (Mat (cutPalB toCutPalData).dim W W)
  Rg : RegularFibre (cutPalB toCutPalData) J₀
  Pp : PlainPalette Rg line neutral evenSort reader
  -- the code fibre at the opened points and the literal code maps
  Dp : ℕ
  C : CodeFibre Pp.fibre Dp
  e : Fin D ≃ Fin Dp
  hO : OpsLiteral C (cutOpsB toCutPalData)
  -- the lines
  lineR : LineLetter Lf.period → Equiv.Perm J₀
  hlines : ∀ (ℓ : LineLetter Lf.period) (b c : J₀),
    Fintype.card (Rg.Idx (.letter (cutL (CompiledLetter.ofLine ℓ))) b c) = if c = lineR ℓ b then 1 else 0
  hLdual : ∀ (r : Fin Lf.period) (b : Bool) (m : J₀), lineR (-r, !b) (lineR (r, b) m) = m
  -- the tags of the letters in the fibre
  Gy : PLetter Lf.period → Type
  [fGy : ∀ y, Fintype (Gy y)]
  [dGy : ∀ y, DecidableEq (Gy y)]
  Tf : ∀ y, Gy y → ∀ a b, Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ
  M : PLetter Lf.period → ℕ
  grOf : ∀ y, Gy y → Gl
  TF : TagFamilies Rg Gy Tf M grOf (· = cutL .even)
  -- the common size of the blocks of the neutral algebra and the multiplicity of the corners of `A` (one for type M,
  -- two for type Q; Section 17): the tags of `A` have multiplicity the square of the size times it
  B : ℕ
  [nB : NeZero B]
  μ : ℕ
  [nμ : NeZero μ]
  hMA : M (cutL .even) = B * B * μ
  hμ12 : μ = 1 ∨ μ = 2
  -- the grading of the fibre (Lemma 17.16: the fermionic fibre over the pairs; zero on a plain fibre): every
  -- generated map is even, and the tensor structure multiplies the signs
  par : ∀ W a b, Rg.Idx W a b → ZMod 2
  hparMap : ∀ {X Y : Word (PLetter Lf.period)} (f : (cutPalB toCutPalData).homSpan X Y) (a b : J₀),
    Rg.map f a b * gradingOp (par X a b) = gradingOp (par Y a b) * Rg.map f a b
  hparJ : ∀ (X Y : Word (PLetter Lf.period)) (a c b : J₀) (x : Rg.Idx X a b → ℂ) (y : Rg.Idx Y b c → ℂ) (s t : ℂ),
    gradingOp (par X a b) *ᵥ x = s • x → gradingOp (par Y b c) *ᵥ y = t • y →
      gradingOp (par (.tensor X Y) a c) *ᵥ (Rg.J X Y a c *ᵥ relTensorVec b x y) =
        (s * t) • (Rg.J X Y a c *ᵥ relTensorVec b x y)
  -- the palette of the assembly has a reading (its identities between generated maps are read off one)
  hread : Nonempty (CutReadingAt Lf hdiag scale frt hr₀ hrh₀ hW₀)
  -- the grading is zero on the empty word
  hparEmpty : ∀ a b s, par .empty a b s = 0
  -- at multiplicity two the strand has an odd self-adjoint involution at every label, central on the neutral fibre (the
  -- range of the reader of the unit grade, Lemma 17.27), the same for every record field
  -- (Lemma 17.19, Clifford summands
  -- (e)), of the trivial tag grade, sliding along the cup of `A` (left multiplication on one leg, right on the other),
  -- whose multiplications on the odd letters commute with the components of their controlled projectors and these with
  -- the grading (Section 17, Clifford summands: the reader preserves the involution); the transport of the strand
  -- along a line maps
  -- the neutral fibre at the image label onto that at the label Lemma 17.19; and the fibre identities at the edges
  -- have twist vectors odd, central on the neutral fibre, of square minus the unit and trivial grade (Lemma 17.27
  -- and Lemma 17.20)
  hqueer : μ = 2 → ∃ u : ∀ a : J₀, Rg.Idx (.letter (cutL .even)) a a → ℂ,
    queerLawsAt toCutPalData T Rg Pp C e par Tf grOf lineR u
  -- the generated product of the strand is associative, unital and Frobenius as a matrix Lemmas 17.27 and 17.16
  hstrand : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (hc : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy)))
    (hr : RoleParity (physRoleOf T R ((physRoles T R).coupon .root)))
    (hw₁ : cutSigIn T R .copy = [(physRoles T R).letter .even])
    (hw₂ : cutSigOut T R .copy = [(physRoles T R).letter .even, (physRoles T R).letter .even])
    (hv₀ : cutSigIn T R .root = []) (hv₁ : cutSigOut T R .root = [(physRoles T R).letter .even]),
    StrandLaws toCutPalData (cutMulG toCutPalData T R hc hw₁ hw₂) (cutUnitG toCutPalData T R hr hv₀ hv₁)
  -- the generated actions of the strand on the odd letters are unital Frobenius module actions (Section 17;
  -- Lemma 17.16)
  hactX : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (o : Bool)
    (hs : RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o))))
    (hs₁ : cutSigIn T R (.split o) = [(physRoles T R).letter (.odd o)])
    (hs₂ : cutSigOut T R (.split o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter .even])
    (hcu : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o))))
    (hca : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap (!o)))))
    (h₁ : cutSigIn T R (.cup o) = [(physRoles T R).letter .even])
    (h₂ : cutSigOut T R (.cup o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.odd (!o))])
    (h₃ : cutSigIn T R (.cap (!o)) = [(physRoles T R).letter (.odd (!o)), (physRoles T R).letter (.odd o)])
    (h₄ : cutSigOut T R (.cap (!o)) = [])
    (hc : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy)))
    (hr : RoleParity (physRoleOf T R ((physRoles T R).coupon .root)))
    (hw₁ : cutSigIn T R .copy = [(physRoles T R).letter .even])
    (hw₂ : cutSigOut T R .copy = [(physRoles T R).letter .even, (physRoles T R).letter .even])
    (hv₀ : cutSigIn T R .root = []) (hv₁ : cutSigOut T R .root = [(physRoles T R).letter .even]),
    LeftActLaws toCutPalData (cutActLXG toCutPalData T R o hcu hca h₁ h₂ h₃ h₄)
        (toCutPalData.RP (compiledLetterIdx Lf.period (.odd o))) (cutMulG toCutPalData T R hc hw₁ hw₂)
        (cutUnitG toCutPalData T R hr hv₀ hv₁) ∧
      RightActLaws toCutPalData (cutActRXG toCutPalData T R o hs hs₁ hs₂)
        (toCutPalData.RP (compiledLetterIdx Lf.period (.odd o))) (cutMulG toCutPalData T R hc hw₁ hw₂)
        (cutUnitG toCutPalData T R hr hv₀ hv₁)
  -- the generated exchange of the strand past a line is natural for the product, unital and unitary Lemma 17.19
  hswap : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (ℓ : LineLetter Lf.period) (o : Bool)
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
    (hc : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy)))
    (hr : RoleParity (physRoleOf T R ((physRoles T R).coupon .root)))
    (hw₁ : cutSigIn T R .copy = [(physRoles T R).letter .even])
    (hw₂ : cutSigOut T R .copy = [(physRoles T R).letter .even, (physRoles T R).letter .even])
    (hv₀ : cutSigIn T R .root = []) (hv₁ : cutSigOut T R .root = [(physRoles T R).letter .even]),
    SwapLaws (cutSwapG toCutPalData T R ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂)
      (cutMulG toCutPalData T R hc hw₁ hw₂) (cutUnitG toCutPalData T R hr hv₀ hv₁)
  hone : ∀ y, y ≠ cutL .even → ∀ g a b, Tf y g a b = 1
  hsub : ∀ y, y ≠ cutL .even → Subsingleton (Gy y)
  hM : ∀ y, y ≠ cutL .even → ∀ l l', Fintype.card (Rg.Idx (.letter y) l l') ≤ M y
  tagIx : ∀ x : Fin (Fintype.card (CompiledLetter Lf.period)), Fin D →
    Gy (some ((compiledLetterIdx Lf.period).symm x))
  htagIx : Function.Injective (tagIx (compiledLetterIdx Lf.period .even))
  htagGrade : ∀ v, grOf (cutL .even) (tagIx (compiledLetterIdx Lf.period .even) v) = tagTr v
  hxShift : ∀ (b : Bool) (l l' : J₀), Rg.Idx (.letter (cutL (.odd b))) l l' → ∃ g : Gl, g • l = l'
  -- the partner tags of `A`: an involution inverting the grades
  ιA : ∀ y, Gy y → Gy y
  hιA : Function.Involutive (ιA (cutL .even))
  hιg : ∀ g, grOf (cutL .even) (ιA (cutL .even) g) = (grOf (cutL .even) g)⁻¹
  -- the cups of the letters: standard in the fibre (so their blocks are unitary), the cap the adjoint of the cup,
  -- carrying the tags of `A` to the transposed partner tags; at every record field
  hcupStd : ∀ x : CompiledLetter Lf.period,
    CupStandard Rg ⟨(cutPalB toCutPalData).read' (.gen ⟨.cup x, rfl, rfl⟩), (cutPalB toCutPalData).read_mem _⟩
  hC2 : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (x : CompiledLetter Lf.period) (l m : J₀),
    capKB (physRoles T R) Pp.fibre (physLetterT T R) (cutLB T R) x m l =
      (cupKB (physRoles T R) Pp.fibre (physLetterT T R) (cutLB T R) x l m)ᴴ
  hC3 : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (g : Gy (cutA T R)) (l m : J₀),
    Tf _ g l m * cupKBA (physRoles T R) Pp.fibre (physLetterT T R) (cutLB T R) l m =
      cupKBA (physRoles T R) Pp.fibre (physLetterT T R) (cutLB T R) l m * (Tf _ (ιA _ g) m l)ᵀ
  -- the matrix units of the blocks of the neutral algebra in the fibre, multiplying `A` and the typed `X` and
  -- its dual on the left and on the right at every pair of labels (Section 17;
  -- Lemma 17.16): matrix units on `A` (`MatrixUnitActs`), on the typed `X` and its dual matrix units resolving
  -- their read projections (`MatrixUnitActsP`; Lemma 17.27), with algebraic
  -- entries (`MatrixUnitAlg`)
  Blk : Type
  [fBlk : Fintype Blk]
  [dBlk : DecidableEq Blk]
  mL : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ a b : J₀,
    Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ
  mR : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ a b : J₀,
    Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ
  hmActA : MatrixUnitActs mL mR (cutL .even)
  hmActX : ∀ o : Bool, MatrixUnitActsP mL mR (cutL (.odd o))
    (fun l m => Rg.map ⟨RP (compiledLetterIdx Lf.period (.odd o)), toCutPalData.RP_memB _⟩ l m)
  -- the parities of the matrix indices, a pattern for each block (Lemmas 17.20 and 17.27: the balanced
  -- blocks of the fermionic case have odd units, the blocks of the plain case are even, and blocks of both kinds can
  -- occur together): the unit `E_pq` of the block `i` on the letters `A`, `X` and its dual is homogeneous of the
  -- degree `π_i(p) + π_i(q)` for the grading of the fibre
  upar : Blk → Fin B → ZMod 2
  hmPar : ∀ x : CompiledLetter Lf.period, ActsOn x → ∀ i p q (a b : J₀),
    gradingOp (par (.letter (cutL x)) a b) * mL (cutL x) i p q a b * gradingOp (par (.letter (cutL x)) a b) =
        sgn (upar i p + upar i q) • mL (cutL x) i p q a b ∧
      gradingOp (par (.letter (cutL x)) a b) * mR (cutL x) i p q a b * gradingOp (par (.letter (cutL x)) a b) =
        sgn (upar i p + upar i q) • mR (cutL x) i p q a b
  -- the blocks of the tags of `A`, on the left and on the right; the tag involution reverses them
  blkOf : Gy (cutL .even) → Blk × Blk
  hιblk : ∀ g, blkOf (ιA _ g) = (blkOf g).swap
  -- the centre choices of the opened points on a typed `X` and its dual, a pair of blocks (Lemma 17.27: the
  -- output tags specify the block and k, and a tag specifies a full opened point, including the two centre
  -- choices)
  blkXv : Bool → Fin D → Blk × Blk
  hRQalg : ∀ x i j, IsAlgebraic ℚ (RQ x i j)
  hRQA : ∀ (v : Fin D) (b c : J₀),
    codeCompOf C ⟨RQ (compiledLetterIdx Lf.period .even), toCutPalData.RQ_memB _⟩ b c (e v) =
      Tf (cutL .even) (tagIx (compiledLetterIdx Lf.period .even) v) b c
  hRQX : ∀ (o : Bool) (v : Fin D) (b c : J₀), c ≠ tagTr v • b →
    codeCompOf C ⟨RQ (compiledLetterIdx Lf.period (.odd o)), toCutPalData.RQ_memB _⟩ b c (e v) = 0
  -- the component of the controlled projector of a typed `X` at an opened point lies under the block units of the
  -- centre choices of the point
  hRQXblk : ∀ (o : Bool) (v : Fin D) (b c : J₀),
    codeCompOf C ⟨RQ (compiledLetterIdx Lf.period (.odd o)), toCutPalData.RQ_memB _⟩ b c (e v) =
      (∑ p, mL (cutL (.odd o)) (blkXv o v).1 p p b c) * (∑ q, mR (cutL (.odd o)) (blkXv o v).2 q q b c) *
        codeCompOf C ⟨RQ (compiledLetterIdx Lf.period (.odd o)), toCutPalData.RQ_memB _⟩ b c (e v)
  -- the components of the controlled projectors resolve the read projection at every letter (the identity on `A`
  -- and the lines, the range of the chart on a typed `X`), which absorbs them on both sides and is idempotent
  -- (Lemma 17.27): on `A` from the tags, on a typed `X` from the step projectors,
  -- on a line from the vacuum reader
  hRQsum : ∀ (x : Fin (Fintype.card (CompiledLetter Lf.period))) (b c : J₀),
    ∑ v, codeCompOf C ⟨RQ x, toCutPalData.RQ_memB _⟩ b c (e v) = Rg.map ⟨RP x, toCutPalData.RP_memB x⟩ b c
  hRPidem : ∀ (x : Fin (Fintype.card (CompiledLetter Lf.period))) (b c : J₀),
    Rg.map ⟨RP x, toCutPalData.RP_memB x⟩ b c * Rg.map ⟨RP x, toCutPalData.RP_memB x⟩ b c =
      Rg.map ⟨RP x, toCutPalData.RP_memB x⟩ b c
  hRQP : ∀ (x : Fin (Fintype.card (CompiledLetter Lf.period))) (v : Fin D) (b c : J₀),
    codeCompOf C ⟨RQ x, toCutPalData.RQ_memB _⟩ b c (e v) * Rg.map ⟨RP x, toCutPalData.RP_memB x⟩ b c =
        codeCompOf C ⟨RQ x, toCutPalData.RQ_memB _⟩ b c (e v) ∧
      Rg.map ⟨RP x, toCutPalData.RP_memB x⟩ b c * codeCompOf C ⟨RQ x, toCutPalData.RQ_memB _⟩ b c (e v) =
        codeCompOf C ⟨RQ x, toCutPalData.RQ_memB _⟩ b c (e v)
  -- the scales of the controlled projectors (Lemma 17.27; the reciprocal factor is kept under a different
  -- normalization): nonzero and algebraic, one on `A`, the components on a typed `X` multiples of projections
  -- by the scale
  hScale : ∀ x, rqScale x ≠ 0
  hScaleA : rqScale (compiledLetterIdx Lf.period .even) = 1
  hRQsq : ∀ (o : Bool) (v : Fin D) (b c : J₀),
    codeCompOf C ⟨RQ (compiledLetterIdx Lf.period (.odd o)), toCutPalData.RQ_memB _⟩ b c (e v) *
        codeCompOf C ⟨RQ (compiledLetterIdx Lf.period (.odd o)), toCutPalData.RQ_memB _⟩ b c (e v) =
      rqScale (compiledLetterIdx Lf.period (.odd o)) •
        codeCompOf C ⟨RQ (compiledLetterIdx Lf.period (.odd o)), toCutPalData.RQ_memB _⟩ b c (e v)
  hScaleAlg : ∀ x, IsAlgebraic ℚ (rqScale x)
  -- the grade laws of the coupon maps at the grade readers of the fibre, the sums of the tags of a grade (Lemma 17.27:
  -- the grade readers are pins in the fibre, not necessarily maps of the original palette): the copy adds the
  -- grades of its outputs, the counit and the root see only the unit grade; at every record field
  hGRcopy : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy))) (g g₁ g₂ : Gl) (a c : J₀), g ≠ g₂ * g₁ →
    cutGrade T R Pp Tf grOf g₁ (cutSigOut T R .copy) 0 a c * cutGrade T R Pp Tf grOf g₂ (cutSigOut T R .copy) 1 a c *
        cutRoleF T R Pp .copy h a c * cutGrade T R Pp Tf grOf g (cutSigIn T R .copy) 0 a c = 0
  hGRcounit : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .counit))) (g : Gl) (a c : J₀), g ≠ 1 →
    cutRoleF T R Pp .counit h a c * cutGrade T R Pp Tf grOf g (cutSigIn T R .counit) 0 a c = 0
  hGRroot : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .root))) (g : Gl) (a c : J₀), g ≠ 1 →
    cutGrade T R Pp Tf grOf g (cutSigOut T R .root) 0 a c * cutRoleF T R Pp .root h a c = 0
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
  hRQm : ∀ x : CompiledLetter Lf.period, ActsOn x → ∀ (v : Fin D) i p q (b c : J₀),
    codeCompOf C ⟨RQ (compiledLetterIdx Lf.period x), toCutPalData.RQ_memB _⟩ b c (e v) * mL (cutL x) i p q b c =
        mL (cutL x) i p q b c * codeCompOf C ⟨RQ (compiledLetterIdx Lf.period x), toCutPalData.RQ_memB _⟩ b c (e v) ∧
      codeCompOf C ⟨RQ (compiledLetterIdx Lf.period x), toCutPalData.RQ_memB _⟩ b c (e v) * mR (cutL x) i p q b c =
        mR (cutL x) i p q b c * codeCompOf C ⟨RQ (compiledLetterIdx Lf.period x), toCutPalData.RQ_memB _⟩ b c (e v)
  -- the implementers of the isomorphisms of the blocks at the gates (Lemmas 17.27 and 17.20,
  -- the transposition rule of a reversing gate, the module law of the line exchange): at a reversing gate the two
  -- super anti-isomorphisms, on the rows and on the columns of the output, at a line exchange the two sides, at a
  -- field and an odd leaf the line endpoint; each a block map with implementing matrices, at every orientation and
  -- pair of labels
  impl : GateImpls Blk B Lf.period J₀
  -- the opened points of the code letter are even
  hpvEven : ∀ (a : J₀) (i : Fin Dp), gradingOp (par codeLetter a a) *ᵥ C.pv a i = C.pv a i
  -- at multiplicity two all matrix indices are even (Lemma 17.27, Clifford summands)
  hupar2 : μ = 2 → ∀ i p, upar i p = 0
  -- the degree of each implementer at each block, and the implementers homogeneous of that degree
  implDeg : GateKey Lf.period J₀ → Blk → ZMod 2
  himplDeg : ∀ (k : GateKey Lf.period J₀) (i : Blk) (r p : Fin B),
    upar ((impl.at k).blk i) r ≠ upar i p + implDeg k i →
    (impl.at k).W i r p = 0 ∧ (impl.at k).Wi i p r = 0
  -- the fibres of the coupon maps are the identity on the matrix indices Section 17: at every pair of
  -- strands joined by a routing letter of the role the matrix units agree, the same unit between two rows or two
  -- columns and the reversed unit between a row and a column; the units are combinations of the opened points of the
  -- neutral sector, which pass the lines literally, so the line roles carry the same units; at every record field
  hmCopy : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy))) i p q (a c : J₀),
    cutShape T R Pp mL (cutSigOut T R .copy) 0 i p q a c * cutRoleF T R Pp .copy h a c =
        cutRoleF T R Pp .copy h a c * cutShape T R Pp mL (cutSigIn T R .copy) 0 i p q a c ∧
      cutShape T R Pp mR (cutSigOut T R .copy) 1 i p q a c * cutRoleF T R Pp .copy h a c =
        cutRoleF T R Pp .copy h a c * cutShape T R Pp mR (cutSigIn T R .copy) 0 i p q a c ∧
      cutShape T R Pp mR (cutSigOut T R .copy) 0 i p q a c * cutRoleF T R Pp .copy h a c =
        cutShape T R Pp mL (cutSigOut T R .copy) 1 i p q a c * cutRoleF T R Pp .copy h a c
  hmCounit : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .counit))) i p q (a c : J₀),
    cutRoleF T R Pp .counit h a c * cutShape T R Pp mL (cutSigIn T R .counit) 0 i p q a c =
        cutRoleF T R Pp .counit h a c * cutShape T R Pp mR (cutSigIn T R .counit) 0 i p q a c
  hmRoot : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .root))) i p q (a c : J₀),
    cutShape T R Pp mL (cutSigOut T R .root) 0 i p q a c * cutRoleF T R Pp .root h a c =
        cutShape T R Pp mR (cutSigOut T R .root) 0 i p q a c * cutRoleF T R Pp .root h a c
  hmSplit : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o)))) i p q (a c : J₀),
    cutShape T R Pp mL (cutSigOut T R (.split o)) 0 i p q a c * cutRoleF T R Pp (.split o) h a c =
        cutRoleF T R Pp (.split o) h a c * cutShape T R Pp mL (cutSigIn T R (.split o)) 0 i p q a c ∧
      cutShape T R Pp mR (cutSigOut T R (.split o)) 1 i p q a c * cutRoleF T R Pp (.split o) h a c =
        cutRoleF T R Pp (.split o) h a c * cutShape T R Pp mR (cutSigIn T R (.split o)) 0 i p q a c ∧
      cutShape T R Pp mR (cutSigOut T R (.split o)) 0 i p q a c * cutRoleF T R Pp (.split o) h a c =
        cutShape T R Pp mL (cutSigOut T R (.split o)) 1 i p q a c * cutRoleF T R Pp (.split o) h a c
  hmCup : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o)))) i p q (a c : J₀),
    cutShape T R Pp mL (cutSigOut T R (.cup o)) 0 i p q a c * cutRoleF T R Pp (.cup o) h a c =
        cutRoleF T R Pp (.cup o) h a c * cutShape T R Pp mL (cutSigIn T R (.cup o)) 0 i p q a c ∧
      cutShape T R Pp mR (cutSigOut T R (.cup o)) 1 i p q a c * cutRoleF T R Pp (.cup o) h a c =
        cutRoleF T R Pp (.cup o) h a c * cutShape T R Pp mR (cutSigIn T R (.cup o)) 0 i p q a c ∧
      cutShape T R Pp mR (cutSigOut T R (.cup o)) 0 i p q a c * cutRoleF T R Pp (.cup o) h a c =
        cutShape T R Pp mL (cutSigOut T R (.cup o)) 1 i p q a c * cutRoleF T R Pp (.cup o) h a c
  hmCap : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap o)))) i p q (a c : J₀),
    cutRoleF T R Pp (.cap o) h a c * cutShape T R Pp mR (cutSigIn T R (.cap o)) 0 i p q a c =
        cutRoleF T R Pp (.cap o) h a c * cutShape T R Pp mL (cutSigIn T R (.cap o)) 1 i p q a c ∧
      cutRoleF T R Pp (.cap o) h a c * cutShape T R Pp mL (cutSigIn T R (.cap o)) 0 i p q a c =
        cutRoleF T R Pp (.cap o) h a c * cutShape T R Pp mR (cutSigIn T R (.cap o)) 1 i p q a c
  -- the edge carries the units of its input to the reversed units of its output through the super
  -- anti-isomorphisms of its gate, with the sign `(-1)^(π_p (π_p + π_q))` of the supertranspose and the parity
  -- operator of the output to the power `π_p + π_q` (Lemma 17.20)
  hmEdge : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.edge o)))) i p q (a c : J₀),
    cutRoleF T R Pp (.edge o) h a c * cutShape T R Pp mR (cutSigIn T R (.edge o)) 0 i q p a c =
        sgn (upar i p * (upar i p + upar i q)) •
          (cutShape T R Pp (unitConjF (impl.edgeΨ o a c) mL) (cutSigOut T R (.edge o)) 0 i p q a c *
            cutParPow T R Pp par (upar i p + upar i q) (cutSigOut T R (.edge o)) a c *
              cutRoleF T R Pp (.edge o) h a c) ∧
      cutRoleF T R Pp (.edge o) h a c * cutShape T R Pp mL (cutSigIn T R (.edge o)) 0 i q p a c =
        sgn (upar i p * (upar i p + upar i q)) •
          (cutShape T R Pp (unitConjF (impl.edgeΦ o a c) mR) (cutSigOut T R (.edge o)) 0 i p q a c *
            cutParPow T R Pp par (upar i p + upar i q) (cutSigOut T R (.edge o)) a c *
              cutRoleF T R Pp (.edge o) h a c)
  -- the tags of `A` are even
  hTfPar : ∀ g (l m : J₀), Tf (cutL .even) g l m * gradingOp (par (.letter (cutL .even)) l m) =
    gradingOp (par (.letter (cutL .even)) l m) * Tf (cutL .even) g l m
  hmEvenField : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (r : Fin Lf.period)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.evenField r)))) i p q (a c : J₀),
    cutShape T R Pp (unitConjF (impl.evenFieldL r a c) mL) (cutSigOut T R (.evenField r)) 0 i p q a c *
        cutRoleF T R Pp (.evenField r) h a c =
      cutRoleF T R Pp (.evenField r) h a c *
        (cutParPow T R Pp par (upar i p + upar i q) (cutSigIn T R (.evenField r)) a c *
            cutShape T R Pp mL (cutSigIn T R (.evenField r)) 1 i p q a c) ∧
    cutShape T R Pp (unitConjF (impl.evenFieldR r a c) mR) (cutSigOut T R (.evenField r)) 0 i p q a c *
        cutRoleF T R Pp (.evenField r) h a c =
      cutRoleF T R Pp (.evenField r) h a c * cutShape T R Pp mR (cutSigIn T R (.evenField r)) 1 i p q a c
  hmOddField : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (r : Fin Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.oddField r o)))) i p q (a c : J₀),
    cutShape T R Pp (unitConjF (impl.oddFieldL r o a c) mL) (cutSigOut T R (.oddField r o)) 0 i p q a c *
        cutRoleF T R Pp (.oddField r o) h a c =
      cutRoleF T R Pp (.oddField r o) h a c *
        (cutParPow T R Pp par (upar i p + upar i q) (cutSigIn T R (.oddField r o)) a c *
            cutShape T R Pp mL (cutSigIn T R (.oddField r o)) 1 i p q a c) ∧
    cutShape T R Pp (unitConjF (impl.oddFieldR r o a c) mR) (cutSigOut T R (.oddField r o)) 0 i p q a c *
        cutRoleF T R Pp (.oddField r o) h a c =
      cutRoleF T R Pp (.oddField r o) h a c * cutShape T R Pp mR (cutSigIn T R (.oddField r o)) 1 i p q a c
  hmOddLeaf : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (r : Fin Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.oddLeaf r o)))) i p q (a c : J₀),
    cutRoleF T R Pp (.oddLeaf r o) h a c *
        (cutParPow T R Pp par (upar i p + upar i q) (cutSigIn T R (.oddLeaf r o)) a c *
          cutShape T R Pp (unitConjF (impl.oddLeaf r o a c) mL) (cutSigIn T R (.oddLeaf r o)) 1 i p q a c) =
      cutRoleF T R Pp (.oddLeaf r o) h a c * cutShape T R Pp mR (cutSigIn T R (.oddLeaf r o)) 1 i p q a c
  hmExch : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (ℓ : LineLetter Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.exch ℓ o)))) i p q (a c : J₀),
    cutShape T R Pp (unitConjF (impl.exchL ℓ o a c) mL) (cutSigOut T R (.exch ℓ o)) 0 i p q a c *
        cutRoleF T R Pp (.exch ℓ o) h a c =
      cutRoleF T R Pp (.exch ℓ o) h a c *
        (cutParPow T R Pp par (upar i p + upar i q) (cutSigIn T R (.exch ℓ o)) a c *
            cutShape T R Pp mL (cutSigIn T R (.exch ℓ o)) 1 i p q a c) ∧
    cutShape T R Pp (unitConjF (impl.exchR ℓ o a c) mR) (cutSigOut T R (.exch ℓ o)) 0 i p q a c *
        cutRoleF T R Pp (.exch ℓ o) h a c =
      cutRoleF T R Pp (.exch ℓ o) h a c *
        (cutParPow T R Pp par (upar i p + upar i q) (cutSigIn T R (.exch ℓ o)) a c *
            cutShape T R Pp mR (cutSigIn T R (.exch ℓ o)) 1 i p q a c)
  hmBlock : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (w : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.block w)))) i p q (a c : J₀),
    cutShape T R Pp mL (cutSigOut T R (.block w)) ((physRoles T R).words w).length i p q a c *
      cutRoleF T R Pp (.block w) h a c =
        cutRoleF T R Pp (.block w) h a c * cutShape T R Pp mL (cutSigIn T R (.block w)) 0 i p q a c ∧
      cutShape T R Pp mR (cutSigOut T R (.block w)) ((physRoles T R).words w).length i p q a c *
        cutRoleF T R Pp (.block w) h a c =
        cutRoleF T R Pp (.block w) h a c * cutShape T R Pp mR (cutSigIn T R (.block w)) 0 i p q a c
  -- the pure bends of `A`, `X` and its dual carry the units of their first leg to the transposed units of their
  -- second (Lemma 17.27: a pure cup has entry `[J(a) = rev c]`), at every record field
  hmBend : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (x : CompiledLetter Lf.period),
    ActsOn x →
    ∀ i p q (l m : J₀),
    mL (someL (physLetterT T R) ((physRoles T R).letter (CompiledLetter.dualL x))) i p q l m *
        cupKB (physRoles T R) Pp.fibre (physLetterT T R) (cutLB T R) x l m =
        cupKB (physRoles T R) Pp.fibre (physLetterT T R) (cutLB T R) x l m *
          (mR (someL (physLetterT T R) ((physRoles T R).letter x)) i p q m l)ᵀ ∧
      mR (someL (physLetterT T R) ((physRoles T R).letter (CompiledLetter.dualL x))) i p q l m *
        cupKB (physRoles T R) Pp.fibre (physLetterT T R) (cutLB T R) x l m =
        cupKB (physRoles T R) Pp.fibre (physLetterT T R) (cutLB T R) x l m *
          (mL (someL (physLetterT T R) ((physRoles T R).letter x)) i p q m l)ᵀ
  -- the loop average at a label: the paired cup, the literal passages of the code past it, and the
  -- readings depending on a label through `y` with the weights of the cup averaging every function of `y`
  x₀ : J₀
  Mk : ∀ m, Mat (cutPalB toCutPalData).dim (.tensor (kWord (ι := CompiledLetter Lf.period) m) Aw)
    (.tensor Aw (kWord (ι := CompiledLetter Lf.period) m))
  hMk : ∀ m, RReal (F := cutPalB toCutPalData) (Mk m)
  hpass : ∀ m, PassageK C m (Mk m) (hMk m).mem
  Y : Type
  y : J₀ → Y
  qw : ℂ
  hqw : qw ≠ 0
  hdep : ∀ (m : ℕ) (N : Mat (cutPalB toCutPalData).dim (kWord (ι := CompiledLetter Lf.period) m)
      .empty) (_ : RReal (F := cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ Z) N)
    (hN : N ∈ (cutPalB toCutPalData).homSpan (kWord (ι := CompiledLetter Lf.period) m) .empty)
    (w : PIdx Dp (kWord (ι := CompiledLetter Lf.period) m)),
    ∃ f : Y → ℂ, ∀ b, rval C b N hN w = f (y b)
  hwt : ∀ f : Y → ℂ, ∑ b, loopWeight Pp.fibre ω toCutPalData.ω_memB x₀ b * f (y b) =
    qw * ((Fintype.card J₀ : ℂ)⁻¹ * ∑ x, f (y x))

section QueerLaws

attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fBlk CutRecordCore.dBlk
attribute [local instance] CutRecordCore.fGy CutRecordCore.dGy CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG
  CutRecordCore.aG

/-- **The laws of the odd central self-adjoint involution of the neutral fibre at multiplicity two** (Lemma 17.19,
Clifford summands): the body of `CutRecordCore.hqueer` at a family `u`. -/
def CutRecordCore.QueerLaws [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T)
    (u : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ) : Prop :=
  queerLawsAt I.toCutPalData T I.Rg I.Pp I.C I.e I.par I.Tf I.grOf I.lineR u

end QueerLaws

/-- **The inputs of the records assembly at the cut with algebraic tables** (Lemma 17.26): the inputs, with the finitely
many tables of the fibre the assembly reads algebraic. -/
structure CutRecordInputs [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) : Type 1
    extends CutRecordCore T where
  -- at multiplicity two the odd central involution of the neutral fibre has algebraic multiplications on `A` and on the
  -- odd letters
  hqueerA : μ = 2 → ∃ u : ∀ a : J₀, Rg.Idx (.letter (cutL .even)) a a → ℂ, toCutRecordCore.QueerLaws u ∧
    ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
      (hc : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy)))
      (hw₁ : cutSigIn T R .copy = [(physRoles T R).letter .even])
      (hw₂ : cutSigOut T R .copy = [(physRoles T R).letter .even, (physRoles T R).letter .even]) (a b : J₀),
      (∀ i j, Rg.leftMulMat (cutMulG toCutPalData T R hc hw₁ hw₂) (u a) b i j ∈ algNum) ∧
      ∀ (o : Bool) (hs : RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o))))
        (hs₁ : cutSigIn T R (.split o) = [(physRoles T R).letter (.odd o)])
        (hs₂ : cutSigOut T R (.split o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter .even])
        (hcu : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o))))
        (hca : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap (!o)))))
        (h₁ : cutSigIn T R (.cup o) = [(physRoles T R).letter .even])
        (h₂ : cutSigOut T R (.cup o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.odd (!o))])
        (h₃ : cutSigIn T R (.cap (!o)) = [(physRoles T R).letter (.odd (!o)), (physRoles T R).letter (.odd o)])
        (h₄ : cutSigOut T R (.cap (!o)) = []),
        (∀ i j, Rg.leftMulMat (cutActLXG toCutPalData T R o hcu hca h₁ h₂ h₃ h₄) (u a) b i j ∈ algNum) ∧
          ∀ i j, Rg.rightMulMat (cutActRXG toCutPalData T R o hs hs₁ hs₂) (u a) b i j ∈ algNum
  -- the implementers of the gates have algebraic entries
  himpl : impl.Alg
  hJalg : ∀ (a : Fin (cutSig Lf hdiag scale frt hr₀ hrh₀ hW₀).coupons)
    (x : Fin (Fintype.card (CompiledLetter Lf.period))) (w : List (Fin (Fintype.card (CompiledLetter Lf.period)))),
    ((x :: w) <:+ (cutSig Lf hdiag scale frt hr₀ hrh₀ hW₀).input a ∨
      (x :: w) <:+ (cutSig Lf hdiag scale frt hr₀ hrh₀ hW₀).output a) → ∀ l m : J₀,
    (∀ i j, IsAlgebraic ℚ (Rg.J (.letter (cutLt x)) (ofList cutLt w) l m i j)) ∧
      (∀ i j, IsAlgebraic ℚ (Rg.J (ofList cutLt [x]) (ofList cutLt w) l m i j)) ∧
      ∀ i j, IsAlgebraic ℚ (Rg.map (appInv (F := cutPalB toCutPalData) cutLt [x] w) l m i j)
  hUalg : ∀ (x : Fin (Fintype.card (CompiledLetter Lf.period))) (l m : J₀),
    (∀ i j, IsAlgebraic ℚ (Rg.map ⟨_, mem_unitR_symm (.letter (cutLt x))⟩ l m i j)) ∧
      ∀ i j, IsAlgebraic ℚ (Rg.map ⟨_, mem_unitR' (.letter (cutLt x))⟩ l m i j)
  hgRZalg : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) c h (l m : J₀) i j,
    IsAlgebraic ℚ (Pp.fibre.map ⟨gRZ T R Z c h, (gRZ_rRealB toCutPalData T R c h).mem⟩ l m i j)
  hCalg : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (x : CompiledLetter Lf.period)
    (l m : J₀) i j, cupKB (physRoles T R) Pp.fibre (physLetterT T R) (cutLB T R) x l m i j ∈ algNum
  halg : ∀ g l m i j, Tf (cutL .even) g l m i j ∈ algNum
  hmAlg : ∀ x : CompiledLetter Lf.period, ActsOn x → MatrixUnitAlg mL mR (cutL x)
  hRQcompAlg : ∀ (x : Fin (Fintype.card (CompiledLetter Lf.period))) (v : Fin D) (b c : J₀) i j,
    IsAlgebraic ℚ (codeCompOf C ⟨RQ x, toCutPalData.RQ_memB _⟩ b c (e v) i j)
  hRPalg : ∀ (x : Fin (Fintype.card (CompiledLetter Lf.period))) (l m : J₀) i j,
    IsAlgebraic ℚ (Rg.map ⟨RP x, toCutPalData.RP_memB x⟩ l m i j)

section QueerUnit

attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fBlk CutRecordCore.dBlk
attribute [local instance] CutRecordCore.fGy CutRecordCore.dGy CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG
  CutRecordCore.aG

/-- **The odd central involution of the neutral fibre at multiplicity two** of the inputs with algebraic tables, with
its laws and the algebraicity of its multiplications (`CutRecordInputs.hqueerA`). -/
noncomputable def CutRecordInputs.qU [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀}
    (I : CutRecordInputs T) (hμ : I.μ = 2) : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ :=
  Classical.choose (I.hqueerA hμ)

/-- The odd central involution of the inputs has the laws of `CutRecordCore.QueerLaws`. -/
theorem CutRecordInputs.qU_laws [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀}
    (I : CutRecordInputs T) (hμ : I.μ = 2) : I.toCutRecordCore.QueerLaws (I.qU hμ) :=
  (Classical.choose_spec (I.hqueerA hμ)).1

end QueerUnit

section EvenEdge

attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fBlk CutRecordCore.dBlk

/-- **The edge law of the inputs at the cut on even units** (Lemma 17.20): when every matrix index is even the
edge carries the right units of its input to the left units of its output through the first super anti-isomorphism
of its gate and the left units to the right units through the second, with the matrix indices reversed. -/
theorem CutRecordCore.hmEdge_even [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀}
    (I : CutRecordCore T) (hπ : ∀ i p, I.upar i p = 0) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (o : Bool) (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.edge o)))) (i : I.Blk) (p q : Fin I.B)
    (a c : I.J₀) :
    cutShape T R I.Pp (unitConjF (I.impl.edgeΨ o a c) I.mL) (cutSigOut T R (.edge o)) 0 i p q a c *
        cutRoleF T R I.Pp (.edge o) h a c =
      cutRoleF T R I.Pp (.edge o) h a c * cutShape T R I.Pp I.mR (cutSigIn T R (.edge o)) 0 i q p a c ∧
    cutShape T R I.Pp (unitConjF (I.impl.edgeΦ o a c) I.mR) (cutSigOut T R (.edge o)) 0 i p q a c *
        cutRoleF T R I.Pp (.edge o) h a c =
      cutRoleF T R I.Pp (.edge o) h a c * cutShape T R I.Pp I.mL (cutSigIn T R (.edge o)) 0 i q p a c := by
  have hs : I.upar i p * (I.upar i p + I.upar i q) = 0 := by rw [hπ, hπ, zero_mul]
  have hΓ : cutParPow T R I.Pp I.par (I.upar i p + I.upar i q) (cutSigOut T R (.edge o)) a c = 1 := by
    rw [hπ, hπ, add_zero]
    exact cutParPow_zero T R I.Pp I.par _ a c
  obtain ⟨h1, h2⟩ := I.hmEdge R o h i p q a c
  exact ⟨(edgeLaw_even hs hΓ).mp h1, (edgeLaw_even hs hΓ).mp h2⟩

/-- **On even matrix indices the parity operator in a signed unit law is the identity.** -/
theorem CutRecordCore.parPow_even [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀}
    (I : CutRecordCore T) (hπ : ∀ i p, I.upar i p = 0) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (w : List (Fin (physTables T R).letters)) (i : I.Blk) (p q : Fin I.B) (a c : I.J₀) :
    cutParPow T R I.Pp I.par (I.upar i p + I.upar i q) w a c = 1 := by
  rw [hπ, hπ, add_zero]
  exact cutParPow_zero T R I.Pp I.par _ a c

end EvenEdge

section Pinned

attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fBlk CutRecordCore.dBlk

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

variable {T}

/-- **The edge commutes with the parity operators of its input and output letters** (Lemma 17.20): the edge
is an even generated map and its words are single letters. -/
theorem CutRecordCore.hmEdgeEven [NeZero Lf.period] (I : CutRecordCore T) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.edge o)))) (a c : I.J₀) :
    cutRoleF T R I.Pp (.edge o) h a c * cutParPow T R I.Pp I.par 1 (cutSigIn T R (.edge o)) a c =
      cutParPow T R I.Pp I.par 1 (cutSigOut T R (.edge o)) a c * cutRoleF T R I.Pp (.edge o) h a c := by
  have key : ∀ (w : List (Fin (physTables T R).letters)) (y : Fin (physTables T R).letters), w = [y] →
      cutParPow T R I.Pp I.par 1 w a c = gradingOp (I.par (ofList (someL (physLetterT T R)) w) a c) := by
    rintro w y rfl
    exact (gradingOp_ofList_one I.Pp I.par I.hparJ I.hparEmpty _ y a c).symm
  rw [key _ ((physRoles T R).letter (.odd o)) (by rw [cutSigIn, (physRoles T R).input_eq]; rfl),
    key _ ((physRoles T R).letter (.odd o)) (by rw [cutSigOut, (physRoles T R).output_eq]; rfl)]
  exact I.hparMap _ a c

/-- **The pure cups are even** (Lemma 17.27): the block of the cup of a letter is unchanged by the gradings of the
dual letter and of the letter. -/
theorem CutRecordCore.hcupPar [NeZero Lf.period] (I : CutRecordCore T) (x : CompiledLetter Lf.period)
    (l m : I.J₀) :
    gradingOp (I.par (.letter (someL (physLetterT T R) ((physRoles T R).letter (CompiledLetter.dualL x)))) l m) *
        cupKB (physRoles T R) I.Pp.fibre (physLetterT T R) (cutLB T R) x l m *
        gradingOp (I.par (.letter (someL (physLetterT T R) ((physRoles T R).letter x))) m l) =
      cupKB (physRoles T R) I.Pp.fibre (physLetterT T R) (cutLB T R) x l m :=
  cupKB_par (physRoles T R) I.Pp (cutLB T R) I.par I.hparJ I.hparEmpty x l m (I.hparMap _ l l)

attribute [local instance] CutRecordCore.fGy CutRecordCore.dGy CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG
  CutRecordCore.aG in
/-- **The reader of a grade is idempotent**: the tags of the grade are orthogonal idempotents. -/
theorem CutRecordCore.tagGradeSum_mul_self [NeZero Lf.period] (I : CutRecordCore T) (y : PLetter Lf.period)
    (h : I.Gl) (a b : I.J₀) :
    tagGradeSum I.Tf I.grOf y h a b * tagGradeSum I.Tf I.grOf y h a b = tagGradeSum I.Tf I.grOf y h a b := by
  simp only [tagGradeSum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [Finset.sum_eq_single_of_mem g hg (fun g' _ hne => I.TF.orth y g' g a b hne), I.TF.idem]

end Pinned

/-- **The records assembly at the cut** (the statement): every presentation of the normal form with record tags and
the inputs at the cut has a typed record evaluation. -/
def CutAssemblyStatement : Prop :=
  ∀ [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀), CutRecordInputs T →
    Nonempty (TypedRecordEvaluation P)

end Ribbon

/-- **The records input of the frontier from the inputs at the cut** (the statement): when every presentation of the
normal form has record tags with the inputs at the cut, every presentation has a typed record evaluation. -/
def RecordsFromCut : Prop :=
  (∀ {q : ℕ} (P : Presentation q)
    (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
    (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
    (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
    {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period],
    2 ≤ Lf.rowSize → 2 ≤ Lf.order →
    ∃ T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀, Nonempty (Ribbon.CutRecordInputs T)) →
  ∀ {q : ℕ} (P : Presentation q)
    (L : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y)),
    L.scale = 1 → (∀ a, L.core a a = 1) → 2 ≤ L.rowSize → 2 ≤ L.order →
    SymPlGH.Assembly.EdgeProblem.FRT (.ordinary P) →
    (∃ a n, Odd n ∧ SymPlGH.Evaluation.Parity.liftMoment L a n ≠ 0) →
    Nonempty (TypedRecordEvaluation P)

end SymPlGH.Evaluation.Ordinary.TypedRecord

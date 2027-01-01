module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCouponReads
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreLoop
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutGradeProducer
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutUnitLawsA
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZCupAlg
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreTransfer
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The inputs of the records assembly at the cut at every presentation

See Lemma 17.27.

The coupon maps at refined tags are ray-realized in the record palette at refined tags (`gRZf_rReal`): the map of the
state palette of a presented role of correct parity is a multiple of the reading of its palette generator, and its
reindexing to the coordinates of the record is the compression by the record charts of the same generator read on the
realized words (`recordZ_rReal_compress`). So a chart of the record code letter with algebraic entries, the constants
of the code maps and of the controlled projectors and the scales give the maps read by the assembly at the cut
(`cutPd`).

At a reading of the palette with field lines on states, pointed labels, opened points of the code letter and
matrix-unit states of the strand, the fibre `cutFibre`, the plain palette `cutPlain`, the code fibre `cutCodeFibre`
and the matrix units `cutUnitL`, `cutUnitR` carry the inputs of the records assembly at the cut once the data of the
inputs and the hypotheses of the producers of their laws are given (`CutFields`, `CutFields.core`): the code maps
(`cutOps_literal`), the matrix units (`cutMatrixUnits_A`, `cutMatrixUnits_X`), the sums, absorptions and scales of the
controlled projectors (`cutRQ_sum_field`, `cutRQ_projR_field`, `cutRQ_sq_field`, `cutRQ_comm_field`), the read
projections (`cutReadProj_fibre_idem`), the grade laws (`cutCore_hGRcopy_of_pins` and its companions, with the
readings of the copy, the counit and the root), the unit laws of the copy, the counit and the root
(`cutUnits_copy`, `cutUnits_counit`, `cutUnits_root`) and the passages of the powers of the code
(`cutPassageK_word`); the multiplicity of the corners of `A`, its resolution, the centre choices of the opened points
of `X` and the implementers at the gates are data of the inputs. The tables of the record are the untagged ones
(`PhysTagsC.unit`). With the fixed-table transfer (`CutTransfer`) and the algebraic cups of the letters
(`recordZ_cupF_algebraic`) the inputs at the cut with algebraic tables follow (`CutFields.nonempty_inputs`); at every
presentation they give the premise of `RecordsFromCut` (`recordsCut_hT`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity ZChart zChartL)
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs (RReal)
open Matrix

section Compress

variable {q' : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q') (Fin q') K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P' : Palette.PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

/-- **A multiple of a diagram of the enlarged record palette, read on the realized words and compressed by the record
charts, is ray-realized in the record palette at refined tags**, read along equalities of the words. -/
theorem recordZ_rReal_compress (Z : ZChart P' words) {X Y X₁ Y₁ X' Y' : Word (PLetter L.period)}
    (hz : Palette.zRealize X = X₁) (hzY : Palette.zRealize Y = Y₁) (a : X₁ = X') (b : Y₁ = Y')
    (Dg : Diagram (Palette.recordPaletteX P' words Z.proj).Gen X' Y') (s : ℂ)
    (E : Mat (Palette.statePalette P' words).dim X₁ Y₁)
    (hE : E = (s • @id (Mat (Palette.statePalette P' words).dim X' Y')
      ((Palette.recordPaletteX P' words Z.proj).read' Dg)).submatrix
        (Equiv.cast (congrArg (Index (Palette.statePalette P' words).dim) b))
        (Equiv.cast (congrArg (Index (Palette.statePalette P' words).dim) a))) :
    RReal (F := Palette.recordZPalette P' words Z)
      ((zChartL Z Y)ᴴ * E.submatrix (Equiv.cast (congrArg (Index (Palette.statePalette P' words).dim) hzY))
        (Equiv.cast (congrArg (Index (Palette.statePalette P' words).dim) hz)) * zChartL Z X) := by
  subst hz hzY a b hE
  refine (RReal.smul (RReal.of_diagram (F := Palette.recordZPalette P' words Z) (.gen Dg)) s).congr ?_
  simp only [Equiv.cast_refl, Equiv.coe_refl, Matrix.submatrix_id_id]
  rw [Matrix.mul_smul, Matrix.smul_mul]
  rfl

end Compress

namespace Ribbon

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

/-- **The coupon maps at refined tags are ray-realized** in the record palette at refined tags (Lemma 17.27): the
field `hgRZf` of the maps read at the cut. -/
theorem gRZf_rReal
    (Z : ZChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (c : Fin (cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).coupons)
    (hc : RoleParity (cutRole Lf hdiag scale frt hr₀ hrh₀ hW₀ c)) :
    RReal (F := cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ Z) (gRZf Lf hdiag scale frt hr₀ hrh₀ hW₀ Z c) := by
  obtain ⟨s, h⟩ := physStateGen_eq hdiag scale frt hr₀ hrh₀ hW₀ (cutRole Lf hdiag scale frt hr₀ hrh₀ hW₀ c) hc
  set k := cutRole Lf hdiag scale frt hr₀ hrh₀ hW₀ c
  have hX := Palette.codeFree_ofList (compiledLetterIdx Lf.period).symm
    ((cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).input c)
  have hY := Palette.codeFree_ofList (compiledLetterIdx Lf.period).symm
    ((cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).output c)
  rw [Matrix.mul_smul, Matrix.smul_mul] at h
  exact (recordZ_rReal_compress Z (Palette.zRealize_codeFree _ hX) (Palette.zRealize_codeFree _ hY)
    (ofList_physσ_map Lf k.input) (ofList_physσ_map Lf (k.output (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
    (.gen (.old (.pal (Palette.PalGen.role k hc)))) s _ h).congr (Palette.recordZ_reindex Z hX hY _).symm

section Data

variable [NeZero Lf.period]

variable (Lf hdiag scale frt hr₀ hrh₀ hW₀) in
/-- **The maps of the record palette read by the assembly at the cut, at a chart of the record code letter**: the
controlled projectors of the strand, of the typed `X` and of the lines (`cutRQc`) with their scales, the read
projections (`cutReadProj`), the COPY cup of the strand as the cup of the loop average, and the coupon maps at refined
tags (`gRZf_rReal`, `cutReadProj_gRZf`). -/
def cutPd (Z : ZChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
    (hZproj : Z.proj = Palette.statePZ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (cCopy cCounit cA cX cV : ℂ) (sc : CompiledLetter Lf.period → ℂ) :
    CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀ where
  Z := Z
  cCopy := cCopy
  cCounit := cCounit
  RQ x := cutRQc _ _ Z cA cX cV ((compiledLetterIdx Lf.period).symm x)
  h_rq x := cutRQc_real _ _ Z cA cX cV _
  rqScale x := sc ((compiledLetterIdx Lf.period).symm x)
  Ab := .letter (some CompiledLetter.even)
  Aw := .letter (some CompiledLetter.even)
  ω := (Palette.recordZCupA Z).1
  hω := Palette.recordZCupA_rReal Z
  hgRZf c h := gRZf_rReal Z c h
  hZalg := hZalg
  hPz := Palette.statePZ_hPz Z hZproj
  RP x := Palette.cutReadProj Z ((compiledLetterIdx Lf.period).symm x)
  hRP x := Palette.cutReadProj_real Z _
  hRPline ℓ := by
    have key : ∀ x, (compiledLetterIdx Lf.period).symm x = CompiledLetter.ofLine ℓ →
        Palette.cutReadProj Z ((compiledLetterIdx Lf.period).symm x) = 1 := fun x hx => by
      rw [hx]
      exact Palette.cutReadProj_line Z ℓ.1 ℓ.2
    exact key _ (Equiv.symm_apply_apply _ _)
  hgRP c h := cutReadProj_gRZf Z c h

end Data

section Core

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Odd.Record LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (statePalette GradeTagsA GradedMulR gradeOf lmulA rmulA unitReadA
  StateMatrixUnits)

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  {Dp : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] (B : ℕ)
  (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))

open scoped Notation.Tu Notation.Rg_Pp

set_option hygiene false in
local notation "Cf" => cutCodeFibre pd R Pl O

open scoped Notation.mL_mR SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA

/-- **The inputs of the records assembly at the cut, by their producers**, at a reading `R` of the palette with field
lines on states, pointed labels `Pl`, opened points `O` of the code letter and matrix-unit states `f` of the strand:
on the fibre `cutFibre`, the plain palette `cutPlain`, the code fibre `cutCodeFibre` and the matrix units `cutUnitL`,
`cutUnitR`, the data of the inputs and the hypotheses of the producers of their laws Lemma 17.27. -/
structure CutFields where
  -- the controlled projectors, read projections and scales of the maps read
  cA : ℂ
  cX : ℂ
  cV : ℂ
  sc : CompiledLetter Lf.period → ℂ
  h_rq : ∀ x, pd.RQ x = cutRQc _ _ pd.Z cA cX cV ((compiledLetterIdx Lf.period).symm x)
  hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x)
  hsc : ∀ x, pd.rqScale x = sc ((compiledLetterIdx Lf.period).symm x)
  -- grades acting on the labels
  Gl : Type
  [gG : CommGroup Gl]
  [fG : Fintype Gl]
  [dG : DecidableEq Gl]
  [aG : MulAction Gl Lab]
  [nD : NeZero Dp]
  tagTr : Fin Dp → Gl
  -- the code maps are literal in the record palette at refined tags
  hOps : OpsLiteral ((Palette.recordZReading pd.Z R).openedCodeFibre Pl O
      (barePlain ((Palette.recordZReading pd.Z R).regularFibre Pl)))
    (Palette.recordZCodeOps _ _ pd.Z pd.cCopy pd.cCounit)
  -- the lines
  lineR : LineLetter Lf.period → Equiv.Perm Lab
  hlines : ∀ (ℓ : LineLetter Lf.period) (b c : Lab),
    Fintype.card ((Rg).Idx (.letter (cutL (CompiledLetter.ofLine ℓ))) b c) = if c = lineR ℓ b then 1 else 0
  hLdual : ∀ (r : Fin Lf.period) (b : Bool) (m : Lab), lineR (-r, !b) (lineR (r, b) m) = m
  -- the tags of the letters in the fibre
  Gy : PLetter Lf.period → Type
  [fGy : ∀ y, Fintype (Gy y)]
  [dGy : ∀ y, DecidableEq (Gy y)]
  Tf : ∀ y, Gy y → ∀ a b, Matrix ((Rg).Idx (.letter y) a b) ((Rg).Idx (.letter y) a b) ℂ
  M : PLetter Lf.period → ℕ
  grOf : ∀ y, Gy y → Gl
  TF : TagFamilies Rg Gy Tf M grOf (· = cutL .even)
  [nB : NeZero B]
  μ : ℕ
  [nμ : NeZero μ]
  hMA : M (cutL .even) = B * B * μ
  hμ1 : μ = 1
  hone : ∀ y, y ≠ cutL .even → ∀ g a b, Tf y g a b = 1
  hsub : ∀ y, y ≠ cutL .even → Subsingleton (Gy y)
  hM : ∀ y, y ≠ cutL .even → ∀ l l', Fintype.card ((Rg).Idx (.letter y) l l') ≤ M y
  tagIx : ∀ x : Fin (Fintype.card (CompiledLetter Lf.period)), Fin Dp →
    Gy (some ((compiledLetterIdx Lf.period).symm x))
  htagIx : Function.Injective (tagIx (compiledLetterIdx Lf.period .even))
  htagGrade : ∀ v, grOf (cutL .even) (tagIx (compiledLetterIdx Lf.period .even) v) = tagTr v
  hxShift : ∀ (b : Bool) (l l' : Lab), (Rg).Idx (.letter (cutL (.odd b))) l l' → ∃ g : Gl, g • l = l'
  ιA : ∀ y, Gy y → Gy y
  hιA : Function.Involutive (ιA (cutL .even))
  hιg : ∀ g, grOf (cutL .even) (ιA (cutL .even) g) = (grOf (cutL .even) g)⁻¹
  blkOf : Gy (cutL .even) → Blk × Blk
  hιblk : ∀ g, blkOf (ιA _ g) = (blkOf g).swap
  -- the centre choices of the opened points on a typed `X` and its dual, a pair of blocks (Lemma 17.27: the
  -- output tags specify the block and k, and a tag specifies a full opened point, including the two centre
  -- choices)
  blkXv : Bool → Fin Dp → Blk × Blk
  hRQXblk : ∀ (o : Bool) (v : Fin Dp) (b c : Lab),
    codeCompOf Cf ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b c v =
      (∑ p, mL (cutL (.odd o)) (blkXv o v).1 p p b c) * (∑ q, mR (cutL (.odd o)) (blkXv o v).2 q q b c) *
        codeCompOf Cf ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b c v
  impl : GateImpls Blk B Lf.period Lab
  -- the generated product of the strand is associative, unital and Frobenius as a matrix Lemmas 17.27 and 17.16
  hstrand : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
    (hr : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)))
    (hw₁ : cutSigIn Tu Rf .copy = [(physRoles Tu Rf).letter .even])
    (hw₂ : cutSigOut Tu Rf .copy = [(physRoles Tu Rf).letter .even, (physRoles Tu Rf).letter .even])
    (hv₀ : cutSigIn Tu Rf .root = []) (hv₁ : cutSigOut Tu Rf .root = [(physRoles Tu Rf).letter .even]),
    StrandLaws pd (cutMulG pd Tu Rf hc hw₁ hw₂) (cutUnitG pd Tu Rf hr hv₀ hv₁)
  -- the generated actions of the strand on the odd letters are unital Frobenius module actions (Section 17;
  -- Lemma 17.16)
  hactX : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (hs : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.split o))))
    (hs₁ : cutSigIn Tu Rf (.split o) = [(physRoles Tu Rf).letter (.odd o)])
    (hs₂ : cutSigOut Tu Rf (.split o) = [(physRoles Tu Rf).letter (.odd o), (physRoles Tu Rf).letter .even])
    (hcu : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cup o))))
    (hca : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cap (!o)))))
    (h₁ : cutSigIn Tu Rf (.cup o) = [(physRoles Tu Rf).letter .even])
    (h₂ : cutSigOut Tu Rf (.cup o) = [(physRoles Tu Rf).letter (.odd o), (physRoles Tu Rf).letter (.odd (!o))])
    (h₃ : cutSigIn Tu Rf (.cap (!o)) = [(physRoles Tu Rf).letter (.odd (!o)), (physRoles Tu Rf).letter (.odd o)])
    (h₄ : cutSigOut Tu Rf (.cap (!o)) = [])
    (hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
    (hr : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)))
    (hw₁ : cutSigIn Tu Rf .copy = [(physRoles Tu Rf).letter .even])
    (hw₂ : cutSigOut Tu Rf .copy = [(physRoles Tu Rf).letter .even, (physRoles Tu Rf).letter .even])
    (hv₀ : cutSigIn Tu Rf .root = []) (hv₁ : cutSigOut Tu Rf .root = [(physRoles Tu Rf).letter .even]),
    LeftActLaws pd (cutActLXG pd Tu Rf o hcu hca h₁ h₂ h₃ h₄)
      (pd.RP (compiledLetterIdx Lf.period (.odd o))) (cutMulG pd Tu Rf hc hw₁ hw₂)
        (cutUnitG pd Tu Rf hr hv₀ hv₁) ∧
      RightActLaws pd (cutActRXG pd Tu Rf o hs hs₁ hs₂)
        (pd.RP (compiledLetterIdx Lf.period (.odd o))) (cutMulG pd Tu Rf hc hw₁ hw₂)
        (cutUnitG pd Tu Rf hr hv₀ hv₁)
  -- the generated exchange of the strand past a line is natural for the product, unital and unitary Lemma 17.19
  hswap : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (ℓ : LineLetter Lf.period) (o : Bool)
    (hcu : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cup o))))
    (he : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.exch ℓ o))))
    (hf : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.exch ℓ (!o)))))
    (hc₁ : cutSigIn Tu Rf (.cup o) = [(physRoles Tu Rf).letter .even])
    (hc₂ : cutSigOut Tu Rf (.cup o) = [(physRoles Tu Rf).letter (.odd o), (physRoles Tu Rf).letter (.odd (!o))])
    (he₁ : cutSigIn Tu Rf (.exch ℓ o) = [(physRoles Tu Rf).letter (.line ℓ.1 ℓ.2), (physRoles Tu Rf).letter (.odd o)])
    (he₂ : cutSigOut Tu Rf (.exch ℓ o) = [(physRoles Tu Rf).letter (.odd o), (physRoles Tu Rf).letter (.line ℓ.1 ℓ.2)])
    (hf₁ : cutSigIn Tu Rf (.exch ℓ (!o)) =
      [(physRoles Tu Rf).letter (.line ℓ.1 ℓ.2), (physRoles Tu Rf).letter (.odd (!o))])
    (hf₂ : cutSigOut Tu Rf (.exch ℓ (!o)) =
      [(physRoles Tu Rf).letter (.odd (!o)), (physRoles Tu Rf).letter (.line ℓ.1 ℓ.2)])
    (hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
    (hr : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)))
    (hw₁ : cutSigIn Tu Rf .copy = [(physRoles Tu Rf).letter .even])
    (hw₂ : cutSigOut Tu Rf .copy = [(physRoles Tu Rf).letter .even, (physRoles Tu Rf).letter .even])
    (hv₀ : cutSigIn Tu Rf .root = []) (hv₁ : cutSigOut Tu Rf .root = [(physRoles Tu Rf).letter .even]),
    SwapLaws (cutSwapG pd Tu Rf ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂)
      (cutMulG pd Tu Rf hc hw₁ hw₂) (cutUnitG pd Tu Rf hr hv₀ hv₁)
  -- the cups of the letters
  hcupStd : ∀ x : CompiledLetter Lf.period,
    CupStandard Rg ⟨(cutPalB pd).read' (.gen ⟨.cup x, rfl, rfl⟩), (cutPalB pd).read_mem _⟩
  hC2 : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (x : CompiledLetter Lf.period) (l m : Lab),
    capKB (physRoles Tu Rf) (Pp).fibre (physLetterT Tu Rf) (cutLB Tu Rf) x m l =
      (cupKB (physRoles Tu Rf) (Pp).fibre (physLetterT Tu Rf) (cutLB Tu Rf) x l m)ᴴ
  hC3 : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (g : Gy (cutA Tu Rf)) (l m : Lab),
    Tf _ g l m * cupKBA (physRoles Tu Rf) (Pp).fibre (physLetterT Tu Rf) (cutLB Tu Rf) l m =
      cupKBA (physRoles Tu Rf) (Pp).fibre (physLetterT Tu Rf) (cutLB Tu Rf) l m * (Tf _ (ιA _ g) m l)ᵀ
  -- the matrix-unit states of the strand
  hf : StateMatrixUnits _ _ R f
  -- the controlled projectors: algebraic, the tags of `A`, supports on `X`, scales
  hRQalg : ∀ x i j, IsAlgebraic ℚ (pd.RQ x i j)
  hRQA : ∀ (v : Fin Dp) (b c : Lab),
    codeCompOf Cf ⟨pd.RQ (compiledLetterIdx Lf.period .even), pd.RQ_memB _⟩ b c v =
      Tf (cutL .even) (tagIx (compiledLetterIdx Lf.period .even) v) b c
  hRQX : ∀ (o : Bool) (v : Fin Dp) (b c : Lab), c ≠ tagTr v • b →
    codeCompOf Cf ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b c v = 0
  hScale : ∀ x, pd.rqScale x ≠ 0
  hScaleA : pd.rqScale (compiledLetterIdx Lf.period .even) = 1
  hScaleAlg : ∀ x, IsAlgebraic ℚ (pd.rqScale x)
  -- the components of the controlled projectors at the compiled letters
  hallSum : ∀ (c : CompiledLetter Lf.period)
    (hB : cutRQc _ _ pd.Z cA cX cV c ∈ (cutPalB pd).homSpan (.letter (some c))
      (.tensor (.letter none) (.letter (some c))))
    (hP : Palette.cutReadProj pd.Z c ∈ (cutPalB pd).homSpan (.letter (some c)) (.letter (some c))) (a b : Lab),
    ∑ t, codeCompOf Cf ⟨_, hB⟩ a b t = (Rg).map ⟨_, hP⟩ a b
  hallProj : ∀ (c : CompiledLetter Lf.period)
    (hB : cutRQc _ _ pd.Z cA cX cV c ∈ (cutPalB pd).homSpan (.letter (some c))
      (.tensor (.letter none) (.letter (some c))))
    (hP : Palette.cutReadProj pd.Z c ∈ (cutPalB pd).homSpan (.letter (some c)) (.letter (some c))) (t : Fin Dp)
    (a b : Lab),
    codeCompOf Cf ⟨_, hB⟩ a b t * (Rg).map ⟨_, hP⟩ a b = codeCompOf Cf ⟨_, hB⟩ a b t ∧
      (Rg).map ⟨_, hP⟩ a b * codeCompOf Cf ⟨_, hB⟩ a b t = codeCompOf Cf ⟨_, hB⟩ a b t
  hallSq : ∀ (o : Bool) (c : CompiledLetter Lf.period), c = .odd o →
    ∀ (hB : cutRQc _ _ pd.Z cA cX cV c ∈ (cutPalB pd).homSpan (.letter (some c))
      (.tensor (.letter none) (.letter (some c)))) (t : Fin Dp) (a b : Lab),
    codeCompOf Cf ⟨_, hB⟩ a b t * codeCompOf Cf ⟨_, hB⟩ a b t = sc c • codeCompOf Cf ⟨_, hB⟩ a b t
  hallComm : ∀ (c : CompiledLetter Lf.period), ActsOn c →
    ∀ (hB : cutRQc _ _ pd.Z cA cX cV c ∈ (cutPalB pd).homSpan (.letter (some c))
      (.tensor (.letter none) (.letter (some c)))) (t : Fin Dp) i p q (a b : Lab),
    codeCompOf Cf ⟨_, hB⟩ a b t * mL (some c) i p q a b = mL (some c) i p q a b * codeCompOf Cf ⟨_, hB⟩ a b t ∧
      codeCompOf Cf ⟨_, hB⟩ a b t * mR (some c) i p q a b = mR (some c) i p q a b * codeCompOf Cf ⟨_, hB⟩ a b t
  -- the grade factors of the tags of `A`
  D₀ : ℕ
  gt : Fin D₀ → (R.w αA ⟶ R.w αA)
  shift : Fin D₀ → Lab → Lab
  HG : GradeTagsA _ _ R Pl gt shift
  tagTr₀ : Fin D₀ → Gl
  mulIdx : Fin D₀ → Fin D₀ → Fin D₀
  hgm : GradedMulR _ _ R gt mulIdx
  htm : ∀ s t, tagTr₀ (mulIdx s t) = tagTr₀ s * tagTr₀ t
  tA : Gy (cutL .even) → (R.w αA ⟶ R.w αA)
  hT1 : ∀ g a b, Tf (cutL .even) g a b = (cutReadingB pd R).fibreMor Pl (strandConj pd R (tA g)) a b
  hT2 : ∀ h, ∑ g ∈ Finset.univ.filter (fun g => grOf (cutL .even) g = h), tA g = gradeOf gt tagTr₀ h
  t₀ : Fin D₀
  hP : unitReadA _ _ R ≫ gt t₀ = unitReadA _ _ R
  ht₀ : tagTr₀ t₀ = 1
  hl : ∀ k, mulIdx t₀ k = k
  hr : ∀ k, mulIdx k t₀ = k
  hz : ∀ i p q', f i p q' ≫ gt t₀ = f i p q'
  hT4 : ∀ g, tA g = gradeOf gt tagTr₀ (grOf _ g) ≫ lmulA _ _ R (∑ p, f (blkOf g).1 p p) ≫
    rmulA _ _ R (∑ q', f (blkOf g).2 q' q')
  -- the unit laws of the coupon maps beyond the copy, the counit and the root
  hmSplit : UnitLawSplit Tu Pp mL mR
  hmCup : UnitLawCup Tu Pp mL mR
  hmCap : UnitLawCap Tu Pp mL mR
  hmEdge : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) i p q (a c : Lab),
    cutShape Tu Rf Pp (unitConjF (impl.edgeΨ o a c) mL) (cutSigOut Tu Rf (.edge o)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.edge o) h a c =
      cutRoleF Tu Rf Pp (.edge o) h a c * cutShape Tu Rf Pp mR (cutSigIn Tu Rf (.edge o)) 0 i q p a c ∧
    cutShape Tu Rf Pp (unitConjF (impl.edgeΦ o a c) mR) (cutSigOut Tu Rf (.edge o)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.edge o) h a c =
      cutRoleF Tu Rf Pp (.edge o) h a c * cutShape Tu Rf Pp mL (cutSigIn Tu Rf (.edge o)) 0 i q p a c
  hmEvenField : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (r : Fin Lf.period)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.evenField r)))) i p q (a c : Lab),
    cutShape Tu Rf Pp (unitConjF (impl.evenFieldL r a c) mL) (cutSigOut Tu Rf (.evenField r)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.evenField r) h a c =
      cutRoleF Tu Rf Pp (.evenField r) h a c * cutShape Tu Rf Pp mL (cutSigIn Tu Rf (.evenField r)) 1 i p q a c ∧
    cutShape Tu Rf Pp (unitConjF (impl.evenFieldR r a c) mR) (cutSigOut Tu Rf (.evenField r)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.evenField r) h a c =
      cutRoleF Tu Rf Pp (.evenField r) h a c * cutShape Tu Rf Pp mR (cutSigIn Tu Rf (.evenField r)) 1 i p q a c
  hmOddField : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (r : Fin Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.oddField r o)))) i p q (a c : Lab),
    cutShape Tu Rf Pp (unitConjF (impl.oddFieldL r o a c) mL) (cutSigOut Tu Rf (.oddField r o)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.oddField r o) h a c =
      cutRoleF Tu Rf Pp (.oddField r o) h a c * cutShape Tu Rf Pp mL (cutSigIn Tu Rf (.oddField r o)) 1 i p q a c ∧
    cutShape Tu Rf Pp (unitConjF (impl.oddFieldR r o a c) mR) (cutSigOut Tu Rf (.oddField r o)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.oddField r o) h a c =
      cutRoleF Tu Rf Pp (.oddField r o) h a c * cutShape Tu Rf Pp mR (cutSigIn Tu Rf (.oddField r o)) 1 i p q a c
  hmOddLeaf : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (r : Fin Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.oddLeaf r o)))) i p q (a c : Lab),
    cutRoleF Tu Rf Pp (.oddLeaf r o) h a c *
        cutShape Tu Rf Pp (unitConjF (impl.oddLeaf r o a c) mL) (cutSigIn Tu Rf (.oddLeaf r o)) 1 i p q a c =
      cutRoleF Tu Rf Pp (.oddLeaf r o) h a c * cutShape Tu Rf Pp mR (cutSigIn Tu Rf (.oddLeaf r o)) 1 i p q a c
  hmExch : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (ℓ : LineLetter Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.exch ℓ o)))) i p q (a c : Lab),
    cutShape Tu Rf Pp (unitConjF (impl.exchL ℓ o a c) mL) (cutSigOut Tu Rf (.exch ℓ o)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.exch ℓ o) h a c =
      cutRoleF Tu Rf Pp (.exch ℓ o) h a c * cutShape Tu Rf Pp mL (cutSigIn Tu Rf (.exch ℓ o)) 1 i p q a c ∧
    cutShape Tu Rf Pp (unitConjF (impl.exchR ℓ o a c) mR) (cutSigOut Tu Rf (.exch ℓ o)) 0 i p q a c *
        cutRoleF Tu Rf Pp (.exch ℓ o) h a c =
      cutRoleF Tu Rf Pp (.exch ℓ o) h a c * cutShape Tu Rf Pp mR (cutSigIn Tu Rf (.exch ℓ o)) 1 i p q a c
  hmBlock : UnitLawBlock Tu Pp mL mR
  hmBend : UnitLawBend Tu Pp mL mR
  -- the loop average at a label
  hAw : pd.Aw = αA
  x₀ : Lab
  Y : Type
  y : Lab → Y
  qw : ℂ
  hqw : qw ≠ 0
  hdep : ∀ (m : ℕ) (N : Mat (cutPalB pd).dim (kWord (ι := CompiledLetter Lf.period) m) .empty)
      (_ : RReal (F := cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ pd.Z) N)
    (hN : N ∈ (cutPalB pd).homSpan (kWord (ι := CompiledLetter Lf.period) m) .empty)
    (w : PIdx Dp (kWord (ι := CompiledLetter Lf.period) m)),
    ∃ g : Y → ℂ, ∀ b, rval Cf b N hN w = g (y b)
  hwt : ∀ g : Y → ℂ, ∑ b, loopWeight (Pp).fibre pd.ω pd.ω_memB x₀ b * g (y b) =
    qw * ((Fintype.card Lab : ℂ)⁻¹ * ∑ x, g (y x))

end Core

section Passage

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Odd.Record LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (statePalette)

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  {Dp : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)

/-- **Every power of the code passes the strand literally at the cut**, for any word equal to the strand. -/
theorem cutPassageK_word (hO : OpsLiteral (cutCodeFibre pd R Pl O) (cutOpsB pd)) {W : Word (PLetter Lf.period)}
    (hW : W = .letter (some CompiledLetter.even)) (m : ℕ) :
    ∃ (M : Mat (cutPalB pd).dim (.tensor (kWord (ι := CompiledLetter Lf.period) m) W)
      (.tensor W (kWord (ι := CompiledLetter Lf.period) m))) (hM : RReal M),
      PassageK (cutCodeFibre pd R Pl O) m M hM.mem := by
  subst hW
  exact cutPassageK pd R Pl O hO .even m

end Passage

section CoreDef

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Odd.Record LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (statePalette)


attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable [NeZero Lf.period] {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀}
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))}
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab}
  {Dp : ℕ} {O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp}
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}

/-- **The inputs of the records assembly at the cut from their producers** (Lemma 17.27): every field of
`CutRecordCore` is the named producer applied to the data and hypotheses of `CutFields`, on the untagged record
tables. -/
def CutFields.core (F : CutFields pd R Pl O B f) : CutRecordCore (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) where
  toCutPalData := pd
  htag := PhysTagsC.unit_algebraic
  J₀ := Lab
  Gl := F.Gl
  gG := F.gG
  fG := F.fG
  dG := F.dG
  aG := F.aG
  D := Dp
  nD := F.nD
  tagTr := F.tagTr
  line := fun _ => False
  neutral := fun _ => False
  evenSort := fun _ => False
  reader := fun _ => ∅
  Rg := cutFibre pd R Pl
  Pp := cutPlain pd R Pl
  Dp := Dp
  C := cutCodeFibre pd R Pl O
  e := Equiv.refl _
  hO := cutOps_literal pd R Pl O _ F.hOps
  lineR := F.lineR
  hlines := F.hlines
  hLdual := F.hLdual
  Gy := F.Gy
  fGy := F.fGy
  dGy := F.dGy
  Tf := F.Tf
  M := F.M
  grOf := F.grOf
  TF := F.TF
  B := B
  nB := F.nB
  μ := F.μ
  nμ := F.nμ
  hMA := F.hMA
  hμ12 := Or.inl F.hμ1
  par _ _ _ _ := 0
  hparMap f a b := map_gradingZero _ f a b
  hparJ := J_gradingZero _
  hqueer h := absurd (F.hμ1.symm.trans h) (by decide)
  hone := F.hone
  hsub := F.hsub
  hM := F.hM
  tagIx := F.tagIx
  htagIx := F.htagIx
  htagGrade := F.htagGrade
  hxShift := F.hxShift
  ιA := F.ιA
  hιA := F.hιA
  hιg := F.hιg
  hcupStd := F.hcupStd
  hC2 := F.hC2
  hC3 := F.hC3
  Blk := Blk
  mL := cutUnitL pd R Pl f
  mR := cutUnitR pd R Pl f
  hmActA := cutMatrixUnits_A (pd := pd) (R := R) Pl F.hf
  hmActX := cutMatrixUnits_X (pd := pd) (R := R) Pl F.hf F.hRP
  upar _ _ := 0
  hmPar _ _ _ _ _ _ _ := ⟨unitPar_zero _, unitPar_zero _⟩
  blkOf := F.blkOf
  hιblk := F.hιblk
  blkXv := F.blkXv
  hRQXblk := F.hRQXblk
  impl := F.impl
  implDeg _ _ := 0
  hupar2 _ _ _ := rfl
  hparEmpty _ _ _ := rfl
  hread := ⟨{ Q := Q, d := d, R := R }⟩
  hpvEven a i := by
    simp only [SymPlGH.Algebra.Super.gradingOp, SymPlGH.Algebra.Super.sgn_zero, Matrix.diagonal_one,
      Matrix.one_mulVec]
  himplDeg _ _ _ _ h := (h (by simp)).elim
  hstrand := F.hstrand
  hswap := F.hswap
  hactX := F.hactX
  hRQalg := F.hRQalg
  hRQA := F.hRQA
  hRQX := F.hRQX
  hRQsum := cutRQ_sum_field pd R Pl O F.cA F.cX F.cV F.h_rq F.hRP F.hallSum
  hRPidem := cutReadProj_fibre_idem pd F.hRP (cutFibre pd R Pl)
  hRQP := cutRQ_projR_field pd R Pl O F.cA F.cX F.cV F.h_rq F.hRP F.hallProj
  hScale := F.hScale
  hScaleA := F.hScaleA
  hRQsq := cutRQ_sq_field pd R Pl O F.cA F.cX F.cV F.sc F.h_rq F.hsc F.hallSq
  hScaleAlg := F.hScaleAlg
  hGRcopy := letI := F.gG; letI := F.dG; letI := F.fGy;
    cutCore_hGRcopy_of_pins (pd := pd) (R := R) (Pl := Pl) (gt := F.gt)
    (T := PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) (Pp := cutPlain pd R Pl) (Tf := F.Tf) (grOf := F.grOf)
    (tA := F.tA) (HG := F.HG) (tagTr := F.tagTr₀) (hgm := F.hgm) (htm := F.htm) (hT1 := F.hT1) (hT2 := F.hT2)
    (fun Rf h => cutReadingB_G_copy (pd := pd) (Rd := R) (T := PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (R' := Rf) h)
  hGRcounit := letI := F.gG; letI := F.dG; letI := F.fGy;
    cutCore_hGRcounit_of_pins (pd := pd) (R := R) (Pl := Pl) (gt := F.gt)
    (T := PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) (Pp := cutPlain pd R Pl) (Tf := F.Tf) (grOf := F.grOf)
    (tA := F.tA) (HG := F.HG) (tagTr := F.tagTr₀) (hT1 := F.hT1) (hT2 := F.hT2) F.hP F.ht₀
    (fun Rf h => cutReadingB_G_counit (pd := pd) (Rd := R) (T := PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (R' := Rf) h)
  hGRroot := letI := F.gG; letI := F.dG; letI := F.fGy;
    cutCore_hGRroot_of_pins (pd := pd) (R := R) (Pl := Pl) (gt := F.gt)
    (T := PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) (Pp := cutPlain pd R Pl) (Tf := F.Tf) (grOf := F.grOf)
    (tA := F.tA) (HG := F.HG) (tagTr := F.tagTr₀) (hT1 := F.hT1) (hT2 := F.hT2) F.hP F.ht₀
    (fun Rf h => cutReadingB_G_root (pd := pd) (Rd := R) (T := PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (R' := Rf) h)
  hTagBlk := letI := F.gG; letI := F.dG; letI := F.fGy;
    cutCore_hTagBlk_of_pins (pd := pd) (R := R) (Pl := Pl) (gt := F.gt) (Tf := F.Tf) (grOf := F.grOf)
    (tA := F.tA) (HG := F.HG) (tagTr := F.tagTr₀) (hgm := F.hgm) (hT1 := F.hT1) (hT2 := F.hT2) F.hl F.hr
    (f := f) F.hz F.blkOf F.hT4
  hGRm := letI := F.gG; letI := F.dG; letI := F.fGy;
    cutCore_hGRm_of_pins (pd := pd) (R := R) (Pl := Pl) (gt := F.gt) (Tf := F.Tf) (grOf := F.grOf)
    (tA := F.tA) (HG := F.HG) (tagTr := F.tagTr₀) (hgm := F.hgm) (hT1 := F.hT1) (hT2 := F.hT2) F.hl F.hr
    (f := f) F.hz
  hRQm := cutRQ_comm_field pd R Pl O f F.cA F.cX F.cV F.h_rq F.hallComm
  hmCopy := cutUnits_copy (pd := pd) (Rd := R) (Pl := Pl) (T := PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (f := f) F.hf
  hmCounit := cutUnits_counit (pd := pd) (Rd := R) (Pl := Pl) (T := PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (f := f) F.hf
  hmRoot := cutUnits_root (pd := pd) (Rd := R) (Pl := Pl) (T := PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (f := f)
  hmSplit := F.hmSplit
  hmCup := F.hmCup
  hmCap := F.hmCap
  hmEdge Rf o h i p q a c :=
    ⟨(edgeLaw_even (zero_mul _) (cutParPow_zero _ Rf _ _ _ a c)).mpr (F.hmEdge Rf o h i p q a c).1,
      (edgeLaw_even (zero_mul _) (cutParPow_zero _ Rf _ _ _ a c)).mpr (F.hmEdge Rf o h i p q a c).2⟩
  hTfPar g l m := by
    simp only [SymPlGH.Algebra.Super.gradingOp, SymPlGH.Algebra.Super.sgn_zero, Matrix.diagonal_one, Matrix.mul_one,
      Matrix.one_mul]
  hmEvenField Rf r h i p q a c := by
    simp only [cutParPow, mul_zero, SymPlGH.Algebra.SuperStar.gradingOp_zero, shapeAt_one, Matrix.one_mul]
    exact F.hmEvenField Rf r h i p q a c
  hmOddField Rf r o h i p q a c := by
    simp only [cutParPow, mul_zero, SymPlGH.Algebra.SuperStar.gradingOp_zero, shapeAt_one, Matrix.one_mul]
    exact F.hmOddField Rf r o h i p q a c
  hmOddLeaf Rf r o h i p q a c := by
    simp only [cutParPow, mul_zero, SymPlGH.Algebra.SuperStar.gradingOp_zero, shapeAt_one, Matrix.one_mul]
    exact F.hmOddLeaf Rf r o h i p q a c
  hmExch Rf ℓ o h i p q a c := by
    simp only [cutParPow, mul_zero, SymPlGH.Algebra.SuperStar.gradingOp_zero, shapeAt_one, Matrix.one_mul]
    exact F.hmExch Rf ℓ o h i p q a c
  hmBlock := F.hmBlock
  hmBend := F.hmBend
  x₀ := F.x₀
  Mk m := Classical.choose (cutPassageK_word pd R Pl O (cutOps_literal pd R Pl O _ F.hOps) F.hAw m)
  hMk m := (Classical.choose_spec (cutPassageK_word pd R Pl O (cutOps_literal pd R Pl O _ F.hOps) F.hAw m)).choose
  hpass m :=
    (Classical.choose_spec (cutPassageK_word pd R Pl O (cutOps_literal pd R Pl O _ F.hOps) F.hAw m)).choose_spec
  Y := F.Y
  y := F.y
  qw := F.qw
  hqw := F.hqw
  hdep := F.hdep
  hwt := F.hwt

/-- **The fixed-table transfer of the inputs at the cut** (Theorem 17.1): inputs at the cut whose
cups of the letters are algebraic give inputs at the cut with algebraic tables, for the record tags `T`. -/
def CutTransfer (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) : Prop :=
  ∀ I : CutRecordCore T, (∀ x i j, IsAlgebraic ℚ ((cutGenRead I.toCutPalData (.cup x)).1 i j)) →
    Nonempty (CutRecordInputs T)

/-- **The fixed-table transfer holds** (`cutRecordInputs_of_core`). -/
theorem cut_transfer (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) : CutTransfer T :=
  fun I h => cutRecordInputs_of_core I h

/-- **The inputs of the records assembly at the cut with algebraic tables from their producers** (Theorem 17.1): the
inputs `CutFields.core` through the fixed-table transfer, the cups of the letters of the record palette at refined
tags being algebraic. -/
theorem CutFields.nonempty_inputs (F : CutFields pd R Pl O B f)
    (htr : CutTransfer (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀)) :
    Nonempty (CutRecordInputs (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀)) :=
  htr F.core (fun x i j => by
    exact Palette.recordZ_cupF_algebraic (cutRoles₀ Lf hdiag scale frt hr₀ hrh₀ hW₀) (compiledLetterIdx Lf.period).symm
      (fun x => (compiledLetterIdx Lf.period).symm_apply_apply x) pd.Z x i j)

end CoreDef

section Presentation

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette)

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable (Lf hdiag scale frt hr₀ hrh₀ hW₀) in
/-- **The inputs of the records assembly at the cut at a presentation**: the maps read, a reading of the palette with
field lines on states into the dagger Karoubi envelope of a monoidal dagger category, pointed labels, opened points of
the code letter, matrix-unit states of the strand, and the data and producer hypotheses of the inputs there. -/
structure CutRecordAt [NeZero Lf.period] : Type (max 1 (u + 1) (v + 1)) where
  pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀
  Q : Type u
  [cQ : Category.{v} Q]
  [pQ : Preadditive Q]
  [lQ : Linear ℂ Q]
  [mQ : MonoidalCategory Q]
  [mpQ : MonoidalPreadditive Q]
  [mlQ : MonoidalLinear ℂ Q]
  d : MonoidalDagger Q
  R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
  [fd : ∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  Lab : Type
  [fL : Fintype Lab]
  [dL : DecidableEq Lab]
  Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab
  Dp : ℕ
  O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp
  Blk : Type
  [fB : Fintype Blk]
  [dB : DecidableEq Blk]
  B : ℕ
  f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))
  F : CutFields pd R Pl O B f

/-- **The inputs at the cut with algebraic tables at a presentation** (Lemma 17.26): the untagged record tables carry
inputs of the records assembly at the cut whenever the inputs by their producers exist. -/
theorem CutRecordAt.nonempty_inputs [NeZero Lf.period] (A : CutRecordAt.{0, 0} Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (htr : CutTransfer (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀)) :
    Nonempty (CutRecordInputs (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀)) :=
  letI := A.cQ; letI := A.pQ; letI := A.lQ; letI := A.mQ; letI := A.mpQ; letI := A.mlQ; letI := A.fd
  letI := A.fL; letI := A.dL; letI := A.fB; letI := A.dB
  A.F.nonempty_inputs htr

end Presentation

end Ribbon

section Frontier


end Frontier

end SymPlGH.Evaluation.Ordinary.TypedRecord

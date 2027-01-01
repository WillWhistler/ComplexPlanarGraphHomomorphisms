module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionShapes
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FermionPairUnits
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FermionPairCupKB
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FermionPairProducts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FermionPairTags
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FermionPairLoop
public import SymPlGH.Evaluation.Ordinary.FermionPairLines
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordInputs
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionOddUnits
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The inputs of the records assembly at the cut on the fermionic fibre

Section 17 (the structural opening, the fixed finite orbit and the fermionic fibre), Lemmas 17.16 and 17.19.

Outside the plain case the records assembly at the cut reads the fermionic fibre over the pairs `J₀`. Its inputs
(`CutRecordCore`) are produced from facts on the regular fibre over the labels `(c, s)` (`CutFieldsF`) and from the
matrix units of the neutral algebra on the fibre over the pairs with their laws (`OddUnitsF`): the code maps, the
lines, the tags of the letters commuting with the move with the grades moving the pairs, the strand laws, the
controlled projectors, the grade laws, the cups and the loop average, each at every label of the regular fibre,
together with the cap identity and the gradings on the fermionic fibre. Every field of the inputs not involving the
units is the regular fact read block by block in the exponent of the right label (`CutFieldsF.core`); the grading
vanishes on the empty word. At multiplicity two the odd central involution of the neutral fibre has the laws of
`CutFieldsF.QueerBlock` and `CutFieldsF.QueerLine` and carries the fibre identities of the edges (`CutQEdgeLaws`).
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

open scoped Notation.Tu Notation.RgR_PpR Notation.CR Notation.RgF Notation.PpF_parF Notation.TfF_2

/-- **The inputs of the records assembly at the cut on the fermionic fibre, by their regular facts**
(Lemmas 17.27 and 17.16): at a reading of the palette with field lines on states with labels moved
by a fermion and opened points
of the code letter, the facts of the inputs on the regular fibre over the labels `(c, s)` that do not involve the
matrix units of the neutral algebra, the grades moving the pairs, with the strand laws, the cap identity and the
gradings on the fermionic fibre. -/
structure CutFieldsF where
  -- grades acting on the pairs
  Gl : Type
  [gG : CommGroup Gl]
  [fG : Fintype Gl]
  [dG : DecidableEq Gl]
  [aG : MulAction Gl J₀]
  [nD : NeZero Dp]
  tagTr : Fin Dp → Gl
  -- the code maps are literal on the regular fibre
  hOpsR : OpsLiteral CR (cutOpsB pd)
  -- the lines on the regular fibre
  lineR : LineLetter Lf.period → Equiv.Perm (J₀ × Bool)
  hlinesR : ∀ (ℓ : LineLetter Lf.period) (b c : J₀ × Bool),
    Fintype.card ((RgR).Idx (.letter (cutL (CompiledLetter.ofLine ℓ))) b c) = if c = lineR ℓ b then 1 else 0
  hLdualR : ∀ (r : Fin Lf.period) (b : Bool) (m : J₀ × Bool), lineR (-r, !b) (lineR (r, b) m) = m
  -- the tags of the letters on the regular fibre, commuting with the move, the grades moving the pairs
  Gy : PLetter Lf.period → Type
  [fGy : ∀ y, Fintype (Gy y)]
  [dGy : ∀ y, DecidableEq (Gy y)]
  Tf : ∀ y, Gy y → ∀ a b : J₀ × Bool, Matrix ((RgR).Idx (.letter y) a b) ((RgR).Idx (.letter y) a b) ℂ
  hTmv : ∀ y g, (cutFermionFibre pd R Mv).MoveEquivariant (Tf y g)
  M : PLetter Lf.period → ℕ
  grOf : ∀ y, Gy y → Gl
  hTadj : ∀ y g a c, (Tf y g a c)ᴴ = Tf y g a c
  hTidem : ∀ y g a c, Tf y g a c * Tf y g a c = Tf y g a c
  hTorth : ∀ y g h a c, g ≠ h → Tf y g a c * Tf y h a c = 0
  hTsum : ∀ y a c, ∑ g, Tf y g a c = 1
  hTrank : ∀ y g (a c : J₀), (Tf y g (a, false) (c, false)).rank + (Tf y g (a, false) (c, true)).rank ≤ M y
  hTshift : ∀ y, y = cutL .even → ∀ g (a c : J₀) (s : Bool), Tf y g (a, false) (c, s) ≠ 0 → c = grOf y g • a
  μ : ℕ
  [nμ : NeZero μ]
  hμ12 : μ = 1 ∨ μ = 2
  hstrand : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
    (hr : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)))
    (hw₁ : cutSigIn Tu Rf .copy = [(physRoles Tu Rf).letter .even])
    (hw₂ : cutSigOut Tu Rf .copy = [(physRoles Tu Rf).letter .even, (physRoles Tu Rf).letter .even])
    (hv₀ : cutSigIn Tu Rf .root = []) (hv₁ : cutSigOut Tu Rf .root = [(physRoles Tu Rf).letter .even]),
    StrandLaws pd (cutMulG pd Tu Rf hc hw₁ hw₂) (cutUnitG pd Tu Rf hr hv₀ hv₁)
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
    LeftActLaws pd (cutActLXG pd Tu Rf o hcu hca h₁ h₂ h₃ h₄) (pd.RP (compiledLetterIdx Lf.period (.odd o)))
        (cutMulG pd Tu Rf hc hw₁ hw₂) (cutUnitG pd Tu Rf hr hv₀ hv₁) ∧
      RightActLaws pd (cutActRXG pd Tu Rf o hs hs₁ hs₂) (pd.RP (compiledLetterIdx Lf.period (.odd o)))
        (cutMulG pd Tu Rf hc hw₁ hw₂) (cutUnitG pd Tu Rf hr hv₀ hv₁)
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
  honeR : ∀ y, y ≠ cutL .even → ∀ g a b, Tf y g a b = 1
  hsub : ∀ y, y ≠ cutL .even → Subsingleton (Gy y)
  hMR : ∀ y, y ≠ cutL .even → ∀ l l' : J₀,
    Fintype.card ((RgR).Idx (.letter y) (l, false) (l', false)) +
      Fintype.card ((RgR).Idx (.letter y) (l, false) (l', true))
      ≤ M y
  tagIx : ∀ x : Fin (Fintype.card (CompiledLetter Lf.period)), Fin Dp →
    Gy (some ((compiledLetterIdx Lf.period).symm x))
  htagIx : Function.Injective (tagIx (compiledLetterIdx Lf.period .even))
  htagGrade : ∀ v, grOf (cutL .even) (tagIx (compiledLetterIdx Lf.period .even) v) = tagTr v
  hxShiftR : ∀ (b : Bool) (l l' : J₀) (s : Bool), (RgR).Idx (.letter (cutL (.odd b))) (l, false) (l', s) →
    ∃ g : Gl, g • l = l'
  ιA : ∀ y, Gy y → Gy y
  hιA : Function.Involutive (ιA (cutL .even))
  hιg : ∀ g, grOf (cutL .even) (ιA (cutL .even) g) = (grOf (cutL .even) g)⁻¹
  -- the cups of the letters
  hcupStdR : ∀ x : CompiledLetter Lf.period,
    CupStandard RgR ⟨(cutPalB pd).read' (.gen ⟨.cup x, rfl, rfl⟩), (cutPalB pd).read_mem _⟩
  hC3R : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (g : Gy (cutA Tu Rf)) (l m : J₀ × Bool),
    Tf _ g l m * cupKBA (physRoles Tu Rf) (PpR).fibre (physLetterT Tu Rf) (cutLB Tu Rf) l m =
      cupKBA (physRoles Tu Rf) (PpR).fibre (physLetterT Tu Rf) (cutLB Tu Rf) l m * (Tf _ (ιA _ g) m l)ᵀ
  hC2F : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (x : CompiledLetter Lf.period) (l m : J₀),
    capKB (physRoles Tu Rf) (PpF).fibre (physLetterT Tu Rf) (cutLB Tu Rf) x m l =
      (cupKB (physRoles Tu Rf) (PpF).fibre (physLetterT Tu Rf) (cutLB Tu Rf) x l m)ᴴ
  -- the controlled projectors
  hRQalg : ∀ x i j, IsAlgebraic ℚ (pd.RQ x i j)
  hRQAR : ∀ (v : Fin Dp) (b c : J₀ × Bool),
    codeCompOf CR ⟨pd.RQ (compiledLetterIdx Lf.period .even), pd.RQ_memB _⟩ b c v =
      Tf (cutL .even) (tagIx (compiledLetterIdx Lf.period .even) v) b c
  hRQXR : ∀ (o : Bool) (v : Fin Dp) (b c : J₀), c ≠ tagTr v • b → ∀ s : Bool,
    codeCompOf CR ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ (b, false) (c, s) v = 0
  hRQsumR : ∀ (x : Fin (Fintype.card (CompiledLetter Lf.period))) (b c : J₀ × Bool),
    ∑ v, codeCompOf CR ⟨pd.RQ x, pd.RQ_memB _⟩ b c v = (RgR).map ⟨pd.RP x, pd.RP_memB x⟩ b c
  hRPidemR : ∀ (x : Fin (Fintype.card (CompiledLetter Lf.period))) (b c : J₀ × Bool),
    (RgR).map ⟨pd.RP x, pd.RP_memB x⟩ b c * (RgR).map ⟨pd.RP x, pd.RP_memB x⟩ b c =
      (RgR).map ⟨pd.RP x, pd.RP_memB x⟩ b c
  hRQPR : ∀ (x : Fin (Fintype.card (CompiledLetter Lf.period))) (v : Fin Dp) (b c : J₀ × Bool),
    codeCompOf CR ⟨pd.RQ x, pd.RQ_memB _⟩ b c v * (RgR).map ⟨pd.RP x, pd.RP_memB x⟩ b c =
        codeCompOf CR ⟨pd.RQ x, pd.RQ_memB _⟩ b c v ∧
      (RgR).map ⟨pd.RP x, pd.RP_memB x⟩ b c * codeCompOf CR ⟨pd.RQ x, pd.RQ_memB _⟩ b c v =
        codeCompOf CR ⟨pd.RQ x, pd.RQ_memB _⟩ b c v
  hScale : ∀ x, pd.rqScale x ≠ 0
  hScaleA : pd.rqScale (compiledLetterIdx Lf.period .even) = 1
  hRQsqR : ∀ (o : Bool) (v : Fin Dp) (b c : J₀ × Bool),
    codeCompOf CR ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b c v *
        codeCompOf CR ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b c v =
      pd.rqScale (compiledLetterIdx Lf.period (.odd o)) •
        codeCompOf CR ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b c v
  hScaleAlg : ∀ x, IsAlgebraic ℚ (pd.rqScale x)
  -- the grade laws
  hGRcopyR : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy))) (g g₁ g₂ : Gl) (a c : J₀ × Bool), g ≠ g₂ * g₁ →
    cutGrade Tu Rf PpR Tf grOf g₁ (cutSigOut Tu Rf .copy) 0 a c *
      cutGrade Tu Rf PpR Tf grOf g₂ (cutSigOut Tu Rf .copy) 1 a c *
        cutRoleF Tu Rf PpR .copy h a c * cutGrade Tu Rf PpR Tf grOf g (cutSigIn Tu Rf .copy) 0 a c = 0
  hGRcounitR : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .counit))) (g : Gl) (a c : J₀ × Bool), g ≠ 1 →
    cutRoleF Tu Rf PpR .counit h a c * cutGrade Tu Rf PpR Tf grOf g (cutSigIn Tu Rf .counit) 0 a c = 0
  hGRrootR : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root))) (g : Gl) (a c : J₀ × Bool), g ≠ 1 →
    cutGrade Tu Rf PpR Tf grOf g (cutSigOut Tu Rf .root) 0 a c * cutRoleF Tu Rf PpR .root h a c = 0
  -- the opened points of the code letter are even, and so are the tags of `A`
  hpvEvenF : ∀ (a : J₀) (i : Fin Dp), gradingOp (parF codeLetter a a) *ᵥ (cutCodeFibreF pd R Mv O).pv a i =
      (cutCodeFibreF pd R Mv O).pv a i
  hTfParF : ∀ g (l m : J₀), TfF (cutL .even) g l m * gradingOp (parF (.letter (cutL .even)) l m) =
    gradingOp (parF (.letter (cutL .even)) l m) * TfF (cutL .even) g l m
  -- the loop average
  hAw : pd.Aw = .letter (some CompiledLetter.even)
  x₀ : J₀
  Y : Type
  y : J₀ → Y
  qw : ℂ
  hqw : qw ≠ 0
  hdepR : ∀ (m : ℕ) (N : Mat (cutPalB pd).dim (kWord (ι := CompiledLetter Lf.period) m) .empty)
      (_ : RReal (F := cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ pd.Z) N)
    (hN : N ∈ (cutPalB pd).homSpan (kWord (ι := CompiledLetter Lf.period) m) .empty)
    (w : PIdx Dp (kWord (ι := CompiledLetter Lf.period) m)),
    ∃ g : Y → ℂ, ∀ b : J₀ × Bool, rval CR b N hN w = g (y b.1)
  hwtR : ∀ g : Y → ℂ, ∑ b : J₀ × Bool, loopWeight (PpR).fibre pd.ω pd.ω_memB (x₀, false) b * g (y b.1) =
    qw * ((Fintype.card (J₀ × Bool) : ℂ)⁻¹ * ∑ x : J₀ × Bool, g (y x.1))


/-- The components on the fermionic fibre at the cut are those of the regular fibre, block by block. -/
theorem cutCodeFibreF_comp {X Y : Word (PLetter Lf.period)} (rd : (cutPalB pd).homSpan X (.tensor (.letter none) Y))
    (a c : J₀) (i : Fin Dp) :
    codeCompOf (cutCodeFibreF pd R Mv O) rd a c i =
      (cutFermionFibre pd R Mv).liftPair (fun a c => codeCompOf (cutCodeFibreR pd R Pl O) rd a c i) a c :=
  pair_code_comp_of _ _ _ _ rd a c i

variable {pd R Mv O}

/-- **The literal passage of a power of the code past the strand on the fermionic fibre.** -/
theorem cutPassageKF_word (hO : OpsLiteral (cutCodeFibreF pd R Mv O) (cutOpsB pd)) {W : Word (PLetter Lf.period)}
    (hW : W = .letter (some CompiledLetter.even)) (m : ℕ) :
    ∃ (M : Mat (cutPalB pd).dim (.tensor (kWord (ι := CompiledLetter Lf.period) m) W)
      (.tensor W (kWord (ι := CompiledLetter Lf.period) m))) (hM : RReal M),
      PassageK (cutCodeFibreF pd R Mv O) m M hM.mem := by
  subst hW
  exact passageK_exists ((cutOpsB pd).crossKY_real .even) (hO.crossKY .even) m

attribute [local instance] CutFieldsF.gG CutFieldsF.fG CutFieldsF.dG CutFieldsF.aG CutFieldsF.fGy CutFieldsF.dGy
  CutFieldsF.nμ

set_option hygiene false in
local notation "TfQ" => fun (y : PLetter Lf.period) (g : F.Gy y) => (cutFermionFibre pd R Mv).liftPair (F.Tf y g)

/-- **The laws of the odd central involution at the cut at every record field** (Lemma 17.27 type Q; Lemma 17.19):
odd, central on the neutral fibre (the range of the reader of the unit grade, Lemma 17.27), squaring to the unit,
self-adjoint, of the trivial tag grade, sliding along the cup of `A` (left multiplication on one leg, right on the
other), its multiplications on the odd letters commuting with the components of their controlled projectors and these
with the grading (Lemma 17.27 type Q: the reader preserves the involution). -/
def CutFieldsF.QueerBlock (F : CutFieldsF pd R Mv O) (u : ∀ a : J₀, (RgF).Idx (.letter (cutL .even)) a a → ℂ) :
    Prop :=
    ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
    (hr : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)))
    (hw₁ : cutSigIn Tu Rf .copy = [(physRoles Tu Rf).letter .even])
    (hw₂ : cutSigOut Tu Rf .copy = [(physRoles Tu Rf).letter .even, (physRoles Tu Rf).letter .even])
    (hv₀ : cutSigIn Tu Rf .root = []) (hv₁ : cutSigOut Tu Rf .root = [(physRoles Tu Rf).letter .even]) (a : J₀),
      gradingOp (parF _ a a) *ᵥ u a = -u a ∧
      (∀ v, tagGradeSum TfQ F.grOf (cutL .even) 1 a a *ᵥ v = v →
        (RgF).leftMul (cutMulG pd Tu Rf hc hw₁ hw₂) (u a) a v =
          (RgF).leftMul (cutMulG pd Tu Rf hc hw₁ hw₂) v a (u a)) ∧
      (RgF).leftMul (cutMulG pd Tu Rf hc hw₁ hw₂) (u a) a (u a) =
          (RgF).unitVec (cutUnitG pd Tu Rf hr hv₀ hv₁) a ∧
      (RgF).fibreStar (cutMulG pd Tu Rf hc hw₁ hw₂) (cutUnitG pd Tu Rf hr hv₀ hv₁) (u a) = u a ∧
      tagGradeSum TfQ F.grOf (cutL .even) 1 a a *ᵥ u a = u a ∧
      (∀ m, (show Matrix ((RgF).Idx (.letter (cutA Tu Rf)) a m) ((RgF).Idx (.letter (cutA Tu Rf)) a m) ℂ from
          (RgF).leftMulMat (cutMulG pd Tu Rf hc hw₁ hw₂) (u a) m) *
              cupKBA (physRoles Tu Rf) (PpF).fibre (physLetterT Tu Rf) (cutLB Tu Rf) a m =
        cupKBA (physRoles Tu Rf) (PpF).fibre (physLetterT Tu Rf) (cutLB Tu Rf) a m *
          (show Matrix ((RgF).Idx (.letter (cutA Tu Rf)) m a) ((RgF).Idx (.letter (cutA Tu Rf)) m a) ℂ from
            (RgF).rightMulMat (cutMulG pd Tu Rf hc hw₁ hw₂) (u a) m)ᵀ) ∧
      ∀ (o : Bool) (hs : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.split o))))
        (hs₁ : cutSigIn Tu Rf (.split o) = [(physRoles Tu Rf).letter (.odd o)])
        (hs₂ : cutSigOut Tu Rf (.split o) = [(physRoles Tu Rf).letter (.odd o), (physRoles Tu Rf).letter .even])
        (hcu : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cup o))))
        (hca : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cap (!o)))))
        (h₁ : cutSigIn Tu Rf (.cup o) = [(physRoles Tu Rf).letter .even])
        (h₂ : cutSigOut Tu Rf (.cup o) = [(physRoles Tu Rf).letter (.odd o), (physRoles Tu Rf).letter (.odd (!o))])
        (h₃ : cutSigIn Tu Rf (.cap (!o)) = [(physRoles Tu Rf).letter (.odd (!o)), (physRoles Tu Rf).letter (.odd o)])
        (h₄ : cutSigOut Tu Rf (.cap (!o)) = []) (b : J₀),
          ∀ v : Fin Dp,
            codeCompOf (cutCodeFibreF pd R Mv O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b v *
                (RgF).leftMulMat (cutActLXG pd Tu Rf o hcu hca h₁ h₂ h₃ h₄) (u a) b =
              (RgF).leftMulMat (cutActLXG pd Tu Rf o hcu hca h₁ h₂ h₃ h₄) (u a) b *
                codeCompOf (cutCodeFibreF pd R Mv O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b
                  v ∧
            codeCompOf (cutCodeFibreF pd R Mv O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b a v *
                (RgF).rightMulMat (cutActRXG pd Tu Rf o hs hs₁ hs₂) (u a) b =
              (RgF).rightMulMat (cutActRXG pd Tu Rf o hs hs₁ hs₂) (u a) b *
                codeCompOf (cutCodeFibreF pd R Mv O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b a
                  v ∧
            codeCompOf (cutCodeFibreF pd R Mv O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b v *
                gradingOp (parF (.letter (cutL (.odd o))) a b) =
              gradingOp (parF (.letter (cutL (.odd o))) a b) *
                codeCompOf (cutCodeFibreF pd R Mv O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b
                  v

/-- **The transport along a line keeps the unit grade** (Lemma 17.19): the transport of the strand along a line
maps the neutral fibre at the image label onto that at the label. -/
def CutFieldsF.QueerLine (F : CutFieldsF pd R Mv O) : Prop :=
    ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (ℓ : LineLetter Lf.period) (o : Bool)
      (hcu : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cup o))))
      (he : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.exch ℓ o))))
      (hf : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.exch ℓ (!o)))))
      (hc₁ : cutSigIn Tu Rf (.cup o) = [(physRoles Tu Rf).letter .even])
      (hc₂ : cutSigOut Tu Rf (.cup o) = [(physRoles Tu Rf).letter (.odd o), (physRoles Tu Rf).letter (.odd (!o))])
      (he₁ : cutSigIn Tu Rf (.exch ℓ o) = [(physRoles Tu Rf).letter (.line ℓ.1 ℓ.2), (physRoles Tu Rf).letter (.odd o)])
      (he₂ : cutSigOut Tu Rf (.exch ℓ o) =
        [(physRoles Tu Rf).letter (.odd o), (physRoles Tu Rf).letter (.line ℓ.1 ℓ.2)])
      (hf₁ : cutSigIn Tu Rf (.exch ℓ (!o)) =
        [(physRoles Tu Rf).letter (.line ℓ.1 ℓ.2), (physRoles Tu Rf).letter (.odd (!o))])
      (hf₂ : cutSigOut Tu Rf (.exch ℓ (!o)) =
        [(physRoles Tu Rf).letter (.odd (!o)), (physRoles Tu Rf).letter (.line ℓ.1 ℓ.2)])
      (a : J₀) (j : (RgF).Idx (.letter (cutL (.line ℓ.1 ℓ.2))) a
        (RegularFermionFibre.pairLinePerm (cutFermionFibre pd R Mv) (F.lineR ℓ) (F.hlinesR ℓ) a))
      (z : (RgF).Idx (.letter (cutL .even))
        (RegularFermionFibre.pairLinePerm (cutFermionFibre pd R Mv) (F.lineR ℓ) (F.hlinesR ℓ) a)
        (RegularFermionFibre.pairLinePerm (cutFermionFibre pd R Mv) (F.lineR ℓ) (F.hlinesR ℓ) a) → ℂ),
      (RgF).lineAlphaF (cutSwapG pd Tu Rf ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂) j
          (tagGradeSum TfQ F.grOf (cutL .even) 1
            (RegularFermionFibre.pairLinePerm (cutFermionFibre pd R Mv) (F.lineR ℓ) (F.hlinesR ℓ) a)
            (RegularFermionFibre.pairLinePerm (cutFermionFibre pd R Mv) (F.lineR ℓ) (F.hlinesR ℓ) a) *ᵥ z) =
        tagGradeSum TfQ F.grOf (cutL .even) 1 a a *ᵥ
          (RgF).lineAlphaF (cutSwapG pd Tu Rf ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂) j z

/-- **The inputs of the records assembly at the cut on the fermionic fibre** (Lemmas 17.27 and 17.16): every
field not involving the matrix units of the neutral algebra is the regular fact read block by block in the exponent
of the right label; the matrix units and their laws are those of the fibre over the pairs; at multiplicity two the
odd central involution is a family with the laws of `CutFieldsF.QueerBlock` and `CutFieldsF.QueerLine` and the edge
laws (`CutQEdgeLaws`). -/
def CutFieldsF.core (F : CutFieldsF pd R Mv O)
    (U : OddUnitsF pd R Mv O F.tagTr TfQ F.M F.grOf F.μ F.ιA)
    (hQ : F.μ = 2 → ∃ u : ∀ a : J₀, (RgF).Idx (.letter (cutL .even)) a a → ℂ, F.QueerBlock u ∧ F.QueerLine ∧
      ∃ v v' : Bool → ∀ a : J₀, (RgF).Idx (.letter (cutL .even)) a a → ℂ,
      CutQEdgeLaws pd (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) (cutFibreF pd R Mv)
        (cutFermionFibre pd R Mv).pairPar u v v' ∧
      ∀ o, CutQEdgeVecLaws pd (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) (cutFibreF pd R Mv)
          (cutFermionFibre pd R Mv).pairPar TfQ F.grOf (v o) ∧
        CutQEdgeVecLaws pd (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) (cutFibreF pd R Mv)
          (cutFermionFibre pd R Mv).pairPar TfQ F.grOf (v' o)) :
    CutRecordCore (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) :=
  { toCutPalData := pd
    htag := PhysTagsC.unit_algebraic
    J₀ := J₀
    Gl := F.Gl
    D := Dp
    nD := F.nD
    tagTr := F.tagTr
    line := fun _ => False
    neutral := fun _ => False
    evenSort := fun _ => False
    reader := fun _ => ∅
    Rg := cutFibreF pd R Mv
    Pp := cutPlainF pd R Mv
    Dp := Dp
    C := cutCodeFibreF pd R Mv O
    e := Equiv.refl _
    hO := cutOpsF_literal pd R Mv O F.hOpsR
    lineR := fun ℓ => RegularFermionFibre.pairLinePerm (cutFermionFibre pd R Mv) (F.lineR ℓ) (F.hlinesR ℓ)
    hlines := fun ℓ b c => RegularFermionFibre.pairLine_card (cutFermionFibre pd R Mv) (F.lineR ℓ) (F.hlinesR ℓ) b c
    hLdual := fun r b m => RegularFermionFibre.pairLinePerm_inv (cutFermionFibre pd R Mv) (F.lineR (r, b))
      (F.lineR (-r, !b))
      (F.hlinesR (-r, !b)) (F.hlinesR (r, b)) (fun m => F.hLdualR r b m) m
    Gy := F.Gy
    Tf := fun y g => (cutFermionFibre pd R Mv).liftPair (F.Tf y g)
    M := F.M
    grOf := F.grOf
    TF := pair_tag_families (cutFermionFibre pd R Mv) F.Tf F.M F.grOf _ F.hTadj F.hTidem F.hTorth F.hTsum F.hTrank
      F.hTshift
    μ := F.μ
    nμ := F.nμ
    hμ12 := F.hμ12
    par := (cutFermionFibre pd R Mv).pairPar
    hparMap := fun f a b => by
      rw [RegularFermionFibre.gradingOp_pairPar, RegularFermionFibre.gradingOp_pairPar]
      exact (cutFermionFibre pd R Mv).fermionMap_even f a b
    hparJ := fun X Y a c b x y s t hx hy => by
      rw [RegularFermionFibre.gradingOp_pairPar] at hx hy ⊢
      exact (cutFermionFibre pd R Mv).fermionJ_even X Y a c b x y s t hx hy
    hqueer := hQ
    hstrand := F.hstrand
    hactX := F.hactX
    hswap := F.hswap
    hone := fun y hy g a b => by
      show blockDiagonal' (fun s => F.Tf y g (a, false) (b, s)) = 1
      simp only [F.honeR y hy g]
      exact blockDiagonal'_one
    hsub := F.hsub
    hM := fun y hy l l' => by
      show Fintype.card (Σ s : Bool, (cutFibreR pd R Pl).Idx (.letter y) (l, false) (l', s)) ≤ F.M y
      rw [Fintype.card_sigma, Fintype.sum_bool, add_comm]
      exact F.hMR y hy l l'
    tagIx := F.tagIx
    htagIx := F.htagIx
    htagGrade := F.htagGrade
    hxShift := fun b l l' i => F.hxShiftR b l l' i.1 i.2
    ιA := F.ιA
    hιA := F.hιA
    hιg := F.hιg
    hcupStd := fun x => (cutFermionFibre pd R Mv).pair_cup_standard _ (F.hcupStdR x)
    hC2 := F.hC2F
    hC3 := fun Rf g l m => pair_cupKB_intertwine (physRoles _ Rf) (cutFermionFibre pd R Mv) (cutPlainF pd R Mv)
      (cutPlainR pd R Pl) (cutLB _ Rf) .even (F.Tf _ g) (F.Tf _ (F.ιA _ g)) (F.hTmv _ _) (F.hC3R Rf g) l m
    B := U.B
    nB := U.nB
    hMA := U.hMA
    Blk := U.Blk
    fBlk := U.fBlk
    dBlk := U.dBlk
    mL := U.mL
    mR := U.mR
    hmActA := U.hmActA
    hmActX := U.hmActX
    upar := U.upar
    hmPar := U.hmPar
    blkOf := U.blkOf
    hιblk := U.hιblk
    blkXv := U.blkXv
    hRQXblk := U.hRQXblk
    hTagBlk := U.hTagBlk
    hGRm := U.hGRm
    hRQm := U.hRQm
    impl := U.impl
    hupar2 := U.hupar2
    implDeg := U.implDeg
    himplDeg := U.himplDeg
    hmCopy := U.hmCopy
    hmCounit := U.hmCounit
    hmRoot := U.hmRoot
    hmSplit := U.hmSplit
    hmCup := U.hmCup
    hmCap := U.hmCap
    hmEdge := U.hmEdge
    hmEvenField := U.hmEvenField
    hmOddField := U.hmOddField
    hmOddLeaf := U.hmOddLeaf
    hmExch := U.hmExch
    hmBlock := U.hmBlock
    hmBend := U.hmBend
    hread := ⟨{ Q := Q, d := d, R := R }⟩
    hparEmpty := fun a b s => by
      obtain ⟨t, i⟩ := s
      cases t with
      | false => rfl
      | true =>
        have : IsEmpty ((cutFermionFibre pd R Mv).Idx .empty (a, false) (b, true)) := by
          rw [← Fintype.card_eq_zero_iff, (cutFermionFibre pd R Mv).unit_dim]
          simp
        exact isEmptyElim i
    hpvEven := F.hpvEvenF
    hRQalg := F.hRQalg
    hRQA := fun v b c => by
      rw [cutCodeFibreF_comp]
      exact (cutFermionFibre pd R Mv).liftPair_congr _ _ (fun a c => F.hRQAR v a c) b c
    hRQX := fun o v b c hne => by
      rw [cutCodeFibreF_comp]
      show blockDiagonal' (fun s => codeCompOf (cutCodeFibreR pd R Pl O) _ (b, false) (c, s) v) = 0
      simp only [F.hRQXR o v b c hne]
      exact blockDiagonal'_zero
    hRQsum := cutRQF_sum_field pd R Mv O F.hRQsumR
    hRPidem := cutReadProjF_idem pd R Mv F.hRPidemR
    hRQP := cutRQF_projR_field pd R Mv O F.hRQPR
    hScale := F.hScale
    hScaleA := F.hScaleA
    hRQsq := cutRQF_sq_field pd R Mv O F.hRQsqR
    hScaleAlg := F.hScaleAlg
    hGRcopy := fun Rf h g g₁ g₂ a c hne => by
      rw [cutGradeF_eq pd R Mv Rf F.Tf F.hTmv, cutGradeF_eq pd R Mv Rf F.Tf F.hTmv,
        cutGradeF_eq pd R Mv Rf F.Tf F.hTmv, cutRoleF_pair pd R Mv Rf]
      exact (cutFermionFibre pd R Mv).liftPair_mul₄_zero (fun a c => F.hGRcopyR Rf h g g₁ g₂ a c hne) a c
    hGRcounit := fun Rf h g a c hne => by
      rw [cutGradeF_eq pd R Mv Rf F.Tf F.hTmv, cutRoleF_pair pd R Mv Rf]
      exact (cutFermionFibre pd R Mv).liftPair_mul_zero (fun a c => F.hGRcounitR Rf h g a c hne) a c
    hGRroot := fun Rf h g a c hne => by
      rw [cutGradeF_eq pd R Mv Rf F.Tf F.hTmv, cutRoleF_pair pd R Mv Rf]
      exact (cutFermionFibre pd R Mv).liftPair_mul_zero (fun a c => F.hGRrootR Rf h g a c hne) a c
    hTfPar := F.hTfParF
    x₀ := F.x₀
    Mk := fun m => Classical.choose (cutPassageKF_word (cutOpsF_literal pd R Mv O F.hOpsR) F.hAw m)
    hMk := fun m => (Classical.choose_spec (cutPassageKF_word (cutOpsF_literal pd R Mv O F.hOpsR) F.hAw m)).choose
    hpass := fun m =>
      (Classical.choose_spec (cutPassageKF_word (cutOpsF_literal pd R Mv O F.hOpsR) F.hAw m)).choose_spec
    Y := F.Y
    y := F.y
    qw := F.qw
    hqw := F.hqw
    hdep := fun m N hR hN w => pairLoop_hdep (cutFermionFibre pd R Mv) (cutPlainF pd R Mv) (cutPlainR pd R Pl)
      (cutCodeFibreR pd R Pl O) N hN w F.y (F.hdepR m N hR hN w)
    hwt := pairLoop_hwt (cutFermionFibre pd R Mv) (cutPlainF pd R Mv) (cutPlainR pd R Pl) pd.ω pd.ω_memB F.x₀ F.y
      F.qw F.hwtR }


end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

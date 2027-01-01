module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyQExists
public import SymPlGH.Evaluation.Ordinary.FibreLineAlpha
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQEdgeTwistPorts

/-!
# The twists of the odd generator at the lines and the edges of the cut

See Lemma 17.8.

The fibre of the letter of a line from a label `a` is one coordinate at the single label `lineR ℓ a` (`hlines`). The
exchange of the strand past the line is the generated exchange of the inputs at the cut, natural for the product, unital
and unitary (`hswap`), so it carries `t ⊗ u` at the target label to `(s ⋆ u) ⊗ t` at the source label, with `s` the sign
of the line (`RegularFibre.lineSign`, `RegularFibre.map_swap_oddGen`): the transported odd generator times the odd
generator. The transport maps the neutral fibre at the image label onto that at the label (the line conjunct of
`hqueer`, Lemma 17.19), so the transported generator is of the unit grade (`CutRecordInputs.qLineAlpha_grade`), the sign
is of the unit grade (`CutRecordInputs.qLineSign_grade`), central on the neutral fibre and its own star
(`CutRecordInputs.qLineTwists`). At the edges the odd generator carries
the vectors of its edge laws (`CutQEdgeLaws`); twisted by them it passes the edges (`CutQEdgesAt`,
`CutRecordInputs.exists_qEdgesAt`). These are the twists of the odd generator (`cut_q_twists_exist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open scoped Matrix Kronecker

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.fJ CutRecordCore.dJ
  CutRecordCore.aG CutRecordCore.nD CutRecordCore.fGy CutRecordCore.dGy CutRecordCore.nB CutRecordCore.fBlk
  CutRecordCore.dBlk

section Lines

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T) (hμ : I.μ = 2)

/-- The fibre of the letter of a line from a label to its image under the line is one coordinate. -/
theorem cutLineIdx_card (ℓ : LineLetter Lf.period) (a : I.J₀) :
    Fintype.card (I.Rg.Idx (.letter (cutL (.line ℓ.1 ℓ.2))) a (I.lineR ℓ a)) = 1 := by
  simpa using I.hlines ℓ a (I.lineR ℓ a)

/-- **The coordinate of the line** from a label. -/
def cutLineIdx (ℓ : LineLetter Lf.period) (a : I.J₀) : I.Rg.Idx (.letter (cutL (.line ℓ.1 ℓ.2))) a (I.lineR ℓ a) :=
  Classical.choose (Fintype.card_eq_one_iff.mp (cutLineIdx_card I ℓ a))

/-- A line letter has a unique index at each label. -/
theorem cutLineIdx_unique (ℓ : LineLetter Lf.period) (a : I.J₀)
    (j : I.Rg.Idx (.letter (cutL (.line ℓ.1 ℓ.2))) a (I.lineR ℓ a)) : j = cutLineIdx I ℓ a :=
  Classical.choose_spec (Fintype.card_eq_one_iff.mp (cutLineIdx_card I ℓ a)) j

/-- The fibre of the letter of a line from a label vanishes off the image of the label. -/
theorem cutLine_empty (ℓ : LineLetter Lf.period) (a c : I.J₀) (h : c ≠ I.lineR ℓ a) :
    IsEmpty (I.Rg.Idx (.letter (cutL (.line ℓ.1 ℓ.2))) a c) := by
  exact Fintype.card_eq_zero_iff.mp (by simpa [h] using I.hlines ℓ a c)

end Lines

section LinesQ

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T) (hμ : I.μ = 2)

/-- **The sign of a line** at a label (Section 17): the odd generator at the image of the label transported
along the line, times the odd generator at the label. -/
def CutRecordInputs.qLineSign (ℓ : LineLetter Lf.period) (a : I.J₀) : I.Rg.Idx (.letter qStrandL) a a → ℂ :=
  I.Rg.lineSign (qPass I.toCutPalData (cutL (.line ℓ.1 ℓ.2))) (cutLineIdx I.toCutRecordCore ℓ a) (mulF I.toCutPalData)
    (um := I.qU hμ (I.lineR ℓ a)) (ua := I.qU hμ a)

/-- **The odd generator transported along a line is of the unit grade** (Lemma 17.19: the transport maps the neutral
fibre at the image label onto that at the label, the line conjunct of `hqueer`). -/
theorem CutRecordInputs.qLineAlpha_grade (ℓ : LineLetter Lf.period) (a : I.J₀) :
    tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ
        I.Rg.lineAlphaF (qPass I.toCutPalData (cutL (.line ℓ.1 ℓ.2))) (cutLineIdx I.toCutRecordCore ℓ a) (I.qU hμ
            (I.lineR ℓ a)) =
      I.Rg.lineAlphaF (qPass I.toCutPalData (cutL (.line ℓ.1 ℓ.2))) (cutLineIdx I.toCutRecordCore ℓ a) (I.qU hμ
          (I.lineR ℓ a)) := by
  obtain ⟨R₀⟩ := nonempty_physRecordField_cover T ∅ I.htag fun z hz => absurd hz (Finset.notMem_empty z)
  have hσ : qPass I.toCutPalData (cutL (.line ℓ.1 ℓ.2)) = cutSwapG I.toCutPalData T R₀ ℓ false
      (cutRole_parity T R₀ (.cup false) trivial) (cutRole_parity T R₀ (.exch ℓ false) trivial)
      (cutRole_parity T R₀ (.exch ℓ (!false)) trivial) (cutSigIn_cup T R₀ false) (cutSigOut_cup T R₀ false)
      (cutSigIn_exch T R₀ ℓ false) (cutSigOut_exch T R₀ ℓ false) (cutSigIn_exch T R₀ ℓ (!false))
      (cutSigOut_exch T R₀ ℓ (!false)) :=
    (qPass_line I.toCutPalData ℓ).trans (I.q_cut_palette_laws.strandSwap_eq R₀ ℓ _ _ _ _ _ _ _ _ _)
  have hline := (I.qU_spec hμ).2.1 R₀ ℓ false (cutRole_parity T R₀ (.cup false) trivial)
    (cutRole_parity T R₀ (.exch ℓ false) trivial) (cutRole_parity T R₀ (.exch ℓ (!false)) trivial)
    (cutSigIn_cup T R₀ false) (cutSigOut_cup T R₀ false) (cutSigIn_exch T R₀ ℓ false) (cutSigOut_exch T R₀ ℓ false)
    (cutSigIn_exch T R₀ ℓ (!false)) (cutSigOut_exch T R₀ ℓ (!false)) a (cutLineIdx I.toCutRecordCore ℓ a) (I.qU hμ
        (I.lineR ℓ a))
  have hug := ((I.qU_spec hμ).1 R₀ (cutRole_parity T R₀ .copy trivial)
    (cutRole_parity T R₀ .root trivial) (cutSigIn_copy T R₀) (cutSigOut_copy T R₀) (cutSigIn_root T R₀)
    (cutSigOut_root T R₀) (I.lineR ℓ a)).2.2.2.2.1
  rw [← hσ] at hline
  change _ = _ at hug
  rw [← hline, hug]

/-- **The sign of a line is of the unit grade** (Section 17): the odd generator at the label and the transported
generator are of the unit grade (`CutRecordInputs.qLineAlpha_grade`), and the left multiplication by an element of the
unit grade commutes with the grade readers, the copy adding the grades of its outputs. -/
theorem CutRecordInputs.qLineSign_grade (ℓ : LineLetter Lf.period) (a : I.J₀) :
    tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ I.qLineSign hμ ℓ a = I.qLineSign hμ ℓ a := by
  obtain ⟨R₀⟩ := nonempty_physRecordField_cover T ∅ I.htag fun z hz => absurd hz (Finset.notMem_empty z)
  have hc := cutRole_parity T R₀ .copy trivial
  have hr := cutRole_parity T R₀ .root trivial
  have hm : mulF I.toCutPalData = cutMulG I.toCutPalData T R₀ hc (cutSigIn_copy T R₀) (cutSigOut_copy T R₀) :=
    I.q_cut_palette_laws.mulF_eq R₀ hc (cutSigIn_copy T R₀) (cutSigOut_copy T R₀)
  have hu := (I.qU_spec hμ).1 R₀ hc hr (cutSigIn_copy T R₀) (cutSigOut_copy T R₀)
    (cutSigIn_root T R₀) (cutSigOut_root T R₀) a
  have hug : tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ I.qU hμ a = I.qU hμ a := hu.2.2.2.2.1
  have e := leftMul_genMul_grade_of I.Pp (someL (physLetterT T R₀)) ((physRoles T R₀).letter .even) _ _
    (cutSigIn_copy T R₀) (cutSigOut_copy T R₀) _
    (fun h y a b => tagGradeSum I.Tf I.grOf (someL (physLetterT T R₀) y) h a b)
    (fun h y a b => tagGradeSum_conjTranspose I.toCutRecordCore _ h a b) (fun y a b => sum_tagGradeSum
        I.toCutRecordCore _ a b)
    (fun g g₁ g₂ a b hne => I.hGRcopy R₀ hc g g₁ g₂ a b hne) 1 _ (I.qLineAlpha_grade hμ ℓ a) (I.qU hμ a)
  have e' : I.Rg.leftMul (cutMulG I.toCutPalData T R₀ hc (cutSigIn_copy T R₀) (cutSigOut_copy T R₀))
      (I.Rg.lineAlphaF (qPass I.toCutPalData (cutL (.line ℓ.1 ℓ.2))) (cutLineIdx I.toCutRecordCore ℓ a) (I.qU hμ
          (I.lineR ℓ a))) a
      (tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ I.qU hμ a) =
      tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ
        I.Rg.leftMul (cutMulG I.toCutPalData T R₀ hc (cutSigIn_copy T R₀) (cutSigOut_copy T R₀))
          (I.Rg.lineAlphaF (qPass I.toCutPalData (cutL (.line ℓ.1 ℓ.2))) (cutLineIdx I.toCutRecordCore ℓ a)
            (I.qU hμ (I.lineR ℓ a))) a (I.qU hμ a) := e
  rw [hug] at e'
  simp only [CutRecordInputs.qLineSign, RegularFibre.lineSign, hm]
  exact e'.symm

/-- **The twists of the odd generator at the lines** (Section 17): the signs of the lines are of the unit grade,
central on the neutral fibre and their own star, and the exchange of the strand past a line carries the odd generator
to its twist by the sign. -/
theorem CutRecordInputs.qLineTwists :
    (∀ ℓ a w, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ w = w →
      I.Rg.leftMul (mulF I.toCutPalData) (I.qLineSign hμ ℓ a) a w =
        I.Rg.leftMul (mulF I.toCutPalData) w a (I.qLineSign hμ ℓ a)) ∧
    (∀ ℓ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ I.qLineSign hμ ℓ a = I.qLineSign hμ ℓ a) ∧
    (∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) ℓ a,
      I.Rg.fibreStar (mulF I.toCutPalData) (cutUnitG I.toCutPalData T R (cutRole_parity T R .root trivial)
        (cutSigIn_root T R) (cutSigOut_root T R)) (I.qLineSign hμ ℓ a) = I.qLineSign hμ ℓ a) ∧
    ∀ ℓ : LineLetter Lf.period,
      PassesU (I.qU hμ) (qPass I.toCutPalData) (twistL (qActL I.toCutPalData) (I.qU hμ) (I.qLineSign hμ ℓ))
        (cutL (.line ℓ.1 ℓ.2)) := by
  -- the laws of the exchange past a line and of the odd generator on a record field
  have key : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (ℓ : LineLetter Lf.period),
      let η := cutUnitG I.toCutPalData T R (cutRole_parity T R .root trivial) (cutSigIn_root T R) (cutSigOut_root T R)
      SwapLaws (qPass I.toCutPalData (cutL (.line ℓ.1 ℓ.2))) (mulF I.toCutPalData) η ∧
        StrandLaws I.toCutPalData (mulF I.toCutPalData) η ∧
        (∀ a, (∀ w, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ w = w →
            I.Rg.leftMul (mulF I.toCutPalData) (I.qU hμ a) a w =
              I.Rg.leftMul (mulF I.toCutPalData) w a (I.qU hμ a)) ∧
          I.Rg.leftMul (mulF I.toCutPalData) (I.qU hμ a) a (I.qU hμ a) = I.Rg.unitVec η a ∧
          I.Rg.fibreStar (mulF I.toCutPalData) η (I.qU hμ a) = I.qU hμ a) ∧
        ∀ a (j : I.Rg.Idx (.letter (cutL (.line ℓ.1 ℓ.2))) a (I.lineR ℓ a))
          (z : I.Rg.Idx (.letter (cutL .even)) (I.lineR ℓ a) (I.lineR ℓ a) → ℂ),
          I.Rg.lineAlphaF (qPass I.toCutPalData (cutL (.line ℓ.1 ℓ.2))) j
              (tagGradeSum I.Tf I.grOf (cutL .even) 1 (I.lineR ℓ a) (I.lineR ℓ a) *ᵥ z) =
            tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ
              I.Rg.lineAlphaF (qPass I.toCutPalData (cutL (.line ℓ.1 ℓ.2))) j z := by
    intro extra R ℓ η
    have hc := cutRole_parity T R .copy trivial
    have hr := cutRole_parity T R .root trivial
    have hQ := I.q_cut_palette_laws
    have hm : mulF I.toCutPalData = cutMulG I.toCutPalData T R hc (cutSigIn_copy T R) (cutSigOut_copy T R) :=
      hQ.mulF_eq R hc (cutSigIn_copy T R) (cutSigOut_copy T R)
    have hsw := I.hswap R ℓ false (cutRole_parity T R (.cup false) trivial)
      (cutRole_parity T R (.exch ℓ false) trivial) (cutRole_parity T R (.exch ℓ (!false)) trivial)
      (cutSigIn_cup T R false) (cutSigOut_cup T R false) (cutSigIn_exch T R ℓ false) (cutSigOut_exch T R ℓ false)
      (cutSigIn_exch T R ℓ (!false)) (cutSigOut_exch T R ℓ (!false)) hc hr (cutSigIn_copy T R) (cutSigOut_copy T R)
      (cutSigIn_root T R) (cutSigOut_root T R)
    have hσ : qPass I.toCutPalData (cutL (.line ℓ.1 ℓ.2)) = cutSwapG I.toCutPalData T R ℓ false
        (cutRole_parity T R (.cup false) trivial) (cutRole_parity T R (.exch ℓ false) trivial)
        (cutRole_parity T R (.exch ℓ (!false)) trivial) (cutSigIn_cup T R false) (cutSigOut_cup T R false)
        (cutSigIn_exch T R ℓ false) (cutSigOut_exch T R ℓ false) (cutSigIn_exch T R ℓ (!false))
        (cutSigOut_exch T R ℓ (!false)) :=
      (qPass_line I.toCutPalData ℓ).trans (hQ.strandSwap_eq R ℓ _ _ _ _ _ _ _ _ _)
    have hS := I.hstrand R hc hr (cutSigIn_copy T R) (cutSigOut_copy T R) (cutSigIn_root T R) (cutSigOut_root T R)
    have hu := (I.qU_spec hμ).1 R hc hr (cutSigIn_copy T R) (cutSigOut_copy T R)
      (cutSigIn_root T R) (cutSigOut_root T R)
    have hline := (I.qU_spec hμ).2.1 R ℓ false (cutRole_parity T R (.cup false) trivial)
      (cutRole_parity T R (.exch ℓ false) trivial) (cutRole_parity T R (.exch ℓ (!false)) trivial)
      (cutSigIn_cup T R false) (cutSigOut_cup T R false) (cutSigIn_exch T R ℓ false) (cutSigOut_exch T R ℓ false)
      (cutSigIn_exch T R ℓ (!false)) (cutSigOut_exch T R ℓ (!false))
    rw [← hm] at hsw hS hu
    rw [hσ]
    exact ⟨hsw, hS, fun a => ⟨(hu a).2.1, (hu a).2.2.1, (hu a).2.2.2.1⟩, hline⟩
  obtain ⟨R₀⟩ := nonempty_physRecordField_cover T ∅ I.htag fun z hz => absurd hz (Finset.notMem_empty z)
  -- the transport maps the neutral fibre at the image label onto that at the label
  have hαN : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (ℓ : LineLetter Lf.period) (a : I.J₀)
      (z : I.Rg.Idx (.letter (cutL .even)) a a → ℂ), tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ z = z →
      ∃ z', tagGradeSum I.Tf I.grOf (cutL .even) 1 (I.lineR ℓ a) (I.lineR ℓ a) *ᵥ z' = z' ∧
        I.Rg.lineAlphaF (qPass I.toCutPalData (cutL (.line ℓ.1 ℓ.2))) (cutLineIdx I.toCutRecordCore ℓ a) z' = z := by
    intro extra R ℓ a z hz
    obtain ⟨hsw, -, -, hline⟩ := key R ℓ
    exact I.Rg.lineAlphaF_onto_of_comm (qPass I.toCutPalData (cutL (.line ℓ.1 ℓ.2))) (cutLineIdx I.toCutRecordCore ℓ a)
      (cutLineIdx_unique I.toCutRecordCore ℓ a)
      (fun c hc => cutLine_empty I.toCutRecordCore ℓ c (I.lineR ℓ a) fun e => hc ((I.lineR ℓ).injective e).symm) hsw.2.2
      (cutLine_empty I.toCutRecordCore ℓ a) _ _ (I.tagGradeSum_mul_self _ _ _ _) (hline a (cutLineIdx
          I.toCutRecordCore ℓ a)) z hz
  refine ⟨fun ℓ a w hw => ?_, fun ℓ a => I.qLineSign_grade hμ ℓ a, fun R ℓ a => ?_, fun ℓ a m t => ?_⟩
  · obtain ⟨hsw, ⟨hμm, hηL, hηR, -⟩, hu, -⟩ := key R₀ ℓ
    exact I.Rg.lineSign_central (qPass I.toCutPalData (cutL (.line ℓ.1 ℓ.2))) (cutLineIdx I.toCutRecordCore ℓ a)
      (hj := cutLineIdx_unique I.toCutRecordCore ℓ a)
      (hR := fun c hc => cutLine_empty I.toCutRecordCore ℓ c (I.lineR ℓ a) fun e => hc ((I.lineR ℓ).injective e).symm)
      (μ := mulF I.toCutPalData)
      (η := cutUnitG I.toCutPalData T R₀ (cutRole_parity T R₀ .root trivial) (cutSigIn_root T R₀)
          (cutSigOut_root T R₀)) (hμ := hμm) (hnat := RegularFibre.swapLaws_nat _ hsw)
      (hunit := RegularFibre.swapLaws_unit _ hsw) (hσ := hsw.2.2) (hL := cutLine_empty I.toCutRecordCore ℓ a)
      (hηL := hηL) (hηR := hηR) (hcm := (hu _).1) (hca := (hu a).1) (hsm := (hu _).2.1) (hsa := (hu a).2.1)
      (hαN := hαN R₀ ℓ a) w hw
  · obtain ⟨hsw, ⟨hμm, hηL, hηR, hF⟩, hu, -⟩ := key R ℓ
    exact I.Rg.fibreStar_lineSign (qPass I.toCutPalData (cutL (.line ℓ.1 ℓ.2))) (cutLineIdx I.toCutRecordCore ℓ a)
      (hj := cutLineIdx_unique I.toCutRecordCore ℓ a)
      (hR := fun c hc => cutLine_empty I.toCutRecordCore ℓ c (I.lineR ℓ a) fun e => hc ((I.lineR ℓ).injective e).symm)
      (μ := mulF I.toCutPalData)
      (η := cutUnitG I.toCutPalData T R (cutRole_parity T R .root trivial) (cutSigIn_root T R)
        (cutSigOut_root T R)) (hμ := hμm) (hnat := RegularFibre.swapLaws_nat _ hsw)
      (hunit := RegularFibre.swapLaws_unit _ hsw) (hσ := hsw.2.2) (hL := cutLine_empty I.toCutRecordCore ℓ a)
      (hηL := hηL) (hηR := hηR) (hcm := (hu _).1) (hca := (hu a).1) (hsm := (hu _).2.1) (hsa := (hu a).2.1)
      (hF := hF) (hstm := (hu _).2.2) (hsta := (hu a).2.2) (hαN := hαN R ℓ a)
      (hNa := (I.qU_spec hμ).1 R (cutRole_parity T R .copy trivial)
        (cutRole_parity T R .root trivial) (cutSigIn_copy T R) (cutSigOut_copy T R) (cutSigIn_root T R)
        (cutSigOut_root T R) a |>.2.2.2.2.1)
  · have htw : twistL (qActL I.toCutPalData) (I.qU hμ) (I.qLineSign hμ ℓ) a =
        I.Rg.leftMul (mulF I.toCutPalData) (I.qLineSign hμ ℓ a) a (I.qU hμ a) := by
      show I.Rg.leftMul (qActL I.toCutPalData (cutL .even)) _ a _ = _
      rw [qActL_even]
    rw [htw]
    by_cases hm : m = I.lineR ℓ a
    · subst hm
      obtain ⟨hsw, ⟨hμm, hηL, hηR, -⟩, hu, -⟩ := key R₀ ℓ
      exact I.Rg.map_swap_oddGen (qPass I.toCutPalData (cutL (.line ℓ.1 ℓ.2))) (cutLineIdx I.toCutRecordCore ℓ a)
        (hj := cutLineIdx_unique I.toCutRecordCore ℓ a)
        (hR := fun c hc => cutLine_empty I.toCutRecordCore ℓ c (I.lineR ℓ a) fun e => hc ((I.lineR ℓ).injective e).symm)
        (μ := mulF I.toCutPalData)
        (η := cutUnitG I.toCutPalData T R₀ (cutRole_parity T R₀ .root trivial) (cutSigIn_root T R₀)
          (cutSigOut_root T R₀)) (hμ := hμm) (hnat := RegularFibre.swapLaws_nat _ hsw)
        (hunit := RegularFibre.swapLaws_unit _ hsw) (hσ := hsw.2.2) (hL := cutLine_empty I.toCutRecordCore ℓ a)
        (hηL := hηL) (hηR := hηR) (hcm := (hu _).1) (hca := (hu a).1) (hsm := (hu _).2.1) (hsa := (hu a).2.1) t
    · have hE := cutLine_empty I.toCutRecordCore ℓ a m hm
      have z1 : relTensorVec (I₁ := fun k => I.Rg.Idx (.letter (cutL (.line ℓ.1 ℓ.2))) a k)
          (I₂ := fun k => I.Rg.Idx (.letter qStrandL) k m) m t (I.qU hμ m) = 0 := by
        funext ⟨c, i, k⟩
        simp only [relTensorVec, Pi.zero_apply]
        split_ifs with h
        · subst h
          exact (hE.false i).elim
        · rfl
      have z2 : relTensorVec (I₁ := fun k => I.Rg.Idx (.letter qStrandL) a k)
          (I₂ := fun k => I.Rg.Idx (.letter (cutL (.line ℓ.1 ℓ.2))) k m) a
          (I.Rg.leftMul (mulF I.toCutPalData) (I.qLineSign hμ ℓ a) a (I.qU hμ a)) t = 0 := by
        funext ⟨c, i, k⟩
        simp only [relTensorVec, Pi.zero_apply]
        split_ifs with h
        · subst h
          exact (hE.false k).elim
        · rfl
      simp only [z1, z2, mulVec_zero]

end LinesQ


section Edges

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T) (hμ : I.μ = 2)

/-- **The fibre identities of the edges with twists `φ` of the odd generator** (Lemma 17.20): left (right)
multiplication by a twist of the odd generator passes each edge as right (left) multiplication by the generator after
the grading of the input. -/
def CutQEdgesAt (φ : Bool → Bool → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ) : Prop :=
  (∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h (a c : I.J₀),
    I.Rg.leftMulMat (qActL I.toCutPalData (cutL (.odd o)))
        (twistL (qActL I.toCutPalData) (I.qU hμ) (φ o false) a) c * I.Rg.map (edgeLetter T R o h) a c =
      I.Rg.map (edgeLetter T R o h) a c * (I.Rg.rightMulMat (qActR I.toCutPalData (cutL (.odd o)))
        (I.qU hμ c) a * cutGradingQ I (cutL (.odd o)) a c)) ∧
    ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h (a c : I.J₀),
      I.Rg.rightMulMat (qActR I.toCutPalData (cutL (.odd o)))
          (twistR (qActR I.toCutPalData) (I.qU hμ) (φ o true) c) a * I.Rg.map (edgeLetter T R o h) a c =
        I.Rg.map (edgeLetter T R o h) a c * (I.Rg.leftMulMat (qActL I.toCutPalData (cutL (.odd o)))
          (I.qU hμ a) c * cutGradingQ I (cutL (.odd o)) a c)

/-- **The twists of the odd generator at the edges exist** (Lemma 17.20): with the vectors `v`, `v'` of the
edge laws of the generator `u` (`CutQEdgeLaws`), the twists `v ⋆ u` and `u ⋆ v'` give back `v` and `v'` after the
multiplication by `u`, as `u ⋆ u` is the unit; they have the laws of `CutQEdgeTwistLaws` (`edgeTwist_laws`, the
vectors being odd, central on the neutral fibre, of square minus the unit and of the unit grade, and `u ⋆ v' = v' ⋆ u`
since `u` is central on the neutral fibre). -/
theorem CutRecordInputs.exists_qEdgesAt : ∃ φ, CutQEdgesAt I hμ φ ∧ CutQEdgeTwistLaws I φ := by
  obtain ⟨hsp, -, v, v', hE, hVL⟩ := I.qU_spec hμ
  have hQ := I.q_cut_palette_laws
  obtain ⟨R₀⟩ := nonempty_physRecordField_cover T ∅ I.htag fun z hz => absurd hz (Finset.notMem_empty z)
  have hc := cutRole_parity T R₀ .copy trivial
  have hr := cutRole_parity T R₀ .root trivial
  have hm : mulF I.toCutPalData = cutMulG I.toCutPalData T R₀ hc (cutSigIn_copy T R₀) (cutSigOut_copy T R₀) :=
    hQ.mulF_eq R₀ hc (cutSigIn_copy T R₀) (cutSigOut_copy T R₀)
  obtain ⟨hassoc, hηL, hηR, -⟩ := I.hstrand R₀ hc hr (cutSigIn_copy T R₀) (cutSigOut_copy T R₀)
    (cutSigIn_root T R₀) (cutSigOut_root T R₀)
  have huu : ∀ a, I.Rg.leftMul (cutMulG I.toCutPalData T R₀ hc (cutSigIn_copy T R₀) (cutSigOut_copy T R₀))
      (I.qU hμ a) a (I.qU hμ a) = I.Rg.unitVec (cutUnitG I.toCutPalData T R₀ hr (cutSigIn_root T R₀)
        (cutSigOut_root T R₀)) a := fun a =>
    (hsp R₀ hc hr (cutSigIn_copy T R₀) (cutSigOut_copy T R₀) (cutSigIn_root T R₀) (cutSigOut_root T R₀) a).2.2.1
  rw [← hm] at hassoc hηL hηR huu
  refine ⟨fun o b a => if b then I.Rg.leftMul (mulF I.toCutPalData) (I.qU hμ a) a (v' o a)
    else I.Rg.leftMul (mulF I.toCutPalData) (v o a) a (I.qU hμ a), ?_, ?_⟩
  swap
  · intro extra R hc hr hw₁ hw₂ hv₀ hv₁ o b a
    have hmR : mulF I.toCutPalData = cutMulG I.toCutPalData T R hc hw₁ hw₂ := hQ.mulF_eq R hc hw₁ hw₂
    have hu := (I.qU_spec hμ).1 R hc hr hw₁ hw₂ hv₀ hv₁
    have hL := fun (w : Bool → ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
        (hw : ∀ o, CutQEdgeVecLaws I.toCutPalData T I.Rg I.par I.Tf I.grOf (w o)) (o : Bool) =>
      edgeTwist_laws I.toCutRecordCore R hc hr hw₁ hw₂ hv₀ hv₁ (I.qU hμ) (w o) (fun a => (hu a).2.1)
        (fun a => (hu a).2.2.1) (fun a => (hu a).1) (fun a => (hu a).2.2.2.2.1)
        (fun a => ((hw o) R hc hr hw₁ hw₂ hv₀ hv₁ a).2.1) (fun a => ((hw o) R hc hr hw₁ hw₂ hv₀ hv₁ a).2.2.1)
        (fun a => ((hw o) R hc hr hw₁ hw₂ hv₀ hv₁ a).1) (fun a => ((hw o) R hc hr hw₁ hw₂ hv₀ hv₁ a).2.2.2)
    cases b
    · have h := hL v (fun o => (hVL o).1) o
      simp only [Bool.false_eq_true, ite_false]
      rw [hmR]
      exact ⟨h.2.2.1 a, fun w hw => h.1 a w hw, h.2.1 a, h.2.2.2 a⟩
    · have h := hL v' (fun o => (hVL o).2) o
      simp only [ite_true]
      rw [hmR, (hu a).2.1 (v' o a) (((hVL o).2 R hc hr hw₁ hw₂ hv₀ hv₁ a).2.2.2)]
      exact ⟨h.2.2.1 a, fun w hw => h.1 a w hw, h.2.1 a, h.2.2.2 a⟩
  have htL : ∀ o, twistL (qActL I.toCutPalData) (I.qU hμ)
      (fun a => I.Rg.leftMul (mulF I.toCutPalData) (v o a) a (I.qU hμ a)) = v o := fun o => by
    funext a
    show I.Rg.leftMul (qActL I.toCutPalData (cutL .even)) _ a _ = _
    rw [qActL_even, ← I.Rg.leftMul_assoc _ hassoc, huu a]
    exact I.Rg.leftMul_unitVec_right _ _ hηR _
  have htR : ∀ o, twistR (qActR I.toCutPalData) (I.qU hμ)
      (fun a => I.Rg.leftMul (mulF I.toCutPalData) (I.qU hμ a) a (v' o a)) = v' o := fun o => by
    funext a
    show I.Rg.rightMul (qActR I.toCutPalData (cutL .even)) _ a _ = _
    rw [qActR_even]
    show I.Rg.leftMul (mulF I.toCutPalData) (I.qU hμ a) a (I.Rg.leftMul (mulF I.toCutPalData) (I.qU hμ a) a _) = _
    rw [I.Rg.leftMul_assoc _ hassoc, huu a]
    exact I.Rg.leftMul_unit _ _ hηL a a _
  have eL : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o,
      qActL I.toCutPalData (cutL (.odd o)) = cutActLXG I.toCutPalData T R o (cutRole_parity T R (.cup o) trivial)
        (cutRole_parity T R (.cap (!o)) trivial) (cutSigIn_cup T R o) (cutSigOut_cup T R o) (cutSigIn_cap_not T R o)
        (cutSigOut_cap T R (!o)) := fun R o =>
    (qActL_odd I.toCutPalData o).trans (hQ.actLX_eq R o _ _ _ _ _ _)
  have eR : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o,
      qActR I.toCutPalData (cutL (.odd o)) = cutActRXG I.toCutPalData T R o (cutRole_parity T R (.split o) trivial)
        (cutSigIn_split T R o) (cutSigOut_split T R o) := fun R o =>
    (qActR_odd I.toCutPalData o).trans (hQ.actRX_eq R o _ _ _)
  refine ⟨fun R o h a c => ?_, fun R o h a c => ?_⟩
  · simp only [Bool.false_eq_true, ite_false]
    rw [htL, eL R o, eR R o]
    exact (hE R o h (cutSigIn_edge T R o) (cutSigOut_edge T R o) (cutRole_parity T R (.split o) trivial)
      (cutSigIn_split T R o) (cutSigOut_split T R o) (cutRole_parity T R (.cup o) trivial)
      (cutRole_parity T R (.cap (!o)) trivial) (cutSigIn_cup T R o) (cutSigOut_cup T R o) (cutSigIn_cap_not T R o)
      (cutSigOut_cap T R (!o)) a c).1
  · simp only [ite_true]
    rw [htR, eL R o, eR R o]
    exact (hE R o h (cutSigIn_edge T R o) (cutSigOut_edge T R o) (cutRole_parity T R (.split o) trivial)
      (cutSigIn_split T R o) (cutSigOut_split T R o) (cutRole_parity T R (.cup o) trivial)
      (cutRole_parity T R (.cap (!o)) trivial) (cutSigIn_cup T R o) (cutSigOut_cup T R o) (cutSigIn_cap_not T R o)
      (cutSigOut_cap T R (!o)) a c).2

/-- **The twists of the odd generator exist at the inputs at the cut**: at the lines the twists are the signs of the
lines (`CutRecordInputs.qLineTwists`), at the edges the twists of the edge laws of the generator
(`CutRecordInputs.exists_qEdgesAt`), with their laws. -/
theorem cut_q_twists_exist : CutQTwistsExist := by
  intro q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _ T I hμ
  obtain ⟨φ, ⟨hΨ, hΦ⟩, hφ⟩ := I.exists_qEdgesAt hμ
  obtain ⟨hc, hg, hs, hp⟩ := I.qLineTwists hμ
  exact ⟨I.qLineSign hμ, φ, hc, hg, hs, hp, hΨ, hΦ, hφ⟩

end Edges

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

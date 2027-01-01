module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQFibre
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQRoleBits
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQLineSignPorts
public import SymPlGH.Evaluation.Ordinary.FibreActSquare
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQGaugeX
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The twists of the odd generator at the lines of the cut are central even involutions

See Lemma 17.8.

A twist `s` of an odd generator `u` with the laws of `hqueer` passing a line (`PassesU` at the line, the fourth field of
`CutQTwists`) is the sign of the line: the generated exchange of the strand past the line is natural, unital and
unitary (`hswap`), so the exchange carries `t ⊗ u` to `α(u) ⊗ t` and `s ⋆ u = α(u)`
(`RegularFibre.eq_lineSign_of_passes`).
So `s` is central on the neutral fibre (the transport maps the neutral fibre onto the neutral fibre, Lemma 17.19), an
involution and even at every label (`CutRecordCore.lineTwist_laws`). The right multiplication
on an odd letter by the unit is the read projection (`CutRecordCore.rightMulMat_unit_odd`), from the unit law of the
right action up to the read projection (`hactX`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Matrix Kronecker

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nD

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T) (hμ : I.μ = 2)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
  (hc : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy)))
  (hr : RoleParity (physRoleOf T R ((physRoles T R).coupon .root)))
  (hw₁ : cutSigIn T R .copy = [(physRoles T R).letter .even])
  (hw₂ : cutSigOut T R .copy = [(physRoles T R).letter .even, (physRoles T R).letter .even])
  (hv₀ : cutSigIn T R .root = []) (hv₁ : cutSigOut T R .root = [(physRoles T R).letter .even])

open scoped Notation.μC_ηC

include hc hr hw₁ hw₂ hv₀ hv₁ in
/-- **A twist of the odd generator passing a line is central on the neutral fibre, an involution and even** at every
label (Section 17), for an odd generator `u` with the laws of `hqueer`: it is the sign of the line. -/
theorem CutRecordCore.lineTwist_laws (u : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
    (hU : queerLawsAt I.toCutPalData T I.Rg I.Pp I.C I.e I.par I.Tf I.grOf I.lineR u) (ℓ : LineLetter Lf.period)
    (s : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
    (hp : PassesU u (qPass I.toCutPalData) (twistL (qActL I.toCutPalData) u s)
      (cutL (.line ℓ.1 ℓ.2))) (a : I.J₀) :
    (∀ v, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v →
      I.Rg.leftMul μC (s a) a v = I.Rg.leftMul μC v a (s a)) ∧
      I.Rg.leftMul μC (s a) a (s a) = I.Rg.unitVec ηC a ∧ gradingOp (I.par _ a a) *ᵥ s a = s a := by
  have hQ := I.q_cut_palette_laws
  have hm : mulF I.toCutPalData = μC := hQ.mulF_eq R hc hw₁ hw₂
  have hsw := I.hswap R ℓ false (cutRole_parity T R (.cup false) trivial)
    (cutRole_parity T R (.exch ℓ false) trivial) (cutRole_parity T R (.exch ℓ (!false)) trivial)
    (cutSigIn_cup T R false) (cutSigOut_cup T R false) (cutSigIn_exch T R ℓ false) (cutSigOut_exch T R ℓ false)
    (cutSigIn_exch T R ℓ (!false)) (cutSigOut_exch T R ℓ (!false)) hc hr hw₁ hw₂ hv₀ hv₁
  have hσ : qPass I.toCutPalData (cutL (.line ℓ.1 ℓ.2)) = cutSwapG I.toCutPalData T R ℓ false
      (cutRole_parity T R (.cup false) trivial) (cutRole_parity T R (.exch ℓ false) trivial)
      (cutRole_parity T R (.exch ℓ (!false)) trivial) (cutSigIn_cup T R false) (cutSigOut_cup T R false)
      (cutSigIn_exch T R ℓ false) (cutSigOut_exch T R ℓ false) (cutSigIn_exch T R ℓ (!false))
      (cutSigOut_exch T R ℓ (!false)) :=
    (qPass_line I.toCutPalData ℓ).trans (hQ.strandSwap_eq R ℓ _ _ _ _ _ _ _ _ _)
  have hS := I.hstrand R hc hr hw₁ hw₂ hv₀ hv₁
  have hu := hU.1 R hc hr hw₁ hw₂ hv₀ hv₁
  obtain ⟨j, hj⟩ := Fintype.card_eq_one_iff.mp
    (show Fintype.card (I.Rg.Idx (.letter (cutL (.line ℓ.1 ℓ.2))) a (I.lineR ℓ a)) = 1 by
      simpa using I.hlines ℓ a (I.lineR ℓ a))
  have hR : ∀ c, c ≠ a → IsEmpty (I.Rg.Idx (.letter (cutL (.line ℓ.1 ℓ.2))) c (I.lineR ℓ a)) := fun c hc' => by
    have hne : I.lineR ℓ a ≠ I.lineR ℓ c := fun e => hc' ((I.lineR ℓ).injective e).symm
    exact Fintype.card_eq_zero_iff.mp (by simpa [hne] using I.hlines ℓ c (I.lineR ℓ a))
  have hL : ∀ c, c ≠ I.lineR ℓ a → IsEmpty (I.Rg.Idx (.letter (cutL (.line ℓ.1 ℓ.2))) a c) := fun c hc' =>
    Fintype.card_eq_zero_iff.mp (by simpa [hc'] using I.hlines ℓ a c)
  have htw : twistL (qActL I.toCutPalData) u s a = I.Rg.leftMul μC (s a) a (u a) := by
    show I.Rg.leftMul (qActL I.toCutPalData (cutL .even)) _ a _ = _
    rw [qActL_even, hm]
  have hpj := hp a (I.lineR ℓ a) (Pi.single j 1)
  rw [htw, hσ] at hpj
  have hs := RegularFibre.eq_lineSign_of_passes I.Rg _ j (fun j' => hj j') hR μC ηC hS.1 hS.2.2.1 (hu a).2.2.1
    (s a) hpj
  have hnat := RegularFibre.swapLaws_nat _ hsw
  have hunit := RegularFibre.swapLaws_unit _ hsw
  have hline := hU.2.1 R ℓ false (cutRole_parity T R (.cup false) trivial)
    (cutRole_parity T R (.exch ℓ false) trivial) (cutRole_parity T R (.exch ℓ (!false)) trivial)
    (cutSigIn_cup T R false) (cutSigOut_cup T R false) (cutSigIn_exch T R ℓ false) (cutSigOut_exch T R ℓ false)
    (cutSigIn_exch T R ℓ (!false)) (cutSigOut_exch T R ℓ (!false)) a j
  have hαN := fun z hz => I.Rg.lineAlphaF_onto_of_comm _ j (fun j' => hj j') hR hsw.2.2 hL _ _
    (I.tagGradeSum_mul_self _ _ _ _) hline z hz
  refine ⟨fun v hv => ?_, ?_, ?_⟩
  · rw [hs]
    exact I.Rg.lineSign_central _ j (hj := fun j' => hj j') (hR := hR) (μ := μC) (η := ηC) (hμ := hS.1)
      (hnat := hnat) (hunit := hunit) (hσ := hsw.2.2) (hL := hL) (hηL := hS.2.1) (hηR := hS.2.2.1)
      (hcm := (hu (I.lineR ℓ a)).2.1) (hca := (hu a).2.1) (hsm := (hu (I.lineR ℓ a)).2.2.1) (hsa := (hu a).2.2.1)
      (hαN := hαN) v hv
  · rw [hs]
    exact I.Rg.lineSign_sq _ j (hj := fun j' => hj j') (hR := hR) (μ := μC) (η := ηC) (hμ := hS.1)
      (hnat := hnat) (hunit := hunit) (hσ := hsw.2.2) (hL := hL) (hηL := hS.2.1) (hηR := hS.2.2.1)
      (hcm := (hu (I.lineR ℓ a)).2.1) (hca := (hu a).2.1) (hsm := (hu (I.lineR ℓ a)).2.2.1) (hsa := (hu a).2.2.1)
      (hαN := hαN) (hNa := (hu a).2.2.2.2.1)
  · rw [hs]
    exact I.Rg.gradingOp_lineSign _ j (hj := fun j' => hj j') (hR := hR) (par := I.par) (hparMap := I.hparMap)
      (hparJ := I.hparJ) (μ := μC) (hum := (hu (I.lineR ℓ a)).1) (hua := (hu a).1)

include hc hr hw₁ hw₂ hv₀ hv₁ in
/-- **The right multiplication on an odd letter by the unit is its read projection** (the right action is unital up
to the read projection, `hactX`). -/
theorem CutRecordCore.rightMulMat_unit_odd (o : Bool)
    (hs : RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o))))
    (hs₁ : cutSigIn T R (.split o) = [(physRoles T R).letter (.odd o)])
    (hs₂ : cutSigOut T R (.split o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter .even])
    (l m : I.J₀) :
    I.Rg.rightMulMat (cutActRXG I.toCutPalData T R o hs hs₁ hs₂) (I.Rg.unitVec ηC m) l = I.readProjL R (.odd o) l m :=
  I.Rg.rightMulMat_act_unit_proj ηC ⟨I.RP (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RP_memB _⟩ _
    (I.hactX R o hs hs₁ hs₂ (cutRole_parity T R (.cup o) trivial) (cutRole_parity T R (.cap (!o)) trivial)
      (cutSigIn_cup T R o) (cutSigOut_cup T R o) (cutSigIn_cap_not T R o) (cutSigOut_cap T R (!o)) hc hr hw₁ hw₂ hv₀
      hv₁).2.2.1 l m

section Ports

variable (u s : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)

/-- The left multiplication on an odd letter through the generated left action at the cut. -/
abbrev cutLX (x : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ) (o : Bool) (l m : I.J₀) :
    Matrix (I.Rg.Idx (.letter (cutL (.odd o))) l m) (I.Rg.Idx (.letter (cutL (.odd o))) l m) ℂ :=
  cutOddLX I R x (fun o => cutRole_parity T R (.cup o) trivial) (fun o => cutRole_parity T R (.cap (!o)) trivial)
    (fun o => cutSigIn_cup T R o) (fun o => cutSigOut_cup T R o) (fun o => cutSigIn_cap_not T R o)
    (fun o => cutSigOut_cap T R (!o)) o l m

/-- The right multiplication on an odd letter through the generated right action at the cut. -/
abbrev cutRX (x : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ) (o : Bool) (l m : I.J₀) :
    Matrix (I.Rg.Idx (.letter (cutL (.odd o))) l m) (I.Rg.Idx (.letter (cutL (.odd o))) l m) ℂ :=
  cutOddRX I R x o (cutRole_parity T R (.split o) trivial) (cutSigIn_split T R o) (cutSigOut_split T R o) l m

/-- **A left multiplication on an odd letter by an element whose right multiplication on the other odd letter is a sum
of right block units** is the sum of the left block units with the coefficients at its left label: the cup slides
the left multiplication to the transposed right one (`cut_slideX`). -/
theorem cutLX_of_cutRX (c : I.J₀ → I.Blk → ℂ) (o : Bool)
    (hRX : ∀ l m, cutRX I R s o l m = ∑ i, c m i • blkUnitR I (cutL (.odd o)) i l m) (l m : I.J₀) :
    cutLX I R s (!o) l m = ∑ i, c l i • blkUnitL I (cutL (.odd (!o))) i l m := by
  refine leftX_of_slide I R o l m (c l) _ ?_
  rw [← hRX]
  exact cut_slideX I R s (fun o => cutRole_parity T R (.split o) trivial) (fun o => cutSigIn_split T R o)
    (fun o => cutSigOut_split T R o) (fun o => cutRole_parity T R (.cup o) trivial)
    (fun o => cutRole_parity T R (.cap (!o)) trivial) (fun o => cutSigIn_cup T R o) (fun o => cutSigOut_cup T R o)
    (fun o => cutSigIn_cap_not T R o) (fun o => cutSigOut_cap T R (!o)) o l m

include hc hr hw₁ hw₂ hv₀ hv₁ in
/-- **The left generator twisted by `s` on `A`** is the left multiplication by `s` after that by the generator. -/
theorem leftMulMat_twistL_A (a b : I.J₀) :
    I.Rg.leftMulMat (qActL I.toCutPalData (cutL .even)) (twistL (qActL I.toCutPalData) u s a) b =
      cutOddL I R hc hw₁ hw₂ s a b * cutOddL I R hc hw₁ hw₂ u a b := by
  have hm : mulF I.toCutPalData = μC := I.q_cut_palette_laws.mulF_eq R hc hw₁ hw₂
  show I.Rg.leftMulMat (qActL I.toCutPalData (cutL .even))
    (I.Rg.leftMul (qActL I.toCutPalData (cutL .even)) (s a) a (u a)) b = _
  rw [qActL_even, hm]
  exact (I.Rg.leftMulMat_mul μC (I.hstrand R hc hr hw₁ hw₂ hv₀ hv₁).1 (s a) (u a) b).symm

include hc hr hw₁ hw₂ hv₀ hv₁ in
/-- **The left generator twisted by `s` on an odd letter** is the left multiplication by `s` after that by the
generator. -/
theorem leftMulMat_twistL_X (o : Bool) (a b : I.J₀) :
    I.Rg.leftMulMat (qActL I.toCutPalData (cutL (.odd o))) (twistL (qActL I.toCutPalData) u s a) b =
      cutLX I R s o a b * cutLX I R u o a b := by
  have hQ := I.q_cut_palette_laws
  have hm : mulF I.toCutPalData = μC := hQ.mulF_eq R hc hw₁ hw₂
  have hact := (I.hactX R o (cutRole_parity T R (.split o) trivial) (cutSigIn_split T R o) (cutSigOut_split T R o)
    (cutRole_parity T R (.cup o) trivial) (cutRole_parity T R (.cap (!o)) trivial) (cutSigIn_cup T R o)
    (cutSigOut_cup T R o) (cutSigIn_cap_not T R o) (cutSigOut_cap T R (!o)) hc hr hw₁ hw₂ hv₀ hv₁).1.1
  show I.Rg.leftMulMat (qActL I.toCutPalData (cutL (.odd o)))
    (I.Rg.leftMul (qActL I.toCutPalData (cutL .even)) (s a) a (u a)) b = _
  rw [qActL_even, hm, qActL_odd, hQ.actLX_eq R o (cutRole_parity T R (.cup o) trivial)
    (cutRole_parity T R (.cap (!o)) trivial) (cutSigIn_cup T R o) (cutSigOut_cup T R o) (cutSigIn_cap_not T R o)
    (cutSigOut_cap T R (!o))]
  exact (I.Rg.leftMulMat_act_mul μC _ hact (s a) (u a) b).symm

include hc hr hw₁ hw₂ hv₀ hv₁ in
/-- **The right generator twisted by `s` on an odd letter** is the right multiplication by the generator after that by
`s`. -/
theorem rightMulMat_twistL_X (o : Bool) (a c : I.J₀) :
    I.Rg.rightMulMat (qActR I.toCutPalData (cutL (.odd o))) (twistL (qActL I.toCutPalData) u s c) a =
      cutRX I R u o a c * cutRX I R s o a c := by
  have hQ := I.q_cut_palette_laws
  have hm : mulF I.toCutPalData = μC := hQ.mulF_eq R hc hw₁ hw₂
  have hν := (I.hactX R o (cutRole_parity T R (.split o) trivial) (cutSigIn_split T R o) (cutSigOut_split T R o)
    (cutRole_parity T R (.cup o) trivial) (cutRole_parity T R (.cap (!o)) trivial) (cutSigIn_cup T R o)
    (cutSigOut_cup T R o) (cutSigIn_cap_not T R o) (cutSigOut_cap T R (!o)) hc hr hw₁ hw₂ hv₀ hv₁).2.1
  show I.Rg.rightMulMat (qActR I.toCutPalData (cutL (.odd o)))
    (I.Rg.leftMul (qActL I.toCutPalData (cutL .even)) (s c) c (u c)) a = _
  rw [qActL_even, hm, qActR_odd, hQ.actRX_eq R o (cutRole_parity T R (.split o) trivial) (cutSigIn_split T R o)
    (cutSigOut_split T R o)]
  exact (I.Rg.rightMulMat_act_mul μC _ hν (u c) (s c) a).symm

end Ports

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

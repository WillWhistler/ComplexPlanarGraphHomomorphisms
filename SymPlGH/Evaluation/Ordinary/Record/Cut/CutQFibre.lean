module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQPalette
public import SymPlGH.Evaluation.Ordinary.QueerCentralFacts
public import SymPlGH.Evaluation.Ordinary.FibreActSquare
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQOddGenR

@[expose] public section

attribute [local simp] Function.swap

/-!
# The odd generator of the inputs at the cut on the letters it acts on

See Lemmas 17.19 and 17.16.

At multiplicity two the inputs at the cut have an odd generator `u` of the strand, central on the neutral fibre, with
algebraic multiplications (`CutRecordInputs.qU`, from `hqueerA`; its laws `CutRecordInputs.qU_spec`, the
algebraicity `CutRecordInputs.qU_alg`). The actions of
the strand on `A` and on the odd letters are the generated product and actions of the coupons of a record field
(`QCutPaletteLaws`): a unital Frobenius product (`hstrand`) and Frobenius actions unital up to the read projections
of the odd letters, which they absorb (`hactX`). Hence the left and right multiplications by `u` on these letters are
self-adjoint (the readers of the unit grade being self-adjoint, fixing the unit and commuting with both
multiplications), and on `A` at equal labels they agree on the neutral fibre (`CutRecordInputs.qOddGen`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.Super (gradingOp)
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open scoped Matrix Kronecker

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]

/-- **The letters the odd generator acts on**: `A` and the two odd letters. -/
def qCarrier : Finset (PLetter Lf.period) := {cutL .even, cutL (.odd true), cutL (.odd false)}

attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fBlk CutRecordCore.dBlk
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.fGy CutRecordCore.dGy

/-- **The multiplications by an element of its own star at the cut** (Section 17, Clifford summands): for a family `u`
of elements of the strand of the unit grade, central on the neutral fibre (the range of the reader of the unit grade)
and their own star, the left and right multiplications on the letters of `qCarrier` are self-adjoint and agree on `A`
at equal labels on the neutral fibre. -/
theorem CutRecordCore.qOddGen_of {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T)
    {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (hc : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy)))
    (hr : RoleParity (physRoleOf T R ((physRoles T R).coupon .root)))
    (hw₁ : cutSigIn T R .copy = [(physRoles T R).letter .even])
    (hw₂ : cutSigOut T R .copy = [(physRoles T R).letter .even, (physRoles T R).letter .even])
    (hv₀ : cutSigIn T R .root = []) (hv₁ : cutSigOut T R .root = [(physRoles T R).letter .even])
    (hs : ∀ o, RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o))))
    (hs₁ : ∀ o, cutSigIn T R (.split o) = [(physRoles T R).letter (.odd o)])
    (hs₂ : ∀ o, cutSigOut T R (.split o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter .even])
    (hcu : ∀ o, RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o))))
    (hca : ∀ o, RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap (!o)))))
    (h₁ : ∀ o, cutSigIn T R (.cup o) = [(physRoles T R).letter .even])
    (h₂ : ∀ o, cutSigOut T R (.cup o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.odd (!o))])
    (h₃ : ∀ o, cutSigIn T R (.cap (!o)) = [(physRoles T R).letter (.odd (!o)), (physRoles T R).letter (.odd o)])
    (h₄ : ∀ o, cutSigOut T R (.cap (!o)) = [])
    (u : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
    (hcen : ∀ a w, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ w = w →
      I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (u a) a w =
        I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) w a (u a))
    (hst : ∀ a, I.Rg.fibreStar (cutMulG I.toCutPalData T R hc hw₁ hw₂) (cutUnitG I.toCutPalData T R hr hv₀ hv₁) (u a) =
      u a)
    (hgr : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ u a = u a) :
    (∀ y ∈ qCarrier, ∀ a b : I.J₀,
      (I.Rg.leftMulMat (qActL I.toCutPalData y) (u a) b)ᴴ = I.Rg.leftMulMat (qActL I.toCutPalData y) (u a) b) ∧
    (∀ y ∈ qCarrier, ∀ a b : I.J₀,
      (I.Rg.rightMulMat (qActR I.toCutPalData y) (u b) a)ᴴ = I.Rg.rightMulMat (qActR I.toCutPalData y) (u b) a) ∧
    (∀ a : I.J₀, I.Rg.leftMulMat (qActL I.toCutPalData (cutL .even)) (u a) a *
        tagGradeSum I.Tf I.grOf (cutL .even) 1 a a =
      I.Rg.rightMulMat (qActR I.toCutPalData (cutL .even)) (u a) a * tagGradeSum I.Tf I.grOf (cutL .even) 1 a a) := by
  have hPP := fun b => I.tagGradeSum_mul_self (cutL .even) 1 b b
  have hPh := fun b => tagGradeSum_conjTranspose I (cutL .even) 1 b b
  have hPη := cutUnit_grade I R hc hr hw₁ hw₂ hv₀ hv₁
  have hPL := fun b => cutOddL_comm_grade I R hc hw₁ hw₂ u hgr 1 b b
  have hPR := fun b => cutOddR_comm_grade I R hc hw₁ hw₂ u hgr 1 b b
  have hQ := I.q_cut_palette_laws
  have hm : mulF I.toCutPalData = cutMulG I.toCutPalData T R hc hw₁ hw₂ := hQ.mulF_eq R hc hw₁ hw₂
  obtain ⟨-, hηL, hηR, hF⟩ := I.hstrand R hc hr hw₁ hw₂ hv₀ hv₁
  have hX : ∀ o, actLX I.toCutPalData o = cutActLXG I.toCutPalData T R o (hcu o) (hca o) (h₁ o) (h₂ o) (h₃ o)
      (h₄ o) := fun o => hQ.actLX_eq R o (hcu o) (hca o) (h₁ o) (h₂ o) (h₃ o) (h₄ o)
  have hY : ∀ o, actRX I.toCutPalData o = cutActRXG I.toCutPalData T R o (hs o) (hs₁ o) (hs₂ o) :=
    fun o => hQ.actRX_eq R o (hs o) (hs₁ o) (hs₂ o)
  have hact := fun o => I.hactX R o (hs o) (hs₁ o) (hs₂ o) (hcu o) (hca o) (h₁ o) (h₂ o) (h₃ o) (h₄ o) hc hr hw₁
    hw₂ hv₀ hv₁
  let Pr : ∀ o : Bool, (cutPalB I.toCutPalData).homSpan (.letter (cutL (.odd o))) (.letter (cutL (.odd o))) :=
    fun o => ⟨I.toCutPalData.RP (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RP_memB _⟩
  refine ⟨fun y hy a b => ?_, fun y hy a b => ?_, fun a => ?_⟩
  · simp only [qCarrier, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · rw [qActL_even, hm]
      exact I.Rg.leftMulMat_adj_of_star _ _ (u a) (hst a) _ hηL hF b
    all_goals
      rw [qActL_odd, hX]
      exact I.Rg.leftMulMat_adj_of_star_proj _ _ (u a) (hst a) _ (Pr _) (hact _).1.2.1 (hact _).1.2.2.2
        (hact _).1.2.2.1 b
  · simp only [qCarrier, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · rw [qActR_even, hm]
      exact I.Rg.rightMulMat_adj_of_central _ _ hηL hηR hF (u b) _ (hPP b) (hPh b) (hPη b) (hPL b) (hPR b)
        (hcen b) (hst b) _ hηR (RegularFibre.frobenius_right _ hF) a
    all_goals
      rw [qActR_odd, hY]
      exact I.Rg.rightMulMat_adj_of_central_proj _ _ hηL hηR hF (u b) _ (hPP b) (hPh b) (hPη b) (hPL b) (hPR b)
        (hcen b) (hst b) _ (Pr _)
        (hact _).2.2.1 (hact _).2.2.2.2 (hact _).2.2.2.1 a
  · rw [qActL_even, qActR_even, hm]
    exact I.Rg.leftMulMat_eq_rightMulMat_of_central _ _ (hPP a) (u a) (hcen a)

/-- **The laws of the odd generator of the inputs at the cut** (`CutRecordInputs.qU_laws`), unfolded. -/
theorem CutRecordInputs.qU_spec {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T)
    (hμ : I.μ = 2) : queerLawsAt I.toCutPalData T I.Rg I.Pp I.C I.e I.par I.Tf I.grOf I.lineR (I.qU hμ) :=
  I.qU_laws hμ

/-- **The multiplications by the odd generator of the inputs at the cut are algebraic** (`CutRecordInputs.hqueerA`). -/
theorem CutRecordInputs.qU_alg {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T)
    (hμ : I.μ = 2) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (hc : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy)))
    (hw₁ : cutSigIn T R .copy = [(physRoles T R).letter .even])
    (hw₂ : cutSigOut T R .copy = [(physRoles T R).letter .even, (physRoles T R).letter .even]) (a b : I.J₀) :
    (∀ i j, I.Rg.leftMulMat (cutMulG I.toCutPalData T R hc hw₁ hw₂) (I.qU hμ a) b i j ∈ algNum) ∧
      ∀ (o : Bool) (hs : RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o))))
        (hs₁ : cutSigIn T R (.split o) = [(physRoles T R).letter (.odd o)])
        (hs₂ : cutSigOut T R (.split o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter .even])
        (hcu : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o))))
        (hca : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap (!o)))))
        (h₁ : cutSigIn T R (.cup o) = [(physRoles T R).letter .even])
        (h₂ : cutSigOut T R (.cup o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.odd (!o))])
        (h₃ : cutSigIn T R (.cap (!o)) = [(physRoles T R).letter (.odd (!o)), (physRoles T R).letter (.odd o)])
        (h₄ : cutSigOut T R (.cap (!o)) = []),
        (∀ i j, I.Rg.leftMulMat (cutActLXG I.toCutPalData T R o hcu hca h₁ h₂ h₃ h₄) (I.qU hμ a) b i j ∈ algNum) ∧
          ∀ i j, I.Rg.rightMulMat (cutActRXG I.toCutPalData T R o hs hs₁ hs₂) (I.qU hμ a) b i j ∈ algNum :=
  (Classical.choose_spec (I.hqueerA hμ)).2 R hc hw₁ hw₂ a b

/-- **The left multiplication by the odd generator on an odd letter squares to its read projection** (Lemma 17.27,
Clifford summands): the action is a module action unital up to the read projection, and the generator squares to the
unit. -/
theorem CutRecordInputs.qU_sqL {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T)
    (hμ : I.μ = 2) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (hc : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy)))
    (hr : RoleParity (physRoleOf T R ((physRoles T R).coupon .root)))
    (hw₁ : cutSigIn T R .copy = [(physRoles T R).letter .even])
    (hw₂ : cutSigOut T R .copy = [(physRoles T R).letter .even, (physRoles T R).letter .even])
    (hv₀ : cutSigIn T R .root = []) (hv₁ : cutSigOut T R .root = [(physRoles T R).letter .even])
    (hs : ∀ o, RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o))))
    (hs₁ : ∀ o, cutSigIn T R (.split o) = [(physRoles T R).letter (.odd o)])
    (hs₂ : ∀ o, cutSigOut T R (.split o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter .even])
    (hcu : ∀ o, RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o))))
    (hca : ∀ o, RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap (!o)))))
    (h₁ : ∀ o, cutSigIn T R (.cup o) = [(physRoles T R).letter .even])
    (h₂ : ∀ o, cutSigOut T R (.cup o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.odd (!o))])
    (h₃ : ∀ o, cutSigIn T R (.cap (!o)) = [(physRoles T R).letter (.odd (!o)), (physRoles T R).letter (.odd o)])
    (h₄ : ∀ o, cutSigOut T R (.cap (!o)) = []) (o : Bool) (l m : I.J₀) :
    I.Rg.leftMulMat (cutActLXG I.toCutPalData T R o (hcu o) (hca o) (h₁ o) (h₂ o) (h₃ o) (h₄ o)) (I.qU hμ l) m *
        I.Rg.leftMulMat (cutActLXG I.toCutPalData T R o (hcu o) (hca o) (h₁ o) (h₂ o) (h₃ o) (h₄ o)) (I.qU hμ l) m =
      I.Rg.map ⟨I.toCutPalData.RP (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RP_memB _⟩ l m := by
  have hact := I.hactX R o (hs o) (hs₁ o) (hs₂ o) (hcu o) (hca o) (h₁ o) (h₂ o) (h₃ o) (h₄ o) hc hr hw₁ hw₂ hv₀ hv₁
  let Pr : (cutPalB I.toCutPalData).homSpan (.letter (cutL (.odd o))) (.letter (cutL (.odd o))) :=
    ⟨I.toCutPalData.RP (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RP_memB _⟩
  exact I.Rg.leftMulMat_sq_proj (cutMulG I.toCutPalData T R hc hw₁ hw₂) (cutUnitG I.toCutPalData T R hr hv₀ hv₁) Pr
    (cutActLXG I.toCutPalData T R o (hcu o) (hca o) (h₁ o) (h₂ o) (h₃ o) (h₄ o)) hact.1.1 hact.1.2.1 (I.qU hμ l)
    ((I.qU_spec hμ).1 R hc hr hw₁ hw₂ hv₀ hv₁ l).2.2.1 m

/-- **The right multiplication by the odd generator on an odd letter squares to its read projection** (Lemma 17.27,
Clifford summands). -/
theorem CutRecordInputs.qU_sqR {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T)
    (hμ : I.μ = 2) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (hc : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy)))
    (hr : RoleParity (physRoleOf T R ((physRoles T R).coupon .root)))
    (hw₁ : cutSigIn T R .copy = [(physRoles T R).letter .even])
    (hw₂ : cutSigOut T R .copy = [(physRoles T R).letter .even, (physRoles T R).letter .even])
    (hv₀ : cutSigIn T R .root = []) (hv₁ : cutSigOut T R .root = [(physRoles T R).letter .even])
    (hs : ∀ o, RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o))))
    (hs₁ : ∀ o, cutSigIn T R (.split o) = [(physRoles T R).letter (.odd o)])
    (hs₂ : ∀ o, cutSigOut T R (.split o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter .even])
    (hcu : ∀ o, RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o))))
    (hca : ∀ o, RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap (!o)))))
    (h₁ : ∀ o, cutSigIn T R (.cup o) = [(physRoles T R).letter .even])
    (h₂ : ∀ o, cutSigOut T R (.cup o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.odd (!o))])
    (h₃ : ∀ o, cutSigIn T R (.cap (!o)) = [(physRoles T R).letter (.odd (!o)), (physRoles T R).letter (.odd o)])
    (h₄ : ∀ o, cutSigOut T R (.cap (!o)) = []) (o : Bool) (l m : I.J₀) :
    I.Rg.rightMulMat (cutActRXG I.toCutPalData T R o (hs o) (hs₁ o) (hs₂ o)) (I.qU hμ m) l *
        I.Rg.rightMulMat (cutActRXG I.toCutPalData T R o (hs o) (hs₁ o) (hs₂ o)) (I.qU hμ m) l =
      I.Rg.map ⟨I.toCutPalData.RP (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RP_memB _⟩ l m := by
  have hact := I.hactX R o (hs o) (hs₁ o) (hs₂ o) (hcu o) (hca o) (h₁ o) (h₂ o) (h₃ o) (h₄ o) hc hr hw₁ hw₂ hv₀ hv₁
  let Pr : (cutPalB I.toCutPalData).homSpan (.letter (cutL (.odd o))) (.letter (cutL (.odd o))) :=
    ⟨I.toCutPalData.RP (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RP_memB _⟩
  exact I.Rg.rightMulMat_sq_proj (cutMulG I.toCutPalData T R hc hw₁ hw₂) (cutUnitG I.toCutPalData T R hr hv₀ hv₁) Pr
    (cutActRXG I.toCutPalData T R o (hs o) (hs₁ o) (hs₂ o)) hact.2.1 hact.2.2.1 (I.qU hμ m)
    ((I.qU_spec hμ).1 R hc hr hw₁ hw₂ hv₀ hv₁ m).2.2.1 l

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

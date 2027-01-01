module

public import SymPlGH.Evaluation.Ordinary.Record.RecordsFromCutGauge
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQGaugeX
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQLineTwists

/-!
# The coherent matrix-unit gauge of type Q at the cut and the records assembly on blocks of type Q

At multiplicity two the inputs at the cut have a coherent matrix-unit gauge of type Q on every record field
(`exists_cutGaugeQAt`, from `exists_cutGaugeQ`) for their odd generator `CutRecordInputs.qU`: the generator is odd,
central on the neutral fibre, squares to the unit, is its own star, of the trivial tag grade, slides along the cup of
`A` (the cup carrying its left multiplication on `A` to the transposed right one) (`hqueer`) and is algebraic
(`hqueerA`); its multiplications are self-adjoint (`CutRecordCore.qOddGen_of`) and on the odd letters square to the
read projections (`CutRecordInputs.qU_sqL`, `CutRecordInputs.qU_sqR`). With the twists of the odd generator
(`cut_q_twists_exist`) the records assembly at the cut on blocks of type Q follows from the data of type Q
(`cutAssemblyQExists_of`), and with it the records input of the frontier (`recordsFromCut_of_dataQ`).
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
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open Matrix
open SymPlGH.Algebra.Super (gradingOp)
open scoped Matrix Kronecker

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.fJ CutRecordCore.dJ
  CutRecordCore.aG CutRecordCore.nD CutRecordCore.fGy CutRecordCore.dGy CutRecordCore.nB CutRecordCore.fBlk
  CutRecordCore.dBlk

section Gauge

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T) (hμ : I.μ = 2)

/-- **The inputs at the cut have a coherent matrix-unit gauge of type Q** at multiplicity two on every record field
(`exists_cutGaugeQ`) for their odd generator: its conjuncts in `hqueer`, its multiplications self-adjoint
(`CutRecordCore.qOddGen_of`) and on the odd letters squaring to the read projections (`CutRecordInputs.qU_sqL`,
`CutRecordInputs.qU_sqR`). -/
theorem exists_cutGaugeQAt {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) :
    ∃ (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
      (famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even))
      (multA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin 2)
      (rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B)
      (blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk)
      (rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B)
      (multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m →
        Fin (2 * (2 * (2 * cutKXQ I))))
      (liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool)
      (πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l),
      CutGaugeQAt I hμ R V famA multA rowA colA blkX rowX colX multX liveX πX := by
  have hc := cutRole_parity T R .copy trivial
  have hr := cutRole_parity T R .root trivial
  have hs : ∀ o, RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o))) := fun o =>
    cutRole_parity T R (.split o) trivial
  have hcu : ∀ o, RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o))) := fun o =>
    cutRole_parity T R (.cup o) trivial
  have hca : ∀ o, RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap (!o)))) := fun o =>
    cutRole_parity T R (.cap (!o)) trivial
  have hu := fun a => (I.qU_spec hμ).1 R hc hr (cutSigIn_copy T R) (cutSigOut_copy T R)
    (cutSigIn_root T R) (cutSigOut_root T R) a
  have hQ := I.q_cut_palette_laws
  have hG := I.qOddGen_of R hc hr (cutSigIn_copy T R) (cutSigOut_copy T R) (cutSigIn_root T R) (cutSigOut_root T R)
    hs (cutSigIn_split T R) (cutSigOut_split T R) hcu hca (cutSigIn_cup T R) (cutSigOut_cup T R) (cutSigIn_cap_not T R)
    (fun o => cutSigOut_cap T R (!o)) (I.qU hμ) (fun a => (hu a).2.1) (fun a => (hu a).2.2.2.1)
    (fun a => (hu a).2.2.2.2.1)
  have hA : cutL .even ∈ (qCarrier : Finset (PLetter Lf.period)) := Finset.mem_insert_self _ _
  have hX : cutL (.odd false) ∈ (qCarrier : Finset (PLetter Lf.period)) := by
    unfold qCarrier
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hL : qActL I.toCutPalData (cutL (.odd false)) = cutActLXG I.toCutPalData T R false (hcu false) (hca false)
      (cutSigIn_cup T R false) (cutSigOut_cup T R false) (cutSigIn_cap_not T R false) (cutSigOut_cap T R (!false)) :=
    (qActL_odd I.toCutPalData false).trans (hQ.actLX_eq R false _ _ _ _ _ _)
  have hR : qActR I.toCutPalData (cutL (.odd false)) = cutActRXG I.toCutPalData T R false (hs false)
      (cutSigIn_split T R false) (cutSigOut_split T R false) :=
    (qActR_odd I.toCutPalData false).trans (hQ.actRX_eq R false _ _ _)
  exact exists_cutGaugeQ (I := I.toCutRecordCore) (R := R) (hc := hc) (hr := hr) (hw₁ := cutSigIn_copy T R)
    (hw₂ := cutSigOut_copy T R) (hv₀ := cutSigIn_root T R) (hv₁ := cutSigOut_root T R) (u := I.qU hμ) (hs := hs)
    (hs₁ := cutSigIn_split T R) (hs₂ := cutSigOut_split T R) (hcu := hcu) (hca := hca) (h₁ := cutSigIn_cup T R)
    (h₂ := cutSigOut_cup T R) (h₃ := cutSigIn_cap_not T R) (h₄ := fun o => cutSigOut_cap T R (!o)) hμ
    (fun a => (hu a).1) (fun a => (hu a).2.1) (fun a => (hu a).2.2.1) (fun a => (hu a).2.2.2.1)
    (fun a => (hu a).2.2.2.2.1) (fun l m => (hu l).2.2.2.2.2.1 m)
    (fun l m => by
      have e := hG.2.1 _ hA l m
      rw [qActR_even, hQ.mulF_eq R hc (cutSigIn_copy T R) (cutSigOut_copy T R)] at e
      exact e)
    (fun l m i j => (I.qU_alg hμ R hc (cutSigIn_copy T R) (cutSigOut_copy T R) l m).1 i j)
    (fun l m => by have e := hG.1 _ hX l m; rw [hL] at e; exact e)
    (fun l m => by have e := hG.2.1 _ hX l m; rw [hR] at e; exact e)
    (fun l m => I.qU_sqL hμ R hc hr (cutSigIn_copy T R) (cutSigOut_copy T R) (cutSigIn_root T R)
      (cutSigOut_root T R) hs (cutSigIn_split T R) (cutSigOut_split T R) hcu hca (cutSigIn_cup T R)
      (cutSigOut_cup T R) (cutSigIn_cap_not T R) (fun o => cutSigOut_cap T R (!o)) false l m)
    (fun l m => I.qU_sqR hμ R hc hr (cutSigIn_copy T R) (cutSigOut_copy T R) (cutSigIn_root T R)
      (cutSigOut_root T R) hs (cutSigIn_split T R) (cutSigOut_split T R) hcu hca (cutSigIn_cup T R)
      (cutSigOut_cup T R) (cutSigIn_cap_not T R) (fun o => cutSigOut_cap T R (!o)) false l m)
    (fun l m i j => ((I.qU_alg hμ R hc (cutSigIn_copy T R) (cutSigOut_copy T R) l m).2 false (hs false)
      (cutSigIn_split T R false) (cutSigOut_split T R false) (hcu false) (hca false) (cutSigIn_cup T R false)
      (cutSigOut_cup T R false) (cutSigIn_cap_not T R false) (cutSigOut_cap T R (!false))).1 i j)
    (fun l m i j => ((I.qU_alg hμ R hc (cutSigIn_copy T R) (cutSigOut_copy T R) m l).2 false (hs false)
      (cutSigIn_split T R false) (cutSigOut_split T R false) (hcu false) (hca false) (cutSigIn_cup T R false)
      (cutSigOut_cup T R false) (cutSigIn_cap_not T R false) (cutSigOut_cap T R (!false))).2 i j)
    I.halg I.hmAlg (I.hCalg R)

end Gauge

/-- **Coherent matrix-unit gauges of type Q exist at the cut** (`exists_cutGaugeQAt`). -/
theorem cut_gauge_q_exists_at : CutGaugeQExistsAt := fun _ I hμ _ R => exists_cutGaugeQAt I hμ R

/-- **The records assembly at the cut on blocks of type Q** (Lemma 17.27) from the data of
type Q (`hD`), the gauges of type Q (`cut_gauge_q_exists_at`) and the twists of the odd generator (`cut_q_twists_exist`)
existing. -/
theorem cutAssemblyQExists_of (hD : CutQDataExists) : CutAssemblyQExists :=
  cutAssemblyQExists_of_gauge cut_gauge_q_exists_at cut_q_twists_exist hD

/-- **The records assembly at the cut on blocks of type Q, with the entries at the face labels**, from the data of
type Q (`hD`), the gauges of type Q (`cut_gauge_q_exists_at`) and the twists of the odd generator (`cut_q_twists_exist`). -/
theorem cutAssemblyQFaceExists_of (hD : CutQDataExists) : CutAssemblyQFaceExists :=
  cutAssemblyQFaceExists_of_gauge cut_gauge_q_exists_at cut_q_twists_exist hD

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

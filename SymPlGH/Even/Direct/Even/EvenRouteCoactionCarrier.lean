module

public import SymPlGH.Even.Direct.Even.EvenRouteCoactionKinds
public import SymPlGH.Even.Direct.Even.EvenRouteLetterCup

/-!
# The coactions of the carrier `W` of a tag

Lemma 13.23 (on `W_(R,-r)` the balanced action of `D_R` is a reader with
fibres `E_J W`), Section 13 (Section 14: `θ(e_J) = E_J` is the curry of the coordinate product
through the duality of `W`), Theorem 14.1 and Lemma 13.19.

The reader of `W` by `D_R` is diagonal: `ρ_J = E_J`. Its coaction `e_y ↦ e_y ⊗ e_y` is the adjoint `θ*` of the
curry, `e_a ⊗ e_b ↦ [a = b] e_a`, after the genuine cup of the mate of `W` beside `W`
(`coactionPorts_diagonal`). The curry and its adjoint are placed by paid maps between packet cuts
(`carrierClassReaderOut`, `carrierDualClassReaderOut`); the gauge of the cut of `W ⊗ Wᵛ` is one and that of the
class code cut is `√w`, so a paid map is a member once `√w` lies in the field (`paidMap_mem`).

* `packetPlacement`, `packetLocalPlacement`: a packet cut on the ports of its word.
* `paidMap_mem`: a paid map between packet cuts is a member when its gauge ratio lies in the field.
* `coactionPorts_diagonal`: the coaction of a diagonal reader from the adjoint of the curry.
* `carrierName_coactionMem`: the coactions of the two orientations of the carrier `W` of a tag, moved to the
  letter coordinates and at the genuine mate, are members of the local palette with extended coefficients.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Kronecker

section Packets

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {n : ℕ} {u : Fin n → Bool}
  {p : Fin n → R.PortCurrent} {X : Type} [Fintype X] [DecidableEq X]

/-- The placed identity of a packet cut: its projector. -/
theorem packet_wire (A : NativePacketCut R P.field.complexEmbedding u p X) :
    (1 : Matrix X X ℂ) ∈ R.currentCodeMapBank u u p p A.chart A.chart :=
  ⟨A.projector, A.projectorScale, A.projectorScale.ne_zero, by rw [A.projectorRead, Matrix.mul_one]⟩

/-- **A packet cut on the ports of its word**, on its residue palette. -/
def packetPlacement (A : NativePacketCut R P.field.complexEmbedding u p X) : PortPlacement R X :=
  PortPlacement.ofWire n u p A.chart A.isometry (packet_wire A)

/-- **A packet cut on the ports of its word**, on the local palette with extended coefficients and the
loosened currents. -/
def packetLocalPlacement {Ex : ExactFieldPresentation} (period : ℕ) (lift : P.field.K →+* Ex.K)
    (keepLift : ∀ z, Ex.complexEmbedding (lift z) = P.field.complexEmbedding z)
    (A : NativePacketCut R P.field.complexEmbedding u p X) : PortPlacement (localExt R period lift) X :=
  PortPlacement.ofWire n u (R.loosenCurrent period ∘ p) A.chart A.isometry
    (ResiduePalette.currentCodeMapBank_coefficientExtend lift keepLift
      (R.currentCodeMapBank_phaseLoosened period (packet_wire A)))

/-- **A paid map between packet cuts is a member** when the ratio of their gauges lies in the field. -/
theorem paidMap_mem {m : ℕ} {v : Fin m → Bool} {q' : Fin m → R.PortCurrent} {Y : Type} [Fintype Y] [DecidableEq Y]
    {A : NativePacketCut R P.field.complexEmbedding u p X} {B : NativePacketCut R P.field.complexEmbedding v q' Y}
    {f : Matrix Y X ℂ} (θ : A.PaidMap B f) (root : P.field.K)
    (hroot : P.field.complexEmbedding root = ((B.gauge / A.gauge : ℂˣ) : ℂ)) :
    f ∈ R.currentCodeMapBank u v p q' A.chart B.chart := by
  have live : root ≠ 0 := by
    intro h
    rw [h, map_zero] at hroot
    exact (Units.ne_zero _) hroot.symm
  refine ⟨θ.placed, (θ.scale : P.field.K) * root, mul_ne_zero θ.scale.ne_zero live, ?_⟩
  rw [θ.read, NativePacketCut.multiplier, map_mul, hroot]

end Packets

section Diagonal

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

/-- **The coaction of a diagonal reader** (Section 13): the coaction `e_y ↦ e_y ⊗ e_y` of the
diagonal units `E_J` on a letter is the adjoint of the curry `e_J ↦ e_J ⊗ e_J`, from the letter and its mate to
the code, after the genuine cup of the mate beside the letter; a member when that adjoint is. -/
theorem coactionPorts_diagonal (codePl : PortPlacement R X) (L : PortPlacement R X)
    (θstar : (diagonalReaderOf (Equiv.refl X))ᴴ ∈ R.currentCodeMapBank (Fin.append L.shore L.mate.shore)
      codePl.shore (Fin.append L.current L.mate.current) codePl.current
      (orderedProductChart L.chart L.mate.chart) codePl.chart) :
    CoactionPorts codePl L (embeddedOperator (diagonalReaderOf (Equiv.refl X))) := by
  have bent := R.currentCodeMapBank_bendIdentity L.mate.chart L.mate.wire
  rw [PortPlacement.bentCupInclusion_eq] at bent
  have bent' : coordinateCupColumn ∈ R.currentCodeMapBank Fin.elim0 (Fin.append L.mate.shore L.mate.mate.shore)
      Fin.elim0 (Fin.append L.mate.current L.mate.mate.current) emptyPacketChart
      (orderedProductChart L.mate.chart L.mate.mate.chart) := bent
  have e0 : (Fin.elim0 : Fin 0 → R.PortCurrent) = 0 := funext fun i => i.elim0
  rw [L.mate_mate, e0] at bent'
  have ins := R.currentCodeMapBank_assocOutputLeft (mem_stateRight L bent')
  have th := R.currentCodeMapBank_parallel θstar L.wire
  have h := R.currentCodeMapBank_series (by
    convert orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ L.iso L.mate.iso) L.iso) ins th
  unfold CoactionPorts
  convert h using 1
  ext ⟨J, y'⟩ y
  simp only [SymPlGH.Evaluation.Frames.coactionMatrix, embeddedOperator, diagonalReaderOf, Matrix.of_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, id,
    Equiv.prodAssoc_apply, Matrix.conjTranspose_apply, Matrix.one_apply, coordinateCupColumn, Equiv.refl_apply]
  by_cases h1 : y' = J <;> by_cases h2 : y = J <;> simp [h1, h2, eq_comm] <;>
    first
    | exact fun h => h2 h.symm
    | exact fun h => h1 h.symm
    | exact fun h => absurd h.symm h2

end Diagonal

section Carrier

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod) (tag : RightCarryLabel period phasePeriod)
  (ex : ∀ s t : EntranceCode, NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
      (entranceCodeWord s) (entranceCodeWord t) (entranceCodeChart D DL DR C s) (entranceCodeChart D DL DR C t))
  (opposite : ∀ s t, (ex t s).exchange = (ex s t).exchangeᴴ)
  (fixes : ∀ s, (ex s s).exchange * copyMatrix (EntranceCodeType D (L := L) (T := T) DR s) =
    copyMatrix (EntranceCodeType D (L := L) (T := T) DR s))
  (probes : ∀ c, Nonempty (NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
    D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c)))
  (M : MarkedMirrorPlacement D.residuePalette)
  (edge : ∀ i j, D.presentation.field.complexEmbedding (D.presentation.block i j ^ (M.period - 1)) =
    star (D.presentation.field.complexEmbedding (D.presentation.block i j)))
  (left : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (M.leftLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get i a)))
  (right : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (M.rightLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get i a)))
  (conjK : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ z, D.presentation.field.complexEmbedding (conjK z) = star (D.presentation.field.complexEmbedding z))
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
  {Ex : ExactFieldPresentation} (lift : D.presentation.field.K →+* Ex.K)
  (keepLift : ∀ z, Ex.complexEmbedding (lift z) = D.presentation.field.complexEmbedding z)

/-- **The curry of the class reader of `W` is a member** (Section 13): its adjoint, from `W ⊗ Wᵛ` to the class
code, when the root `√w` of the fine width lies in the field. -/
theorem carrierClassReaderOut_mem (rootW : D.presentation.field.K)
    (rootRead : D.presentation.field.complexEmbedding rootW = balancedCopyScale C.fine.width) :
    (diagonalReaderOf (Equiv.refl (carrierFine D DR)))ᴴ ∈ D.residuePalette.currentCodeMapBank
      (Fin.append (packetPlacement (C.packetAt DL.control tag).val.cut).shore
        (packetPlacement (C.packetAt DL.control tag).val.cut).mate.shore)
      (ExchangeFamily.residuePlacement (entranceExchangeFamily D DL DR C ex opposite fixes probes) .classCode).shore
      (Fin.append (packetPlacement (C.packetAt DL.control tag).val.cut).current
        (packetPlacement (C.packetAt DL.control tag).val.cut).mate.current)
      (ExchangeFamily.residuePlacement (entranceExchangeFamily D DL DR C ex opposite fixes probes) .classCode).current
      (orderedProductChart (packetPlacement (C.packetAt DL.control tag).val.cut).chart
        (packetPlacement (C.packetAt DL.control tag).val.cut).mate.chart)
      (ExchangeFamily.residuePlacement (entranceExchangeFamily D DL DR C ex opposite fixes probes) .classCode).chart := by
  have h := paidMap_mem (carrierClassReaderOut D DL DR C tag) rootW (by
    rw [rootRead]
    change balancedCopyScale C.fine.width = (((C.originalNeutralCarryReader DL.control tag).gauge /
      ((C.packetAt DL.control tag).val.cut.gauge * (C.packetAt DL.control tag).val.cut.gauge⁻¹) : ℂˣ) : ℂ)
    rw [mul_inv_cancel, div_one, classReaderCut_gauge])
  rw [classReaderCut_chart_eq D DL DR C tag] at h
  exact h

/-- **The curry of the class reader of `Wᵛ` is a member** (Section 13): its adjoint, from `Wᵛ ⊗ W` to
the class code, when the root `√w` of the fine width lies in the field. -/
theorem carrierDualClassReaderOut_mem (rootW : D.presentation.field.K)
    (rootRead : D.presentation.field.complexEmbedding rootW = balancedCopyScale C.fine.width) :
    (diagonalReaderOf (Equiv.refl (carrierFine D DR)))ᴴ ∈ D.residuePalette.currentCodeMapBank
      (Fin.append (packetPlacement (C.packetAt DL.control tag).val.cut).mate.shore
        (packetPlacement (C.packetAt DL.control tag).val.cut).mate.mate.shore)
      (ExchangeFamily.residuePlacement (entranceExchangeFamily D DL DR C ex opposite fixes probes) .classCode).shore
      (Fin.append (packetPlacement (C.packetAt DL.control tag).val.cut).mate.current
        (packetPlacement (C.packetAt DL.control tag).val.cut).mate.mate.current)
      (ExchangeFamily.residuePlacement (entranceExchangeFamily D DL DR C ex opposite fixes probes) .classCode).current
      (orderedProductChart (packetPlacement (C.packetAt DL.control tag).val.cut).mate.chart
        (packetPlacement (C.packetAt DL.control tag).val.cut).mate.mate.chart)
      (ExchangeFamily.residuePlacement (entranceExchangeFamily D DL DR C ex opposite fixes probes) .classCode).chart := by
  have h := paidMap_mem (carrierDualClassReaderOut D DL DR C tag) rootW (by
    rw [rootRead]
    change balancedCopyScale C.fine.width = (((C.originalNeutralCarryReader DL.control tag).gauge /
      ((C.packetAt DL.control tag).val.cut.gauge⁻¹ * (C.packetAt DL.control tag).val.cut.gauge⁻¹⁻¹) : ℂˣ) : ℂ)
    rw [inv_inv, inv_mul_cancel, div_one, classReaderCut_gauge])
  rw [classReaderCut_chart_eq D DL DR C tag] at h
  exact h

/-- **The coactions of the two orientations of the carrier `W` of a tag are members** (Lemmas 13.23 and 14.32) of the
local palette with extended coefficients: the class reader at `W` moved to the letter coordinates, the mate class
reader at its genuine mate, when the root of the fine width lies in the field. -/
theorem carrierName_coactionMem (rootW : D.presentation.field.K)
    (rootRead : D.presentation.field.complexEmbedding rootW = balancedCopyScale C.fine.width)
    (colR : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .right).exchange *ᵥ (Pi.single (a, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .right → ℂ) =
      Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), a) 1)
    (colL : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .left).exchange *ᵥ (Pi.single (a, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .left → ℂ) =
      Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), a) 1)
    (anchorR : ∀ (t : EntranceCode) (d : EntranceCodeType D (L := L) (T := T) DR t),
      (ex .right t).exchange *ᵥ
          (Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), d) 1 :
            EntranceCodeType D (L := L) (T := T) DR .right × EntranceCodeType D (L := L) (T := T) DR t → ℂ) =
        Pi.single (d, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1)
    (anchorL : ∀ (t : EntranceCode) (d : EntranceCodeType D (L := L) (T := T) DR t),
      (ex .left t).exchange *ᵥ
          (Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), d) 1 :
            EntranceCodeType D (L := L) (T := T) DR .left × EntranceCodeType D (L := L) (T := T) DR t → ℂ) =
        Pi.single (d, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1)
    (U : ∀ c, NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
      D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c))
    {n : ℕ} (V : Matrix (Fin n) (carrierFine D DR) ℂ) (iso : Vᴴ * V = 1) (coiso : V * Vᴴ = 1) (o : Bool) :
    CoactionMem (ExchangeFamily.localPlacement (entranceExchangeFamily D DL DR C ex opposite fixes probes) period
        lift keepLift .classCode)
      (cond o ((packetLocalPlacement period lift keepLift (C.packetAt DL.control tag).val.cut).conj V iso coiso).mate
        ((packetLocalPlacement period lift keepLift (C.packetAt DL.control tag).val.cut).conj V iso coiso))
      ((carrierNameCarriers D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite colR colL
        anchorR anchorL U V iso coiso).reader o).proj := by
  have hc : (ExchangeFamily.localPlacement (entranceExchangeFamily D DL DR C ex opposite fixes probes) period lift
      keepLift .classCode).current =
      D.residuePalette.loosenCurrent period ∘ (0 : Fin 1 → D.residuePalette.PortCurrent) := by
    funext i
    exact (D.residuePalette.loosenCurrent_zero period).symm
  have hl' : (packetLocalPlacement period lift keepLift (C.packetAt DL.control tag).val.cut).mate.current =
      D.residuePalette.loosenCurrent period ∘ (packetPlacement (C.packetAt DL.control tag).val.cut).mate.current := by
    funext i
    have h := D.residuePalette.loosenCurrent_sub period 0
      ((packetPlacement (C.packetAt DL.control tag).val.cut).current i.rev)
    rw [zero_sub, D.residuePalette.loosenCurrent_zero, zero_sub] at h
    exact h.symm
  have forward := coactionMem_localExt period lift keepLift
    (ExchangeFamily.localPlacement (entranceExchangeFamily D DL DR C ex opposite fixes probes) period lift keepLift
      .classCode)
    (packetLocalPlacement period lift keepLift (C.packetAt DL.control tag).val.cut) _ _ hc rfl
    (coactionPorts_diagonal _ _ (carrierClassReaderOut_mem D DL DR C tag ex opposite fixes probes rootW rootRead))
  have mate := coactionMem_localExt period lift keepLift
    (ExchangeFamily.localPlacement (entranceExchangeFamily D DL DR C ex opposite fixes probes) period lift keepLift
      .classCode)
    (packetLocalPlacement period lift keepLift (C.packetAt DL.control tag).val.cut).mate _ _ hc hl'
    (coactionPorts_diagonal _ _ (carrierDualClassReaderOut_mem D DL DR C tag ex opposite fixes probes rootW rootRead))
  unfold carrierNameCarriers
  exact NameCarriers.ofCarrier_coactionMem
    (entranceCarrierW D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite anchorR anchorL U)
    V iso coiso .classCode
    (carrierClassReader D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite colR colL _
      (entranceCarrierW_pass D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite anchorR anchorL U))
    (carrierMateClassReader D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite colR colL _
      (entranceCarrierW_pass D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite anchorR anchorL U))
    True True _ _ _ _
    (ExchangeFamily.localPlacement (entranceExchangeFamily D DL DR C ex opposite fixes probes) period lift keepLift
      .classCode)
    (packetLocalPlacement period lift keepLift (C.packetAt DL.control tag).val.cut) forward mate o

end Carrier

end SymPlGH.Record.Direct

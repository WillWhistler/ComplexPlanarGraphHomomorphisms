module

public import SymPlGH.Problem.Native.NativeLetterEndProbe
public import SymPlGH.Problem.CurrentFiveRailReturn

/-!
# The native half-braid through a signed letter and its genuine dual

The two raised probes have the same transparent matrix identity.
The five-rail return is placed with the actual currents of the
word and the same occupied coordinates as the constituent passages.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut.PaidMap

open SymPlGH Matrix
open scoped Matrix

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → D.residuePalette.PortCurrent}
  {q : Fin b → D.residuePalette.PortCurrent}
  {U : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding u p A}
  {V : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding v q B}
  {f : Matrix B A ℂ} (F : U.PaidMap V f)

include F in
/-- Equal chart gauges retain the exact field scalar of a paid
map as its bank scalar. -/
theorem mem_currentCodeMapBank (gauges : V.gauge = U.gauge) :
    f ∈ D.currentCodeMapBank u v p q U.chart V.chart := by
  refine ⟨F.placed,(F.scale : D.presentation.field.K),Units.ne_zero _,?_⟩
  simpa [NativePacketCut.multiplier,gauges] using F.read

end SymPlGH.TwoSorted.NativePacketCut.PaidMap

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH SymPlGH.NativeOwner CopyPartition Matrix
open SymPlGH.ChannelProjection (entries)
open scoped Matrix

variable {l r a b n : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {I A B X : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype X] [DecidableEq X] [Nonempty X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin n → Bool}
  {p : Fin a → D.residuePalette.PortCurrent} {q : Fin b → D.residuePalette.PortCurrent}
  {t : Fin n → D.residuePalette.PortCurrent}
  {Q : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding u p A}
  {S : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding v q B}
  {X₀ : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding w t X}
  {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ}
  {C : Matrix (B × A) (A × B) ℂ}

omit [Fintype I] in
/-- The original exchange has its half-braid on the full occupied
matrix space of the letter. The COPY placements and the finite ray
set are used at the exact signed five-rail contour. -/
theorem probeHalfBraid_of_paidLetterEnd
    (control : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
    (F : (Q.tensor X₀).PaidMap (X₀.tensor Q) f) (G : (S.tensor X₀).PaidMap (X₀.tensor S) g)
    (H : (Q.tensor S).PaidMap (S.tensor Q) C) (lawsF : CheckerboardBlockProjections f)
    (lawsG : CheckerboardBlockProjections g) (iso : Cᴴ * C = 1) (coiso : C * Cᴴ = 1)
    (copyFirst : MatrixPassNatural (successiveCablePassage C C) C (coordinateCopy (C := A))ᴴ)
    (copySecond : MatrixPassNatural (successiveCablePassage (secondProbeExchange C) (secondProbeExchange C))
      (secondProbeExchange C) (coordinateCopy (C := B))ᴴ)
    (units : ProbeExchangeUnits C)
    (copyQ : Q.PaidMap (Q.tensor Q) (coordinateCopy (C := A)))
    (copyS : S.PaidMap (S.tensor S) (coordinateCopy (C := B)))
    (gaugeQ : Q.gauge = 1) (gaugeS : S.gauge = 1)
    (finite : (ResidueBoundaryGadget.rays D.residuePalette
      (operatorContour (fiveRailWord u v (Fin.append w (w ∘ Fin.rev)))
        (fiveRailWord u v (Fin.append w (w ∘ Fin.rev))))).Finite) :
    ProbeHalfBraid C (mixedProbePassage f f) (mixedProbePassage g g) := by
  let E := X₀.tensor X₀.dual
  let F' := F.letterEndProbe control lawsF
  let G' := G.letterEndProbe control lawsG
  let point := entries (1 : Matrix X X ℂ)
  have live : point ≠ 0 := by
    obtain ⟨x⟩ := ‹Nonempty X›
    intro zero
    have coordinate := congrFun zero (x,x)
    simp [point,entries] at coordinate
  obtain ⟨blocksF,pointF⟩ := NativePacketCut.PaidMap.letterEndProbe_laws lawsF
  obtain ⟨blocksG,pointG⟩ := NativePacketCut.PaidMap.letterEndProbe_laws lawsG
  exact D.probeHalfBraid_of_currentHost Q.isometry S.isometry E.isometry C _ _
    iso coiso blocksF.unitary.2 blocksG.unitary.2 copyFirst copySecond
    ((matrixPassNatural_copyProduct_iff _).mpr blocksF.rowProduct)
    ((matrixPassNatural_copyProduct_iff _).mpr blocksG.rowProduct)
    units point live (fun i => by simpa only [ite_true] using pointF i i)
    (fun i => by simpa only [ite_true] using pointG i i)
    (H.mem_currentCodeMapBank D (mul_comm _ _))
    (F'.mem_currentCodeMapBank D (mul_comm _ _)) (G'.mem_currentCodeMapBank D (mul_comm _ _))
    (copyQ.mem_currentCodeMapBank D (by change Q.gauge * Q.gauge = Q.gauge; rw [gaugeQ,mul_one]))
    (copyS.mem_currentCodeMapBank D (by change S.gauge * S.gauge = S.gauge; rw [gaugeS,mul_one]))
    ((NativePacketCut.PaidMap.identity Q).mem_currentCodeMapBank D rfl)
    ((NativePacketCut.PaidMap.identity S).mem_currentCodeMapBank D rfl)
    ((NativePacketCut.PaidMap.identity E).mem_currentCodeMapBank D rfl)
    control.mirror control.edge control.left control.right control.conjugate control.compatible finite

end SymPlGH.TwoSorted.FramedProductData

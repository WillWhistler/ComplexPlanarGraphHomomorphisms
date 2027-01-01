module

public import SymPlGH.Problem.Native.NativeReferenceResidual
public import SymPlGH.Problem.Native.NativeMarkedSourcePacket
public import SymPlGH.Problem.Native.NativeProbePlacement
public import SymPlGH.Problem.Native.NativeMatrixHostProduct
public import SymPlGH.Core.Code.CodeExchangeTransportTests
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance

/-!
# Compare the transported exchange with the original far-side exchange

The charged letter has been closed at its genuine ends. Its
transport is on the neutral code cuts and has the retained
marked tests needed for cofacial rigidity.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut.PaidMap

open SymPlGH CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {u : Fin a → Bool} {v : Fin b → Bool}
  {Q : NativePacketCut R emb u 0 A} {S : NativePacketCut R emb v 0 B}
  {T : Matrix (B × A) (A × B) ℂ}

/-- Neutralize the tensor notation for two zero-current cuts.
The two tensor orders have the same product of chart gauges. -/
def unitaryExchangePlacement (F : (Q.tensor S).PaidMap (S.tensor Q) T)
    (iso : Tᴴ * T = 1) (coiso : T * Tᴴ = 1) (units : ProbeExchangeUnits T) :
    NativeProbeExchange.UnitaryPlacement R emb u v Q.chart S.chart := by
  have neutral {m n : ℕ} : Fin.append (0 : Fin m → R.PortCurrent) (0 : Fin n → R.PortCurrent) = 0 := by
    funext i
    refine Fin.addCases (fun x => ?_) (fun x => ?_) i
    · rw [Fin.append_left]
      rfl
    · rw [Fin.append_right]
      rfl
  refine ⟨T,iso,coiso,units,F.placed.castWordsAndCurrents rfl rfl neutral neutral,
    F.scale,Units.ne_zero _,?_⟩
  rw [table_castWordsAndCurrents]
  change F.placed.table.map emb = emb (F.scale : P.field.K) • ((S.tensor Q).chart * T * (Q.tensor S).chartᴴ)
  have balance : (S.tensor Q).gauge = (Q.tensor S).gauge := mul_comm _ _
  simpa [NativePacketCut.multiplier,balance] using F.read

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Nonempty A] [Nonempty B] [Nonempty X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ}
  {C : Matrix (B × A) (A × B) ℂ}

/-- The transported first-code point and both transported unit
flips identify the paid transport with the exchange already
placed at the other source on these two code cuts. -/
theorem eq_originalExchange_of_carriedAnchor
    (F : (Q.tensor S).PaidMap (S.tensor Q) T)
    (Y : NativeProbeExchange R emb u v Q.chart S.chart)
    (slide : TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) C T)
    (blocksF : CheckerboardBlockProjections f) (blocksG : CheckerboardBlockProjections g)
    (iso : Tᴴ * T = 1) (coiso : T * Tᴴ = 1) (units : ProbeExchangeUnits C)
    (root : A)
    (point : MatrixPassNatural unitCarrierPassage f (Matrix.of fun i (_ : Unit) => (Pi.single root 1 : A → ℂ) i))
    (source : ∀ d : B, C *ᵥ (Pi.single (root,d) 1 : A × B → ℂ) = (Pi.single (d,root) 1 : B × A → ℂ))
    (target : ∀ d : B, Y.exchange *ᵥ (Pi.single (root,d) 1 : A × B → ℂ) = (Pi.single (d,root) 1 : B × A → ℂ))
    (code : NativeProbePlacement R colour emb side u Q.chart)
    (control : CheckerboardEncoderControl R side colour emb)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (Fin.append u u) (Fin.append u u))).Finite) :
    T = Y.exchange := by
  have flip := slide.transport_exchangeUnits blocksF.unitary.2 blocksG.unitary.2 blocksF.rowSum blocksG.rowSum units
  let out := F.unitaryExchangePlacement iso coiso flip
  have outRead : out.exchange = T := rfl
  have agrees (d : B) : out.exchange *ᵥ Pi.single (root,d) 1 = Y.exchange *ᵥ Pi.single (root,d) 1 := by
    rw [outRead]
    exact (slide.transport_anchor blocksG.unitary.2 root point source d).trans (target d).symm
  have equal := (out.eq_of_cofacialPlacedAnchors Y.unitaryPlacement Q.isometry S.isometry
    code.reversedWord code.chartDual code.copy code.copyScale code.copyLive code.copyRead
    control.mirror control.conjugate control.compatible control.edge control.left control.right finite
    (fun _ => root) agrees).1
  rw [outRead] at equal
  exact equal

/-- The copied diagonal supplies the exact cofacial comparison
for a self exchange transported through the original letter. -/
theorem eq_originalSelfExchange_of_carriedCopy
    {C₀ T₀ : Matrix (A × A) (A × A) ℂ}
    (F : (Q.tensor Q).PaidMap (Q.tensor Q) T₀)
    (Y : NativeProbeExchange R emb u u Q.chart Q.chart)
    (slide : TypedReferenceNatural (successiveCablePassage f f) (successiveCablePassage f f) C₀ T₀)
    (blocks : CheckerboardBlockProjections f)
    (iso : T₀ᴴ * T₀ = 1) (coiso : T₀ * T₀ᴴ = 1) (units : ProbeExchangeUnits C₀)
    (copy : MatrixPassNatural f (successiveCablePassage f f) (coordinateCopy (C := A)))
    (before : C₀ * coordinateCopy = coordinateCopy) (after : Y.exchange * coordinateCopy = coordinateCopy)
    (code : NativeProbePlacement R colour emb side u Q.chart)
    (control : CheckerboardEncoderControl R side colour emb)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (Fin.append u u) (Fin.append u u))).Finite) :
    T₀ = Y.exchange := by
  have flip := slide.transport_exchangeUnits blocks.unitary.2 blocks.unitary.2 blocks.rowSum blocks.rowSum units
  let out := F.unitaryExchangePlacement iso coiso flip
  have outRead : out.exchange = T₀ := rfl
  have diagonal := slide.transport_copiedDiagonal blocks.unitary.2 copy before
  have column (d : A) : (coordinateCopy (C := A)).col d = (Pi.single (d,d) 1 : A × A → ℂ) := by
    funext ⟨a,b⟩
    by_cases same : (a,b) = (d,d) <;> simp [coordinateCopy,same]
  have agrees (d : A) : out.exchange *ᵥ Pi.single (d,d) 1 = Y.exchange *ᵥ Pi.single (d,d) 1 := by
    rw [outRead,← column,← Matrix.col_mul_eq_mulVec_col,← Matrix.col_mul_eq_mulVec_col]
    exact congrArg (fun M : Matrix (A × A) A ℂ => M.col d) (diagonal.trans after.symm)
  have equal := (out.eq_of_cofacialPlacedAnchors Y.unitaryPlacement Q.isometry Q.isometry
    code.reversedWord code.chartDual code.copy code.copyScale code.copyLive code.copyRead
    control.mirror control.conjugate control.compatible control.edge control.left control.right finite id agrees).1
  rw [outRead] at equal
  exact equal

end SymPlGH.TwoSorted.NativePacketCut.PaidMap

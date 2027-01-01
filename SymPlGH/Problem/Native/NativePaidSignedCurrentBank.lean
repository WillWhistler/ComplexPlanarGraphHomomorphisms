module

public import SymPlGH.Problem.Native.NativeSignedCurrentBank
public import SymPlGH.Problem.Native.NativeMarkedCurrentRestriction

/-!
# Place both directions of the signed current passage

The old word's currents and port marks stay fixed. The input
projector restricts the whole two-rail cable, and the genuine
adjoint returns the current through the same occupied cuts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.SignedBankCurrentCrossing

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  {v : Fin n → Bool} {p : Fin n → R.PortCurrent}
  {A : NativePacketCut R emb v p X}
  {C : NativeUniformCodeModel R side colour emb} (D : NativeBankShoreData C)
  {W : NativePacketPassage A side colour} {a b : D.Label} (T : SignedBankCurrentCrossing D W a b)

local notation "Colour" => Fin l ⊕ Fin r
local notation "K" => P.field.K
local notation "Atom" => Fin C.split.blockCount
local notation "Host" => (D.control.hostPacketCut.tensor D.control.hostPacketCut)
local notation "J[" i
    "]" => C.carriedAtomProbeChart (NativeBasedCurrentPlacement.representative (ActualCurrentBank.selected i)) D.root
local notation "Pin" => physicalPinChart (physicalChannelNumbering colour)
local notation "Id" => (1 : Matrix X X ℂ)

theorem two_shore_chart : (Host).chart = Pin := by
  ext pins ⟨i,j⟩
  obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv 1 1).surjective pins
  have order : physicalChannelNumbering colour (i,j) =
      Fin.append (singleHostNumbering colour i) (singleHostNumbering colour j) := by
    funext z
    fin_cases z <;> rfl
  change (physicalPinChart (singleHostNumbering colour) ⊗ₖ physicalPinChart (singleHostNumbering colour))
      ((Fin.appendEquiv 1 1).symm ((Fin.appendEquiv 1 1) (x,y))) (i,j) =
    Pin (Fin.append x y) (i,j)
  rw [Equiv.symm_apply_apply,Matrix.kronecker_apply]
  simp only [physicalPinChart,Matrix.of_apply,order]
  have compare : Fin.append x y = Fin.append (singleHostNumbering colour i) (singleHostNumbering colour j) ↔
      x = singleHostNumbering colour i ∧ y = singleHostNumbering colour j := by
    change (Fin.appendEquiv 1 1) (x,y) =
      (Fin.appendEquiv 1 1) (singleHostNumbering colour i,singleHostNumbering colour j) ↔ _
    rw [(Fin.appendEquiv 1 1).injective.eq_iff,Prod.mk.injEq]
  simp only [compare]
  by_cases hx : x = singleHostNumbering colour i <;>
    by_cases hy : y = singleHostNumbering colour j <;> simp [hx,hy]

theorem bank_gauge (x : D.Label) : (D.labelPacketCut x).gauge = D.labelGauge := rfl

/-- The whole word crosses the current once. Its input projector
and the original carrier projector supply the remaining two
field factors. The output is read in the chosen bank chart. -/
def paid :
    (A.tensor (D.labelPacketCut a)).PaidMap ((D.labelPacketCut b).tensor A) T.transport := by
  let whole := W.sameShoreEndPaid D.control
  let J := A.chart
  let M := D.labelPacketCut a
  let N := D.labelPacketCut b
  have shores : Fin.append (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) = neutralChannelWord side := by
    funext z
    fin_cases z <;> rfl
  have currents : Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent) = 0 := by
    funext z
    fin_cases z <;> rfl
  let physical := whole.placed.castWordsAndCurrents
    (congrArg (Fin.append v) shores) (congrArg (Fin.append · v) shores)
    (congrArg (Fin.append p) currents) (congrArg (Fin.append · p) currents)
  have payment : (A.tensor Host).multiplier ((Host).tensor A) whole.scale = emb (whole.scale : K) := by
    change emb (whole.scale : K) * ((1*1*A.gauge/(A.gauge*(1*1)) : ℂˣ) : ℂ) = _
    simp
  have physicalRead : physical.table.map emb =
      emb (whole.scale : K) • (orderedProductChart Pin J * W.sameShoreEnd * (orderedProductChart J Pin)ᴴ) := by
    have same : physical.table = whole.placed.table := table_castWordsAndCurrents _ _ _ _ _
    rw [same,whole.read,payment]
    change emb (whole.scale : K) • (orderedProductChart (Host).chart J * W.sameShoreEnd *
      (orderedProductChart J (Host).chart)ᴴ) = _
    rw [two_shore_chart D]
  let payment := whole.scale * (A.projectorScale * M.projectorScale)
  refine ⟨(A.projector.parallel M.projector).series physical,payment,?_⟩
  have paidScale : (A.tensor M).multiplier (N.tensor A) payment = emb (payment : K) := by
    change emb (payment : K) * ((N.gauge * A.gauge/(A.gauge * M.gauge) : ℂˣ) : ℂ) = _
    rw [bank_gauge D a,bank_gauge D b,mul_comm D.labelGauge]
    simp
  have input : M.projector.table.map emb =
      emb (M.projectorScale : K) • ((Pin * J[a]) * (Pin * J[a])ᴴ) := by
    rw [M.projectorRead]
    rw [D.labelPacketCut_chart a]
    rfl
  rw [paidScale]
  change _ = emb (payment : K) •
    (orderedProductChart N.chart J * T.transport * (orderedProductChart J M.chart)ᴴ)
  rw [show N.chart = Pin * J[b] from D.labelPacketCut_chart b,
      show M.chart = Pin * J[a] from D.labelPacketCut_chart a]
  exact table_nativeSupportedTransport_onMarkedCut Pin J (physicalPinChart_isometry _) A.isometry
    J[a] J[b] W.sameShoreEnd T.transport T.slide A.projector M.projector physical
    emb A.projectorScale M.projectorScale whole.scale A.projectorRead input physicalRead

end SymPlGH.TwoSorted.SignedBankCurrentCrossing

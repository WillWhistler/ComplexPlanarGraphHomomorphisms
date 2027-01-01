module

public import SymPlGH.Bridge.PlaneNumericDenseFaceData
public import SymPlGH.Core.GaussianOrdinaryMatchgateChart
public import SymPlGH.Core.KoszulPolar

/-!
# Affine planar Koszul phase for ordinary matchgate charts

The plane-map face solver represents the Koszul quadratic
phase by an edge mask on even edge flows. Odd local matchgate charts
give an affine translate of that flow space instead. Polarizing the
quadratic phase at one base occupation adjusts the wire mask and
introduces one constant phase. This is finite algebra; it asserts no
Pfaffian contraction identity or base-occupation algorithm.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core
open SymPlGH.Bridge
open SymPlGH.Core.Gaussian

/-- The occupied Boolean wire bits, interpreted in the binary field. -/
def ordinaryOccupationBits {e : ℕ}
    (assignment : Fin e → Fin 2) : Fin e → ZMod 2 :=
  fun edge => if assignment edge = 1 then 1 else 0

/-- Occupied ports are exactly the nonzero terms in the row parity
sum, including repeated ports. -/
theorem rowParitySum_ordinaryOccupationBits {e : ℕ}
    (row : Row e) (assignment : Fin e → Fin 2) :
    rowParitySum row (ordinaryOccupationBits assignment) =
      ((occupiedBooleanPorts
        (fun port : Fin row.ports.length =>
          assignment (row.ports.get port))).card : ZMod 2) := by
  simp [rowParitySum, ordinaryOccupationBits,
    occupiedBooleanPorts]

/-- Any nonzero bordered-chart coefficient has the chart's declared
fermion-number parity. -/
theorem ordinaryChart_nonzero_parity
    {P : Presentation 2} {s : Statement.Signature P.K 2}
    (chart : OrdinaryBorderedMatchgateChart P s)
    (assignment : Fin s.arity → Fin 2)
    (hnonzero : s.table assignment ≠ 0) :
    ((occupiedBooleanPorts assignment).card : ZMod 2) =
      (chart.auxiliaryCount : ZMod 2) := by
  have hmod :
      ((occupiedBooleanPorts assignment).card +
        chart.auxiliaryCount) % 2 = 0 := by
    by_contra hzero
    have hone :
        ((occupiedBooleanPorts assignment).card +
          chart.auxiliaryCount) % 2 = 1 := by omega
    exact hnonzero
      (chart.table_zero_of_wrong_parity assignment hone)
  have hzero :
      (((occupiedBooleanPorts assignment).card +
        chart.auxiliaryCount : ℕ) : ZMod 2) = 0 :=
    ZMod.natCast_eq_zero_iff_even.mpr
      (Nat.even_iff.mpr hmod)
  rw [Nat.cast_add] at hzero
  have hself :
      (chart.auxiliaryCount : ZMod 2) +
        chart.auxiliaryCount = 0 :=
    CharTwo.add_self_eq_zero _
  calc
    ((occupiedBooleanPorts assignment).card : ZMod 2) =
        ((occupiedBooleanPorts assignment).card : ZMod 2) +
          ((chart.auxiliaryCount : ZMod 2) +
            chart.auxiliaryCount) := by rw [hself, add_zero]
    _ = (chart.auxiliaryCount : ZMod 2) := by
          rw [← add_assoc, hzero, zero_add]

/-- The local chart parity is a row equation on the public edge
occupation bits. -/
theorem ordinaryChart_rowParity
    {P : Presentation 2} {s : Statement.Signature P.K 2}
    {e : ℕ} (chart : OrdinaryBorderedMatchgateChart P s)
    (row : Row e)
    (harity : row.ports.length = s.arity)
    (assignment : Fin e → Fin 2)
    (hnonzero : s.table (fun port =>
      assignment (row.ports.get
        ⟨port.val, by simp [harity]⟩)) ≠ 0) :
    rowParitySum row (ordinaryOccupationBits assignment) =
      (chart.auxiliaryCount : ZMod 2) := by
  have h := ordinaryChart_nonzero_parity chart
    (fun port => assignment (row.ports.get
      ⟨port.val, by simp [harity]⟩)) hnonzero
  rw [rowParitySum_ordinaryOccupationBits]
  let transport : Fin row.ports.length ≃ Fin s.arity :=
    (Fin.castOrderIso harity).toEquiv
  have hcard :
      (occupiedBooleanPorts
        (fun port : Fin row.ports.length =>
          assignment (row.ports.get port))).card =
      (occupiedBooleanPorts
        (fun port : Fin s.arity =>
          assignment (row.ports.get
            ⟨port.val, by simp [harity]⟩))).card := by
    apply Finset.card_equiv transport
    intro port
    simp [occupiedBooleanPorts, transport]
  rw [hcard]
  exact h

/-- On either shore of a whole palette, a nonzero row weight forces
the parity specified by that row's supplied chart. -/
theorem ordinaryPaletteRow_nonzero_parity
    {P : Presentation 2}
    (side : List (Statement.Signature P.K 2))
    (charts : ∀ i : Fin side.length,
      OrdinaryBorderedMatchgateChart P (side.get i))
    {e : ℕ} (row : Row e) (hvalid : row.Valid side)
    (assignment : Fin e → Fin 2)
    (hnonzero : rowValue side assignment row ≠ 0) :
    ∃ i : Fin side.length,
      i.val = row.label ∧
      rowParitySum row (ordinaryOccupationBits assignment) =
        ((charts i).auxiliaryCount : ZMod 2) := by
  obtain ⟨hlabel, harity⟩ := hvalid
  let i : Fin side.length := ⟨row.label, hlabel⟩
  refine ⟨i, rfl, ?_⟩
  apply ordinaryChart_rowParity (charts i) row harity assignment
  simpa [rowValue, i, hlabel, harity] using hnonzero

/-- Every local factor of a public assignment is nonzero. This is
the support condition relevant to the signed Pfaffian expansion. -/
def OrdinaryChartSupported
    {P : Presentation 2} (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) : Prop :=
  (∀ row ∈ code.left,
    rowValue P.palette.left assignment row ≠ 0) ∧
  (∀ row ∈ code.right,
    rowValue P.palette.right assignment row ≠ 0)

/-- Correct an even-flow phase mask by the polar coefficient at a
chosen base occupation. -/
def ordinaryAffineMask (code : RawCode)
    (base mask : Fin code.edgeCount → ZMod 2) :
    Fin code.edgeCount → ZMod 2 :=
  mask + koszulPolarCoefficient code base

/-- The residual phase after moving from the even-flow space to its
affine translate. -/
def ordinaryAffinePhase (code : RawCode)
    (base mask : Fin code.edgeCount → ZMod 2) : ZMod 2 :=
  koszulBinaryPhase code base +
    edgeMaskPhase (ordinaryAffineMask code base mask) base

private theorem edgeMaskPhase_add_mask {e : ℕ}
    (first second bits : Fin e → ZMod 2) :
    edgeMaskPhase (first + second) bits =
      edgeMaskPhase first bits + edgeMaskPhase second bits := by
  simp [edgeMaskPhase, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]

private theorem edgeMaskPhase_add_bits {e : ℕ}
    (mask first second : Fin e → ZMod 2) :
    edgeMaskPhase mask (first + second) =
      edgeMaskPhase mask first + edgeMaskPhase mask second := by
  simp [edgeMaskPhase, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

private theorem two_add_cancel (first second : ZMod 2) :
    first + (first + second) = second := by
  have h : first + first = 0 := CharTwo.add_self_eq_zero first
  rw [← add_assoc, h, zero_add]

/-- An exact phase mask on even flows becomes an affine phase mask on
every assignment with the same vertex parities as `base`. No
planarity is needed here; it enters through the supplied even-flow
mask, which the face solver constructs for plane codes. -/
theorem ordinaryAffineMask_phase
    (code : RawCode)
    (base mask assignment : Fin code.edgeCount → ZMod 2)
    (hmask : ∀ bits ∈ evenEdgeFlows code,
      koszulBinaryPhase code bits =
        edgeMaskPhase mask bits)
    (hcoset : assignment + base ∈ evenEdgeFlows code) :
    koszulBinaryPhase code assignment =
      ordinaryAffinePhase code base mask +
        edgeMaskPhase
          (ordinaryAffineMask code base mask) assignment := by
  let fluctuation := assignment + base
  have hfluctuation : fluctuation ∈ evenEdgeFlows code := hcoset
  have hreconstruct : base + fluctuation = assignment := by
    funext edge
    change base edge + (assignment edge + base edge) = assignment edge
    rw [add_comm (assignment edge) (base edge)]
    exact two_add_cancel (base edge) (assignment edge)
  have hpolar :
      koszulPolar code base fluctuation =
        edgeMaskPhase
          (koszulPolarCoefficient code base) fluctuation := by
    rw [koszulPolar_eq_sum_coefficient]
    unfold edgeMaskPhase
    apply Finset.sum_congr rfl
    intro edge _
    rw [mul_comm]
  calc
    koszulBinaryPhase code assignment =
        koszulBinaryPhase code (base + fluctuation) := by
          rw [hreconstruct]
    _ = koszulBinaryPhase code base +
          koszulBinaryPhase code fluctuation +
          koszulPolar code base fluctuation :=
        koszulBinaryPhase_add code base fluctuation
    _ = koszulBinaryPhase code base +
          edgeMaskPhase mask fluctuation +
          edgeMaskPhase
            (koszulPolarCoefficient code base) fluctuation := by
          rw [hmask fluctuation hfluctuation, hpolar]
    _ = koszulBinaryPhase code base +
          edgeMaskPhase
            (ordinaryAffineMask code base mask) fluctuation := by
          rw [ordinaryAffineMask, edgeMaskPhase_add_mask]
          abel
    _ = ordinaryAffinePhase code base mask +
          edgeMaskPhase
            (ordinaryAffineMask code base mask) assignment := by
          rw [ordinaryAffinePhase]
          rw [show fluctuation = assignment + base from rfl,
            edgeMaskPhase_add_bits]
          abel

end SymPlGH.Bridge.Gaussian

module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualOnePinDisequality
public import SymPlGH.Bridge.Palette.PaletteLastFirstJoinValue
public import SymPlGH.Bridge.Palette.PaletteBlockRotation

/-!
# Two-port pure tensor and the planar paired-bit flip block

The two-port all-ones tensor can be joined to two distinct named
left ternary parity gates. After the first join a physical boundary
rotation exposes the remaining right port to the second gate.
The resulting four-port left boundary is the two disjoint binary
disequalities in its literal outer-face order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

variable {K : Type} [Field K] {palette : Palette K 2}


theorem twoPin_sourceWord :
    (Fin.snoc (fun _ : Fin 1 => false) false) =
      (fun _ : Fin 2 => false) := by
  funext i
  fin_cases i <;> rfl

theorem eqcThree_sourceWord :
    (Fin.cons true (fun _ : Fin 2 => true)) =
      (fun _ : Fin 3 => true) := by
  funext i
  fin_cases i <;> rfl

theorem twoPin_rotateWord :
    rotateBoundaryWordN 2
      (Fin.append (fun _ : Fin 1 => false)
        (fun _ : Fin 2 => true)) =
      Fin.snoc (fun _ : Fin 2 => true) false := by
  funext i
  fin_cases i <;> rfl

theorem fourLeft_outputWord :
    Fin.append (fun _ : Fin 2 => true)
      (fun _ : Fin 2 => true) =
        (fun _ : Fin 4 => true) := by
  funext i
  fin_cases i <;> rfl

/-- First join of the right two-port pure tensor with one actual
left ternary parity corolla. -/
def caiFuActualTwoPinFirstJoin
    (source : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (gate : CaiFuEvenParityGateResource palette 2) :
    PaletteFormalBoundary palette
      (Fin.append (fun _ : Fin 1 => false)
        (fun _ : Fin 2 => true)) :=
  lastFirstJoin (by decide) palette
    (fun _ : Fin 1 => false) (fun _ : Fin 2 => true)
    (source.relabelColour twoPin_sourceWord.symm)
    (gate.boundary.relabelColour eqcThree_sourceWord.symm)

/-- Readout of the first physical join at its remaining right port
and the first two exposed left ports. -/
theorem caiFuActualTwoPinFirstJoin_value
    (source : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (gate : CaiFuEvenParityGateResource palette 2)
    (v x y : Fin 2) :
    (caiFuActualTwoPinFirstJoin source gate).sourceValue ![v,x,y] =
      ∑ u : Fin 2, source.sourceValue ![v,u] *
        gate.boundary.sourceValue ![u,x,y] := by
  unfold caiFuActualTwoPinFirstJoin
  have hsplit : ![v,x,y] = Fin.append ![v] ![x,y] := by
    funext i
    fin_cases i <;> rfl
  rw [hsplit, lastFirstJoin_value]
  simp only [PaletteFormalBoundary.sourceValue_relabelColour]
  apply Finset.sum_congr rfl
  intro u _
  have hsnoc : Fin.snoc ![v] u = ![v,u] := by
    funext i
    fin_cases i <;> rfl
  have hcons : Fin.cons u ![x,y] = ![u,x,y] := by
    funext i
    fin_cases i <;> rfl
  rw [hsnoc, hcons]

/-- Rotate the first planar join so that its one remaining right
port is last, then close it against a second named parity corolla. -/
def caiFuActualTwoPinDoubleDisequality
    (source : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (gate : CaiFuEvenParityGateResource palette 2) :
    PaletteFormalBoundary palette (fun _ : Fin 4 => true) :=
  let first := (caiFuActualTwoPinFirstJoin source gate).rotateN 2
  let turned := first.relabelColour twoPin_rotateWord
  (lastFirstJoin (by decide) palette
    (fun _ : Fin 2 => true) (fun _ : Fin 2 => true)
    turned (gate.boundary.relabelColour eqcThree_sourceWord.symm)).relabelColour
      fourLeft_outputWord

/-- Exact two-join value, with both copies of the named ternary gate
and the original two-port source value visible. -/
theorem caiFuActualTwoPinDoubleDisequality_value
    (source : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (gate : CaiFuEvenParityGateResource palette 2)
    (x y z w : Fin 2) :
    (caiFuActualTwoPinDoubleDisequality source gate).sourceValue
      ![x,y,z,w] =
    ∑ v : Fin 2, ∑ u : Fin 2,
      source.sourceValue ![v,u] *
        gate.boundary.sourceValue ![u,x,y] *
        gate.boundary.sourceValue ![v,z,w] := by
  let first := caiFuActualTwoPinFirstJoin source gate
  let turned := (first.rotateN 2).relabelColour twoPin_rotateWord
  have hsplit : ![x,y,z,w] = Fin.append ![x,y] ![z,w] := by
    funext i
    fin_cases i <;> rfl
  unfold caiFuActualTwoPinDoubleDisequality
  rw [PaletteFormalBoundary.sourceValue_relabelColour]
  rw [hsplit, lastFirstJoin_value]
  simp only [PaletteFormalBoundary.sourceValue_relabelColour]
  have hrot (v : Fin 2) :
      SymPlGH.Diagram.OrderedGadget.rotateAssignmentN 2
        (Fin.snoc ![x,y] v) = ![v,x,y] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [PaletteFormalBoundary.sourceValue_rotateN, hrot]
  simp_rw [caiFuActualTwoPinFirstJoin_value, Finset.sum_mul]
  have hcons (v : Fin 2) : Fin.cons v ![z,w] = ![v,z,w] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [hcons]

/-- Numeric table of the supplied named left `EQᶜ₃` corolla in its
literal port order. -/
theorem caiFuEqcThree_boundary_table
    (gate : CaiFuEvenParityGateResource palette 2)
    (u x y : Fin 2) :
    gate.boundary.sourceValue ![u,x,y] =
      if (u.val + x.val + y.val) % 2 = 0 then 1 else 0 := by
  have hword :
      Fin.append ![u] (![y,x] ∘ Fin.revPerm) = ![u,x,y] := by
    funext i
    fin_cases i <;> rfl
  rw [← hword, gate.boundary_table]
  fin_cases u <;> fin_cases x <;> fin_cases y <;>
    simp [booleanHammingWeight, Fin.sum_univ_succ]

/-- With a two-port all-ones pure tensor, the physical four-port
block is two ordered disjoint binary disequalities, scaled by the
unchanged source coefficient. -/
theorem caiFuActualTwoPinDoubleDisequality_table
    (source : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (gate : CaiFuEvenParityGateResource palette 2)
    (scalar : K)
    (hvalue : source.sourceValue (fun _ => 1) = scalar)
    (honly : ∀ bits, source.sourceValue bits ≠ 0 →
      bits = fun _ => 1)
    (x y z w : Fin 2) :
    (caiFuActualTwoPinDoubleDisequality source gate).sourceValue
      ![x,y,z,w] =
      scalar * (if x ≠ y then 1 else 0) *
        (if z ≠ w then 1 else 0) := by
  have hsource (v u : Fin 2) :
      source.sourceValue ![v,u] =
        if v = 1 ∧ u = 1 then scalar else 0 := by
    by_cases hv : v = 1
    · by_cases hu : u = 1
      · subst v
        subst u
        have hword : ![(1 : Fin 2), 1] =
            (fun _ : Fin 2 => (1 : Fin 2)) := by
          funext i
          fin_cases i <;> rfl
        simp [hword, hvalue]
      · have hzero : source.sourceValue ![v,u] = 0 := by
          by_contra hn
          have h := honly _ hn
          have h1 := congrFun h (1 : Fin 2)
          exact hu (by simpa using h1)
        simpa [hv, hu] using hzero
    · have hzero : source.sourceValue ![v,u] = 0 := by
        by_contra hn
        have h := honly _ hn
        have h0 := congrFun h (0 : Fin 2)
        exact hv (by simpa using h0)
      simp [hv, hzero]
  rw [caiFuActualTwoPinDoubleDisequality_value]
  simp_rw [hsource, caiFuEqcThree_boundary_table]
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;>
    simp [Fin.sum_univ_two]

end SymPlGH.Bridge

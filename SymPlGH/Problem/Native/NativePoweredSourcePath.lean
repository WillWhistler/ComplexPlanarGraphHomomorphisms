module

public import SymPlGH.Problem.Native.NativeMarkedSourcePacket
public import SymPlGH.Problem.Native.NativePoweredSourceCrossing
public import SymPlGH.Problem.Native.NativePoweredFRTCubicalPassages

/-!
# The fixed marked source menu of a Hadamard datum

The source labels are the coprime powers in the prescribed period.
Each source crossing is the literal four-cycle at that power, in
right-left input order and left-right output order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ}

local notation "L" => (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "V" => (Function.Embedding.mk Sum.inr Sum.inr_injective : Fin q ↪ Fin q ⊕ Fin q)

/-- The residues modulo `period` that are coprime to `phasePeriod`. -/
abbrev NativeSourceUnit (period phasePeriod : ℕ) := {a : Fin period // a.val.Coprime phasePeriod}

/-- The unit at exponent one, with its original finite label. -/
def nativeSourceOne (large : 1 < period) : NativeSourceUnit period phasePeriod :=
  ⟨⟨1,large⟩,Nat.coprime_one_left _⟩

theorem zero_pair : Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent) = 0 := by
  funext i
  fin_cases i <;> rfl

/-- The source crossing of a unit power with its original four-cycle
and exact colour-count factor. -/
def placedNativeSourceUnit
    (control : CheckerboardEncoderControl R false L embed)
    (positive : 0 < q) (phasePositive : 0 < phasePeriod)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (torsion : ∀ i j, P.block i j ^ period = 1)
    (phaseTorsion : ∀ i j, P.block i j ^ phasePeriod = 1)
    (hadamard : (Matrix.of fun i j => embed (P.block i j)).IsHadamard)
    (a : NativeSourceUnit period phasePeriod) : PlacedCheckerboardSource R false true L V embed := by
  let T := Matrix.of fun i j => embed (P.block i j)
  let H := leftPowerSourceMatrix embed a.val.val
  have Hread : H = Matrix.of fun i j => T i j ^ a.val.val := by
    ext i j
    exact map_pow embed (P.block i j) a.val.val
  have phases (i j : Fin q) : T i j ^ phasePeriod = 1 := by
    change embed (P.block i j) ^ phasePeriod = 1
    rw [← map_pow, phaseTorsion, map_one]
  have hH : H.IsHadamard := by
    rw [Hread]
    exact hadamard_entrywisePower_of_coprime T hadamard positive phasePeriod a.val.val phasePositive a.property phases
  let I := placedPoweredSourceCrossing a.val leftDivides rightDivides control.mirror
  let s : P.field.Kˣ := Units.mk0 (q : P.field.K) (by
    let _ : CharZero P.field.K := P.field.charZero
    exact Nat.cast_ne_zero.mpr positive.ne')
  have entry (i j : Fin q) : star (embed (P.block i j)) * embed (P.block i j) = 1 :=
    Unitary.star_mul_self_of_mem (hadamard.apply_mem i j)
  refine ⟨H,hH,I.castWordsAndCurrents rfl rfl zero_pair zero_pair,s,?_⟩
  rw [table_castWordsAndCurrents]
  exact table_map_placedPoweredSourceCrossing embed a.val positive leftDivides rightDivides control.mirror
    control.edge control.left control.right torsion entry

end SymPlGH.TwoSorted.FieldReaderCycle

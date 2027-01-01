module

public import SymPlGH.Problem.Initial.InitialLeftJoinedChoice
public import SymPlGH.Problem.Native.NativeLeftMirrorSourceSign

/-!
# The signed labels of the first mirrored return

The transposed right carry starts at mirror minus one. Its
opposite unit is the global source one. The signed arm count
of the original left centre fixes the complementary charge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.TwoSorted FieldReaderCycle RightCarryLabel

variable {period phasePeriod : ℕ}
  (wide : 1 < period) (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)

/-- Read original source one in the mirrored convention. -/
def leftMirrorBase : NativeSourceUnit period phasePeriod :=
  (nativeSourceOne wide).negate divides

/-- The old degree-one tail determines its complementary carry. -/
def leftMirrorReturn : RightCarryLabel period phasePeriod :=
  (endsAt divides twoPower (leftMirrorBase wide divides) 1).mate

/-- The first mirrored return starts at the mirror base. -/
@[simp] theorem leftMirrorReturn_start :
    (leftMirrorReturn wide divides twoPower).start = leftMirrorBase wide divides := rfl

/-- The negated start of the left mirror return is the native source-one label. -/
@[simp] theorem leftMirrorReturn_globalStart :
    (leftMirrorReturn wide divides twoPower).start.negate divides = nativeSourceOne wide :=
  NativeSourceUnit.negate_negate divides (nativeSourceOne wide)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

end SymPlGH.Record

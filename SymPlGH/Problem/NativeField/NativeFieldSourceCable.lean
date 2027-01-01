module

public import SymPlGH.Problem.Native.NativeCurrentTransportInterface
public import SymPlGH.Problem.Native.NativeMixedSourceProbe
public import SymPlGH.Problem.NativeField.NativeFieldAmbientRange

/-!
# The mixed field cable from the two original source crossings

Each left rail uses its own source crossing. The second is bent
on the original one-colour chart, and the two idle left wires
retain their marked field coefficients.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}

local notation "LC" => leftFieldHostColours q
local notation "RC" => (Function.Embedding.mk Sum.inr Sum.inr_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "host" => neutralChannelWord false
local notation "H" => physicalPinChart (physicalChannelNumbering LC)
local notation "K" => physicalPinChart (singleHostNumbering RC)
local notation "Source" => PlacedCheckerboardSource R false true LC RC embed

/-- The two original placed source powers give the mixed right
probe on the uncompressed matrix host. -/
theorem exists_placedFieldSourceCable (left : CheckerboardEncoderControl R false LC embed)
    (A B : Source) :
    let U := mixedProbePassage (checkerboardSourceCrossing A.matrix) (checkerboardSourceCrossing B.matrix)
    let s := left.wireScale ^ 2 * A.scale * B.scale
    ∃ T : MarkedRectangularOperator R (Fin.append rightControl host) (Fin.append host rightControl) 0 0,
      T.table.map embed = embed (s : P.field.K) •
        (orderedProductChart H K * U * (orderedProductChart K H)ᴴ) := by
  have selfDual : reverseDualProbeChart K = K := by
    ext pins i
    have same : pins ∘ Fin.rev = pins := funext fun k => congrArg pins (Subsingleton.elim _ _)
    simp only [reverseDualProbeChart,Matrix.of_apply,same,physicalPinChart]
    split_ifs <;> simp only [star_zero,star_one]
  have reversed : rightControl ∘ Fin.rev = rightControl := rfl
  obtain ⟨dual,readDual⟩ := exists_dualProbe_of_selfDualChart LC K reversed selfDual
    (checkerboardSourceCrossing B.matrix) B.placed embed B.scale B.read
  obtain ⟨wireOut,wireIn⟩ := singleHostIdentity_bothReads LC left.complete left.wire left.wireScale left.readWire
  simpa only [Units.val_pow_eq_pow_val,Units.val_mul] using
    exists_placedMixedProbe LC K left.complete (physicalPinChart_isometry _) _ _ left.wire
      A.placed dual embed left.wireScale A.scale B.scale wireOut wireIn A.read readDual

end SymPlGH.TwoSorted.FieldReaderCycle

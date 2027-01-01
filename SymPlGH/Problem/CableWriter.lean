module

public import SymPlGH.Problem.CableCode
public import SymPlGH.Problem.HolantNetworkWriter
public import PlanarHom.BinaryMultiplicationMachine
public import PlanarHom.BinaryAdditionMachine
public import PlanarHom.ListMutationMachines
public import PlanarHom.ListFlattenMachines
public import PlanarHom.UnaryPolynomialMachines

/-!
# The writer of the gate network of the cable of a code

The gate network of the cable of a code is printed from the numeric form of
the code: the base vertex count is `w` times the edge count, every port `x`
of a left row becomes the strands `x * w, …, x * w + w - 1` and every port of
a right row the same strands in decreasing order (`cableNetwork`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Cable

open PlanarHom PlanarHom.Complexity PlanarHom.FixedGadgetNetwork
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH SymPlGH.Statement SymPlGH.Complexity.Structured SymPlGH.HolantNetwork
open scoped Classical

/-- The strands of the port `x`, from the side `rev`. -/
def numericStrands (w : ℕ) (rev : Bool) (x : ℕ) : List ℕ :=
  (List.finRange w).map fun t => x * w + (strand rev t).val

/-- The cable of a numeric row. -/
def numericCableRow (w : ℕ) (rev : Bool) (shift : ℕ) (r : NumericRow) : NumericRow :=
  (shift + r.1, r.2.flatMap (numericStrands w rev))

abbrev NC_cableWriter := numericCodeBitEncoding

/-- The map `x ↦ x * w + c` is computable in polynomial time. -/
theorem fp_affine (w c : ℕ) : FP BitEncoding.nat BitEncoding.nat (fun x => x * w + c) :=
  (((fp_id BitEncoding.nat).pair (fp_const _ BitEncoding.nat w)).comp BinaryArithmetic.fp_multiplication).pair
    (fp_const _ BitEncoding.nat c) |>.comp BinaryArithmetic.fp_addition

/-- Mapping a number to the shifted constants `x * w + c` is polynomial-time computable. -/
theorem fp_constMap (w : ℕ) (cs : List ℕ) : FP BitEncoding.nat BitEncoding.nat.list (fun x => cs.map fun c => x * w + c) := by
  induction cs with
  | nil => exact fp_const _ _ []
  | cons c cs ih =>
    exact ((fp_affine w c).pair ih).comp (ListMutationMachines.fp_cons BitEncoding.nat)

/-- Multiplication of a unary count by `w` is polynomial-time computable. -/
theorem fp_unaryMul (w : ℕ) : FP BitEncoding.unaryNat BitEncoding.unaryNat (fun n => n * w) := by
  induction w with
  | zero => exact (fp_const _ _ 0).congr (fun _ => by simp)
  | succ w ih =>
    exact ((ih.pair (fp_id _)).comp UnaryPolynomialMachines.fp_add).congr (fun n => by simp [Nat.mul_succ])

/-- The numeric strand list is polynomial-time computable. -/
theorem fp_numericStrands (w : ℕ) (rev : Bool) : FP BitEncoding.nat BitEncoding.nat.list (numericStrands w rev) :=
  (fp_constMap w ((List.finRange w).map fun t => (strand rev t).val)).congr (fun x => by
    simp [numericStrands, List.map_map, Function.comp_def])

/-- Cabling a numeric row is polynomial-time computable. -/
theorem fp_numericCableRow (w : ℕ) (rev : Bool) (shift : ℕ) :
    FP gateEncoding gateEncoding (numericCableRow w rev shift) := by
  have label : FP gateEncoding BitEncoding.nat (fun r : NumericRow => shift + r.1) :=
    ((fp_const _ BitEncoding.nat shift).pair (fp_fst BitEncoding.nat BitEncoding.nat.list)).comp
      BinaryArithmetic.fp_addition
  have ports : FP gateEncoding BitEncoding.nat.list (fun r : NumericRow => r.2.flatMap (numericStrands w rev)) :=
    (((fp_snd BitEncoding.nat BitEncoding.nat.list).comp
      (PlanarHom.ListMapMachines.fp_map _ _ _ (fp_numericStrands w rev))).comp
      (ListFlattenMachines.fp_flatten _)).congr (fun r => by simp [List.flatMap_def])
  exact (label.pair ports).transportOutput (fun _ => rfl)

/-- Writing the side rows of a numeric code is polynomial-time computable. -/
theorem fp_sideRows (left : Bool) :
    FP (BitEncoding.ofLocal NC_cableWriter) gateEncoding.list
      (fun code : NumericCode => if left then code.2.1 else code.2.2) := by
  cases left
  · have rows : FP (BitEncoding.ofLocal NC_cableWriter) (BitEncoding.ofLocal numericRowBitEncoding).list
        (fun code : NumericCode => code.2.2) :=
      ((FP.ofLocalProgram rightRowsProgram).comp
        (PlanarHom.SourceListRecode.fp_recode (BitEncoding.ofLocal numericRowBitEncoding))).congr
        (fun code => by simp [rightRowsProgram])
    exact (rows.comp (PlanarHom.ListMapMachines.fp_map _ gateEncoding _ fp_row)).congr (fun _ => by simp)
  · have rows : FP (BitEncoding.ofLocal NC_cableWriter) (BitEncoding.ofLocal numericRowBitEncoding).list
        (fun code : NumericCode => code.2.1) :=
      ((FP.ofLocalProgram leftRowsProgram).comp
        (PlanarHom.SourceListRecode.fp_recode (BitEncoding.ofLocal numericRowBitEncoding))).congr
        (fun code => by simp [leftRowsProgram])
    exact (rows.comp (PlanarHom.ListMapMachines.fp_map _ gateEncoding _ fp_row)).congr (fun _ => by simp)

/-- The values of the cable ports are the numeric strands of the port values, concatenated. -/
theorem cablePorts_map_val {e : ℕ} (w : ℕ) (rev : Bool) (ports : List (Fin e)) :
    (cablePorts w rev ports).map Fin.val = (ports.map Fin.val).flatMap (numericStrands w rev) := by
  simp [cablePorts, numericStrands, List.map_flatMap, List.flatMap_map, List.ofFn_eq_map, cableEdge]
  rfl

end SymPlGH.Cable

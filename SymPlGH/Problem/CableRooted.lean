module

public import SymPlGH.Problem.CableCompile
public import SymPlGH.Problem.HolantRootedCompileOn

/-!
# The rooted planar compiler of a palette of drawn signatures of width `w`

The compiled network with the free root of the cable of a code
(`rootedCableGraph`) is printed from the rows of the numeric form of the code
(`rootNetOf`). It is plane and connected, and with the root pinned at a colour
`c₀` its value is the Holant value of the palette restricted to the arguments
all of whose strands lie in the block of `c₀` (`rootedCableCompileOn`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Cable

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FixedGadgetNetwork
open PlanarHom.GraphComponentCode PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.OrderedGateFamily SymPlGH.HolantNetwork SymPlGH.Statement SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact SymPlGH.Bridge PlanarCounting.Statement SymPlGH.MixedRootedClass
open scoped Classical

/-! ## The network with the free root from rows -/

/-- Adding `L` to the label of a numeric row is computable in polynomial time. -/
theorem fp_shiftLabel (L : ℕ) : FP gateEncoding gateEncoding (fun r : NumericRow => (L + r.1, r.2)) :=
  ((((fp_const _ BitEncoding.nat L).pair (fp_fst BitEncoding.nat BitEncoding.nat.list)).comp
    BinaryArithmetic.fp_addition).pair (fp_snd BitEncoding.nat BitEncoding.nat.list)).transportOutput (fun _ => rfl)

variable {w : ℕ}

/-- The numeric form of the cable code has `w` times the edge count and the numerically cabled left
    and right rows. -/
theorem cableCode_toNumeric (code : RawCode) :
    (cableCode w code).toNumeric = (code.edgeCount * w,
      (code.toNumeric.2.1.map (numericCableRow w false 0), code.toNumeric.2.2.map (numericCableRow w true 0))) := by
  simp only [cableCode, RawCode.toNumeric, List.map_map]
  congr 2
  · apply List.map_congr_left
    intro row _
    simp [numericCableRow, Row.toNumeric, cableRow, cablePorts_map_val]
  · apply List.map_congr_left
    intro row _
    simp [numericCableRow, Row.toNumeric, cableRow, cablePorts_map_val]

/-! ## Restriction to the arguments with all strands in one block -/

variable {A K C Bk : Type} [CommSemiring A] [Fintype C] {d : ℕ}

/-- A signature restricted to the arguments satisfying `P`. -/
def restrictBlockBySig (P : Fin d → Prop) (σ : Statement.Signature A d) : Statement.Signature A d :=
  ⟨σ.arity, fun x => if ∀ p, P (x p) then σ.table x else 0⟩

/-- **The palette restricted to the arguments satisfying `P`.** -/
def restrictBlockBy (pal : Palette A d) (P : Fin d → Prop) : Palette A d :=
  ⟨pal.left.map (restrictBlockBySig P), pal.right.map (restrictBlockBySig P)⟩

end SymPlGH.Cable

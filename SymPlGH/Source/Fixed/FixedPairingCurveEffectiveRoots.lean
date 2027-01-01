module

public import SymPlGH.Source.Fixed.FixedPairingCurveEffectiveReachability
public import SymPlGH.Source.Fixed.FixedPairingCurveQuotient

/-!
# Executable representatives of complete fixed-pairing curves

The least numbered flag in the bounded reached set is a canonical
numeric name for a complete curve. Connected flags have the same
reached set and hence the same name. This avoids a quotient or a
choice-based representative in later finite-table algorithms; the
bit cost of compiling the bounded closure remains separate.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram

variable {code : ShapeCode} (hwell : code.WellFormed)
    (pairing : FixedPortPairing code)

/-- The bounded reached set contains its starting flag. -/
theorem FixedPortPairing.self_mem_reachableCurveFlags
    (flag : Fin code.flag_count) :
    flag ∈ pairing.reachableCurveFlags hwell flag :=
  (pairing.mem_reachableCurveFlags_iff hwell flag flag).mpr
    (curveConnected_refl pairing flag)

/-- The least numeric flag on the same complete physical curve. -/
def FixedPortPairing.curveRoot
    (flag : Fin code.flag_count) : Fin code.flag_count :=
  Fin.find (fun candidate =>
      candidate ∈ pairing.reachableCurveFlags hwell flag)
    ⟨flag, pairing.self_mem_reachableCurveFlags hwell flag⟩

/-- The canonical root lies on the physical curve of the input flag. -/
theorem FixedPortPairing.curveRoot_connected
    (flag : Fin code.flag_count) :
    CurveConnected pairing flag (pairing.curveRoot hwell flag) :=
  (pairing.mem_reachableCurveFlags_iff hwell flag _).mp
    (Fin.find_spec
      (show ∃ candidate : Fin code.flag_count,
          candidate ∈ pairing.reachableCurveFlags hwell flag from
        ⟨flag, pairing.self_mem_reachableCurveFlags hwell flag⟩))

/-- Two connected flags have exactly the same executable reached
set, including boundary-to-boundary strands and repeated visits. -/
theorem FixedPortPairing.reachableCurveFlags_eq_of_connected
    {first last : Fin code.flag_count}
    (hconnected : CurveConnected pairing first last) :
    pairing.reachableCurveFlags hwell first =
      pairing.reachableCurveFlags hwell last := by
  ext target
  rw [pairing.mem_reachableCurveFlags_iff hwell,
    pairing.mem_reachableCurveFlags_iff hwell]
  exact curveConnected_iff_of_connected hwell pairing hconnected

/-- The numeric root is constant along a complete physical curve. -/
theorem FixedPortPairing.curveRoot_eq_of_connected
    {first last : Fin code.flag_count}
    (hconnected : CurveConnected pairing first last) :
    pairing.curveRoot hwell first =
      pairing.curveRoot hwell last := by
  simp only [FixedPortPairing.curveRoot,
    pairing.reachableCurveFlags_eq_of_connected hwell hconnected]

/-- The root table is idempotent. -/
theorem FixedPortPairing.curveRoot_idempotent
    (flag : Fin code.flag_count) :
    pairing.curveRoot hwell
        (pairing.curveRoot hwell flag) =
      pairing.curveRoot hwell flag :=
  (pairing.curveRoot_eq_of_connected hwell
    (pairing.curveRoot_connected hwell flag)).symm

/-- The finite, executable index type of least numbered curve flags. -/
def FixedPairingCurveRoot
    {code : ShapeCode} (hwell : code.WellFormed)
    (pairing : FixedPortPairing code) :=
  {flag : Fin code.flag_count //
    pairing.curveRoot hwell flag = flag}

/-- Enumerate root flags by filtering the finite numeric flag table. -/
instance fixedPairingCurveRootFintype
    {code : ShapeCode} (hwell : code.WellFormed)
    (pairing : FixedPortPairing code) :
    Fintype (FixedPairingCurveRoot hwell pairing) :=
  Fintype.subtype
    (Finset.univ.filter fun flag : Fin code.flag_count =>
      pairing.curveRoot hwell flag = flag)
    (by intro flag; simp)

/-- The proof-side quotient of complete curves has exactly the same
elements as the executable root-flag table. -/
noncomputable def FixedPortPairing.curveComponentRootEquiv :
    FixedPairingCurveComponent hwell pairing ≃
      FixedPairingCurveRoot hwell pairing where
  toFun := Quotient.lift
    (fun flag =>
      ⟨pairing.curveRoot hwell flag,
        pairing.curveRoot_idempotent hwell flag⟩)
    (by
      intro first last hconnected
      apply Subtype.ext
      exact pairing.curveRoot_eq_of_connected hwell hconnected)
  invFun := fun root =>
    Quotient.mk (curveComponentSetoid hwell pairing) root.val
  left_inv := by
    intro component
    induction component using Quotient.inductionOn with
    | _ flag =>
        apply Quotient.sound
        exact curveConnected_symm hwell pairing
          (pairing.curveRoot_connected hwell flag)
  right_inv := by
    intro root
    apply Subtype.ext
    exact root.property

/-- The component root equivalence sends a class to the curve root of a representative. -/
@[simp] theorem FixedPortPairing.curveComponentRootEquiv_mk
    (flag : Fin code.flag_count) :
    pairing.curveComponentRootEquiv hwell
        (Quotient.mk (curveComponentSetoid hwell pairing) flag) =
      (⟨pairing.curveRoot hwell flag,
        pairing.curveRoot_idempotent hwell flag⟩ :
          FixedPairingCurveRoot hwell pairing) := rfl

end SymPlGH.Source

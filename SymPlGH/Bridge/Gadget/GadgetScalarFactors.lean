module

public import SymPlGH.Bridge.Gadget.GadgetFamilyLookup
public import SymPlGH.Bridge.FixedFiniteProductSize

/-!
# The finite correction-factor vocabulary

Every scalar accumulated during repeated substitution is the inverse
of one scalar stored in the fixed gadget table. The elimination result
records those factors in physical substitution order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

namespace FixedPaletteSubstitution

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))
variable (family : FixedPaletteSubstitution P newLeft newRight)

/-- The finite set of exact correction factors available to the fixed
gadget family. Base-palette table entries contribute no factor. -/
noncomputable def inverseScalarWeights : Finset P.K := by
  classical
  exact ((tableData P newLeft newRight family).filterMap
    (fun data => data.map (fun pair => pair.2⁻¹))).toFinset

/-- The inverse scalar selected for a foreign host vertex belongs to
the finite correction vocabulary. -/
theorem replacement_inverseScalar_mem
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    (host.replacement P newLeft newRight
      family removed hforeign).scalar⁻¹ ∈
        family.inverseScalarWeights P newLeft newRight := by
  classical
  let gadget := host.replacement P newLeft newRight
    family removed hforeign
  let data := tableData P newLeft newRight family
  let index := (tableKeys P newLeft newRight).idxOf
    (host.code.signatureCode removed)
  have hlookup := lookupProgram_hostReplacement
    P newLeft newRight family host removed hforeign
  rw [lookupProgram_run] at hlookup
  change data[index]?.getD none =
    some (gadget.gadget, gadget.scalar) at hlookup
  have hentry : some (gadget.gadget, gadget.scalar) ∈ data := by
    cases hopt : data[index]? with
    | none => simp [hopt] at hlookup
    | some value =>
        have hvalue : value =
            some (gadget.gadget, gadget.scalar) := by
          simpa [hopt] using hlookup
        subst value
        exact List.mem_of_getElem? hopt
  have hfactor : gadget.scalar⁻¹ ∈ data.filterMap
      (fun entry => entry.map (fun pair => pair.2⁻¹)) := by
    exact List.mem_filterMap.mpr
      ⟨some (gadget.gadget, gadget.scalar), hentry, by simp⟩
  simpa only [inverseScalarWeights, List.mem_toFinset] using hfactor

end FixedPaletteSubstitution

end SymPlGH.Bridge

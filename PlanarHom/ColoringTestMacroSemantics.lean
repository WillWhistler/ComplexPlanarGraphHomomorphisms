/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringTestMacroSemantics.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringTestMacroTyped
public import PlanarHom.ColoringConnectedMacroSemantics
public import PlanarHom.ColoringIncidenceTransport

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open Classical
namespace PlanarHom.ColoringTestMacroSemantics
open MultiGraph ThreeColorPaletteCounting ColoringPaletteNetwork
open ParsimoniousNorOneInThree ParsimoniousBlockTemplate ColoringTemplateBoundaryStates
open PalettedColoringPatches
open ColoringTestMacroTyped

def sourceEquiv : Solutions occurrence ≃ SourceSolutions termination where
  toFun a := ⟨a.val,by
    have h := (ColoringTestMacroCore.source_spec a.val).mp a.property
    change Satisfies ([(0,1,2)] : Formula (Fin 3)) a.val
    intro u hw
    have he : u = (0,1,2) := List.mem_singleton.mp hw
    subst u
    exact h⟩
  invFun a := ⟨a.val,by
    apply (ColoringTestMacroCore.source_spec a.val).mpr
    have hs : Satisfies ([(0,1,2)] : Formula (Fin 3)) a.val := by
      simpa only [termination] using a.property
    exact hs (0,1,2) (by simp)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def accepted := Allowed termination 3 (by decide) (by decide)
def bitsEquiv : Solutions occurrence ≃ {b : Fin 3 → Bool // accepted b} :=
  sourceEquiv.trans (boundaryEquiv termination 3 (by decide) (by decide))

theorem bits_port (b : {b : Fin 3 → Bool // accepted b}) (p : Fin 3) :
    (bitsEquiv.symm b).val (portVariable p)=b.val p := by
  exact boundaryEquiv_symm_port termination 3 (by decide) (by decide) b p

def typedEquiv : Coloring graph ≃ State (Fin 3) accepted :=
  ColoringConnectedMacroSemantics.equiv occurrence left right shape source
    ColoringTestMacroCore.cover ColoringTestMacroCore.coherent (component left right 0) accepted bitsEquiv

theorem typed_inverse_port (s : State (Fin 3) accepted) (p : Fin 3) (k : Fin 3) :
    (typedEquiv.symm s).val (boundary p k)=portColor s (p,k) := by
  fin_cases k
  · exact ColoringConnectedMacroSemantics.inverse_primary occurrence left right shape source
      ColoringTestMacroCore.cover ColoringTestMacroCore.coherent (component left right 0) accepted bitsEquiv
      portVariable bits_port s p
  · exact ColoringConnectedMacroSemantics.inverse_gray occurrence left right shape source
      ColoringTestMacroCore.cover ColoringTestMacroCore.coherent (component left right 0) accepted bitsEquiv s p
  · exact ColoringConnectedMacroSemantics.inverse_black occurrence left right shape source
      ColoringTestMacroCore.cover ColoringTestMacroCore.coherent (component left right 0) accepted bitsEquiv s p

def numericEquiv : Coloring ColoringTestMacroCoordinates.graph ≃ State (Fin 3) accepted :=
  ColoringTestMacroTyped.numericEquiv.colorings.symm.trans typedEquiv

theorem numeric_inverse_port (s : State (Fin 3) accepted) (p : Fin 3) (k : Fin 3) :
    (numericEquiv.symm s).val (boundaryIds p k)=portColor s (p,k) := by
  change (typedEquiv.symm s).val (number.symm (boundaryIds p k))=_
  rw [←boundary_number,Equiv.symm_apply_apply]
  exact typed_inverse_port s p k

end PlanarHom.ColoringTestMacroSemantics

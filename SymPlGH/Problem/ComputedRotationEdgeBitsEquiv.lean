module

public import SymPlGH.Problem.ComputedRotationCutLift

/-!
# Edge-bit equivalence for a computed rotation map

An input edge occurrence has two paired darts. Duplicating one bit
onto both darts gives all pairing-invariant dart functions, with no
loss of loop or parallel-edge multiplicity.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Source
open PlanarHom.Complexity
open PlanarHom.PlanarityLRRealization
open PlanarHom.RadialPotts.Assembly
open scoped Classical

/-- Input edge bits are linearly equivalent to functions invariant
under the computed map's edge pairing. -/
noncomputable def computedRotationEdgeBitsEquiv
    (code : MixedCode) {bt ut : ℕ} (hvalid : code.Valid bt ut) :
    (Fin code.edges.length → ZMod 2) ≃ₗ[ZMod 2]
      (computedRotationMap code hvalid).modTwoEdgeSubmodule
        (computedRotationMap_wellFormed code hvalid) where
  toFun bits := ⟨computedRotationEdgeBits code bits, by
    intro dart
    obtain ⟨⟨edge, side⟩, rfl⟩ :=
      (dartIndexEquiv code.edges.length).surjective dart
    change computedRotationEdgeBits code bits
        ((computedRotationMap code hvalid).pairing
          (dartIndexEquiv code.edges.length (edge, side))) =
      computedRotationEdgeBits code bits
        (dartIndexEquiv code.edges.length (edge, side))
    rw [computedRotationMap_pairing_apply]
    cases side <;>
      simp [computedRotationEdgeBits,
        reversePerm]⟩
  invFun value edge :=
    value.val (dartIndexEquiv code.edges.length (edge, false))
  left_inv bits := by
    funext edge
    simp [computedRotationEdgeBits]
  right_inv value := by
    apply Subtype.ext
    funext dart
    obtain ⟨⟨edge, side⟩, rfl⟩ :=
      (dartIndexEquiv code.edges.length).surjective dart
    cases side with
    | false => simp [computedRotationEdgeBits]
    | true =>
        have h := value.property
          (dartIndexEquiv code.edges.length (edge, false))
        change value.val
            ((computedRotationMap code hvalid).pairing
              (dartIndexEquiv code.edges.length (edge, false))) =
          value.val (dartIndexEquiv code.edges.length (edge, false)) at h
        rw [computedRotationMap_pairing_apply] at h
        simpa [computedRotationEdgeBits, reversePerm] using h.symm
  map_add' first second := by
    apply Subtype.ext
    funext dart
    rfl
  map_smul' scalar bits := by
    apply Subtype.ext
    funext dart
    rfl

/-- The edge-bit equivalence sends edge bits to their dart lift. -/
@[simp] theorem computedRotationEdgeBitsEquiv_apply
    (code : MixedCode) {bt ut : ℕ} (hvalid : code.Valid bt ut)
    (bits : Fin code.edges.length → ZMod 2) :
    ((computedRotationEdgeBitsEquiv code hvalid) bits).val =
      computedRotationEdgeBits code bits := rfl

end SymPlGH.Medial

module

public import SymPlGH.Bridge.PlanePlanarEuler
public import SymPlGH.Core.F2MaskExtension

/-!
# Face equations determine the planar Koszul edge mask

For a planar unit-incidence code, the even edge flows are exactly the
cuts of its face orbits. Since the Koszul phase is additive on that
space, it is enough to choose edge-mask bits whose dot products match
the phase on the elementary boundary of each face. This is the
mathematical specification for a finite face-incidence parity solver.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Source.Permutation
open scoped Classical

variable {Face : Type*} [Fintype Face] [DecidableEq Face]

/-- The binary dot product with a fixed physical edge mask. -/
def edgeMaskPhase {e : ℕ}
    (mask bits : Fin e → ZMod 2) : ZMod 2 :=
  ∑ edge : Fin e, mask edge * bits edge

/-- The mask dot product is a linear functional on edge bits. -/
def edgeMaskPhaseLinear {e : ℕ}
    (mask : Fin e → ZMod 2) :
    (Fin e → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun := edgeMaskPhase mask
  map_add' := by
    intro first second
    simp [edgeMaskPhase, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
  map_smul' := by
    intro scalar bits
    simp [edgeMaskPhase, Pi.smul_apply, smul_eq_mul,
      mul_left_comm, Finset.mul_sum]

/-- A linear character of face cuts is determined by its value on
each single-face cut. -/
theorem edgeMaskPhase_of_unitFace_equations
    (code : RawCode)
    (source target : Fin code.edgeCount → Face)
    (hrange : LinearMap.range (endpointCutMap source target) =
      evenEdgeFlows code)
    (hadd : KoszulAdditiveOnEvenFlows code)
    (mask : Fin code.edgeCount → ZMod 2)
    (hface : ∀ face : Face,
      koszulBinaryPhase code (unitFaceCut source target face) =
        edgeMaskPhase mask (unitFaceCut source target face)) :
    ∀ bits ∈ evenEdgeFlows code,
      koszulBinaryPhase code bits = edgeMaskPhase mask bits := by
  let cut := endpointCutMap source target
  have hcut (faceBits : Face → ZMod 2) :
      cut faceBits ∈ evenEdgeFlows code := by
    rw [← hrange]
    exact ⟨faceBits, rfl⟩
  let restricted := cut.codRestrict (evenEdgeFlows code) hcut
  let phase := binaryAdditivePhaseLinear (evenEdgeFlows code)
    (fun bits => koszulBinaryPhase code bits.val) hadd
  let lhs : (Face → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    phase.comp restricted
  let rhs : (Face → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    (edgeMaskPhaseLinear mask).comp cut
  have hsingle (face : Face) :
      lhs (Pi.single face 1) = rhs (Pi.single face 1) := by
    change koszulBinaryPhase code
        (cut (Pi.single face 1)) =
      edgeMaskPhase mask (cut (Pi.single face 1))
    exact hface face
  have hequal (faceBits : Face → ZMod 2) :
      lhs faceBits = rhs faceBits := by
    have hexp : faceBits =
        ∑ face : Face,
          faceBits face • Pi.single face (1 : ZMod 2) := by
      have hterm (face : Face) :
          faceBits face • Pi.single face (1 : ZMod 2) =
            Pi.single face (faceBits face) := by
        rw [← Pi.single_smul]
        simp
      simpa only [hterm] using
        (LinearMap.sum_single_apply
          (fun _ : Face => ZMod 2) faceBits).symm
    conv_lhs => rw [hexp]
    conv_rhs => rw [hexp]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro face _
    rw [hsingle face]
  intro bits hbits
  have hin : bits ∈ LinearMap.range cut := by
    rw [hrange]
    exact hbits
  obtain ⟨faceBits, hfaceBits⟩ := hin
  rw [← hfaceBits]
  exact hequal faceBits

end SymPlGH.Bridge

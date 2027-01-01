module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductTypedHom

/-!
# Typed fixed-product encoder at a printed Smith width

The official Smith solver prints a width equal to the edge count
times the fixed number of group factors. This module reindexes the
additive physical encoder to that printed width, preserving both
injectivity and equality with the canonical numeric label word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open FiniteNetworkCyclicSmith

namespace FixedAffineProductPresentation

variable {G : Type*} [AddCommGroup G]
variable (C : FixedAffineProductPresentation G)

/-- Reindex the physical assignment encoder at the width carried by
one returned Smith coset. -/
def typedAssignmentCosetHom
    (edgeCount : ℕ) (coset : CosetWord)
    (hwidth : coset.1 = edgeCount * C.factorCount) :
    (Fin edgeCount → G) →+
      (Fin coset.1 → ZMod C.commonModulus) where
  toFun assignment coordinate :=
    C.typedAssignmentHom edgeCount assignment
      (Fin.cast hwidth coordinate)
  map_zero' := by
    funext coordinate
    simp
  map_add' := by
    intro left right
    funext coordinate
    simp

/-- The typed assignment coset homomorphism is injective. -/
theorem typedAssignmentCosetHom_injective
    (edgeCount : ℕ) (coset : CosetWord)
    (hwidth : coset.1 = edgeCount * C.factorCount) :
    Function.Injective
      (C.typedAssignmentCosetHom edgeCount coset hwidth) := by
  intro left right heq
  apply C.typedAssignmentHom_injective edgeCount
  funext coordinate
  have h := congrFun heq (Fin.cast hwidth.symm coordinate)
  change (C.typedAssignmentHom edgeCount) left
      (Fin.cast hwidth (Fin.cast hwidth.symm coordinate)) =
    (C.typedAssignmentHom edgeCount) right
      (Fin.cast hwidth (Fin.cast hwidth.symm coordinate)) at h
  have hcast : Fin.cast hwidth
      (Fin.cast hwidth.symm coordinate) = coordinate :=
    Fin.ext rfl
  rw [hcast] at h
  exact h

/-- Typed encoding at the printed width is exactly the word read by
the Smith coset membership predicate. -/
theorem typedAssignmentCosetHom_eq_encodedWord
    {d edgeCount : ℕ} (basis : Fin d ≃ G)
    (coset : CosetWord)
    (hwidth : coset.1 = edgeCount * C.factorCount)
    (assignment : Fin edgeCount → Fin d) :
    C.typedAssignmentCosetHom edgeCount coset hwidth
        (fun edge => basis (assignment edge)) =
      cosetTypedVector C.commonModulus coset.1
        (C.encodeLabelWord basis
          (List.ofFn fun edge => (assignment edge).val)) := by
  funext coordinate
  have h := congrFun
    (C.typedAssignmentHom_eq_encodedWord basis assignment)
    (Fin.cast hwidth coordinate)
  simpa [typedAssignmentCosetHom, cosetTypedVector] using h

/-- Additive change of physical group coordinates before the
fixed-product Smith encoder. -/
def typedTransportedCosetHom
    (edgeCount : ℕ) (coset : CosetWord)
    (hwidth : coset.1 = edgeCount * C.factorCount)
    (transport : G ≃+ G) :
    (Fin edgeCount → G) →+
      (Fin coset.1 → ZMod C.commonModulus) where
  toFun assignment :=
    C.typedAssignmentCosetHom edgeCount coset hwidth
      (fun edge => transport (assignment edge))
  map_zero' := by
    have hzero : (fun edge : Fin edgeCount =>
        transport ((0 : Fin edgeCount → G) edge)) = 0 := by
      funext edge
      simp
    rw [hzero]
    exact map_zero _
  map_add' := by
    intro left right
    have hsum : (fun edge : Fin edgeCount =>
        transport ((left + right) edge)) =
        (fun edge => transport (left edge)) +
          (fun edge => transport (right edge)) := by
      funext edge
      simp
    rw [hsum, map_add]

/-- If the two palette bases differ by an additive automorphism,
the transported group encoder is the official numeric word. -/
theorem typedTransportedCosetHom_eq_encodedWord
    {d edgeCount : ℕ} (basis : G ≃ Fin d)
    (affineBasis : Fin d ≃ G)
    (transport : G ≃+ G)
    (htransport : ∀ label : Fin d,
      affineBasis label = transport (basis.symm label))
    (coset : CosetWord)
    (hwidth : coset.1 = edgeCount * C.factorCount)
    (assignment : Fin edgeCount → Fin d) :
    C.typedTransportedCosetHom edgeCount coset hwidth
        transport (fun edge => basis.symm (assignment edge)) =
      cosetTypedVector C.commonModulus coset.1
        (C.encodeLabelWord affineBasis
          (List.ofFn fun edge => (assignment edge).val)) := by
  have h := C.typedAssignmentCosetHom_eq_encodedWord
    affineBasis coset hwidth assignment
  have hfunctions :
      (fun edge => affineBasis (assignment edge)) =
        (fun edge => transport (basis.symm (assignment edge))) := by
    funext edge
    exact htransport _
  rw [hfunctions] at h
  exact h

end FixedAffineProductPresentation

end SymPlGH.Bridge

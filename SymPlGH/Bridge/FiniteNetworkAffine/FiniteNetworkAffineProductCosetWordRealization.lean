module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCosetWordPairProgram
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductTypedCosetHom
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductOfficialLabels

/-!
# Canonical coset words and physical group assignments

The fixed-product encoding is canonical at the common modulus. Thus a
source-paid numeric word of the right width and canonical residues is
the exact physical encoding of a typed group assignment whenever their
typed modular vectors agree. The theorem retains the supplied additive
transport between the two group bases.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open FiniteNetworkCyclicSmith
open SymPlGH.Core

variable {G : Type*} [AddCommGroup G]

/-- A canonical flat word equals the fixed-product encoding of a
named physical assignment when its typed vector is the transported
group vector of that assignment. -/
theorem FixedAffineProductPresentation.canonicalWord_eq_encodedAssignment
    (C : FixedAffineProductPresentation G)
    {d edgeCount : ℕ}
    (basis : G ≃ Fin d) (affineBasis : Fin d ≃ G)
    (transport : G ≃+ G)
    (htransport : ∀ label : Fin d,
      affineBasis label = transport (basis.symm label))
    (coset : CosetWord)
    (hwidth : coset.1 = edgeCount * C.factorCount)
    (assignment : Fin edgeCount → G)
    (word : List ℕ)
    (hwordLength : word.length = coset.1)
    (hwordCanonical : ∀ value ∈ word,
      value < C.commonModulus)
    (hvector : cosetTypedVector C.commonModulus coset.1 word =
      C.typedTransportedCosetHom edgeCount coset hwidth
        transport assignment) :
    word = C.encodeLabelWord affineBasis
      (List.ofFn fun edge => (basis (assignment edge)).val) := by
  have hencodedLength :
      (C.encodeLabelWord affineBasis
        (List.ofFn fun edge =>
          (basis (assignment edge)).val)).length = coset.1 :=
    (C.encodeLabelWord_typed_length affineBasis
      (fun edge => basis (assignment edge))).trans hwidth.symm
  have hencodedCanonical :
      ∀ value ∈ C.encodeLabelWord affineBasis
        (List.ofFn fun edge =>
          (basis (assignment edge)).val),
        value < C.commonModulus := by
    rw [C.encodeLabelWord_typed]
    intro value hvalue
    obtain ⟨row, hrow, hentry⟩ := List.mem_flatten.mp hvalue
    obtain ⟨edge, rfl⟩ := List.mem_ofFn.mp hrow
    exact C.stateRow_canonical
      (affineBasis (basis (assignment edge))) value hentry
  have hencodedVector :=
    C.typedTransportedCosetHom_eq_encodedWord
      basis affineBasis transport htransport coset hwidth
      (fun edge => basis (assignment edge))
  have hgroup :
      (fun edge => basis.symm (basis (assignment edge))) =
        assignment := by
    funext edge
    simp
  rw [hgroup] at hencodedVector
  exact canonicalWords_eq_of_typedVector_eq
    C.commonModulus coset.1 word _ hwordLength
    hencodedLength hwordCanonical hencodedCanonical
    (hvector.trans hencodedVector)

end SymPlGH.Bridge

module

public import SymPlGH.Bridge.Presented.PresentedQuadraticSupportedCosetGauge
public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductAnnihilatorLift
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductTypedCosetHom
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCosetOffset

/-!
# Actual fixed-product support of a successful Smith coset

The common-modulus Smith lift appends every fixed-factor annihilator
row. Hence its successful affine coset lies inside the image of the
additive physical-state encoder, even when the factor orders differ.
Both the offset and every printed kernel vector have that property.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open FiniteNetworkCyclicSmith

namespace FixedAffineProductPresentation

variable {G : Type*} [AddCommGroup G]
variable (C : FixedAffineProductPresentation G)

/-- The official Smith offset and every printed homogeneous direction
are actual fixed-product group vectors. The support is the range of
the source-scale typed encoder, rather than the full common-modulus
space. -/
theorem liftedSmith_coset_in_physicalRange
    {d : ℕ} (P : Presentation d)
    (basis : Fin d ≃ G)
    (input : FixedProductQuadraticNetworkWord P)
    (hwidth : input.2.1.1 = input.1 * C.factorCount)
    (coset : CosetWord)
    (hrun :
      (fixedCyclicQuadraticSupportProgram P
        C.commonModulus C.commonPositive).run
          (C.liftQuadraticNetwork input) = some coset) :
    ∃ hcosetWidth : coset.1 = input.1 * C.factorCount,
      let support :=
        (C.typedAssignmentCosetHom input.1 coset hcosetWidth).range
      cosetTypedVector C.commonModulus coset.1 coset.2.1 ∈
        support ∧
      ∀ kernel : (cosetTypedGeneratorHom C.commonModulus coset).range,
        kernel.val ∈ support := by
  obtain ⟨hcosetWidth, hvalid, hexact⟩ :=
    fixedCyclicQuadraticSupportProgram_some_exact
      P C.commonModulus C.commonPositive
        (C.liftQuadraticNetwork input) coset hrun
  have hcosetWidth' : coset.1 =
      input.1 * C.factorCount := by
    exact hcosetWidth.trans hwidth
  let support :=
    (C.typedAssignmentCosetHom input.1 coset hcosetWidth').range
  have hcontained (word : List ℕ)
      (hcontains : CosetContains C.commonModulus coset word) :
      cosetTypedVector C.commonModulus coset.1 word ∈ support := by
    obtain ⟨assignment, hencoded, _⟩ :=
      C.liftQuadraticNetwork_solution_encoded basis input
        hwidth word ((hexact word).mp hcontains)
    refine ⟨fun vertex => basis (assignment vertex), ?_⟩
    rw [C.typedAssignmentCosetHom_eq_encodedWord basis coset
      hcosetWidth' assignment, hencoded]
  have hbase :
      cosetTypedVector C.commonModulus coset.1 coset.2.1 ∈
        support :=
    hcontained coset.2.1 hvalid.offset_mem
  refine ⟨hcosetWidth', hbase, ?_⟩
  intro kernel
  haveI : NeZero C.commonModulus :=
    ⟨Nat.ne_of_gt C.commonPositive⟩
  let offset :=
    cosetTypedVector C.commonModulus coset.1 coset.2.1
  let translated : List ℕ :=
    List.ofFn fun index : Fin coset.1 =>
      (offset index + kernel.val index).val
  have htranslatedLength : translated.length = coset.1 := by
    simp [translated]
  have htranslatedCanonical :
      ∀ value ∈ translated,
        value < C.commonModulus := by
    intro value hvalue
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hvalue
    exact ZMod.val_lt _
  obtain ⟨coefficients, hcoefficients⟩ := kernel.property
  have htranslated : CosetContains C.commonModulus coset
      translated := by
    apply (cosetContains_iff_typedAffineRange
      C.commonModulus coset hvalid translated
        htranslatedLength htranslatedCanonical).mpr
    refine ⟨coefficients, ?_⟩
    rw [cosetTypedVector_ofFn_val, hcoefficients]
    rfl
  have htranslatedSupport :=
    hcontained translated htranslated
  have htyped :
      cosetTypedVector C.commonModulus coset.1 translated =
        offset + kernel.val := by
    exact cosetTypedVector_ofFn_val
      C.commonModulus coset.1 _
  rw [htyped] at htranslatedSupport
  have hsub := support.sub_mem htranslatedSupport hbase
  convert hsub using 1
  simp [offset]

end FixedAffineProductPresentation

end SymPlGH.Bridge

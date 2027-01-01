module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDiscreteWholeDeletedMismatch

/-!
# Support mismatch from an extracted outside certificate

The source-facing bad-block extraction produces an antipodal support
pair on one side and a nonzero assignment of the other side that
matches at one port and differs at another. This alone locates a zero
of the first factor, so an anchored first factor cannot share a
two-point support envelope with the second.
-/

@[expose] public section

namespace SymPlGH.Bridge

/-- The outside assignment in a certificate is a zero of the first
factor. -/
theorem CaiFuOutsideSupportCertificate.first_zero
    {K Port : Type} [Zero K]
    (first second : (Port → Fin 2) → K)
    (hcert : CaiFuOutsideSupportCertificate first second) :
    ∃ outside : Port → Fin 2,
      first outside = 0 ∧ second outside ≠ 0 := by
  obtain ⟨alpha, antipode, outside, hantipodal,
    hsupport, hsecond, same, different, _,
    hsame, hdifferent⟩ := hcert
  refine ⟨outside, ?_, hsecond⟩
  by_contra hvalue
  rcases hsupport outside hvalue with h | h
  · rw [h] at hdifferent
    exact hdifferent rfl
  · rw [h] at hsame
    exact hantipodal same hsame

/-- An outside certificate and a genuine two-point first factor
forbid a common two-point support envelope. -/
theorem CaiFuOutsideSupportCertificate.noPair_of_anchor
    {K Port : Type} [Zero K]
    (first second : (Port → Fin 2) → K)
    (hcert : CaiFuOutsideSupportCertificate first second)
    (hanchor : CaiFuTwoPointAnchor first) :
    ¬ CaiFuPairSupport first second := by
  obtain ⟨outside, hfirstZero, hsecondValue⟩ :=
    hcert.first_zero first second
  exact caiFuPairSupport_false_of_twoPoint_outside
    first second hanchor outside hfirstZero hsecondValue


/-- Data carried by an outside-support certificate, with the two
physical witness ports available for subsequent third-port choice. -/
structure CaiFuOutsideSupportWitness
    {K Port : Type} [Zero K]
    (first second : (Port → Fin 2) → K) where
  alpha : Port → Fin 2
  antipode : Port → Fin 2
  outside : Port → Fin 2
  antipodal : ∀ port, alpha port ≠ antipode port
  first_support : ∀ bits, first bits ≠ 0 →
    bits = alpha ∨ bits = antipode
  second_value : second outside ≠ 0
  same : Port
  different : Port
  distinct : same ≠ different
  same_match : alpha same = outside same
  different_mismatch : alpha different ≠ outside different

/-- Every existential certificate exposes a concrete witness record. -/
theorem CaiFuOutsideSupportCertificate.has_witness
    {K Port : Type} [Zero K]
    (first second : (Port → Fin 2) → K)
    (hcert : CaiFuOutsideSupportCertificate first second) :
    Nonempty (CaiFuOutsideSupportWitness first second) := by
  obtain ⟨alpha, antipode, outside, hantipodal,
    hsupport, hvalue, same, different, hdistinct,
    hmatches, hdiffers⟩ := hcert
  exact ⟨⟨alpha, antipode, outside, hantipodal,
    hsupport, hvalue, same, different, hdistinct,
    hmatches, hdiffers⟩⟩

end SymPlGH.Bridge

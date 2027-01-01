module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma56PairAlgebra
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgatePairSquareResources
public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55RegularChordPhysical

/-!
# The actual signed two-copy gadget of Cai–Fu Lemma 5.6

Two copies of the ordered right four-port source are joined through
the supplied right negative sign and the named left binary equality.
The sign is mirrored to the left using that same equality gate; no
right equality or left four-port copy is needed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.GHStatement
open SymPlGH.Core.CaiFu
open SymPlGH.Reduction.Exact
open scoped BigOperators

variable {K : Type} [Field K] {palette : Palette K 2}

/-- The actual all-right four-port signed two-copy construction. -/
noncomputable def caiFuLemma56Physical
    (eqTwo : CaiFuEvenParityGateResource palette 1)
    (sign : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin 4 => false) :=
  caiFuLemma46QuaternaryPair source source
    (caiFuActualMirrorRightBinary palette sign eqTwo.boundary)
    eqTwo.boundary

/-- Every external word has exactly the ordered signed two-copy
sum, with the supplied sign scalar charged once. -/
theorem caiFuLemma56Physical_value
    (eqTwo : CaiFuEvenParityGateResource palette 1)
    (sign : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (scalar : K)
    (hsign : ∀ u v : Fin 2, sign.sourceValue ![u,v] =
      if u = v then (if u = 0 then scalar else -scalar) else 0)
    (bits : Fin 4 → Fin 2) :
    (caiFuLemma56Physical eqTwo sign source).sourceValue bits =
      scalar * caiFuLemma56SignedChild source.sourceValue bits := by
  have hcopy : ∀ u v : Fin 2, eqTwo.boundary.sourceValue ![u,v] =
      if u = v then 1 else 0 := by
    intro u v
    have h := congrFun (eqTwo.binary_cap_table palette) ![u,v]
    simpa using h
  rw [caiFuLemma56Physical, caiFuLemma46QuaternaryPair_value]
  simp_rw [caiFuActualMirrorRightBinary_value palette sign eqTwo.boundary
    (eqTwo.binary_cap_table palette), hsign, hcopy]
  simp [caiFuLemma56SignedChild, Fin.sum_univ_two]
  ring

/-- The actual signed two-copy gadget has a zero vacuum and a
nonzero occupied pair. Two ordered actual zero caps leave precisely
that pair, giving a scaled paired-one binary boundary. -/
theorem caiFuLemma56Physical_pairedOne
    (pin : CaiFuZeroPinResource palette)
    (eqTwo : CaiFuEvenParityGateResource palette 1)
    (sign : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (even : FourEvenSupport source.sourceValue)
    (vacuum : source.sourceValue ![0,0,0,0] = 1)
    (adjacentSquare : (source.sourceValue ![0,0,1,1]) ^ 2 = 1)
    (defect : caiFuFourOuterDet source.sourceValue -
      caiFuFourInnerDet source.sourceValue ≠ 0)
    (scalar : K) (scalarNonzero : scalar ≠ 0)
    (hsign : ∀ u v : Fin 2, sign.sourceValue ![u,v] =
      if u = v then (if u = 0 then scalar else -scalar) else 0) :
    ∃ (paired : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
      (pairedScale : K),
      pairedScale ≠ 0 ∧
      ∀ u v : Fin 2, paired.sourceValue ![u,v] =
        if u = 1 ∧ v = 1 then pairedScale else 0 := by
  let child := caiFuLemma56Physical eqTwo sign source
  have hchild (bits : Fin 4 → Fin 2) :
      child.sourceValue bits =
        scalar * caiFuLemma56SignedChild source.sourceValue bits :=
    caiFuLemma56Physical_value eqTwo sign source scalar hsign bits
  have hchildEven : CaiFuCoefficientEvenParity
      (caiFuActualMatchgateCoefficients child) := by
    intro support odd
    change child.sourceValue (binaryWordOfSupport support) = 0
    rw [hchild]
    have hweight : booleanHammingWeight
        (binaryWordOfSupport support) % 2 = 1 := by
      rw [caiFuHammingWeight_eq_binaryOneCount,
        binaryOneCount_wordOfSupport]
      exact Nat.odd_iff.mp odd
    rw [(caiFuLemma56SignedChild_even source.sourceValue even)
      (binaryWordOfSupport support) hweight, mul_zero]
  have hchildVac : caiFuActualMatchgateCoefficients child ∅ = 0 := by
    change child.sourceValue (binaryWordOfSupport ∅) = 0
    have hword : binaryWordOfSupport (∅ : Finset (Fin 4)) = ![0,0,0,0] := by
      funext i
      fin_cases i <;> decide
    rw [hword, hchild,
      caiFuLemma56SignedChild_vacuum source.sourceValue even vacuum,
      adjacentSquare]
    ring
  obtain ⟨i, j, hij, hpair⟩ :=
    caiFuLemma56SignedChild_exists_nonzero_pair
      source.sourceValue even vacuum adjacentSquare defect
  obtain ⟨first, second, hfirst, hsecond⟩ :=
    caiFuActualFourPairReadout_exists_schedule i j hij
  let paired := caiFuActualFourPairReadout pin child first second
  let pairedScale := scalar *
    caiFuLemma56SignedChild source.sourceValue
      (binaryWordOfSupport {i,j})
  have hscale : pairedScale ≠ 0 := mul_ne_zero scalarNonzero hpair
  have hpairValue : caiFuActualMatchgateCoefficients child {i,j} =
      pairedScale := by
    change child.sourceValue (binaryWordOfSupport {i,j}) = _
    exact hchild _
  refine ⟨paired, pairedScale, hscale, ?_⟩
  intro u v
  have htable := caiFuActualFourPairReadout_even_table
    pin child hchildEven first second u v
  change paired.sourceValue ![u,v] = _
  rw [htable, hchildVac, hfirst, hsecond, hpairValue]
  fin_cases u <;> fin_cases v <;> simp

end SymPlGH.Bridge

module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateActualArityReduction
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualSignCap
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTerminalSymmetricNonproduct

/-!
# A source-paid negative trace cap at the selected matchgate defect

The pure descent selects its negative trace precisely when the
current vacuum and first occupied pair sum to zero. At that point
the actual even right boundary itself supplies the negative binary
cap by physical suffix pins and two named `EQᶜ₂` turns. No global
negative-cap resource is required.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.GHStatement
open SymPlGH.Core.CaiFu

variable {K : Type} [Field K] [CharZero K]
variable {palette : Palette K 2}

/-- The named `EQᶜ₂` corolla is the positive diagonal trace cap,
with exact unit scalar. -/
def CaiFuEvenParityGateResource.actualPositiveDiagonalCap
    (gate : CaiFuEvenParityGateResource palette 1) :
    CaiFuActualDiagonalCap palette (1 : K) := by
  refine ⟨gate.boundary, 1, one_ne_zero, ?_⟩
  intro i j
  have h := congrFun (gate.binary_cap_table palette) ![i, j]
  change gate.boundary.sourceValue ![i, j] =
    (if i = j then (1 : K) else 0) at h
  simpa using h

private theorem wordOfSupport_empty_as_suffix (n : ℕ) :
    binaryWordOfSupport (∅ : Finset (Fin (2 + n))) =
      Fin.append ![(0 : Fin 2), 0]
        (fun _ : Fin n => (0 : Fin 2)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j <;> simp [binaryWordOfSupport]
  · simp [binaryWordOfSupport]

private theorem wordOfSupport_headPair_as_suffix (n : ℕ) :
    binaryWordOfSupport ({0, 1} : Finset (Fin (2 + n))) =
      Fin.append ![(1 : Fin 2), 1]
        (fun _ : Fin n => (0 : Fin 2)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j
    · have h : Fin.castAdd n (0 : Fin 2) = (0 : Fin (2 + n)) := Fin.ext rfl
      rw [← h, Fin.append_left]
      simp [binaryWordOfSupport, h]
    · have h : Fin.castAdd n (1 : Fin 2) = (1 : Fin (2 + n)) := by
        apply Fin.ext
        simp [Nat.mod_eq_of_lt (show 1 < 2 + n by omega)]
      rw [← h, Fin.append_left]
      simp [binaryWordOfSupport, h]
  · have hzero : Fin.natAdd 2 j ≠ (0 : Fin (2 + n)) := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
    have hone : Fin.natAdd 2 j ≠ (1 : Fin (2 + n)) := by
      intro h
      have hv := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (show 1 < 2 + n by omega)] at hv
      omega
    simp [binaryWordOfSupport, hzero, hone]

/-- The support-set parity of an actual boundary gives the bit-word
parity used by the physical suffix-pin theorem. -/
theorem CaiFuCoefficientEvenParity.actual_even_bits {n : ℕ}
    (source : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (even : CaiFuCoefficientEvenParity
      (caiFuActualMatchgateCoefficients source))
    (bits : Fin n → Fin 2)
    (odd : booleanHammingWeight bits % 2 = 1) :
    source.sourceValue bits = 0 := by
  let support := binaryOneSupport bits
  have hword : binaryWordOfSupport support = bits :=
    (binarySupportEquiv n).left_inv bits
  have hcard : support.card = booleanHammingWeight bits := by
    rw [binaryOneSupport_card, ← caiFuHammingWeight_eq_binaryOneCount]
  have hodd : Odd support.card := by
    rw [hcard] at *
    exact Nat.odd_iff.mpr odd
  have hzero := even support hodd
  simpa only [caiFuActualMatchgateCoefficients, hword] using hzero

/-- The trace API writes the same ordered width as `n+2` while the
suffix-pin API writes it as `2+n`. This casts only the type-level
port count; the external clockwise order is unchanged. -/
theorem caiFuActualNegativeCap_of_headTrigger_traceWidth
    (n : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (pin : CaiFuZeroPinResource palette)
    (gate : CaiFuEvenParityGateResource palette 1)
    (even : CaiFuCoefficientEvenParity
      (caiFuActualMatchgateCoefficients source))
    (vacuum : caiFuActualMatchgateCoefficients source ∅ ≠ 0)
    (trigger : caiFuActualMatchgateCoefficients source ∅ +
      caiFuActualMatchgateCoefficients source {0, 1} = 0) :
    Nonempty (CaiFuActualDiagonalCap palette (-1 : K)) := by
  let hcount : n + 2 = 2 + n := Nat.add_comm n 2
  let right : PaletteFormalBoundary palette
      (fun _ : Fin (2 + n) => false) :=
    (source.castPortCount hcount).relabelColour (by funext i; rfl)
  have hright (bits : Fin (2 + n) → Fin 2) :
      right.sourceValue bits = source.sourceValue (bits ∘ Fin.cast hcount) := by
    simp only [right, PaletteFormalBoundary.sourceValue_relabelColour,
      PaletteFormalBoundary.sourceValue_castPortCount]
  let scalar := caiFuActualMatchgateCoefficients source ∅
  have hzeroWord :
      (Fin.append ![(0 : Fin 2), 0]
        (fun _ : Fin n => (0 : Fin 2))) ∘ Fin.cast hcount =
      binaryWordOfSupport (∅ : Finset (Fin (n + 2))) := by
    rw [← wordOfSupport_empty_as_suffix]
    funext i
    simp [binaryWordOfSupport]
  have hpairWord :
      (Fin.append ![(1 : Fin 2), 1]
        (fun _ : Fin n => (0 : Fin 2))) ∘ Fin.cast hcount =
      binaryWordOfSupport ({0, 1} : Finset (Fin (n + 2))) := by
    rw [← wordOfSupport_headPair_as_suffix]
    funext i
    have hzero : Fin.cast hcount i = (0 : Fin (2 + n)) ↔
        i = (0 : Fin (n + 2)) := by
      simp only [Fin.ext_iff, Fin.val_cast, Fin.val_zero]
    have hone : Fin.cast hcount i = (1 : Fin (2 + n)) ↔
        i = (1 : Fin (n + 2)) := by
      simp only [Fin.ext_iff, Fin.val_cast]
      simp [Nat.mod_eq_of_lt (show 1 < 2 + n by omega),
        Nat.mod_eq_of_lt (show 1 < n + 2 by omega)]
    change (if Fin.cast hcount i ∈ ({0, 1} : Finset (Fin (2 + n)))
      then (1 : Fin 2) else 0) =
      (if i ∈ ({0, 1} : Finset (Fin (n + 2))) then 1 else 0)
    have hmem : Fin.cast hcount i ∈ ({0, 1} : Finset (Fin (2 + n))) ↔
        i ∈ ({0, 1} : Finset (Fin (n + 2))) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        or_congr hzero hone
    simp only [hmem]
  have hzero : right.sourceValue
      (Fin.append ![(0 : Fin 2), 0]
        (fun _ : Fin n => (0 : Fin 2))) = scalar := by
    rw [hright, hzeroWord]
    rfl
  have htwo : right.sourceValue
      (Fin.append ![(1 : Fin 2), 1]
        (fun _ : Fin n => (0 : Fin 2))) = -scalar := by
    rw [hright, hpairWord]
    change scalar + source.sourceValue
      (binaryWordOfSupport ({0, 1} : Finset (Fin (n + 2)))) = 0 at trigger
    linear_combination trigger
  have hevenBits (bits : Fin (2 + n) → Fin 2)
      (odd : booleanHammingWeight bits % 2 = 1) :
      right.sourceValue bits = 0 := by
    rw [hright]
    exact even.actual_even_bits source _
      (by rw [caiFuHammingWeight_cast hcount]; exact odd)
  obtain ⟨left, hvalue, hs⟩ :=
    caiFuActualRightEven_signCap_of_EQcTwo
      palette n right pin gate scalar vacuum hzero htwo hevenBits
  refine ⟨⟨left, scalar, hs, ?_⟩⟩
  intro i j
  have h := congrFun hvalue ![i, j]
  change left.sourceValue ![i, j] =
    scalar * (if i = j then if i = 0 then (1 : K) else -1 else 0)
  change left.sourceValue ![i, j] =
    scalar * (if i = j then if i = 0 then (1 : K) else -1 else 0) at h
  exact h

/-- Cai–Fu §5.1's actual arity descent needs only the named zero pin
and `EQᶜ₂` gate. A negative cap is constructed from the current even
right boundary exactly when the pure top-defect selector requests it.
The output is a genuine planar four-port right boundary. -/
theorem caiFuActualFourNonmatchgate_of_namedEQcTwo
    (pin : CaiFuZeroPinResource palette)
    (gate : CaiFuEvenParityGateResource palette 1)
    (n : ℕ) (arity : 4 ≤ n)
    (source : PaletteFormalBoundary palette (fun _ : Fin n => false))
    (even : CaiFuCoefficientEvenParity
      (caiFuActualMatchgateCoefficients source))
    (vacuum : caiFuActualMatchgateCoefficients source ∅ ≠ 0)
    (outside : ¬ CaiFuMatchgateIdentities
      (caiFuActualMatchgateCoefficients source)) :
    ∃ actual : PaletteFormalBoundary palette (fun _ : Fin 4 => false),
      CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients actual) ∧
      caiFuActualMatchgateCoefficients actual ∅ ≠ 0 ∧
      ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients actual) := by
  let available (m : ℕ) (table : Finset (Fin m) → K) :=
    m ≤ 3 ∨ ∃ (actual : PaletteFormalBoundary palette (fun _ : Fin m => false))
        (scalar : K),
      scalar ≠ 0 ∧
      ∀ s, caiFuActualMatchgateCoefficients actual s = scalar * table s
  have pinClosed {m : ℕ} (table : Finset (Fin (m + 1)) → K)
      (port : Fin (m + 1)) (ready : available (m + 1) table) :
      available m (caiFuMatchgateZeroPin table port) := by
    by_cases small : m ≤ 3
    · exact Or.inl small
    obtain ⟨actual, scalar, nonzero, exactTable⟩ :=
      ready.resolve_left (by omega)
    cases m with
    | zero => omega
    | succ k =>
      right
      refine ⟨caiFuActualOrderedZeroPin k actual pin port,
        scalar, nonzero, ?_⟩
      intro s
      rw [caiFuActualOrderedZeroPin_coefficients]
      exact exactTable _
  have traceClosed {m : ℕ} (table : Finset (Fin (m + 2)) → K)
      (t : K) (sign : t = 1 ∨ t = -1)
      (trigger : t = -1 → table ∅ + table {0, 1} = 0)
      (evenTable : CaiFuCoefficientEvenParity table)
      (vacuumTable : table ∅ ≠ 0)
      (ready : available (m + 2) table) :
      available m (caiFuMatchgateDiagonalTrace table t) := by
    by_cases small : m ≤ 3
    · exact Or.inl small
    obtain ⟨actual, scalar, nonzero, exactTable⟩ :=
      ready.resolve_left (by omega)
    have evenActual : CaiFuCoefficientEvenParity
        (caiFuActualMatchgateCoefficients actual) := by
      intro s odd
      rw [exactTable, evenTable s odd, mul_zero]
    have vacuumActual : caiFuActualMatchgateCoefficients actual ∅ ≠ 0 := by
      rw [exactTable]
      exact mul_ne_zero nonzero vacuumTable
    obtain ⟨cap⟩ : Nonempty (CaiFuActualDiagonalCap palette t) := by
      rcases sign with positive | negative
      · subst t
        exact ⟨gate.actualPositiveDiagonalCap⟩
      · have hactualTrigger :
            caiFuActualMatchgateCoefficients actual ∅ +
              caiFuActualMatchgateCoefficients actual {0, 1} = 0 := by
          rw [exactTable, exactTable, ← mul_add, trigger negative, mul_zero]
        obtain ⟨negativeCap⟩ :=
          caiFuActualNegativeCap_of_headTrigger_traceWidth m actual pin gate
            evenActual vacuumActual hactualTrigger
        exact ⟨negative.symm ▸ negativeCap⟩
    right
    refine ⟨caiFuActualHeadTrace m actual cap.boundary,
      cap.scalar * scalar, mul_ne_zero cap.nonzero nonzero, ?_⟩
    intro s
    rw [caiFuActualHeadTrace_coefficients m actual cap]
    unfold caiFuMatchgateDiagonalTrace
    rw [exactTable, exactTable]
    ring
  have initial : available n (caiFuActualMatchgateCoefficients source) :=
    Or.inr ⟨source, 1, one_ne_zero, by simp⟩
  obtain ⟨table, ready, evenTable, nonzeroTable, outsideTable⟩ :=
    caiFuMatchgate_exists_four_of_triggered_closed
      available pinClosed traceClosed n arity _ initial even vacuum outside
  obtain ⟨actual, scalar, nonzero, exactTable⟩ :=
    ready.resolve_left (by omega)
  refine ⟨actual, ?_, ?_, ?_⟩
  · intro s odd
    rw [exactTable, evenTable _ odd, mul_zero]
  · rw [exactTable]
    exact mul_ne_zero nonzero nonzeroTable
  · intro identity
    have unscale := identity.scale scalar⁻¹
    have law :
        (fun s => scalar⁻¹ * caiFuActualMatchgateCoefficients actual s) =
          table := by
      funext s
      rw [exactTable, ← mul_assoc, inv_mul_cancel₀ nonzero, one_mul]
    rw [law] at unscale
    exact outsideTable unscale

end SymPlGH.Bridge

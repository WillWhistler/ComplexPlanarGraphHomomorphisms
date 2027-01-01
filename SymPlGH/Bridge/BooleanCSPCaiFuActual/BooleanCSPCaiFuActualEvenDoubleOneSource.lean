module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualPureTensorTrace
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDoubleOneSignature

/-!
# The actual even minimum-support resource

Cai–Fu Lemma 2.36 takes a minimum nonzero support word, zero-pins
its empty coordinates, and traces pairs of occupied ports. When all
nonzero support words have even weight, the terminal actual boundary
has exactly two ordered right ports and table `scalar · δ₁₁`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Pair tracing preserves even arity and reaches exactly two ports.
The source coefficient and unique occupied word are unchanged. -/
theorem caiFuActualPureTensor_reduceEvenToTwo
    [CharZero K]
    (gate : CaiFuEvenParityGateResource palette 1) :
    ∀ (arity : ℕ), arity % 2 = 0 → 0 < arity →
      (source : PaletteFormalBoundary palette
        (fun _ : Fin arity => false)) →
      (scalar : K) →
      source.sourceValue (fun _ => 1) = scalar →
      (∀ bits, source.sourceValue bits ≠ 0 →
        bits = fun _ => 1) →
      ∃ reduced : PaletteFormalBoundary palette
          (fun _ : Fin 2 => false),
        reduced.sourceValue (fun _ => 1) = scalar ∧
        ∀ bits, reduced.sourceValue bits ≠ 0 →
          bits = fun _ => 1 := by
  intro arity
  induction arity using Nat.strong_induction_on with
  | ind arity ih =>
    intro heven hpositive source scalar hvalue honly
    by_cases hsmall : arity ≤ 2
    · have htwo : arity = 2 := by omega
      subst arity
      exact ⟨source, hvalue, honly⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le'
      (show 2 ≤ arity by omega)
    have hn : n % 2 = 0 := by omega
    have hp : 0 < n := by omega
    let reduced := caiFuActualHeadTrace n source gate.boundary
    obtain ⟨hvalue', honly'⟩ :=
      caiFuActualPureTensor_traceFirstPair n source gate scalar
        hvalue honly
    exact ih n (by omega) hn hp reduced scalar hvalue' honly'

/-- An actual two-port all-ones pure tensor has the exact scaled
binary double-one table used by the paid pair-chord writer. -/
theorem caiFuActualTwoPortPureTensor_scaledDoubleOne
    (source : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false)) (scalar : K)
    (hvalue : source.sourceValue (fun _ => 1) = scalar)
    (honly : ∀ bits, source.sourceValue bits ≠ 0 →
      bits = fun _ => 1)
    (bits : Fin 2 → Fin 2) :
    source.sourceValue bits =
      (caiFuScaledDoubleOneSignature scalar).table bits := by
  by_cases hones : bits = fun _ => 1
  · subst bits
    simp [caiFuScaledDoubleOneSignature, hvalue]
  · have hzero : source.sourceValue bits = 0 := by
      by_contra hnonzero
      exact hones (honly bits hnonzero)
    have hnot : ¬(bits 0 = 1 ∧ bits 1 = 1) := by
      intro h
      apply hones
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
    simp [caiFuScaledDoubleOneSignature, hzero, hnot]

/-- In the even-parity branch with zero vacuum, the original palette
constructs a genuine ordered two-right-port double-one boundary.
Its scalar is the nonzero coefficient of one original support word. -/
theorem caiFuActual_zeroVacuum_evenDoubleOne
    [CharZero K]
    (palette : Palette K 2)
    (pin : CaiFuZeroPinResource palette)
    (gate : CaiFuEvenParityGateResource palette 1)
    (arity : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin arity => false))
    (nonzero : ∃ bits, source.sourceValue bits ≠ 0)
    (vacuumZero : source.sourceValue (fun _ => 0) = 0)
    (evenSupport : ∀ bits, source.sourceValue bits ≠ 0 →
      booleanHammingWeight bits % 2 = 0) :
    ∃ (point : Fin arity → Fin 2)
      (pair : PaletteFormalBoundary palette
        (fun _ : Fin 2 => false)),
      source.sourceValue point ≠ 0 ∧
      ∀ bits : Fin 2 → Fin 2,
        pair.sourceValue bits =
          (caiFuScaledDoubleOneSignature
            (source.sourceValue point)).table bits := by
  obtain ⟨point, residualArity, residual, hnonzero, hpositive,
    hcount, hvalue, honly⟩ :=
    caiFuActual_nonzero_zeroVacuum_minimumSupportPin
      palette pin arity source nonzero vacuumZero
  have heven : residualArity % 2 = 0 := by
    rw [hcount]
    exact evenSupport point hnonzero
  obtain ⟨pair, hpairValue, hpairOnly⟩ :=
    caiFuActualPureTensor_reduceEvenToTwo gate residualArity
      heven hpositive residual (source.sourceValue point)
      hvalue honly
  exact ⟨point, pair, hnonzero,
    caiFuActualTwoPortPureTensor_scaledDoubleOne pair
      (source.sourceValue point) hpairValue hpairOnly⟩

end SymPlGH.Bridge

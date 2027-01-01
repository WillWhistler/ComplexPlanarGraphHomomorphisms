module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualTwoPinDoubleDisequality

/-!
# Parity of the minimum-support pure tensor

The actual pair trace removes exactly two ordered right ports. Its
terminal width is therefore one for odd support and two for even
support. This connects the minimum-support pin to the respective
named-`EQᶜ₃` resources in Cai–Fu Lemma 2.36.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

variable {K : Type} [Field K] [CharZero K] {palette : Palette K 2}

/-- The actual pair-trace construction preserves the parity of its
remaining width, including the terminal one- and two-port cases. -/
theorem caiFuActualPureTensor_reduceByParity
    (gate : CaiFuEvenParityGateResource palette 1) :
    ∀ (arity : ℕ)
      (_positive : 0 < arity)
      (source : PaletteFormalBoundary palette
        (fun _ : Fin arity => false))
      (scalar : K),
      source.sourceValue (fun _ => 1) = scalar →
      (∀ bits, source.sourceValue bits ≠ 0 →
        bits = fun _ => 1) →
      ∃ (smallArity : ℕ),
        (smallArity = 1 ∨ smallArity = 2) ∧
        smallArity % 2 = arity % 2 ∧
        ∃ reduced : PaletteFormalBoundary palette
          (fun _ : Fin smallArity => false),
          reduced.sourceValue (fun _ => 1) = scalar ∧
          (∀ bits, reduced.sourceValue bits ≠ 0 →
            bits = fun _ => 1) := by
  intro arity
  induction arity using Nat.strong_induction_on with
  | ind arity ih =>
    intro positive source scalar hvalue honly
    by_cases small : arity ≤ 2
    · have hsize : arity = 1 ∨ arity = 2 := by omega
      exact ⟨arity, hsize, rfl, source, hvalue, honly⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le'
      (show 2 ≤ arity by omega)
    have npositive : 0 < n := by omega
    let reduced := caiFuActualHeadTrace n source gate.boundary
    obtain ⟨hvalue', honly'⟩ :=
      caiFuActualPureTensor_traceFirstPair n source gate scalar hvalue honly
    obtain ⟨smallArity, hsize, hparity,
      terminal, hterminal, hterminalOnly⟩ :=
      ih n (by omega) npositive reduced scalar hvalue' honly'
    refine ⟨smallArity, hsize, ?_, terminal,
      hterminal, hterminalOnly⟩
    omega

/-- An odd-support actual source yields an actual left binary
disequality, up to the specific nonzero support coefficient. -/
theorem caiFuActual_zeroVacuum_oddSupport_disequality
    (palette : Palette K 2)
    (pin : CaiFuZeroPinResource palette)
    (trace : CaiFuEvenParityGateResource palette 1)
    (ternary : CaiFuEvenParityGateResource palette 2)
    (arity : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin arity => false))
    (nonzero : ∃ bits, source.sourceValue bits ≠ 0)
    (vacuumZero : source.sourceValue (fun _ => 0) = 0)
    (odd : ∀ bits, source.sourceValue bits ≠ 0 →
      booleanHammingWeight bits % 2 = 1) :
    ∃ (point : Fin arity → Fin 2)
      (binary : PaletteFormalBoundary palette
        (fun _ : Fin 2 => true)),
      source.sourceValue point ≠ 0 ∧
      ∀ x y : Fin 2,
        binary.sourceValue ![x,y] =
          source.sourceValue point * (if x ≠ y then 1 else 0) := by
  obtain ⟨point, residualArity, residual, hnonzero,
    hpositive, hcount, hvalue, honly⟩ :=
    caiFuActual_nonzero_zeroVacuum_minimumSupportPin
      palette pin arity source nonzero vacuumZero
  obtain ⟨smallArity, hsize, hparity,
    terminal, hterminal, hterminalOnly⟩ :=
    caiFuActualPureTensor_reduceByParity trace residualArity
      hpositive residual (source.sourceValue point) hvalue honly
  have hodd : residualArity % 2 = 1 := by
    rw [hcount]
    exact odd point hnonzero
  have hone : smallArity = 1 := by
    rcases hsize with hsize | hsize <;> omega
  subst smallArity
  exact ⟨point, caiFuActualOnePinDisequality terminal ternary,
    hnonzero, fun x y =>
      caiFuActualOnePinDisequality_table terminal ternary
        (source.sourceValue point) hterminal hterminalOnly x y⟩

end SymPlGH.Bridge

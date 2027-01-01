module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualEvenDoubleOneSource
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualTwoPinDoubleDisequality

/-!
# The actual even-support D-squared block

Cai–Fu Lemmas 2.35--2.36 use one two-output double-one resource and
two copies of the named parity corolla `[1,0,1,0]`. The corolla has
three Boolean ports, although its symmetric table has four entries.
The resulting four-port planar boundary is the two disjoint
disequalities, with one copy of the double-one coefficient.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

variable {K : Type} [Field K] [CharZero K] {palette : Palette K 2}

/-- The four-port D-squared block is physically built from the
original right boundary and the named parity corolla. Its coefficient
is the original value at a nonzero even-support word, exactly once. -/
theorem caiFuActual_zeroVacuum_evenDSquared
    (palette : Palette K 2)
    (pin : CaiFuZeroPinResource palette)
    (traceGate : CaiFuEvenParityGateResource palette 1)
    (parityGate : CaiFuEvenParityGateResource palette 2)
    (arity : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin arity => false))
    (nonzero : ∃ bits, source.sourceValue bits ≠ 0)
    (vacuumZero : source.sourceValue (fun _ => 0) = 0)
    (evenSupport : ∀ bits, source.sourceValue bits ≠ 0 →
      booleanHammingWeight bits % 2 = 0) :
    ∃ (point : Fin arity → Fin 2)
      (block : PaletteFormalBoundary palette
        (fun _ : Fin 4 => true)),
      source.sourceValue point ≠ 0 ∧
      ∀ x y z w : Fin 2,
        block.sourceValue ![x,y,z,w] =
          source.sourceValue point *
            (if x ≠ y then 1 else 0) *
              (if z ≠ w then 1 else 0) := by
  obtain ⟨point, pair, hnonzero, hpair⟩ :=
    caiFuActual_zeroVacuum_evenDoubleOne palette pin traceGate
      arity source nonzero vacuumZero evenSupport
  let scalar := source.sourceValue point
  have hvalue : pair.sourceValue (fun _ => 1) = scalar := by
    simpa [caiFuScaledDoubleOneSignature] using
      hpair (fun _ : Fin 2 => (1 : Fin 2))
  have honly : ∀ bits, pair.sourceValue bits ≠ 0 →
      bits = fun _ => 1 := by
    intro bits hnonzeroPair
    have h := hpair bits
    by_contra hnot
    have hnotBoth : ¬(bits 0 = 1 ∧ bits 1 = 1) := by
      intro hboth
      apply hnot
      funext i
      fin_cases i
      · exact hboth.1
      · exact hboth.2
    simp [caiFuScaledDoubleOneSignature, hnotBoth] at h
    exact hnonzeroPair h
  refine ⟨point, caiFuActualTwoPinDoubleDisequality pair parityGate,
    hnonzero, ?_⟩
  intro x y z w
  exact caiFuActualTwoPinDoubleDisequality_table pair parityGate
    scalar hvalue honly x y z w

/-- The ninety-degree turn places the two input ports first. Its
ordered table pairs input `u` with output `x` and input `v` with
output `y`; this is the orientation used by an adjacent attachment. -/
theorem caiFuActual_zeroVacuum_evenDSquared_turn
    (palette : Palette K 2)
    (pin : CaiFuZeroPinResource palette)
    (traceGate : CaiFuEvenParityGateResource palette 1)
    (parityGate : CaiFuEvenParityGateResource palette 2)
    (arity : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin arity => false))
    (nonzero : ∃ bits, source.sourceValue bits ≠ 0)
    (vacuumZero : source.sourceValue (fun _ => 0) = 0)
    (evenSupport : ∀ bits, source.sourceValue bits ≠ 0 →
      booleanHammingWeight bits % 2 = 0) :
    ∃ (point : Fin arity → Fin 2)
      (block : PaletteFormalBoundary palette
        (fun _ : Fin 4 => true)),
      source.sourceValue point ≠ 0 ∧
      ∀ v u x y : Fin 2,
        (block.rotate).sourceValue ![v,u,x,y] =
          source.sourceValue point *
            (if u ≠ x then 1 else 0) *
              (if y ≠ v then 1 else 0) := by
  obtain ⟨point, block, hnonzero, hblock⟩ :=
    caiFuActual_zeroVacuum_evenDSquared palette pin traceGate
      parityGate arity source nonzero vacuumZero evenSupport
  refine ⟨point, block, hnonzero, ?_⟩
  intro v u x y
  rw [PaletteFormalBoundary.sourceValue_rotate]
  change block.sourceValue (![v,u,x,y] ∘ finRotate 4) = _
  have hrot : ![v,u,x,y] ∘ finRotate 4 =
      ![u,x,y,v] := by
    funext i
    fin_cases i <;> rfl
  rw [hrot, hblock]

end SymPlGH.Bridge

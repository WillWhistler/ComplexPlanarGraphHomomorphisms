module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualZeroCap

/-!
# A planar schedule of trailing zero caps

Repeatedly attach the named `EQᶜ` zero pin at the last port of an
all-negative right boundary. The construction keeps all surviving
ports in order and evaluates by setting every trailing source bit
to zero. This is the physical cap schedule for a source support
word whose zero positions form a final interval.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu


variable {F : Type} [Field F]

private theorem append_zero_succ (n zeros : ℕ)
    (bits : Fin n → Fin 2) :
    Fin.append (m := n + zeros) (n := 1)
        (Fin.append (m := n) (n := zeros)
          bits (fun _ => (0 : Fin 2))) ![(0 : Fin 2)] =
      (Fin.append (m := n) (n := zeros + 1)
        bits (fun _ => (0 : Fin 2))) ∘
          Fin.cast (Nat.add_assoc n zeros 1) := by
  rw [Fin.append_assoc]
  have hzeros :
      Fin.append (fun _ : Fin zeros => (0 : Fin 2))
          ![(0 : Fin 2)] =
        (fun _ : Fin (zeros + 1) => (0 : Fin 2)) := by
    funext index
    refine Fin.addCases (fun left => ?_) (fun right => ?_) index
    · simp
    · fin_cases right
      simp
  rw [hzeros]

/-- Cap all trailing zero positions, starting at the last port.
`free + 1` keeps the positive open-port arity of the readout. -/
def caiFuActualZeroCapsSuffix (palette : Palette F 2) (free : ℕ) :
    (zeros : ℕ) →
      PaletteFormalBoundary palette
        (fun _ : Fin ((free + 1) + zeros) => false) →
      CaiFuZeroPinResource palette →
      PaletteFormalBoundary palette
        (fun _ : Fin (free + 1) => false)
  | 0, right, _pin =>
      (right.castPortCount (Nat.add_zero (free + 1))).relabelColour
        (by funext port; rfl)
  | zeros + 1, right, pin =>
      let normalized : PaletteFormalBoundary palette
          (fun _ : Fin ((free + zeros) + 2) => false) :=
        (right.castPortCount (by omega :
          (free + 1) + (zeros + 1) = (free + zeros) + 2)).relabelColour
            (by funext port; rfl)
      let capped := caiFuActualZeroCapLast palette (free + zeros)
        normalized pin
      let previous : PaletteFormalBoundary palette
          (fun _ : Fin ((free + 1) + zeros) => false) :=
        (capped.castPortCount (by omega :
          (free + zeros) + 1 = (free + 1) + zeros)).relabelColour
            (by funext port; rfl)
      caiFuActualZeroCapsSuffix palette free zeros previous pin

/-- The recursive physical schedule has the literal pinned table,
with the original free ports in their original clockwise order. -/
theorem caiFuActualZeroCapsSuffix_value
    (palette : Palette F 2) (free : ℕ) :
    ∀ (zeros : ℕ)
      (right : PaletteFormalBoundary palette
        (fun _ : Fin ((free + 1) + zeros) => false))
      (pin : CaiFuZeroPinResource palette)
      (bits : Fin (free + 1) → Fin 2),
      (caiFuActualZeroCapsSuffix palette free zeros right pin).sourceValue
          bits =
        right.sourceValue
          (Fin.append (m := free + 1) (n := zeros)
            bits (fun _ => (0 : Fin 2))) := by
  intro zeros
  induction zeros with
  | zero =>
      intro right pin bits
      simp only [caiFuActualZeroCapsSuffix,
        PaletteFormalBoundary.sourceValue_relabelColour,
        PaletteFormalBoundary.sourceValue_castPortCount]
      have hword :
          Fin.append (m := free + 1) (n := 0)
            bits (fun _ => (0 : Fin 2)) =
            bits ∘ Fin.cast (Nat.add_zero (free + 1)) := by
        exact Fin.append_right_nil bits _ rfl
      rw [hword]
  | succ zeros ih =>
      intro right pin bits
      let normalized : PaletteFormalBoundary palette
          (fun _ : Fin ((free + zeros) + 2) => false) :=
        (right.castPortCount (by omega :
          (free + 1) + (zeros + 1) = (free + zeros) + 2)).relabelColour
            (by funext port; rfl)
      let capped := caiFuActualZeroCapLast palette (free + zeros)
        normalized pin
      let previous : PaletteFormalBoundary palette
          (fun _ : Fin ((free + 1) + zeros) => false) :=
        (capped.castPortCount (by omega :
          (free + zeros) + 1 = (free + 1) + zeros)).relabelColour
            (by funext port; rfl)
      change (caiFuActualZeroCapsSuffix palette free zeros
        previous pin).sourceValue bits = _
      rw [ih previous pin bits]
      simp only [previous,
        PaletteFormalBoundary.sourceValue_relabelColour,
        PaletteFormalBoundary.sourceValue_castPortCount]
      rw [caiFuActualZeroCapLast_value]
      simp only [normalized,
        PaletteFormalBoundary.sourceValue_relabelColour,
        PaletteFormalBoundary.sourceValue_castPortCount]
      congr 1
      rw [Fin.append_cast_left]
      rw [append_zero_succ]
      funext port
      simp only [Function.comp_apply]
      apply congrArg
        (Fin.append (m := free + 1) (n := zeros + 1)
          bits (fun _ => (0 : Fin 2)))
      apply Fin.ext
      rfl

/-- Pinning a suffix to zero leaves the Hamming weight of the free
word unchanged. -/
theorem booleanHammingWeight_append_zeros
    {n zeros : ℕ} (bits : Fin n → Fin 2) :
    booleanHammingWeight
        (Fin.append (m := n) (n := zeros)
          bits (fun _ => (0 : Fin 2))) =
      booleanHammingWeight bits := by
  simp [booleanHammingWeight, Fin.sum_univ_add]

end SymPlGH.Bridge

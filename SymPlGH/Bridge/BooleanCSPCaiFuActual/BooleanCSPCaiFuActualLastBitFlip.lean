module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateEvenNormalizationEQcTwo
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualPureTensorParityResources

/-!
# A planar single-bit flip returned to the right shore

A scaled left binary disequality replaces the final right port by a
left port with its bit flipped. A unit right equality returns that
port to the right. Both turns retain the original ordered positions.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.GHStatement

variable {K : Type} [Field K] {palette : Palette K 2}

theorem twice_turned_last_word (n : ℕ) :
    Fin.snoc
      (Fin.init (Fin.snoc
        (Fin.init (fun _ : Fin (n + 2) => false)) (!false)))
      (!(Fin.snoc
        (Fin.init (fun _ : Fin (n + 2) => false))
        (!false) (Fin.last (n + 1)))) =
      (fun _ : Fin (n + 2) => false) := by
  funext i
  cases i using Fin.lastCases with
  | last => simp
  | cast j => simp [Fin.init]

theorem firstTurn_rightWord (n : ℕ) :
    (fun _ : Fin 2 => false) =
      (fun _ : Fin 2 =>
        !(Fin.snoc
          (Fin.init (fun _ : Fin (n + 2) => false))
          (!false) (Fin.last (n + 1)))) := by
  funext i
  simp

/-- Attach a left disequality to the final right port, then a unit
right equality to return the free port to its original shore. -/
noncomputable def caiFuActualLastBitFlip (n : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (diseq : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (rightEq : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false) :=
  ((source.turnLastByCap diseq).turnLastByCap
    (rightEq.relabelColour (firstTurn_rightWord n))).relabelColour
    (twice_turned_last_word n)

/-- The exact scaled last-bit XOR, including all zero coefficients. -/
theorem caiFuActualLastBitFlip_value (n : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (diseq : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (rightEq : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (scalar : K)
    (hdiseq : ∀ u v : Fin 2,
      diseq.sourceValue ![u,v] = scalar * (if u ≠ v then 1 else 0))
    (hright : ∀ u v : Fin 2,
      rightEq.sourceValue ![u,v] = if u = v then 1 else 0)
    (bits : Fin (n + 2) → Fin 2) :
    (caiFuActualLastBitFlip n source diseq rightEq).sourceValue bits =
      scalar * source.sourceValue
        (Fin.snoc (Fin.init bits)
          (bits (Fin.last (n + 1)) + 1)) := by
  have hrightFun : rightEq.sourceValue =
      fun assignment : Fin 2 → Fin 2 =>
        if assignment 0 = assignment 1 then (1 : K) else 0 := by
    funext assignment
    have heq : assignment = ![assignment 0, assignment 1] := by
      funext i
      fin_cases i <;> rfl
    rw [heq]
    exact hright _ _
  unfold caiFuActualLastBitFlip
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_turnLastByEqualityCap
      (source.turnLastByCap diseq)
      (rightEq.relabelColour (firstTurn_rightWord n)) (by
        simpa only [PaletteFormalBoundary.sourceValue_relabelColour] using
          hrightFun)]
  rw [PaletteFormalBoundary.sourceValue_turnLastByCap_apply]
  simp_rw [hdiseq]
  generalize hb : bits (Fin.last (n + 1)) = b
  fin_cases b <;> simp [Fin.sum_univ_two, ne_eq, mul_comm]

end SymPlGH.Bridge

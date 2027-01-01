module

public import SymPlGH.Bridge.Palette.PaletteOppositeParallelBundle
public import SymPlGH.Bridge.PaletteActual.PaletteActualBlockRotation

/-!
# Planar attachment of a fan to a remaining hub block

A partial star has a consecutive exterior negative block followed by
its remaining positive hub ports. Rotate its boundary cut, insert one
new negative fan before the hub block, then close a consecutive bundle
of fan-to-hub ports. The fan's other ports join the exterior block in
cyclic order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

theorem negative_append_word (k n : ℕ) :
    Fin.append (fun _ : Fin k => false)
      (fun _ : Fin n => false) =
        (fun _ : Fin (k+n) => false) := by
  funext i
  cases i using Fin.addCases with
  | left j => simp
  | right j => simp

theorem hub_fan_assoc_word (l k n : ℕ) :
    Fin.append
        (Fin.append (fun _ : Fin l => true)
          (fun _ : Fin k => false))
        (fun _ : Fin n => false) ∘
          Fin.cast (Nat.add_assoc l k n).symm =
      Fin.append (fun _ : Fin l => true)
        (Fin.append (fun _ : Fin k => false)
          (fun _ : Fin n => false)) := by
  funext i
  have h := congrFun
    (Fin.append_assoc (fun _ : Fin l => true)
      (fun _ : Fin k => false)
      (fun _ : Fin n => false))
    (Fin.cast (Nat.add_assoc l k n).symm i)
  simpa using h

theorem hub_fan_normalize_word (k n h l : ℕ) :
    Fin.append (fun _ : Fin (k+(n+h)) => false)
        (fun _ : Fin (l+h) => true) ∘
          Fin.cast (show ((k+n)+h)+(l+h) =
            (k+(n+h))+(l+h) by omega) =
      oppositeParallelWord ((k+n)+h) (l+h) := by
  funext i
  rw [oppositeParallelWord_eq_append]
  by_cases hi : i.val < (k+n)+h
  · have hi' : i.val < k+(n+h) := by omega
    simp [Fin.append, Fin.addCases, hi, hi']
  · have hi' : ¬i.val < k+(n+h) := by omega
    simp [Fin.append, Fin.addCases, hi, hi']

/-- Attach one negative fan to the first `h` ports of the remaining
positive hub block. The `n` unjoined fan ports extend the exterior
negative block. Every internal edge is one certified adjacent join. -/
def attachNegativeFanToHub
    (palette : Palette F d)
    (k n l h : ℕ) (hn : 0 < n)
    (current : PaletteFormalBoundary palette
      (oppositeParallelWord k (l+h)))
    (fan : PaletteFormalBoundary palette
      (fun _ : Fin (n+h) => false)) :
    PaletteFormalBoundary palette (oppositeParallelWord (k+n) l) :=
  let split := current.relabelColour
    (oppositeParallelWord_eq_append k (l+h))
  let rotated := split.rotateBlockSwap
    (fun _ : Fin k => false) (fun _ : Fin (l+h) => true)
  let placed := (rotated.juxtapose fan).castPortCount
    (Nat.add_assoc (l+h) k (n+h))
  let placed := placed.relabelColour
    (hub_fan_assoc_word (l+h) k (n+h))
  let shifted := placed.rotateBlockSwap
    (fun _ : Fin (l+h) => true)
    (Fin.append (fun _ : Fin k => false)
      (fun _ : Fin (n+h) => false))
  let shifted := shifted.relabelColour (by
    exact congrArg (fun word =>
      Fin.append word (fun _ : Fin (l+h) => true))
        (negative_append_word k (n+h)))
  let normalized := shifted.castPortCount
    (show (k+(n+h))+(l+h) = ((k+n)+h)+(l+h) by omega)
  let normalized := normalized.relabelColour
    (hub_fan_normalize_word k n h l)
  closeOppositeParallelBundle palette (k+n) l
    (by omega) h normalized

end SymPlGH.Bridge

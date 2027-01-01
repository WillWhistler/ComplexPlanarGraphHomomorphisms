module

public import SymPlGH.Bridge.PaletteActual.PaletteActualBoundaryMirrorTurnCycle

/-!
# The shore word after a complete equality-cap turn cycle

The physical step flips the final shore and rotates that port to the
front. After one turn around the entire boundary, every shore is
flipped exactly once and the original port order is restored.
-/

@[expose] public section

namespace SymPlGH.Bridge

/-- Pure one-step shift register for shore colours. -/
def turnWord (n : ℕ) (word : Fin (n + 1) → Bool) :
    Fin (n + 1) → Bool :=
  Fin.cons (!word (Fin.last n)) (Fin.init word)

/-- The first letter of the turned word is the negated last letter. -/
@[simp] theorem turnWord_zero (n : ℕ)
    (word : Fin (n + 1) → Bool) :
    turnWord n word 0 = !word (Fin.last n) := rfl

/-- The turned word has, at position `i + 1`, the letter at position `i` of the original word. -/
@[simp] theorem turnWord_succ (n : ℕ)
    (word : Fin (n + 1) → Bool) (i : Fin n) :
    turnWord n word i.succ = word i.castSucc := by
  simp [turnWord, Fin.init]

/-- At stage `k`, the formerly final `k` ports are complemented at
the front in their old relative order; the remaining prefix follows. -/
theorem turnWord_iterate_apply
    (n k : ℕ) (hk : k ≤ n + 1)
    (word : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    ((turnWord n)^[k]) word i =
      if h : i.val < k then
        !word ⟨n + 1 - k + i.val, by omega⟩
      else word ⟨i.val - k, by omega⟩ := by
  induction k generalizing i with
  | zero =>
      simp
  | succ k ih =>
      have hk' : k ≤ n + 1 := by omega
      rw [Function.iterate_succ_apply']
      cases i using Fin.cases with
      | zero =>
          rw [turnWord_zero]
          have hlast := ih hk' (Fin.last n)
          simp only [Fin.val_last] at hlast
          rw [hlast]
          simp [show ¬ n < k by omega]
      | succ j =>
          rw [turnWord_succ]
          have hprev := ih hk' j.castSucc
          rw [hprev]
          have hcond : j.val + 1 < k + 1 ↔ j.val < k := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, hcond]
          by_cases hj : j.val < k
          · rw [dite_eq_left hj, dite_eq_left hj]
            congr 1
            apply congrArg word
            apply Fin.ext
            change n + 1 - k + j.val =
              n + 1 - (k + 1) + (j.val + 1)
            omega
          · rw [dite_eq_right hj, dite_eq_right hj]
            apply congrArg word
            apply Fin.ext
            change j.val - k = j.val + 1 - (k + 1)
            omega

/-- One full turn complements every shore exactly once. -/
theorem turnWord_iterate_full (n : ℕ)
    (word : Fin (n + 1) → Bool) :
    ((turnWord n)^[n + 1]) word = fun i => !word i := by
  funext i
  rw [turnWord_iterate_apply n (n + 1) le_rfl word i]
  rw [dite_eq_left i.isLt]
  congr 1
  apply congrArg word
  apply Fin.ext
  simp

private theorem finRotate_symm_zero (n : ℕ) :
    (finRotate (n + 1)).symm 0 = Fin.last n := by
  apply (finRotate (n + 1)).injective
  rw [(finRotate (n + 1)).apply_symm_apply]
  exact (finRotate_last).symm

private theorem finRotate_symm_succ (n : ℕ) (i : Fin n) :
    (finRotate (n + 1)).symm i.succ = i.castSucc := by
  apply (finRotate (n + 1)).injective
  rw [(finRotate (n + 1)).apply_symm_apply]
  apply Fin.ext
  have hlt : (i.castSucc : Fin (n + 1)).val < n := i.isLt
  rw [finRotate_apply, Fin.val_add_one_of_lt hlt]
  rfl

/-- The physically constructed shore update is exactly the pure
shift-register operation. -/
theorem turnWord_eq_physical (n : ℕ)
    (word : Fin (n + 2) → Bool) :
    turnWord (n + 1) word =
      rotateBoundaryColour
        (Fin.snoc (Fin.init word)
          (!word (Fin.last (n + 1)))) := by
  funext port
  cases port using Fin.cases with
  | zero =>
      rw [turnWord_zero]
      change (!word (Fin.last (n + 1))) =
        (Fin.snoc (Fin.init word)
          (!word (Fin.last (n + 1))))
            ((finRotate (n + 2)).symm 0)
      rw [finRotate_symm_zero]
      simp
  | succ i =>
      rw [turnWord_succ]
      change word i.castSucc =
        (Fin.snoc (Fin.init word)
          (!word (Fin.last (n + 1))))
            ((finRotate (n + 2)).symm i.succ)
      rw [finRotate_symm_succ]
      simp [Fin.init]

/-- Both exact and scalar-aware physical steps have the same shore
update. The cap weights affect values, not the typed boundary word. -/
theorem ActualWordBoundary.turnRotate_word
    {F : Type} [Field F] {d : ℕ}
    {palette : SymPlGH.Statement.Palette F d} {n : ℕ}
    (caps : ActualEqualityCaps palette)
    (boundary : ActualWordBoundary palette (n + 2)) :
    (boundary.turnRotate caps).word = turnWord (n + 1) boundary.word :=
  (turnWord_eq_physical n boundary.word).symm

/-- Turning and rotating a boundary `steps` times applies `turnWord (n + 1)` to its colour word
    `steps` times. -/
theorem ActualWordBoundary.turnRotateN_word
    {F : Type} [Field F] {d : ℕ}
    {palette : SymPlGH.Statement.Palette F d} {n : ℕ}
    (caps : ActualEqualityCaps palette) (steps : ℕ)
    (boundary : ActualWordBoundary palette (n + 2)) :
    (boundary.turnRotateN caps steps).word =
      ((turnWord (n + 1))^[steps]) boundary.word := by
  induction steps generalizing boundary with
  | zero => rfl
  | succ steps ih =>
      have h := ih (boundary.turnRotate caps)
      change (((fun b => b.turnRotate caps)^[steps])
        (boundary.turnRotate caps)).word = _ at h
      change (((fun b => b.turnRotate caps)^[steps])
        (boundary.turnRotate caps)).word = _
      rw [h, boundary.turnRotate_word caps]
      rw [Function.iterate_succ_apply]

/-- After the complete physical cap cycle, every shore has flipped,
while the port order remains its original order. -/
theorem ActualWordBoundary.turnRotateN_full_word
    {F : Type} [Field F] {d : ℕ}
    {palette : SymPlGH.Statement.Palette F d} {n : ℕ}
    (caps : ActualEqualityCaps palette)
    (boundary : ActualWordBoundary palette (n + 2)) :
    (boundary.turnRotateN caps (n + 2)).word =
      fun i => !boundary.word i := by
  rw [boundary.turnRotateN_word caps]
  exact turnWord_iterate_full (n + 1) boundary.word

end SymPlGH.Bridge

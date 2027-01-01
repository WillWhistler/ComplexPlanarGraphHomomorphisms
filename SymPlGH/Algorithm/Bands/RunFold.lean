module

public import SymPlGH.Algorithm.Bands.RunSize
public import Mathlib.Data.Nat.Size

/-!
# The reduction by run steps as a fold

Section 14 (the binary lengths of the interval calculation). The reduction
by run steps is a fold of one run step over a list of ticks, a finished system kept and the records of each step put
in front (`rstepT`); with at least as many ticks as the fuel of the reduction its records are the records of the
reduction (`foldl_rstepT_of_rreduce`, `foldl_rstepT_runRecords`). The fuel is at most `(r + 1)((2 r + 1) b + 2)` for `r`
bands and a size of `b` bits (`rFuel_le`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-- **One run step on a state of the reduction**: the system and the records so far, newest first; a finished system
is kept. -/
def rstepT (st : System Bool × List MRecord) : System Bool × List MRecord :=
  match rstep st.1 with
  | none => st
  | some x => (x.1, x.2 ++ st.2)

/-- Once the traced step returns `none`, further fuel leaves the state and the records unchanged. -/
theorem foldl_rstepT_none {S : System Bool} (h : rstep S = none) :
    ∀ (fuel : List Unit) (acc : List MRecord), fuel.foldl (fun st _ => rstepT st) (S, acc) = (S, acc)
  | [], _ => rfl
  | _ :: fuel, acc => by
      rw [List.foldl_cons]
      have e : rstepT (S, acc) = (S, acc) := by unfold rstepT; rw [h]
      rw [e]
      exact foldl_rstepT_none h fuel acc

/-- **With enough ticks the fold of run steps writes the records of the reduction.** -/
theorem foldl_rstepT_of_rreduce : ∀ (F : ℕ) (S : System Bool) (rs : List MRecord), rreduce F S = some rs →
    ∀ (fuel : List Unit) (acc : List MRecord), F ≤ fuel.length →
      (fuel.foldl (fun st _ => rstepT st) (S, acc)).2 = rs ++ acc
  | 0, _, _, h, _, _, _ => absurd h (by simp [rreduce])
  | F + 1, S, rs, h, fuel, acc, hF => by
      unfold rreduce at h
      cases hst : rstep S with
      | none =>
          rw [hst] at h
          simp only [Option.some.injEq] at h
          subst h
          rw [foldl_rstepT_none hst]
          rfl
      | some x =>
          obtain ⟨S', R⟩ := x
          rw [hst] at h
          obtain ⟨rs', h', rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨u, fuel', rfl⟩ : ∃ u fuel', fuel = u :: fuel' := by
            cases fuel with
            | nil => simp at hF
            | cons u fuel' => exact ⟨u, fuel', rfl⟩
          rw [List.foldl_cons]
          have e : rstepT (S, acc) = (S', R ++ acc) := by unfold rstepT; rw [hst]
          rw [e, foldl_rstepT_of_rreduce F S' rs' h' fuel' (R ++ acc) (by simp at hF; omega), List.append_assoc]

/-- **The records of the reduction by run steps from a fold with at least as many ticks as the fuel.** -/
theorem foldl_rstepT_runRecords {S : System Bool} (hS : S.WF) (fuel : List Unit)
    (hF : rFuel (S.size + 1) S.src.length ≤ fuel.length) :
    (fuel.foldl (fun st _ => rstepT st) (S, [])).2 = runRecords S := by
  obtain ⟨rs, hrs, -, -⟩ := rreduce_spec hS
  rw [foldl_rstepT_of_rreduce _ S rs hrs fuel [] hF, List.append_nil]
  unfold runRecords
  rw [hrs, Option.getD_some]

/-! ## The fuel -/

/-- The base-4 logarithm of a natural number is at most its bit size. -/
theorem log_four_le_size (x : ℕ) : Nat.log 4 x ≤ Nat.size x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have h1 : 4 ^ Nat.log 4 x ≤ x := Nat.pow_log_le_self 4 (by omega)
    have h2 : x < 2 ^ Nat.size x := Nat.lt_size_self x
    have h3 : 2 ^ (2 * Nat.log 4 x) < 2 ^ Nat.size x := by
      rw [pow_mul]
      norm_num
      omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3
    omega

/-- The bit size of `a ^ k` is at most `k` times the bit size of `a`. -/
theorem size_pow_le (a : ℕ) {k : ℕ} (hk : k ≠ 0) : Nat.size (a ^ k) ≤ k * Nat.size a := by
  rw [Nat.size_le]
  have h := Nat.lt_size_self a
  calc a ^ k < (2 ^ Nat.size a) ^ k := Nat.pow_lt_pow_left h hk
    _ = 2 ^ (k * Nat.size a) := by rw [← pow_mul, Nat.mul_comm]

/-- **The fuel of the reduction**: at most `(r + 1)((2 r + 1) b + 2)` for `r` bands and a size below `2 ^ b`. -/
theorem rFuel_le (M r : ℕ) : rFuel (M + 1) r ≤ (r + 1) * ((2 * r + 1) * Nat.size (M + 1) + 2) := by
  unfold rFuel
  have h1 := log_four_le_size ((M + 1) ^ (2 * r + 1))
  have h2 := size_pow_le (M + 1) (show 2 * r + 1 ≠ 0 by omega)
  exact Nat.mul_le_mul_left _ (by omega)

end SymPlGH.Algorithm.Bands

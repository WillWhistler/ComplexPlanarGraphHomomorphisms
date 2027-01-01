module

public import SymPlGH.Paper.Section14RecordProgramShadedFaceBounds

/-!
# Folds of steps on a content of a face by machines (proof of Lemma 14.23)

A fold over a list of steps, each adding at most three of width and numbers below those of the record, twice a number
of the step and the width (as the cups and the closings do, `cupFace_bounds`, `sbClose_bounds`), keeps the bits of
the records along the way within a fixed quadratic bound of the bits of the input (`faceFoldP_run`). So
`recordFoldP` computes such folds on every input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- The cap of the folds of steps on a content. -/
def faceFoldCap : ℕ := recordBitsK * 1000

theorem pow_bound_aux (N : ℕ) : (N + 1) * (2 ^ (N + 2) + 4 * N + 50) + 2 ^ N + 4 < 2 ^ (3 * N + 10) := by
  have h1 : N + 1 ≤ 2 ^ N := Nat.lt_two_pow_self
  have h2 : 4 * N + 50 ≤ 2 ^ (N + 6) := by
    have : N < 2 ^ N := Nat.lt_two_pow_self
    have e : 2 ^ (N + 6) = 64 * 2 ^ N := by rw [pow_add]; ring
    omega
  have e1 : 2 ^ (N + 2) = 4 * 2 ^ N := by rw [pow_add]; ring
  have e2 : 2 ^ (N + 6) = 64 * 2 ^ N := by rw [pow_add]; ring
  have e3 : 2 ^ (3 * N + 10) = 1024 * (2 ^ N * 2 ^ N * 2 ^ N) := by
    rw [show 3 * N + 10 = N + N + N + 10 by ring, pow_add, pow_add, pow_add]; ring
  have hp : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  rw [e3]
  have : (N + 1) * (2 ^ (N + 2) + 4 * N + 50) ≤ 2 ^ N * (68 * 2 ^ N) := by
    rw [e1]; apply Nat.mul_le_mul h1; omega
  nlinarith

/-- **A fold of steps on a content within the bounds of the cups and the closings is computed by the machine.** -/
theorem faceFoldP_run {X : Type} {eX : BitEncoding X} (step : Program (Record × X) Record (prodBitEncoding recordData eX)
    recordData) (num : X → ℕ) (hnum : ∀ x, num x < 2 ^ eX.size x)
    (hstep : ∀ (Y : ℕ) (r : Record) (x : X), 4 ≤ Y → AllLe Y r.tokens →
      (step.run (r, x)).width ≤ r.width + 3 ∧ AllLe (Y + num x + num x + r.width + 40) (step.run (r, x)).tokens)
    (r : Record) (xs : List X) :
    (recordFoldP step emptyRecord faceFoldCap 2).run (r, xs) = xs.foldl (fun s x => step.run (s, x)) r := by
  set N := (recListBits eX).size (r, xs) with hN
  have hrs : recordData.size r ≤ N := by simp only [hN, recListBits, prodBitEncoding_size]; omega
  have hW₀ : r.width ≤ N + 1 := by have := width_le_size r; omega
  have hlen : xs.length ≤ N := by
    have := length_le_listBitEncodingSize eX xs
    simp only [hN, recListBits, prodBitEncoding_size]; omega
  have htok₀ : AllLe (2 ^ N + 4) r.tokens := fun y hy => by
    have := token_lt_two_pow_size r y hy
    have : 2 ^ recordData.size r ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hrs
    omega
  have hx : ∀ x ∈ xs, num x < 2 ^ N := by
    intro x hxm
    have h1 := elementSize_le_listBitEncodingSize eX hxm
    have h2 : (listBitEncoding eX).size xs ≤ N := by simp only [hN, recListBits, prodBitEncoding_size]; omega
    exact (hnum x).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  set D := 2 ^ (N + 2) + 4 * N + 50 with hD
  have e1 : 2 ^ (N + 2) = 4 * 2 ^ N := by rw [pow_add]; ring
  refine recordFoldP_run_of_inv step emptyRecord faceFoldCap 2 r xs
    (fun n s => s.width ≤ r.width + 3 * n ∧ AllLe (n * D + 2 ^ N + 4) s.tokens) ⟨by omega, htok₀.mono (by omega)⟩ ?_ ?_
  · rintro n s x hn hxm ⟨hw, ht⟩
    obtain ⟨hw', ht'⟩ := hstep _ s x (by omega) ht
    refine ⟨by omega, ht'.mono ?_⟩
    have h1 := hx x hxm
    have h2 : s.width ≤ 4 * N + 1 := by omega
    have h3 : num x + num x + s.width + 40 ≤ D := by rw [hD, e1]; omega
    rw [Nat.succ_mul]
    omega
  · rintro n hn s ⟨hw, ht⟩
    have hY4 : 4 ≤ n * D + 2 ^ N + 4 := by omega
    have hs := recordData_size_le_width s _ hY4 ht
    have hYb : n * D + 2 ^ N + 4 < 2 ^ (3 * N + 10) := by
      have h1 : n * D ≤ (N + 1) * D := Nat.mul_le_mul_right _ (by omega)
      have := pow_bound_aux N
      rw [← hD] at this
      omega
    have hsz : Nat.size (n * D + 2 ^ N + 4) ≤ 3 * N + 10 := Nat.size_le.2 hYb
    have hw2 : 8 * s.width + 16 ≤ 40 * (N + 1) := by omega
    calc recordData.size s ≤ recordBitsK * (8 * s.width + 16) * (Nat.size (n * D + 2 ^ N + 4) + 1) := hs
      _ ≤ recordBitsK * (40 * (N + 1)) * (11 * (N + 1)) := by gcongr; omega
      _ = recordBitsK * 440 * (N + 1) ^ 2 := by ring
      _ ≤ faceFoldCap * ((recListBits eX).size (r, xs) + 1) ^ 2 := by
          rw [← hN]; unfold faceFoldCap; gcongr; norm_num

end SymPlGH.Paper.Section14Record

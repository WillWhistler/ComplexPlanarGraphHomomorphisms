module

public import SymPlGH.Evaluation.Ordinary.Record.StrandCommute

/-!
# States of strand programs: norms, rotations, reduced matrices

A state is a strand program from the empty word. Its squared norm is the value of the state followed
by its mirror (`value_test`). Bending the first legs around to the end with identity cups and caps
rotates the state (`state_rotate`). These are the pieces of the test and comparison templates of the
cap rule (Section 12).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Strand

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2) (σ : K →+* K)

/-- The state of a program from the empty word. -/
def stateOf (S : List (Move K d)) : List (Fin d) → K := run par S start

/-- The start state is the delta state at the empty list. -/
theorem start_eq_delta : (start : List (Fin d) → K) = delta [] := by
  funext w; simp [start, delta]

/-- The value of a program is its kernel between empty lists. -/
theorem value_eq_kern (P : List (Move K d)) : value par P = kern par P [] [] := by
  simp [value, kern, start_eq_delta]

/-- The state of a program is its kernel from the empty list. -/
theorem stateOf_eq_kern (S : List (Move K d)) (y : List (Fin d)) : stateOf par S y = kern par S y [] := by
  simp [stateOf, kern, start_eq_delta]

/-- **The squared norm of a state**: the state followed by its mirror. -/
theorem value_test (S : List (Move K d)) (hS : InRange S 0) :
    value par (S ++ mirror σ S) = ∑ y : Fin (widthOut S 0) → Fin d,
      σ (stateOf par S (List.ofFn y)) * stateOf par S (List.ofFn y) := by
  rw [value_eq_kern, kern_append_eq par S (mirror σ S) [] [] hS rfl]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [kern_mirror par σ S hS [] (List.ofFn y) rfl (by simp), stateOf_eq_kern]

/-! ## Rotation -/

/-- Bend the last leg of a state around to the front. -/
def rot1 (S : List (Move K d)) : List (Move K d) :=
  [Move.cup 0 1] ++ S.map (shiftMove 1) ++ [Move.cap 0 1]

/-- Running the start program gives the sum over `u` of the delta states at `[u, u]`. -/
theorem run_cup0_start : run par [Move.cup (K := K) (d := d) 0 1] start =
    fun w => ∑ u : Fin d, (1 : K) * delta [u, u] w := by
  funext w
  change step par (Move.cup 0 1) start w = _
  simp only [step, one_mul]
  rcases w with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp [delta]
  · simp [delta]
  · simp only [List.length_cons]
    rw [Finset.sum_eq_single a]
    · by_cases hab : b = a
      · subst hab
        by_cases hr : rest = []
        · subst hr; simp [delta, eraseTwo, start, at', Matrix.one_apply]
        · simp [delta, eraseTwo, start, hr]
      · simp [delta, at', hab]
    · intro u _ hu; simp [delta, Ne.symm hu]
    · simp

/-- Running the shift by one of a program `S` in range from `0` on the delta state at `[u, u]`
    gives the state of `S` extended by the leg `u` at both ends. -/
theorem run_shift1_delta (S : List (Move K d)) (hS : InRange S 0) (u : Fin d) :
    run par (S.map (shiftMove 1)) (delta [u, u]) = prefixExt [u] (suffixExt (widthOut S 0) [u] (stateOf par S)) := by
  rw [show ([u, u] : List (Fin d)) = [u] ++ [u] from rfl, delta_append_prefix,
    show (1 : ℕ) = [u].length from rfl, run_prefixExt]
  congr 1
  have e := delta_append (K := K) ([] : List (Fin d)) [u]
  simp only [List.nil_append, List.length_nil] at e
  rw [e, run_suffixExt par S hS, ← start_eq_delta]
  rfl

/-- The state of the rotation `rot1 S` at `B ++ [a]` is the state of `S` at `a :: B`. -/
theorem stateOf_rot1 (S : List (Move K d)) (hS : InRange S 0) (B : List (Fin d)) (a : Fin d)
    (hB : B.length + 1 = widthOut S 0) :
    stateOf par (rot1 S) (B ++ [a]) = stateOf par S (a :: B) := by
  set W := widthOut S 0
  have h2 : run par (S.map (shiftMove 1)) (run par [Move.cup 0 1] start) =
      fun w => ∑ u : Fin d, (1 : K) * prefixExt [u] (suffixExt W [u] (stateOf par S)) w := by
    rw [run_cup0_start, run_sum]
    funext w
    simp only [run_shift1_delta par S hS]
    rfl
  simp only [stateOf, rot1, run_append, h2]
  rw [show ∀ ψ : List (Fin d) → K, run par [Move.cap (K := K) (d := d) 0 1] ψ = step par (Move.cap 0 1) ψ
    from fun _ => rfl]
  simp only [step, Nat.zero_le, ↓reduceIte, Matrix.one_apply, one_mul]
  have hin : ∀ x y : Fin d, insertTwo (B ++ [a]) 0 x y = x :: y :: (B ++ [a]) := by
    intro x y; simp [insertTwo]
  simp only [hin]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, prefixExt, suffixExt, List.length_singleton]
        have hl : (a :: (B ++ [a])).length = W + [a].length := by simp; omega
        have hd : (a :: (B ++ [a])).drop W = [a] := by
          rw [show a :: (B ++ [a]) = (a :: B) ++ [a] by simp, List.drop_left' (by simp; omega)]
        have ht : (a :: (B ++ [a])).take W = a :: B := by
          rw [show a :: (B ++ [a]) = (a :: B) ++ [a] by simp, List.take_left' (by simp; omega)]
        simp [hl, hd, ht]
      · intro u _ hu; simp [prefixExt, Ne.symm hu]
      · simp
    · intro y _ hy; simp [hy]
    · simp
  · intro x _ hx
    have hz : ∀ (y u : Fin d), prefixExt [u] (suffixExt W [u] (run par S start)) (x :: y :: (B ++ [a])) = 0 := by
      intro y u
      have hd : (y :: (B ++ [a])).drop W = [a] := by
        rw [show y :: (B ++ [a]) = (y :: B) ++ [a] by simp, List.drop_left' (by simp; omega)]
      simp only [prefixExt, suffixExt, List.length_singleton]
      by_cases hu : u = x
      · subst hu; simp [hd, Ne.symm hx]
      · simp [Ne.symm hu]
    simp [hz]
  · simp

/-! ## Insertion of a state -/

/-- A shifted program in range on the shifted width. -/
theorem inRange_map_shift : ∀ (P : List (Move K d)) (L p s : ℕ), InRange P L →
    InRange (P.map (shiftMove p)) (p + L + s) ∧ widthOut (P.map (shiftMove p)) (p + L + s) = p + widthOut P L + s
  | [], _, _, _, _ => ⟨trivial, rfl⟩
  | m :: P, L, p, s, ⟨hm, hP⟩ => by
    have hw : widthAfter (shiftMove p m) (p + L + s) = p + widthAfter m L + s := by
      cases m <;> simp only [shiftMove, widthAfter, MoveInRange] at hm ⊢ <;> omega
    have hm' : MoveInRange (shiftMove p m) (p + L + s) := by
      cases m <;> simp only [shiftMove, MoveInRange] at hm ⊢ <;> omega
    obtain ⟨h1, h2⟩ := inRange_map_shift P (widthAfter m L) p s hP
    refine ⟨⟨hm', ?_⟩, ?_⟩
    · rw [hw]; exact h1
    · change widthOut (P.map (shiftMove p)) (widthAfter (shiftMove p m) (p + L + s)) = _
      rw [hw, h2]; rfl

/-- A sum over tuples restricted to one list. -/
theorem sum_ofFn_ite (v : List (Fin d)) (n : ℕ) (g : List (Fin d) → K) :
    ∑ z : Fin n → Fin d, (if List.ofFn z = v then g (List.ofFn z) else 0) = if v.length = n then g v else 0 := by
  by_cases hv : v.length = n
  · subst hv
    rw [Finset.sum_eq_single (fun j => v.get j)]
    · simp
    · intro z _ hz
      have : List.ofFn z ≠ v := fun h => hz (List.ofFn_injective (h.trans (List.ofFn_get v).symm))
      simp [this]
    · simp
  · simp only [hv, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    have : List.ofFn z ≠ v := fun h => hv (by rw [← h]; simp)
    simp [this]

/-- Running a program on a supported state is summing the kernel against it. -/
theorem run_eq_sum_kern (P : List (Move K d)) {L : ℕ} (Ψ : List (Fin d) → K) (hΨ : SupportedOn Ψ L) :
    run par P Ψ = fun y => ∑ x : Fin L → Fin d, kern par P y (List.ofFn x) * Ψ (List.ofFn x) := by
  conv_lhs => rw [eq_sum_delta Ψ (M := L) (fun w hw => by by_contra h; exact hw (hΨ w h)), run_sum]
  funext y
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- The kernel of a program in range from zero on a word with a suffix. -/
theorem kern_state_suffix (Q : List (Move K d)) (hQ : InRange Q 0) (y x : List (Fin d)) :
    kern par Q y x = suffixExt (widthOut Q 0) x (stateOf par Q) y := by
  have e := delta_append (K := K) ([] : List (Fin d)) x
  simp only [List.nil_append, List.length_nil] at e
  rw [kern, e, run_suffixExt par Q hQ, ← start_eq_delta]
  rfl

/-- **The kernel of a state inserted at the slot `i`.** -/
theorem kern_insert (Q : List (Move K d)) (hQ : InRange Q 0) (i : ℕ) (x y : List (Fin d)) (hx : i ≤ x.length) :
    kern par (Q.map (shiftMove i)) y x =
      if y.take i = x.take i ∧ y.length = x.length + widthOut Q 0 ∧ (y.drop i).drop (widthOut Q 0) = x.drop i
      then stateOf par Q ((y.drop i).take (widthOut Q 0)) else 0 := by
  by_cases hy : i ≤ y.length
  · have hx1 : (x.take i).length = i := by simp; omega
    have hy1 : (y.take i).length = i := by simp; omega
    have e := kern_tensor par [] Q (x.take i) (x.drop i) (y.take i) (y.drop i) trivial (by rw [hy1, hx1]; rfl)
    simp only [List.nil_append, List.take_append_drop, hy1] at e
    rw [e, kern_state_suffix par Q hQ]
    have hk : kern par ([] : List (Move K d)) (y.take i) (x.take i) = if y.take i = x.take i then 1 else 0 := by
      simp [kern, run, delta]
    rw [hk]
    simp only [suffixExt]
    by_cases h1 : y.take i = x.take i
    · have hl : (y.drop i).length = widthOut Q 0 + (x.drop i).length ↔ y.length = x.length + widthOut Q 0 := by
        simp only [List.length_drop]; omega
      simp only [h1, true_and, ↓reduceIte, one_mul, hl]
    · simp [h1]
  · have h0 : kern par (Q.map (shiftMove i)) y x = 0 := by
      by_contra h
      have hs := run_supportedOn par (Q.map (shiftMove i)) (delta_supportedOn (K := K) x) y h
      have := (inRange_map_shift Q 0 i (x.length - i) hQ).2
      rw [show i + 0 + (x.length - i) = x.length by omega] at this
      rw [this] at hs
      omega
    rw [h0]
    split_ifs with h
    · omega
    · rfl

/-! ## Rotations -/

/-- The rotation by one leg of a program in range is in range. -/
theorem rot1_range (S : List (Move K d)) (hS : InRange S 0) (hW : 1 ≤ widthOut S 0) :
    InRange (rot1 S) 0 ∧ widthOut (rot1 S) 0 = widthOut S 0 := by
  obtain ⟨h1, h2⟩ := inRange_map_shift S 0 1 1 hS
  have hc : InRange [Move.cup (K := K) (d := d) 0 1] 0 := ⟨by simp [MoveInRange], trivial⟩
  have hcw : widthOut [Move.cup (K := K) (d := d) 0 1] 0 = 1 + 0 + 1 := rfl
  have hA := inRange_append _ _ _ hc (by rw [hcw]; exact h1)
  have hAw : widthOut ([Move.cup (K := K) (d := d) 0 1] ++ S.map (shiftMove 1)) 0 = 1 + widthOut S 0 + 1 := by
    rw [widthOut_append, hcw, h2]
  refine ⟨inRange_append _ _ _ hA ?_, ?_⟩
  · rw [hAw]; exact ⟨by simp only [MoveInRange]; omega, trivial⟩
  · rw [rot1, widthOut_append, hAw]; simp only [widthOut, widthAfter]; omega

/-- Rotate a state: its first `k` legs become its last. -/
def rotate (k : ℕ) (S : List (Move K d)) : List (Move K d) := rot1^[k] S

/-- Rotations of a program in range are in range with the same width. -/
theorem rotate_range (S : List (Move K d)) (hS : InRange S 0) (hW : 1 ≤ widthOut S 0) :
    ∀ k, InRange (rotate k S) 0 ∧ widthOut (rotate k S) 0 = widthOut S 0
  | 0 => ⟨hS, rfl⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := rotate_range S hS hW k
    rw [rotate, Function.iterate_succ_apply', ← rotate]
    obtain ⟨h3, h4⟩ := rot1_range (rotate k S) h1 (by rw [h2]; exact hW)
    exact ⟨h3, h4.trans h2⟩

/-- **The state of a rotation.** -/
theorem stateOf_rotate (S : List (Move K d)) (hS : InRange S 0) :
    ∀ (k : ℕ) (B A : List (Fin d)), A.length = k → B.length + k = widthOut S 0 →
      stateOf par (rotate k S) (B ++ A) = stateOf par S (A ++ B)
  | 0, B, A, hA, _ => by
    rw [List.length_eq_zero_iff] at hA; subst hA; simp [rotate]
  | k + 1, B, A, hA, hB => by
    obtain ⟨A', a, rfl⟩ : ∃ A' a, A = A' ++ [a] := by
      rcases List.eq_nil_or_concat A with h | ⟨L, b, h⟩
      · subst h; simp at hA
      · exact ⟨L, b, by rw [h, List.concat_eq_append]⟩
    simp only [List.length_append, List.length_singleton] at hA
    obtain ⟨h1, h2⟩ := rotate_range S hS (by omega) k
    rw [rotate, Function.iterate_succ_apply', ← rotate, ← List.append_assoc,
      stateOf_rot1 par _ h1 _ a (by rw [h2]; simp; omega)]
    rw [show a :: (B ++ A') = (a :: B) ++ A' from rfl,
      stateOf_rotate S hS k (a :: B) A' (by omega) (by simp; omega)]
    simp

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord

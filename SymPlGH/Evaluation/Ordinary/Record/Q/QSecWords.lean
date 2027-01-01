module

public import SymPlGH.Evaluation.Ordinary.Record.QXPaths
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitAtoms
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelFrames

/-!
# The sector law from the sectors at the positions of the words

Section 17 (Clifford summands; the sectors of the ports of an atom differ by
fixed shifts), Lemma 17.27 (Clifford summands).

A letter carries one sector `rdS` on each of its slots (`secRdOf`). The offsets of the slots of a word are the offsets of
its positions of type `X` repeated over their slots, none elsewhere (`offW`, `xOff`, `wordOff`). The sector law holds
for matrix parts whose nonzero entries have the twist plus the offset as sector at every position of type `X`, and the
twist zero when no position is of type `X` (`secLaw_of_words`). The sectors at the positions of a word are read
through a frame along a label path whose entries relate the sectors of the two sides (`posSec_of_wordFrame`), and a
nonzero entry of a product of a frame, a matrix and the adjoint of a frame comes from a nonzero entry of the matrix
(`exists_of_conj_mul_ne`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record Matrix
open scoped BigOperators

section Words

variable {n : ℕ} (nb : Fin n → ℕ) (isX : Fin n → Prop) [DecidablePred isX]

/-- **The offsets of the slots of a word** from offsets `f` of its positions, numbered from `k`. -/
def offW (f : ℕ → Option (Fin 2)) : List (Fin n) → ℕ → List (Option (Fin 2))
  | [], _ => []
  | x :: w, k => List.replicate (nb x) (f k) ++ offW f w (k + 1)

/-- The offset of a position of a word: `δ` at a position of type `X`, none elsewhere. -/
def xOff (w : List (Fin n)) (δ : ℕ → Fin 2) (m : ℕ) : Option (Fin 2) :=
  if h : m < w.length then (if isX (w[m]'h) then some (δ m) else none) else none

/-- **The offsets of the slots of a word** at the offsets `δ` of its positions of type `X`. -/
def wordOff (w : List (Fin n)) (δ : ℕ → Fin 2) : List (Option (Fin 2)) := offW nb (xOff isX w δ) w 0

/-- The sector reads of a letter: its sector on every slot. -/
def secRdOf {dS : Fin n → ℕ} (rdS : ∀ x, Fin (dS x) → Fin 2) : ∀ x, Fin (dS x) → Fin (nb x) → Fin 2 :=
  fun x c _ => rdS x c

variable {dS : Fin n → ℕ} (rdS : ∀ x, Fin (dS x) → Fin 2)

/-- **The sectors at the positions of type `X`** of a coordinate of a word are the twist plus the offsets. -/
def SecAt (w : List (Fin n)) (o : WordIdx dS w) (δ : ℕ → Fin 2) (τ : Fin 2) : Prop :=
  ∀ m (hm : m < w.length), isX (w[m]'hm) → posSec rdS w m o = τ + δ m

/-- No position of a word is of type `X`. -/
def NoX (w : List (Fin n)) : Prop := ∀ m (hm : m < w.length), ¬ isX (w[m]'hm)

/-- A constant relation between a map and a replicate. -/
theorem forall₂_map_const_replicate {α β γ : Type} (R : β → γ → Prop) (c : β) (d : γ) (h : R c d) :
    ∀ l : List α, List.Forall₂ R (l.map fun _ => c) (List.replicate l.length d)
  | [] => List.Forall₂.nil
  | _ :: l => List.Forall₂.cons h (forall₂_map_const_replicate R c d h l)

/-- The offsets of a word are related to the twist at each bit. -/
theorem forall₂_offW (τ : Fin 2) (f : ℕ → Option (Fin 2)) :
    ∀ (w : List (Fin n)) (k : ℕ) (o : WordIdx dS w),
      (∀ m (_ : m < w.length) g, f (k + m) = some g → posSec rdS w m o = τ + g) →
      List.Forall₂ (fun s f => ∀ g, f = some g → s = τ + g)
        ((wordBitList nb w).map (wordRead nb (secRdOf nb rdS) w o)) (offW nb f w k)
  | [], _, _, _ => List.Forall₂.nil
  | x :: w, k, o, h => by
    rw [wordBitList, offW, List.map_append, List.map_map, List.map_map]
    refine List.rel_append ?_ (forall₂_offW τ f w (k + 1) o.2 fun m hm g hg => ?_)
    · have hR : ∀ g, f k = some g → rdS x o.1 = τ + g := fun g hg => h 0 (by simp) g (by simpa using hg)
      have := forall₂_map_const_replicate (fun s f => ∀ g, f = some g → s = τ + g) (rdS x o.1) (f k) hR
        (List.finRange (nb x))
      rw [List.length_finRange] at this
      exact this
    · exact h (m + 1) (by simpa using hm) g (by rw [← hg]; congr 1; omega)

/-- Offsets all `none` give no condition. -/
theorem none_of_offW (f : ℕ → Option (Fin 2)) : ∀ (w : List (Fin n)) (k : ℕ),
    (∀ g ∈ offW nb f w k, g = none) → ∀ m (hm : m < w.length), nb (w[m]'hm) ≠ 0 → f (k + m) = none
  | [], _, _, _, hm, _ => absurd hm (by simp)
  | x :: w, k, h, 0, _, hn => by
    obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact h _ (List.mem_append_left _ (by simp only [List.getElem_cons_zero] at hc; rw [hc]; simp))
  | x :: w, k, h, m + 1, hm, hn => by
    have := none_of_offW f w (k + 1) (fun g hg => h g (List.mem_append_right _ hg)) m (by simpa using hm) hn
    rw [← this]; congr 1; omega

variable {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K]

/-- A word whose offsets are all `none` has no odd letter. -/
theorem noX_of_offW (hnbX : ∀ x, isX x → nb x ≠ 0) (w : List (Fin n)) (δ : ℕ → Fin 2)
    (h : ∀ g ∈ wordOff nb isX w δ, g = none) : NoX isX w := by
  intro m hm hx
  have := none_of_offW nb (xOff isX w δ) w 0 h m hm (hnbX _ hx)
  simp [xOff, hm, hx] at this

include rdS in
/-- **The sector law from the sectors at the positions** (Lemma 17.27, Clifford summands): when every nonzero entry of
the matrix part of an atom has the twist plus the offset as sector at every position of type `X` of its words, and the
twist zero when no position is of type `X`, the matrix parts satisfy the sector law at the offsets of the words. -/
theorem secLaw_of_words (hnbX : ∀ x, isX x → nb x ≠ 0)
    (M₀ : ∀ a, Fin 2 → Matrix (WordIdx dS (out a)) (WordIdx dS (inp a)) K) (δo δi : A → ℕ → Fin 2)
    (h : ∀ a τ o i, M₀ a τ o i ≠ 0 → SecAt isX rdS (out a) o (δo a) τ ∧ SecAt isX rdS (inp a) i (δi a) τ ∧
      (NoX isX (out a) → NoX isX (inp a) → τ = 0)) :
    SecLaw nb (secRdOf nb rdS) (fun a => wordOff nb isX (out a) (δo a) ++ wordOff nb isX (inp a) (δi a)) M₀ := by
  intro a τ o i hne
  obtain ⟨ho, hi, h0⟩ := h a τ o i hne
  refine ⟨List.rel_append ?_ ?_, fun hn => ?_⟩
  · refine forall₂_offW nb rdS τ _ (out a) 0 o fun m hm g hg => ?_
    simp only [xOff, Nat.zero_add, hm, ↓reduceDIte] at hg
    split_ifs at hg with hx
    · cases hg; exact ho m hm hx
  · refine forall₂_offW nb rdS τ _ (inp a) 0 i fun m hm g hg => ?_
    simp only [xOff, Nat.zero_add, hm, ↓reduceDIte] at hg
    split_ifs at hg with hx
    · cases hg; exact hi m hm hx
  · exact h0 (noX_of_offW nb isX hnbX _ _ fun g hg => hn g (List.mem_append_left _ hg))
      (noX_of_offW nb isX hnbX _ _ fun g hg => hn g (List.mem_append_right _ hg))

end Words

section Frames

variable {n : ℕ} {Λ : Type} {dS dP : Fin n → ℕ} {K : Type} [CommRing K] [NoZeroDivisors K]
  (W : ∀ x (_ _ : Λ), Matrix (Fin (dS x)) (Fin (dP x)) K) (rdS : ∀ x, Fin (dS x) → Fin 2)
  (sec : ∀ x, Fin (dP x) → Fin 2)

/-- **The sectors along a frame** (Section 17): a nonzero
entry of the frame of a word along a label path has the sectors of its two sides at every position, when the frames of
the letters do. -/
theorem posSec_of_wordFrame (hW : ∀ x l l' c t, W x l l' c t ≠ 0 → rdS x c = sec x t) :
    ∀ (w : List (Fin n)) (p : Path Λ w) (o : WordIdx dS w) (j : WordIdx dP w), wordFrame W w p o j ≠ 0 →
      ∀ m, posSec rdS w m o = posSec sec w m j
  | [], _, _, _, _, _ => rfl
  | x :: w, p, o, j, h, m => by
    have h' : W x (p 0) (p (Fin.succ 0)) o.1 j.1 ≠ 0 ∧ wordFrame W w (fun t => p t.succ) o.2 j.2 ≠ 0 :=
      mul_ne_zero_iff.mp h
    cases m with
    | zero => exact hW _ _ _ _ _ h'.1
    | succ m => exact posSec_of_wordFrame hW w _ o.2 j.2 h'.2 m

end Frames

section Conj

/-- A nonzero entry of `X * B * Yᴴ` comes from nonzero entries of the three factors. -/
theorem exists_of_conj_mul_ne {α β γ δ : Type} [Fintype β] [Fintype γ] (X : Matrix α β ℂ) (B : Matrix β γ ℂ)
    (Y : Matrix δ γ ℂ) (o : α) (i : δ) (h : (X * B * Yᴴ) o i ≠ 0) :
    ∃ j i', X o j ≠ 0 ∧ B j i' ≠ 0 ∧ Y i i' ≠ 0 := by
  classical
  rw [Matrix.mul_apply] at h
  obtain ⟨i', -, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.mul_apply] at hi'
  have h1 : (∑ j, X o j * B j i') ≠ 0 := left_ne_zero_of_mul hi'
  have h2 : Yᴴ i' i ≠ 0 := right_ne_zero_of_mul hi'
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  refine ⟨j, i', left_ne_zero_of_mul hj, right_ne_zero_of_mul hj, fun h0 => h2 ?_⟩
  rw [Matrix.conjTranspose_apply, h0, star_zero]

end Conj

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

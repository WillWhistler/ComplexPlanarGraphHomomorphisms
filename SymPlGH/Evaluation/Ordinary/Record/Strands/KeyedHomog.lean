module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedLetters
public import SymPlGH.Evaluation.Ordinary.Record.StrandRun

/-!
# Homogeneous letters read off by keys and the parities of the index slots

See Lemma 17.27.

A letter read off from a block by keys is homogeneous of a shift when every nonzero entry of the block joins, at the
positions of the letter, an output index and an input index whose parities differ by the shift: the support letter
(`homogMat_suppMat`), the coefficient letter (`homogMat_keyMat`), the letters read off by one key
(`homogMat_keyLetters`) and by a set of keys (`homogMat_keySetLetters`), whose slices keep the support of the
block; when all nonzero entries have the same sum of parities at the positions of a letter, the letter is
homogeneous of that sum (`keyShift`, `homogMat_keyLetters_shift`, `homogMat_keySetLetters_shift`). Parities of the index
slots with prescribed values on the range of an embedding avoiding a reserved index of parity zero exist
(`exists_slotPar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open scoped BigOperators
open Strand

section Homog

variable {S O I : Type} {n m : ℕ} [NeZero n] {K : Type} [Field K] (κ : K →+* ℂ) (parI : Fin n → ZMod 2)

/-- **The support letter of a block is homogeneous** when the nonzero entries join indices whose parities differ by the
shift. -/
theorem homogMat_suppMat (B : O → I → ℂ) (kR kC : O → I → Fin n) (s : ZMod 2)
    (h : ∀ o i, B o i ≠ 0 → parI (kR o i) = parI (kC o i) + s) : HomogMat parI (suppMat (K := K) B kR kC) s := by
  intro x y hyx
  obtain ⟨o, i, hne, rfl, rfl⟩ := suppMat_ne_zero hyx
  exact h o i hne

/-- **The coefficient letter of a block is homogeneous** when the nonzero entries join indices whose parities differ by
the shift. -/
theorem homogMat_keyMat (B : O → I → ℂ) (kR kC : O → I → Fin n) (s : ZMod 2)
    (h : ∀ o i, B o i ≠ 0 → parI (kR o i) = parI (kC o i) + s) : HomogMat parI (keyMat κ B kR kC) s := by
  classical
  intro x y hyx
  unfold keyMat at hyx
  rw [Matrix.of_apply] at hyx
  split_ifs at hyx with hp
  · obtain ⟨hne, h1, h2⟩ := hp.choose_spec
    have e := h _ _ hne
    rw [h1, h2] at e
    exact e
  · exact absurd rfl hyx

/-- **A letter read off by one key is homogeneous** when the nonzero entries of the block join, at its positions,
indices whose parities differ by the shift. -/
theorem homogMat_keyLetters (pos : Fin m → S → S → Fin n × Fin n) (c : Fin m) (B : O → I → ℂ) (sO : O → S)
    (sI : I → S) (j : Fin m) (s : ZMod 2)
    (h : ∀ o i, B o i ≠ 0 → parI (pos j (sO o) (sI i)).1 = parI (pos j (sO o) (sI i)).2 + s) :
    HomogMat parI (keyLetters κ pos c B sO sI j) s := by
  unfold keyLetters
  split_ifs
  · exact homogMat_keyMat κ parI _ _ _ s h
  · exact homogMat_suppMat parI _ _ _ s h

/-- **A letter read off by a set of keys is homogeneous** when the nonzero entries of the block join, at its positions,
indices whose parities differ by the shift. -/
theorem homogMat_keySetLetters (key : Fin m → Prop) (c : Fin m) (r : Fin m → Fin n × Fin n)
    (pos : Fin m → S → S → Fin n × Fin n) (B : O → I → ℂ) (sO : O → S) (sI : I → S) (j : Fin m) (s : ZMod 2)
    (h : ∀ o i, B o i ≠ 0 → parI (pos j (sO o) (sI i)).1 = parI (pos j (sO o) (sI i)).2 + s) :
    HomogMat parI (keySetLetters κ key c r pos B sO sI j) s := by
  classical
  unfold keySetLetters
  split_ifs with hc hk
  · subst hc
    exact homogMat_keyMat κ parI _ _ _ s fun o i hne => h o i (keySlice_ne_zero hne).1
  · intro x y hyx
    rw [Matrix.smul_apply, smul_eq_mul] at hyx
    exact homogMat_keyMat κ parI _ _ _ s (fun o i hne => h o i (keySlice_ne_zero hne).1) x y
      (right_ne_zero_of_mul hyx)
  · exact homogMat_suppMat parI _ _ _ s h

open Classical in
/-- **The shift of a letter read off by keys**: the sum of the parities of the output and the input index at the
positions of the letter of one nonzero entry of the block, zero when the block vanishes. -/
def keyShift (pos : Fin m → S → S → Fin n × Fin n) (B : O → I → ℂ) (sO : O → S) (sI : I → S) (j : Fin m) :
    ZMod 2 :=
  if h : ∃ o i, B o i ≠ 0 then
    parI (pos j (sO h.choose) (sI h.choose_spec.choose)).1 + parI (pos j (sO h.choose) (sI h.choose_spec.choose)).2
  else 0

/-- When all nonzero entries of a block join indices whose parities have the same sum at the positions of a letter,
every nonzero entry joins indices whose parities differ by the shift of the letter. -/
theorem keyShift_spec (pos : Fin m → S → S → Fin n × Fin n) (B : O → I → ℂ) (sO : O → S) (sI : I → S) (j : Fin m)
    (h : ∀ o i o' i', B o i ≠ 0 → B o' i' ≠ 0 →
      parI (pos j (sO o) (sI i)).1 + parI (pos j (sO o) (sI i)).2 =
        parI (pos j (sO o') (sI i')).1 + parI (pos j (sO o') (sI i')).2)
    (o : O) (i : I) (hne : B o i ≠ 0) :
    parI (pos j (sO o) (sI i)).1 = parI (pos j (sO o) (sI i)).2 + keyShift parI pos B sO sI j := by
  classical
  have hex : ∃ o i, B o i ≠ 0 := ⟨o, i, hne⟩
  have e := h o i _ _ hne hex.choose_spec.choose_spec
  unfold keyShift
  rw [dite_eq_left hex, ← e]
  have k : ∀ a b : ZMod 2, a = b + (a + b) := by decide
  exact k _ _

/-- **A letter read off by one key is homogeneous of its shift** when all nonzero entries of the block join indices
whose parities have the same sum at its positions. -/
theorem homogMat_keyLetters_shift (pos : Fin m → S → S → Fin n × Fin n) (c : Fin m) (B : O → I → ℂ) (sO : O → S)
    (sI : I → S) (j : Fin m)
    (h : ∀ o i o' i', B o i ≠ 0 → B o' i' ≠ 0 →
      parI (pos j (sO o) (sI i)).1 + parI (pos j (sO o) (sI i)).2 =
        parI (pos j (sO o') (sI i')).1 + parI (pos j (sO o') (sI i')).2) :
    HomogMat parI (keyLetters κ pos c B sO sI j) (keyShift parI pos B sO sI j) :=
  homogMat_keyLetters κ parI pos c B sO sI j _ (keyShift_spec parI pos B sO sI j h)

/-- **A letter read off by a set of keys is homogeneous of its shift** when all nonzero entries of the block join
indices whose parities have the same sum at its positions. -/
theorem homogMat_keySetLetters_shift (key : Fin m → Prop) (c : Fin m) (r : Fin m → Fin n × Fin n)
    (pos : Fin m → S → S → Fin n × Fin n) (B : O → I → ℂ) (sO : O → S) (sI : I → S) (j : Fin m)
    (h : ∀ o i o' i', B o i ≠ 0 → B o' i' ≠ 0 →
      parI (pos j (sO o) (sI i)).1 + parI (pos j (sO o) (sI i)).2 =
        parI (pos j (sO o') (sI i')).1 + parI (pos j (sO o') (sI i')).2) :
    HomogMat parI (keySetLetters κ key c r pos B sO sI j) (keyShift parI pos B sO sI j) :=
  homogMat_keySetLetters κ parI key c r pos B sO sI j _ (keyShift_spec parI pos B sO sI j h)

end Homog

section SlotPar

variable {n : ℕ} {α : Type}

open Classical in
/-- **Parities of the index slots with prescribed values on the range of an embedding** (Lemma 17.27): for an
embedding avoiding the index zero (the encodings of the slots put together over a sum of types), parities of the
indices that take the prescribed values on its range and vanish at zero. -/
theorem exists_slotPar [NeZero n] (E : α ↪ Fin n) (f : α → ZMod 2) (h0 : ∀ a, E a ≠ 0) :
    ∃ parI : Fin n → ZMod 2, parI 0 = 0 ∧ ∀ a, parI (E a) = f a := by
  refine ⟨fun x => if h : ∃ a, E a = x then f h.choose else 0, ?_, fun a => ?_⟩
  · exact dite_eq_right fun ⟨a, ha⟩ => h0 a ha
  · have h : ∃ a', E a' = E a := ⟨a, rfl⟩
    show (if h : ∃ a', E a' = E a then f h.choose else 0) = f a
    rw [dite_eq_left h, E.injective h.choose_spec]

end SlotPar

end SymPlGH.Evaluation.Ordinary.TypedRecord

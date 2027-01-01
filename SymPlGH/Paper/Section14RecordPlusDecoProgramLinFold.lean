module

public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Encoding.List
public import SymPlGH.Encoding.Product
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Folds whose steps grow their state by at most the size of their entry

A fold whose step enlarges the encoded state by at most `a · |x| + b` at the entry `x` has every intermediate state
bounded linearly in its input (`foldl_size_le`), and is a program on every input (`linFold`, `linFold_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

theorem listBitEncoding_size_cons' {α : Type} (e : BitEncoding α) (x : α) (l : List α) :
    (listBitEncoding e).size (x :: l) = (listBitEncoding e).size l + 2 * (e.size x + 1) := by
  rw [listBitEncoding_size, listBitEncoding_size]
  simp only [listEncodingTokenCount]
  ring

theorem listBitEncoding_size_append_le {α : Type} (e : BitEncoding α) (l r : List α) :
    (listBitEncoding e).size l ≤ (listBitEncoding e).size (l ++ r) := by
  induction r generalizing l with
  | nil => simp
  | cons x r ih =>
      have := ih (l ++ [x])
      have h2 : (listBitEncoding e).size (l ++ [x]) + 2 = (listBitEncoding e).size l +
          (listBitEncoding e).size [x] := listBitEncoding_size_append e l [x]
      have h3 : (listBitEncoding e).size [x] = (listBitEncoding e).size [] + 2 * (e.size x + 1) :=
        listBitEncoding_size_cons' e x []
      simp only [List.append_assoc, List.singleton_append] at this
      omega

theorem lsize_nil {α : Type} (e : BitEncoding α) : (listBitEncoding e).size [] = 2 := by
  simp [listBitEncoding_size, listEncodingTokenCount]

theorem lsize_snoc {α : Type} (e : BitEncoding α) (l : List α) (x : α) :
    (listBitEncoding e).size (l ++ [x]) = (listBitEncoding e).size l + 2 * (e.size x + 1) := by
  have h := listBitEncoding_size_append e l [x]
  rw [listBitEncoding_size_cons', lsize_nil] at h
  omega

theorem lsize_append_le {α : Type} (e : BitEncoding α) (l m : List α) :
    (listBitEncoding e).size (l ++ m) ≤ (listBitEncoding e).size l + (listBitEncoding e).size m := by
  have h := listBitEncoding_size_append e l m
  omega

theorem lsize_singleton {α : Type} (e : BitEncoding α) (x : α) :
    (listBitEncoding e).size [x] = 2 * e.size x + 4 := by
  rw [listBitEncoding_size_cons', lsize_nil]; ring

theorem lsize_getD_le (l : List ℕ) (i : ℕ) :
    natBitEncoding.size (l.getD i 0) ≤ (listBitEncoding natBitEncoding).size l := by
  induction l generalizing i with
  | nil => rw [natBitEncoding_size_eq_natSize]; simp [listBitEncoding_size, listEncodingTokenCount]
  | cons x l ih =>
      rw [listBitEncoding_size_cons']
      cases i with
      | zero => simp; omega
      | succ i => have := ih i; simp only [List.getD_cons_succ]; omega

variable {S E : Type} (SE : BitEncoding S) (EE : BitEncoding E)

/-- **A fold whose steps grow the state by at most `a · |x| + b` stays within its input.** -/
theorem foldl_size_le (f : S → E → S) (a b : ℕ) (h : ∀ s x, SE.size (f s x) ≤ SE.size s + a * EE.size x + b) :
    ∀ (s : S) (xs : List E), SE.size (xs.foldl f s) ≤ SE.size s + (a + b) * (listBitEncoding EE).size xs
  | s, [] => by simp
  | s, x :: xs => by
      rw [List.foldl_cons, listBitEncoding_size_cons']
      have h1 := foldl_size_le f a b h (f s x) xs
      have h2 := h s x
      nlinarith

/-- **A fold whose steps grow the state by at most `a · |x| + b`**, as a program. -/
def linFold (client : Program (S × E) S (prodBitEncoding SE EE) SE) (a b : ℕ)
    (h : ∀ s x, SE.size (client.run (s, x)) ≤ SE.size s + a * EE.size x + b) :
    Program (S × List E) S (prodBitEncoding SE (listBitEncoding EE)) SE :=
  threadedListFold SE EE client (a + b + 1) 1 (by
    intro initial entries consumed remaining hsplit
    rw [monomialMajorant_eval, pow_one]
    have hf := foldl_size_le SE EE (fun s x => client.run (s, x)) a b h initial consumed
    have hc : (listBitEncoding EE).size consumed ≤ (listBitEncoding EE).size entries := by
      rw [hsplit]; exact listBitEncoding_size_append_le EE consumed remaining
    have hin : (inputEncoding SE EE).size (initial, entries) = 2 * SE.size initial + 1 +
        (listBitEncoding EE).size entries := prodBitEncoding_size _ _ _
    unfold stateAfter
    rw [hin]
    nlinarith)

@[simp] theorem linFold_run (client : Program (S × E) S (prodBitEncoding SE EE) SE) (a b : ℕ)
    (h : ∀ s x, SE.size (client.run (s, x)) ≤ SE.size s + a * EE.size x + b) (s : S) (xs : List E) :
    (linFold SE EE client a b h).run (s, xs) = xs.foldl (fun s x => client.run (s, x)) s := rfl

end SymPlGH.Paper.Section14Record

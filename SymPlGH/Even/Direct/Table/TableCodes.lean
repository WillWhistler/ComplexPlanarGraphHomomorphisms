module

public import SymPlGH.Even.Direct.EntrancePacketLetter

/-!
# The code passages of the table, letter by letter

See Lemma 14.24. The letters of the table are numbered by an
injective map of a finite set of keys (Theorem 14.1). A code passage is given on each key by its
blocks through the letter; the blocks of the dual letter are the mates (Theorem 14.1: the genuine
cups are natural for every passage and its mate). The magic laws, proved key by key, hold for the
whole table.

* `codeBlocks`: the blocks of the table from blocks on keys, oriented by `orientedPass`, zero off
  the numbered letters.
* `magic_codeBlocks`: magic blocks on every key give `MagicBlocks` on the numbered letters, both
  orientations.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open scoped BigOperators

variable {K' : Type} [Field K'] [StarRing K'] {Key : Type}

open Classical in
/-- **The code blocks of the table** (Lemma 14.24): at a numbered letter the blocks of its
key, read through the dual orientation as mates; zero at every other letter. -/
def codeBlocks (index : Key → ℕ) (B : Key → ℕ → ℕ → ℕ → ℕ → K') : Blocks K' := fun x j i a c =>
  if h : ∃ k, index k = x.1 then orientedPass (B h.choose) x.2 j i a c else 0

omit [StarRing K'] in
/-- The code block at an indexed key is the oriented pass of the key. -/
theorem codeBlocks_index (index : Key → ℕ) (inj : Function.Injective index) (B : Key → ℕ → ℕ → ℕ → ℕ → K')
    (k : Key) (o : Bool) : codeBlocks index B (index k, o) = orientedPass (B k) o := by
  have h : ∃ k', index k' = index k := ⟨k, rfl⟩
  funext j i a c
  simp only [codeBlocks, dite_eq_left h]
  rw [inj h.choose_spec]

/-- **The magic laws of the code blocks** (Lemma 14.24): if the blocks of every key form a magic
array on its letter, the table blocks are magic on every numbered letter. -/
theorem magic_codeBlocks (index : Key → ℕ) (inj : Function.Injective index) (dim : ℕ → ℕ) (letters : List ℕ)
    (onKeys : ∀ x ∈ letters, ∃ k, index k = x) (n : ℕ) (B : Key → ℕ → ℕ → ℕ → ℕ → K')
    (magic : ∀ k, MagicBlocks (fun _ => dim (index k)) [0] n (fun _ => B k)) :
    MagicBlocks dim letters n (codeBlocks index B) := by
  apply MagicBlocks.ofLetter
  intro x hx
  obtain ⟨k, hk⟩ := onKeys x.1 hx
  obtain ⟨y, o⟩ := x
  simp only at hk
  subst hk
  rw [codeBlocks_index index inj B k o]
  cases o
  · exact magic k
  · have M := (magic k).mate
    convert M using 2
    funext j i a c
    simp [orientedPass]

end SymPlGH.Record.Direct

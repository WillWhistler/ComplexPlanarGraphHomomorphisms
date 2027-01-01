module

public import SymPlGH.Even.Direct.Table.TableCodeFamily

/-!
# The letters of the replay table, numbered by keys

Lemma 14.24. The old
letters of the replay table are the letters of a finite family of keys, numbered by an injective map
(Theorem 14.1: the alphabet is fixed with the datum). Each key carries an entrance letter (physical word,
currents, orthonormal coordinates, the blocks of the two strand passages) and the blocks of the codes.

* `EntranceLetter.withEmbed`: the coordinates of an entrance letter matter only on assignments of the
  right length below the dimension; another reading agreeing there is again an entrance letter.
* `keyAt`: the key of a numbered letter.
* `keyedPass`: the blocks of the strand passages of the table, the dual letters carrying the mates;
  `keyedPass_index`, `magic_keyedPass`, `keyedPass_mate`.
* `keyedCodePass`: the blocks of the code passages; `magic_keyedCodePass`, `keyedCodePass_mate`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {K' : Type} [Field K'] [StarRing K']
  {ι : P.field.K →+* K'}

section WithEmbed

variable (L : EntranceLetter R ι) (e : ℕ → List (Fin q ⊕ Fin q) → K')
  (agree : ∀ a c, a < L.dim → c.length = L.fine.length → e a c = L.embed a c)

include agree in
/-- The oriented embedding of a letter does not depend on the embedding given, in range. -/
theorem orEmbed_withEmbed (o : Bool) (a : ℕ) (ha : a < L.dim) (c : List (Fin q ⊕ Fin q))
    (hc : c.length = L.fine.length) :
    orEmbed (fun _ => e) (0, o) a c = orEmbed (fun _ => L.embed) (0, o) a c := by
  cases o
  · simp only [orEmbed, Bool.false_eq_true, ↓reduceIte]
    exact agree a c ha hc
  · simp only [orEmbed, ↓reduceIte]
    rw [agree a c.reverse ha (by simpa using hc)]

/-- The oriented fine word has the length of the fine word. -/
theorem length_orFine_single (o : Bool) : (orFine (fun _ => L.fine) (0, o)).length = L.fine.length := by
  cases o <;> simp [orFine]

/-- **Another reading of the coordinates** (Theorem 14.1): a function agreeing with the coordinates of an
entrance letter on the assignments of its physical word below its dimension gives the same letter. -/
def EntranceLetter.withEmbed : EntranceLetter R ι where
  fine := L.fine
  current := L.current
  currentLength := L.currentLength
  dim := L.dim
  embed := e
  pass := L.pass
  isometry a b ha hb := by
    rw [← L.isometry a b ha hb]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [agree a _ ha (by simp), agree b _ hb (by simp)]
  projection := by
    obtain ⟨c, hc, G, read⟩ := L.projection
    refine ⟨c, hc, G, fun y z => ?_⟩
    rw [read y z]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [agree a.val _ a.isLt (by simp), agree a.val _ a.isLt (by simp)]
  crossing s o := by
    obtain ⟨c, hc, G, read⟩ := L.crossing s o
    refine ⟨c, hc, G, fun j i a b ha hb => ?_⟩
    rw [read j i a b ha hb]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [orEmbed_withEmbed L e agree o a ha _ (by simp [length_orFine_single]),
      orEmbed_withEmbed L e agree o b hb _ (by simp [length_orFine_single])]
  magic := L.magic

end WithEmbed

section Keyed

variable {Key : Type} (index : Key → ℕ) (k₀ : Key) (letter : Key → EntranceLetter R ι)

open Classical in
/-- The key of a numbered letter (`k₀` off the numbered letters). -/
def keyAt (x : ℕ) : Key := if h : ∃ k, index k = x then h.choose else k₀

/-- The key at the index of a key is the key. -/
theorem keyAt_index (inj : Function.Injective index) (k : Key) : keyAt index k₀ (index k) = k := by
  have h : ∃ k', index k' = index k := ⟨k, rfl⟩
  simp only [keyAt, dite_eq_left h]
  exact inj h.choose_spec

/-- **The strand passages of the table** (Theorem 14.1): at a numbered letter the blocks of the passage
of the strand `s` through its key, the dual letter carrying the mates; zero at every other letter. -/
def keyedPass (s : Bool) : Blocks K' := codeBlocks index (fun k => (letter k).pass s)

/-- The keyed pass at an indexed key is the oriented pass of the letter. -/
theorem keyedPass_index (inj : Function.Injective index) (s : Bool) (k : Key) (o : Bool) :
    keyedPass index letter s (index k, o) = orientedPass ((letter k).pass s) o :=
  codeBlocks_index index inj _ k o

/-- **The strand passages are magic** (Theorem 14.1) on the numbered letters. -/
theorem magic_keyedPass (inj : Function.Injective index) (dim : ℕ → ℕ) (hdim : ∀ k, dim (index k) = (letter k).dim)
    (letters : List ℕ) (onKeys : ∀ x ∈ letters, ∃ k, index k = x) (s : Bool) :
    MagicBlocks dim letters q (keyedPass index letter s) :=
  magic_codeBlocks index inj _ letters onKeys q _ fun k => by
    rw [hdim k]
    exact (letter k).magic s

/-- **The mates of the dual letters** (Theorem 14.1): the block of the passage of a strand through the dual
of a numbered letter is the block through the letter with the colours and the indices exchanged. -/
theorem keyedPass_mate (inj : Function.Injective index) (s : Bool) (x : Letter) (hx : ∃ k, index k = x.1)
    (j i a b : ℕ) : keyedPass index letter s (x.1, !x.2) j i a b = keyedPass index letter s x i j b a := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨y, o⟩ := x
  simp only at hk
  subst hk
  rw [keyedPass_index index letter inj s k, keyedPass_index index letter inj s k]
  cases o <;> simp [orientedPass]

end Keyed

section Codes

variable {embed : P.field.K →+* ℂ} {φ : K' →+* ℂ} {Key Code : Type} (index : Key → ℕ)
  (Ls : KeyLetters R K' φ Key) (Ts : TableCodes R K' φ Code)
  (reads : ∀ k c, CodeLetterRead R embed (Ls.word k) (Ls.currents k) (Ls.chart k) (Ts.word c)
    (Ts.currents c) (Ts.chart c))

/-- **The code passages of the table** (Lemma 14.24): at a numbered letter the blocks of the code `c` through
its key, the dual letter carrying the mates. -/
def keyedCodePass (c : Code) : Blocks K' := codeBlocks index (fun k => codeBlockOf ι Ls Ts reads c k)

/-- **The code passages are magic** (Lemma 14.24). -/
theorem magic_keyedCodePass (starMap : ∀ z, φ (star z) = star (φ z)) (hι : ∀ z, φ (ι z) = embed z)
    (inj : Function.Injective index) (dim : ℕ → ℕ) (hdim : ∀ k, dim (index k) = Ls.dim k) (letters : List ℕ)
    (onKeys : ∀ x ∈ letters, ∃ k, index k = x) (c : Code) :
    MagicBlocks dim letters (Ts.size c) (keyedCodePass (ι := ι) index Ls Ts reads c) :=
  magic_codeBlocks index inj dim letters onKeys _ _ fun k => by
    rw [hdim k]
    exact magic_codeBlockOf ι Ls Ts starMap hι reads c k

/-- **The code mates of the dual letters** (Lemma 14.24). -/
theorem keyedCodePass_mate (inj : Function.Injective index) (c : Code) (x : Letter) (hx : ∃ k, index k = x.1)
    (j i a b : ℕ) :
    keyedCodePass (ι := ι) index Ls Ts reads c (x.1, !x.2) j i a b =
      keyedCodePass (ι := ι) index Ls Ts reads c x i j b a := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨y, o⟩ := x
  simp only at hk
  subst hk
  simp only [keyedCodePass, codeBlocks_index index inj _ k]
  cases o <;> simp [orientedPass]

end Codes

end SymPlGH.Record.Direct

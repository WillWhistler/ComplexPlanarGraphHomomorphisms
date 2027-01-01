module

public import SymPlGH.Even.Direct.Compile.CompileProgramNode
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable

/-!
# The coupons of the even record datum as a keyed catalogue

Lemma 14.34 (the coupons of the expression), Lemma 14.22 (the island probes:
strips, COPY and decoders of the strands), Lemma 14.13 (the transports).

The coupons of the even record datum are given by a finite list of keys, each with its pair of words and its
entries (`Catalogue`). The datum's coupon `k` is the `k`-th key. An occurrence of a table label `l` between
two words `u`, `v` (an old coupon, a decoder, a chart) is the key `occ l u v`. The coupon of a key is found by
its index in the list (`Catalogue.index`), which is also what a program reads (`fixedFiniteValueTableProgram`).

* `CouponKey`: the kinds of coupons of the datum.
* `Catalogue`, `Catalogue.words`, `Catalogue.table`, `Catalogue.index`, `Catalogue.index_spec`.
* `Catalogue.occOf`: the datum coupon of an occurrence, `none` off the catalogue.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct.CompileProg

/-- **The kinds of coupons of the even record datum** (Lemmas 14.13, 14.22 and 14.34): an occurrence of a table label
between two words; the passage of a rail of the shore `s` through a letter, from the left (`rail`) or, for the
dual rail, from the right (`rot`); the unit state and the duplication of a rail leg (COPY); the transport of a
current through a letter. -/
inductive CouponKey where
  | occ (l : ℕ) (u v : Word)
  | rail (s : Bool) (x : Letter)
  | rot (s : Bool) (z : Letter)
  | one (a : Letter)
  | dup (a b : Letter)
  | trans (x : Letter) (M : ℕ)
  deriving DecidableEq

/-- **A catalogue of coupons** over a field: the keys with their words and entries. -/
structure Catalogue (K : Type) where
  keys : List CouponKey
  words : CouponKey → Word × Word
  table : CouponKey → List ℕ → List ℕ → K

namespace Catalogue

variable {K : Type} (cat : Catalogue K)

/-- The number of coupons. -/
def coupons : ℕ := cat.keys.length

/-- The words of the `k`-th coupon. -/
def couponWords (k : Fin cat.coupons) : Word × Word := cat.words cat.keys[k]

/-- The entries of the `k`-th coupon. -/
def couponTable (k : Fin cat.coupons) : List ℕ → List ℕ → K := cat.table cat.keys[k]

/-- The coupon of a key of the catalogue. -/
def index (key : CouponKey) (h : key ∈ cat.keys) : Fin cat.coupons :=
  ⟨cat.keys.idxOf key, List.idxOf_lt_length_iff.mpr h⟩

/-- The key at the index of a key is the key. -/
theorem key_index (key : CouponKey) (h : key ∈ cat.keys) : cat.keys[cat.index key h] = key :=
  List.getElem_idxOf _

/-- The coupon words at the index of a key are the words of the key. -/
theorem couponWords_index (key : CouponKey) (h : key ∈ cat.keys) :
    cat.couponWords (cat.index key h) = cat.words key := by
  rw [couponWords, key_index]

/-- The coupon table at the index of a key is the table of the key. -/
theorem couponTable_index (key : CouponKey) (h : key ∈ cat.keys) :
    cat.couponTable (cat.index key h) = cat.table key := by
  rw [couponTable, key_index]

open Classical in
/-- **The datum coupon of an occurrence** of the label `l` between `u` and `v`, when it is in the catalogue. -/
def occOf (l : ℕ) (u v : Word) : Option (Fin cat.coupons) :=
  if h : CouponKey.occ l u v ∈ cat.keys then some (cat.index _ h) else none

/-- The key at a found occurrence index is that occurrence key. -/
theorem occOf_eq_some {l : ℕ} {u v : Word} {k : Fin cat.coupons} (h : cat.occOf l u v = some k) :
    cat.keys[k] = CouponKey.occ l u v := by
  unfold occOf at h
  split_ifs at h with hm
  cases h
  exact cat.key_index _ hm

/-- The index of an occurrence is the index of its key when present. -/
theorem occOf_val (l : ℕ) (u v : Word) :
    (cat.occOf l u v).map Fin.val =
      if CouponKey.occ l u v ∈ cat.keys then some (cat.keys.idxOf (CouponKey.occ l u v)) else none := by
  unfold occOf
  split_ifs <;> rfl

/-- The occurrences of the catalogue as triples `(l, (u, v))`. -/
def occKeys : List (ℕ × (Word × Word)) :=
  cat.keys.filterMap fun k => match k with
    | .occ l u v => some (l, (u, v))
    | _ => none

/-- An occurrence triple is listed exactly when its key is a key of the catalogue. -/
theorem mem_occKeys (l : ℕ) (u v : Word) : (l, (u, v)) ∈ cat.occKeys ↔ CouponKey.occ l u v ∈ cat.keys := by
  unfold occKeys
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨k, hk, he⟩
    cases k <;> simp_all
  · intro h
    exact ⟨_, h, rfl⟩

open SymPlGH.Complexity.Structured in
/-- **The occurrences of the catalogue as a program** (a fixed finite table). -/
def occOfProgram : Program (ℕ × (Word × Word)) (Option ℕ) (prodBitEncoding NB (prodBitEncoding RB RB))
    (optionBitEncoding NB) :=
  fixedFiniteValueTableProgram _ _ cat.occKeys (fun p => some (cat.keys.idxOf (CouponKey.occ p.1 p.2.1 p.2.2))) none

open SymPlGH.Complexity.Structured in
/-- Running the program `cat.occOfProgram` on `(l, (u, v))` returns `(cat.occOf l u v).map Fin.val`. -/
theorem occOfProgram_run (l : ℕ) (u v : Word) :
    cat.occOfProgram.run (l, (u, v)) = (cat.occOf l u v).map Fin.val := by
  rw [occOf_val]
  by_cases h : CouponKey.occ l u v ∈ cat.keys
  · simp only [h, ↓reduceIte]
    rw [occOfProgram, fixedFiniteValueTableProgram_mem _ _ _ _ _ _ ((cat.mem_occKeys l u v).mpr h)]
  · simp only [h, ↓reduceIte]
    rw [occOfProgram, fixedFiniteValueTableProgram_run]
    have hn : (l, (u, v)) ∉ cat.occKeys := fun hm => h ((cat.mem_occKeys l u v).mp hm)
    rw [List.idxOf_eq_length hn]
    simp

end Catalogue

end SymPlGH.Record.Direct

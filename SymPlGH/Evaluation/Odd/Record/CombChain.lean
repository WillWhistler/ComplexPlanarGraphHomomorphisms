module

public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.GetD
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Embedding.Set
public import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Coordinates along a chain of compressed corner algebras

Lemma 15.24 (a list of generator states is joined in its given order using the corner tables; an
adjacent exchange uses the bounded exchange on the sibling space; the contraction with the two inclusion trees runs
upwards along the common path; brackets are changed in one space at a time).

Along a comb over a word the record of a node lists, level by level, the flags `σ` of the flagged members among the
identity and the candidates `(e, g)` (the flagged member `e` of the previous level tensored with the member `g` of the
letter, projected), and the coordinates `Γ` of the identity and of every candidate over the flagged members. This file
works over an abstract chain of modules `M k` (the projected elements of the prefix of length `k`) with linear maps
`T k g : M k → M (k + 1)` (tensor with the member `g` of the next letter and project) and the corner identities
`one k`:

* `zN`: the flagged members, determined by the flags; `LevelOK`: the relations recorded by `Γ`;
* `monoL`: the projected generalized monomial of a list of letters (`none` the unit of the letter, expanded by `ue`);
* `coordsN`, `monoL_eq_sum`: **the coordinates of a monomial over the flagged members**, by the chain of `Γ`;
* `decN`, `zN_eq_monoL`: **every flagged member is the monomial decoded from the flags**;
* `exch`, `transfer`, `transfer_spec`: **the coordinates after a bounded exchange of two adjacent letters**;
* `copyStep`, `copyCoords`, `copyCoords_spec`: **the coordinates after joining one generator copy**, carrying the
  coordinates of every suffix of the copy.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace CChain

open scoped BigOperators

/-! ## Lists of coordinates -/

section Lists

variable {K : Type} [CommRing K]

/-- The index of the candidate `(e, g)` among the identity and the candidates of a join. -/
def candIdx (d e g : ℕ) : ℕ := 1 + (e * d + g)

/-- The combination `∑_e v_e • row_e` as a vector of length `n`. -/
def lcomb (n : ℕ) (v : List K) (row : ℕ → List K) : List K :=
  (List.range n).map fun c => ((List.range v.length).map fun e => v.getD e 0 * (row e).getD c 0).sum

/-- The linear combination of rows has length `n`. -/
theorem length_lcomb (n : ℕ) (v : List K) (row : ℕ → List K) : (lcomb n v row).length = n := by
  simp [lcomb]

/-- The sum of a list over `range n` is a finite sum. -/
theorem list_sum_range {A : Type} [AddCommMonoid A] (n : ℕ) (f : ℕ → A) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- Entry `c` of the linear combination of rows is `∑ e, v_e (row e)_c`. -/
theorem getD_lcomb {n : ℕ} (v : List K) (row : ℕ → List K) {c : ℕ} (hc : c < n) :
    (lcomb n v row).getD c 0 = ∑ e ∈ Finset.range v.length, v.getD e 0 * (row e).getD c 0 := by
  rw [lcomb, List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getElem_range, list_sum_range]

/-- The flags and coordinates of one level of a chain. -/
abbrev Entry (K : Type) := List ℕ × List (List K)

variable (d : ℕ) (hist : List (Entry K))

/-- The number of flagged members at a level (one, the unit, at level `0`). -/
def nAt : ℕ → ℕ
  | 0 => 1
  | k + 1 => (hist.getD k ([], [])).1.length

/-- The flags of level `k + 1`. -/
def sigAt (k : ℕ) : List ℕ := (hist.getD k ([], [])).1

/-- The coordinates of level `k + 1`. -/
def gamAt (k : ℕ) : List (List K) := (hist.getD k ([], [])).2

/-- **One step of the chain**: the coordinates at level `k + 1` of the candidate tensor with the letter member `g` of
an element with coordinates `v` at level `k`. -/
def stepV (k : ℕ) (v : List K) (g : ℕ) : List K :=
  lcomb (nAt hist (k + 1)) v fun e => (gamAt hist k).getD (candIdx d e g) []

/-- The step with the unit of the letter, expanded with the coefficients `u`. -/
def stepU (u : List K) (k : ℕ) (v : List K) : List K :=
  lcomb (nAt hist (k + 1)) u fun g => stepV d hist k v g

variable (ue : ℕ → List K)

/-- **The coordinates of a generalized monomial** (a list of letter members, `none` for the unit) at level `k`. -/
def coordsN (μ : List (Option ℕ)) : ℕ → List K
  | 0 => [1]
  | k + 1 =>
    match μ.getD k none with
    | some g => stepV d hist k (coordsN μ k) g
    | none => stepU d hist (ue (k + 1)) k (coordsN μ k)

/-- The length of the coordinates at level `k`. -/
theorem length_coordsN (μ : List (Option ℕ)) : ∀ k, (coordsN d hist ue μ k).length = nAt hist k
  | 0 => rfl
  | k + 1 => by
    unfold coordsN
    split <;> simp [stepV, stepU, length_lcomb]

/-- **The monomial of a flagged member**, decoded from the flags. -/
def decN : ℕ → ℕ → List (Option ℕ)
  | 0, _ => []
  | k + 1, c =>
    if (sigAt hist k).getD c 0 = 0 then List.replicate (k + 1) none
    else decN k (((sigAt hist k).getD c 0 - 1) / d) ++ [some (((sigAt hist k).getD c 0 - 1) % d)]

omit [CommRing K] in
/-- The decoding at level `k` has length `k`. -/
theorem length_decN : ∀ k c, (decN d hist k c).length = k
  | 0, _ => rfl
  | k + 1, c => by
    unfold decN
    split_ifs
    · simp
    · simp [length_decN k]

end Lists

/-! ## The chain of modules -/

section Sem

variable {K : Type} [Field K] {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [∀ k, Module K (M k)]
variable (d : ℕ) (T : ∀ k, ℕ → M k →ₗ[K] M (k + 1)) (one : ∀ k, M k) (ue : ℕ → List K)

/-- The tensor with a letter member, or with the unit of the letter expanded by `ue`. -/
def Tu (k : ℕ) (y : Option ℕ) (Y : M k) : M (k + 1) :=
  match y with
  | some g => T k g Y
  | none => ∑ g ∈ Finset.range (ue (k + 1)).length, (ue (k + 1)).getD g 0 • T k g Y

/-- **The projected generalized monomial** of a list of letter members, at level `k`. -/
def monoL (μ : List (Option ℕ)) : ∀ k, M k
  | 0 => one 0
  | k + 1 => Tu T ue k (μ.getD k none) (monoL μ k)

variable (hist : List (Entry K))

/-- **The flagged members** of every level: the identity for the flag `0`, else the candidate of the flag. -/
def zN : ∀ k, ℕ → M k
  | 0, c => if c = 0 then one 0 else 0
  | k + 1, c =>
    if c < nAt hist (k + 1) then
      if (sigAt hist k).getD c 0 = 0 then one (k + 1)
      else T k (((sigAt hist k).getD c 0 - 1) % d) (zN k (((sigAt hist k).getD c 0 - 1) / d))
    else 0

/-- **The relations recorded at level `k + 1`**: the identity and every candidate `(e, g)` over the flagged members
with the coordinates `Γ`. -/
def LevelOK (k : ℕ) : Prop :=
  one (k + 1) = ∑ c ∈ Finset.range (nAt hist (k + 1)),
      ((gamAt hist k).getD 0 []).getD c 0 • zN d T one hist (k + 1) c ∧
    ∀ e < nAt hist k, ∀ g < d, T k g (zN d T one hist k e) =
      ∑ c ∈ Finset.range (nAt hist (k + 1)),
        ((gamAt hist k).getD (candIdx d e g) []).getD c 0 • zN d T one hist (k + 1) c

/-- The flags of level `k + 1` index the identity and the candidates over the flagged members of level `k`. -/
def FlagsOK (k : ℕ) : Prop := ∀ c < nAt hist (k + 1), (sigAt hist k).getD c 0 < 1 + nAt hist k * d

/-- The identity of level `k + 1` is the projected tensor of the identity of level `k` with the unit of the letter. -/
def UnitOK (k : ℕ) : Prop :=
  (ue (k + 1)).length = d ∧ one (k + 1) = ∑ g ∈ Finset.range d, (ue (k + 1)).getD g 0 • T k g (one k)

/-- The letters of a monomial are members of the letter families. -/
def ValidMono (μ : List (Option ℕ)) : Prop := ∀ g, some g ∈ μ → g < d

/-- One step on coordinates: the candidate tensor of a combination of flagged members. -/
theorem T_sum_eq (k : ℕ) (hk : LevelOK d T one hist k) (v : List K) (hv : v.length = nAt hist k) {g : ℕ}
    (hg : g < d) :
    T k g (∑ e ∈ Finset.range (nAt hist k), v.getD e 0 • zN d T one hist k e) =
      ∑ c ∈ Finset.range (nAt hist (k + 1)), (stepV d hist k v g).getD c 0 • zN d T one hist (k + 1) c := by
  rw [map_sum]
  have h1 : ∀ e ∈ Finset.range (nAt hist k), T k g (v.getD e 0 • zN d T one hist k e) =
      ∑ c ∈ Finset.range (nAt hist (k + 1)),
        (v.getD e 0 * ((gamAt hist k).getD (candIdx d e g) []).getD c 0) • zN d T one hist (k + 1) c := by
    intro e he
    rw [map_smul, hk.2 e (Finset.mem_range.mp he) g hg, Finset.smul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [smul_smul]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [stepV, getD_lcomb _ _ (Finset.mem_range.mp hc), hv, Finset.sum_smul]

/-- **The coordinates of a monomial over the flagged members** (Lemma 15.24, the chain of `Γ` along the comb). -/
theorem monoL_eq_sum (N : ℕ) (hlev : ∀ k < N, LevelOK d T one hist k) (hunit : ∀ k < N, (ue (k + 1)).length = d)
    (μ : List (Option ℕ)) (hμ : ValidMono d μ) :
    ∀ k ≤ N, monoL T one ue μ k =
      ∑ c ∈ Finset.range (nAt hist k), (coordsN d hist ue μ k).getD c 0 • zN d T one hist k c
  | 0, _ => by simp [monoL, coordsN, nAt, zN]
  | k + 1, hk => by
    have ih := monoL_eq_sum N hlev hunit μ hμ k (Nat.le_of_succ_le hk)
    have hlen := length_coordsN d hist ue μ k
    have hl := hlev k (Nat.lt_of_succ_le hk)
    simp only [monoL]
    unfold coordsN
    cases hy : μ.getD k none with
    | some g =>
      have hg : g < d := by
        apply hμ g
        by_cases hkμ : k < μ.length
        · rw [List.getD_eq_getElem _ _ hkμ] at hy
          rw [← hy]
          exact List.getElem_mem hkμ
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hkμ)] at hy
          exact absurd hy (by simp)
      simp only [Tu]
      rw [ih]
      exact T_sum_eq d T one hist k hl _ hlen hg
    | none =>
      simp only [Tu]
      rw [ih, hunit k (Nat.lt_of_succ_le hk)]
      have h1 : ∀ g ∈ Finset.range d, (ue (k + 1)).getD g 0 • T k g
          (∑ e ∈ Finset.range (nAt hist k), (coordsN d hist ue μ k).getD e 0 • zN d T one hist k e) =
          ∑ c ∈ Finset.range (nAt hist (k + 1)), ((ue (k + 1)).getD g 0 *
            (stepV d hist k (coordsN d hist ue μ k) g).getD c 0) • zN d T one hist (k + 1) c := by
        intro g hg
        rw [T_sum_eq d T one hist k hl _ hlen (Finset.mem_range.mp hg), Finset.smul_sum]
        exact Finset.sum_congr rfl fun c _ => by rw [smul_smul]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [stepU, getD_lcomb _ _ (Finset.mem_range.mp hc), hunit k (Nat.lt_of_succ_le hk), Finset.sum_smul]

/-- A monomial at level `k` reads only its first `k` letters. -/
theorem monoL_congr (μ μ' : List (Option ℕ)) :
    ∀ k, (∀ i < k, μ.getD i none = μ'.getD i none) → monoL T one ue μ k = monoL T one ue μ' k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [monoL]
    rw [h k (Nat.lt_succ_self k), monoL_congr μ μ' k fun i hi => h i (Nat.lt_succ_of_lt hi)]

/-- The monomial of units is the identity. -/
theorem monoL_units (N : ℕ) (hu : ∀ k < N, UnitOK d T one ue k) :
    ∀ k ≤ N, ∀ m, k ≤ m → monoL T one ue (List.replicate m none) k = one k
  | 0, _, _, _ => rfl
  | k + 1, hk, m, hm => by
    simp only [monoL]
    have hget : (List.replicate m (none : Option ℕ)).getD k none = none := by
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp
    rw [hget, monoL_units N hu k (Nat.le_of_succ_le hk) m (Nat.le_of_succ_le hm)]
    obtain ⟨hl, h1⟩ := hu k (Nat.lt_of_succ_le hk)
    simp only [Tu]
    rw [hl, h1]

omit [Field K] in
/-- The decoded monomials have letters in the families. -/
theorem validMono_decN (hd : 0 < d) : ∀ k c, ValidMono d (decN d hist k c)
  | 0, _ => by intro g hg; simp [decN] at hg
  | k + 1, c => by
    intro g hg
    unfold decN at hg
    split_ifs at hg
    · simp at hg
    · rcases List.mem_append.mp hg with h | h
      · exact validMono_decN hd k _ g h
      · simp only [List.mem_singleton, Option.some.injEq] at h
        rw [h]
        exact Nat.mod_lt _ hd

/-- **Every flagged member is the monomial decoded from the flags** (the flagged members are projected generalized
monomials). -/
theorem zN_eq_monoL (N : ℕ) (hu : ∀ k < N, UnitOK d T one ue k) (hf : ∀ k < N, FlagsOK d hist k) :
    ∀ k ≤ N, ∀ c < nAt hist k, zN d T one hist k c = monoL T one ue (decN d hist k c) k
  | 0, _, c, hc => by
    have : c = 0 := by simpa [nAt] using hc
    subst this
    simp [zN, monoL]
  | k + 1, hk, c, hc => by
    have hf' := hf k (Nat.lt_of_succ_le hk) c hc
    simp only [zN, hc, ↓reduceIte]
    unfold decN
    split_ifs with h0
    · exact (monoL_units d T one ue N hu (k + 1) hk (k + 1) le_rfl).symm
    · have hd : 0 < d := by
        rcases Nat.eq_zero_or_pos d with h | h
        · rw [h, Nat.mul_zero] at hf'
          omega
        · exact h
      have he : ((sigAt hist k).getD c 0 - 1) / d < nAt hist k := by
        rw [Nat.div_lt_iff_lt_mul hd]
        omega
      rw [zN_eq_monoL N hu hf k (Nat.le_of_succ_le hk) _ he]
      simp only [monoL]
      have hlen := length_decN d hist k (((sigAt hist k).getD c 0 - 1) / d)
      have hget : (decN d hist k (((sigAt hist k).getD c 0 - 1) / d) ++
          [some (((sigAt hist k).getD c 0 - 1) % d)]).getD k none = some (((sigAt hist k).getD c 0 - 1) % d) := by
        rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
        rfl
      rw [hget]
      simp only [Tu]
      rw [monoL_congr T one ue (decN d hist k (((sigAt hist k).getD c 0 - 1) / d) ++
          [some (((sigAt hist k).getD c 0 - 1) % d)]) (decN d hist k (((sigAt hist k).getD c 0 - 1) / d)) k
          fun i hi => List.getD_append _ _ _ _ (by rw [hlen]; exact hi)]

end Sem

/-! ## Bounded exchanges -/

section Exch

variable {K : Type} [CommRing K] (d : ℕ)

/-- **The terms of the bounded exchange** of the letters at positions `j` and `j + 1` of a monomial: the exchange
table `E g h h' g'` when both letters are members, the plain exchange when one of them is a unit. -/
def exch (E : ℕ → ℕ → ℕ → ℕ → K) (j : ℕ) (μ : List (Option ℕ)) : List (K × List (Option ℕ)) :=
  match μ.getD j none, μ.getD (j + 1) none with
  | some g, some h => (List.range d).flatMap fun h' => (List.range d).map fun g' =>
      (E g h h' g', (μ.set j (some h')).set (j + 1) (some g'))
  | _, _ => [(1, (μ.set j (μ.getD (j + 1) none)).set (j + 1) (μ.getD j none))]

/-- The combination `∑_t t.1 • t.2` of vectors, as a vector of length `n`. -/
def vsum (n : ℕ) (ts : List (K × List K)) : List K :=
  (List.range n).map fun c => (ts.map fun t => t.1 * t.2.getD c 0).sum

/-- Entry `c` of the vector sum is `∑ t, t.1 · (t.2)_c`. -/
theorem getD_vsum {n : ℕ} (ts : List (K × List K)) {c : ℕ} (hc : c < n) :
    (vsum n ts).getD c 0 = (ts.map fun t => t.1 * t.2.getD c 0).sum := by
  rw [vsum, List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getElem_range]

/-- **The coordinates after a bounded exchange** at the positions `j`, `j + 1` of the word of `hist'`, over the flagged
members of the word of `hist''`: every flagged member of `hist'` is decoded, exchanged and read by the chain of
`hist''`. -/
def transfer (hist' hist'' : List (Entry K)) (ue'' : ℕ → List K) (E : ℕ → ℕ → ℕ → ℕ → K) (j N : ℕ)
    (ζ : List K) : List K :=
  lcomb (nAt hist'' N) ζ fun c =>
    vsum (nAt hist'' N) ((exch d E j (decN d hist' N c)).map fun t => (t.1, coordsN d hist'' ue'' t.2 N))

/-- The transferred coordinates have length `nAt hist'' N`. -/
theorem length_transfer (hist' hist'' : List (Entry K)) (ue'' : ℕ → List K) (E : ℕ → ℕ → ℕ → ℕ → K)
    (j N : ℕ) (ζ : List K) : (transfer d hist' hist'' ue'' E j N ζ).length = nAt hist'' N :=
  length_lcomb _ _ _

omit [CommRing K] in
/-- An entry read as `some x` is a member. -/
theorem mem_of_getD_eq_some {μ : List (Option ℕ)} {i x : ℕ} (h : μ.getD i none = some x) : some x ∈ μ := by
  by_cases hi : i < μ.length
  · rw [List.getD_eq_getElem _ _ hi] at h
    exact h ▸ List.getElem_mem hi
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)] at h
    exact absurd h (by simp)

omit [CommRing K] in
/-- An entry of a list after updating positions `j` and `j + 1` is in the original list or is one
    of the two new values. -/
theorem mem_set_set {μ : List (Option ℕ)} {j : ℕ} {y y' : Option ℕ} {x : ℕ}
    (h : some x ∈ (μ.set j y).set (j + 1) y') : some x ∈ μ ∨ y = some x ∨ y' = some x := by
  rcases List.mem_or_eq_of_mem_set h with h | h
  · rcases List.mem_or_eq_of_mem_set h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr h.symm)

/-- The terms of an exchange are monomials of the same length with letters in the families. -/
theorem validMono_exch (E : ℕ → ℕ → ℕ → ℕ → K) (j : ℕ) (μ : List (Option ℕ)) (hμ : ∀ g, some g ∈ μ → g < d) :
    ∀ t ∈ exch d E j μ, (∀ g, some g ∈ t.2 → g < d) ∧ t.2.length = μ.length := by
  intro t ht
  have hgetD : ∀ i x, μ.getD i none = some x → x < d := fun i x h => hμ x (mem_of_getD_eq_some h)
  rcases ha : μ.getD j none with _ | g <;> rcases hb : μ.getD (j + 1) none with _ | h <;>
    simp only [exch, ha, hb, List.mem_singleton, List.mem_flatMap, List.mem_map, List.mem_range] at ht
  · subst ht
    refine ⟨fun x hx => ?_, by simp⟩
    rcases mem_set_set hx with hx | hx | hx
    · exact hμ x hx
    · exact absurd hx (by simp)
    · exact absurd hx (by simp)
  · subst ht
    refine ⟨fun x hx => ?_, by simp⟩
    rcases mem_set_set hx with hx | hx | hx
    · exact hμ x hx
    · exact hgetD _ _ (hb.trans hx)
    · exact absurd hx (by simp)
  · subst ht
    refine ⟨fun x hx => ?_, by simp⟩
    rcases mem_set_set hx with hx | hx | hx
    · exact hμ x hx
    · exact absurd hx (by simp)
    · exact hgetD _ _ (ha.trans hx)
  · obtain ⟨h', hh', g', hg', rfl⟩ := ht
    refine ⟨fun x hx => ?_, by simp⟩
    rcases mem_set_set hx with hx | hx | hx
    · exact hμ x hx
    · simp only [Option.some.injEq] at hx
      omega
    · simp only [Option.some.injEq] at hx
      omega

end Exch

/-! ## Generator copies -/

section Copy

variable {K : Type} [CommRing K] (d : ℕ) (hist : List (Entry K))

/-- The vector sum of a list of vectors, as a vector of length `n`. -/
def vadd (n : ℕ) (vs : List (List K)) : List K :=
  (List.range n).map fun c => (vs.map fun v => v.getD c 0).sum

/-- Entry `c` of the vector sum is the sum of the entries `c` of the vectors. -/
theorem getD_vadd {n : ℕ} (vs : List (List K)) {c : ℕ} (hc : c < n) :
    (vadd n vs).getD c 0 = (vs.map fun v => v.getD c 0).sum := by
  rw [vadd, List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getElem_range]

/-- The coordinates of every suffix at the start of a copy: `β_s • ζ`. -/
def copyInit (β ζ : List K) : List (List K) := β.map fun b => ζ.map (b * ·)

/-- **One letter of a copy** at level `k`: the coordinates of the suffix `s` after the letter are
`∑_g step_g (Y_{g + d s})`. -/
def copyStep (k : ℕ) (Y : List (List K)) : List (List K) :=
  (List.range (Y.length / d)).map fun s =>
    vadd (nAt hist (k + 1)) ((List.range d).map fun g => stepV d hist k (Y.getD (g + d * s) []) g)

/-- The coordinates of the suffixes after `j` letters of a copy starting at level `p`. -/
def copyIter (p : ℕ) (β ζ : List K) : ℕ → List (List K)
  | 0 => copyInit β ζ
  | j + 1 => copyStep d hist (p + j) (copyIter p β ζ j)

/-- **The coordinates after joining a copy** of a generator word of length `r` with expansion `β`, from the
coordinates `ζ` at level `p`. -/
def copyCoords (p r : ℕ) (β ζ : List K) : List K := (copyIter d hist p β ζ r).getD 0 []

/-- The multi-indices of length `j` over the members, in the order of their codes. -/
def idxs : ℕ → List (List ℕ)
  | 0 => [[]]
  | j + 1 => (idxs j).flatMap fun h => (List.range d).map fun g => h ++ [g]

/-- The code `∑_i h_i d^i` of a multi-index. -/
def codeOf : List ℕ → ℕ
  | [] => 0
  | g :: h => g + d * codeOf h

omit [CommRing K] in
/-- The index lists at level `j` have length `j`. -/
theorem length_of_mem_idxs : ∀ j, ∀ h ∈ idxs d j, h.length = j
  | 0, h, hh => by simp [idxs] at hh; simp [hh]
  | j + 1, h, hh => by
    simp only [idxs, List.mem_flatMap, List.mem_map, List.mem_range] at hh
    obtain ⟨h₀, hh₀, g, -, rfl⟩ := hh
    simp [length_of_mem_idxs j h₀ hh₀]

omit [CommRing K] in
/-- The code of `h ++ [g]` is the code of `h` plus `d ^ |h| · g`. -/
theorem codeOf_append (h : List ℕ) (g : ℕ) : codeOf d (h ++ [g]) = codeOf d h + d ^ h.length * g := by
  induction h with
  | nil => simp [codeOf]
  | cons a h ih =>
    simp only [List.cons_append, codeOf, ih, List.length_cons, pow_succ]
    ring

end Copy

section CopySem

variable {K : Type} [Field K] {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [∀ k, Module K (M k)]
variable (d : ℕ) (T : ∀ k, ℕ → M k →ₗ[K] M (k + 1)) (one : ∀ k, M k) (ue : ℕ → List K) (hist : List (Entry K))

/-- The terms of a list of monomials read over the flagged members. -/
theorem sum_terms_eq (N : ℕ) (hlev : ∀ k < N, LevelOK d T one hist k) (hue : ∀ k < N, (ue (k + 1)).length = d)
    (ts : List (K × List (Option ℕ))) (hts : ∀ t ∈ ts, ValidMono d t.2) :
    (ts.map fun t => t.1 • monoL T one ue t.2 N).sum =
      ∑ c ∈ Finset.range (nAt hist N),
        (ts.map fun t => t.1 * (coordsN d hist ue t.2 N).getD c 0).sum • zN d T one hist N c := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, ih (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')),
      monoL_eq_sum d T one ue hist N hlev hue t.2 (hts t List.mem_cons_self) N le_rfl, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [List.map_cons, List.sum_cons, smul_smul, add_smul]

/-- The element of the suffix `s` after `j` letters of a copy with expansion `β` joined to `E` at level `p`. -/
def copyElem (p : ℕ) (β : List K) (E : M p) : ∀ j, ℕ → M (p + j)
  | 0, s => β.getD s 0 • E
  | j + 1, s => ∑ g ∈ Finset.range d, T (p + j) g (copyElem p β E j (g + d * s))

/-- The monomial chain of the letters `h` from level `p`. -/
def chainT (p : ℕ) (h : List ℕ) : ∀ j, M p → M (p + j)
  | 0, E => E
  | j + 1, E => T (p + j) (h.getD j 0) (chainT p h j E)

/-- The chain transfer depends only on the first `j` indices. -/
theorem chainT_congr (p : ℕ) (h h' : List ℕ) (E : M p) :
    ∀ j, (∀ i < j, h.getD i 0 = h'.getD i 0) → chainT T p h j E = chainT T p h' j E
  | 0, _ => rfl
  | j + 1, hj => by
    simp only [chainT]
    rw [hj j (Nat.lt_succ_self j), chainT_congr p h h' E j fun i hi => hj i (Nat.lt_succ_of_lt hi)]

/-- The sum of a flattened list is the sum of the sums of the parts. -/
theorem sum_flatMap_eq {α A : Type} [AddCommMonoid A] (l : List α) (f : α → List A) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- A finite sum of list sums is the list sum of the finite sums. -/
theorem sum_list_finset_comm {α A : Type} [AddCommMonoid A] (L : List α) (s : Finset ℕ) (f : ℕ → α → A) :
    ∑ g ∈ s, (L.map (f g)).sum = (L.map fun h => ∑ g ∈ s, f g h).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- **The element of a copy as a sum over the multi-indices** of its expansion: the suffix `s` after `j` letters is
`∑_h β_{code h + d^j s} • (T_{h_{j-1}} ∘ … ∘ T_{h_0}) E`. -/
theorem copyElem_eq_sum (p : ℕ) (β : List K) (E : M p) :
    ∀ j s, copyElem d T p β E j s =
      ((idxs d j).map fun h => β.getD (codeOf d h + d ^ j * s) 0 • chainT T p h j E).sum
  | 0, s => by simp [copyElem, idxs, codeOf, chainT]
  | j + 1, s => by
    simp only [copyElem]
    have h1 : ∀ g ∈ Finset.range d, T (p + j) g (copyElem d T p β E j (g + d * s)) =
        ((idxs d j).map fun h => β.getD (codeOf d (h ++ [g]) + d ^ (j + 1) * s) 0 •
          chainT T p (h ++ [g]) (j + 1) E).sum := by
      intro g _
      rw [copyElem_eq_sum p β E j, map_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun h hh => ?_
      have hl := length_of_mem_idxs d j h hh
      simp only [Function.comp_apply, map_smul, chainT]
      have hget : (h ++ [g]).getD j 0 = g := by
        rw [List.getD_append_right _ _ _ _ (by omega), hl, Nat.sub_self]
        rfl
      rw [hget, chainT_congr T p (h ++ [g]) h E j fun i hi => List.getD_append _ _ _ _ (by omega),
        codeOf_append, hl]
      congr 2
      ring
    rw [Finset.sum_congr rfl h1, sum_list_finset_comm]
    show _ = (((idxs d j).flatMap fun h => (List.range d).map fun g => h ++ [g]).map _).sum
    rw [List.map_flatMap, sum_flatMap_eq]
    congr 1
    refine List.map_congr_left fun h _ => ?_
    rw [List.map_map, list_sum_range]
    rfl

/-- **The coordinates of a copy** (Lemma 15.24, joining a generator copy letter by letter): from coordinates `ζ` of `E`
at level `p`, the suffix coordinates `copyIter` give the elements `copyElem` of all suffixes; in particular
`copyCoords` gives the coordinates of the joined copy. -/
theorem copyIter_spec (p r : ℕ) (hlev : ∀ j < r, LevelOK d T one hist (p + j)) (hd : 0 < d)
    (β ζ : List K) (hβ : β.length = d ^ r) (hζ : ζ.length = nAt hist p) (E : M p)
    (hE : E = ∑ c ∈ Finset.range (nAt hist p), ζ.getD c 0 • zN d T one hist p c) :
    ∀ j ≤ r, (copyIter d hist p β ζ j).length = d ^ (r - j) ∧
      ∀ s < d ^ (r - j), ((copyIter d hist p β ζ j).getD s []).length = nAt hist (p + j) ∧
        copyElem d T p β E j s = ∑ c ∈ Finset.range (nAt hist (p + j)),
          ((copyIter d hist p β ζ j).getD s []).getD c 0 • zN d T one hist (p + j) c
  | 0, _ => by
    refine ⟨by simp [copyIter, copyInit, hβ], fun s hs => ?_⟩
    have hsβ : s < β.length := by rw [hβ]; simpa using hs
    have hget : (copyIter d hist p β ζ 0).getD s [] = ζ.map (β.getD s 0 * ·) := by
      simp only [copyIter, copyInit]
      rw [List.getD_eq_getElem _ _ (by simpa using hsβ), List.getElem_map, List.getD_eq_getElem _ _ hsβ]
    refine ⟨by rw [hget, List.length_map, hζ]; rfl, ?_⟩
    rw [hget]
    simp only [copyElem, hE, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc' : c < ζ.length := by rw [hζ]; exact Finset.mem_range.mp hc
    rw [List.getD_eq_getElem (ζ.map (β.getD s 0 * ·)) 0 (by simpa using hc'), List.getElem_map,
      List.getD_eq_getElem ζ 0 hc']
    rfl
  | j + 1, hj => by
    obtain ⟨hlen, hY⟩ := copyIter_spec p r hlev hd β ζ hβ hζ E hE j (Nat.le_of_succ_le hj)
    have hrj : r - j = (r - (j + 1)) + 1 := by omega
    have hlen' : (copyIter d hist p β ζ (j + 1)).length = d ^ (r - (j + 1)) := by
      simp only [copyIter, copyStep, List.length_map, List.length_range, hlen, hrj, pow_succ]
      exact Nat.mul_div_cancel _ hd
    refine ⟨hlen', fun s hs => ?_⟩
    have hs' : s < (copyIter d hist p β ζ (j + 1)).length := by rw [hlen']; exact hs
    have hget : (copyIter d hist p β ζ (j + 1)).getD s [] = vadd (nAt hist (p + j + 1))
        ((List.range d).map fun g => stepV d hist (p + j) ((copyIter d hist p β ζ j).getD (g + d * s) []) g) := by
      rw [List.getD_eq_getElem _ _ hs']
      simp only [copyIter, copyStep, List.getElem_map, List.getElem_range]
    refine ⟨by rw [hget, vadd, List.length_map, List.length_range]; rfl, ?_⟩
    have hgs : ∀ g < d, g + d * s < d ^ (r - j) := by
      intro g hg
      have h2 := Nat.mul_le_mul_left d hs
      rw [Nat.mul_succ] at h2
      rw [hrj, pow_succ, mul_comm (d ^ (r - (j + 1))) d]
      omega
    simp only [copyElem]
    have h1 : ∀ g ∈ Finset.range d, T (p + j) g (copyElem d T p β E j (g + d * s)) =
        ∑ c ∈ Finset.range (nAt hist (p + j + 1)),
          (stepV d hist (p + j) ((copyIter d hist p β ζ j).getD (g + d * s) []) g).getD c 0 •
            zN d T one hist (p + j + 1) c := by
      intro g hg
      obtain ⟨hl, he⟩ := hY (g + d * s) (hgs g (Finset.mem_range.mp hg))
      rw [he]
      exact T_sum_eq d T one hist (p + j) (hlev j (Nat.lt_of_succ_le hj)) _ hl (Finset.mem_range.mp hg)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, hget]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [getD_vadd _ (Finset.mem_range.mp hc : c < nAt hist (p + j + 1)), List.map_map, list_sum_range,
      Finset.sum_smul]
    rfl

/-- **The coordinates after joining a copy.** -/
theorem copyCoords_spec (p r : ℕ) (hlev : ∀ j < r, LevelOK d T one hist (p + j)) (hd : 0 < d)
    (β ζ : List K) (hβ : β.length = d ^ r) (hζ : ζ.length = nAt hist p) (E : M p)
    (hE : E = ∑ c ∈ Finset.range (nAt hist p), ζ.getD c 0 • zN d T one hist p c) :
    (copyCoords d hist p r β ζ).length = nAt hist (p + r) ∧
      copyElem d T p β E r 0 = ∑ c ∈ Finset.range (nAt hist (p + r)),
        (copyCoords d hist p r β ζ).getD c 0 • zN d T one hist (p + r) c := by
  have h := (copyIter_spec d T one hist p r hlev hd β ζ hβ hζ E hE r le_rfl).2 0 (by simp)
  exact h

end CopySem

/-! ## The exchange on coordinates -/

section ExchSem

variable {K : Type} [Field K] (d : ℕ)
variable {M' M'' : ℕ → Type} [∀ k, AddCommGroup (M' k)] [∀ k, Module K (M' k)] [∀ k, AddCommGroup (M'' k)]
  [∀ k, Module K (M'' k)]
variable (T' : ∀ k, ℕ → M' k →ₗ[K] M' (k + 1)) (one' : ∀ k, M' k) (ue' : ℕ → List K) (hist' : List (Entry K))
variable (T'' : ∀ k, ℕ → M'' k →ₗ[K] M'' (k + 1)) (one'' : ∀ k, M'' k) (ue'' : ℕ → List K)
  (hist'' : List (Entry K))

/-- **The coordinates after a bounded exchange** (Section 15): a linear map `S` from the top level of the chain of `W'`
to that of `W''` sending every monomial to the terms of its exchange sends the combination `ζ` of the flagged members
of `W'` to the combination `transfer ζ` of the flagged members of `W''`. -/
theorem transfer_spec (E : ℕ → ℕ → ℕ → ℕ → K) (j N : ℕ) (S : M' N →ₗ[K] M'' N)
    (hS : ∀ μ : List (Option ℕ), ValidMono d μ → μ.length = N →
      S (monoL T' one' ue' μ N) = ((exch d E j μ).map fun t => t.1 • monoL T'' one'' ue'' t.2 N).sum)
    (hu' : ∀ k < N, UnitOK d T' one' ue' k) (hf' : ∀ k < N, FlagsOK d hist' k)
    (hlev'' : ∀ k < N, LevelOK d T'' one'' hist'' k) (hue'' : ∀ k < N, (ue'' (k + 1)).length = d)
    (hd : 0 < d) (ζ : List K) (hζ : ζ.length = nAt hist' N) :
    S (∑ c ∈ Finset.range (nAt hist' N), ζ.getD c 0 • zN d T' one' hist' N c) =
      ∑ c ∈ Finset.range (nAt hist'' N),
        (transfer d hist' hist'' ue'' E j N ζ).getD c 0 • zN d T'' one'' hist'' N c := by
  rw [map_sum]
  have h1 : ∀ c ∈ Finset.range (nAt hist' N), S (ζ.getD c 0 • zN d T' one' hist' N c) =
      ∑ c'' ∈ Finset.range (nAt hist'' N), (ζ.getD c 0 * (vsum (nAt hist'' N)
        ((exch d E j (decN d hist' N c)).map fun t => (t.1, coordsN d hist'' ue'' t.2 N))).getD c'' 0) •
          zN d T'' one'' hist'' N c'' := by
    intro c hc
    have hval := validMono_decN d hist' hd N c
    have hex := validMono_exch d E j (decN d hist' N c) hval
    rw [map_smul, zN_eq_monoL d T' one' ue' hist' N hu' hf' N le_rfl c (Finset.mem_range.mp hc),
      hS _ hval (length_decN d hist' N c),
      sum_terms_eq d T'' one'' ue'' hist'' N hlev'' hue'' _ fun t ht => (hex t ht).1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c'' hc'' => ?_
    rw [smul_smul, getD_vsum _ (Finset.mem_range.mp hc''), List.map_map]
    rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c'' hc'' => ?_
  rw [transfer, getD_lcomb _ _ (Finset.mem_range.mp hc''), hζ, Finset.sum_smul]

end ExchSem

end CChain

end SymPlGH.Evaluation.Odd.Record

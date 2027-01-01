module

public import SymPlGH.Evaluation.Odd.Record.CombChain

/-!
# Coordinates along a list of generator copies and along a list of exchanges

See Section 15.

Over an abstract chain (`CChain`), the coordinates of the element obtained by joining a list of generator copies one
after the other (`copiesElem`, `copiesCoords`, `copiesCoords_spec`), and, over a family of chains, the coordinates of
the element obtained by a list of bounded exchanges, each from the chain of one word to the chain of the next
(`transfersElem`, `transfers`, `transfers_spec`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace CChain

open scoped BigOperators

/-! ## A list of generator copies -/

/-- The levels after the copies of lengths `r 0, r 1, …` joined from the level `p₀`. -/
def lvl (r : ℕ → ℕ) (p₀ : ℕ) : ℕ → ℕ
  | 0 => p₀
  | i + 1 => lvl r p₀ i + r i

/-- The levels are at least the starting level. -/
theorem le_lvl (r : ℕ → ℕ) (p₀ : ℕ) : ∀ i, p₀ ≤ lvl r p₀ i
  | 0 => le_rfl
  | i + 1 => by
    have := le_lvl r p₀ i
    simp only [lvl]
    omega

/-- The levels are monotone. -/
theorem lvl_mono (r : ℕ → ℕ) (p₀ : ℕ) {i n : ℕ} (h : i ≤ n) : lvl r p₀ i ≤ lvl r p₀ n := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]
  | succ n ih =>
    rcases Nat.lt_or_ge i (n + 1) with h' | h'
    · have := ih (Nat.lt_succ_iff.mp h')
      simp only [lvl]
      omega
    · rw [Nat.le_antisymm h h']

section CopiesSem

variable {K : Type} [Field K] {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [∀ k, Module K (M k)]
variable (d : ℕ) (T : ∀ k, ℕ → M k →ₗ[K] M (k + 1)) (one : ∀ k, M k) (hist : List (Entry K))
variable (r : ℕ → ℕ) (β : ℕ → List K) (p₀ : ℕ)

/-- **The element after joining the copies** `0, …, i - 1` to `E₀`, the copy `i` of length `r i` with expansion
`β i`. -/
def copiesElem (E₀ : M p₀) : ∀ i, M (lvl r p₀ i)
  | 0 => E₀
  | i + 1 => copyElem d T (lvl r p₀ i) (β i) (copiesElem E₀ i) (r i) 0

/-- **The coordinates after joining the copies** `0, …, i - 1`, from the coordinates `ζ₀` at the level `p₀`. -/
def copiesCoords (ζ₀ : List K) : ℕ → List K
  | 0 => ζ₀
  | i + 1 => copyCoords d hist (lvl r p₀ i) (r i) (β i) (copiesCoords ζ₀ i)

/-- **The coordinates of a list of joined copies** (Lemma 15.24, joining generator states in their given order): from
coordinates `ζ₀` of `E₀` at the level `p₀`, `copiesCoords` gives the coordinates of the element after every number of
copies, over the flagged members of its level. -/
theorem copiesCoords_spec (n : ℕ) (hlev : ∀ k, p₀ ≤ k → k < lvl r p₀ n → LevelOK d T one hist k) (hd : 0 < d)
    (hβ : ∀ i < n, (β i).length = d ^ r i) (ζ₀ : List K) (hζ₀ : ζ₀.length = nAt hist p₀) (E₀ : M p₀)
    (hE₀ : E₀ = ∑ c ∈ Finset.range (nAt hist p₀), ζ₀.getD c 0 • zN d T one hist p₀ c) :
    ∀ i ≤ n, (copiesCoords d hist r β p₀ ζ₀ i).length = nAt hist (lvl r p₀ i) ∧
      copiesElem d T r β p₀ E₀ i = ∑ c ∈ Finset.range (nAt hist (lvl r p₀ i)),
        (copiesCoords d hist r β p₀ ζ₀ i).getD c 0 • zN d T one hist (lvl r p₀ i) c
  | 0, _ => ⟨hζ₀, hE₀⟩
  | i + 1, hi => by
    obtain ⟨hlen, hel⟩ := copiesCoords_spec n hlev hd hβ ζ₀ hζ₀ E₀ hE₀ i (Nat.le_of_succ_le hi)
    have hl : lvl r p₀ (i + 1) ≤ lvl r p₀ n := lvl_mono r p₀ hi
    have hlev' : ∀ j < r i, LevelOK d T one hist (lvl r p₀ i + j) := fun j hj =>
      hlev _ (by have := le_lvl r p₀ i; omega) (by simp only [lvl] at hl; omega)
    exact copyCoords_spec d T one hist (lvl r p₀ i) (r i) hlev' hd (β i) (copiesCoords d hist r β p₀ ζ₀ i)
      (hβ i (Nat.lt_of_succ_le hi)) hlen (copiesElem d T r β p₀ E₀ i) hel

end CopiesSem

/-! ## A list of bounded exchanges -/

section TransfersSem

variable {K : Type} [Field K] (d : ℕ) {M : ℕ → ℕ → Type} [∀ t k, AddCommGroup (M t k)] [∀ t k, Module K (M t k)]
variable (T : ∀ t k, ℕ → M t k →ₗ[K] M t (k + 1)) (one : ∀ t k, M t k) (ue : ℕ → ℕ → List K)
  (hist : ℕ → List (Entry K)) (E : ℕ → ℕ → ℕ → ℕ → ℕ → K) (j : ℕ → ℕ) (N : ℕ)

/-- **The coordinates after the exchanges** `0, …, t - 1`, the exchange `s` at the positions `j s`, `j s + 1` with the
table `E s`, from the chain of the word `s` to that of the word `s + 1`. -/
def transfers (ζ₀ : List K) : ℕ → List K
  | 0 => ζ₀
  | t + 1 => transfer d (hist t) (hist (t + 1)) (ue (t + 1)) (E t) (j t) N (transfers ζ₀ t)

/-- **The element after the exchanges** `0, …, t - 1`. -/
def transfersElem (S : ∀ t, M t N →ₗ[K] M (t + 1) N) (y₀ : M 0 N) : ∀ t, M t N
  | 0 => y₀
  | t + 1 => S t (transfersElem S y₀ t)

/-- **The coordinates after a list of bounded exchanges** (Lemma 15.24, adjacent exchanges): when every exchange map
`S s` sends each monomial of the word `s` to the terms of its exchange in the word `s + 1`, the chains of the words
before the last exchange satisfy the unit and flag relations and all chains the relations of their levels, the
coordinates `transfers` give the element after every number of exchanges over the flagged members of its word. -/
theorem transfers_spec (S : ∀ t, M t N →ₗ[K] M (t + 1) N) (n : ℕ)
    (hS : ∀ t < n, ∀ μ : List (Option ℕ), ValidMono d μ → μ.length = N →
      S t (monoL (T t) (one t) (ue t) μ N) =
        ((exch d (E t) (j t) μ).map fun x => x.1 • monoL (T (t + 1)) (one (t + 1)) (ue (t + 1)) x.2 N).sum)
    (hu : ∀ t < n, ∀ k < N, UnitOK d (T t) (one t) (ue t) k) (hf : ∀ t < n, ∀ k < N, FlagsOK d (hist t) k)
    (hlev : ∀ t ≤ n, ∀ k < N, LevelOK d (T t) (one t) (hist t) k)
    (hue : ∀ t ≤ n, ∀ k < N, (ue t (k + 1)).length = d) (hd : 0 < d) (ζ₀ : List K)
    (hζ₀ : ζ₀.length = nAt (hist 0) N) (y₀ : M 0 N)
    (hy₀ : y₀ = ∑ c ∈ Finset.range (nAt (hist 0) N), ζ₀.getD c 0 • zN d (T 0) (one 0) (hist 0) N c) :
    ∀ t ≤ n, (transfers d ue hist E j N ζ₀ t).length = nAt (hist t) N ∧
      transfersElem N S y₀ t = ∑ c ∈ Finset.range (nAt (hist t) N),
        (transfers d ue hist E j N ζ₀ t).getD c 0 • zN d (T t) (one t) (hist t) N c
  | 0, _ => ⟨hζ₀, hy₀⟩
  | t + 1, ht => by
    obtain ⟨hlen, hel⟩ := transfers_spec S n hS hu hf hlev hue hd ζ₀ hζ₀ y₀ hy₀ t (Nat.le_of_succ_le ht)
    have htn : t < n := Nat.lt_of_succ_le ht
    refine ⟨length_transfer d _ _ _ _ _ _ _, ?_⟩
    show S t (transfersElem N S y₀ t) = _
    rw [hel]
    exact transfer_spec d (T t) (one t) (ue t) (hist t) (T (t + 1)) (one (t + 1)) (ue (t + 1)) (hist (t + 1)) (E t)
      (j t) N (S t) (hS t htn) (hu t htn) (hf t htn) (hlev (t + 1) ht) (hue (t + 1) ht) hd _ hlen

end TransfersSem

end CChain

end SymPlGH.Evaluation.Odd.Record

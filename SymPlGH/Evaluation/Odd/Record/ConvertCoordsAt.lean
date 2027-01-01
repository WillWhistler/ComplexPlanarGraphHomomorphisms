module

public import SymPlGH.Evaluation.Odd.Record.CombChain

/-!
# The change of coordinates between two records of one chain

Lemma 15.24 (the change of brackets in one space; the contraction with the two inclusion trees
upwards along the common path; the coordinates of the members over the retained columns).

Two records `hist`, `hist'` of one chain of modules `M k` (the projected elements of the prefixes, with the projected
tensors `T k g` and the corner identities `one k`) flag their own members at every level.

* `CChain.convert`, `CChain.convertCoords`: the rows of the change of coordinates, level by level (the identity by the
  identity row of `hist'`, a candidate `(e, g)` by the candidate rows of `hist'` combined with the row of `e`), and the
  coordinates over `hist'` of an element with given coordinates over `hist`.
* `CChain.zN_eq_sum_convert`: when the record `hist'` satisfies the relations of its levels (`CChain.LevelOK`), every
  flagged member of `hist` is the combination of the flagged members of `hist'` with its row.
* `CChain.convertSpec`: **the change of coordinates** (`CChain.ConvertSpec`): an element with coordinates `ζ` over
  `hist` has the coordinates `CChain.convertCoords hist hist' N ζ` over `hist'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace CChain

open scoped BigOperators

variable {K : Type} [Field K] (d : ℕ)

/-- **The change of coordinates between two records of one chain**: the row `c` of level `k` holds the coordinates of
the flagged member `c` of `hist` over the flagged members of `hist'` (the identity by the unit row of `hist'`, a
candidate `(e, g)` by the rows of the candidates `(e', g)` of `hist'` combined with the row `e` of level `k`); every
row of level `k` has the length `nAt hist' k`. -/
def convert (hist hist' : List (Entry K)) : ℕ → List (List K)
  | 0 => [[1]]
  | k + 1 => (List.range (nAt hist (k + 1))).map fun c =>
      if (sigAt hist k).getD c 0 = 0 then lcomb (nAt hist' (k + 1)) [1] fun _ => (gamAt hist' k).getD 0 []
      else lcomb (nAt hist' (k + 1)) ((convert hist hist' k).getD (((sigAt hist k).getD c 0 - 1) / d) [])
        fun e' => (gamAt hist' k).getD (candIdx d e' (((sigAt hist k).getD c 0 - 1) % d)) []

/-- The coordinates over `hist'` of an element with the coordinates `ζ` over `hist` at the level `N`. -/
def convertCoords (hist hist' : List (Entry K)) (N : ℕ) (ζ : List K) : List K :=
  lcomb (nAt hist' N) ζ fun c => (convert d hist hist' N).getD c []

variable {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [∀ k, Module K (M k)]

/-- **The change of coordinates between two records of one chain** (Section 15): when the record `hist'` satisfies
the relations of its levels below `N`, every element with coordinates `ζ` over the flagged members of the record
`hist` at the level `N` has the coordinates `convertCoords hist hist' N ζ` over the flagged members of `hist'`. -/
def ConvertSpec : Prop :=
  ∀ (T : ∀ k, ℕ → M k →ₗ[K] M (k + 1)) (one : ∀ k, M k) (hist hist' : List (Entry K)) (N : ℕ), 0 < d →
    (∀ k < N, LevelOK d T one hist' k) → ∀ (ζ : List K) (y : M N),
      y = ∑ c ∈ Finset.range ζ.length, ζ.getD c 0 • zN d T one hist N c →
        y = ∑ c ∈ Finset.range (nAt hist' N), (convertCoords d hist hist' N ζ).getD c 0 • zN d T one hist' N c

/-! ## The proof -/

/-- The number of rows of a level of the change of coordinates is the number of flagged members of `hist`. -/
theorem length_convert (hist hist' : List (Entry K)) : ∀ k, (convert d hist hist' k).length = nAt hist k
  | 0 => rfl
  | k + 1 => by simp [convert]

/-- Every row of a level of the change of coordinates has the length `nAt hist' k`. -/
theorem length_row_convert (hist hist' : List (Entry K)) :
    ∀ k, ∀ c < nAt hist k, ((convert d hist hist' k).getD c []).length = nAt hist' k
  | 0, c, hc => by
    have : c = 0 := by simpa [nAt] using hc
    subst this
    rfl
  | k + 1, c, hc => by
    rw [List.getD_eq_getElem _ _ (by rw [length_convert]; exact hc)]
    simp only [convert, List.getElem_map, List.getElem_range]
    split_ifs <;> exact length_lcomb _ _ _

/-- Beyond the flagged members of `hist` the rows are empty. -/
theorem row_convert_of_le (hist hist' : List (Entry K)) (k c : ℕ) (hc : nAt hist k ≤ c) :
    (convert d hist hist' k).getD c [] = [] :=
  List.getD_eq_default _ _ (by rw [length_convert]; exact hc)

variable (T : ∀ k, ℕ → M k →ₗ[K] M (k + 1)) (one : ∀ k, M k)

/-- The flagged members of `hist` vanish beyond their number. -/
theorem zN_of_le (hist : List (Entry K)) : ∀ k c, nAt hist k ≤ c → zN d T one hist k c = 0
  | 0, c, hc => by
    have : c ≠ 0 := by simp [nAt] at hc; omega
    simp [zN, this]
  | k + 1, c, hc => by
    have hc' : ¬ c < nAt hist (k + 1) := by omega
    simp only [zN, hc', ↓reduceIte]

/-- The flagged member `c` of level `k + 1`: the identity for the flag `0`, else the candidate of the flag. -/
theorem zN_succ_of_lt (hist : List (Entry K)) (k c : ℕ) (hc : c < nAt hist (k + 1)) :
    zN d T one hist (k + 1) c =
      if (sigAt hist k).getD c 0 = 0 then one (k + 1)
      else T k (((sigAt hist k).getD c 0 - 1) % d) (zN d T one hist k (((sigAt hist k).getD c 0 - 1) / d)) := by
  conv_lhs => unfold zN
  simp only [hc, ↓reduceIte]

/-- **Every flagged member of `hist` is the combination of the flagged members of `hist'` with the row of the change
of coordinates**, at every level up to `N` when `hist'` satisfies the relations of its levels below `N`. -/
theorem zN_eq_sum_convert (hist hist' : List (Entry K)) (N : ℕ) (hd : 0 < d)
    (hlev : ∀ k < N, LevelOK d T one hist' k) :
    ∀ k ≤ N, ∀ c, zN d T one hist k c =
      ∑ c' ∈ Finset.range (nAt hist' k), ((convert d hist hist' k).getD c []).getD c' 0 • zN d T one hist' k c'
  | 0, _, c => by
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp [zN, convert, nAt]
    · rw [zN_of_le d T one hist 0 c (by simp [nAt]; omega),
        row_convert_of_le d hist hist' 0 c (by simp [nAt]; omega)]
      simp
  | k + 1, hk, c => by
    by_cases hc : c < nAt hist (k + 1)
    · have hl := hlev k (Nat.lt_of_succ_le hk)
      have hrow : (convert d hist hist' (k + 1)).getD c [] =
          if (sigAt hist k).getD c 0 = 0 then lcomb (nAt hist' (k + 1)) [1] fun _ => (gamAt hist' k).getD 0 []
          else lcomb (nAt hist' (k + 1)) ((convert d hist hist' k).getD (((sigAt hist k).getD c 0 - 1) / d) [])
            fun e' => (gamAt hist' k).getD (candIdx d e' (((sigAt hist k).getD c 0 - 1) % d)) [] := by
        rw [List.getD_eq_getElem _ _ (by rw [length_convert]; exact hc)]
        simp only [convert, List.getElem_map, List.getElem_range]
      rw [hrow, zN_succ_of_lt d T one hist k c hc]
      split_ifs with h0
      · rw [hl.1]
        refine Finset.sum_congr rfl fun c' hc' => ?_
        rw [getD_lcomb _ _ (Finset.mem_range.mp hc')]
        simp
      · set e := ((sigAt hist k).getD c 0 - 1) / d
        set g := ((sigAt hist k).getD c 0 - 1) % d
        have hg : g < d := Nat.mod_lt _ hd
        rw [zN_eq_sum_convert hist hist' N hd hlev k (Nat.le_of_succ_le hk) e, map_sum]
        by_cases he : e < nAt hist k
        · have hlen := length_row_convert d hist hist' k e he
          have h1 : ∀ e' ∈ Finset.range (nAt hist' k),
              T k g (((convert d hist hist' k).getD e []).getD e' 0 • zN d T one hist' k e') =
                ∑ c' ∈ Finset.range (nAt hist' (k + 1)), (((convert d hist hist' k).getD e []).getD e' 0 *
                  ((gamAt hist' k).getD (candIdx d e' g) []).getD c' 0) • zN d T one hist' (k + 1) c' := by
            intro e' he'
            rw [map_smul, hl.2 e' (Finset.mem_range.mp he') g hg, Finset.smul_sum]
            exact Finset.sum_congr rfl fun c' _ => by rw [smul_smul]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun c' hc' => ?_
          rw [getD_lcomb _ _ (Finset.mem_range.mp hc'), hlen, Finset.sum_smul]
        · rw [row_convert_of_le d hist hist' k e (Nat.le_of_not_lt he)]
          have h0' : ∀ c' ∈ Finset.range (nAt hist' (k + 1)),
              (lcomb (nAt hist' (k + 1)) ([] : List K)
                fun e' => (gamAt hist' k).getD (candIdx d e' g) []).getD c' 0 = 0 := by
            intro c' hc'
            rw [getD_lcomb _ _ (Finset.mem_range.mp hc')]
            simp
          have hL : ∑ e' ∈ Finset.range (nAt hist' k),
              T k g (([] : List K).getD e' 0 • zN d T one hist' k e') = 0 := by simp
          rw [hL]
          exact (Finset.sum_eq_zero fun c' hc' => by rw [h0' c' hc', zero_smul]).symm
    · rw [zN_of_le d T one hist (k + 1) c (Nat.le_of_not_lt hc),
        row_convert_of_le d hist hist' (k + 1) c (Nat.le_of_not_lt hc)]
      simp

/-- **The change of coordinates between two records of one chain** (Section 15). -/
theorem convertSpec : ConvertSpec (K := K) (M := M) d := by
  intro T one hist hist' N hd hlev ζ y hy
  rw [hy]
  have h1 : ∀ c ∈ Finset.range ζ.length, ζ.getD c 0 • zN d T one hist N c =
      ∑ c' ∈ Finset.range (nAt hist' N), (ζ.getD c 0 * ((convert d hist hist' N).getD c []).getD c' 0) •
        zN d T one hist' N c' := by
    intro c _
    rw [zN_eq_sum_convert d T one hist hist' N hd hlev N le_rfl c, Finset.smul_sum]
    exact Finset.sum_congr rfl fun c' _ => by rw [smul_smul]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' hc' => ?_
  rw [convertCoords, getD_lcomb _ _ (Finset.mem_range.mp hc'), Finset.sum_smul]

end CChain

end SymPlGH.Evaluation.Odd.Record

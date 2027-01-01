module

public import SymPlGH.Even.Direct.OrbitKeysStepOK
public import SymPlGH.Even.Direct.OrbitKeysSurgery
public import SymPlGH.Even.Direct.OrbitKeysParity

/-!
# The values of the cut band system and the blocks of the words of an owner

Lemma 14.34 (operation 2 of the interval calculation on the doubled ends, with the resets at the least
points of the orbits).

On a band system of marks the transition at a coordinate flips the orientation of a value by its mark
(`transOf_flipV`), so along an orbit from its least point the seeded value is the least point with the parity of the
marks met (`compAlong_seed`), and every value of the word of operation 2 with seeds is the least point of the orbit of
its coordinate with that parity (`vw_entry`). For a band system conjugate to the step of the doubled ends, the parity
of the marks is the parity of the missing partners (`markPar_eq_missParity`).

The letters of a recipe are its words in order (`blocksFrom`: address, number of letters before it, length); the
intervals of copies of a range of letters (`repIvs`) read the copies of those letters (`repIvs_spec`), as many as the
range (`repLen_repIvs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns

/-! ## The values of a band system of marks -/

section Values

variable {S : System Bool}

/-- **The parity of the marks** met by the first `k` steps from a coordinate. -/
def markPar (S : System Bool) (μ : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => xor (markPar S μ k) (S.markAt (S.perm^[k] μ))

/-- **The transition at a coordinate flips the orientation by its mark.** -/
theorem transOf_flipV (hS : S.WF) {x : ℕ} (hx : x < S.size) : S.transOf flipV x = flipV (S.markAt x) := by
  obtain ⟨j, hj, t, ht, rfl⟩ := System.exists_src hS hx
  have hb := System.bandAt_srcStart_add hS hj ht
  unfold System.transOf System.markAt System.band
  rw [hb]
  simp only [Option.getD_some]
  cases S.fnOf j with
  | none => simp [flipV_false]
  | some b => rfl

/-- Iterating the permutation of a well-formed band system stays below its size. -/
theorem iterate_perm_lt (hS : S.WF) {x : ℕ} (hx : x < S.size) : ∀ k, S.perm^[k] x < S.size
  | 0 => hx
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      exact (System.perm_on hS).1 _ (iterate_perm_lt hS hx k)

/-- **The seeded value along an orbit**: the least point with the parity of the marks met. -/
theorem compAlong_seed (hS : S.WF) {μ : ℕ} (hμ : μ < S.size) :
    ∀ k, compAlong S.perm (S.transOf flipV) μ k (seed0 μ) = (μ, markPar S μ k)
  | 0 => rfl
  | k + 1 => by
      rw [compAlong_succ]
      simp only
      rw [compAlong_seed hS hμ k, transOf_flipV hS (iterate_perm_lt hS hμ k)]
      rfl

/-- **Every value of the word of operation 2 with seeds** is the least point of the orbit of its coordinate, with the
parity of the marks from it, within one period. -/
theorem vw_entry (hS : S.WF) {w : List (ℕ × Bool)}
    (hV : ValsOK S.perm S.size (seedT S.perm (S.transOf flipV) seed0) w) {y : ℕ} (hy : y < S.size) :
    ∃ μ k, IsOrbMin S.perm μ ∧ μ < S.size ∧ S.perm^[k] μ = y ∧ (∀ j, 0 < j → j ≤ k → S.perm^[j] μ ≠ μ) ∧
      w[y]? = some (μ, markPar S μ k) := by
  obtain ⟨μ, k, hμ, hk, hret⟩ := exists_isOrbMin (System.perm_on hS) hy
  have hμM : μ < S.size := lt_of_le_of_lt (hk ▸ hμ k) hy
  refine ⟨μ, k, hμ, hμM, hk, hret, ?_⟩
  rw [← hk, seed_along (System.perm_on hS) hV hμM hμ k hret, compAlong_seed hS hμM k]

end Values

/-! ## A band system conjugate to the step of the doubled ends -/

section Conj

variable {α : Type} {P : Bool → α → Option α} {Sset : Set α} {S : System Bool} {c : α × Bool → ℕ}

/-- Under a conjugacy with the end step on a closed set, iterating the permutation follows iterating
the end step. -/
theorem iterate_conj (hS : ∀ x ∈ Sset, ∀ u y, P u x = some y → y ∈ Sset)
    (hc : ∀ s : α × Bool, s.1 ∈ Sset → S.perm (c s) = c (endStep P s)) :
    ∀ (k : ℕ) (s : α × Bool), s.1 ∈ Sset → S.perm^[k] (c s) = c ((endStep P)^[k] s)
  | 0, _, _ => rfl
  | k + 1, s, hs => by
      rw [Function.iterate_succ_apply', iterate_conj hS hc k s hs, Function.iterate_succ_apply',
        hc _ (iterate_endStep_mem hS hs k)]

/-- **The parity of the marks is the parity of the missing partners** for a band system conjugate to the step of the
doubled ends, marked at the missing partners. -/
theorem markPar_eq_missParity (hS : ∀ x ∈ Sset, ∀ u y, P u x = some y → y ∈ Sset)
    (hc : ∀ s : α × Bool, s.1 ∈ Sset → S.perm (c s) = c (endStep P s))
    (hm : ∀ s : α × Bool, s.1 ∈ Sset → (S.markAt (c s) = true ↔ P s.2 s.1 = none)) {s : α × Bool} (hs : s.1 ∈ Sset) :
    ∀ k, markPar S (c s) k = missParity P s k
  | 0 => rfl
  | k + 1 => by
      rw [markPar, missParity, markPar_eq_missParity hS hc hm hs k, iterate_conj hS hc k s hs]
      congr 1
      have h := hm _ (iterate_endStep_mem hS hs k)
      cases hP : P ((endStep P)^[k] s).2 ((endStep P)^[k] s).1 with
      | none => simpa [hP] using h
      | some y =>
          simp only [hP, reduceCtorEq, iff_false, Option.isNone_some] at h ⊢
          simpa using h

end Conj

/-! ## The blocks of the words of a recipe -/

/-- **The blocks of a list of words** from `base`: the address, the number of letters before it, its length. -/
def blocksFrom (ws : WordProgram) : ℕ → List ℕ → List (ℕ × ℕ × ℕ)
  | _, [] => []
  | base, a :: as => (a, base, (ws.word a).length) :: blocksFrom ws (base + (ws.word a).length) as

/-- The letters of the blocks. -/
def blockLetters (bl : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) := bl.flatMap fun b => (List.range b.2.2).map fun j => (b.1, j)

/-- The letters of the blocks of a list of addresses are the positions of their words. -/
theorem blockLetters_blocksFrom (ws : WordProgram) : ∀ (base : ℕ) (as : List ℕ),
    blockLetters (blocksFrom ws base as) = as.flatMap (Expr.posWord ws)
  | _, [] => rfl
  | base, a :: as => by
      simp only [blocksFrom, blockLetters, List.flatMap_cons]
      rw [← blockLetters, blockLetters_blocksFrom ws _ as]
      rfl

/-- The blocks of a list of addresses have as many letters as their words. -/
theorem length_blockLetters (ws : WordProgram) : ∀ (base : ℕ) (as : List ℕ),
    (blockLetters (blocksFrom ws base as)).length = (as.map fun a => (ws.word a).length).sum
  | _, [] => rfl
  | base, a :: as => by
      simp only [blocksFrom, blockLetters, List.flatMap_cons, List.length_append, List.length_map, List.length_range,
        List.map_cons, List.sum_cons]
      rw [← blockLetters, length_blockLetters ws _ as]

/-- Every block starts at or after the base, at a listed address, with the length of its word. -/
theorem blocksFrom_mem (ws : WordProgram) : ∀ (base : ℕ) (as : List ℕ) {b : ℕ × ℕ × ℕ}, b ∈ blocksFrom ws base as →
    base ≤ b.2.1 ∧ b.1 ∈ as ∧ b.2.2 = (ws.word b.1).length
  | _, [], _, h => by simp [blocksFrom] at h
  | base, a :: as, b, h => by
      simp only [blocksFrom, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨le_rfl, List.mem_cons_self, rfl⟩
      · obtain ⟨h1, h2, h3⟩ := blocksFrom_mem ws _ as h
        exact ⟨by omega, List.mem_cons_of_mem _ h2, h3⟩

/-- The blocks after `base` read the range of letters from `base` on. -/
theorem repIvs_max (ws : WordProgram) (base : ℕ) (as : List ℕ) (lo hi : ℕ) :
    repIvs (blocksFrom ws base as) lo hi = repIvs (blocksFrom ws base as) (max lo base) hi := by
  unfold repIvs
  refine List.filterMap_congr rfl fun b hb => ?_
  have := (blocksFrom_mem ws base as hb).1
  have e : max lo b.2.1 = max (max lo base) b.2.1 := by omega
  rw [e]

/-- **Every interval of copies lies in a word of the blocks.** -/
theorem repIvs_fit (ws : WordProgram) (base : ℕ) (as : List ℕ) (lo hi : ℕ) :
    ∀ iv ∈ repIvs (blocksFrom ws base as) lo hi, iv.1 ∈ as ∧ iv.2.1 + iv.2.2 ≤ (ws.word iv.1).length := by
  intro iv hiv
  unfold repIvs at hiv
  obtain ⟨b, hb, hbv⟩ := List.mem_filterMap.mp hiv
  obtain ⟨-, h2, h3⟩ := blocksFrom_mem ws base as hb
  split_ifs at hbv with hc
  simp only [Option.some.injEq] at hbv
  subst hbv
  refine ⟨h2, ?_⟩
  simp only
  rw [← h3]
  omega

/-- The blocks after `base` have no interval of copies for a range ending before `base`. -/
theorem repIvs_eq_nil (ws : WordProgram) (base : ℕ) (as : List ℕ) {lo hi : ℕ} (h : hi ≤ base) :
    repIvs (blocksFrom ws base as) lo hi = [] := by
  unfold repIvs
  rw [List.filterMap_eq_nil_iff]
  intro b hb
  have := (blocksFrom_mem ws base as hb).1
  rw [ite_eq_right_iff]
  intro hc
  omega

/-- **The intervals of copies of a range of letters read the copies of those letters**, for a reading of intervals
taking the letters of a word from its start. -/
theorem repIvs_spec (ws : WordProgram) {β : Type} (cp : ℕ → List β) (d : β) :
    ∀ (base : ℕ) (as : List ℕ), (∀ a ∈ as, (cp a).length = (ws.word a).length) → ∀ (lo hi : ℕ), base ≤ lo →
      (repIvs (blocksFrom ws base as) lo hi).flatMap (fun r => ((cp r.1).drop r.2.1).take r.2.2) =
        (((blockLetters (blocksFrom ws base as)).drop (lo - base)).take (hi - lo)).map
          fun y => (cp y.1).getD y.2 d
  | base, [], _, lo, hi, _ => by simp [repIvs, blocksFrom, blockLetters]
  | base, a :: as, hcp, lo, hi, hb => by
      have hcpa : (cp a).length = (ws.word a).length := hcp a List.mem_cons_self
      have hcp' : ∀ a' ∈ as, (cp a').length = (ws.word a').length := fun a' h => hcp a' (List.mem_cons_of_mem _ h)
      have hsplit : repIvs (blocksFrom ws base (a :: as)) lo hi =
          (if max lo base < min hi (base + (ws.word a).length) then
            [(a, max lo base - base, min hi (base + (ws.word a).length) - max lo base)] else []) ++
            repIvs (blocksFrom ws (base + (ws.word a).length) as) lo hi := by
        simp only [repIvs, blocksFrom, List.filterMap_cons]
        split_ifs <;> simp
      have hletters : blockLetters (blocksFrom ws base (a :: as)) =
          (List.range (ws.word a).length).map (fun j => (a, j)) ++
            blockLetters (blocksFrom ws (base + (ws.word a).length) as) := by
        simp [blocksFrom, blockLetters]
      rw [hsplit, List.flatMap_append, hletters]
      by_cases hlo : base + (ws.word a).length ≤ lo
      · -- the first word lies before the range
        rw [ite_eq_right (by omega), List.flatMap_nil, List.nil_append,
          repIvs_spec ws cp d _ as hcp' lo hi hlo, List.drop_append,
          List.drop_eq_nil_of_le (as := (List.range (ws.word a).length).map fun j => (a, j)) (by simp; omega),
          List.nil_append]
        simp only [List.length_map, List.length_range]
        rw [Nat.sub_sub]
      · by_cases hhi : hi ≤ lo
        · -- the range is empty
          rw [ite_eq_right (by omega), repIvs_eq_nil ws _ as (by omega)]
          simp [show hi - lo = 0 by omega]
        · -- the range starts in the first word
          rw [ite_eq_left (by omega), List.flatMap_singleton, repIvs_max ws _ as lo hi,
            repIvs_spec ws cp d _ as hcp' _ hi (le_max_right _ _), List.drop_append_of_le_length (by simp; omega),
            List.take_append, List.map_append]
          have e1 : max lo base = lo := by omega
          have e2 : max lo (base + (ws.word a).length) = base + (ws.word a).length := by omega
          rw [e1, e2, Nat.sub_self, List.drop_zero]
          congr 1
          · refine List.ext_getElem (by simp [hcpa]; omega) fun i h1 h2 => ?_
            simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at h1; omega), Option.getD_some]
          · simp only [List.length_drop, List.length_map, List.length_range]
            congr 2
            omega

/-- **The copies counted by the intervals of a range of letters** within the blocks. -/
theorem repLen_repIvs (ws : WordProgram) (base : ℕ) (as : List ℕ) {lo hi : ℕ} (hb : base ≤ lo)
    (hhi : hi ≤ base + (as.map fun a => (ws.word a).length).sum) :
    repLen (repIvs (blocksFrom ws base as) lo hi) = hi - lo := by
  have h := congrArg List.length (repIvs_spec ws (fun a => (List.range (ws.word a).length).map fun j => (j, false))
    (0, false) base as (fun a _ => by simp) lo hi hb)
  rw [List.length_flatMap, List.length_map, List.length_take, List.length_drop, length_blockLetters] at h
  have hfit := repIvs_fit ws base as lo hi
  have hsum : ((repIvs (blocksFrom ws base as) lo hi).map fun r =>
      ((((List.range (ws.word r.1).length).map fun j => (j, false)).drop r.2.1).take r.2.2).length) =
      (repIvs (blocksFrom ws base as) lo hi).map fun r => r.2.2 := by
    refine List.map_congr_left fun r hr => ?_
    have := (hfit r hr).2
    simp only [List.length_take, List.length_drop, List.length_map, List.length_range]
    omega
  rw [hsum] at h
  unfold repLen
  rw [h]
  omega

end SymPlGH.Record.Direct.OrbitKeys

module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.TestInstances

/-!
# The test inputs are valid overlap inputs

Theorem 15.22 (the test overlaps). Each test word is a union of copies of the regions
of the word; every placement of a covering block list fits its copies, and the placements of the
kets (and of the bras) partition the positions of the test word (`normRaw_valid`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Tests

open Twist
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The positions of placed blocks are the mapped positions. -/
theorem positions_placed (spinors : SpinorList L S) (τ : ℕ → Bool) (f : ℕ → ℕ) (bl : List (Block spinors.size)) :
    positions (bl.map (placeBlock spinors τ f)) = (positions bl).map f := by
  unfold positions
  induction bl with
  | nil => rfl
  | cons β bl ih => simp [placeBlock, ih]

/-- **A placement of a fitting block list fits the copies.** -/
theorem placed_fit (spinors : SpinorList L S) (τ : ℕ → Bool) (f : ℕ → ℕ) {w W : List (Fin S.types)}
    {bl : List (Block spinors.size)} (fit : BlocksFit spinors w bl)
    (hf : ∀ p, p < w.length → W[f p]? = w[p]?)
    (hinj : ∀ p q, p < w.length → q < w.length → f p = f q → p = q) :
    BlocksFit (twistSpinors spinors) W (bl.map (placeBlock spinors τ f)) := by
  have lt : ∀ p ∈ positions bl, p < w.length := Doubling.blocks_fit_lt spinors fit
  refine ⟨?_, ?_⟩
  · rw [positions_placed]
    exact List.Nodup.map_on (fun p hp q hq e => hinj p q (lt p hp) (lt q hq) e) fit.1
  · intro β hβ
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hβ
    simp only [placeBlock, sites_tIdx, List.map_map]
    rw [← fit.2 γ hγ]
    refine List.map_congr_left fun p hp => ?_
    exact hf p (lt p (List.mem_flatMap.mpr ⟨γ, hγ, hp⟩))

/-- **Placements partitioning the test word cover it.** -/
theorem placed_cover (spinors : SpinorList L S) {w W : List (Fin S.types)}
    (parts : List ((ℕ → Bool) × (ℕ → ℕ) × List (Block spinors.size)))
    (fit : ∀ π ∈ parts, BlocksCover spinors w π.2.2)
    (hf : ∀ π ∈ parts, ∀ p, p < w.length → W[π.2.1 p]? = w[p]?)
    (hinj : ∀ π ∈ parts, ∀ p q, p < w.length → q < w.length → π.2.1 p = π.2.1 q → p = q)
    (disj : parts.Pairwise fun π π' => ∀ p q, p < w.length → q < w.length → π.2.1 p ≠ π'.2.1 q)
    (onto : ∀ k, k < W.length ↔ ∃ π ∈ parts, ∃ p, p < w.length ∧ π.2.1 p = k) :
    BlocksCover (twistSpinors spinors) W
      (parts.flatMap fun π => π.2.2.map (placeBlock spinors π.1 π.2.1)) := by
  have lt : ∀ π ∈ parts, ∀ p ∈ positions π.2.2, p < w.length :=
    fun π hπ => Doubling.blocks_fit_lt spinors (fit π hπ).1
  have hpos : positions (parts.flatMap fun π => π.2.2.map (placeBlock spinors π.1 π.2.1)) =
      parts.flatMap fun π => (positions π.2.2).map π.2.1 := by
    unfold positions
    rw [List.flatMap_assoc]
    congr 1
    funext π
    exact positions_placed spinors π.1 π.2.1 π.2.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hpos, List.nodup_flatMap]
    refine ⟨fun π hπ => List.Nodup.map_on (fun p hp q hq e =>
      hinj π hπ p q (lt π hπ p hp) (lt π hπ q hq) e) (fit π hπ).1.1, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ disj
    intro π π' hπ hπ' h
    show List.Disjoint _ _
    rw [List.disjoint_left]
    intro k hk hk'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
    obtain ⟨q, hq, e⟩ := List.mem_map.mp hk'
    exact h p q (lt π hπ p hp) (lt π' hπ' q hq) e.symm
  · intro β hβ
    obtain ⟨π, hπ, hβ'⟩ := List.mem_flatMap.mp hβ
    exact (placed_fit spinors π.1 π.2.1 (fit π hπ).1 (hf π hπ) (hinj π hπ)).2 β hβ'
  · intro k
    rw [hpos, onto, List.mem_flatMap]
    constructor
    · rintro ⟨π, hπ, hk⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
      exact ⟨π, hπ, p, lt π hπ p hp, rfl⟩
    · rintro ⟨π, hπ, p, hp, rfl⟩
      exact ⟨π, hπ, List.mem_map.mpr ⟨p, ((fit π hπ).2 p).mpr hp, rfl⟩⟩

/-- The norm test word has twice the length of the word. -/
theorem length_normWord (w : List (Fin S.types)) {j : ℕ} (hj : j ≤ w.length) :
    (normWord w j).length = 2 * w.length := by
  simp [normWord, List.length_take, List.length_drop, Nat.min_eq_left hj]; omega

/-- The norm test word carries the site of the word at each placed position. -/
theorem normWord_get (w : List (Fin S.types)) {j : ℕ} (hj : j ≤ w.length) (cA cB : ℕ) (hA : cA < 2)
    (hB : cB < 2) (p : ℕ) (hp : p < w.length) : (normWord w j)[placeN j w.length cA cB p]? = w[p]? := by
  have hmin : min j w.length = j := Nat.min_eq_left hj
  unfold normWord placeN
  interval_cases cA <;> interval_cases cB <;>
    simp only [List.getElem?_append, List.length_append, List.length_take, List.length_drop, hmin,
      List.getElem?_take, List.getElem?_drop] <;>
    split_ifs <;> first | omega | (congr 1; omega)

/-- **The norm test input is valid.** -/
theorem normRaw_valid (spinors : SpinorList L S) {raw : RawProductPair S spinors.size}
    (valid : OverlapValid spinors raw) {j : ℕ} (hj : j ≤ raw.1.length) :
    OverlapValid (twistSpinors spinors) (normRaw spinors raw j) := by
  set n := raw.1.length
  have inj : ∀ cA cB, cA < 2 → cB < 2 → ∀ p q, p < n → q < n →
      placeN j n cA cB p = placeN j n cA cB q → p = q := by
    intro cA cB hA hB p q hp hq e
    unfold placeN at e
    split_ifs at e <;> interval_cases cA <;> interval_cases cB <;> omega
  have hlen := length_normWord raw.1 hj
  constructor
  · have e : (normRaw spinors raw j).2.1 =
        [((fun _ => false : ℕ → Bool), placeN j n 0 0, raw.2.1),
          ((fun p => decide (p < j) : ℕ → Bool), placeN j n 1 1, raw.2.2)].flatMap
          fun π => π.2.2.map (placeBlock spinors π.1 π.2.1) := by
      simp [normRaw, n]
    rw [e]
    refine placed_cover spinors (w := raw.1) _ ?_ ?_ ?_ ?_ ?_
    · intro π hπ; simp at hπ; rcases hπ with rfl | rfl; exacts [valid.1, valid.2]
    · intro π hπ; simp at hπ; rcases hπ with rfl | rfl <;> exact normWord_get raw.1 hj _ _ (by omega) (by omega)
    · intro π hπ; simp at hπ; rcases hπ with rfl | rfl <;> exact inj _ _ (by omega) (by omega)
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        List.Pairwise.nil, and_true]
      refine ⟨fun p q hp hq e => ?_, fun _ h => h.elim⟩
      unfold placeN at e; split_ifs at e <;> omega
    · intro k
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      rw [show (normRaw spinors raw j).1 = normWord raw.1 j from rfl, hlen]
      constructor
      · intro hk
        by_cases c1 : k < j
        · exact Or.inl ⟨k, by omega, by simp [placeN, c1]⟩
        by_cases c2 : k < 2 * j
        · exact Or.inr ⟨k - j, by omega, by simp [placeN]; split_ifs <;> omega⟩
        by_cases c3 : k < n + j
        · exact Or.inl ⟨k - j, by omega, by simp [placeN]; split_ifs <;> omega⟩
        · exact Or.inr ⟨k - n, by omega, by simp [placeN]; split_ifs <;> omega⟩
      · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) <;> unfold placeN <;> split_ifs <;> omega
  · have e : (normRaw spinors raw j).2.2 =
        [((fun _ => false : ℕ → Bool), placeN j n 1 0, raw.2.1),
          ((fun _ => false : ℕ → Bool), placeN j n 0 1, raw.2.2)].flatMap
          fun π => π.2.2.map (placeBlock spinors π.1 π.2.1) := by
      simp [normRaw, n]
    rw [e]
    refine placed_cover spinors (w := raw.1) _ ?_ ?_ ?_ ?_ ?_
    · intro π hπ; simp at hπ; rcases hπ with rfl | rfl; exacts [valid.1, valid.2]
    · intro π hπ; simp at hπ; rcases hπ with rfl | rfl <;> exact normWord_get raw.1 hj _ _ (by omega) (by omega)
    · intro π hπ; simp at hπ; rcases hπ with rfl | rfl <;> exact inj _ _ (by omega) (by omega)
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        List.Pairwise.nil, and_true]
      refine ⟨fun p q hp hq e => ?_, fun _ h => h.elim⟩
      unfold placeN at e; split_ifs at e <;> omega
    · intro k
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      rw [show (normRaw spinors raw j).1 = normWord raw.1 j from rfl, hlen]
      constructor
      · intro hk
        by_cases c1 : k < j
        · exact Or.inr ⟨k, by omega, by simp [placeN, c1]⟩
        by_cases c2 : k < 2 * j
        · exact Or.inl ⟨k - j, by omega, by simp [placeN]; split_ifs <;> omega⟩
        by_cases c3 : k < n + j
        · exact Or.inl ⟨k - j, by omega, by simp [placeN]; split_ifs <;> omega⟩
        · exact Or.inr ⟨k - n, by omega, by simp [placeN]; split_ifs <;> omega⟩
      · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) <;> unfold placeN <;> split_ifs <;> omega

/-- The kernel test word has four times the length of the word. -/
theorem length_kernWord (w : List (Fin S.types)) {j : ℕ} (hj : j < w.length) :
    (kernWord w w j).length = 4 * w.length := by
  simp [kernWord, List.length_take, List.length_drop, Nat.min_eq_left hj.le]; omega

/-- The kernel test word carries the site of the word at each placed position. -/
theorem kernWord_get (w : List (Fin S.types)) {j : ℕ} (hj : j < w.length) (cA cJ cC : ℕ) (hA : cA < 4)
    (hJ : cJ < 4) (hC : cC < 4) (p : ℕ) (hp : p < w.length) :
    (kernWord w w j)[placeK j w.length cA cJ cC p]? = w[p]? := by
  have l1 : (w.take j).length = j := by simp; omega
  have l2 : ((w.drop j).take 1).length = 1 := by simp; omega
  have l3 : (w.drop (j + 1)).length = w.length - j - 1 := by simp; omega
  unfold kernWord placeK
  split_ifs with h1 h2
  · interval_cases cA <;>
    simp (disch := (simp only [List.length_append, l1, l2, l3]; omega)) only
      [List.getElem?_append_left, List.getElem?_append_right] <;>
    simp only [List.getElem?_take, List.length_append, l1] <;>
    (try split_ifs) <;> congr 1 <;> omega
  · subst h2
    interval_cases cJ <;>
    simp (disch := (simp only [List.length_append, l1, l2, l3]; omega)) only
      [List.getElem?_append_left, List.getElem?_append_right] <;>
    simp only [List.getElem?_take, List.getElem?_drop, List.length_append, l1, l2] <;>
    (try split_ifs) <;> congr 1 <;> omega
  · interval_cases cC <;>
    simp (disch := (simp only [List.length_append, l1, l2, l3]; omega)) only
      [List.getElem?_append_left, List.getElem?_append_right] <;>
    simp only [List.getElem?_drop, List.length_append, l1, l2, l3] <;>
    congr 1 <;> omega

/-- Placement of positions in a test word is injective. -/
theorem placeK_inj {j n cA cJ cC : ℕ} (hj : j < n) (hA : cA < 4) (hJ : cJ < 4) (hC : cC < 4) (p q : ℕ)
    (_hp : p < n) (_hq : q < n) (e : placeK j n cA cJ cC p = placeK j n cA cJ cC q) : p = q := by
  unfold placeK at e
  split_ifs at e <;> interval_cases cA <;> interval_cases cJ <;> interval_cases cC <;> omega

/-- The regions of a position of the word `A⁴ J⁴ C⁴`: its copy in each region. -/
theorem placeK_onto {j n : ℕ} (hj : j < n) (k : ℕ) (hk : k < 4 * n) :
    (k < 4 * j ∧ k / j < 4 ∧ placeK j n (k / j) 0 0 (k % j) = k ∧ k % j < n ∧
      ∀ cJ cC, placeK j n (k / j) cJ cC (k % j) = k) ∨
    (4 * j ≤ k ∧ k < 4 * j + 4 ∧ ∀ cA cC, placeK j n cA (k - 4 * j) cC j = k) ∨
    (4 * j + 4 ≤ k ∧ (k - 4 * j - 4) / (n - j - 1) < 4 ∧ j + 1 + (k - 4 * j - 4) % (n - j - 1) < n ∧
      ∀ cA cJ, placeK j n cA cJ ((k - 4 * j - 4) / (n - j - 1)) (j + 1 + (k - 4 * j - 4) % (n - j - 1)) = k) := by
  by_cases c1 : k < 4 * j
  · left
    have hj0 : 0 < j := by omega
    have hmod := Nat.mod_lt k hj0
    have hdiv : k / j < 4 := by rw [Nat.div_lt_iff_lt_mul hj0]; omega
    have hdm := Nat.div_add_mod k j
    refine ⟨c1, hdiv, ?_, by omega, ?_⟩
    · unfold placeK; simp only [hmod, ↓reduceIte]; rw [mul_comm] at hdm; omega
    · intro cJ cC; unfold placeK; simp only [hmod, ↓reduceIte]; rw [mul_comm] at hdm; omega
  by_cases c2 : k < 4 * j + 4
  · right; left
    exact ⟨by omega, c2, fun cA cC => by unfold placeK; simp; omega⟩
  · right; right
    have hn : 0 < n - j - 1 := by omega
    have hmod := Nat.mod_lt (k - 4 * j - 4) hn
    have hdiv : (k - 4 * j - 4) / (n - j - 1) < 4 := by rw [Nat.div_lt_iff_lt_mul hn]; omega
    have hdm := Nat.div_add_mod (k - 4 * j - 4) (n - j - 1)
    refine ⟨by omega, hdiv, by omega, fun cA cJ => ?_⟩
    unfold placeK
    have n1 : ¬ (j + 1 + (k - 4 * j - 4) % (n - j - 1)) < j := by omega
    have n2 : ¬ (j + 1 + (k - 4 * j - 4) % (n - j - 1)) = j := by omega
    simp only [n1, n2, ↓reduceIte]
    rw [mul_comm] at hdm
    omega

/-- The quotient of `a k + p` by `k` determines `a`. -/
theorem mul_add_inj {a a' k p q : ℕ} (hp : p < k) (hq : q < k) (e : a * k + p = a' * k + q) : a = a' := by
  have hk : 0 < k := by omega
  have h1 : (a * k + p) / k = a := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hp, zero_add]
  have h2 : (a' * k + q) / k = a' := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hq, zero_add]
  rw [← h1, ← h2, e]

/-- Placements with different copy labels are different. -/
theorem placeK_ne {j n a b c a' b' c' : ℕ} (hj : j < n) (ha : a < 4) (hb : b < 4) (hc : c < 4) (ha' : a' < 4)
    (hb' : b' < 4) (hc' : c' < 4) (da : a ≠ a') (db : b ≠ b') (dc : c ≠ c') (p q : ℕ) (hp : p < n) (hq : q < n) :
    placeK j n a b c p ≠ placeK j n a' b' c' q := by
  have m1 : a * j ≤ 3 * j := Nat.mul_le_mul_right _ (by omega)
  have m2 : a' * j ≤ 3 * j := Nat.mul_le_mul_right _ (by omega)
  have m3 : c * (n - j - 1) ≤ 3 * (n - j - 1) := Nat.mul_le_mul_right _ (by omega)
  have m4 : c' * (n - j - 1) ≤ 3 * (n - j - 1) := Nat.mul_le_mul_right _ (by omega)
  intro e
  unfold placeK at e
  split_ifs at e with h1 h2 h3 h4 h5 h6 h7 h8
  all_goals first
    | omega
    | exact da (mul_add_inj (k := j) (by omega) (by omega) e)
    | exact dc (mul_add_inj (k := n - j - 1) (p := p - j - 1) (q := q - j - 1) (by omega) (by omega) (by omega))

/-- Four placements by copy triples that are a permutation of the copies in every region cover
the word `A⁴ J⁴ C⁴`. -/
theorem kern_cover (spinors : SpinorList L S) {raw : RawProductPair S spinors.size} {j : ℕ} (hj : j < raw.1.length)
    (τ : Fin 4 → ℕ → Bool) (cA cJ cC : Fin 4 → ℕ) (blocks : Fin 4 → List (Block spinors.size))
    (hb : ∀ i, BlocksCover spinors raw.1 (blocks i))
    (hA : ∀ i, cA i < 4) (hJ : ∀ i, cJ i < 4) (hC : ∀ i, cC i < 4)
    (pA : ∀ c < 4, ∃ i, cA i = c) (pJ : ∀ c < 4, ∃ i, cJ i = c) (pC : ∀ c < 4, ∃ i, cC i = c)
    (dA : ∀ i i', i ≠ i' → cA i ≠ cA i') (dJ : ∀ i i', i ≠ i' → cJ i ≠ cJ i')
    (dC : ∀ i i', i ≠ i' → cC i ≠ cC i') :
    BlocksCover (twistSpinors spinors) (kernWord raw.1 raw.1 j)
      ((List.finRange 4).flatMap fun i =>
        (blocks i).map (placeBlock spinors (τ i) (placeK j raw.1.length (cA i) (cJ i) (cC i)))) := by
  set n := raw.1.length
  have e : ((List.finRange 4).flatMap fun i =>
      (blocks i).map (placeBlock spinors (τ i) (placeK j n (cA i) (cJ i) (cC i)))) =
      ((List.finRange 4).map fun i => (τ i, placeK j n (cA i) (cJ i) (cC i), blocks i)).flatMap
        fun π => π.2.2.map (placeBlock spinors π.1 π.2.1) := by
    rw [List.flatMap_map]
  rw [e]
  have hlen := length_kernWord raw.1 hj
  refine placed_cover spinors (w := raw.1) _ ?_ ?_ ?_ ?_ ?_
  · intro π hπ; obtain ⟨i, -, rfl⟩ := List.mem_map.mp hπ; exact hb i
  · intro π hπ; obtain ⟨i, -, rfl⟩ := List.mem_map.mp hπ
    exact kernWord_get raw.1 hj _ _ _ (hA i) (hJ i) (hC i)
  · intro π hπ; obtain ⟨i, -, rfl⟩ := List.mem_map.mp hπ
    exact placeK_inj hj (hA i) (hJ i) (hC i)
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange 4)
    intro i i' _ _ hne p q hp hq heq
    have a1 := hA i; have a2 := hA i'; have j1 := hJ i; have j2 := hJ i'; have c1 := hC i; have c2 := hC i'
    exact placeK_ne hj a1 j1 c1 a2 j2 c2 (dA i i' hne) (dJ i i' hne) (dC i i' hne) p q hp hq heq
  · intro k
    simp only [List.mem_map, List.mem_finRange, true_and, exists_exists_eq_and]
    rw [hlen]
    constructor
    · intro hk
      rcases placeK_onto hj k hk with ⟨-, hd, -, hm, h⟩ | ⟨h1, h2, h⟩ | ⟨-, hd, hm, h⟩
      · obtain ⟨i, hi⟩ := pA _ hd
        exact ⟨i, k % j, hm, by rw [hi]; exact h _ _⟩
      · obtain ⟨i, hi⟩ := pJ (k - 4 * j) (by omega)
        exact ⟨i, j, hj, by rw [hi]; exact h _ _⟩
      · obtain ⟨i, hi⟩ := pC _ hd
        exact ⟨i, _, hm, by rw [hi]; exact h _ _⟩
    · rintro ⟨i, p, hp, rfl⟩
      have m1 : cA i * j ≤ 3 * j := Nat.mul_le_mul_right _ (by have := hA i; omega)
      have m3 : cC i * (n - j - 1) ≤ 3 * (n - j - 1) := Nat.mul_le_mul_right _ (by have := hC i; omega)
      have := hJ i
      unfold placeK; split_ifs <;> omega

/-- **The kernel test input is valid.** -/
theorem kernRaw_valid (spinors : SpinorList L S) {raw : RawProductPair S spinors.size}
    (valid : OverlapValid spinors raw) {j : ℕ} (hj : j < raw.1.length) :
    OverlapValid (twistSpinors spinors) (kernRaw spinors raw raw j) := by
  have bl : ∀ i : Fin 4, BlocksCover spinors raw.1 (![raw.2.1, raw.2.2, raw.2.1, raw.2.2] i) := by
    intro i; fin_cases i <;> simp [valid.1, valid.2]
  constructor
  · have e : (kernRaw spinors raw raw j).2.1 = (List.finRange 4).flatMap fun i =>
        (![raw.2.1, raw.2.2, raw.2.1, raw.2.2] i).map (placeBlock spinors
          (![fun p => decide (p ≤ j), fun _ => false, fun p => decide (p < j), fun p => decide (p = j)] i)
          (placeK j raw.1.length (![0, 1, 2, 3] i) (![0, 1, 2, 3] i) (![0, 1, 2, 3] i))) := by
      simp [kernRaw, List.finRange_succ, Fin.succ]
    rw [e]
    exact kern_cover spinors hj _ _ _ _ _ bl (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have e : (kernRaw spinors raw raw j).2.2 = (List.finRange 4).flatMap fun i =>
        (![raw.2.1, raw.2.2, raw.2.1, raw.2.2] i).map (placeBlock spinors (fun _ => false)
          (placeK j raw.1.length (![1, 0, 3, 2] i) (![2, 3, 0, 1] i) (![0, 1, 2, 3] i))) := by
      simp [kernRaw, List.finRange_succ, Fin.succ]
    rw [e]
    exact kern_cover spinors hj _ _ _ _ _ bl (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The norm test input of an input read in an overfield is valid. -/
theorem norm_valid (spinors : SpinorList L S) {L' : ExactFieldPresentation} (ι : L.K →+* L'.K)
    (x : OverlapInstance (spinors.map ι)) (j : ℕ) (hj : j ≤ x.val.1.length) :
    OverlapValid ((twistSpinors spinors).map ι) (normRaw spinors x.val j) :=
  normRaw_valid spinors x.2 hj

/-- The kernel test input of an input read in an overfield is valid. -/
theorem kern_valid (spinors : SpinorList L S) {L' : ExactFieldPresentation} (ι : L.K →+* L'.K)
    (x : OverlapInstance (spinors.map ι)) (j : ℕ) (hj : j < x.val.1.length) :
    OverlapValid ((twistSpinors spinors).map ι) (kernRaw spinors x.val x.val j) :=
  kernRaw_valid spinors x.2 hj

end Tests

end SymPlGH.Evaluation.Odd.Overlap

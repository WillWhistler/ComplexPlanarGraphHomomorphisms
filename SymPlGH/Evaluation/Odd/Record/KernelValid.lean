module

public import SymPlGH.Evaluation.Odd.Record.KernelPlaced

/-!
# The overlap of the kernel test is valid

Theorem 15.22.

For two pairs on words of one length whose trees cover their words, whose caps fit them and cover the same positions,
and a window off these positions on which the two words agree with no free position between two positions of the
window (`KernelHyp`), both lists of the overlap of the kernel test cover its word (`kernelRaw_valid`): every
position of the word is the image of exactly one site of each list.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace KernelLists

open SymPlGH.Evaluation.Odd.Overlap Koszul KernelSign Twist Tests Doubling
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L' : ExactFieldPresentation} {S : SiteAlphabet} (sp : SpinorList L' S)

/-- **The hypotheses of the kernel test**: the trees cover the two words of one length, the caps fit them and cover
the same positions, and the window lies off these positions, on positions where the two words agree, with every
other position on one side of the whole window. -/
structure KernelHyp (raw raw' : RawProductPair S sp.size) (Y : List ℕ) : Prop where
  len : raw'.1.length = raw.1.length
  coverT : BlocksCover sp raw.1 raw.2.1
  coverT' : BlocksCover sp raw'.1 raw'.2.1
  fitC : BlocksFit sp raw.1 raw.2.2
  fitC' : BlocksFit sp raw'.1 raw'.2.2
  cov' : ∀ p, p ∈ positions raw'.2.2 ↔ p ∈ positions raw.2.2
  winLt : ∀ p ∈ Y, p < raw.1.length
  winCov : ∀ p ∈ Y, p ∉ positions raw.2.2
  winEq : ∀ p ∈ Y, raw'.1[p]? = raw.1[p]?
  contig : ∀ x < raw.1.length, x ∉ positions raw.2.2 → x ∉ Y → ∀ y ∈ Y, ∀ y' ∈ Y, (y < x ↔ y' < x)

/-- A list of length `N` containing every number below `N` has no repetition. -/
theorem nodup_of_cover {l : List ℕ} {N : ℕ} (hlen : l.length = N) (hcov : ∀ i < N, i ∈ l) : l.Nodup := by
  classical
  have hsub : Finset.range N ⊆ l.toFinset := fun i hi => List.mem_toFinset.mpr (hcov i (Finset.mem_range.mp hi))
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_range, List.card_toFinset] at h1
  have h2 := (List.dedup_sublist l).length_le
  have heq : l.dedup = l := (List.dedup_sublist l).eq_of_length (by omega)
  rw [← heq]
  exact List.nodup_dedup l

/-- A list of length `N` containing every number below `N` has no repetition and holds no other number. -/
theorem cover_of_length {l : List ℕ} {N : ℕ} (hlen : l.length = N) (hcov : ∀ i < N, i ∈ l) :
    l.Nodup ∧ ∀ p, p ∈ l ↔ p < N := by
  classical
  have nd := nodup_of_cover hlen hcov
  refine ⟨nd, fun p => ⟨fun hp => ?_, hcov p⟩⟩
  have hsub : Finset.range N ⊆ l.toFinset := fun i hi => List.mem_toFinset.mpr (hcov i (Finset.mem_range.mp hi))
  have hcard : l.toFinset.card ≤ (Finset.range N).card := by
    rw [List.toFinset_card_of_nodup nd, Finset.card_range, hlen]
  have hp' : p ∈ l.toFinset := List.mem_toFinset.mpr hp
  rw [← Finset.eq_of_subset_of_card_le hsub hcard] at hp'
  exact Finset.mem_range.mp hp'

/-- The positions of a concatenation of four block lists are the concatenation of their positions. -/
theorem positions_app4 {m : ℕ} (l₁ l₂ l₃ l₄ : List (Block m)) :
    positions (l₁ ++ l₂ ++ l₃ ++ l₄) = positions l₁ ++ positions l₂ ++ positions l₃ ++ positions l₄ := by
  simp [positions]

/-- The blocks of a placed list sit on the sites of their spinors when the placement keeps the sites. -/
theorem placed_sites {w W : List (Fin S.types)} (τ : ℕ → Bool) (f : ℕ → ℕ) {bl : List (Block sp.size)}
    (fit : ∀ β ∈ bl, β.2.map (fun p => w[p]?) = (sp.sites β.1).map some)
    (hf : ∀ p ∈ positions bl, W[f p]? = w[p]?) :
    ∀ β ∈ bl.map (placeBlock sp τ f), β.2.map (fun p => W[p]?) = ((twistSpinors sp).sites β.1).map some := by
  intro β hβ
  obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hβ
  simp only [placeBlock, sites_tIdx, List.map_map]
  rw [← fit γ hγ]
  refine List.map_congr_left fun p hp => ?_
  exact hf p (List.mem_flatMap.mpr ⟨γ, hγ, hp⟩)

/-- Blocks on the sites of their spinors whose positions are as many as the positions of the word and reach all of
them cover the word. -/
theorem cover_of_sites {W : List (Fin S.types)} {bl : List (Block (twistSpinors sp).size)}
    (hfit : ∀ β ∈ bl, β.2.map (fun p => W[p]?) = ((twistSpinors sp).sites β.1).map some)
    (hlen : (positions bl).length = W.length) (hcov : ∀ i < W.length, i ∈ positions bl) :
    BlocksCover (twistSpinors sp) W bl :=
  ⟨⟨(cover_of_length hlen hcov).1, hfit⟩, (cover_of_length hlen hcov).2⟩

/-- Every element of `Fin 3` is `0`, `1` or `2`. -/
theorem fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp

section Place

variable {c : ℕ → Fin 3} {n p : ℕ}

/-- At a covered position the bra position of the first tree is the third-copy position. -/
theorem kBraA_of_zero (hc : c p = 0) : kBraA c n p = kR3 c n p := by
  unfold kBraA
  rw [ite_eq_left hc]

/-- At a window position the bra position of the first tree is the second-copy position. -/
theorem kBraA_of_one (hc : c p = 1) : kBraA c n p = kR2 n p := by
  have h0 : c p ≠ 0 := by rw [hc]; decide
  unfold kBraA
  rw [ite_eq_right h0, ite_eq_left hc]

/-- At a position of class `2` the bra position of the first tree is the position itself. -/
theorem kBraA_of_two (hc : c p = 2) : kBraA c n p = p := by
  have h0 : c p ≠ 0 := by rw [hc]; decide
  have h1 : c p ≠ 1 := by rw [hc]; decide
  unfold kBraA
  rw [ite_eq_right h0, ite_eq_right h1]

/-- At a covered position the bra position of the second tree is the fourth-copy position. -/
theorem kBraB_of_zero (hc : c p = 0) : kBraB c n p = kR4 c n p := by
  unfold kBraB
  rw [ite_eq_left hc]

/-- At a window position the bra position of the second tree is the position itself. -/
theorem kBraB_of_one (hc : c p = 1) : kBraB c n p = p := by
  have h0 : c p ≠ 0 := by rw [hc]; decide
  unfold kBraB
  rw [ite_eq_right h0, ite_eq_left hc]

/-- At a position of class `2` the bra position of the second tree is the second-copy position. -/
theorem kBraB_of_two (hc : c p = 2) : kBraB c n p = kR2 n p := by
  have h0 : c p ≠ 0 := by rw [hc]; decide
  have h1 : c p ≠ 1 := by rw [hc]; decide
  unfold kBraB
  rw [ite_eq_right h0, ite_eq_right h1]

end Place

variable {sp} {raw raw' : RawProductPair S sp.size} {Y : List ℕ}

namespace KernelHyp

variable (h : KernelHyp sp raw raw' Y)
include h

/-- The tree blocks of the first pair cover exactly the positions of the word. -/
theorem posTa_iff {p : ℕ} : p ∈ positions raw.2.1 ↔ p < raw.1.length := h.coverT.2 p

/-- The tree blocks of the second pair cover exactly the positions below the common length. -/
theorem posTb_iff {p : ℕ} : p ∈ positions raw'.2.1 ↔ p < raw.1.length := by
  rw [h.coverT'.2 p, h.len]

/-- The cap blocks of the first pair cover exactly the positions of class `0`. -/
theorem posCa_iff {p : ℕ} :
    p ∈ positions raw.2.2 ↔ p < raw.1.length ∧ kcls (positions raw.2.2) Y p = 0 := by
  rw [kcls_eq_zero]
  exact ⟨fun hp => ⟨blocks_fit_lt sp h.fitC p hp, hp⟩, fun hp => hp.2⟩

/-- The cap blocks of the second pair cover exactly the positions of class `0`. -/
theorem posCb_iff {p : ℕ} :
    p ∈ positions raw'.2.2 ↔ p < raw.1.length ∧ kcls (positions raw.2.2) Y p = 0 := by
  rw [h.cov', h.posCa_iff]

/-- A position is of class `1` exactly when it lies in the window. -/
theorem cls_one_iff {p : ℕ} : kcls (positions raw.2.2) Y p = 1 ↔ p ∈ Y :=
  kcls_one_iff _ _ h.winCov

/-- At a window position the two words have the same site. -/
theorem win_type {p : ℕ} (hc : kcls (positions raw.2.2) Y p = 1) : raw'.1[p]? = raw.1[p]? :=
  h.winEq p (h.cls_one_iff.mp hc)

/-- The tree blocks of the first pair have as many positions as the word. -/
theorem length_posTa : (positions raw.2.1).length = raw.1.length := by
  have hp : (positions raw.2.1).Perm (List.range raw.1.length) :=
    (List.perm_ext_iff_of_nodup h.coverT.1.1 List.nodup_range).mpr fun p => by
      rw [List.mem_range, h.posTa_iff]
  rw [hp.length_eq, List.length_range]

/-- The tree blocks of the second pair have as many positions as the word. -/
theorem length_posTb : (positions raw'.2.1).length = raw.1.length := by
  have hp : (positions raw'.2.1).Perm (List.range raw.1.length) :=
    (List.perm_ext_iff_of_nodup h.coverT'.1.1 List.nodup_range).mpr fun p => by
      rw [List.mem_range, h.posTb_iff]
  rw [hp.length_eq, List.length_range]

/-- The cap blocks of the first pair have as many positions as there are covered positions. -/
theorem length_posCa :
    (positions raw.2.2).length = (idxK (kcls (positions raw.2.2) Y) raw.1.length 0).length := by
  have hp : (positions raw.2.2).Perm (idxK (kcls (positions raw.2.2) Y) raw.1.length 0) :=
    (List.perm_ext_iff_of_nodup h.fitC.1 (nodup_idxK 0)).mpr fun p => by rw [mem_idxK, h.posCa_iff]
  exact hp.length_eq

/-- The cap blocks of the second pair have as many positions as there are covered positions. -/
theorem length_posCb :
    (positions raw'.2.2).length = (idxK (kcls (positions raw.2.2) Y) raw.1.length 0).length := by
  have hp : (positions raw'.2.2).Perm (idxK (kcls (positions raw.2.2) Y) raw.1.length 0) :=
    (List.perm_ext_iff_of_nodup h.fitC'.1 (nodup_idxK 0)).mpr fun p => by rw [mem_idxK, h.posCb_iff]
  exact hp.length_eq

set_option quotPrecheck false in
local notation "N" => raw.1.length
set_option quotPrecheck false in
local notation "C" => kcls (positions raw.2.2) Y
set_option quotPrecheck false in
local notation "M" => (idxK (kcls (positions raw.2.2) Y) raw.1.length 0).length
set_option quotPrecheck false in
local notation "W" => kernelWord (kcls (positions raw.2.2) Y) raw.1 raw'.1

omit h in
/-- The rank of a covered position is below the number of covered positions. -/
theorem rankK_lt_M {p : ℕ} (hp : p < N) (hc : C p = 0) : rankK C N p < M := by
  have := rankK_lt (cls := C) hp
  rwa [hc] at this

/-! #### The sites of the word at the placements -/

/-- The kernel word agrees with the first word on the first copy. -/
theorem ty_id {p : ℕ} (hp : p < N) : W[p]? = raw.1[p]? := kernelWord_getElem?₁ rfl h.len hp

/-- The kernel word at the second-copy position of `p` is the site of the second word at `p`. -/
theorem ty_R2 {p : ℕ} (hp : p < N) : W[kR2 N p]? = raw'.1[p]? := kernelWord_getElem?₂ rfl h.len hp

/-- The kernel word at the third-copy position of a covered `p` is the site of the first word at `p`. -/
theorem ty_R3 {p : ℕ} (hp : p < N) (hc : C p = 0) : W[kR3 C N p]? = raw.1[p]? :=
  kernelWord_getElem?₃ rfl h.len hp hc

/-- The kernel word at the fourth-copy position of a covered `p` is the site of the second word at `p`. -/
theorem ty_R4 {p : ℕ} (hp : p < N) (hc : C p = 0) : W[kR4 C N p]? = raw'.1[p]? :=
  kernelWord_getElem?₄ rfl h.len hp hc

/-- The kernel word at the bra position of the second tree is the site of the second word. -/
theorem ty_braB {p : ℕ} (hp : p < N) : W[kBraB C N p]? = raw'.1[p]? := by
  rcases fin3_cases (C p) with hc | hc | hc
  · rw [kBraB_of_zero hc]; exact h.ty_R4 hp hc
  · rw [kBraB_of_one hc, h.ty_id hp, h.win_type hc]
  · rw [kBraB_of_two hc]; exact h.ty_R2 hp

/-- The kernel word at the bra position of the first tree is the site of the first word. -/
theorem ty_braA {p : ℕ} (hp : p < N) : W[kBraA C N p]? = raw.1[p]? := by
  rcases fin3_cases (C p) with hc | hc | hc
  · rw [kBraA_of_zero hc]; exact h.ty_R3 hp hc
  · rw [kBraA_of_one hc, h.ty_R2 hp, h.win_type hc]
  · rw [kBraA_of_two hc]; exact h.ty_id hp

/-! #### Every position of the word is reached -/

/-- Every position of the kernel word is reached by one of the four ket block lists: the first tree, the second caps,
the first caps, or the second tree. -/
theorem ket_reach {i : ℕ} (hi : i < 2 * N + 2 * M) :
    (∃ p ∈ positions raw.2.1, p = i) ∨ (∃ p ∈ positions raw'.2.2, kR4 C N p = i) ∨
      (∃ p ∈ positions raw.2.2, kR3 C N p = i) ∨ (∃ p ∈ positions raw'.2.1, kR2 N p = i) := by
  by_cases h1 : i < N
  · exact Or.inl ⟨i, h.posTa_iff.mpr h1, rfl⟩
  by_cases h2 : i < 2 * N
  · exact Or.inr (Or.inr (Or.inr ⟨i - N, h.posTb_iff.mpr (by omega), by unfold kR2; omega⟩))
  by_cases h3 : i < 2 * N + M
  · have hk : i - 2 * N < M := by omega
    obtain ⟨hlt, hc⟩ := getElem_idxK hk
    refine Or.inr (Or.inr (Or.inl ⟨_, h.posCa_iff.mpr ⟨hlt, hc⟩, ?_⟩))
    unfold kR3
    rw [rankK_getElem hk]
    omega
  · have hk : i - 2 * N - M < M := by omega
    obtain ⟨hlt, hc⟩ := getElem_idxK hk
    refine Or.inr (Or.inl ⟨_, h.posCb_iff.mpr ⟨hlt, hc⟩, ?_⟩)
    unfold kR4
    rw [rankK_getElem hk]
    omega

/-- Every position of the kernel word is reached by one of the four bra block lists: the first caps, the second tree,
the first tree, or the second caps. -/
theorem bra_reach {i : ℕ} (hi : i < 2 * N + 2 * M) :
    (∃ p ∈ positions raw.2.2, p = i) ∨ (∃ p ∈ positions raw'.2.1, kBraB C N p = i) ∨
      (∃ p ∈ positions raw.2.1, kBraA C N p = i) ∨ (∃ p ∈ positions raw'.2.2, kR2 N p = i) := by
  by_cases h1 : i < N
  · rcases fin3_cases (C i) with hc | hc | hc
    · exact Or.inl ⟨i, h.posCa_iff.mpr ⟨h1, hc⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨i, h.posTb_iff.mpr h1, kBraB_of_one hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, h.posTa_iff.mpr h1, kBraA_of_two hc⟩))
  by_cases h2 : i < 2 * N
  · have hp : i - N < N := by omega
    have he : kR2 N (i - N) = i := by unfold kR2; omega
    rcases fin3_cases (C (i - N)) with hc | hc | hc
    · exact Or.inr (Or.inr (Or.inr ⟨i - N, h.posCb_iff.mpr ⟨hp, hc⟩, he⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨i - N, h.posTa_iff.mpr hp, (kBraA_of_one hc).trans he⟩))
    · exact Or.inr (Or.inl ⟨i - N, h.posTb_iff.mpr hp, (kBraB_of_two hc).trans he⟩)
  by_cases h3 : i < 2 * N + M
  · have hk : i - 2 * N < M := by omega
    obtain ⟨hlt, hc⟩ := getElem_idxK hk
    refine Or.inr (Or.inr (Or.inl ⟨_, h.posTa_iff.mpr hlt, ?_⟩))
    rw [kBraA_of_zero hc]
    unfold kR3
    rw [rankK_getElem hk]
    omega
  · have hk : i - 2 * N - M < M := by omega
    obtain ⟨hlt, hc⟩ := getElem_idxK hk
    refine Or.inr (Or.inl ⟨_, h.posTb_iff.mpr hlt, ?_⟩)
    rw [kBraB_of_zero hc]
    unfold kR4
    rw [rankK_getElem hk]
    omega

/-! #### The two lists cover the word -/

/-- The kernel word has length `2 N + 2 M`, with `M` the number of covered positions. -/
theorem length_word : (kernelRaw sp C raw raw').1.length = 2 * N + 2 * M := length_kernelWord rfl h.len

omit h in
/-- The positions of the kets of the kernel test are those of the first tree, the second caps moved to the fourth
copy, the first caps moved to the third copy, and the second tree moved to the second copy. -/
theorem positions_kets : positions (kernelRaw sp C raw raw').2.1 =
    (positions raw.2.1).map id ++ (positions raw'.2.2).map (kR4 C N) ++ (positions raw.2.2).map (kR3 C N) ++
      (positions raw'.2.1).map (kR2 N) := by
  simp only [kernelRaw, positions_app4, positions_placed]

omit h in
/-- The positions of the bras of the kernel test are those of the first caps, the second tree at its bra positions,
the first tree at its bra positions, and the second caps moved to the second copy. -/
theorem positions_bras : positions (kernelRaw sp C raw raw').2.2 =
    (positions raw.2.2).map id ++ (positions raw'.2.1).map (kBraB C N) ++ (positions raw.2.1).map (kBraA C N) ++
      (positions raw'.2.2).map (kR2 N) := by
  simp only [kernelRaw, positions_app4, positions_placed]

/-- The kets of the kernel test cover the kernel word. -/
theorem kets_cover : BlocksCover (twistSpinors sp) (kernelRaw sp C raw raw').1 (kernelRaw sp C raw raw').2.1 := by
  refine cover_of_sites sp ?_ ?_ ?_
  · intro β hβ
    simp only [kernelRaw, List.mem_append] at hβ
    rcases hβ with ((hβ | hβ) | hβ) | hβ
    · exact placed_sites sp _ _ h.coverT.1.2 (fun p hp => h.ty_id (h.posTa_iff.mp hp)) β hβ
    · exact placed_sites sp _ _ h.fitC'.2
        (fun p hp => h.ty_R4 (h.posCb_iff.mp hp).1 (h.posCb_iff.mp hp).2) β hβ
    · exact placed_sites sp _ _ h.fitC.2
        (fun p hp => h.ty_R3 (h.posCa_iff.mp hp).1 (h.posCa_iff.mp hp).2) β hβ
    · exact placed_sites sp _ _ h.coverT'.1.2 (fun p hp => h.ty_R2 (h.posTb_iff.mp hp)) β hβ
  · rw [h.length_word, positions_kets]
    simp only [List.length_append, List.length_map, h.length_posTa, h.length_posTb, h.length_posCa,
      h.length_posCb]
    omega
  · intro i hi
    rw [h.length_word] at hi
    rw [positions_kets]
    simp only [List.mem_append, List.mem_map]
    rcases h.ket_reach hi with ⟨p, hp, e⟩ | ⟨p, hp, e⟩ | ⟨p, hp, e⟩ | ⟨p, hp, e⟩
    · exact Or.inl (Or.inl (Or.inl ⟨p, hp, e⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨p, hp, e⟩))
    · exact Or.inl (Or.inr ⟨p, hp, e⟩)
    · exact Or.inr ⟨p, hp, e⟩

/-- The bras of the kernel test cover the kernel word. -/
theorem bras_cover : BlocksCover (twistSpinors sp) (kernelRaw sp C raw raw').1 (kernelRaw sp C raw raw').2.2 := by
  refine cover_of_sites sp ?_ ?_ ?_
  · intro β hβ
    simp only [kernelRaw, List.mem_append] at hβ
    rcases hβ with ((hβ | hβ) | hβ) | hβ
    · exact placed_sites sp _ _ h.fitC.2 (fun p hp => h.ty_id (h.posCa_iff.mp hp).1) β hβ
    · exact placed_sites sp _ _ h.coverT'.1.2 (fun p hp => h.ty_braB (h.posTb_iff.mp hp)) β hβ
    · exact placed_sites sp _ _ h.coverT.1.2 (fun p hp => h.ty_braA (h.posTa_iff.mp hp)) β hβ
    · exact placed_sites sp _ _ h.fitC'.2 (fun p hp => h.ty_R2 (h.posCb_iff.mp hp).1) β hβ
  · rw [h.length_word, positions_bras]
    simp only [List.length_append, List.length_map, h.length_posTa, h.length_posTb, h.length_posCa,
      h.length_posCb]
    omega
  · intro i hi
    rw [h.length_word] at hi
    rw [positions_bras]
    simp only [List.mem_append, List.mem_map]
    rcases h.bra_reach hi with ⟨p, hp, e⟩ | ⟨p, hp, e⟩ | ⟨p, hp, e⟩ | ⟨p, hp, e⟩
    · exact Or.inl (Or.inl (Or.inl ⟨p, hp, e⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨p, hp, e⟩))
    · exact Or.inl (Or.inr ⟨p, hp, e⟩)
    · exact Or.inr ⟨p, hp, e⟩

/-- **The overlap of the kernel test is valid.** -/
theorem kernelRaw_valid : OverlapValid (twistSpinors sp) (kernelRaw sp C raw raw') :=
  ⟨h.kets_cover, h.bras_cover⟩

end KernelHyp

end KernelLists

end SymPlGH.Evaluation.Odd.Record

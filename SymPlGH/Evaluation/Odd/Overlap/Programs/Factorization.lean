module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.Skeleton

/-!
# Sums over assignments factor over the blocks of a cover

Theorem 15.22 (the product states `a`, `b` are products of block spinors) and
Theorem 15.22 (entries `f(z)` at complete `z` are overlaps of the projected block products).

For a block list covering a word without repeated positions, an assignment of the word is the same as
one valid index list per block. Hence a sum over assignments of a product of block-local functions is
the product over the blocks of the sums over valid index lists (`sum_prod_blocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Factor

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The valid index lists of a list of site types. -/
abbrev validLists (types : List (Fin S.types)) : Finset (List ℕ) := blockMarginal.validLists types

/-- A list is a valid assignment of a word exactly when it has the right length and each entry is
    below the spin of its site. -/
theorem mem_validLists : ∀ (types : List (Fin S.types)) (ℓ : List ℕ),
    ℓ ∈ validLists types ↔ ℓ.length = types.length ∧ ∀ j (hj : j < ℓ.length) (ht : j < types.length),
      ℓ[j] < S.spin types[j]
  | [], ℓ => by
    simp only [validLists, blockMarginal.validLists, Finset.mem_singleton, List.length_nil]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.eq_nil_of_length_eq_zero h
  | t :: types, ℓ => by
    simp only [validLists, blockMarginal.validLists, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨a, rest, ⟨ha, hrest⟩, rfl⟩
      have := (mem_validLists types rest).mp hrest
      refine ⟨by simp [this.1], fun j hj ht => ?_⟩
      cases j with
      | zero => simpa using ha
      | succ j => simpa using this.2 j (by simpa using hj) (by simpa using ht)
    · intro ⟨hlen, hlt⟩
      cases ℓ with
      | nil => simp at hlen
      | cons a rest =>
        refine ⟨a, rest, ⟨hlt 0 (by simp) (by simp), ?_⟩, rfl⟩
        refine (mem_validLists types rest).mpr ⟨by simpa using hlen, fun j hj ht => ?_⟩
        exact hlt (j + 1) (by simpa using hj) (by simpa using ht)

/-- Positions of a cover are given by a block and a slot, uniquely. -/
theorem slot_unique {m : ℕ} (bl : List (Block m)) (nd : (positions bl).Nodup)
    {b b' : ℕ} (hb : b < bl.length) (hb' : b' < bl.length) {j j' : ℕ}
    (hj : j < bl[b].2.length) (hj' : j' < bl[b'].2.length) (h : bl[b].2[j] = bl[b'].2[j']) :
    b = b' ∧ j = j' := by
  have nd' : (bl.flatMap Prod.snd).Nodup := nd
  rw [List.nodup_flatMap] at nd'
  obtain ⟨each, pw⟩ := nd'
  by_cases hbb : b = b'
  · subst hbb
    exact ⟨rfl, (List.Nodup.getElem_inj_iff (each _ (List.getElem_mem hb))).mp h⟩
  · exfalso
    rw [List.pairwise_iff_getElem] at pw
    rcases Nat.lt_or_gt_of_ne hbb with hlt | hlt
    · exact pw b b' hb hb' hlt (List.getElem_mem hj) (h ▸ List.getElem_mem hj')
    · exact pw b' b hb' hb hlt (List.getElem_mem hj') (h.symm ▸ List.getElem_mem hj)

/-- Every position of a cover lies in some block, at some slot. -/
theorem exists_slot {m : ℕ} (bl : List (Block m)) (p : ℕ) (hp : p ∈ positions bl) :
    ∃ b, ∃ hb : b < bl.length, ∃ j, ∃ hj : j < bl[b].2.length, bl[b].2[j] = p := by
  obtain ⟨β, hβ, hpβ⟩ := List.mem_flatMap.mp hp
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hβ
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpβ
  exact ⟨b, hb, j, hj, rfl⟩

/-- Each position of a fitting block lies in the word and carries the matching site. -/
theorem fit_slot (spinors : SpinorList L S) {word : List (Fin S.types)}
    {bl : List (Block spinors.size)} (fit : BlocksFit spinors word bl) {b : ℕ} (hb : b < bl.length)
    {j : ℕ} (hj : j < bl[b].2.length) :
    ∃ hq : bl[b].2[j] < word.length, ∃ hs : j < (spinors.sites bl[b].1).length,
      word[bl[b].2[j]] = (spinors.sites bl[b].1)[j] := by
  have h := fit.2 bl[b] (List.getElem_mem hb)
  have hlen : bl[b].2.length = (spinors.sites bl[b].1).length := by
    simpa using congrArg List.length h
  have hj' : j < (spinors.sites bl[b].1).length := hlen ▸ hj
  have e := congrArg (fun l => l[j]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj',
    Option.map_some, Option.some.injEq] at e
  obtain ⟨hq, he⟩ := List.getElem?_eq_some_iff.mp e
  exact ⟨hq, hj', he⟩

/-- The positions of a fitting block have the length of its sites. -/
theorem fit_length (spinors : SpinorList L S) {word : List (Fin S.types)}
    {bl : List (Block spinors.size)} (fit : BlocksFit spinors word bl) {b : ℕ} (hb : b < bl.length) :
    bl[b].2.length = (spinors.sites bl[b].1).length := by
  simpa using congrArg List.length (fit.2 bl[b] (List.getElem_mem hb))

/-- **Sums over assignments factor over the blocks of a cover.** -/
theorem sum_prod_blocks {K : Type} [CommRing K] (spinors : SpinorList L S) {word : List (Fin S.types)}
    (bl : List (Block spinors.size)) (cover : BlocksCover spinors word bl)
    (G : Block spinors.size → List ℕ → K) :
    ∑ x : Assignment word, (bl.map fun β => G β (β.2.map (letterAt x))).prod =
      (bl.map fun β => ∑ ℓ ∈ validLists (spinors.sites β.1), G β ℓ).prod := by
  classical
  rw [← Fin.prod_univ_fun_getElem, Finset.prod_univ_sum]
  have key : ∀ i : Fin word.length, ∃ bj : ℕ × ℕ, ∃ hb : bj.1 < bl.length,
      ∃ hj : bj.2 < bl[bj.1].2.length, bl[bj.1].2[bj.2] = i.val := by
    intro i
    obtain ⟨b, hb, j, hj, h⟩ := exists_slot bl i.val ((cover.2 i.val).mpr i.isLt)
    exact ⟨(b, j), hb, hj, h⟩
  choose bj hb hj hspec using key
  have fromAssign : ∀ x : Assignment word,
      (fun b : Fin bl.length => bl[b].2.map (letterAt x)) ∈
        Fintype.piFinset fun b : Fin bl.length => validLists (spinors.sites bl[b].1) := by
    intro x
    rw [Fintype.mem_piFinset]
    intro b
    rw [mem_validLists]
    refine ⟨by simp [fit_length spinors cover.1 b.isLt], fun j hj ht => ?_⟩
    simp only [List.getElem_map, Fin.getElem_fin] at hj ht ⊢
    have hj0 : j < bl[b.val].2.length := by simpa using hj
    obtain ⟨hq, hs, he⟩ := fit_slot spinors cover.1 b.isLt hj0
    simp only [letterAt, hq, ↓reduceDIte]
    rw [← he]
    exact (x ⟨_, hq⟩).isLt
  refine Finset.sum_bij' (fun x _ => fun b => bl[b].2.map (letterAt x))
    (fun p hp => fun i => ⟨(p ⟨(bj i).1, hb i⟩).getD (bj i).2 0, ?_⟩)
    (fun x _ => fromAssign x) (fun p hp => Finset.mem_univ _) ?_ ?_ ?_
  · rw [Fintype.mem_piFinset] at hp
    have hmem := (mem_validLists _ _).mp (hp ⟨(bj i).1, hb i⟩)
    have hlen := fit_length spinors cover.1 (hb i)
    have hj' : (bj i).2 < (p ⟨(bj i).1, hb i⟩).length := by
      rw [hmem.1, ← hlen]; exact hj i
    obtain ⟨hq, hs, he⟩ := fit_slot spinors cover.1 (hb i) (hj i)
    rw [List.getD_eq_getElem _ _ hj']
    have := hmem.2 _ hj' hs
    rw [← he] at this
    simpa [hspec i] using this
  · intro x _
    funext i
    apply Fin.ext
    simp only
    simp only [Fin.getElem_fin]
    rw [List.getD_eq_getElem _ _ (by simpa using hj i), List.getElem_map, hspec i]
    simp [letterAt, i.isLt]
  · intro p hp
    funext b
    rw [Fintype.mem_piFinset] at hp
    have hmem := (mem_validLists _ _).mp (hp b)
    have hlen := fit_length spinors cover.1 b.isLt
    simp only [Fin.getElem_fin] at hmem hlen ⊢
    apply List.ext_getElem
    · simp [hlen, hmem.1]
    · intro k hk1 hk2
      simp only [List.getElem_map]
      have hk : k < bl[b.val].2.length := by simpa using hk1
      obtain ⟨hq, hs, he⟩ := fit_slot spinors cover.1 b.isLt hk
      simp only [letterAt, hq, ↓reduceDIte]
      have u := slot_unique bl cover.1.1 (hb ⟨_, hq⟩) b.isLt (hj ⟨_, hq⟩) hk (hspec ⟨_, hq⟩)
      have e1 : (⟨(bj ⟨_, hq⟩).1, hb ⟨_, hq⟩⟩ : Fin bl.length) = b := Fin.ext u.1
      simp only [e1, u.2]
      rw [List.getD_eq_getElem _ _ hk2]
  · intro x _
    rw [← Fin.prod_univ_fun_getElem]
    simp [Fin.getElem_fin]

end Factor

end SymPlGH.Evaluation.Odd.Overlap

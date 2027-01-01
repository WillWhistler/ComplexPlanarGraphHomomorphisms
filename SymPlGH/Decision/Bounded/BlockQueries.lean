module

public import SymPlGH.Decision.Bounded.QueryCover
public import SymPlGH.Decision.Compile.Bal.RowsSpec

/-!
# The queries of the block tests of a layout

Section 43 with Theorem 45.2. The symmetric word of a block of the encoding of a general word with `m`
letters has depth at most `m + Be` when the words of the blocks of the decompositions have depth at most
`Be` (`wdepth_encBlocks`): each letter puts one symmetric letter or one block word in front. So the spaces
tested at a layout whose words have at most `dG` letters are pairs of words of depth at most `dG + Be + 1`
(the word of a map `b` or the empty word put in front of a block word), and the list `allQ N D` of all pairs
of words of depth at most `D ≥ dG + Be + 1` lists them (`queriesPresent_allQ`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Bounded

open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Compile

variable (s : Shape) (bas : List ℕ) {Be : ℕ} (hE : ∀ x ∈ s.eall, wdepth (s.canonS x.2.1) ≤ Be)
include hE

/-- One transition puts at most one level on the symmetric word. -/
theorem wdepth_blkLeaf (c k : ℕ) (u : List ℕ) :
    ∀ p ∈ blkLeaf s bas c k u, wdepth (s.canonS p.2.1) ≤ max (wdepth (s.canonS u)) Be + 1 := by
  intro p hp
  unfold blkLeaf at hp
  split_ifs at hp with h0 h1 h2
  · simp only [List.mem_singleton] at hp
    subst hp
    rw [Prog.canonS_nrm]; omega
  · simp only [List.mem_singleton] at hp
    subst hp
    rw [Prog.canonS_letter s (c - 1) h1]
    simp only [wdepth]; omega
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    rw [Prog.canonS_cat]
    have := hE x (s.mem_eall hx)
    simp only [wdepth]; omega
  · simp only [List.mem_singleton] at hp
    subst hp
    rw [Prog.canonS_nrm]; omega

/-- **The depth of the block words of the forward pass** grows by at most one per letter. -/
theorem wdepth_blkPass : ∀ (cs : List ℕ) (ts : List BlkD) (j : ℕ),
    (∀ t ∈ ts, wdepth (s.canonS t.2.1) ≤ j + Be) →
      ∀ q ∈ blkPass s bas cs ts, wdepth (s.canonS q.2.1) ≤ j + cs.length + Be
  | [], ts, j, h, q, hq => by
    simp only [blkPass, List.mem_map] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    rw [Prog.canonS_nrm]
    have := h t ht
    simp only [List.length_nil]; omega
  | [c], ts, j, h, q, hq => by
    simp only [blkPass, List.mem_flatMap, blkFinal, List.mem_map] at hq
    obtain ⟨t, ht, p, hp, rfl⟩ := hq
    have h1 := wdepth_blkLeaf s bas hE c t.1 t.2.1 p hp
    have h2 := h t ht
    simp only [List.length_singleton]; omega
  | c :: d :: l, ts, j, h, q, hq => by
    simp only [blkPass] at hq
    have hts : ∀ t ∈ ts.flatMap (blkStep s bas c (d :: l)), wdepth (s.canonS t.2.1) ≤ (j + 1) + Be := by
      intro t ht
      simp only [List.mem_flatMap, blkStep, List.mem_map] at ht
      obtain ⟨t₀, ht₀, p, hp, rfl⟩ := ht
      have h1 := wdepth_blkLeaf s bas hE c t₀.1 t₀.2.1 p hp
      have h2 := h t₀ ht₀
      dsimp only
      omega
    have := wdepth_blkPass (d :: l) _ (j + 1) hts q hq
    simp only [List.length_cons] at this ⊢; omega

/-- **The block words of the encoding of a general word with `m` letters have depth at most `m + Be`.** -/
theorem wdepth_encBlocks (cs : List ℕ) : ∀ q ∈ encBlocks s bas cs, wdepth (s.canonS q.2.1) ≤ cs.length + Be := by
  intro q hq
  simp only [encBlocks, List.mem_map] at hq
  obtain ⟨q', hq', rfl⟩ := hq
  have h0 : ∀ t ∈ [((0 : ℕ), [(0 : ℕ)], ([] : List MTok))], wdepth (s.canonS t.2.1) ≤ 0 + Be := by
    intro t ht
    rw [List.mem_singleton] at ht
    subst ht
    have e : s.canonS [0] = .empty := s.canonS_encW .empty
    rw [e]; simp [wdepth]
  have := wdepth_blkPass s bas hE cs _ 0 h0 q' hq'
  dsimp only
  omega

omit hE

/-- A pair of a symmetric word and a word of depth at most `D` is a query of `allQ`. -/
theorem qHas_allQ {D : ℕ} (hq : s.queries = allQ s.nsym D) {u : List ℕ} (hu : wdepth (s.canonS u) ≤ D)
    {W : Word s.Sym} (hW : wdepth W ≤ D) : qHas s u (encW (wN W)) = true := by
  unfold qHas
  rw [hq, List.any_eq_true]
  refine ⟨(encW (wN (s.canonS u)), encW (wN W), []), List.mem_flatMap.2 ⟨wN (s.canonS u),
    wN_mem_wordsD D _ hu, List.mem_map.2 ⟨wN W, wN_mem_wordsD D W hW, rfl⟩⟩, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · rw [Prog.nrm_eq, Prog.nrm_eq, s.canonS_encW]
  · rw [Prog.nrm_eq, s.canonS_encW]

include hE in
/-- **The queries of the block tests are listed by `allQ`** (Theorem 43.9 with Theorem 45.2): at a shape whose
queries are all pairs of words of depth at most `D`, whose block words and words of the maps `b` have depth
at most `Be`, the tested spaces of a layout whose words have at most `dG` letters are listed when
`dG + Be + 1 ≤ D`. -/
theorem queriesPresent_allQ {D dG : ℕ} (hq : s.queries = allQ s.nsym D)
    (hb : ∀ b ∈ s.bmaps, wdepth (s.canonS b.2.2.1) ≤ Be) (hD : dG + Be + 1 ≤ D) (lay : RowsLayout)
    (hy : ∀ y ∈ lay.2.1, y.2.2.length ≤ dG) (hX : lay.2.2.1.length ≤ dG) :
    ∀ t ∈ testsAtFn s lay [], queriesPresent s t.1 = true := by
  intro t ht
  simp only [testsAtFn, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨y, hyl, ⟨p, j⟩, hp, ⟨q, k⟩, hqk, rfl⟩ := ht
  have hp' : p ∈ encBlocks s lay.1.2.2.2.1 y.2.2 := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hp)
  have hq' : q ∈ encBlocks s lay.1.2.2.2.1 lay.2.2.1 :=
    List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hqk)
  have dp := wdepth_encBlocks s lay.1.2.2.2.1 hE y.2.2 p hp'
  have dq := wdepth_encBlocks s lay.1.2.2.2.1 hE lay.2.2.1 q hq'
  have hyd := hy y hyl
  unfold queriesPresent
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not]
  refine ⟨fun b hbm => Or.inr ?_, Or.inr ?_⟩
  · have e : Prog.nrm s b.2.2.1 ++ Prog.nrm s q.2.1 ++ [1] =
        encW (wN (Word.tensor (s.canonS b.2.2.1) (s.canonS q.2.1))) := by
      rw [Prog.nrm_eq, Prog.nrm_eq]; rfl
    rw [e]
    have := hb b hbm
    exact qHas_allQ s hq (by omega) (by simp only [wdepth]; omega)
  · have e : [0] ++ Prog.nrm s q.2.1 ++ [1] = encW (wN (Word.tensor (.empty : Word s.Sym) (s.canonS q.2.1))) := by
      rw [Prog.nrm_eq]; rfl
    rw [e]
    exact qHas_allQ s hq (by omega) (by simp only [wdepth]; omega)

end SymPlGH.Decision.Bounded

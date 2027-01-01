module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.WordDensity
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.Relabel

/-!
# The graded density of a product state is actual

See Section 15.

**Theorem** (`exists_productDensity`). For spinors with actual densities and a block list `bl`
covering a word, there is an actual vector `V` of the word with
`V(E_{s s'}) = c · (-1)^{T(s,s')} a(s) conj a(s')`, `c ≠ 0`, `a = productValue bl` and
`T = TR(p(s), p(s'))` over the positions of the word, the exponent of the graded identification
`⊗ End(S_i) ≅ End(⊗ S_i)`. The plane construction: the block densities side by side in the order of
the blocks, carried to the order of the word by graded exchanges of adjacent sites
(`WordDensity.exists_blockProduct`, `WordPerm.exists_sortPerm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace WordDensity

open Moves Koszul WordPerm Doubling GradedDensity
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-! ### Index tuples as assignments -/

/-- The index list of a spin index has the length of the word. -/
theorem length_idxList : ∀ {w : List (Fin S.types)} (a : SpinIdx S w), (idxList a).length = w.length
  | [], _ => rfl
  | _ :: _, a => by simp [idxList, length_idxList a.2]

/-- Each entry of the list of a spin index is below the spin of its letter. -/
theorem idxList_getD_lt : ∀ {w : List (Fin S.types)} (a : SpinIdx S w) (i : Fin w.length),
    (idxList a).getD i 0 < S.spin w[i]
  | [], _, i => Fin.elim0 i
  | _ :: _, a, ⟨0, _⟩ => by simp [idxList]
  | _ :: w, a, ⟨i + 1, h⟩ => by
    have := idxList_getD_lt a.2 ⟨i, by simpa using h⟩
    simpa [idxList] using this

/-- An index tuple read as an assignment of the word. -/
def asg {w : List (Fin S.types)} (a : SpinIdx S w) : Assignment w :=
  fun i => ⟨(idxList a).getD i 0, idxList_getD_lt a i⟩

/-- The letter of the assignment of a spin index at `p` is its entry at `p`. -/
theorem letterAt_asg {w : List (Fin S.types)} (a : SpinIdx S w) (p : ℕ) :
    letterAt (asg a) p = (idxList a).getD p 0 := by
  unfold letterAt
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default]
    rw [length_idxList]; omega

/-- The parity of the assignment of `a` at `p` is the letter parity. -/
theorem parityAt_asg {w : List (Fin S.types)} (a : SpinIdx S w) (p : ℕ) :
    parityAt (asg a) p = parL w (idxList a) p := by
  unfold parityAt parL
  split_ifs <;> rfl

/-- The letter parity of `t :: w` at `k + 1` is the letter parity of `w` at `k`. -/
theorem parL_cons_succ (t : Fin S.types) (w : List (Fin S.types)) (x : ℕ) (l : List ℕ) (k : ℕ) :
    parL (t :: w) (x :: l) (k + 1) = parL w l k := by
  unfold parL
  by_cases h : k < w.length
  · have h' : k + 1 < (t :: w).length := by simpa using h
    simp [h]
  · simp [h]

/-- The sites of a matrix unit read through the positions `s, s+1, …`. -/
theorem atPos_range' : ∀ (U : List (Fin S.types)) (s : ℕ) (a b : SpinIdx S U) (p : ℕ),
    rowOf (atPos (List.range' s U.length) U (unitOf a b) p) =
        (if s ≤ p then (idxList a).getD (p - s) 0 else 0) ∧
      colOf (atPos (List.range' s U.length) U (unitOf a b) p) =
        (if s ≤ p then (idxList b).getD (p - s) 0 else 0) ∧
      rowPar (atPos (List.range' s U.length) U (unitOf a b) p) =
        (if s ≤ p then parL U (idxList a) (p - s) else 0) ∧
      colPar (atPos (List.range' s U.length) U (unitOf a b) p) =
        (if s ≤ p then parL U (idxList b) (p - s) else 0)
  | [], s, a, b, p => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> simp [atPos, rowOf, colOf, rowPar, colPar, parL, idxList]
  | t :: U, s, a, b, p => by
    obtain ⟨i1, i2, i3, i4⟩ := atPos_range' U (s + 1) a.2 b.2 p
    have e : atPos (List.range' s (t :: U).length) (t :: U) (unitOf a b) p =
        if p = s then some ⟨t, (a.1, b.1)⟩
        else atPos (List.range' (s + 1) U.length) U (unitOf a.2 b.2) p := rfl
    rw [e]
    by_cases hp : p = s
    · subst hp
      simp [rowOf, colOf, rowPar, colPar, parL, idxList]
    · simp only [hp, ↓reduceIte, i1, i2, i3, i4]
      by_cases hlt : s + 1 ≤ p
      · have hsp : s ≤ p := by omega
        obtain ⟨k, hk⟩ : ∃ k, p - s = k + 1 := ⟨p - (s + 1), by omega⟩
        have hk' : p - (s + 1) = k := by omega
        simp only [hlt, hsp, ↓reduceIte, hk, hk', idxList, List.getD_cons_succ, parL_cons_succ,
          and_self]
      · have hsp : ¬ s ≤ p := by omega
        simp [hlt, hsp]

/-! ### A labelled word read at increasing positions -/

/-- A map of word indices that preserves the site at every position, between permutations of a
    duplicate-free list, is bijective. -/
theorem bijective_of_atPos (Wf : ℕ → Fin S.types) {l M : List ℕ} (nd : l.Nodup) (hp : M.Perm l)
    (f : WordSiteIdx S (l.map Wf) → WordSiteIdx S (M.map Wf))
    (hf : ∀ y, atPos M _ (f y) = atPos l _ y) : Function.Bijective f := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun y y' h => atPos_injective l _ nd (by simp) y y' (by rw [← hf, ← hf, h]), ?_⟩
  rw [card_wordSiteIdx, card_wordSiteIdx, List.map_map, List.map_map]
  exact (hp.map _).prod_eq.symm

/-- **The block densities carried to the order of the word**: an actual vector of the word whose
coordinate at `y` is a nonzero constant times the Koszul sign of the site parities over the
positions of the blocks and the product of the block densities, all read at the positions. -/
theorem exists_wordVector {conj : L.K →+* L.K} (P : ActualCollection L S conj)
    (spinors : SpinorList L S) (hsp : P.SpinorsActual spinors) (word : List (Fin S.types))
    (bl : List (Block spinors.size)) (cover : BlocksCover spinors word bl) :
    ∃ V ∈ P.actual [] word, ∃ c : L.K, c ≠ 0 ∧ ∀ y,
      V y () = c * (sgn L.K (kz (fun p => parF (atPos (List.range word.length) word y p))
        (positions bl)) * (bl.map fun β => densG spinors conj β.1 β.2
          (atPos (List.range word.length) word y)).prod) := by
  classical
  have fitLen : ∀ β ∈ bl, β.2.length = (spinors.sites β.1).length := by
    intro β hβ
    simpa using congrArg List.length (cover.1.2 β hβ)
  have ndβ : ∀ β ∈ bl, β.2.Nodup := by
    intro β hβ
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hβ
    exact (List.nodup_flatMap.mp cover.1.1).1 _ hβ
  -- the block densities side by side
  obtain ⟨vb, hvb, cb, hcb, hb⟩ := exists_blockProduct P (fun β => spinors.sites β.1)
    (fun β φ => densG spinors conj β.1 β.2 φ) bl cover.1.1 fun β hβ => by
      obtain ⟨c, hc, hmem⟩ := hsp β.1
      exact ⟨fitLen β hβ, fun φ ψ h => densG_congr spinors conj β.1 β.2 φ ψ h,
        c • densityVector spinors conj β.1, hmem, c, hc, fun y => by
          rw [Matrix.smul_apply, smul_eq_mul,
            densityVector_atPos spinors conj β.1 β.2 (ndβ β hβ) (fitLen β hβ) y]⟩
  have hperm := positions_perm_range spinors cover
  by_cases h0 : word = []
  · -- the empty word: no positions
    subst h0
    have hpos' : positions bl = [] := by
      have := hperm.length_eq; simpa using this
    have hflat : bl.flatMap (fun β => spinors.sites β.1) = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [List.length_flatMap]
      apply List.sum_eq_zero
      intro n hn
      obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hn
      rw [← fitLen β hβ]
      have : β.2 = [] := by
        have h1 : β.2 ⊆ positions bl := fun p hp => mem_positions hβ hp
        rw [hpos'] at h1
        exact List.eq_nil_iff_forall_not_mem.mpr fun p hp => by simpa using h1 hp
      simp [this]
    obtain ⟨V, hV, c, hc, hVv⟩ := transfer P (positions bl)
      (fun φ => (bl.map fun β => densG spinors conj β.1 β.2 φ).prod) hflat ⟨vb, hvb, cb, hcb, hb⟩
    refine ⟨V, hV, c, hc, fun y => ?_⟩
    rw [hVv, hpos']
    simp [kz, sgn, atPos]
  · -- a nonempty word: the type function and the graded exchanges
    obtain ⟨t0, -⟩ := List.exists_mem_of_ne_nil word h0
    set Wf : ℕ → Fin S.types := fun p => word.getD p t0 with hWf
    have hWfw : ∀ p (hp : p < word.length), Wf p = word[p] := by
      intro p hp; simp [hWf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
    have hflat : bl.flatMap (fun β => spinors.sites β.1) = (positions bl).map Wf := by
      unfold positions
      rw [List.map_flatMap]
      refine List.flatMap_congr fun β hβ => ?_
      have h := cover.1.2 β hβ
      apply List.map_injective_iff.mpr (Option.some_injective _)
      rw [← h, List.map_map]
      refine List.map_congr_left fun p hp => ?_
      have hp' : p < word.length := blocks_fit_lt spinors cover.1 p (mem_positions hβ hp)
      simp [List.getElem?_eq_getElem hp', hWfw p hp']
    obtain ⟨v1, hv1, c1, hc1, hv1v⟩ := transfer P (positions bl)
      (fun φ => (bl.map fun β => densG spinors conj β.1 β.2 φ).prod) hflat ⟨vb, hvb, cb, hcb, hb⟩
    obtain ⟨M, hMs, hMp, f, s, hmem, hat, hsgn⟩ := exists_sortPerm P Wf (positions bl) cover.1.1
    have hM : M = List.range word.length :=
      List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (hMs.imp le_of_lt)
        (List.pairwise_lt_range.imp le_of_lt) (hMp.trans hperm)
    have hbij := bijective_of_atPos Wf cover.1.1 hMp f hat
    have hv2 : (Moves.mulM (B := WordSiteIdx S ((positions bl).map Wf)) (signedPerm f s) v1 :
        SiteTensor L S [] (M.map Wf)) ∈ P.actual [] (M.map Wf) := P.comp_mem _ _ hv1 hmem
    have hval : ∀ y', (Moves.mulM (B := WordSiteIdx S ((positions bl).map Wf)) (signedPerm f s) v1 :
        SiteTensor L S [] (M.map Wf)) y' () = c1 * (sgn L.K (kz (fun p => parF (atPos M _ y' p))
          (positions bl)) * (bl.map fun β => densG spinors conj β.1 β.2 (atPos M _ y')).prod) := by
      intro y'
      obtain ⟨y, rfl⟩ := hbij.2 y'
      unfold Moves.mulM
      rw [signedPerm_mulVec_apply f hbij.1 s v1 y, hsgn, hv1v, hat]
      ring
    have hword : M.map Wf = word := by
      rw [hM]
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp [hWfw i h2]
    obtain ⟨V, hV, c, hc, hVv⟩ := transfer P M
      (fun φ => sgn L.K (kz (fun p => parF (φ p)) (positions bl)) *
        (bl.map fun β => densG spinors conj β.1 β.2 φ).prod) hword ⟨_, hv2, c1, hc1, hval⟩
    refine ⟨V, hV, c, hc, fun y => ?_⟩
    rw [hVv, hM]

/-- **The graded density of a product state is actual** (Theorem 15.22). -/
theorem exists_productDensity {conj : L.K →+* L.K} (P : ActualCollection L S conj)
    (spinors : SpinorList L S) (hsp : P.SpinorsActual spinors) (word : List (Fin S.types))
    (bl : List (Block spinors.size)) (cover : BlocksCover spinors word bl) :
    ∃ V ∈ P.actual [] word, ∃ c : L.K, c ≠ 0 ∧ ∀ a b : SpinIdx S word,
      V (unitOf a b) () = c * (signOf L (TR (parityAt (asg a)) (parityAt (asg b))
        (List.range word.length)) * productValue spinors bl (asg a) *
          conj (productValue spinors bl (asg b))) := by
  classical
  obtain ⟨V, hV, c, hc, hVv⟩ := exists_wordVector P spinors hsp word bl cover
  refine ⟨V, hV, c, hc, fun a b => ?_⟩
  rw [hVv]
  congr 1
  set q := parityAt (asg a) with hq
  set q' := parityAt (asg b) with hq'
  have hφ := fun p => atPos_range' word 0 a b p
  rw [← List.range_eq_range'] at hφ
  have hrow : (fun p => rowOf (atPos (List.range word.length) word (unitOf a b) p)) =
      letterAt (asg a) := by
    funext p; rw [(hφ p).1, letterAt_asg]; simp
  have hcol : (fun p => colOf (atPos (List.range word.length) word (unitOf a b) p)) =
      letterAt (asg b) := by
    funext p; rw [(hφ p).2.1, letterAt_asg]; simp
  have hrp : (fun p => rowPar (atPos (List.range word.length) word (unitOf a b) p)) = q := by
    funext p; rw [(hφ p).2.2.1, hq, parityAt_asg]; simp
  have hcp : (fun p => colPar (atPos (List.range word.length) word (unitOf a b) p)) = q' := by
    funext p; rw [(hφ p).2.2.2, hq', parityAt_asg]; simp
  have hpar : (fun p => parF (atPos (List.range word.length) word (unitOf a b) p)) = q + q' := by
    funext p
    rw [parF_eq, Pi.add_apply, ← congrFun hrp p, ← congrFun hcp p]
  have hdens : ∀ β : Block spinors.size, densG spinors conj β.1 β.2
      (atPos (List.range word.length) word (unitOf a b)) =
      spinors.coeff β.1 (β.2.map (letterAt (asg a))) *
        conj (spinors.coeff β.1 (β.2.map (letterAt (asg b)))) * signOf L (tauR q q' β.2) := by
    intro β
    unfold densG
    rw [hrow, hcol, hrp, hcp]
  simp only [hdens, hpar]
  rw [productValue_eq, productValue_eq]
  set A : Block spinors.size → L.K := fun β => spinors.coeff β.1 (β.2.map (letterAt (asg a)))
  set B : Block spinors.size → L.K := fun β => conj (spinors.coeff β.1 (β.2.map (letterAt (asg b))))
  have hconj : conj (signOf L (kz q' (positions bl)) *
      (bl.map fun β => spinors.coeff β.1 (β.2.map (letterAt (asg b)))).prod) =
      signOf L (kz q' (positions bl)) * (bl.map B).prod := by
    rw [map_mul, conj_signOf, map_list_prod, List.map_map]
    rfl
  rw [hconj]
  have hsplit : (bl.map fun β => A β * B β * signOf L (tauR q q' β.2)).prod =
      (bl.map A).prod * (bl.map B).prod * signOf L (bl.map fun β => tauR q q' β.2).sum := by
    rw [List.prod_map_mul, List.prod_map_mul, prod_signOf]
  change sgn L.K (kz (q + q') (positions bl)) *
      (bl.map fun β => A β * B β * signOf L (tauR q q' β.2)).prod = _
  rw [hsplit]
  by_cases live : ∀ β ∈ bl, A β * B β ≠ 0
  · have homog := homogeneous_of_spinorsActual P spinors hsp
    have balanced : ∀ β ∈ bl, (β.2.map q).sum = (β.2.map q').sum := by
      intro β hβ
      have fits : Fits word β.2 (spinors.sites β.1) := cover.1.2 β hβ
      have hA : spinors.coeff β.1 (β.2.map (letterAt (asg a))) ≠ 0 := left_ne_zero_of_mul (live β hβ)
      have hB : spinors.coeff β.1 (β.2.map (letterAt (asg b))) ≠ 0 := fun h0 =>
        right_ne_zero_of_mul (live β hβ) (by simp [B, h0])
      have := homog β.1 _ _ (validLetters_fits (asg a) β.2 _ fits)
        (validLetters_fits (asg b) β.2 _ fits) hA hB
      rwa [letterParities_fits (asg a) β.2 _ fits, letterParities_fits (asg b) β.2 _ fits] at this
    rw [← (tauR_positions q q' bl balanced).1, kz_add]
    have hT : TR q q' (List.range word.length) = TR q q' (positions bl) :=
      Koszul.TR_perm q q' (positions_perm_range spinors cover).symm
    rw [hT, ← XR_add_tauR, signOf_eq_sgn, signOf_eq_sgn, signOf_eq_sgn, signOf_eq_sgn]
    simp only [sgn_add]
    ring
  · obtain ⟨β, hβ, zero⟩ : ∃ β ∈ bl, A β * B β = 0 := by
      by_contra hc
      exact live fun β hβ h => hc ⟨β, hβ, h⟩
    have hz : (bl.map A).prod * (bl.map B).prod = 0 := by
      rw [← List.prod_map_mul]
      exact List.prod_eq_zero (List.mem_map.mpr ⟨β, hβ, zero⟩)
    have hz' : (bl.map A).prod * (bl.map B).prod * signOf L (bl.map fun β => tauR q q' β.2).sum = 0 := by
      rw [hz, zero_mul]
    rw [hz']
    linear_combination (-(signOf L (TR q q' (List.range word.length)) *
      signOf L (kz q (positions bl)) * signOf L (kz q' (positions bl)))) * hz

end WordDensity

end SymPlGH.Evaluation.Odd.Overlap

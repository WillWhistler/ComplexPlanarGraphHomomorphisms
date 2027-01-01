module

public import SymPlGH.Paper.Section44CandidateSize

/-!
# The bounds of the construction grow with the cutoff (Theorem 44.4, Step 4; Table 45.bounds, row 19)

At the lengths `paperLengthsP` of the proof of Theorem 44.4, every bound of the graded realization
and of the generators at the sum of the corners grows with the cutoff `ℓ` of the relations: the
realized sizes of the letters (`oddDmSL_le`), the numbers of summands (`oddNSL_le`), the overlap
length (`oddWoL_le`), the expression bound (`detE0P_le`), the number of generators (`detGsNP_le`)
and the word length of the memberships (`detD0P_le`). The construction at the printed cutoff is
therefore within every bound computed at a larger cutoff.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.CandidateSize

open SymPlGH.Decision.Bounded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.OddCol SymPlGH.Decision.Spaces.Graded

/-! ### Lists and words -/

theorem foldr_max_le_of_forall {l : List ℕ} {B : ℕ} (h : ∀ a ∈ l, a ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

theorem le_foldr_max_of_mem {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons b l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem foldr_max_le_foldr_max {l l' : List ℕ} (h : ∀ a ∈ l, ∃ b ∈ l', a ≤ b) :
    l.foldr max 0 ≤ l'.foldr max 0 :=
  foldr_max_le_of_forall fun a ha => by
    obtain ⟨b, hb, hab⟩ := h a ha
    exact hab.trans (le_foldr_max_of_mem hb)

theorem wordsD_subset_succ (N : ℕ) : ∀ D, ∀ U ∈ wordsD N D, U ∈ wordsD N (D + 1)
  | 0, U, hU => List.mem_append_left _ hU
  | D + 1, U, hU => by
    rcases List.mem_append.1 hU with h | h
    · exact List.mem_append_left _ h
    · obtain ⟨A, hA, h⟩ := List.mem_flatMap.1 h
      obtain ⟨B, hB, rfl⟩ := List.mem_map.1 h
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨A, wordsD_subset_succ N D A hA,
        List.mem_map.2 ⟨B, wordsD_subset_succ N D B hB, rfl⟩⟩)

theorem wordsD_subset {N D D' : ℕ} (h : D ≤ D') : ∀ U ∈ wordsD N D, U ∈ wordsD N D' := by
  induction h with
  | refl => exact fun U hU => hU
  | step _ ih => exact fun U hU => wordsD_subset_succ N _ U (ih U hU)

theorem symTok_le {p m L L' : ℕ} (h : L ≤ L') : symTok p m L ≤ symTok p m L' := by
  unfold symTok
  refine foldr_max_le_foldr_max fun a ha => ⟨a, ?_, le_rfl⟩
  obtain ⟨U, hU, ha⟩ := List.mem_flatMap.1 ha
  obtain ⟨V, hV, ha⟩ := List.mem_flatMap.1 ha
  exact List.mem_flatMap.2 ⟨U, wordsD_subset h U hU, List.mem_flatMap.2 ⟨V, wordsD_subset h V hV, ha⟩⟩

theorem symEsU_le {p m L L' : ℕ} (h : L ≤ L') : symEsU p m L ≤ symEsU p m L' := by
  unfold symEsU symEs
  have := symTok_le (p := p) (m := m) h
  omega

theorem maxEnum_nat_le {f f' : ℕ → ℕ} (hf : ∀ m, f m ≤ f' m) {n n' : ℕ} (hn : n ≤ n') :
    maxEnum .nat f n ≤ maxEnum .nat f' n' := by
  unfold maxEnum
  refine foldr_max_le_foldr_max fun a ha => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ha
  refine ⟨f' m, List.mem_map.2 ⟨m, ?_, rfl⟩, hf m⟩
  simp only [tyEnum, List.mem_range] at hm ⊢
  omega

/-! ### The sharp bounds -/

theorem sharpSz_le {e d N Es e' d' N' Es' : ℕ} (he : e ≤ e') (hd : d ≤ d') (hN : N ≤ N') (hE : Es ≤ Es') :
    sharpSz e d N Es ≤ sharpSz e' d' N' Es' := by
  unfold sharpSz
  gcongr

theorem sharpBound_le {Bk e d N Es e' d' N' Es' : ℕ} (he : e ≤ e') (hd : d ≤ d') (hN : N ≤ N')
    (hE : Es ≤ Es') : sharpBound Bk e d N Es ≤ sharpBound Bk e' d' N' Es' := by
  unfold sharpBound
  have h0 : 0 < max 1 Bk := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h1 : max 1 Bk ^ d ≤ max 1 Bk ^ d' := Nat.pow_le_pow_right h0 hd
  have h2 := sharpSz_le he hd hN hE
  gcongr

theorem pairN_le {k b L L' : ℕ} (h : L ≤ L') : pairN k b L ≤ pairN k b L' := by
  unfold pairN
  have h0 : 0 < max 1 (max k b) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h1 : max 1 (max k b) ^ L ≤ max 1 (max k b) ^ L' := Nat.pow_le_pow_right h0 h
  gcongr

/-! ### The bounds at the sum of the corners in the cutoff -/

section Cut

variable {n p k a dF ℓ ℓ' : ℕ} (hl : ℓ ≤ ℓ') (h1 : 1 ≤ ℓ)
include hl h1

theorem detDFP_le_cut (t : ℕ) : detDFP paperLengthsP k ℓ a dF t ≤ detDFP paperLengthsP k ℓ' a dF t :=
  detDFP_le le_rfl hl h1 le_rfl le_rfl t

theorem detMgP_le_cut : detMgP paperLengthsP n p k ℓ a dF ≤ detMgP paperLengthsP n p k ℓ' a dF :=
  detMgP_le le_rfl hl h1 le_rfl le_rfl le_rfl le_rfl

theorem detMP_le_cut : detMP paperLengthsP n p k ℓ a dF ≤ detMP paperLengthsP n p k ℓ' a dF := by
  have := detMgP_le_cut (n := n) (p := p) (k := k) (a := a) (dF := dF) hl h1
  unfold detMgP at this
  omega

theorem detD0P_le : detD0P paperLengthsP n p k ℓ a dF ≤ detD0P paperLengthsP n p k ℓ' a dF := by
  unfold detD0P
  exact (detDFP_le_cut hl h1 _).trans (detDFP_mono' k ℓ' a dF (detMgP_le_cut hl h1))

theorem detE0AtP_le (m : ℕ) : detE0AtP paperLengthsP n p k ℓ a dF m ≤ detE0AtP paperLengthsP n p k ℓ' a dF m := by
  unfold detE0AtP
  have hD := detDFP_le_cut (k := k) (a := a) (dF := dF) hl h1 (m + detCP n)
  refine sharpBound_le le_rfl hD (pairN_le (by gcongr)) (symEsU_le (by gcongr))

theorem detE0P_le : detE0P paperLengthsP n p k ℓ a dF ≤ detE0P paperLengthsP n p k ℓ' a dF :=
  maxEnum_nat_le (fun m => detE0AtP_le hl h1 m) (detMP_le_cut hl h1)

theorem detGsNP_le : detGsNP paperLengthsP n p k ℓ a dF ≤ detGsNP paperLengthsP n p k ℓ' a dF := by
  unfold detGsNP
  have hM := detMP_le_cut (n := n) (p := p) (k := k) (a := a) (dF := dF) hl h1
  have h2 : 2 ^ (detMP paperLengthsP n p k ℓ a dF + 1) ≤ 2 ^ (detMP paperLengthsP n p k ℓ' a dF + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 0 < pP0 (n + k) (k * (p ^ 3 + 1)) k := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h4 := Nat.pow_le_pow_right h3 hM
  gcongr

end Cut

/-! ### The graded realization in the cutoff -/

section Grad

variable {k ℓ ℓ' : ℕ} (hl : ℓ ≤ ℓ') (h1 : 1 ≤ ℓ)
include hl h1

theorem wire_le_cut : paperLengthsP.toOddLengths.wire k ℓ ≤ paperLengthsP.toOddLengths.wire k ℓ' :=
  gradeWireLen_le le_rfl hl

theorem side_le_cut : paperLengthsP.toOddLengths.side k ℓ ≤ paperLengthsP.toOddLengths.side k ℓ' :=
  ordLen_le le_rfl hl h1

theorem word_le_cut : paperLengthsP.toOddLengths.word k ℓ ≤ paperLengthsP.toOddLengths.word k ℓ' :=
  inStrLen_le le_rfl hl

theorem relCL_le_cut : paperLengthsP.toOddLengths.relCL k ℓ ≤ paperLengthsP.toOddLengths.relCL k ℓ' := by
  have := relLenClosed_le (k := k) le_rfl hl h1
  show relLenClosed k ℓ - 1 ≤ relLenClosed k ℓ' - 1
  omega

theorem carCL_le_cut : paperLengthsP.toOddLengths.carCL k ℓ ≤ paperLengthsP.toOddLengths.carCL k ℓ' :=
  relCL_le_cut hl h1

theorem wrapLenP_le_cut (a : ℕ) :
    wrapLenP paperLengthsP.toOddLengths k ℓ a ≤ wrapLenP paperLengthsP.toOddLengths k ℓ' a := by
  unfold wrapLenP
  have := wire_le_cut (k := k) hl h1
  omega

theorem oddWoL_le : oddWoL paperLengthsP.toOddLengths k ℓ ≤ oddWoL paperLengthsP.toOddLengths k ℓ' := by
  unfold oddWoL
  have := side_le_cut (k := k) hl h1
  omega

theorem letDimSL_le (p kr : ℕ) :
    letDimSL paperLengthsP.toOddLengths k ℓ p kr ≤ letDimSL paperLengthsP.toOddLengths k ℓ' p kr := by
  unfold letDimSL letDimL
  have h0 : 0 < max 1 p := lt_of_lt_of_le one_pos (le_max_left _ _)
  have := Nat.pow_le_pow_right h0 (wire_le_cut (k := k) hl h1)
  omega

theorem ruleDimSL_le (p kr : ℕ) :
    ruleDimSL paperLengthsP.toOddLengths k ℓ p kr ≤ ruleDimSL paperLengthsP.toOddLengths k ℓ' p kr := by
  unfold ruleDimSL
  have h0 : 0 < max 1 p := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hs := side_le_cut (k := k) hl h1
  have hw := wire_le_cut (k := k) hl h1
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h0 (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hw))

theorem inDimSL_le (p kr : ℕ) :
    inDimSL paperLengthsP.toOddLengths k ℓ p kr ≤ inDimSL paperLengthsP.toOddLengths k ℓ' p kr := by
  unfold inDimSL
  have h0 : 0 < max 1 p := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hs := word_le_cut (k := k) hl h1
  have hw := wire_le_cut (k := k) hl h1
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h0 (Nat.add_le_add_left (Nat.mul_le_mul hs hw) _))

theorem oddDmSL_le (p kr : ℕ) :
    oddDmSL paperLengthsP.toOddLengths k ℓ p kr ≤ oddDmSL paperLengthsP.toOddLengths k ℓ' p kr :=
  max_le_max (letDimSL_le hl h1 p kr) (max_le_max (ruleDimSL_le hl h1 p kr) (inDimSL_le hl h1 p kr))

omit hl h1 in
theorem wrapCount_le {nA L c kr D L' D' : ℕ} (hL : L ≤ L') (hD : D ≤ D') :
    wrapCount nA L c kr D ≤ wrapCount nA L' c kr D' := by
  unfold wrapCount
  have h1 : (∑ n ∈ Finset.range (L + 2), nA ^ n) ≤ ∑ n ∈ Finset.range (L' + 2), nA ^ n :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
  have h2 : max 1 c ^ (L + 1) ≤ max 1 c ^ (L' + 1) :=
    Nat.pow_le_pow_right (lt_of_lt_of_le one_pos (le_max_left _ _)) (by omega)
  gcongr

omit hl h1 in
theorem presCount_le {nΓ L c kr Dx L' Dx' : ℕ} (hL : L ≤ L') (hD : Dx ≤ Dx') :
    presCount nΓ L c kr Dx ≤ presCount nΓ L' c kr Dx' := by
  unfold presCount
  have h1 : (∑ n ∈ Finset.range (L + 2), alphSize nΓ ^ n) ≤ ∑ n ∈ Finset.range (L' + 2), alphSize nΓ ^ n :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
  have h2 : max 1 c ^ (L + 1) ≤ max 1 c ^ (L' + 1) :=
    Nat.pow_le_pow_right (lt_of_lt_of_le one_pos (le_max_left _ _)) (by omega)
  gcongr

theorem oddNSL_le (nI nΓ a p kr c : ℕ) :
    oddNSL paperLengthsP.toOddLengths nI nΓ k ℓ a p kr c ≤ oddNSL paperLengthsP.toOddLengths nI nΓ k ℓ' a p kr c := by
  unfold oddNSL
  have hw := wire_le_cut (k := k) hl h1
  exact max_le_max le_rfl (max_le_max le_rfl (max_le_max (wrapCount_le (by omega) (letDimSL_le hl h1 p kr))
    (max_le_max (presCount_le (relCL_le_cut hl h1) (ruleDimSL_le hl h1 p kr))
      (presCount_le (carCL_le_cut hl h1) (inDimSL_le hl h1 p kr)))))

theorem facBound_le_cut : LoopGraph.facBound k ℓ ≤ LoopGraph.facBound k ℓ' := lfacBound_le le_rfl hl

end Grad

end SymPlGH.Paper.CandidateSize

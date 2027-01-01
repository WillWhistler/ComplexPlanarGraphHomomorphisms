module

public import SymPlGH.Paper.Section44CandidateOrder

/-!
# The size bound of the sorted odd branch grows with the order (Section 44.1)

The size bound of a shape of the sorted odd branch, `pairNormST (reqLenP Λ x) (oddParamsP Λ x)`, at the lengths
`paperLengthsP` of the proof of Theorem 44.4, is monotone in the first integer `x.1` (the order):
every integer it is built from (the chains `2q`, `q = x.1⁴`, the dimensions `ν_num = q^{2q}` and
`n_P`, the representative bound, the cutoff, the lengths of Steps 4 and 5, the stable length of the
sum of the corners and the height of the tree of leading monomials) grows with the order. Hence the
shape and grading bounds at the order `n ≤ c.rows` of the candidate are at most those at the rows,
and the specification of the library is complete with witnesses built at the order of the
candidate.

* `treeHeight_le_treeHeight`: the height of the tree of leading monomials grows with the dimension
  and the degree bounds;
* `sharpSeq_le_sharpSeq`: the sharp sequence grows with its length function and its index;
* `pBf_le_pBf`: the bound on the numbers of a shape grows with its integers;
* `oddQLenP_le_oddQLenP`, `pairNormS_oddParamsP_le`: the word length and the size bound grow with
  the order;
* `oddSizeCand_le`, `oddCSizeCand_le_oddCSizeP`, `oddCSizeCand_eq_oddCSizeP`: the size bound at the
  candidates is the size bound of the library;
* `oddGSpec_completeB_of_supplyCandP`, `sortedOdd_soundComplete_cand_paperP`: Theorem 44.4 for the
  specification of the library, with the witness of completeness at the order of its candidate.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.CandidateSize

open SymPlGH.Decision.Bounded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.OddCol

/-! ### Generic monotonicity -/

theorem pow_le_pow_of_pos {a b n m : ℕ} (ha : 0 < a) (hab : a ≤ b) (hnm : n ≤ m) : a ^ n ≤ b ^ m :=
  (Nat.pow_le_pow_left hab n).trans (Nat.pow_le_pow_right (lt_of_lt_of_le ha hab) hnm)

/-- `q ↦ q^{2q}` is monotone. -/
theorem selfPow_le {q q' : ℕ} (h : q ≤ q') : q ^ (2 * q) ≤ q' ^ (2 * q') := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rcases Nat.eq_zero_or_pos q' with rfl | h'
    · exact le_rfl
    · simpa using Nat.one_le_pow _ _ h'
  · exact pow_le_pow_of_pos hq h (by omega)

/-- **The height of the tree of leading monomials grows with the dimension and the degree bounds**:
a valid list in `ℕ^k` padded by zeros is a valid list in `ℕ^{k'}`. -/
theorem treeHeight_le_treeHeight {k k' : ℕ} {B B' : ℕ → ℕ} (hk : k ≤ k') (h : ∀ j, B j ≤ B' j) :
    SymPlGH.Decision.Bounds.treeHeight k B ≤ SymPlGH.Decision.Bounds.treeHeight k' B' := by
  classical
  have hE : IsEmpty (SymPlGH.Decision.Bounds.ValidList k B (SymPlGH.Decision.Bounds.treeHeight k' B')) := by
    refine ⟨fun v => (SymPlGH.Decision.Bounds.treeHeight_spec k' B').false
      ⟨fun i c => if hc : c.1 < k then v.1 i ⟨c.1, hc⟩ else 0, fun i j hij hle => ?_, fun j => ?_⟩⟩
    · refine v.2.1 i j hij fun c => ?_
      have := hle ⟨c.1, lt_of_lt_of_le c.2 hk⟩
      simpa only [c.2, ↓reduceDIte] using this
    · have hs : (∑ c : Fin k', if hc : c.1 < k then v.1 j ⟨c.1, hc⟩ else 0) = ∑ c : Fin k, v.1 j c := by
        let g : ℕ → ℕ := fun c => if hc : c < k then v.1 j ⟨c, hc⟩ else 0
        have e1 : (∑ c : Fin k', if hc : c.1 < k then v.1 j ⟨c.1, hc⟩ else 0) = ∑ c ∈ Finset.range k', g c :=
          Fin.sum_univ_eq_sum_range g k'
        have e2 : (∑ c : Fin k, v.1 j c) = ∑ c ∈ Finset.range k, g c := by
          rw [← Fin.sum_univ_eq_sum_range g k]
          refine Finset.sum_congr rfl fun c _ => ?_
          simp only [g, c.2, ↓reduceDIte]
        rw [e1, e2]
        refine (Finset.sum_subset (Finset.range_subset_range.2 hk) fun c _ hc => ?_).symm
        have : ¬ c < k := fun h => hc (Finset.mem_range.2 h)
        simp only [g, this, ↓reduceDIte]
      rw [hs]
      exact (v.2.2 j).trans (h j)
  unfold SymPlGH.Decision.Bounds.treeHeight
  exact Nat.find_min' _ hE

theorem mseq_le_mseq {g g' : ℕ → ℕ} (hgg : ∀ m, g m ≤ g' m) (hg' : Monotone g') (hm : ∀ m, m ≤ g' m)
    (m₀ : ℕ) {a a' : ℕ} (ha : a ≤ a') : mseq g m₀ a ≤ mseq g' m₀ a' := by
  have h1 : ∀ a, mseq g m₀ a ≤ mseq g' m₀ a := by
    intro a
    induction a with
    | zero => exact le_rfl
    | succ a ih => exact (hgg _).trans (hg' ih)
  exact (h1 a).trans (mseq_mono g' hm m₀ ha)

/-- **The sharp sequence grows with its length function and its index.** -/
theorem sharpSeq_le_sharpSeq {Gl Gl' : ℕ → ℕ} (h : ∀ m, Gl m ≤ Gl' m) (hm : Monotone Gl') {a a' : ℕ}
    (ha : a ≤ a') : sharpSeq Gl a ≤ sharpSeq Gl' a' :=
  mseq_le_mseq (fun m => by have := h m; omega) (fun m m' hmm => by have := hm hmm; omega)
    (fun m => by omega) 6 ha

theorem cntW_mono (N : ℕ) : Monotone (cntW N) := by
  refine monotone_nat_of_le_succ fun D => ?_
  have h1 : 1 ≤ cntW N D := by cases D <;> simp only [cntW] <;> omega
  show cntW N D ≤ N + 1 + cntW N D * cntW N D
  nlinarith

theorem cntW_le {N N' D D' : ℕ} (hN : N ≤ N') (hD : D ≤ D') : cntW N D ≤ cntW N' D' := by
  have h : ∀ D, cntW N D ≤ cntW N' D := by
    intro D
    induction D with
    | zero => simp only [cntW]; omega
    | succ D ih =>
      simp only [cntW]
      have := Nat.mul_le_mul ih ih
      omega
  exact (h D).trans (cntW_mono N' hD)

/-! ### The bound on the numbers of a shape -/

theorem pGl_mono (n dG : ℕ) : Monotone (pGl n dG) := fun m m' h => by
  unfold pGl
  omega

section Pair

variable {n p k dG cnt n' p' k' dG' cnt' : ℕ} (hn : n ≤ n') (hp : p ≤ p') (hk : k ≤ k') (hd : dG ≤ dG')
  (hc : cnt ≤ cnt')
include hn hp hk

theorem pRm_le : pRm n p k ≤ pRm n' p' k' := by
  unfold pRm
  exact Nat.mul_le_mul (max_le_max hk (by gcongr)) (Nat.mul_le_mul (pow_le_pow_of_pos (by omega) (by omega) hn) hk)

theorem pDl_le : pDl n p ≤ pDl n' p' := by
  unfold pDl
  gcongr

theorem pDm_le : pDm n p k ≤ pDm n' p' k' := by
  unfold pDm
  have := pRm_le hn hp hk
  have := pDl_le hn hp hk
  omega

theorem pNb_le : pNb n p k ≤ pNb n' p' k' := by
  unfold pNb
  have := pRm_le hn hp hk
  gcongr

theorem pRQ_le : pRQ n p k ≤ pRQ n' p' k' := by
  have h : pNl n ≤ pNl n' := by
    unfold pNl
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show n + 1 ≤ n' + 1 by omega)
    omega
  unfold pRQ
  exact Nat.mul_le_mul (Nat.mul_le_mul h h) (pNb_le hn hp hk)

theorem pP0_le : pP0 n p k ≤ pP0 n' p' k' := by
  unfold pP0
  have := pDl_le hn hp hk
  gcongr

omit hp hk in
theorem pGl_le (m m' : ℕ) (hm : m ≤ m') (hd : dG ≤ dG') : pGl n dG m ≤ pGl n' dG' m' := by
  unfold pGl SymPlGH.Decision.Bounded.pE
  gcongr


include hd

theorem pA_le : pA n p k dG ≤ pA n' p' k' dG' := by
  unfold pA
  have h1 := pRQ_le hn hp hk
  have h2 := pP0_le hn hp hk
  refine Nat.add_le_add h1 (treeHeight_le_treeHeight (by gcongr) fun j =>
    sharpSeq_le_sharpSeq (fun m => pGl_le hn m m le_rfl hd) (pGl_mono _ _) (by omega))

theorem pM_le : pM n p k dG ≤ pM n' p' k' dG' := by
  unfold pM
  exact sharpSeq_le_sharpSeq (fun m => pGl_le hn m m le_rfl hd) (pGl_mono _ _) (pA_le hn hp hk hd)

theorem pLw_le : pLw n p k dG ≤ pLw n' p' k' dG' := by
  unfold pLw SymPlGH.Decision.Bounded.pE
  have := pM_le hn hp hk hd
  omega

theorem pNs_le : pNs n p k dG ≤ pNs n' p' k' dG' := by
  unfold pNs
  have h1 := pM_le hn hp hk hd
  have h2 := pP0_le hn hp hk
  have h3 : 0 < pP0 n p k := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h4 : 2 ^ (pM n p k dG + 1) ≤ 2 ^ (pM n' p' k' dG' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 := pow_le_pow_of_pos h3 h2 h1
  gcongr

include hc

theorem pSlots_le : pSlots n p k dG cnt ≤ pSlots n' p' k' dG' cnt' := by
  unfold pSlots pNl
  have h1 := pNb_le hn hp hk
  have h2 := pNs_le hn hp hk hd
  have h3 := blockBound_mono hn
  have h4 : 2 ^ (n + 1) ≤ 2 ^ (n' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  gcongr

theorem pB0_le : pB0 n p k dG cnt ≤ pB0 n' p' k' dG' cnt' := by
  unfold pB0 pNl
  have h1 := pDm_le hn hp hk
  have h2 := pLw_le hn hp hk hd
  have h3 := pSlots_le hn hp hk hd hc
  have h4 := blockBound_mono hn
  have h5 : 2 ^ (n + 1) ≤ 2 ^ (n' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h6 : 0 < pDm n p k := by unfold pDm; omega
  have h7 := pow_le_pow_of_pos h6 h1 h2
  gcongr

/-- **The bound on the numbers of a shape grows with its integers.** -/
theorem pBf_le : pBf n p k dG cnt ≤ pBf n' p' k' dG' cnt' := by
  unfold pBf qBound hLeaves
  have h1 := pB0_le hn hp hk hd hc
  have h2 : cntW 2 (4 * (pB0 n p k dG cnt + 3) ^ 2) ≤ cntW 2 (4 * (pB0 n' p' k' dG' cnt' + 3) ^ 2) :=
    cntW_mono 2 (by gcongr)
  have h3 : 2 ^ (4 * (pB0 n p k dG cnt + 3) ^ 2 + 1) ≤ 2 ^ (4 * (pB0 n' p' k' dG' cnt' + 3) ^ 2 + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by gcongr)
  gcongr

/-- **The bound on the numbers of a shape with its queries up to `dM` grows with its integers and `dM`.** -/
theorem pairBndT_le {dM dM' : ℕ} (hM : dM ≤ dM') :
    pairBndT dM (n, p, k, dG, cnt) ≤ pairBndT dM' (n', p', k', dG', cnt') := by
  unfold pairBndT qBound hLeaves
  dsimp only
  have h1 := pB0_le hn hp hk hd hc
  have h2 : cntW 2 (4 * (pB0 n p k dG cnt + dM + 3) ^ 2) ≤ cntW 2 (4 * (pB0 n' p' k' dG' cnt' + dM' + 3) ^ 2) :=
    cntW_mono 2 (by gcongr)
  have h3 : 2 ^ (4 * (pB0 n p k dG cnt + dM + 3) ^ 2 + 1) ≤ 2 ^ (4 * (pB0 n' p' k' dG' cnt' + dM' + 3) ^ 2 + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by gcongr)
  gcongr

end Pair

/-! ### The lengths of Steps 4 and 5 -/

section Lengths

variable {k c k' c' : ℕ} (hk : k ≤ k') (hcc : c ≤ c')
include hk hcc

theorem arrowBound_le : arrowBound k c ≤ arrowBound k' c' := by
  unfold arrowBound
  gcongr

theorem gradeWireLen_le : gradeWireLen k c ≤ gradeWireLen k' c' := by
  unfold gradeWireLen
  have := arrowBound_le hk hcc
  gcongr

theorem lfacBound_le : LoopGraph.facBound k c ≤ LoopGraph.facBound k' c' := by
  unfold LoopGraph.facBound
  exact pow_le_pow_of_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) (max_le_max hcc le_rfl) (by gcongr)

omit hk hcc in
theorem cfB_le {n n' ℓ ℓ' : ℕ} (hℓ : 1 ≤ ℓ) (h : n ≤ n') (hl : ℓ ≤ ℓ') : cfB n ℓ ≤ cfB n' ℓ' := by
  unfold cfB
  have p : ℓ ^ n ≤ ℓ' ^ n' := pow_le_pow_of_pos (by omega) hl h
  have q : n * ℓ ^ n ≤ n' * ℓ' ^ n' := Nat.mul_le_mul h p
  exact Nat.mul_le_mul (pow_le_pow_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl q) h)
    (Nat.mul_le_mul h (Nat.add_le_add p (Nat.mul_le_mul (Nat.mul_le_mul h q) hl)))

theorem normBound_le : LoopGraph.normBound k c ≤ LoopGraph.normBound k' c' := by
  unfold LoopGraph.normBound
  have hm : max c 1 ≤ max c' 1 := max_le_max hcc le_rfl
  have hk2 : k ^ 2 ≤ k' ^ 2 := by gcongr
  exact Nat.add_le_add (pow_le_pow_of_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) hm hk2)
    (cfB_le (le_max_right _ _) hk2 hm)

theorem inStrLen_le : inStrLen k c ≤ inStrLen k' c' := by
  unfold inStrLen
  have := normBound_le hk hcc
  have := lfacBound_le hk hcc
  gcongr

theorem relBound_le : LoopGraph.relBound k c ≤ LoopGraph.relBound k' c' := by
  unfold LoopGraph.relBound
  exact pow_le_pow_of_pos (by omega) (by gcongr) (by omega)

theorem Nbound_le {L L' : ℕ} (hL : L ≤ L') : LoopGraph.Nbound k c L ≤ LoopGraph.Nbound k' c' L' := by
  unfold LoopGraph.Nbound
  have hm : max c 1 ≤ max c' 1 := max_le_max hcc le_rfl
  have hr := relBound_le hk hcc
  exact LoopGraph.relCost_mono hk hm hL (Nat.mul_le_mul hr
    (LoopGraph.coefN_mono (le_max_right c 1) hr (by gcongr) hm hL))

variable (hc : 1 ≤ c)
include hc

theorem ordLen_le : ordLen k c ≤ ordLen k' c' := by
  unfold ordLen
  exact max_le_max le_rfl (pow_le_pow_of_pos (by omega) hcc (by gcongr))

theorem derLen_le {l l' : ℕ} (hl : l ≤ l') : derLen k c l ≤ derLen k' c' l' := by
  unfold derLen
  have h1 := ordLen_le hk hcc hc
  have h2 := gradeWireLen_le hk hcc
  exact Nbound_le hk hcc (max_le_max (by gcongr) (by gcongr))

theorem relLen_le {d d' l l' : ℕ} (hd : d ≤ d') (hl : l ≤ l') : relLen k c d l ≤ relLen k' c' d' l' := by
  unfold relLen
  have h1 := ordLen_le hk hcc hc
  have h2 := gradeWireLen_le hk hcc
  have h3 : max (2 * ordLen k c) l ≤ max (2 * ordLen k' c') l' := max_le_max (by omega) hl
  gcongr

theorem relLenClosed_le : relLenClosed k c ≤ relLenClosed k' c' := by
  unfold relLenClosed
  have h := inStrLen_le hk hcc
  exact relLen_le hk hcc hc (derLen_le hk hcc hc h) h

theorem memPaper_le {a a' t t' : ℕ} (ha : a ≤ a') (ht : t ≤ t') : memPaper k c a t ≤ memPaper k' c' a' t' := by
  unfold memPaper
  have h1 := relLenClosed_le hk hcc hc
  have h2 := gradeWireLen_le hk hcc
  have h3 := ordLen_le hk hcc hc
  have h4 := inStrLen_le hk hcc
  have h5 : 2 * gradeWireLen k c + a + 1 ≤ 2 * gradeWireLen k' c' + a' + 1 := by omega
  have h6 : 0 < 2 * gradeWireLen k c + a + 1 := by omega
  have p1 := pow_le_pow_of_pos h6 h5 h3
  have p2 := pow_le_pow_of_pos h6 h5 (show 2 * ordLen k c ≤ 2 * ordLen k' c' by omega)
  have p3 := pow_le_pow_of_pos h6 h5 h4
  have r1 := redB_mono (show 2 * ordLen k c ≤ 2 * ordLen k' c' by omega)
  gcongr

theorem oddWP_paper_le {a a' : ℕ} (ha : a ≤ a') :
    oddWP paperLengthsP.toOddLengths k c a ≤ oddWP paperLengthsP.toOddLengths k' c' a' := by
  show max (2 * gradeWireLen k c + a + 1) (max (relLenClosed k c - 1 + 1) (relLenClosed k c - 1 + 1)) ≤
    max (2 * gradeWireLen k' c' + a' + 1) (max (relLenClosed k' c' - 1 + 1) (relLenClosed k' c' - 1 + 1))
  have h1 := relLenClosed_le hk hcc hc
  have h2 := gradeWireLen_le hk hcc
  exact max_le_max (by omega) (max_le_max (by omega) (by omega))

theorem ansD0P_paper_le {a a' d d' : ℕ} (ha : a ≤ a') (hd : d ≤ d') :
    ansD0P paperLengthsP.toOddLengths k c a d ≤ ansD0P paperLengthsP.toOddLengths k' c' a' d' := by
  unfold ansD0P
  have h1 := oddWP_paper_le hk hcc hc ha
  have h2 : paperLengthsP.word k c ≤ paperLengthsP.word k' c' := inStrLen_le hk hcc
  have h3 : (d + 4) * (paperLengthsP.word k c + 2) ≤ (d' + 4) * (paperLengthsP.word k' c' + 2) := by gcongr
  have h4 := redB_mono h3
  have h5 := pow_le_pow_of_pos (show 0 < oddWP paperLengthsP.toOddLengths k c a + 2 by omega)
    (show oddWP paperLengthsP.toOddLengths k c a + 2 ≤ oddWP paperLengthsP.toOddLengths k' c' a' + 2 by omega)
    (show (d + 4) * (paperLengthsP.word k c + 2) + 2 ≤ (d' + 4) * (paperLengthsP.word k' c' + 2) + 2 by omega)
  gcongr

end Lengths

/-! ### The stable length of the sum of the corners -/

section Sum

theorem sumGl_le {n n' c c' m m' : ℕ} {D D' : ℕ → ℕ} (hn : n ≤ n') (hc : c ≤ c') (hm : m ≤ m')
    (hD : ∀ t, D t ≤ D' t) (hD' : Monotone D') : sumGl n D c m ≤ sumGl n' D' c' m' := by
  unfold sumGl SymPlGH.Decision.Bounded.pE
  have := (hD (m + c)).trans (hD' (show m + c ≤ m' + c' by omega))
  gcongr

theorem sumGl_mono (n c : ℕ) {D : ℕ → ℕ} (hD : Monotone D) : Monotone (sumGl n D c) := fun _ _ h =>
  sumGl_le le_rfl le_rfl h (fun _ => le_rfl) hD

variable {n p k c n' p' k' c' : ℕ} {D D' : ℕ → ℕ} (hn : n ≤ n') (hp : p ≤ p') (hk : k ≤ k') (hc : c ≤ c')
  (hD : ∀ t, D t ≤ D' t) (hD' : Monotone D')
include hn hp hk hc hD hD'

theorem sumA_le : sumA n p k D c ≤ sumA n' p' k' D' c' := by
  unfold sumA
  have h1 := pRQ_le hn hp hk
  have h2 := pP0_le hn hp hk
  exact Nat.add_le_add h1 (treeHeight_le_treeHeight (by gcongr) fun j =>
    sharpSeq_le_sharpSeq (fun m => sumGl_le hn hc le_rfl hD hD') (sumGl_mono _ _ hD') (by omega))

theorem sumM_le : sumM n p k D c ≤ sumM n' p' k' D' c' := by
  unfold sumM
  exact sharpSeq_le_sharpSeq (fun m => sumGl_le hn hc le_rfl hD hD') (sumGl_mono _ _ hD')
    (sumA_le hn hp hk hc hD hD')

end Sum

section Det

variable {k ℓ a dF k' ℓ' a' dF' : ℕ} (hk : k ≤ k') (hl : ℓ ≤ ℓ') (h1 : 1 ≤ ℓ) (ha : a ≤ a') (hF : dF ≤ dF')
include hk hl h1 ha hF

theorem detDFP_le (t : ℕ) : detDFP paperLengthsP k ℓ a dF t ≤ detDFP paperLengthsP k' ℓ' a' dF' t :=
  max_le_max hF (memPaper_le hk hl h1 ha le_rfl)

omit hk hl h1 ha hF in
theorem detDFP_mono' (k ℓ a dF : ℕ) : Monotone (detDFP paperLengthsP k ℓ a dF) := fun _ _ h =>
  max_le_max le_rfl (paperLengthsP_memValid.mem_mono h)

theorem detMgP_le {n p n' p' : ℕ} (hn : n ≤ n') (hp : p ≤ p') :
    detMgP paperLengthsP n p k ℓ a dF ≤ detMgP paperLengthsP n' p' k' ℓ' a' dF' := by
  unfold detMgP detMP detCP SymPlGH.Decision.Bounded.pE
  have := sumM_le (show n + k ≤ n' + k' by omega) (show k * (p ^ 3 + 1) ≤ k' * (p' ^ 3 + 1) by gcongr) hk
    (show 2 * n + 2 + 4 ≤ 2 * n' + 2 + 4 by omega) (detDFP_le hk hl h1 ha hF) (detDFP_mono' _ _ _ _)
  omega

/-- **The word length of the memberships grows with its integers.** -/
theorem detD0P_le_ints {n p n' p' : ℕ} (hn : n ≤ n') (hp : p ≤ p') :
    detD0P paperLengthsP n p k ℓ a dF ≤ detD0P paperLengthsP n' p' k' ℓ' a' dF' :=
  (detDFP_le hk hl h1 ha hF _).trans (detDFP_mono' _ _ _ _ (detMgP_le hk hl h1 ha hF hn hp))

end Det

/-! ### The integers of the odd branch at an order -/

section Odd

variable {q q' : ℕ} (hq : q ≤ q')
include hq

theorem oddTableK_le : oddTableK q ≤ oddTableK q' := selfPow_le hq

theorem oddTableP_le : oddTableP q ≤ oddTableP q' := by
  unfold oddTableP
  have := oddTableK_le hq
  gcongr

theorem oddTableT_le : oddTableT q ≤ oddTableT q' := by
  unfold oddTableT
  have := oddTableK_le hq
  have := oddTableP_le hq
  gcongr

theorem oddDimP_le : oddDimP q ≤ oddDimP q' := max_le_max (oddTableK_le hq) (oddTableP_le hq)

theorem oddTableN_le (h : ℕ) : oddTableN q h ≤ oddTableN q' h := by
  unfold oddTableN
  rw [factF_eq, factF_eq]
  have h1 := Nat.factorial_le hq
  have h2 : 2 ^ oddTableK q ≤ 2 ^ oddTableK q' := Nat.pow_le_pow_right (by norm_num) (oddTableK_le hq)
  have h3 := oddTableT_le hq
  have h4 : 3 ^ (4 * q * phiC h * oddTableT q ^ 2) ≤ 3 ^ (4 * q' * phiC h * oddTableT q' ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (by gcongr)
  gcongr

theorem oddTableU_le (h w : ℕ) : oddTableU q h w ≤ oddTableU q' h w := by
  unfold oddTableU
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (oddTableN_le hq h))

theorem oddWordLen_le (h w : ℕ) : oddWordLen q h w ≤ oddWordLen q' h w := by
  unfold oddWordLen
  have := oddTableU_le hq h w
  omega

/-- The cutoff of the library at an order. -/
theorem cutoff_le (h w : ℕ) : max 4 ((oddWordLen q h w + 2) * (2 * oddTableK q - 1)) ≤
    max 4 ((oddWordLen q' h w + 2) * (2 * oddTableK q' - 1)) := by
  have := oddWordLen_le hq h w
  have := oddTableK_le hq
  exact max_le_max le_rfl (Nat.mul_le_mul (by omega) (by omega))

end Odd

section Ints

variable {a a' : ℕ} (y : ℕ × ℕ × ℕ × ℕ × ℕ) (ha : a ≤ a')
include ha

theorem oddTableQ_le : oddTableQ (a, y).1 (a, y).2.1 ≤ oddTableQ (a', y).1 (a', y).2.1 :=
  Nat.pow_le_pow_left ha 4

theorem ansRowP_le : ansRowP paperLengthsP (a, y) ≤ ansRowP paperLengthsP (a', y) := by
  have hq := oddTableQ_le y ha
  unfold ansRowP ansLenPaper
  have h1 := oddTableU_le hq y.1 y.2.1
  have hK := oddTableK_le hq
  have hc := cutoff_le hq y.1 y.2.1
  have hw : paperLengthsP.word (oddTableK (oddTableQ (a, y).1 (a, y).2.1))
      (max 4 ((oddWordLen (oddTableQ (a, y).1 (a, y).2.1) (a, y).2.1 (a, y).2.2.1 + 2) *
        (2 * oddTableK (oddTableQ (a, y).1 (a, y).2.1) - 1))) ≤
      paperLengthsP.word (oddTableK (oddTableQ (a', y).1 (a', y).2.1))
      (max 4 ((oddWordLen (oddTableQ (a', y).1 (a', y).2.1) (a', y).2.1 (a', y).2.2.1 + 2) *
        (2 * oddTableK (oddTableQ (a', y).1 (a', y).2.1) - 1))) := inStrLen_le hK hc
  have hW := oddWP_paper_le hK hc ((show (1 : ℕ) ≤ 4 by norm_num).trans (le_max_left _ _))
    (show 2 * oddTableQ (a, y).1 (a, y).2.1 + 2 ≤ 2 * oddTableQ (a', y).1 (a', y).2.1 + 2 by omega)
  have hS : (3 * oddTableU (oddTableQ (a, y).1 (a, y).2.1) (a, y).2.1 (a, y).2.2.1 + 4) *
      (paperLengthsP.word (oddTableK (oddTableQ (a, y).1 (a, y).2.1))
        (max 4 ((oddWordLen (oddTableQ (a, y).1 (a, y).2.1) (a, y).2.1 (a, y).2.2.1 + 2) *
          (2 * oddTableK (oddTableQ (a, y).1 (a, y).2.1) - 1))) + 2) ≤
      (3 * oddTableU (oddTableQ (a', y).1 (a', y).2.1) (a', y).2.1 (a', y).2.2.1 + 4) *
      (paperLengthsP.word (oddTableK (oddTableQ (a', y).1 (a', y).2.1))
        (max 4 ((oddWordLen (oddTableQ (a', y).1 (a', y).2.1) (a', y).2.1 (a', y).2.2.1 + 2) *
          (2 * oddTableK (oddTableQ (a', y).1 (a', y).2.1) - 1))) + 2) := by
    gcongr
  have hr := redB_mono hS
  have hp := pow_le_pow_of_pos (Nat.succ_pos _) (Nat.add_le_add_right hW 2) (Nat.add_le_add_right hS 2)
  gcongr

theorem oddQLen₀P_le : oddQLen₀P paperLengthsP (a, y) ≤ oddQLen₀P paperLengthsP (a', y) := by
  have hq := oddTableQ_le y ha
  have hK := oddTableK_le hq
  have hc := cutoff_le hq (a, y).2.1 (a, y).2.2.1
  have hW := oddWordLen_le hq (a, y).2.1 (a, y).2.2.1
  unfold oddQLen₀P
  dsimp only at *
  exact max_le_max (by omega) (ansD0P_paper_le hK hc ((show (1 : ℕ) ≤ 4 by norm_num).trans (le_max_left _ _))
    (by omega) (by omega))

theorem oddQLenP_le : oddQLenP paperLengthsP (a, y) ≤ oddQLenP paperLengthsP (a', y) := by
  have hq := oddTableQ_le y ha
  have hK := oddTableK_le hq
  have hc := cutoff_le hq (a, y).2.1 (a, y).2.2.1
  have h0 := oddQLen₀P_le y ha
  have hr := ansRowP_le y ha
  have hP := oddDimP_le hq
  unfold oddQLenP
  dsimp only at *
  exact max_le_max (max_le_max h0 (Nat.pow_le_pow_left hq _))
    (detMgP_le hK hc ((show (1 : ℕ) ≤ 4 by norm_num).trans (le_max_left _ _)) (by omega) hr (by omega) hP)

/-- **The word length of the memberships grows with the order.** -/
theorem reqLenP_le : reqLenP paperLengthsP (a, y) ≤ reqLenP paperLengthsP (a', y) := by
  have hq := oddTableQ_le y ha
  have hK := oddTableK_le hq
  have hc := cutoff_le hq (a, y).2.1 (a, y).2.2.1
  have hr := ansRowP_le y ha
  have hP := oddDimP_le hq
  unfold reqLenP oAP oP oK oL oQ
  dsimp only at *
  exact detD0P_le_ints hK hc ((show (1 : ℕ) ≤ 4 by norm_num).trans (le_max_left _ _)) (by omega) hr (by omega) hP

/-- **The size bound of a shape grows with the order** (at the lengths of the proof of
Theorem 44.4). -/
theorem pairNormST_oddParamsP_le :
    pairNormST (reqLenP paperLengthsP (a, y)) (oddParamsP paperLengthsP (a, y)) ≤
      pairNormST (reqLenP paperLengthsP (a', y)) (oddParamsP paperLengthsP (a', y)) := by
  have hq := oddTableQ_le y ha
  have hK := oddTableK_le hq
  have hP := oddDimP_le hq
  have hL := oddQLenP_le y ha
  have h1 : (sumInts (oddParamsP paperLengthsP (a, y))).1 ≤ (sumInts (oddParamsP paperLengthsP (a', y))).1 := by
    show 2 * oddTableQ (a, y).1 (a, y).2.1 + oddTableK (oddTableQ (a, y).1 (a, y).2.1) ≤
      2 * oddTableQ (a', y).1 (a', y).2.1 + oddTableK (oddTableQ (a', y).1 (a', y).2.1)
    omega
  have h2 : (sumInts (oddParamsP paperLengthsP (a, y))).2.1 ≤ (sumInts (oddParamsP paperLengthsP (a', y))).2.1 := by
    show oddTableK (oddTableQ (a, y).1 (a, y).2.1) * (oddDimP (oddTableQ (a, y).1 (a, y).2.1) ^ 3 + 1) ≤
      oddTableK (oddTableQ (a', y).1 (a', y).2.1) * (oddDimP (oddTableQ (a', y).1 (a', y).2.1) ^ 3 + 1)
    gcongr
  exact shapeNorm_mono (pairBndT_le h1 h2 hK hL le_rfl (reqLenP_le y ha)) le_rfl le_rfl

end Ints

/-! ### The size bound at the candidates -/

theorem maxUpTo_le_of {f : ℕ → ℕ} {B : ℕ} : ∀ {n : ℕ}, (∀ i ≤ n, f i ≤ B) → maxUpTo f n ≤ B
  | 0, h => h 0 le_rfl
  | n + 1, h => max_le (maxUpTo_le_of fun i hi => h i (by omega)) (h (n + 1) le_rfl)

open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Run

/-- **The shape and grading bounds at an order at most the rows are at most those at the rows.** -/
theorem oddSizeCand_le (c : SheetCode) : oddSizeCand paperLengthsP c ≤
    pairNormST (reqLenP paperLengthsP (oddIntsP paperLengthsP c))
      (oddParamsP paperLengthsP (oddIntsP paperLengthsP c)) +
      oddGBP paperLengthsP (oddIntsP paperLengthsP c) :=
  maxUpTo_le_of fun _ hn => Nat.add_le_add (pairNormST_oddParamsP_le (oddIntsP paperLengthsP c).2 hn)
    (oddGBP_oddIntsCand_le paperLengthsP hn)

/-- **The size bound at the candidates is the size bound of the library.** -/
theorem oddCSizeCand_eq_oddCSizeP (c : SheetCode) : oddCSizeCand paperLengthsP c =
    oddCSizeP paperLengthsP (oddIntsP paperLengthsP) (fun c => reqLenP paperLengthsP (oddIntsP paperLengthsP c))
      (fun c => oddGBP paperLengthsP (oddIntsP paperLengthsP c)) c := by
  refine le_antisymm ?_ (oddCSizeP_le_oddCSizeCand paperLengthsP c)
  have := oddSizeCand_le c
  show oddSizeCand paperLengthsP c + primSize c ≤
    pairNormST (reqLenP paperLengthsP (oddIntsP paperLengthsP c))
      (oddParamsP paperLengthsP (oddIntsP paperLengthsP c)) +
      oddGBP paperLengthsP (oddIntsP paperLengthsP c) + primSize c
  omega

end SymPlGH.Paper.CandidateSize

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Run SymPlGH.Decision.Compile SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language
open SymPlGH.Decision.Branch SymPlGH.Decision.Compile.Bal SymPlGH.Assembly SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.OddCol (oddIntsCand oddIntsP oddIntsP_computable oddGBP le_maxUpTo
  oddGBP_oddIntsP_computable reqLenP reqLenP_oddIntsP_computable)

universe u v

/-- **Bounded completeness of the sorted odd branch of the library from the supply at the order of
the candidate** (at the lengths of the proof of Theorem 44.4): a witness built within
`oddIntsCand paperLengthsP w.n c`, `w.n ≤ c.rows`, is within the size bound of the library. -/
theorem oddGSpec_completeB_of_supplyCandP (spec : Compile.Bal.Branch → BoundedSpec)
    (he : spec Compile.Bal.Branch.sortedOdd =
      oddGSpec oddMoreW oddMoreW_computable
        (oddCSizeP paperLengthsP (oddIntsP paperLengthsP) (fun c => reqLenP paperLengthsP (oddIntsP paperLengthsP c))
          fun c => oddGBP paperLengthsP (oddIntsP paperLengthsP c))
        (oddCSizeP_computable paperLengthsP_valid paperLengthsP_memValid (oddIntsP_computable paperLengthsP_valid
          paperLengthsP_memValid) (reqLenP_oddIntsP_computable paperLengthsP_valid paperLengthsP_memValid)
          (oddGBP_oddIntsP_computable paperLengthsP_valid paperLengthsP_memValid)))
    (h : ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ),
      branchOf c = Compile.Bal.Branch.sortedOdd → Denotes c S → S.IsSheet → S.FRT → Described c S L →
        ∃ w ∈ primCands c, primaryCertFull c w = true ∧ w.n ≤ c.rows ∧
          OddSupplyAtP.{u, v} paperLengthsP (oddIntsCand paperLengthsP w.n c)
            (reqLenP paperLengthsP (oddIntsCand paperLengthsP w.n c))
            (oddGBP paperLengthsP (oddIntsCand paperLengthsP w.n c)) c w L) :
    BranchCompleteB spec Compile.Bal.Branch.sortedOdd := by
  refine gSpec_completeB_of spec he primSize
    (fun c => pairNormST (reqLenP paperLengthsP (oddIntsP paperLengthsP c))
      (oddParamsP paperLengthsP (oddIntsP paperLengthsP c)) + oddGBP paperLengthsP (oddIntsP paperLengthsP c))
    (fun _ => le_rfl) ?_
  intro c S L hb hd hS hf hL
  obtain ⟨w, hwc, hw1, hwr, C, _, _, _, _, _, _, d, rows, fin, Od, sums, Q, ι, _, o, _, hs, hsep, K, _, _, _, F, G,
    g, hg, hn, hk, hι, hw, hbr⟩ := h c S L hb hd hS hf hL
  obtain ⟨s, hnorm, hv, hsent⟩ := (oddShape_existsE_sumP paperLengthsP) pairNormST pairBndST pair_shapeDataBEsumT
    (oddIntsCand paperLengthsP w.n c) (reqLenP paperLengthsP (oddIntsCand paperLengthsP w.n c)) d rows fin Od sums Q
    o hs hsep F G hn hk hι hw _ _ _ (tOf c w) L hbr
  simp only [Bool.and_eq_true] at hv
  refine ⟨w, le_primSize hwc, hw1, cycOf_complete c w, s, g, ?_, hv.1.1, hv.1.2, hv.2, hsent⟩
  have hs' : tyNorm Prog.shapeT s ≤ pairNormST (reqLenP paperLengthsP (oddIntsCand paperLengthsP w.n c))
      (oddParamsP paperLengthsP (oddIntsCand paperLengthsP w.n c)) := hnorm
  have hmax : pairNormST (reqLenP paperLengthsP (oddIntsCand paperLengthsP w.n c))
      (oddParamsP paperLengthsP (oddIntsCand paperLengthsP w.n c)) +
      oddGBP paperLengthsP (oddIntsCand paperLengthsP w.n c) ≤ oddSizeCand paperLengthsP c :=
    le_maxUpTo (fun n => pairNormST (reqLenP paperLengthsP (oddIntsCand paperLengthsP n c))
      (oddParamsP paperLengthsP (oddIntsCand paperLengthsP n c)) +
      oddGBP paperLengthsP (oddIntsCand paperLengthsP n c)) hwr
  have := SymPlGH.Paper.CandidateSize.oddSizeCand_le c
  omega

end SymPlGH.Decision.Compile.Bal.Graded

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Decision.Compile.Bal.Graded (oddGSpec oddMoreW oddMoreW_computable oddCSizeP oddCSizeP_computable
  oddGSpec_soundBP oddGSpec_completeB_of_supplyCandP)
open SymPlGH.Decision.Compile.Bal.OddCol (oddIntsP oddIntsP_computable oddGBP oddGBP_oddIntsP_computable reqLenP
  reqLenP_oddIntsP_computable)
open SymPlGH.Decision.Loops.Cut (paperLengthsP paperLengthsP_valid paperLengthsP_memValid)

/-- **Theorem 44.4 at the lengths of its proof, with witnesses at the order of the candidate**: the
specification of the library is sound, and complete with the witness built within the integers at
the order of its candidate. -/
theorem sortedOdd_soundComplete_cand_paperP :
    SymPlGH.Decision.Bounded.BranchSoundBP (fun _ => oddGSpec oddMoreW oddMoreW_computable
        (oddCSizeP paperLengthsP (oddIntsP paperLengthsP) (fun c => reqLenP paperLengthsP (oddIntsP paperLengthsP c))
          fun c => oddGBP paperLengthsP (oddIntsP paperLengthsP c))
        (oddCSizeP_computable paperLengthsP_valid paperLengthsP_memValid (oddIntsP_computable paperLengthsP_valid
            paperLengthsP_memValid)
          (reqLenP_oddIntsP_computable paperLengthsP_valid paperLengthsP_memValid)
          (oddGBP_oddIntsP_computable paperLengthsP_valid paperLengthsP_memValid)))
      .sortedOdd ∧
    SymPlGH.Decision.Bounded.BranchCompleteB (fun _ => oddGSpec oddMoreW oddMoreW_computable
        (oddCSizeP paperLengthsP (oddIntsP paperLengthsP) (fun c => reqLenP paperLengthsP (oddIntsP paperLengthsP c))
          fun c => oddGBP paperLengthsP (oddIntsP paperLengthsP c))
        (oddCSizeP_computable paperLengthsP_valid paperLengthsP_memValid (oddIntsP_computable paperLengthsP_valid
            paperLengthsP_memValid)
          (reqLenP_oddIntsP_computable paperLengthsP_valid paperLengthsP_memValid)
          (oddGBP_oddIntsP_computable paperLengthsP_valid paperLengthsP_memValid)))
      .sortedOdd :=
  ⟨oddGSpec_soundBP _ _ _ rfl, oddGSpec_completeB_of_supplyCandP _ rfl
    fun c S L hb hd hS hf hL => (sortedOdd_supplyCand paperLengthsP_valid paperLengthsP_memValid) c S L hb hd hS hf hL⟩

end SymPlGH.Evaluation.Odd.Record

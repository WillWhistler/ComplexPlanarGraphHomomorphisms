module

public import SymPlGH.Paper.Section15StepsNumberingsRulesAbstract
public import SymPlGH.Paper.Section15Lemma1572AdjoinedProjectionRealisable
public import SymPlGH.Paper.Section15Lemma1572AdjoinedProjectionBundle

/-!
# Lemma 15.72(iii): the restriction projection at the adjoined host

At the adjoined host of Lemma 15.72(iii), the projection `P″ = J Jᴴ = i P iᴴ` presents the regular projection
`P = ι ιᴴ` of the frame word of the joint family of the bundles. The regular projection is the product over the pairs
of slots of one sort of the complements of their equality tests (Lemma 13.19), so it is the signed sum over the sets
`S` of such pairs of the products `T_S` of their tests. Each `T_S` is a code diagram built from the products of the
codes and their adjoints, an idempotent, and central for the full slotwise product; presented over the adjoined
frame, `i T_S iᴴ` is a realisable idempotent commuting with the two actions. So the padding of every `i T_S iᴴ`
commutes with the passages of the objects of grade zero (the projection rule), and so does the padding of `P″`, their
signed sum.

* `testsDiag`, `read_testsDiag`, `diagMem_testsDiag`: the product of the equality tests of a list of pairs of slots,
  its reading (the indicator of the points equal at the pairs) and its membership;
* `injProj_eq_sum_testsDiag`: **the regular projection is the signed sum of the products of the tests**;
* `fullMul_mul_testsDiag_kronecker_one`, `fullMul_mul_one_kronecker_testsDiag`: the products of the tests are central
  for the full product;
* `adjoinedRestriction`: `P″ = J Jᴴ` at the adjoined host;
* `adjoinedRestriction_acts_comm`: `P″` commutes with the two actions;
* `adjoinedRestriction_pass_comm_range`, `adjoinedRestriction_pass_comm`: **the padding of `P″` commutes with the
  passage of every object of grade zero**, in particular at every renumbering of a place.

Paper: Lemma 15.72(iii); Lemma 15.60; Lemmas 13.19, 15.17, 15.43 (L4).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Odd.Codes.FrameChain SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Fine CategoryTheory
open SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The products of the equality tests -/

section Tests

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- **The product of the equality tests of a list of pairs of slots of a word.** -/
def testsDiag (w : List σ) : List (Fin w.length × Fin w.length) → ((⟨w⟩ : F.Diag) ⟶ ⟨w⟩)
  | [] => 𝟙 _
  | pr :: l => F.eqAt w pr.1 pr.2 ≫ testsDiag w l

variable {F} (C : F.Coords)

/-- **The equality test of two slots, the first before the second, reads as the indicator of the points equal at
them.** -/
theorem read_eqAt_lt : ∀ (w : List σ) (p p' : Fin w.length), p < p' →
    C.read w w (F.eqAt w p p') = dInd fun u => entry C.X w u p = entry C.X w u p'
  | [], p, _, _ => p.elim0
  | c :: w, ⟨0, _⟩, ⟨0, _⟩, h => absurd h (lt_irrefl _)
  | c :: w, ⟨0, _⟩, ⟨j + 1, hj⟩, _ => by
      show C.read _ _ (F.slotTest c w ⟨j, Nat.lt_of_succ_lt_succ hj⟩) = _
      rw [C.read_slotTest]
      exact FrobCodeFamily.dInd_congr fun u => Iff.rfl
  | c :: w, ⟨i + 1, _⟩, ⟨0, _⟩, h => absurd h (by simp [Fin.lt_def])
  | c :: w, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, h => by
      show C.read _ _ (F.onRest c (F.eqAt w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩)) = _
      rw [C.read_onRest, read_eqAt_lt w _ _ (by simp only [Fin.lt_def] at h ⊢; omega),
        FrobCodeFamily.wordKron_one_dInd]
      exact FrobCodeFamily.dInd_congr fun u => Iff.rfl

/-- **The product of the tests reads as the indicator of the points equal at all the pairs.** -/
theorem read_testsDiag (w : List σ) : ∀ l : List (Fin w.length × Fin w.length), (∀ pr ∈ l, pr.1 < pr.2) →
    C.read w w (testsDiag F w l) = dInd fun u => ∀ pr ∈ l, entry C.X w u pr.1 = entry C.X w u pr.2
  | [], _ => by
      rw [testsDiag, C.read_id, ← FrobCodeFamily.dInd_true]
      exact FrobCodeFamily.dInd_congr fun u => by simp
  | pr :: l, h => by
      rw [testsDiag, C.read_comp, read_testsDiag w l (fun p hp => h p (List.mem_cons_of_mem _ hp)),
        read_eqAt_lt C w _ _ (h pr List.mem_cons_self), FrobCodeFamily.dInd_mul_dInd]
      exact FrobCodeFamily.dInd_congr fun u => by simp [and_comm]

/-- The products of the tests are idempotent. -/
theorem testsDiag_idem (w : List σ) (l : List (Fin w.length × Fin w.length)) (h : ∀ pr ∈ l, pr.1 < pr.2) :
    testsDiag F w l ≫ testsDiag F w l = testsDiag F w l := by
  obtain ⟨C⟩ := F.nonempty_coords
  refine C.read_injective _ _ ?_
  rw [C.read_comp, read_testsDiag C w l h, FrobCodeFamily.dInd_mul_dInd]
  exact FrobCodeFamily.dInd_congr fun u => and_self_iff

/-- The products of the tests are self-adjoint. -/
theorem testsDiag_adjoint (w : List σ) (l : List (Fin w.length × Fin w.length)) (h : ∀ pr ∈ l, pr.1 < pr.2) :
    (FrobCodeFamily.Diag.monoidalDagger F).adjoint (testsDiag F w l) = testsDiag F w l := by
  obtain ⟨C⟩ := F.nonempty_coords
  refine C.read_injective _ _ ?_
  rw [C.read_adjoint, read_testsDiag C w l h, FrobCodeFamily.dInd_conjTranspose]

/-- The products of the tests commute with the regular projection. -/
theorem testsDiag_injProj (w : List σ) (l : List (Fin w.length × Fin w.length)) (h : ∀ pr ∈ l, pr.1 < pr.2) :
    testsDiag F w l ≫ F.injProj w = F.injProj w ≫ testsDiag F w l := by
  obtain ⟨C⟩ := F.nonempty_coords
  refine C.read_injective _ _ ?_
  rw [C.read_comp, C.read_comp, read_testsDiag C w l h, FrobCodeFamily.Coords.read_injProj,
    FrobCodeFamily.dInd_mul_dInd, FrobCodeFamily.dInd_mul_dInd]
  exact FrobCodeFamily.dInd_congr fun u => and_comm

/-- **The products of the tests are central for the slotwise product, on the first factor.** -/
theorem idRight_testsDiag_wordMul (w : List σ) (l : List (Fin w.length × Fin w.length)) (h : ∀ pr ∈ l, pr.1 < pr.2) :
    F.idRight (testsDiag F w l) w ≫ F.wordMul w = F.wordMul w ≫ testsDiag F w l := by
  obtain ⟨C⟩ := F.nonempty_coords
  refine C.read_injective _ _ ?_
  rw [C.read_comp, C.read_comp, C.read_idRight, read_testsDiag C w l h, C.read_wordMul, wordKron,
    submatrix_mul_equiv, copyProduct_mul_dInd_kronecker_one]
  rfl

/-- **The products of the tests are central for the slotwise product, on the second factor.** -/
theorem idLeft_testsDiag_wordMul (w : List σ) (l : List (Fin w.length × Fin w.length)) (h : ∀ pr ∈ l, pr.1 < pr.2) :
    F.idLeft w (testsDiag F w l) ≫ F.wordMul w = F.wordMul w ≫ testsDiag F w l := by
  obtain ⟨C⟩ := F.nonempty_coords
  refine C.read_injective _ _ ?_
  rw [C.read_comp, C.read_comp, C.read_idLeft, read_testsDiag C w l h, C.read_wordMul, wordKron,
    submatrix_mul_equiv, copyProduct_mul_one_kronecker_dInd]
  rfl

/-- **The pairs of slots of one sort**, the first before the second. -/
def samePairs (w : List σ) : Finset (Fin w.length × Fin w.length) :=
  Finset.univ.filter fun pr => pr.1 < pr.2 ∧ w.get pr.1 = w.get pr.2

theorem mem_samePairs_toList {w : List σ} {S : Finset (Fin w.length × Fin w.length)}
    (hS : S ∈ (samePairs w).powerset) : ∀ pr ∈ S.toList, pr.1 < pr.2 ∧ w.get pr.1 = w.get pr.2 := by
  intro pr hpr
  have h := Finset.mem_powerset.mp hS (Finset.mem_toList.mp hpr)
  exact (Finset.mem_filter.mp h).2

/-- A point is regular exactly when its entries differ at every pair of slots of one sort. -/
theorem regular_iff_samePairs (w : List σ) (u : wordOf C.X w) :
    Regular C.X w u ↔ ∀ pr ∈ samePairs w, ¬ entry C.X w u pr.1 = entry C.X w u pr.2 := by
  constructor
  · intro h pr hpr e
    exact (ne_of_lt (Finset.mem_filter.mp hpr).2.1) (h e)
  · intro h p p' e
    by_contra hne
    have hs : ∀ a b : Fin w.length, entry C.X w u a = entry C.X w u b → w.get a = w.get b := fun a b hab => by
      rw [← entry_fst C.X w u a, ← entry_fst C.X w u b, hab]
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact h (p, p') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hs _ _ e⟩) e
    · exact h (p', p) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hs _ _ e.symm⟩) e.symm

/-- The indicator of a conjunction over a finite set of pairs is the product of the indicators. -/
theorem inclusion_exclusion {ι : Type} [DecidableEq ι] (P : Finset ι) (e : ι → Prop) [DecidablePred e] :
    (if ∀ i ∈ P, ¬ e i then (1 : ℂ) else 0) =
      ∑ S ∈ P.powerset, (-1 : ℂ) ^ S.card * (if ∀ i ∈ S, e i then (1 : ℂ) else 0) := by
  have h1 : (if ∀ i ∈ P, ¬ e i then (1 : ℂ) else 0) = ∏ i ∈ P, ((-(if e i then (1 : ℂ) else 0)) + 1) := by
    rw [← Finset.prod_boole]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : e i <;> simp [hi]
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg, Finset.prod_boole]

/-- **The regular projection is the signed sum of the products of the tests** (Lemma 13.19): the product over the
pairs of slots of one sort of the complements of their tests. -/
theorem injProj_eq_sum_testsDiag (w : List σ) :
    F.injProj w = ∑ S ∈ (samePairs w).powerset, ((-1 : ℂ) ^ S.card) • testsDiag F w S.toList := by
  obtain ⟨C⟩ := F.nonempty_coords
  refine C.read_injective _ _ ?_
  rw [FrobCodeFamily.Coords.read_injProj, map_sum]
  have e : ∀ S ∈ (samePairs w).powerset, C.read w w (((-1 : ℂ) ^ S.card) • testsDiag F w S.toList) =
      ((-1 : ℂ) ^ S.card) • dInd fun u => ∀ pr ∈ S, entry C.X w u pr.1 = entry C.X w u pr.2 := by
    intro S hS
    rw [map_smul, read_testsDiag C w S.toList (fun pr hpr => (mem_samePairs_toList hS pr hpr).1)]
    congr 1
    exact FrobCodeFamily.dInd_congr fun u => by simp only [Finset.mem_toList]
  rw [Finset.sum_congr rfl e]
  ext u v
  rw [Matrix.sum_apply]
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
    refine (if_congr (regular_iff_samePairs C w u) rfl rfl).trans ?_
    convert inclusion_exclusion (samePairs w) (fun pr => entry C.X w u pr.1 = entry C.X w u pr.2)
  · simp [diagonal_apply_ne _ huv]

end Tests

/-! ### The products of the tests on the full product of a frame -/

section Full

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}

/-- **The products of the tests are central for the slotwise product on the pairs of points, on the first factor.** -/
theorem wordPairMul_mul_testsDiag_kronecker_one (w : List σ) (l : List (Fin w.length × Fin w.length))
    (hl : ∀ pr ∈ l, pr.1 < pr.2) :
    wordPairMul (mat (F.wordMul w)) * (mat (testsDiag F w l) ⊗ₖ (1 : Matrix (F.word w) (F.word w) ℂ)) =
      mat (testsDiag F w l) * wordPairMul (mat (F.wordMul w)) := by
  have d : mat (F.wordMul w) * wordKron (mat (testsDiag F w l)) (F.wordProj w) =
      mat (testsDiag F w l) * mat (F.wordMul w) :=
    congrArg mat (idRight_testsDiag_wordMul w l hl)
  have a : mat (F.wordMul w) * wordKron (mat (testsDiag F w l)) (1 : Matrix (F.word w) (F.word w) ℂ) =
      mat (F.wordMul w) * wordKron (mat (testsDiag F w l)) (F.wordProj w) := by
    conv_lhs => rw [← F.mul_wordProj (mat_isDiagram (F.wordMul w)), F.wordProj_append, Matrix.mul_assoc,
      wordKron_mul, F.wordProj_mul (mat_isDiagram (testsDiag F w l)), Matrix.mul_one]
  rw [SymPlGH.Evaluation.Odd.Codes.wordPairMul_mul_kronecker, a, d]
  rfl

/-- **The products of the tests are central for the slotwise product on the pairs of points, on the second factor.** -/
theorem wordPairMul_mul_one_kronecker_testsDiag (w : List σ) (l : List (Fin w.length × Fin w.length))
    (hl : ∀ pr ∈ l, pr.1 < pr.2) :
    wordPairMul (mat (F.wordMul w)) * ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ mat (testsDiag F w l)) =
      mat (testsDiag F w l) * wordPairMul (mat (F.wordMul w)) := by
  have d : mat (F.wordMul w) * wordKron (F.wordProj w) (mat (testsDiag F w l)) =
      mat (testsDiag F w l) * mat (F.wordMul w) :=
    congrArg mat (idLeft_testsDiag_wordMul w l hl)
  have a : mat (F.wordMul w) * wordKron (1 : Matrix (F.word w) (F.word w) ℂ) (mat (testsDiag F w l)) =
      mat (F.wordMul w) * wordKron (F.wordProj w) (mat (testsDiag F w l)) := by
    conv_lhs => rw [← F.mul_wordProj (mat_isDiagram (F.wordMul w)), F.wordProj_append, Matrix.mul_assoc,
      wordKron_mul, Matrix.mul_one, F.wordProj_mul (mat_isDiagram (testsDiag F w l))]
  rw [SymPlGH.Evaluation.Odd.Codes.wordPairMul_mul_kronecker, a, d]
  rfl

variable (C : F.Coords) (l : List (Fin C.frameWord.length × Fin C.frameWord.length))

/-- **The product of the tests of a list of pairs of slots of the frame word**, on the coordinates of the frame. -/
abbrev testsMat : Matrix C.frameCode.H C.frameCode.H ℂ := mat (testsDiag F C.frameWord l)

/-- **The regular projection of the frame word**, on the coordinates of the frame. -/
abbrev frameRegMat : Matrix C.frameCode.H C.frameCode.H ℂ := mat (F.injProj C.frameWord)

variable (hl : ∀ pr ∈ l, pr.1 < pr.2)

include hl

/-- The products of the tests commute with the left multiplications of the full product. -/
theorem leftMulM_testsMat_comm (x : C.frameCode.H → ℂ) :
    leftMulM C.fullMul x * testsMat C l = testsMat C l * leftMulM C.fullMul x := by
  have h : C.fullMul * ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ testsMat C l) = testsMat C l * C.fullMul :=
    wordPairMul_mul_one_kronecker_testsDiag C.frameWord l hl
  rw [leftMulM_mul_eq, mul_leftMulM_eq, h]

/-- The products of the tests commute with the right multiplications of the full product. -/
theorem rightMulM_testsMat_comm (y : C.frameCode.H → ℂ) :
    rightMulM C.fullMul y * testsMat C l = testsMat C l * rightMulM C.fullMul y := by
  have h : C.fullMul * (testsMat C l ⊗ₖ (1 : Matrix C.frameCode.H C.frameCode.H ℂ)) = testsMat C l * C.fullMul :=
    wordPairMul_mul_testsDiag_kronecker_one C.frameWord l hl
  rw [rightMulM_mul_eq, mul_rightMulM_eq, h]

/-- The products of the tests are idempotent. -/
theorem testsMat_idem : testsMat C l * testsMat C l = testsMat C l := by
  have h := congrArg mat (testsDiag_idem (F := F) C.frameWord l hl)
  rwa [mat_comp] at h

/-- The products of the tests are self-adjoint. -/
theorem testsMat_herm : (testsMat C l)ᴴ = testsMat C l :=
  congrArg Subtype.val (testsDiag_adjoint (F := F) C.frameWord l hl)

/-- The products of the tests commute with the regular projection of the frame. -/
theorem testsMat_frameProj :
    testsMat C l * frameRegMat C = frameRegMat C * testsMat C l := by
  have h := congrArg mat (testsDiag_injProj (F := F) C.frameWord l hl)
  rw [mat_comp, mat_comp] at h
  exact h.symm

end Full

section FullSum

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (C : F.Coords)

/-- **The regular projection of the frame word is the signed sum of the products of the tests.** -/
theorem frameRegMat_eq_sum :
    frameRegMat C = ∑ S ∈ (samePairs C.frameWord).powerset, ((-1 : ℂ) ^ S.card) • testsMat C S.toList := by
  have h := congrArg (fun f : (⟨C.frameWord⟩ : F.Diag) ⟶ ⟨C.frameWord⟩ =>
    (F.diagrams C.frameWord C.frameWord).subtype f) (injProj_eq_sum_testsDiag (F := F) C.frameWord)
  simp only [map_sum, map_smul] at h
  exact h

end FullSum

/-! ### The products of the tests are members -/

section Members

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {τ : Type} [Fintype τ] [DecidableEq τ] {F : FrobCodeFamily τ} {V W : ℕ → F.Carrier (Fin q)}
  (Cr : CodeRanges D period F V W) (ew : CodeRanges.EmptyWire D period)
  (adj : (FramedCyclicPresentation.localPalette D period).AdjointClosed)

include ew adj

/-- **The test of the first letter with a later letter of the same sort is a member.** -/
theorem diagMem_slotTest_same (c : τ) : ∀ (w : List τ) (j : Fin w.length), w.get j = c →
    Cr.DiagMem (F.slotTest c w j)
  | [], j, _ => j.elim0
  | d :: w, ⟨0, _⟩, h => by
      have hd : d = c := h
      subst hd
      show Cr.DiagMem (F.onFirstTwo w (F.eqTest d d))
      refine Cr.diagMem_onFirstTwo ew w ?_
      unfold FrobCodeFamily.eqTest
      rw [dif_pos rfl]
      exact (Cr.diagMem_mul d).comp ((Cr.diagMem_mul d).adjoint adj)
  | d :: w, ⟨j + 1, hj⟩, h => by
      show Cr.DiagMem (F.onFirstTwo w (F.sym c d) ≫ F.onRest d (F.slotTest c w ⟨j, Nat.lt_of_succ_lt_succ hj⟩) ≫
        F.onFirstTwo w (F.sym d c))
      exact (Cr.diagMem_onFirstTwo ew w (Cr.diagMem_sym c d)).comp
        ((Cr.diagMem_onRest ew d (diagMem_slotTest_same c w ⟨j, Nat.lt_of_succ_lt_succ hj⟩ h)).comp
          (Cr.diagMem_onFirstTwo ew w (Cr.diagMem_sym d c)))

/-- **The test of two slots of one sort, the first before the second, is a member.** -/
theorem diagMem_eqAt_same : ∀ (w : List τ) (p p' : Fin w.length), p < p' → w.get p = w.get p' →
    Cr.DiagMem (F.eqAt w p p')
  | [], p, _, _, _ => p.elim0
  | c :: w, ⟨0, _⟩, ⟨0, _⟩, h, _ => absurd h (lt_irrefl _)
  | c :: w, ⟨0, _⟩, ⟨j + 1, hj⟩, _, hs => by
      show Cr.DiagMem (F.slotTest c w ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
      exact diagMem_slotTest_same Cr ew adj c w _ hs.symm
  | c :: w, ⟨i + 1, _⟩, ⟨0, _⟩, h, _ => absurd h (by simp [Fin.lt_def])
  | c :: w, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, h, hs => by
      show Cr.DiagMem (F.onRest c (F.eqAt w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩))
      exact Cr.diagMem_onRest ew c (diagMem_eqAt_same w _ _ (by simp only [Fin.lt_def] at h ⊢; omega) hs)

/-- **The products of the tests of pairs of slots of one sort are members.** -/
theorem diagMem_testsDiag (w : List τ) : ∀ l : List (Fin w.length × Fin w.length),
    (∀ pr ∈ l, pr.1 < pr.2 ∧ w.get pr.1 = w.get pr.2) → Cr.DiagMem (testsDiag F w l)
  | [], _ => Cr.diagMem_id ew _
  | pr :: l, h => (diagMem_eqAt_same Cr ew adj w pr.1 pr.2 (h pr List.mem_cons_self).1
      (h pr List.mem_cons_self).2).comp (diagMem_testsDiag w l fun p hp => h p (List.mem_cons_of_mem _ hp))

/-- **The products of the tests of pairs of slots of one sort are realisable on the full lists.** -/
theorem testsDiag_fullListRealisable (w : List τ) (l : List (Fin w.length × Fin w.length))
    (h : ∀ pr ∈ l, pr.1 < pr.2 ∧ w.get pr.1 = w.get pr.2) : FullListRealisable Cr w (mat (testsDiag F w l)) :=
  ⟨1, one_ne_zero, by rw [one_smul]; exact (diagMem_testsDiag Cr ew adj w l h).mem_wordChart⟩

end Members

/-! ### The products of the tests are full-power representatives -/

section Rep

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) (l : List (Fin C.frameWord.length × Fin C.frameWord.length))
  (hl : ∀ pr ∈ l, pr.1 < pr.2)

include hl in
/-- **The product of the tests beside the unit is a full-power representative** of its restriction: an idempotent
commuting with the left multiplications, with the right multiplications through the unit carrier and with the regular
projection. -/
theorem fullPowerRep_testsMat :
    Record.FullPowerRep C.fullMul (C.framePass (FrobCodeFamily.Carrier.unitC F)) R.ι
      ((R.ιᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ)) * (testsMat C l ⊗ₖ (1 : Matrix Unit Unit ℂ)) * (R.ι ⊗ₖ (1 : Matrix Unit Unit ℂ)))
      (testsMat C l ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  have hP : R.ι * R.ιᴴ = frameRegMat C := R.range
  refine ⟨?_, fun x => ?_, fun y => ?_, ?_, rfl⟩
  · rw [← mul_kronecker_mul, testsMat_idem C l hl, Matrix.mul_one]
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, leftMulM_testsMat_comm C l hl x]
  · rw [framePass_unitC_eq]
    erw [unitBesidePass_conj]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, rightMulM_testsMat_comm C l hl y]
  · rw [hP, ← mul_kronecker_mul, ← mul_kronecker_mul, testsMat_frameProj C l hl]

end Rep

/-! ### The actions on the lift of a product of the tests -/

section LiftActions

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ) {k' : ℕ} (R'' : C.FrameResolution k')

/-- The lift beside a wire of a map of the frame code beside the unit is the presented map beside the wire. -/
theorem adjoinedLift_beside {Y : Type} [Fintype Y] [DecidableEq Y] (Fm : Matrix C.frameCode.H C.frameCode.H ℂ) :
    adjoinedLift F G M C O Pcar emb lw eI (Fm ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (presentFrame F G M C O Pcar emb lw eI * Fm * (presentFrame F G M C O Pcar emb lw eI)ᴴ) ⊗ₖ
        (1 : Matrix Y Y ℂ) := by
  unfold adjoinedLift
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.mul_one]

variable (l : List (Fin C.frameWord.length × Fin C.frameWord.length)) (hl : ∀ pr ∈ l, pr.1 < pr.2)

include hl R''

/-- **`i T iᴴ` commutes with every left multiplication of the adjoined frame beside the cell word**, `T` a product of
tests, when the relative units relate the pairs at every new code. -/
theorem presentTests_comm_leftMulM (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (hRL : RelLeftOn F G emb lw eI rel fun _ => True) (hRC : RelCross F G Pcar emb lw eI rel)
    (hRM : RelMix F G M rel) (y : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ) :
    (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) y ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        (presentFrame F G M C O Pcar emb lw eI * testsMat C l * (presentFrame F G M C O Pcar emb lw eI)ᴴ) =
      (presentFrame F G M C O Pcar emb lw eI * testsMat C l * (presentFrame F G M C O Pcar emb lw eI)ᴴ) *
        (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) y ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) := by
  obtain ⟨v, rfl⟩ := exists_adjoinedTailConst_zero F O _ y
  have h := adjoinedLift_comm_adjoinedTailConst F G M C O Pcar emb lw eI rel R'' hemb
    (fullPowerRep_testsMat R'' l hl) hRL hRC hRM (Nat.add_zero _).symm (fun _ _ => trivial) v
  rw [adjoinedLift_beside, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul] at h
  exact kron_unit_cancel h

/-- **`i T iᴴ` commutes with every right action of the adjoined frame through the cell word**, `T` a product of
tests, when the relative units relate the pairs at every new code from the right. -/
theorem presentTests_comm_rightThrough (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (hm : RelMixOpened F G M Pcar emb lw eI)
    (hPR : PairRightCarriedOn F G M C O Pcar lw emb eI rel fun _ => True)
    (y : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ) :
    ((presentFrame F G M C O Pcar emb lw eI * testsMat C l * (presentFrame F G M C O Pcar emb lw eI)ᴴ) ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (.empty : Word L)) (Fine.wordTy Yl (.empty : Word L)) ℂ)).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm * rightThrough F G M C O Pcar lw (.empty : Word L) y =
      rightThrough F G M C O Pcar lw (.empty : Word L) y *
        ((presentFrame F G M C O Pcar emb lw eI * testsMat C l * (presentFrame F G M C O Pcar emb lw eI)ᴴ) ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl (.empty : Word L)) (Fine.wordTy Yl (.empty : Word L)) ℂ)).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
  obtain ⟨v, rfl⟩ := exists_adjoinedTailConst_zero F O _ y
  have h := adjoinedLift_comm_rightThrough_bundle F G M C O Pcar lw (.empty : Word L) emb eI
    (testsMat C l ⊗ₖ (1 : Matrix (Fine.wordTy Yl (.empty : Word L)) (Fine.wordTy Yl (.empty : Word L)) ℂ)) rel hemb
    hm hPR (R'' := R'') (fullPowerRep_testsMat R'' l hl)
    (relPassYOld_unitC F G M Pcar) (relPassY_unitC F G M Pcar rel) (Nat.add_zero _).symm (fun _ _ => trivial)
    (CodeFamily.Carrier.unitC F) (pairsZeroEquiv F) (unitC_pass_pairs_zero F) v
  rwa [adjoinedLift_beside] at h

end LiftActions

/-! ### The lifts to the adjoined host of the joint family of the bundles -/

/-- A sandwich of a combination, read along an equivalence, is the combination of the sandwiches. -/
theorem sandwich_sum {α X Y X' : Type} [Fintype Y] (s : Finset α) (c : α → ℂ) (A : Matrix X Y ℂ)
    (Z : α → Matrix Y Y ℂ) (e : X' ≃ X) :
    (A * (∑ a ∈ s, c a • Z a) * Aᴴ).submatrix e e = ∑ a ∈ s, c a • (A * Z a * Aᴴ).submatrix e e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    ext x y
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

section Bundles

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)
  {k : ℕ} {Cs : (jointFamily lxfer W).Coords} (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M))

/-- **The presentation `i` of the frame word of the joint family of the bundles over the adjoined frame.** -/
abbrev bundlePresent (Cs : (jointFamily lxfer W).Coords) (O : OuterOpening (shoreFamily M)) :=
  presentFrame (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O (bundleLetterCarrier M)
    (bundleEmb M xfer roots conj keep positive d lxfer W) (bundleCellWord M xfer roots conj keep positive d W)
    (bundleCellEquiv M xfer roots conj keep positive d W)

/-- **The lift `i F iᴴ` of a map of the full lists** to the adjoined host, read on the string of legs of the new
points. -/
def restrLift (Fm : Matrix Cs.frameCode.H Cs.frameCode.H ℂ) :
    Matrix ((shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) ×
      strType q (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs))
      ((shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) ×
      strType q (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs)) ℂ :=
  (bundlePresent M xfer roots conj keep positive d lxfer W Cs O * Fm *
      (bundlePresent M xfer roots conj keep positive d lxfer W Cs O)ᴴ).submatrix
    ((Equiv.refl _).prodCongr (adjoinedLegsEquiv M xfer roots conj keep positive d lxfer W Cs).symm)
    ((Equiv.refl _).prodCongr (adjoinedLegsEquiv M xfer roots conj keep positive d lxfer W Cs).symm)

/-- The lift is linear. -/
theorem restrLift_sum {α : Type} (s : Finset α) (c : α → ℂ) (X : α → Matrix Cs.frameCode.H Cs.frameCode.H ℂ) :
    restrLift M xfer roots conj keep positive d lxfer W O (∑ a ∈ s, c a • X a) =
      ∑ a ∈ s, c a • restrLift M xfer roots conj keep positive d lxfer W O (X a) := by
  unfold restrLift
  exact sandwich_sum _ _ _ _ _

/-- **The restriction projection `P″ = J Jᴴ`** at the adjoined host: `i P iᴴ`, `P = ι ιᴴ` the regular projection of
the frame word, read on the string of legs of the new points. -/
def adjoinedRestriction :
    Matrix ((shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) ×
      strType q (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs))
      ((shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) ×
      strType q (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs)) ℂ :=
  adjoinedJ M xfer roots conj keep positive d lxfer W R O * (adjoinedJ M xfer roots conj keep positive d lxfer W R O)ᴴ

/-- **`P″ = i P iᴴ`**: the restriction projection is the lift of the regular projection of the frame word. -/
theorem adjoinedRestriction_eq :
    adjoinedRestriction M xfer roots conj keep positive d lxfer W R O =
      restrLift M xfer roots conj keep positive d lxfer W O (frameRegMat Cs) := by
  have hJ : presentJ (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O (bundleLetterCarrier M)
        (bundleEmb M xfer roots conj keep positive d lxfer W) (bundleCellWord M xfer roots conj keep positive d W)
        (bundleCellEquiv M xfer roots conj keep positive d W) R *
      (presentJ (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O (bundleLetterCarrier M)
        (bundleEmb M xfer roots conj keep positive d lxfer W) (bundleCellWord M xfer roots conj keep positive d W)
        (bundleCellEquiv M xfer roots conj keep positive d W) R)ᴴ =
      bundlePresent M xfer roots conj keep positive d lxfer W Cs O * frameRegMat Cs *
        (bundlePresent M xfer roots conj keep positive d lxfer W Cs O)ᴴ := by
    have hr : R.ι * R.ιᴴ = frameRegMat Cs := R.range
    unfold presentJ
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Jw _ _ _ _ R), Jw, hr]
    simp only [Matrix.mul_assoc]
  unfold adjoinedRestriction restrLift adjoinedJ
  rw [← hJ]
  ext x y
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply, Prod.map, id,
    Equiv.prodCongr_apply, Equiv.refl_apply]

variable (l : List (Fin Cs.frameWord.length × Fin Cs.frameWord.length)) (htl : ∀ pr ∈ l, pr.1 < pr.2)

include htl R

/-- **The presented product of the tests is idempotent**: `(i T iᴴ)² = i T W T iᴴ = i T iᴴ`. -/
theorem present_tests_idem :
    bundlePresent M xfer roots conj keep positive d lxfer W Cs O * testsMat Cs l *
        (bundlePresent M xfer roots conj keep positive d lxfer W Cs O)ᴴ *
        (bundlePresent M xfer roots conj keep positive d lxfer W Cs O * testsMat Cs l *
          (bundlePresent M xfer roots conj keep positive d lxfer W Cs O)ᴴ) =
      bundlePresent M xfer roots conj keep positive d lxfer W Cs O * testsMat Cs l *
        (bundlePresent M xfer roots conj keep positive d lxfer W Cs O)ᴴ := by
  have hiso := adjoinedPresent_iso (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O
    (bundleLetterCarrier M) (bundleEmb M xfer roots conj keep positive d lxfer W)
    (bundleCellWord M xfer roots conj keep positive d W) (bundleCellEquiv M xfer roots conj keep positive d W)
    (bundleEmb_iso M xfer roots conj keep positive d lxfer W)
  have hT : mat (testsDiag ((shoreFamily M).toFrob.sum (bundleFamily lxfer W) (bundleMixed lxfer W)) Cs.frameWord l) *
        ((shoreFamily M).toFrob.sum (bundleFamily lxfer W) (bundleMixed lxfer W)).wordProj Cs.frameWord =
      mat (testsDiag ((shoreFamily M).toFrob.sum (bundleFamily lxfer W) (bundleMixed lxfer W)) Cs.frameWord l) :=
    ((shoreFamily M).toFrob.sum (bundleFamily lxfer W) (bundleMixed lxfer W)).mul_wordProj (mat_isDiagram _)
  have hT' : testsMat Cs l * (bundlePresent M xfer roots conj keep positive d lxfer W Cs O)ᴴ *
      bundlePresent M xfer roots conj keep positive d lxfer W Cs O = testsMat Cs l := by
    rw [Matrix.mul_assoc, hiso]
    exact hT
  calc bundlePresent M xfer roots conj keep positive d lxfer W Cs O * testsMat Cs l *
        (bundlePresent M xfer roots conj keep positive d lxfer W Cs O)ᴴ *
        (bundlePresent M xfer roots conj keep positive d lxfer W Cs O * testsMat Cs l *
          (bundlePresent M xfer roots conj keep positive d lxfer W Cs O)ᴴ)
      = bundlePresent M xfer roots conj keep positive d lxfer W Cs O * (testsMat Cs l *
          (bundlePresent M xfer roots conj keep positive d lxfer W Cs O)ᴴ *
            bundlePresent M xfer roots conj keep positive d lxfer W Cs O) * testsMat Cs l *
          (bundlePresent M xfer roots conj keep positive d lxfer W Cs O)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hT', Matrix.mul_assoc _ (testsMat Cs l) (testsMat Cs l), testsMat_idem Cs l htl]

/-- **The lift of a product of the tests is idempotent.** -/
theorem restrLift_tests_idem :
    restrLift M xfer roots conj keep positive d lxfer W O (testsMat Cs l) *
        restrLift M xfer roots conj keep positive d lxfer W O (testsMat Cs l) =
      restrLift M xfer roots conj keep positive d lxfer W O (testsMat Cs l) := by
  unfold restrLift
  rw [submatrix_mul_equiv, present_tests_idem M xfer roots conj keep positive d lxfer W R O l htl]

/-- **The lift of a product of the tests commutes with the two actions of the list algebra of the adjoined frame.** -/
theorem restrLift_tests_actsCommute :
    ActsCommute M (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O)
      (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs) (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs)
      (restrLift M xfer roots conj keep positive d lxfer W O (testsMat Cs l)) := by
  intro η
  constructor
  · have hP := presentTests_comm_leftMulM (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O
      (bundleLetterCarrier M) (bundleEmb M xfer roots conj keep positive d lxfer W)
      (bundleCellWord M xfer roots conj keep positive d W) (bundleCellEquiv M xfer roots conj keep positive d W)
      (bundleRel M xfer roots conj keep positive d lxfer W) R l htl
      (bundleEmb_iso M xfer roots conj keep positive d lxfer W)
      (bundleRel_relLeftOn M xfer roots conj keep positive d lxfer W _)
      (bundleRel_relCross M xfer roots conj keep positive d lxfer W)
      (bundleRel_relMix M xfer roots conj keep positive d lxfer W) η
    have hL : adjLeft (shoreFamily M) (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) η =
        (leftMulM ((shoreFamily M).frameMul (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O)) η ⊗ₖ
          (1 : Matrix (Fine.wordTy (fun _ : Bool => Fin q) (newCellWord (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs (bundleCellWord M xfer roots conj keep positive d W)))
            (Fine.wordTy (fun _ : Bool => Fin q) (newCellWord (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs (bundleCellWord M xfer roots conj keep positive d W))) ℂ)).submatrix
          ((Equiv.refl _).prodCongr (adjoinedLegsEquiv M xfer roots conj keep positive d lxfer W Cs).symm)
          ((Equiv.refl _).prodCongr (adjoinedLegsEquiv M xfer roots conj keep positive d lxfer W Cs).symm) := by
      ext ⟨a, x⟩ ⟨b, x'⟩
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
    unfold restrLift
    rw [hL, submatrix_mul_equiv, submatrix_mul_equiv, hP]
  · have hR := presentTests_comm_rightThrough (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O
      (bundleLetterCarrier M) (bundleEmb M xfer roots conj keep positive d lxfer W)
      (bundleCellWord M xfer roots conj keep positive d W) (bundleCellEquiv M xfer roots conj keep positive d W)
      (bundleRel M xfer roots conj keep positive d lxfer W) R l htl
      (bundleEmb_iso M xfer roots conj keep positive d lxfer W)
      (bundleRel_relMixOpened M xfer roots conj keep positive d lxfer W)
      (bundleRel_pairRightCarriedOn M xfer roots conj keep positive d lxfer W Cs O _) η
    have hA : adjRight (shoreFamily M) (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) ((shoreKindCharts M).strCarrier (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs)) η =
        (rightThrough (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O (bundleLetterCarrier M) (bundleCellWord M xfer roots conj keep positive d W) (.empty : Word Bool) η).submatrix
          ((Equiv.refl _).prodCongr (adjoinedLegsUnitEquiv M xfer roots conj keep positive d lxfer W Cs))
          ((Equiv.refl _).prodCongr (adjoinedLegsUnitEquiv M xfer roots conj keep positive d lxfer W Cs)) := by
      rw [adjRight_eq_conj, framePassage_adjoinedLegs, passage_conj_reindex]
      rfl
    have hE : restrLift M xfer roots conj keep positive d lxfer W O (testsMat Cs l) =
        (((bundlePresent M xfer roots conj keep positive d lxfer W Cs O * testsMat Cs l *
          (bundlePresent M xfer roots conj keep positive d lxfer W Cs O)ᴴ) ⊗ₖ
          (1 : Matrix (Fine.wordTy (fun _ : Bool => Fin q) (.empty : Word Bool))
            (Fine.wordTy (fun _ : Bool => Fin q) (.empty : Word Bool)) ℂ)).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).submatrix
          ((Equiv.refl _).prodCongr (adjoinedLegsUnitEquiv M xfer roots conj keep positive d lxfer W Cs))
          ((Equiv.refl _).prodCongr (adjoinedLegsUnitEquiv M xfer roots conj keep positive d lxfer W Cs)) := by
      unfold restrLift
      ext ⟨a, x⟩ ⟨b, x'⟩
      simp [Matrix.kroneckerMap_apply, adjoinedLegsUnitEquiv]
    rw [hA, hE, submatrix_mul_equiv, submatrix_mul_equiv, hR]

omit htl in
/-- **The restriction projection is the signed sum of the lifts of the products of the tests.** -/
theorem restrLift_reg_eq_sum :
    restrLift M xfer roots conj keep positive d lxfer W O (R.ι * R.ιᴴ) =
      ∑ S ∈ (samePairs Cs.frameWord).powerset,
        ((-1 : ℂ) ^ S.card) • restrLift M xfer roots conj keep positive d lxfer W O (testsMat Cs S.toList) := by
  have hr : R.ι * R.ιᴴ = frameRegMat Cs := R.range
  rw [hr, frameRegMat_eq_sum, restrLift_sum]

omit htl in
/-- **`P″ = i P iᴴ` commutes with the two actions of the list algebra of the adjoined frame** (Lemma 15.72(iii)). -/
theorem adjoinedRestriction_acts_comm :
    ActsCommute M (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O)
      (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs) (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs)
      (restrLift M xfer roots conj keep positive d lxfer W O (R.ι * R.ιᴴ)) := by
  rw [restrLift_reg_eq_sum]
  intro η
  have h := fun (S : Finset (Fin Cs.frameWord.length × Fin Cs.frameWord.length))
    (hS : S ∈ (samePairs Cs.frameWord).powerset) =>
    restrLift_tests_actsCommute M xfer roots conj keep positive d lxfer W R O S.toList
      (fun pr hpr => (mem_samePairs_toList hS pr hpr).1) η
  constructor
  · rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S hS => by rw [Matrix.smul_mul, Matrix.mul_smul, (h S hS).1]
  · rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S hS => by rw [Matrix.smul_mul, Matrix.mul_smul, (h S hS).2]

end Bundles

/-! ### The lifts of the products of the tests are realisable -/

section Realise

open scoped Notation.Lp

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)
  {k : ℕ} {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords}
  (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M))

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Crr" => (bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges xfer roots C conj keep

include hper R in
set_option maxHeartbeats 1000000 in
/-- **The lift `i T iᴴ` of a product of the tests of pairs of slots of one sort is realisable at the adjoined host**
(Lemma 15.17; Lemma 15.72(iii)): `T` is a member at the frame word, the presentation `i` is a member up to a nonzero
scale, and `i T iᴴ` is an idempotent. -/
theorem restrLift_tests_realisable (l : List (Fin Cs.frameWord.length × Fin Cs.frameWord.length))
    (hls : ∀ pr ∈ l, pr.1 < pr.2 ∧ Cs.frameWord.get pr.1 = Cs.frameWord.get pr.2) :
    (shoreKindCharts M).Realisable (adjoinedSortOf M xfer roots conj keep positive d lxfer Wc Cs O)
      (adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs) (adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs)
      (restrLift M xfer roots conj keep positive d lxfer Wc O (testsMat Cs l)) := by
  have adj : (Lp).AdjointClosed := fun h => local_adjoint C conj keep h
  have ew : CodeRanges.EmptyWire D period := local_emptyWire (xfer := xfer) (roots := roots) (charts := S.charts) C conj keep
  have hP := shorePaletteFrameData_slotPasses M xfer roots conj keep positive
  have hNew := shorePalette_hNew M xfer roots conj keep positive d Wc
  have hOld := shorePalette_hOld M xfer roots conj keep positive d hpc lxfer hper
  have hL := (Crr).listEmb_bank_scaled (bundleEmb M xfer roots conj keep positive d lxfer Wc)
    (amb := fun t => bundleAmb M (wordLen ((Wc) t).B.X.word))
    (ambChart := fun t => bundleAmbChart M (wordLen ((Wc) t).B.X.word))
    (fun t => (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale C conj keep t) ew
    (fun t => bundleEmb_scaled_mem M xfer roots conj keep positive d lxfer hpc hper C t)
    (FrameChain.newSorts (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs)
  have hR := regroupMat_bank_of (shorePaletteFrameData M xfer roots conj keep positive) (bundleLetterCarrier M)
    (bundleCellWord M xfer roots conj keep positive d Wc) (bundleCellEquiv M xfer roots conj keep positive d Wc)
    (fun t => bundleAmbChart_iso M _) adj hP hNew (FrameChain.newSorts (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs)
  have hiso := regroupAmbChart_iso (amb := fun t => bundleAmb M (wordLen ((Wc) t).B.X.word))
    (I := fun t => (shoreFamily M).Tup bundleSort × strType q (bundleLegs M xfer roots conj keep positive d Wc t))
    (ambChart := fun t => bundleAmbChart M (wordLen ((Wc) t).B.X.word)) (fun t => bundleAmbChart_iso M _)
    (FrameChain.newSorts (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs)
  have hN := (Lp).currentCodeMapBank_series (by convert hiso <;> first | rfl | (apply Subsingleton.elim)) hL hR
  rw [Matrix.mul_smul] at hN
  have hI := (Crr).adjoinedPresent_bank_scaled (shorePaletteFrameData M xfer roots conj keep positive) (bundleLetterCarrier M)
    (bundleCellWord M xfer roots conj keep positive d Wc) Cs O adj ew
    ((bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges_full xfer roots C conj keep) hP
    hOld (bundleEmb M xfer roots conj keep positive d lxfer Wc) (bundleCellEquiv M xfer roots conj keep positive d Wc) _ hN
  obtain ⟨c, hc, hX⟩ := testsDiag_fullListRealisable (Crr) ew adj Cs.frameWord l hls
  have h1 := (Lp).currentCodeMapBank_series (iso_inst _ ((Crr).wordChart_iso Cs.frameWord)) (adj hI) hX
  have h2 := (Lp).currentCodeMapBank_series (iso_inst _ ((Crr).wordChart_iso Cs.frameWord)) h1 hI
  set b := ((FrameChain.newSorts (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs).map
    fun t => (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale C conj keep t).prod with hbdef
  have hb : b ≠ 0 := by
    rw [hbdef]
    exact List.prod_ne_zero (by
      simp only [List.mem_map, not_exists, not_and]
      exact fun t _ ht => (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale_ne C conj keep t ht)
  have e : (b • bundlePresent M xfer roots conj keep positive d lxfer Wc Cs O) *
      ((c • testsMat Cs l) * (b • bundlePresent M xfer roots conj keep positive d lxfer Wc Cs O)ᴴ) =
      (b * c * star b) • (bundlePresent M xfer roots conj keep positive d lxfer Wc Cs O * testsMat Cs l *
        (bundlePresent M xfer roots conj keep positive d lxfer Wc Cs O)ᴴ) := by
    simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring
  have hs : b * c * star b ≠ 0 := mul_ne_zero (mul_ne_zero hb hc) (star_ne_zero.mpr hb)
  have h2' : (b * c * star b) • (bundlePresent M xfer roots conj keep positive d lxfer Wc Cs O * testsMat Cs l *
        (bundlePresent M xfer roots conj keep positive d lxfer Wc Cs O)ᴴ) ∈
      (shorePaletteFrameData M xfer roots conj keep positive).bank
        (adjoinedSortOf M xfer roots conj keep positive d lxfer Wc Cs O)
        (newCellWord (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs (bundleCellWord M xfer roots conj keep positive d Wc))
        (newCellWord (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs (bundleCellWord M xfer roots conj keep positive d Wc)) := by
    rw [← e]; exact h2
  have hE : bundlePresent M xfer roots conj keep positive d lxfer Wc Cs O * testsMat Cs l *
        (bundlePresent M xfer roots conj keep positive d lxfer Wc Cs O)ᴴ ∈
      (shorePaletteFrameData M xfer roots conj keep positive).bank
        (adjoinedSortOf M xfer roots conj keep positive d lxfer Wc Cs O)
        (newCellWord (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs (bundleCellWord M xfer roots conj keep positive d Wc))
        (newCellWord (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs (bundleCellWord M xfer roots conj keep positive d Wc)) := by
    by_cases h0 : bundlePresent M xfer roots conj keep positive d lxfer Wc Cs O * testsMat Cs l *
        (bundlePresent M xfer roots conj keep positive d lxfer Wc Cs O)ᴴ = 0
    · rw [h0, smul_zero] at h2'
      rw [h0]
      exact h2'
    · exact (Lp).currentCodeMapBank_of_scaled_idem
        ((shorePaletteFrameData M xfer roots conj keep positive).full_iso _ _) ⟨_, hs, h2'⟩
        (present_tests_idem M xfer roots conj keep positive d lxfer Wc R O l (fun pr hpr => (hls pr hpr).1)) h0
  refine shorePaletteFrameData_mem_realisable M xfer roots conj keep positive _ _ _ ?_
  unfold restrLift
  convert hE using 1
  ext ⟨a, x⟩ ⟨a', x'⟩
  simp

end Realise

/-! ### The padding of the restriction projection commutes with the passages -/

section Padding

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] {M : pair.ShoreMatrices C finite S.charts}
  {n : ℕ} {sort : Fin (n + 2) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

/-- The padding is additive. -/
theorem padStringMap_add' (T T' : List Bool)
    (f g : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T') (CodeFamily.Tup (shoreFamily M) sort × strType q T) ℂ) :
    padStringMap (K := shoreKindCharts M) (pc := pc) T T' (f + g) =
      padStringMap (K := shoreKindCharts M) (pc := pc) T T' f + padStringMap (K := shoreKindCharts M) (pc := pc) T T' g := by
  unfold padStringMap
  rw [Matrix.kronecker_add, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul]

/-- The padding of zero is zero. -/
theorem padStringMap_zero' (T T' : List Bool) :
    padStringMap (K := shoreKindCharts M) (pc := pc) T T'
      (0 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T') (CodeFamily.Tup (shoreFamily M) sort × strType q T) ℂ) = 0 := by
  unfold padStringMap
  rw [Matrix.kronecker_zero, Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]

end Padding

section Final

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)
  {k : ℕ} {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords}
  (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M))

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "sA" => adjoinedSortOf M xfer roots conj keep positive d lxfer Wc Cs O

set_option quotPrecheck false in
set_option hygiene false in
local notation "TA" => adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs

include hper in
/-- **The padding of the restriction projection `P″ = i P iᴴ` commutes with the passage of every object of grade zero
at a place of the adjoined frame** (Lemma 15.72(iii); the projection rule (L4), Lemma 15.43): `P″` is the signed sum of
the realisable idempotents `i T_S iᴴ` commuting with the two actions, whose paddings the passages commute with. -/
theorem adjoinedRestriction_pass_comm_range {pc' : (shoreFamily M).Tup sA → ℂ} (hpc' : IsPlace M sA pc')
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sA (shoreFineWires M d) pc' (padded T)}
    (X : GradeZeroRange M d sA pc' FP) :
    X.pass TA * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ padStringMap (K := shoreKindCharts M) (pc := pc') TA TA
        (restrLift M xfer roots conj keep positive d lxfer Wc O (R.ι * R.ιᴴ))) =
      (padStringMap (K := shoreKindCharts M) (pc := pc') TA TA
        (restrLift M xfer roots conj keep positive d lxfer Wc O (R.ι * R.ιᴴ)) ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * X.pass TA := by
  rw [restrLift_reg_eq_sum M xfer roots conj keep positive d lxfer Wc R O]
  refine Finset.sum_induction _ (fun E => X.pass TA * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ
      padStringMap (K := shoreKindCharts M) (pc := pc') TA TA E) =
    (padStringMap (K := shoreKindCharts M) (pc := pc') TA TA E ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * X.pass TA) ?_ ?_ ?_
  · intro a b ha hb
    rw [padStringMap_add', Matrix.kronecker_add, Matrix.mul_add, ha, hb, Matrix.add_kronecker, Matrix.add_mul]
  · rw [padStringMap_zero', Matrix.kronecker_zero, Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]
  · intro Sp hS
    have hlt : ∀ pr ∈ Sp.toList, pr.1 < pr.2 := fun pr hpr => (mem_samePairs_toList hS pr hpr).1
    have hc := restrLift_tests_actsCommute M xfer roots conj keep positive d lxfer Wc R O Sp.toList hlt
    have hEE := restrLift_tests_idem M xfer roots conj keep positive d lxfer Wc R O Sp.toList hlt
    have hEr := restrLift_tests_realisable M xfer roots conj keep positive d lxfer hpc hper R O Sp.toList
      (mem_samePairs_toList hS)
    have key := GradeZeroRange.pass_comm_of_idem lxfer xfer roots conj keep positive hpc' X TA _
      (padIdem_realisable xfer roots conj keep positive hpc' TA _ hEr)
      (padIdem_idem hpc' TA _ hEE (fun η => (hc η).1) (fun η => (hc η).2))
      (returning_padIdem hpc' TA _) (padIdem_returning hpc' TA _)
    rw [padStringMap_smul, Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (fun Y => ((-1 : ℂ) ^ Sp.card) • Y) key

include hper in
/-- **The padding of the restriction projection commutes with the passage of the object of every bundle renumbered
at a place of the adjoined frame** (Lemma 15.72(iii)): the property `PlacePassesCommute` of `P″` used by the projection
rule for restrictions. -/
theorem adjoinedRestriction_pass_comm
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) :
    PlacePassesCommute M xfer roots conj keep positive d B sA TA
      (restrLift M xfer roots conj keep positive d lxfer Wc O (R.ι * R.ιᴴ)) := by
  intro rest β hpB
  exact adjoinedRestriction_pass_comm_range M xfer roots conj keep positive d lxfer hpc hper R O hpB _

end Final

end SymPlGH.Paper.Section15Steps

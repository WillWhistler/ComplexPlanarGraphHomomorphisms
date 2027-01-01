module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeKeepTest
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeEnd

/-!
# The keep test of the tree steps on legs

Lemmas 12.7, 12.8 and 15.23.

On the support before a step of the tree of a record expression `m ; c` the step passes exactly when the labels read
after it decode from the legs and the partial tree after it does not kill some column of `L_h` (`StepSource.
mLoc_succ_ne_zero_iff`, `rootMKat_ne_zero_iff`). For labels agreeing with the legs on the positions read so far, the
partial tree after the step is represented by its complete parts (`codeRep_treePart`), so the step passes exactly when
the record tree of the keep test of these parts has a completion with a nonzero reading (`treeRule_pass_iff`); when
some label read after the step does not decode, the step does not pass (`treeRule_not_pass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Record SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Problem.CaiChen
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) {laws : R.Laws}

/-- **A map from the empty word kills no column of `L_h`** exactly when, in codes, some column, left line and letter
coordinates give a nonzero reading of the chain through the trees representing it. -/
theorem exists_rootStart_ne_zero_iff_codes {w : List (Fin R.letters)}
    (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K)
    (As : List (DTree (DNode R) × List (Option (Fin R.letters)))) (h : R.CodeRepL laws M As) :
    (∃ s, M *ᵥ R.rootStart s ≠ 0) ↔
      ∃ (s ρ : R.Reg) (x : WordIdx R.letterDim w),
        ∑ τ, R.leftMul R.root τ s * R.partsChain laws As ρ.val τ.val (R.wordCodes w x) ≠ 0 := by
  obtain ⟨-, -, he⟩ := h
  have hv : ∀ s ρ x, (M *ᵥ R.rootStart s) (ρ, x) =
      ∑ τ, R.leftMul R.root τ s * R.partsChain laws As ρ.val τ.val (R.wordCodes w x) := by
    intro s ρ x
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_unique, rootStart, he]
    exact Finset.sum_congr rfl fun τ _ => mul_comm _ _
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨⟨ρ, x⟩, hρx⟩ := Function.ne_iff.mp hs
    exact ⟨s, ρ, x, by rw [← hv]; exact hρx⟩
  · rintro ⟨s, ρ, x, h⟩
    exact ⟨s, fun h0 => h (by rw [← hv, h0]; rfl)⟩

open Bend

variable {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)
variable {w : List (Fin R.letters)} (m : Expr R.signature [] w) (c : Expr R.signature w [])

/-- **Labels agreeing with the legs on the positions read before a step give the labels of the step.** -/
theorem exists_labels_of_agree (hm : IsFlatTreeState m) (j : ℕ)
    (a : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c))
    (hℓ : ∀ i, (R.rootData code hr CL m c).pre j i →
      CL.termBlocks code _ i (Expr.codeTuple code hr _ ℓ i) = some (blocksOf (CL.termWidth _) a i)) :
    ∃ ℓ', (R.rootData code hr CL m c).labels j a = some ℓ' ∧
      (R.rootPart m c j).lab ℓ' = (R.rootPart m c j).lab ℓ := by
  classical
  have hn : Nonempty (Expr.Labels R.Perms R.readerCount (Expr.comp m c)) := ⟨ℓ⟩
  obtain ⟨ℓm, hmix⟩ := exists_codeTuple_mix code hr (Expr.comp m c)
    (fun i => if (R.rootData code hr CL m c).pre j i then ℓ else Classical.choice hn)
  obtain ⟨ℓ', hℓ'⟩ := (R.rootData code hr CL m c).labels_isSome (j := j) (t := a) hn ℓm
    (fun i hi => by rw [hmix]; simp only [hi, ↓reduceIte]; exact hℓ i hi)
    (fun i hi => by rw [hmix]; simp only [hi, ↓reduceIte])
  refine ⟨ℓ', hℓ', R.rootPart_lab_eq m c code hr hm j ℓ' ℓ fun i hi => ?_⟩
  obtain ⟨-, hdec, -⟩ := (R.rootData code hr CL m c).labels_spec hℓ'
  exact R.codeTuple_eq_of_blocks code hr CL i (hdec i hi) (hℓ i hi)

variable {pc : R.Perms → Fin d}

/-- **The keep test of a step of the tree** (Lemmas 12.7, 12.8 and 15.23): on the support before the step, for labels
agreeing with the legs on the positions read after it, the step passes exactly when the record tree of the keep test
of the complete parts of the partial tree after it has a completion with a nonzero reading. -/
theorem treeRule_pass_iff (hpc : Function.Injective pc) (hm : IsFlatTreeState m) {j : ℕ}
    (hj : j < R.treeStepCount m) (a : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q)
    (ha : (R.treeRule code hr CL m c hm).M j a ≠ 0) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c))
    (hℓ : ∀ i, (R.rootData code hr CL m c).pre (j + 1) i →
      CL.termBlocks code _ i (Expr.codeTuple code hr _ ℓ i) = some (blocksOf (CL.termWidth _) a i))
    (i₀ : Fin (R.keepWidth laws pc)) :
    (R.treeRule code hr CL m c hm).pass j a ↔
      ∃ As, optAll (R.piecesT laws m ℓ.2.1 (j + 1)) = some As ∧
        ∃ a' : (R.keepTree laws pc As).Completion,
          (R.keepTree laws pc As).message (R.keepTables laws pc i₀) a' i₀ ≠ 0 := by
  have hj1 : j + 1 < (R.treeSource code hr CL m c hm).steps := by
    change j + 1 < R.treeStepCount m + 1
    omega
  have hpass : (R.treeRule code hr CL m c hm).pass j a ↔ (R.rootData code hr CL m c).mLoc (j + 1) a ≠ 0 := by
    have := (R.treeSource code hr CL m c hm).mLoc_succ_ne_zero_iff j hj1 a
    exact ⟨fun h => this.mpr ⟨ha, h⟩, fun h => (this.mp h).2⟩
  obtain ⟨ℓ', hℓ', hlab⟩ := R.exists_labels_of_agree code hr CL m c hm (j + 1) a ℓ hℓ
  have hstate : (R.rootData code hr CL m c).mLoc (j + 1) a ≠ 0 ↔
      ∃ s, R.termX laws (R.treePart m (j + 1)).P ((R.treePart m (j + 1)).lab ℓ.2.1) *ᵥ R.rootStart s ≠ 0 := by
    rw [(R.rootData code hr CL m c).mLoc_ne_zero_iff]
    constructor
    · rintro ⟨ℓ1, h1, -, hM⟩
      obtain rfl : ℓ' = ℓ1 := Option.some.inj (hℓ'.symm.trans h1)
      change R.rootMKat m c laws (R.treeBound CL) (j + 1) _ ((R.rootPart m c (j + 1)).lab ℓ') ≠ 0 at hM
      rw [R.rootMKat_ne_zero_iff m c laws _ _ (R.root_fit CL m c hm (j + 1))
        (R.root_window m c laws hm (j := j + 1) (by omega)), hlab] at hM
      exact hM
    · intro hs
      refine ⟨ℓ', hℓ', trivial, ?_⟩
      change R.rootMKat m c laws (R.treeBound CL) (j + 1) _ ((R.rootPart m c (j + 1)).lab ℓ') ≠ 0
      rw [R.rootMKat_ne_zero_iff m c laws _ _ (R.root_fit CL m c hm (j + 1))
        (R.root_window m c laws hm (j := j + 1) (by omega)), hlab]
      exact hs
  rw [hpass, hstate]
  have hrep := R.codeRep_treePart laws hm (j + 1) (by omega) ℓ.2.1
  rcases ho : optAll (R.piecesT laws m ℓ.2.1 (j + 1)) with _ | As
  · rw [ho] at hrep
    have h0 : R.termX laws (R.treePart m (j + 1)).P ((R.treePart m (j + 1)).lab ℓ.2.1) = 0 := hrep
    simp only [h0, Matrix.zero_mulVec, ne_eq, not_true_eq_false, exists_false, reduceCtorEq, false_and]
  · rw [ho] at hrep
    obtain ⟨hf, hw, -⟩ := id hrep
    rw [R.exists_rootStart_ne_zero_iff_codes _ As hrep, ← R.keepTree_support laws pc hpc As hf hw i₀]
    simp

/-- **A step whose labels read after it do not decode from the legs does not pass.** -/
theorem treeRule_not_pass (hm : IsFlatTreeState m) {j : ℕ} (hj : j < R.treeStepCount m)
    (a : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q) (ha : (R.treeRule code hr CL m c hm).M j a ≠ 0)
    (i : Fin (Expr.arity (Expr.comp m c))) (hi : (R.rootData code hr CL m c).pre (j + 1) i)
    (hno : ∀ c' : Fin d, CL.termBlocks code _ i c' ≠ some (blocksOf (CL.termWidth _) a i)) :
    ¬ (R.treeRule code hr CL m c hm).pass j a := by
  have hj1 : j + 1 < (R.treeSource code hr CL m c hm).steps := by
    change j + 1 < R.treeStepCount m + 1
    omega
  intro hp
  have h1 := ((R.treeSource code hr CL m c hm).mLoc_succ_ne_zero_iff j hj1 a).mpr ⟨ha, hp⟩
  obtain ⟨ℓ1, hℓ1, -, -⟩ := ((R.rootData code hr CL m c).mLoc_ne_zero_iff (j + 1) a).mp h1
  obtain ⟨-, hdec, -⟩ := (R.rootData code hr CL m c).labels_spec hℓ1
  exact hno _ (hdec i hi)

/-! ## The check at the root -/

/-- **The labels with the top label replaced by `1`.** -/
def setTop : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount e → Expr.Labels R.Perms R.readerCount e
  | _, _, .coupon _, _ => (1 : R.Perms)
  | _, _, .id _, _ => (1 : R.Perms)
  | _, _, .read _, ℓ => ((1 : R.Perms), ℓ.2)
  | _, _, .comp _ _, ℓ => ((1 : R.Perms), ℓ.2)
  | _, _, .tensor _ _, ℓ => ((1 : R.Perms), ℓ.2)

/-- The top label after setting the top is one. -/
theorem topLabel_setTop {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) : R.topLabel e (R.setTop e ℓ) = 1 := by
  cases e <;> rfl

/-- The codes of the root label, of the top label of `m` and of the top label of `c`. -/
theorem codeTuple_root_positions (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c))
    (i : Fin (Expr.arity (Expr.comp m c))) :
    (i.val = 0 → Expr.codeTuple code hr _ ℓ i = code ℓ.1) ∧
      (i.val = 1 → Expr.codeTuple code hr _ ℓ i = code (R.topLabel m ℓ.2.1)) ∧
      (i.val = 1 + Expr.arity m → Expr.codeTuple code hr _ ℓ i = code (R.topLabel c ℓ.2.2)) := by
  have hm1 := R.arity_pos m
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [← R.getD_encode_eq_codeTuple code hr _ ℓ i, h, R.getD_encode_zero code hr]
    rfl
  · rw [← R.getD_encode_eq_codeTuple code hr _ ℓ i, h, show (1 : ℕ) = 0 + 1 from rfl,
      R.encode_comp_getD_succ code hr, List.getD_append _ _ _ _ (by rw [Expr.length_encode]; omega),
      R.getD_encode_zero code hr]
  · rw [← R.getD_encode_eq_codeTuple code hr _ ℓ i, h, show 1 + Expr.arity m = 1 + Expr.arity m + 0 from rfl,
      R.encode_comp_getD_shift code hr, R.getD_encode_zero code hr]

/-- **The check at the root** (Section 12): on the support before it, it passes exactly when the legs of the root
label, of the top label of `m` and of the top label of `c` are the blocks of the label `1`. -/
theorem treeRule_pass_last_iff (hm : IsFlatTreeState m) (a : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q)
    (ha : (R.treeRule code hr CL m c hm).M (R.treeStepCount m) a ≠ 0) :
    (R.treeRule code hr CL m c hm).pass (R.treeStepCount m) a ↔
      ∀ i : Fin (Expr.arity (Expr.comp m c)), (i.val = 0 ∨ i.val = 1 ∨ i.val = 1 + Expr.arity m) →
        CL.termBlocks code _ i (code 1) = some (blocksOf (CL.termWidth _) a i) := by
  obtain ⟨ℓ0, hℓ0, -, hM0⟩ := ((R.rootData code hr CL m c).mLoc_ne_zero_iff _ a).mp ha
  have hstate : ∃ s, R.termX laws m ℓ0.2.1 *ᵥ R.rootStart s ≠ 0 := by
    change R.rootMKat m c laws (R.treeBound CL) (R.treeStepCount m) _
      ((R.rootPart m c (R.treeStepCount m)).lab ℓ0) ≠ 0 at hM0
    rw [R.rootMKat_ne_zero_iff m c laws _ _ (R.root_fit CL m c hm _) (R.root_window m c laws hm le_rfl)] at hM0
    obtain ⟨s, hs⟩ := hM0
    refine ⟨s, ?_⟩
    change R.termX laws (R.treePart m (R.treeStepCount m)).P ((R.treePart m (R.treeStepCount m)).lab ℓ0.2.1) *ᵥ
      R.rootStart s ≠ 0 at hs
    rw [R.treePart_count] at hs
    exact hs
  change ((R.rootData code hr CL m c).mLoc (R.treeStepCount m) a *
    (R.rootData code hr CL m c).G (R.treeStepCount m)).trace ≠ 0 ↔ _
  rw [(R.rootData code hr CL m c).trace_mLoc_G_ne_zero_iff]
  constructor
  · rintro ⟨ℓ, -, -, htr⟩
    rw [show ((R.rootData code hr CL m c).MK (R.treeStepCount m) ((R.rootData code hr CL m c).key
        (R.treeStepCount m) a) ℓ * (R.rootData code hr CL m c).G (R.treeStepCount m)).trace =
        (R.rootMKat m c laws (R.treeBound CL) (R.treeStepCount m) (R.rootKey CL m c (R.treeStepCount m) a)
          ((R.rootPart m c (R.treeStepCount m)).lab ℓ) * R.rootG code hr CL m c (R.treeStepCount m)).trace from rfl,
      R.trace_rootCheck_ne_zero_iff code hr CL m c hm] at htr
    obtain ⟨⟨ℓ', hkey, h1, h2, h3⟩, -⟩ := htr
    intro i hi
    have hpos := (R.rootKeyPos_count_iff m c i).mpr hi
    have hb := (R.rootKey_eq_iff CL m c _ _ _).mp hkey i hpos
    have hdec := CL.decodes_legTuple code hr _ ℓ' i
    rw [hb] at hdec
    obtain ⟨e0, e1, e2⟩ := R.codeTuple_root_positions code hr m c ℓ' i
    have hc1 : Expr.codeTuple code hr _ ℓ' i = code 1 := by
      rcases hi with hi | hi | hi
      · rw [e0 hi, h1]
      · rw [e1 hi, h3]
      · rw [e2 hi, h2]
    rwa [hc1] at hdec
  · intro H
    refine ⟨ℓ0, hℓ0, trivial, ?_⟩
    rw [show ((R.rootData code hr CL m c).MK (R.treeStepCount m) ((R.rootData code hr CL m c).key
        (R.treeStepCount m) a) ℓ0 * (R.rootData code hr CL m c).G (R.treeStepCount m)).trace =
        (R.rootMKat m c laws (R.treeBound CL) (R.treeStepCount m) (R.rootKey CL m c (R.treeStepCount m) a)
          ((R.rootPart m c (R.treeStepCount m)).lab ℓ0) * R.rootG code hr CL m c (R.treeStepCount m)).trace from rfl,
      R.trace_rootCheck_ne_zero_iff code hr CL m c hm]
    refine ⟨⟨((1 : R.Perms), R.setTop m ℓ0.2.1, R.setTop c ℓ0.2.2), ?_, rfl, R.topLabel_setTop c _,
      R.topLabel_setTop m _⟩, hstate⟩
    refine (R.rootKey_eq_iff CL m c _ _ _).mpr fun i hpos => ?_
    have hi := (R.rootKeyPos_count_iff m c i).mp hpos
    obtain ⟨e0, e1, e2⟩ := R.codeTuple_root_positions code hr m c
      ((1 : R.Perms), R.setTop m ℓ0.2.1, R.setTop c ℓ0.2.2) i
    have hc1 : Expr.codeTuple code hr _ ((1 : R.Perms), R.setTop m ℓ0.2.1, R.setTop c ℓ0.2.2) i = code 1 := by
      rcases hi with hi | hi | hi
      · rw [e0 hi]
      · rw [e1 hi, R.topLabel_setTop]
      · rw [e2 hi, R.topLabel_setTop]
    have hdec := CL.decodes_legTuple code hr _ ((1 : R.Perms), R.setTop m ℓ0.2.1, R.setTop c ℓ0.2.2) i
    rw [hc1, H i hi] at hdec
    exact (Option.some.inj hdec).symm

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

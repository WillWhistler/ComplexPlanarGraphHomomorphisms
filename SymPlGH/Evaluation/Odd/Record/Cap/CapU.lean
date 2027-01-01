module

public import SymPlGH.Evaluation.Odd.Record.FamLevels
public import SymPlGH.Evaluation.Odd.Record.VecLevels
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLevel
public import SymPlGH.Evaluation.Odd.Record.FoldXU

/-!
# The cap of the tree of the fold of a tree state

Lemma 15.24.

Every value of the tree of the fold of a tree state (`jvU`) is the value of a node of the tree with keys and vectors
(`foldU`, its joins `joinU`, its leaves `leafU`) with its extra component, and has the bounds of `ValBounds` at the
number of leaves of the node (`evals_jvU`): the family of the node is bounded at that level (`foldTree_eval_bounded`,
the leaves bounded by finiteness, `exists_leafFam_bound`), its keys are keys of that level (`allKeysOf_bounded`),
polynomially many (`codeCount_le`), its vectors are those of a track of that level with boundedly many vectors
(`trackU_bounded`), its labels have bounded entries and its extra component linear size (`extU_size_le`). The facts
used at one node are collected in `GoodNode` (`good_leafU`, `good_joinU`, `good_foldU`, with `keysAt_foldU`,
`leavesAt_foldU` and `leafCount_foldU`), the bounds of one node in `valBounds_of_good`. The number of leaves of the
tree of intervals is at most the number of nodes of the tree of the fold (`leaves_le_size_jvU`), so the cap of the fold
at levels bounds every value of the tree of the fold by `K (n + 1)^K`, `n` its number of nodes (`exists_cap_jvU`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum JoinCore JoinProg
open SymPlGH.Evaluation.Odd.Record.Height
open scoped BigOperators

namespace VerificationData
open VerShared (testR)
open VerShared (classAverageOp opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## The number of the keys -/

/-- **The keys of a word of `n` positions number `O((n + 1)³)`.** -/
theorem codeCount_le (n : ℕ) :
    V.codeCount n ≤ (1 + Fintype.card R.Reg * Fintype.card R.Reg + (2 * V.pieces + 8 * V.pieces * V.winBound +
      32 * (1 + Fintype.card R.Reg * Fintype.card R.Reg) * V.pieces * V.winBound * V.winBound)) * (n + 1) ^ 3 := by
  have hX : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have e : V.codeCount n = 1 + Fintype.card R.Reg * Fintype.card R.Reg + (2 * V.pieces + 8 * V.pieces * V.winBound +
      32 * (1 + Fintype.card R.Reg * Fintype.card R.Reg) * V.pieces * V.winBound * V.winBound) * (n + 1) ^ 3 := by
    simp only [codeCount, lineR, testR, tlR, rmR, List.prod_cons, List.prod_nil]
    ring
  rw [e]
  have h1 : 1 + Fintype.card R.Reg * Fintype.card R.Reg ≤
      (1 + Fintype.card R.Reg * Fintype.card R.Reg) * (n + 1) ^ 3 := Nat.le_mul_of_pos_right _ hX
  nlinarith [h1]

/-! ## The leaves -/

section Leaves

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)

include eι in
/-- **One coordinate bound of the families of the leaves at all members.** -/
theorem exists_leafFam_bound : ∃ D B : ℕ, 0 < D ∧ ∀ (i j : Fam.ι) (U : List (Fin V.pieces)), U.length ≤ 1 →
    ∀ s, MatBound (recPres L) D B ((V.memberOf Fam i).labelFamily U (V.pieceClassCorner Fam i U)
      (V.leafLabels Fam j U) s) := by
  classical
  have : Fintype Fam.ι := Fintype.ofEquiv (Fin M) eι.symm
  obtain ⟨D, B, hD, h⟩ := exists_coordinateBound_fintype (P := recPres L)
    fun x : (Σ ijo : Fam.ι × Fam.ι × Option (Fin V.pieces),
        Fin (V.leafLabels Fam ijo.2.1 ijo.2.2.toList).length ×
          (R.Reg × WordIdx R.letterDim (ijo.2.2.toList.map V.base)) × (R.Reg × Unit)) =>
      (V.memberOf Fam x.1.1).labelFamily x.1.2.2.toList (V.pieceClassCorner Fam x.1.1 x.1.2.2.toList)
        (V.leafLabels Fam x.1.2.1 x.1.2.2.toList) x.2.1 x.2.2.1 x.2.2.2
  refine ⟨D, B, hD, fun i j U hU s => ⟨hD, fun p q => ?_⟩⟩
  obtain ⟨o, rfl⟩ : ∃ o : Option (Fin V.pieces), U = o.toList := by
    match U, hU with
    | [], _ => exact ⟨none, rfl⟩
    | [a], _ => exact ⟨some a, rfl⟩
  exact h ⟨(i, j, o), s, p, q⟩

/-- **A family of one coordinate bound `(D, B)` is of level `1` for the budgets at least `D + B`.** -/
theorem famBounded_one_of {D B Kf : ℕ} (hD : 0 < D) (hKf : D + B ≤ Kf) {m k : Type} {n : ℕ}
    {f : Fin n → Matrix m k L.K} (h : ∀ s, MatBound (recPres L) D B (f s)) : FamBounded Kf 1 f := by
  refine ⟨D, B, h, hD, ?_, ?_⟩ <;> rw [one_pow, Nat.mul_one]
  · exact (show D ≤ Kf by omega).trans Nat.lt_two_pow_self.le
  · exact (show B ≤ Kf by omega).trans Nat.lt_two_pow_self.le

/-- A leaf label is among all the leaf labels. -/
theorem mem_leafAllLabels_of_mem_leafLabels (j : Fam.ι) {U : List (Fin V.pieces)} {ℓ : List (ℕ × ℕ)}
    (h : ℓ ∈ V.leafLabels Fam j U) : ℓ ∈ V.leafAllLabels U := by
  unfold leafLabels at h
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp h
  exact List.get_mem _ _

end Leaves
end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
section Leaves
variable {M : ℕ}

/-- **The entries of the labels of the leaves are at most `|R| + dmax`.** -/
theorem leafAllLabels_entries {dmax : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax) {U : List (Fin V.pieces)}
    {ℓ : List (ℕ × ℕ)} (h : ℓ ∈ V.leafAllLabels U) :
    ∀ p ∈ ℓ, p.1 ≤ Fintype.card R.Reg + dmax ∧ p.2 ≤ Fintype.card R.Reg + dmax := by
  intro p hp
  match U, h with
  | [], h =>
    simp only [leafAllLabels, List.mem_singleton] at h
    subst h
    simp at hp
  | [P], h =>
    simp only [leafAllLabels, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨r, hr, q, hq, rfl⟩ := h
    simp only [List.mem_singleton] at hp
    subst hp
    have := hdmax (V.base P)
    constructor <;> dsimp only <;> omega
  | _ :: _ :: _, h => simp [leafAllLabels] at h

end Leaves
end VerShared

namespace VerificationData
open VerShared (leafAllLabels_entries)

open VerShared (classAverageOp opCoords)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
section Leaves
variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)

variable (V) in
/-- **The leaves of the tree with keys and vectors**: words of at most one piece with the values of a leaf. -/
def IsLeafU (Γ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (U : List (Fin V.pieces)) (x : NodeVal L.K) :
    Prop :=
  U.length ≤ 1 ∧ ∃ (j : Fam.ι) (k : ℕ) (A : ℕ → ℕ → L.K), x = V.leafVal Fam eι Γ j U k A

/-- **The family of a leaf at a member is of level `1`** and its labels have entries at most `|R| + dmax`. -/
theorem leafU_bound {D B Kf dmax : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax) (hD : 0 < D) (hKf : D + B ≤ Kf)
    (hfam : ∀ (i j : Fam.ι) (U : List (Fin V.pieces)), U.length ≤ 1 → ∀ s, MatBound (recPres L) D B
      ((V.memberOf Fam i).labelFamily U (V.pieceClassCorner Fam i U) (V.leafLabels Fam j U) s))
    (Γ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) {C : Type} [DecidableEq C] (i : Fam.ι)
    (U : List (Fin V.pieces)) (x : NodeVal L.K) (hx : V.IsLeafU Fam eι Γ U x) (cls : Fin U.length → C)
    (D' : (V.memberOf Fam i).NMor [] U)
    (hD' : D'.ω = opCoords (V := (V.memberOf Fam i).toShared) U ((V.memberOf Fam i).classAverageOp U cls)) :
    U.length ≤ 1 ∧ FamBounded Kf 1 ((V.memberOf Fam i).labelFamily U D' x.2.2) ∧
      ∀ ℓ ∈ x.2.2, ∀ p ∈ ℓ, p.1 ≤ Fintype.card R.Reg + dmax ∧ p.2 ≤ Fintype.card R.Reg + dmax := by
  obtain ⟨hU, j, k, A, rfl⟩ := hx
  obtain rfl := eq_pieceClassCorner Fam i hU cls D' hD'
  exact ⟨hU, famBounded_one_of hD hKf (hfam i j U hU),
    fun ℓ hℓ => leafAllLabels_entries hdmax (mem_leafAllLabels_of_mem_leafLabels Fam j hℓ)⟩

end Leaves

/-! ## The levels, the keys and the leaves of the tree -/

section Fold

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

end Fold
end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
section Fold
variable {M : ℕ} (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

/-- The nest of a unary node over `c` has one more leaf than the nest of `c` over the first
    `c.leaves` trees and the matching prefix of the positions. -/
theorem leaves_length_nestU_unary (ν : DNode R) (c : DTree (DNode R)) (ts : List (Option (Fin R.letters)))
    (ps : List (Fin V.pieces)) :
    (DTree.nestU (.node ν [c]) ts ps).leaves.length =
      1 + (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).leaves.length := by
  simp [DTree.nestU, ITree.leaves]
  omega

/-- The leaves of a node are those of its two children. -/
theorem leaves_length_node (l r : ITree V.pieces) :
    (ITree.node l r).leaves.length = l.leaves.length + r.leaves.length := by
  simp [ITree.leaves]

end Fold
end VerShared

namespace VerificationData
open VerShared (VTrack.length_vops leaves_length_nestU_unary leaves_length_node vops_opBounded)

open VerShared (classAverageOp opCoords)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
section Fold
variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

mutual
/-- **The number of leaves of the tree with keys is that of its tree of intervals.** -/
theorem leafCount_foldU : ∀ (i : Fam.ι) (s d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters)))
    (ps : List (Fin V.pieces)),
    (V.foldU Fam eι Γ₀ gc i s d T ts ps).leafCount = (DTree.nestU T ts ps).leaves.length
  | _, _, _, .leaf, _, _ => rfl
  | _, _, _, .node _ [], _, _ => rfl
  | i, s, _, .node ν [c], ts, ps =>
    (congrArg (fun n => 1 + n) (leafCount_foldU i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
      (ps.take (countSome (ts.take c.leaves))))).trans (leaves_length_nestU_unary ν c ts ps).symm
  | i, s, d, .node ν (c₁ :: c₂ :: cs), ts, ps =>
    leafCount_combFoldU i s ν d (c₂ :: cs) (R.dOutputs ν).tail (ts.drop c₁.leaves)
      (ps.drop (countSome (ts.take c₁.leaves))) [R.dEdgeDim ((R.dOutputs ν).headD none)] _
      (V.foldU Fam eι Γ₀ gc i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves))))
      (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves)))) _ (leafCount_foldU _ _ _ c₁ _ _)
/-- **The number of leaves of the comb of the children of a node.** -/
theorem leafCount_combFoldU : ∀ (i : Fam.ι) (s : ℕ) (ν : DNode R) (d : ℕ) (cs : List (DTree (DNode R)))
    (outs : List (Option (Option (Fin R.letters)))) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces))
    (dimsRev : List ℕ) (tacc : ITree V.pieces) (accF : V.FoldTree tacc.word) (accT : V.VTrack tacc) (kacc : ℕ),
    accF.leafCount = tacc.leaves.length →
    (V.combFoldU Fam eι Γ₀ gc i s ν d dimsRev accF accT kacc cs outs ts ps).leafCount =
      (List.foldl ITree.node tacc (DTree.nestUL cs ts ps)).leaves.length
  | _, _, _, _, [], _, _, _, _, _, _, _, _, h => h
  | i, s, _, _, [c], outs, ts, ps, _, tacc, accF, _, _, h =>
    (congrArg (fun n => accF.leafCount + n) (leafCount_foldU (nextMember Fam i tacc.word) (s + tacc.word.length)
      (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))).trans
      ((congrArg (· + _) h).trans (leaves_length_node _ _).symm)
  | i, s, ν, d, c :: c' :: cs, outs, ts, ps, dimsRev, tacc, accF, _, _, h =>
    leafCount_combFoldU i s ν d (c' :: cs) outs.tail (ts.drop c.leaves) (ps.drop (countSome (ts.take c.leaves)))
      (R.dEdgeDim (outs.headD none) :: dimsRev)
      (ITree.node tacc (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))) _ _ _
      ((congrArg (fun n => accF.leafCount + n) (leafCount_foldU (nextMember Fam i tacc.word)
        (s + tacc.word.length) (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves)
        (ps.take (countSome (ts.take c.leaves))))).trans ((congrArg (· + _) h).trans (leaves_length_node _ _).symm))
end

variable {Fam eι Γ₀ gc} in
/-- The keys of a join of the tree with keys are keys of its level. -/
theorem keysAt_joinU {D₀ B₀ Tw : ℕ}
    (hall : ∀ t : ITree V.pieces, t.SmallLeaves → ∀ X ∈ V.allKeysOf Fam eι t, KeyBounded D₀ B₀ Tw t.leaves.length X)
    (i : Fam.ι) (s : ℕ) {lt rt : ITree V.pieces} (lF : V.FoldTree lt.word) (rF : V.FoldTree rt.word)
    (a : V.VTrack lt) (b : V.VTrack rt) (k : ℕ) (κ : ℕ → ℕ → ℕ → L.K) (hsl : lt.SmallLeaves) (hsr : rt.SmallLeaves)
    (hcl : lF.leafCount = lt.leaves.length) (hcr : rF.leafCount = rt.leaves.length) (hkl : lF.KeysAt D₀ B₀ Tw)
    (hkr : rF.KeysAt D₀ B₀ Tw) : (V.joinU Fam eι Γ₀ gc i s lF rF a b k κ).KeysAt D₀ B₀ Tw := by
  refine ⟨fun X hX => ?_, hkl, hkr⟩
  have h := hall (.node lt rt) ⟨hsl, hsr⟩ X hX
  rw [leaves_length_node, ← hcl, ← hcr] at h
  exact h

mutual
/-- **The keys of every join of the tree with keys are keys of its level.** -/
theorem keysAt_foldU {D₀ B₀ Tw : ℕ}
    (hall : ∀ t : ITree V.pieces, t.SmallLeaves → ∀ X ∈ V.allKeysOf Fam eι t, KeyBounded D₀ B₀ Tw t.leaves.length X) :
    ∀ (i : Fam.ι) (s d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)),
    (V.foldU Fam eι Γ₀ gc i s d T ts ps).KeysAt D₀ B₀ Tw
  | _, _, _, .leaf, _, _ => trivial
  | _, _, _, .node _ [], _, _ => trivial
  | i, s, d, .node _ [c], _, _ =>
    keysAt_joinU hall i s _ _ _ _ d _ (by exact Nat.zero_le 1) (DTree.smallLeaves_nestU c _ _) rfl
      (leafCount_foldU Fam eι Γ₀ gc i s _ c _ _) trivial (keysAt_foldU hall i s _ c _ _)
  | i, s, d, .node ν (c₁ :: c₂ :: cs), ts, ps =>
    keysAt_combFoldU hall i s ν d (c₂ :: cs) (R.dOutputs ν).tail (ts.drop c₁.leaves)
      (ps.drop (countSome (ts.take c₁.leaves))) [R.dEdgeDim ((R.dOutputs ν).headD none)] _
      (V.foldU Fam eι Γ₀ gc i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves))))
      (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves)))) _ (DTree.smallLeaves_nestU c₁ _ _)
      (leafCount_foldU Fam eι Γ₀ gc _ _ _ c₁ _ _) (keysAt_foldU hall _ _ _ c₁ _ _)
/-- **The keys of every join of the comb of the children of a node are keys of its level.** -/
theorem keysAt_combFoldU {D₀ B₀ Tw : ℕ}
    (hall : ∀ t : ITree V.pieces, t.SmallLeaves → ∀ X ∈ V.allKeysOf Fam eι t, KeyBounded D₀ B₀ Tw t.leaves.length X) :
    ∀ (i : Fam.ι) (s : ℕ) (ν : DNode R) (d : ℕ) (cs : List (DTree (DNode R)))
    (outs : List (Option (Option (Fin R.letters)))) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces))
    (dimsRev : List ℕ) (tacc : ITree V.pieces) (accF : V.FoldTree tacc.word) (accT : V.VTrack tacc) (kacc : ℕ),
    tacc.SmallLeaves → accF.leafCount = tacc.leaves.length → accF.KeysAt D₀ B₀ Tw →
    (V.combFoldU Fam eι Γ₀ gc i s ν d dimsRev accF accT kacc cs outs ts ps).KeysAt D₀ B₀ Tw
  | _, _, _, _, [], _, _, _, _, _, _, _, _, _, _, h => h
  | i, s, _, d, [c], _, _, _, _, _, _, _, _, hs, hc, hk =>
    keysAt_joinU hall i s _ _ _ _ d _ hs (DTree.smallLeaves_nestU c _ _) hc
      (leafCount_foldU Fam eι Γ₀ gc _ _ _ c _ _) hk (keysAt_foldU hall _ _ _ c _ _)
  | i, s, ν, d, c :: c' :: cs, outs, ts, ps, dimsRev, tacc, accF, _, _, hs, hc, hk =>
    keysAt_combFoldU hall i s ν d (c' :: cs) outs.tail (ts.drop c.leaves) (ps.drop (countSome (ts.take c.leaves)))
      (R.dEdgeDim (outs.headD none) :: dimsRev)
      (ITree.node tacc (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))) _ _ _
      ⟨hs, DTree.smallLeaves_nestU c _ _⟩
      ((congrArg (fun n => accF.leafCount + n) (leafCount_foldU Fam eι Γ₀ gc (nextMember Fam i tacc.word)
        (s + tacc.word.length) (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves)
        (ps.take (countSome (ts.take c.leaves))))).trans ((congrArg (· + _) hc).trans (leaves_length_node _ _).symm))
      (keysAt_joinU hall i s _ _ _ _ _ _ hs (DTree.smallLeaves_nestU c _ _) hc
        (leafCount_foldU Fam eι Γ₀ gc _ _ _ c _ _) hk (keysAt_foldU hall _ _ _ c _ _))
end

/-- The cap tree of a leaf of length at most `1` is a leaf. -/
theorem isLeafU_leafU (i : Fam.ι) {U : List (Fin V.pieces)} (hU : U.length ≤ 1) (k : ℕ) (A : ℕ → ℕ → L.K) :
    (V.leafU Fam eι Γ₀ i U k A).LeavesAt (V.IsLeafU Fam eι (Γ₀ ++ lineUnits R)) :=
  ⟨hU, i, k, A, rfl⟩

mutual
/-- **The leaves of the tree with keys are leaves of words of at most one piece.** -/
theorem leavesAt_foldU : ∀ (i : Fam.ι) (s d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters)))
    (ps : List (Fin V.pieces)),
    (V.foldU Fam eι Γ₀ gc i s d T ts ps).LeavesAt (V.IsLeafU Fam eι (Γ₀ ++ lineUnits R))
  | i, _, d, .leaf, _, _ => isLeafU_leafU Fam eι Γ₀ i (by split_ifs <;> simp) d idCoeff
  | i, _, d, .node _ [], _, _ => isLeafU_leafU Fam eι Γ₀ i (U := []) (Nat.zero_le 1) d _
  | i, s, _, .node _ [c], _, _ =>
    ⟨isLeafU_leafU Fam eι Γ₀ i (U := []) (Nat.zero_le 1) 1 _, leavesAt_foldU i s _ c _ _⟩
  | i, s, d, .node ν (c₁ :: c₂ :: cs), ts, ps =>
    leavesAt_combFoldU i s ν d (c₂ :: cs) (R.dOutputs ν).tail (ts.drop c₁.leaves)
      (ps.drop (countSome (ts.take c₁.leaves))) [R.dEdgeDim ((R.dOutputs ν).headD none)] _
      (V.foldU Fam eι Γ₀ gc i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves))))
      (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves)))) _ (leavesAt_foldU _ _ _ c₁ _ _)
/-- **The leaves of the comb of the children of a node are leaves of words of at most one piece.** -/
theorem leavesAt_combFoldU : ∀ (i : Fam.ι) (s : ℕ) (ν : DNode R) (d : ℕ) (cs : List (DTree (DNode R)))
    (outs : List (Option (Option (Fin R.letters)))) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces))
    (dimsRev : List ℕ) (tacc : ITree V.pieces) (accF : V.FoldTree tacc.word) (accT : V.VTrack tacc) (kacc : ℕ),
    accF.LeavesAt (V.IsLeafU Fam eι (Γ₀ ++ lineUnits R)) →
    (V.combFoldU Fam eι Γ₀ gc i s ν d dimsRev accF accT kacc cs outs ts ps).LeavesAt
      (V.IsLeafU Fam eι (Γ₀ ++ lineUnits R))
  | _, _, _, _, [], _, _, _, _, _, _, _, _, h => h
  | _, _, _, _, [c], _, _, _, _, _, _, _, _, h => ⟨h, leavesAt_foldU _ _ _ c _ _⟩
  | i, s, ν, d, c :: c' :: cs, outs, ts, ps, dimsRev, tacc, _, _, _, h =>
    leavesAt_combFoldU i s ν d (c' :: cs) outs.tail (ts.drop c.leaves) (ps.drop (countSome (ts.take c.leaves)))
      (R.dEdgeDim (outs.headD none) :: dimsRev)
      (ITree.node tacc (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))) _ _ _
      ⟨h, leavesAt_foldU _ _ _ c _ _⟩
end

end Fold

/-! ## The bounds of a node -/

section Bounds

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

/-- **The extra component of a node has size linear in the length of its word.** -/
theorem extU_size_le {cg : ℕ} (hgc : ∀ k, gc k ≤ cg) (i : Fam.ι) (s : ℕ) (W : List (Fin V.pieces)) :
    (V.keyExt M).bits.size (V.extU Fam eι gc i s W) ≤
      (2 * natBitEncoding.size M + 2 * (2 * natBitEncoding.size V.pieces + natBitEncoding.size cg + 2) + 3) *
        (W.length + 1) := by
  have h1 : natBitEncoding.size (eι i).val ≤ natBitEncoding.size M := natBitEncoding_size_mono (eι i).isLt.le
  have h2 : ∀ x ∈ (W.map Fin.val).zip (codesAt gc s W.length),
      (prodBitEncoding natBitEncoding natBitEncoding).size x ≤
        2 * natBitEncoding.size V.pieces + 1 + natBitEncoding.size cg := by
    intro x hx
    have hx1 : x.1 ≤ V.pieces := by
      obtain ⟨a, -, ha⟩ := List.mem_map.mp (List.of_mem_zip hx).1
      rw [← ha]
      exact a.isLt.le
    have hx2 : x.2 ≤ cg := by
      obtain ⟨k, -, hk⟩ := List.mem_map.mp (List.of_mem_zip hx).2
      rw [← hk]
      exact hgc _
    rw [prodBitEncoding_size]
    have := natBitEncoding_size_mono hx1
    have := natBitEncoding_size_mono hx2
    omega
  have h3 := listBitEncoding_size_le _ _ _ h2
  have hlen : ((W.map Fin.val).zip (codesAt gc s W.length)).length ≤ W.length := by
    rw [List.length_zip, List.length_map]
    exact min_le_left _ _
  have h4 := Nat.mul_le_mul_right (2 * natBitEncoding.size V.pieces + 1 + natBitEncoding.size cg + 1) hlen
  show (prodBitEncoding natBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))).size
    ((eι i).val, (W.map Fin.val).zip (codesAt gc s W.length)) ≤ _
  rw [prodBitEncoding_size]
  dsimp only
  nlinarith

variable (V) in
/-- **The facts of a node of the tree with keys used for its bounds**: valid at the member `i` for the class map at the
offset `s`, its subtree with the keys of the levels of its joins and the leaves of the tree with keys, as many leaves
as its tree of intervals `t`, the keys of all members at `t`, the vectors of a track of the level of `t` with at most
`kmax` vectors, and leaves of at most one piece. -/
def GoodNode {C : Type} [Fintype C] [DecidableEq C] (G : ℕ → C) (D₀ B₀ Tw E kmax : ℕ) (i : Fam.ι) (s : ℕ)
    (t : ITree V.pieces) (τ : V.FoldTree t.word) (S : V.VTrack t) : Prop :=
  FoldValid Fam i t.word (fun q => G (s + q.val)) τ ∧ τ.KeysAt D₀ B₀ Tw ∧
    τ.LeavesAt (V.IsLeafU Fam eι (Γ₀ ++ lineUnits R)) ∧ τ.leafCount = t.leaves.length ∧
    τ.ops = V.allKeysOf Fam eι t ∧ τ.vops = S.vops (Γ₀ ++ lineUnits R) ∧ V.TrackBounded E t.leaves.length S ∧
    S.dim ≤ kmax ∧ t.SmallLeaves

/-- **The values of a node of the tree with keys have the bounds of `ValBounds` at its number of
leaves** (Section 15): for a node with the facts of `GoodNode` whose class map refines its pieces. -/
theorem valBounds_of_good (hcp : Fam.ClassParity) (snake : R.Snake) (hlt : Fam.LiveTransports) (hb : R.StandardBends)
    {dspin : ℕ}
    (hd : ∀ a, V.spin a ≤ dspin)
    (hM : ∀ i, (V.memberOf Fam i).ActMul) (hA : ∀ i, (V.memberOf Fam i).ActAdj)
    (hJ : ∀ (i : Fam.ι) (A : List (Fin V.pieces)) (C : Type) [DecidableEq C] (cls : Fin A.length → C)
      (D : (V.memberOf Fam i).NMor [] A),
      D.ω = opCoords (V := (V.memberOf Fam i).toShared) A ((V.memberOf Fam i).classAverageOp A cls) →
        ocomp laws (pieceProj laws V.reader (Fam.F i).comp A) (act laws V.pass A D.1) = act laws V.pass A D.1)
    {C : Type} [Fintype C] [DecidableEq C] (G : ℕ → C)
    {Kf D₀ B₀ Tw dmax Ko co Kv cv Ke E DΓ BΓ kmax cg N : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax)
    (hKf : famConst L R D₀ B₀ Tw dmax ≤ Kf)
    (hleaf : ∀ (i : Fam.ι) (U : List (Fin V.pieces)) (x : NodeVal L.K), V.IsLeafU Fam eι (Γ₀ ++ lineUnits R) U x →
      ∀ (cls : Fin U.length → C) (D : (V.memberOf Fam i).NMor [] U),
      D.ω = opCoords (V := (V.memberOf Fam i).toShared) U ((V.memberOf Fam i).classAverageOp U cls) →
        U.length ≤ 1 ∧ FamBounded Kf 1 ((V.memberOf Fam i).labelFamily U D x.2.2) ∧
          ∀ ℓ ∈ x.2.2, ∀ p ∈ ℓ, p.1 ≤ Fintype.card R.Reg + dmax ∧ p.2 ≤ Fintype.card R.Reg + dmax)
    (hall : ∀ t : ITree V.pieces, t.SmallLeaves → ∀ X ∈ V.allKeysOf Fam eι t, KeyBounded D₀ B₀ Tw t.leaves.length X)
    (hKo : 5 * Nat.size (heightBase L R D₀ B₀ Tw dmax) ≤ Ko) (hco : ∀ n, M * V.codeCount n ≤ co * (n + 1) ^ 3)
    (hΓ : ∀ G' ∈ Γ₀ ++ lineUnits R, MatBound (recPres L) DΓ BΓ G')
    (hKv : 7 * Nat.size (E + DΓ + BΓ + sDen (recPres L) + sNum (recPres L) + (recPres L).dimension +
      Fintype.card R.Reg + dmax + 2) ≤ Kv)
    (hcv : (Γ₀ ++ lineUnits R).length * kmax ≤ cv) (hgc : ∀ k, gc k ≤ cg)
    (hKe : 2 * natBitEncoding.size M + 2 * (2 * natBitEncoding.size V.pieces + natBitEncoding.size cg + 2) + 3 ≤ Ke)
    {i : Fam.ι} {s : ℕ} {t : ITree V.pieces} {τ : V.FoldTree t.word} {S : V.VTrack t}
    (hg : V.GoodNode Fam eι Γ₀ G D₀ B₀ Tw E kmax i s t τ S) (hN : t.leaves.length ≤ N)
    (hcls : ∀ a b : Fin t.word.length, G (s + a.val) = G (s + b.val) → t.word.get a = t.word.get b)
    (hlive : (Fam.F i).LiveWord t.word) :
    ValBounds R Kf Ko co 3 Kv cv (Fintype.card R.Reg + dmax) Ke
      (Fintype.card R.Reg * (2 ^ Fintype.card C * Fintype.card R.Reg)) (dspin * Fintype.card C) (V.keyExt M) N
      (τ.toJV.eval (recPres L) R.conj (Fintype.card R.Reg), V.extU Fam eι gc i s t.word) := by
  obtain ⟨hv, hkeys, hleaves, hcount, hops, hvops, hS, hdim, hsmall⟩ := hg
  obtain ⟨D, hD⟩ := cornerFacts (V.memberOf Fam i) t.word C (fun q => G (s + q.val)) hcls hlive
  obtain ⟨labs, heval, hlen, hfam, hli, hσ, hfb, hent⟩ :=
    foldTree_eval_bounded Fam hcp hlt hM hA hJ hdmax hKf _ hleaf hv hkeys hleaves hcls D hD
  rw [hcount] at hσ hfb
  have hσ1 : 1 ≤ t.leaves.length := leaves_length_pos t
  refine ⟨t.leaves.length, t.word.map V.base, labs.length, (V.memberOf Fam i).labelFamily t.word D labs, τ.ops,
    τ.vops, by rw [List.length_map]; exact hσ, hN, by simp only [heval], by simp only [heval],
    by simp only [heval], ?_, hfb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact famCount_le_of_fixed (V := V.memberOf Fam i) snake hb C hd t.leaves.length t.word
      (fun q => G (s + q.val)) D labs.length _ hσ hcls hD (fun j => (hfam.1 j).2) hli
  · rw [hops]
    exact fun Y hY => (hall t hsmall Y hY).op_bounded hKo
  · rw [hops, length_allKeysOf]
    exact (hco _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hσ) 3))
  · rw [hvops]
    exact vops_opBounded hdmax _ hΓ hKv S hS hσ1 hσ
  · rw [hvops, VTrack.length_vops]
    exact (Nat.mul_le_mul_left _ hdim).trans hcv
  · intro ℓ hℓ
    simp only [heval] at hℓ
    exact ⟨(hlen ℓ hℓ).le.trans (hσ.trans hN), hent ℓ hℓ⟩
  · refine (extU_size_le Fam eι gc hgc i s t.word).trans ((Nat.mul_le_mul hKe (Nat.succ_le_succ (hσ.trans hN))).trans
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)))

end Bounds

/-! ## The facts of the nodes of the tree -/

section Nodes

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

end Nodes
end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
section Nodes
variable {M : ℕ} (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

/-- If the positions of a word carry the letters of `W` through `G`, two positions with the same
    class carry the same letter. -/
theorem cls_of_letters {C : Type} (G : ℕ → C) (letterOf : C → Option (Fin V.pieces)) (s : ℕ)
    {W : List (Fin V.pieces)} (hl : ∀ q (hq : q < W.length), letterOf (G (s + q)) = some W[q]) :
    ∀ a b : Fin W.length, G (s + a.val) = G (s + b.val) → W.get a = W.get b := by
  intro a b hab
  refine Option.some_injective _ ?_
  rw [List.get_eq_getElem, List.get_eq_getElem, ← hl a.val a.isLt, ← hl b.val b.isLt, hab]

/-- Folding nodes does not decrease the number of leaves. -/
theorem leaves_length_le_foldl : ∀ (t : ITree V.pieces) (ts : List (ITree V.pieces)),
    t.leaves.length ≤ (List.foldl ITree.node t ts).leaves.length
  | _, [] => le_rfl
  | t, u :: us => le_trans (by rw [leaves_length_node]; omega) (leaves_length_le_foldl (.node t u) us)

end Nodes
end VerShared

namespace VerificationData
open VerShared (VTrack classLetters_drop classLetters_of_eq classLetters_take cls_of_letters dim_trackU
  exists_posVec_bound leaves_length_le_foldl leaves_length_nestU_unary leaves_length_node posDimU_le trackBounded_leaf
  trackBounded_node trackU_bounded)

open VerShared (classAverageOp opCoords)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
section Nodes
variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

/-- **A leaf of the tree with keys has the facts of `GoodNode`.** -/
theorem good_leafU {C : Type} [Fintype C] [DecidableEq C] (G : ℕ → C) {D₀ B₀ Tw E kmax Dκ Bκ Dv Bv dmax : ℕ}
    (hdmax : ∀ a, R.letterDim a ≤ dmax) (hκ : ∀ x ∈ R.coeffVals laws, (recPres L).CoordinateBound Dκ Bκ x)
    (hκ0 : 0 < Dκ) (hv : ∀ (U : List (Fin V.pieces)) q, MatBound (recPres L) Dv Bv (V.posVec U q)) (hv0 : 0 < Dv)
    (hEl : Dκ * Dκ * sDen (recPres L) * Dv * sDen (recPres L) ≤ E)
    (hEl' : R.dimMax dmax * ((recPres L).dimension * (recPres L).dimension * ((recPres L).dimension *
      (recPres L).dimension * Bκ * Bκ * sNum (recPres L)) * Bv * sNum (recPres L)) ≤ E)
    (hM : ∀ i, (V.memberOf Fam i).ActMul) (hM0 : 0 < M) (i : Fam.ι) (s : ℕ) {U : List (Fin V.pieces)}
    (hU : U.length ≤ 1) (k : ℕ) (hk : k ≤ kmax) (A : ℕ → ℕ → L.K)
    (hA : ∀ e q, ∃ x ∈ R.coeffVals laws, ∃ y ∈ R.coeffVals laws, A e q = x * y) :
    V.GoodNode Fam eι Γ₀ G D₀ B₀ Tw E kmax i s (.leaf U) (V.leafU Fam eι Γ₀ i U k A) (VTrack.leaf U k A) :=
  ⟨foldValid_leaf Fam eι (Γ₀ ++ lineUnits R) hM hM0 i hU _ k A, trivial, isLeafU_leafU Fam eι Γ₀ i hU k A, rfl, rfl,
    rfl, trackBounded_leaf hκ hκ0 hv hv0 (posDimU_le hdmax) hEl hEl' U k A hA, hk, hU⟩

/-- **A join of the tree with keys has the facts of `GoodNode`** when its halves have them. -/
theorem good_joinU (hlt : Fam.LiveTransports) (hstep : Fam.Stepwise) (hM0 : 0 < M) {C : Type} [Fintype C]
    [DecidableEq C] (G : ℕ → C)
    (code : C → ℕ) (hcode : Function.Injective code) (letterOf : C → Option (Fin V.pieces)) (hgcd : gc = code ∘ G)
    {D₀ B₀ Tw E kmax Dκ Bκ : ℕ}
    (hall : ∀ t : ITree V.pieces, t.SmallLeaves → ∀ X ∈ V.allKeysOf Fam eι t, KeyBounded D₀ B₀ Tw t.leaves.length X)
    (hκ0 : 0 < Dκ) (hEn : Dκ * sDen (recPres L) * sDen (recPres L) ≤ E)
    (hEn' : kmax * kmax * ((recPres L).dimension * (recPres L).dimension * (recPres L).dimension *
      (recPres L).dimension * Bκ * Fintype.card R.Reg * sNum (recPres L) * sNum (recPres L)) ≤ E)
    (i : Fam.ι) (s : ℕ) {lt rt : ITree V.pieces} {lF : V.FoldTree lt.word} {rF : V.FoldTree rt.word}
    {a : V.VTrack lt} {b : V.VTrack rt} (k : ℕ) (hk : k ≤ kmax) (κ : ℕ → ℕ → ℕ → L.K)
    (hκ : ∀ i b₁ b₂, (recPres L).CoordinateBound Dκ Bκ (κ i b₁ b₂))
    (hl : V.GoodNode Fam eι Γ₀ G D₀ B₀ Tw E kmax i s lt lF a)
    (hr : V.GoodNode Fam eι Γ₀ G D₀ B₀ Tw E kmax (nextMember Fam i lt.word) (s + lt.word.length) rt rF b)
    (hlet : ∀ q (hq : q < (ITree.node lt rt).word.length), letterOf (G (s + q)) = some (ITree.node lt rt).word[q])
    (hlive : (Fam.F i).LiveWord (ITree.node lt rt).word) :
    V.GoodNode Fam eι Γ₀ G D₀ B₀ Tw E kmax i s (.node lt rt) (V.joinU Fam eι Γ₀ gc i s lF rF a b k κ)
      (VTrack.node a b k κ) := by
  obtain ⟨hvl, hkl, hll, hcl, hol, hvol, hSl, hdl, hsl⟩ := hl
  obtain ⟨hvr, hkr, hlr, hcr, hor, hvor, hSr, hdr, hsr⟩ := hr
  refine ⟨foldValid_joinU Fam eι Γ₀ gc hlt hstep hM0 G code hcode letterOf hgcd i s lF rF a b k κ hvl hvr hol hor
      hvol hvor hlet hlive, keysAt_joinU hall i s lF rF a b k κ hsl hsr hcl hcr hkl hkr, ⟨hll, hlr⟩, ?_, rfl, rfl,
    trackBounded_node hκ0 hEn hEn' a b k κ hκ hSl hSr hdl hdr, hk, ⟨hsl, hsr⟩⟩
  show lF.leafCount + rF.leafCount = (ITree.node lt rt).leaves.length
  rw [hcl, hcr, leaves_length_node]

/-- **The tree with keys of a tree has the facts of `GoodNode`** when its word is live at its member. -/
theorem good_foldU (hlt : Fam.LiveTransports) (hstep : Fam.Stepwise) (hM : ∀ i, (V.memberOf Fam i).ActMul)
    (hM0 : 0 < M) {C : Type}
    [Fintype C] [DecidableEq C] (G : ℕ → C) (code : C → ℕ) (hcode : Function.Injective code)
    (letterOf : C → Option (Fin V.pieces)) (hgcd : gc = code ∘ G) {D₀ B₀ Tw E Dκ Bκ Dv Bv dmax : ℕ}
    (hdmax : ∀ a, R.letterDim a ≤ dmax)
    (hall : ∀ t : ITree V.pieces, t.SmallLeaves → ∀ X ∈ V.allKeysOf Fam eι t, KeyBounded D₀ B₀ Tw t.leaves.length X)
    (hκ : ∀ x ∈ R.coeffVals laws, (recPres L).CoordinateBound Dκ Bκ x) (hκ0 : 0 < Dκ)
    (hv : ∀ (U : List (Fin V.pieces)) q, MatBound (recPres L) Dv Bv (V.posVec U q)) (hv0 : 0 < Dv)
    (hEl : Dκ * Dκ * sDen (recPres L) * Dv * sDen (recPres L) ≤ E)
    (hEl' : R.dimMax dmax * ((recPres L).dimension * (recPres L).dimension * ((recPres L).dimension *
      (recPres L).dimension * Bκ * Bκ * sNum (recPres L)) * Bv * sNum (recPres L)) ≤ E)
    (hEn : Dκ * sDen (recPres L) * sDen (recPres L) ≤ E)
    (hEn' : (R.dimMax dmax + 1) ^ R.lenMax * (R.dimMax dmax + 1) ^ R.lenMax * ((recPres L).dimension *
      (recPres L).dimension * (recPres L).dimension * (recPres L).dimension * Bκ * Fintype.card R.Reg *
        sNum (recPres L) * sNum (recPres L)) ≤ E)
    (i : Fam.ι) (s d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces))
    (hl : ts.length = T.leaves) (hps : ps.length = countSome ts)
    (hlet : ∀ q (hq : q < ps.length), letterOf (G (s + q)) = some ps[q]) (hlive : (Fam.F i).LiveWord ps)
    (hd : d ≤ (R.dimMax dmax + 1) ^ R.lenMax) :
    V.GoodNode Fam eι Γ₀ G D₀ B₀ Tw E ((R.dimMax dmax + 1) ^ R.lenMax) i s (DTree.nestU T ts ps)
      (V.foldU Fam eι Γ₀ gc i s d T ts ps) (V.trackU d T ts ps) :=
  ⟨foldValid_foldU Fam eι gc (Γ₀ := Γ₀) hlt hstep hM hM0 G code hcode letterOf hgcd i s d T ts ps hl hps hlet hlive,
    keysAt_foldU Fam eι Γ₀ gc hall i s d T ts ps, leavesAt_foldU Fam eι Γ₀ gc i s d T ts ps,
    leafCount_foldU Fam eι Γ₀ gc i s d T ts ps, ops_foldU Fam eι Γ₀ gc i s d T ts ps,
    vops_foldU Fam eι Γ₀ gc i s d T ts ps, trackU_bounded hdmax hκ hκ0 hv hv0 hEl hEl' hEn hEn' d T ts ps,
    by rw [dim_trackU]; exact hd, DTree.smallLeaves_nestU T ts ps⟩

end Nodes

/-! ## The values of the tree of the fold -/

section Evals

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)
  {C : Type} [Fintype C] [DecidableEq C] (G : ℕ → C) (code : C → ℕ) (letterOf : C → Option (Fin V.pieces))
  {Kf Ko co Kv cv Ke dmax dspin N D₀ B₀ Tw E DΓ BΓ cg Dκ Bκ Dv Bv : ℕ}

local notation "VB" => ValBounds R Kf Ko co 3 Kv cv (Fintype.card R.Reg + dmax) Ke
  (Fintype.card R.Reg * (2 ^ Fintype.card C * Fintype.card R.Reg)) (dspin * Fintype.card C) (V.keyExt M) N

/-- **The values of a join of the tree of the fold have the bounds of `ValBounds`** when those of its halves have
them, and the join has the facts of `GoodNode`. -/
theorem evals_node_step (hcp : Fam.ClassParity) (snake : R.Snake) (hlt : Fam.LiveTransports) (hb : R.StandardBends)
    (hd : ∀ a, V.spin a ≤ dspin)
    (hstep : Fam.Stepwise) (hM : ∀ i, (V.memberOf Fam i).ActMul) (hA : ∀ i, (V.memberOf Fam i).ActAdj)
    (hJ : ∀ (i : Fam.ι) (A : List (Fin V.pieces)) (C : Type) [DecidableEq C] (cls : Fin A.length → C)
      (D : (V.memberOf Fam i).NMor [] A),
      D.ω = opCoords (V := (V.memberOf Fam i).toShared) A ((V.memberOf Fam i).classAverageOp A cls) →
        ocomp laws (pieceProj laws V.reader (Fam.F i).comp A) (act laws V.pass A D.1) = act laws V.pass A D.1)
    (hM0 : 0 < M) (hcode : Function.Injective code) (hgcd : gc = code ∘ G) {kmax : ℕ}
    (hdmax : ∀ a, R.letterDim a ≤ dmax) (hKf : famConst L R D₀ B₀ Tw dmax ≤ Kf)
    (hleaf : ∀ (i : Fam.ι) (U : List (Fin V.pieces)) (x : NodeVal L.K), V.IsLeafU Fam eι (Γ₀ ++ lineUnits R) U x →
      ∀ (cls : Fin U.length → C) (D : (V.memberOf Fam i).NMor [] U),
      D.ω = opCoords (V := (V.memberOf Fam i).toShared) U ((V.memberOf Fam i).classAverageOp U cls) →
        U.length ≤ 1 ∧ FamBounded Kf 1 ((V.memberOf Fam i).labelFamily U D x.2.2) ∧
          ∀ ℓ ∈ x.2.2, ∀ p ∈ ℓ, p.1 ≤ Fintype.card R.Reg + dmax ∧ p.2 ≤ Fintype.card R.Reg + dmax)
    (hall : ∀ t : ITree V.pieces, t.SmallLeaves → ∀ X ∈ V.allKeysOf Fam eι t, KeyBounded D₀ B₀ Tw t.leaves.length X)
    (hKo : 5 * Nat.size (heightBase L R D₀ B₀ Tw dmax) ≤ Ko) (hco : ∀ n, M * V.codeCount n ≤ co * (n + 1) ^ 3)
    (hΓ : ∀ G' ∈ Γ₀ ++ lineUnits R, MatBound (recPres L) DΓ BΓ G')
    (hKv : 7 * Nat.size (E + DΓ + BΓ + sDen (recPres L) + sNum (recPres L) + (recPres L).dimension +
      Fintype.card R.Reg + dmax + 2) ≤ Kv)
    (hcv : (Γ₀ ++ lineUnits R).length * kmax ≤ cv) (hgcb : ∀ k, gc k ≤ cg)
    (hKe : 2 * natBitEncoding.size M + 2 * (2 * natBitEncoding.size V.pieces + natBitEncoding.size cg + 2) + 3 ≤ Ke)
    (hκ : ∀ x ∈ R.coeffVals laws, (recPres L).CoordinateBound Dκ Bκ x) (hκ0 : 0 < Dκ)
    (hEn : Dκ * sDen (recPres L) * sDen (recPres L) ≤ E)
    (hEn' : kmax * kmax * ((recPres L).dimension * (recPres L).dimension * (recPres L).dimension *
      (recPres L).dimension * Bκ * Fintype.card R.Reg * sNum (recPres L) * sNum (recPres L)) ≤ E)
    (i j : Fam.ι) (s : ℕ) {lt rt : ITree V.pieces} (lF : V.FoldTree lt.word) (rF : V.FoldTree rt.word)
    (a : V.VTrack lt) (b : V.VTrack rt) (k k₁ k₂ : ℕ) (κ : ℕ → ℕ → ℕ → L.K) (ha : a.dim = k₁) (hb' : b.dim = k₂)
    (hk : k ≤ kmax) (hκ' : ∀ i b₁ b₂, κ i b₁ b₂ ∈ R.coeffVals laws) (l r : JVTreeX L.K (ℕ × List (ℕ × ℕ)))
    (hl : l.eval (P := recPres L) R.conj (Fintype.card R.Reg) (V.keyExt M) =
      (lF.toJV.eval (recPres L) R.conj (Fintype.card R.Reg), V.extU Fam eι gc i s lt.word))
    (hr : r.eval (P := recPres L) R.conj (Fintype.card R.Reg) (V.keyExt M) =
      (rF.toJV.eval (recPres L) R.conj (Fintype.card R.Reg), V.extU Fam eι gc j (s + lt.word.length) rt.word))
    (hgl : V.GoodNode Fam eι Γ₀ G D₀ B₀ Tw E kmax i s lt lF a)
    (hgr : V.GoodNode Fam eι Γ₀ G D₀ B₀ Tw E kmax (nextMember Fam i lt.word) (s + lt.word.length) rt rF b)
    (hlet : ∀ q (hq : q < (ITree.node lt rt).word.length), letterOf (G (s + q)) = some (ITree.node lt rt).word[q])
    (hlive : (Fam.F i).LiveWord (ITree.node lt rt).word) (hN : (ITree.node lt rt).leaves.length ≤ N)
    (hel : ∀ x ∈ l.evals (P := recPres L) R.conj (Fintype.card R.Reg) (V.keyExt M), VB x)
    (her : ∀ x ∈ r.evals (P := recPres L) R.conj (Fintype.card R.Reg) (V.keyExt M), VB x) :
    (∀ x ∈ (JVTreeX.node [] (trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) k k₁ k₂ κ) [] 0
        l r).evals (P := recPres L) R.conj (Fintype.card R.Reg) (V.keyExt M), VB x) ∧
      V.GoodNode Fam eι Γ₀ G D₀ B₀ Tw E kmax i s (.node lt rt) (V.joinU Fam eι Γ₀ gc i s lF rF a b k κ)
        (VTrack.node a b k κ) := by
  have hg := good_joinU Fam eι Γ₀ gc hlt hstep hM0 G code hcode letterOf hgcd hall hκ0 hEn hEn' i s k hk κ
    (fun i b₁ b₂ => hκ _ (hκ' i b₁ b₂)) hgl hgr hlet hlive
  refine ⟨fun x hx => ?_, hg⟩
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact hel x hx
    · exact her x hx
  · obtain rfl := List.mem_singleton.mp hx
    have hv := valBounds_of_good (hcp := hcp) Fam eι Γ₀ gc snake hlt hb hd hM hA hJ G hdmax hKf hleaf hall hKo hco hΓ
        hKv hcv hgcb
      hKe hg hN (cls_of_letters G letterOf s hlet) hlive
    have e := eval_nodeU Fam eι Γ₀ gc R.conj (Fintype.card R.Reg) i j s lF rF a b k k₁ k₂ κ ha hb' l r hl hr
    have hv' : VB ((JVTreeX.node [] (trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) k k₁ k₂
        κ) [] 0 l r).eval (P := recPres L) R.conj (Fintype.card R.Reg) (V.keyExt M)) := by
      rw [e]
      exact hv
    exact hv'

section Mutual

variable (snake : R.Snake) (hlt : Fam.LiveTransports) (hb : R.StandardBends) (hd : ∀ a, V.spin a ≤ dspin)
  (hstep : Fam.Stepwise) (hM : ∀ i, (V.memberOf Fam i).ActMul) (hA : ∀ i, (V.memberOf Fam i).ActAdj)
  (hJ : ∀ (i : Fam.ι) (A : List (Fin V.pieces)) (C : Type) [DecidableEq C] (cls : Fin A.length → C)
    (D : (V.memberOf Fam i).NMor [] A),
    D.ω = opCoords (V := (V.memberOf Fam i).toShared) A ((V.memberOf Fam i).classAverageOp A cls) →
      ocomp laws (pieceProj laws V.reader (Fam.F i).comp A) (act laws V.pass A D.1) = act laws V.pass A D.1)
  (hM0 : 0 < M) (hcode : Function.Injective code) (hgcd : gc = code ∘ G)
  (hdmax : ∀ a, R.letterDim a ≤ dmax) (hKf : famConst L R D₀ B₀ Tw dmax ≤ Kf)
  (hleaf : ∀ (i : Fam.ι) (U : List (Fin V.pieces)) (x : NodeVal L.K), V.IsLeafU Fam eι (Γ₀ ++ lineUnits R) U x →
    ∀ (cls : Fin U.length → C) (D : (V.memberOf Fam i).NMor [] U),
    D.ω = opCoords (V := (V.memberOf Fam i).toShared) U ((V.memberOf Fam i).classAverageOp U cls) →
      U.length ≤ 1 ∧ FamBounded Kf 1 ((V.memberOf Fam i).labelFamily U D x.2.2) ∧
        ∀ ℓ ∈ x.2.2, ∀ p ∈ ℓ, p.1 ≤ Fintype.card R.Reg + dmax ∧ p.2 ≤ Fintype.card R.Reg + dmax)
  (hall : ∀ t : ITree V.pieces, t.SmallLeaves → ∀ X ∈ V.allKeysOf Fam eι t, KeyBounded D₀ B₀ Tw t.leaves.length X)
  (hKo : 5 * Nat.size (heightBase L R D₀ B₀ Tw dmax) ≤ Ko) (hco : ∀ n, M * V.codeCount n ≤ co * (n + 1) ^ 3)
  (hΓ : ∀ G' ∈ Γ₀ ++ lineUnits R, MatBound (recPres L) DΓ BΓ G')
  (hKv : 7 * Nat.size (E + DΓ + BΓ + sDen (recPres L) + sNum (recPres L) + (recPres L).dimension +
    Fintype.card R.Reg + dmax + 2) ≤ Kv)
  (hcv : (Γ₀ ++ lineUnits R).length * (R.dimMax dmax + 1) ^ R.lenMax ≤ cv) (hgcb : ∀ k, gc k ≤ cg)
  (hKe : 2 * natBitEncoding.size M + 2 * (2 * natBitEncoding.size V.pieces + natBitEncoding.size cg + 2) + 3 ≤ Ke)
  (hκ : ∀ x ∈ R.coeffVals laws, (recPres L).CoordinateBound Dκ Bκ x) (hκ0 : 0 < Dκ)
  (hv : ∀ (U : List (Fin V.pieces)) q, MatBound (recPres L) Dv Bv (V.posVec U q)) (hv0 : 0 < Dv)
  (hEl : Dκ * Dκ * sDen (recPres L) * Dv * sDen (recPres L) ≤ E)
  (hEl' : R.dimMax dmax * ((recPres L).dimension * (recPres L).dimension * ((recPres L).dimension *
    (recPres L).dimension * Bκ * Bκ * sNum (recPres L)) * Bv * sNum (recPres L)) ≤ E)
  (hEn : Dκ * sDen (recPres L) * sDen (recPres L) ≤ E)
  (hEn' : (R.dimMax dmax + 1) ^ R.lenMax * (R.dimMax dmax + 1) ^ R.lenMax * ((recPres L).dimension *
    (recPres L).dimension * (recPres L).dimension * (recPres L).dimension * Bκ * Fintype.card R.Reg *
      sNum (recPres L) * sNum (recPres L)) ≤ E)

include snake hlt hb hd hstep hM hA hJ hM0 hcode hgcd hdmax hKf hleaf hall hKo hco hΓ hKv hcv hgcb hKe hκ hκ0 hv hv0
  hEl hEl' hEn hEn'

/-- **The value of the root of the tree with keys of a tree has the bounds of `ValBounds`.** -/
theorem valBounds_foldU (hcp : Fam.ClassParity) (i : Fam.ι) (s d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin
    R.letters)))
    (ps : List (Fin V.pieces)) (hl : ts.length = T.leaves) (hps : ps.length = countSome ts)
    (hlet : ∀ q (hq : q < ps.length), letterOf (G (s + q)) = some ps[q]) (hlive : (Fam.F i).LiveWord ps)
    (hN : (DTree.nestU T ts ps).leaves.length ≤ N) (hdk : d ≤ (R.dimMax dmax + 1) ^ R.lenMax) :
    VB ((V.foldU Fam eι Γ₀ gc i s d T ts ps).toJV.eval (recPres L) R.conj (Fintype.card R.Reg),
      V.extU Fam eι gc i s (DTree.nestU T ts ps).word) :=
  valBounds_of_good (hcp := hcp) Fam eι Γ₀ gc snake hlt hb hd hM hA hJ G hdmax hKf hleaf hall hKo hco hΓ hKv hcv hgcb
      hKe
    (good_foldU Fam eι Γ₀ gc hlt hstep hM hM0 G code hcode letterOf hgcd hdmax hall hκ hκ0 hv hv0 hEl hEl' hEn hEn'
      i s d T ts ps hl hps hlet hlive hdk) hN
    (cls_of_letters G letterOf s (classLetters_of_eq G letterOf s (DTree.word_nestU T ts ps hl hps) hlet))
    (by rw [DTree.word_nestU T ts ps hl hps]; exact hlive)

mutual
/-- **Every value of the tree of the fold of a tree has the bounds of `ValBounds`** (Section 15), at a level at
least its number of leaves. -/
theorem evals_jvU (hcp : Fam.ClassParity) : ∀ (i : Fam.ι) (s d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin
    R.letters)))
    (ps : List (Fin V.pieces)), ts.length = T.leaves → ps.length = countSome ts →
    (∀ q (hq : q < ps.length), letterOf (G (s + q)) = some ps[q]) → (Fam.F i).LiveWord ps →
    (DTree.nestU T ts ps).leaves.length ≤ N → d ≤ (R.dimMax dmax + 1) ^ R.lenMax →
    ∀ x ∈ (V.jvU Fam eι Γ₀ gc i s d T ts ps).evals (P := recPres L) R.conj (Fintype.card R.Reg) (V.keyExt M), VB x
  | i, s, d, .leaf, ts, ps, hl, hps, hlet, hlive, hN, hdk, x, hx => by
    obtain rfl := List.mem_singleton.mp hx
    exact valBounds_foldU (hcp := hcp) Fam eι Γ₀ gc G code letterOf snake hlt hb hd hstep hM hA hJ hM0 hcode hgcd
        hdmax hKf hleaf
      hall hKo hco hΓ hKv hcv hgcb hKe hκ hκ0 hv hv0 hEl hEl' hEn hEn' i s d .leaf ts ps hl hps hlet hlive hN hdk
  | i, s, d, .node ν [], ts, ps, hl, hps, hlet, hlive, hN, hdk, x, hx => by
    obtain rfl := List.mem_singleton.mp hx
    exact valBounds_foldU (hcp := hcp) Fam eι Γ₀ gc G code letterOf snake hlt hb hd hstep hM hA hJ hM0 hcode hgcd
        hdmax hKf hleaf
      hall hKo hco hΓ hKv hcv hgcb hKe hκ hκ0 hv hv0 hEl hEl' hEn hEn' i s d (.node ν []) ts ps hl hps hlet hlive hN hdk
  | i, s, d, .node ν [c], ts, ps, hl, hps, hlet, hlive, hN, hdk, x, hx => by
    have hlc : ts.length = c.leaves := by simpa [DTree.leaves, DTree.leavesL] using hl
    have htk : ts.take c.leaves = ts := List.take_of_length_le (by omega)
    have hpk : ps.take (countSome ts) = ps := List.take_of_length_le (by omega)
    have hlen := leaves_length_nestU_unary ν c ts ps
    have hσ := leaves_length_pos (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))
    have hword : (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word = ps := by
      rw [htk, hpk]
      exact DTree.word_nestU c ts ps hlc hps
    have hdE : R.dEdgeDim ((R.dOutputs ν).headD none) ≤ (R.dimMax dmax + 1) ^ R.lenMax :=
      dim_le_pow hdmax _ _ one_le_lenMax
    have hlet' : ∀ q (hq : q < (ps.take (countSome (ts.take c.leaves))).length),
        letterOf (G (s + q)) = some (ps.take (countSome (ts.take c.leaves)))[q] := by
      rw [htk, hpk]
      exact hlet
    have hlive' : (Fam.F i).LiveWord (ps.take (countSome (ts.take c.leaves))) := by
      rw [htk, hpk]
      exact hlive
    have hgr : V.GoodNode Fam eι Γ₀ G D₀ B₀ Tw E ((R.dimMax dmax + 1) ^ R.lenMax)
        (nextMember Fam i (ITree.leaf ([] : List (Fin V.pieces))).word)
        (s + (ITree.leaf ([] : List (Fin V.pieces))).word.length)
        (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))
        (V.foldU Fam eι Γ₀ gc i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
          (ps.take (countSome (ts.take c.leaves))))
        (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
          (ps.take (countSome (ts.take c.leaves)))) := by
      have e1 : nextMember Fam i (ITree.leaf ([] : List (Fin V.pieces))).word = i := nextMember_nil Fam hstep i
      rw [e1]
      exact good_foldU Fam eι Γ₀ gc hlt hstep hM hM0 G code hcode letterOf hgcd hdmax hall hκ hκ0 hv hv0 hEl hEl' hEn
        hEn' i s _ c _ _ (by rw [htk]; exact hlc) (by rw [htk, hpk]; exact hps) hlet'
        hlive' hdE
    have hgl := good_leafU Fam eι Γ₀ (D₀ := D₀) (B₀ := B₀) (Tw := Tw) (kmax := (R.dimMax dmax + 1) ^ R.lenMax) G
      hdmax hκ hκ0 hv hv0 hEl hEl' hM hM0 i s (U := []) (Nat.zero_le 1) 1 (Nat.one_le_pow _ _ (Nat.succ_pos _))
      (fun _ q => R.regAt R.unit q) fun _ q => ⟨1, R.one_mem_coeffVals laws, _, R.regAt_unit_mem laws q,
        (one_mul _).symm⟩
    have hwn : (ITree.node (ITree.leaf ([] : List (Fin V.pieces)))
        (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))).word = ps := by
      rw [show (ITree.node (ITree.leaf ([] : List (Fin V.pieces)))
        (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))).word =
          [] ++ (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word from rfl,
        List.nil_append, hword]
    refine (evals_node_step (hcp := hcp) Fam eι Γ₀ gc G code letterOf snake hlt hb hd hstep hM hA hJ hM0 hcode hgcd
        hdmax hKf hleaf
      hall hKo hco hΓ hKv hcv hgcb hKe hκ hκ0 hEn hEn' i i s (V.leafU Fam eι Γ₀ i [] 1 fun _ q => R.regAt R.unit q)
      _ (.leaf [] 1 fun _ q => R.regAt R.unit q) _ d 1 _ (fun e _ b₂ => R.dCoeff laws ν e [b₂]) rfl
      (dim_trackU _ _ _ _) hdk (fun e _ b₂ => R.dCoeff_mem laws ν e [b₂]) _ _ rfl
      (jvU_eval Fam eι Γ₀ gc R.conj (Fintype.card R.Reg) i s _ c _ _ (by rw [htk]; exact hlc)
        (by rw [htk, hpk]; exact hps)) hgl hgr (classLetters_of_eq G letterOf s hwn hlet)
      (by rw [hwn]; exact hlive) hN ?_ ?_).1 x hx
    · intro y hy
      obtain rfl := List.mem_singleton.mp hy
      exact valBounds_of_good (hcp := hcp) Fam eι Γ₀ gc snake hlt hb hd hM hA hJ G hdmax hKf hleaf hall hKo hco hΓ
          hKv hcv hgcb hKe
        hgl (by rw [ITree.leaves, List.length_singleton]; omega) (fun a => Fin.elim0 a) (VerComp.liveWord_nil _)
    · exact evals_jvU (hcp := hcp) i s _ c _ _ (by rw [htk]; exact hlc) (by rw [htk, hpk]; exact hps) hlet' hlive'
        (by omega)
        hdE
  | i, s, d, .node ν (c₁ :: c₂ :: cs), ts, ps, hl, hps, hlet, hlive, hN, hdk, x, hx => by
    have hlsum : ts.length = c₁.leaves + DTree.leavesL (c₂ :: cs) := by
      simpa [DTree.leaves, DTree.leavesL] using hl
    have hsplit := DTree.countSome_take_add_drop ts c₁.leaves
    have htl₁ : (ts.take c₁.leaves).length = c₁.leaves := by simp; omega
    have hpl₁ : (ps.take (countSome (ts.take c₁.leaves))).length = countSome (ts.take c₁.leaves) := by
      simp; omega
    have hword₁ : (DTree.nestU c₁ (ts.take c₁.leaves) (ps.take (countSome (ts.take c₁.leaves)))).word =
        ps.take (countSome (ts.take c₁.leaves)) := DTree.word_nestU c₁ _ _ htl₁ hpl₁
    have hlive₁ : (Fam.F i).LiveWord (ps.take (countSome (ts.take c₁.leaves))) :=
      fun p hp => hlive p (List.mem_of_mem_take hp)
    have hlet₁ : ∀ q (hq : q < (ps.take (countSome (ts.take c₁.leaves))).length),
        letterOf (G (s + q)) = some (ps.take (countSome (ts.take c₁.leaves)))[q] := fun q hq => by
      rw [List.getElem_take]
      exact hlet q (by simp at hq; omega)
    have hlen := R.length_dOutputs_le ν
    have hN₁ : (DTree.nestU c₁ (ts.take c₁.leaves) (ps.take (countSome (ts.take c₁.leaves)))).leaves.length ≤ N :=
      (leaves_length_le_foldl _ _).trans hN
    have hdE : R.dEdgeDim ((R.dOutputs ν).headD none) ≤ (R.dimMax dmax + 1) ^ R.lenMax :=
      dim_le_pow hdmax _ _ one_le_lenMax
    have hk₀ : R.dEdgeDim ((R.dOutputs ν).headD none) ≤
        (R.dimMax dmax + 1) ^ (R.lenMax - (R.dOutputs ν).tail.length) := by
      rcases hR : R.dOutputs ν with _ | ⟨o, os⟩
      · exact Nat.one_le_pow _ _ (Nat.succ_pos _)
      · rw [hR] at hlen
        simp only [List.length_cons] at hlen
        simp only [List.headD_cons, List.tail_cons]
        exact dim_le_pow hdmax _ _ (by omega)
    exact evals_combJvU (hcp := hcp) i s ν d (c₂ :: cs) (R.dOutputs ν).tail (ts.drop c₁.leaves)
      (ps.drop (countSome (ts.take c₁.leaves))) [R.dEdgeDim ((R.dOutputs ν).headD none)]
      (V.jvU Fam eι Γ₀ gc i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves))))
      (R.dEdgeDim ((R.dOutputs ν).headD none)) (ps.take (countSome (ts.take c₁.leaves)))
      (DTree.nestU c₁ (ts.take c₁.leaves) (ps.take (countSome (ts.take c₁.leaves))))
      (V.foldU Fam eι Γ₀ gc i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves))))
      (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves))))
      (evals_jvU (hcp := hcp) i s _ c₁ _ _ htl₁ hpl₁ hlet₁ hlive₁ hN₁ hdE)
      (jvU_eval Fam eι Γ₀ gc R.conj (Fintype.card R.Reg) i s _ c₁ _ _ htl₁ hpl₁) (dim_trackU _ _ _ _) hword₁.symm
      (good_foldU Fam eι Γ₀ gc hlt hstep hM hM0 G code hcode letterOf hgcd hdmax hall hκ hκ0 hv hv0 hEl hEl' hEn hEn'
        i s _ c₁ _ _ htl₁ hpl₁ hlet₁ hlive₁ hdE)
      (List.cons_ne_nil _ _) (by simp; omega) (by simp; omega)
      (classLetters_of_eq G letterOf s (by rw [hword₁, List.take_append_drop]) hlet)
      (by rw [hword₁, List.take_append_drop]; exact hlive) hN hdk (by rw [List.length_tail]; omega) hk₀ x hx
/-- **Every value of the comb of the tree of the fold has the bounds of `ValBounds`.** -/
theorem evals_combJvU (hcp : Fam.ClassParity) : ∀ (i : Fam.ι) (s : ℕ) (ν : DNode R) (d : ℕ) (cs : List (DTree (DNode
    R)))
    (outs : List (Option (Option (Fin R.letters)))) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces))
    (dimsRev : List ℕ) (acc : JVTreeX L.K (ℕ × List (ℕ × ℕ))) (kacc : ℕ) (wacc : List (Fin V.pieces))
    (tacc : ITree V.pieces) (accF : V.FoldTree tacc.word) (accT : V.VTrack tacc),
    (∀ x ∈ acc.evals (P := recPres L) R.conj (Fintype.card R.Reg) (V.keyExt M), VB x) →
    acc.eval (P := recPres L) R.conj (Fintype.card R.Reg) (V.keyExt M) =
      (accF.toJV.eval (recPres L) R.conj (Fintype.card R.Reg), V.extU Fam eι gc i s tacc.word) →
    accT.dim = kacc → wacc = tacc.word →
    V.GoodNode Fam eι Γ₀ G D₀ B₀ Tw E ((R.dimMax dmax + 1) ^ R.lenMax) i s tacc accF accT →
    cs ≠ [] → ts.length = DTree.leavesL cs → ps.length = countSome ts →
    (∀ q (hq : q < (tacc.word ++ ps).length), letterOf (G (s + q)) = some (tacc.word ++ ps)[q]) →
    (Fam.F i).LiveWord (tacc.word ++ ps) →
    (List.foldl ITree.node tacc (DTree.nestUL cs ts ps)).leaves.length ≤ N →
    d ≤ (R.dimMax dmax + 1) ^ R.lenMax → outs.length ≤ R.lenMax →
    kacc ≤ (R.dimMax dmax + 1) ^ (R.lenMax - outs.length) →
    ∀ x ∈ (V.combJvU Fam eι Γ₀ gc i s ν d dimsRev acc kacc wacc cs outs ts ps).evals (P := recPres L) R.conj
      (Fintype.card R.Reg) (V.keyExt M), VB x
  | _, _, _, _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hne, _, _, _, _, _, _, _, _, _, _ => absurd rfl hne
  | i, s, ν, d, [c], outs, ts, ps, dimsRev, acc, kacc, wacc, tacc, accF, accT, hevals, heval, hdim, hw, hgood, _,
      htl, hps, hlet, hlive, hN, hdk, _, _, x, hx => by
    subst hw
    have hlc : ts.length = c.leaves := by simpa [DTree.leavesL] using htl
    have htk : ts.take c.leaves = ts := List.take_of_length_le (by omega)
    have hpk : ps.take (countSome ts) = ps := List.take_of_length_le (by omega)
    have hword : (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word = ps := by
      rw [htk, hpk]
      exact DTree.word_nestU c ts ps hlc hps
    have hwn : (ITree.node tacc
        (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))).word = tacc.word ++ ps := by
      rw [show (ITree.node tacc (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))).word =
        tacc.word ++ (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word from rfl, hword]
    have hdE : R.dEdgeDim (outs.headD none) ≤ (R.dimMax dmax + 1) ^ R.lenMax := dim_le_pow hdmax _ _ one_le_lenMax
    have hlet' : ∀ q (hq : q < (ps.take (countSome (ts.take c.leaves))).length),
        letterOf (G (s + tacc.word.length + q)) = some (ps.take (countSome (ts.take c.leaves)))[q] := by
      rw [htk, hpk]
      exact classLetters_drop G letterOf s tacc.word ps hlet
    have hlive' : (Fam.F (nextMember Fam i tacc.word)).LiveWord (ps.take (countSome (ts.take c.leaves))) := by
      rw [htk, hpk]
      exact liveWord_right_nextMember Fam hlt hstep i tacc.word ps hlive
    have hN' : (ITree.node tacc
        (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))).leaves.length ≤ N := hN
    have hNc : (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).leaves.length ≤ N := by
      rw [leaves_length_node] at hN'
      omega
    refine (evals_node_step (hcp := hcp) Fam eι Γ₀ gc G code letterOf snake hlt hb hd hstep hM hA hJ hM0 hcode hgcd
        hdmax hKf hleaf
      hall hKo hco hΓ hKv hcv hgcb hKe hκ hκ0 hEn hEn' i (nextMember Fam i tacc.word) s accF _ accT _ d kacc _
      (fun e b₁ b₂ => R.dCoeff laws ν e (mixDecodeRev (R.dEdgeDim (outs.headD none) :: dimsRev)
        (b₁ * R.dEdgeDim (outs.headD none) + b₂))) hdim (dim_trackU _ _ _ _) hdk
      (fun e _ _ => R.dCoeff_mem laws ν e _) acc _ heval
      (jvU_eval Fam eι Γ₀ gc R.conj (Fintype.card R.Reg) (nextMember Fam i tacc.word) (s + tacc.word.length) _ c _ _
        (by rw [htk]; exact hlc) (by rw [htk, hpk]; exact hps)) hgood
      (good_foldU Fam eι Γ₀ gc hlt hstep hM hM0 G code hcode letterOf hgcd hdmax hall hκ hκ0 hv hv0 hEl hEl' hEn hEn'
        (nextMember Fam i tacc.word) (s + tacc.word.length) _ c _ _ (by rw [htk]; exact hlc)
        (by rw [htk, hpk]; exact hps) hlet' hlive' hdE)
      (classLetters_of_eq G letterOf s hwn hlet) (by rw [hwn]; exact hlive) hN' hevals ?_).1 x hx
    exact evals_jvU (hcp := hcp) (nextMember Fam i tacc.word) (s + tacc.word.length) _ c _ _ (by rw [htk]; exact hlc)
      (by rw [htk, hpk]; exact hps) hlet' hlive' hNc hdE
  | i, s, ν, d, c :: c' :: cs, outs, ts, ps, dimsRev, acc, kacc, wacc, tacc, accF, accT, hevals, heval, hdim, hw,
      hgood, _, htl, hps, hlet, hlive, hN, hdk, hol, hk, x, hx => by
    subst hw
    have hlsum : ts.length = c.leaves + DTree.leavesL (c' :: cs) := by simpa [DTree.leavesL] using htl
    have hsplit := DTree.countSome_take_add_drop ts c.leaves
    have htl₁ : (ts.take c.leaves).length = c.leaves := by simp; omega
    have hpl₁ : (ps.take (countSome (ts.take c.leaves))).length = countSome (ts.take c.leaves) := by
      simp; omega
    have hword₁ : (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word =
        ps.take (countSome (ts.take c.leaves)) := DTree.word_nestU c _ _ htl₁ hpl₁
    have hjoinword : (ITree.node tacc
        (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))).word =
          tacc.word ++ ps.take (countSome (ts.take c.leaves)) := by
      rw [show (ITree.node tacc (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))).word =
        tacc.word ++ (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word from rfl,
        hword₁]
    have hall' : tacc.word ++ ps = (tacc.word ++ ps.take (countSome (ts.take c.leaves))) ++
        ps.drop (countSome (ts.take c.leaves)) := by
      rw [List.append_assoc, List.take_append_drop]
    have hlive₁ : (Fam.F i).LiveWord (tacc.word ++ ps.take (countSome (ts.take c.leaves))) := fun p hp =>
      hlive p (by rw [hall']; exact List.mem_append_left _ hp)
    have hlet₁ := classLetters_drop G letterOf s tacc.word _
      (classLetters_take G letterOf s tacc.word ps (countSome (ts.take c.leaves)) hlet)
    have hlive₂ := liveWord_right_nextMember Fam hlt hstep i tacc.word _ hlive₁
    have hdE : R.dEdgeDim (outs.headD none) ≤ (R.dimMax dmax + 1) ^ R.lenMax := dim_le_pow hdmax _ _ one_le_lenMax
    have hpow : (R.dimMax dmax + 1) ^ (R.lenMax - outs.length) ≤ (R.dimMax dmax + 1) ^ R.lenMax :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le _ _)
    have hnext : kacc * R.dEdgeDim (outs.headD none) ≤ (R.dimMax dmax + 1) ^ (R.lenMax - outs.tail.length) := by
      rcases outs with _ | ⟨o, os⟩
      · simp only [List.headD_nil, List.tail_nil, RecordDatum.dEdgeDim, Nat.mul_one]
        exact hk
      · simp only [List.headD_cons, List.tail_cons]
        simp only [List.length_cons] at hol hk
        have he : R.lenMax - os.length = R.lenMax - (os.length + 1) + 1 := by omega
        rw [he, pow_succ]
        exact Nat.mul_le_mul hk ((R.dEdgeDim_le hdmax o).trans (Nat.lt_succ_self _).le)
    have hpow' : (R.dimMax dmax + 1) ^ (R.lenMax - outs.tail.length) ≤ (R.dimMax dmax + 1) ^ R.lenMax :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le _ _)
    have hNj : (ITree.node tacc
        (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))).leaves.length ≤ N :=
      (leaves_length_le_foldl _ _).trans hN
    have hNc : (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).leaves.length ≤ N := by
      have := hNj
      rw [leaves_length_node] at this
      omega
    have hstepn := evals_node_step (hcp := hcp) Fam eι Γ₀ gc G code letterOf snake hlt hb hd hstep hM hA hJ hM0 hcode
        hgcd hdmax hKf
      hleaf hall hKo hco hΓ hKv hcv hgcb hKe hκ hκ0 hEn hEn' i (nextMember Fam i tacc.word) s accF
      (V.foldU Fam eι Γ₀ gc (nextMember Fam i tacc.word) (s + tacc.word.length) (R.dEdgeDim (outs.headD none)) c
        (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))) accT
      (V.trackU (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))
      (kacc * R.dEdgeDim (outs.headD none)) kacc (R.dEdgeDim (outs.headD none))
      (fun i' b₁ b₂ => if i' = b₁ * R.dEdgeDim (outs.headD none) + b₂ then 1 else 0) hdim (dim_trackU _ _ _ _)
      (hnext.trans hpow') (fun i' b₁ b₂ => by
        split_ifs
        · exact R.one_mem_coeffVals laws
        · exact R.zero_mem_coeffVals laws) acc
      (V.jvU Fam eι Γ₀ gc (nextMember Fam i tacc.word) (s + tacc.word.length) (R.dEdgeDim (outs.headD none)) c
        (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))) heval
      (jvU_eval Fam eι Γ₀ gc R.conj (Fintype.card R.Reg) (nextMember Fam i tacc.word) (s + tacc.word.length)
        (R.dEdgeDim (outs.headD none)) c _ _ htl₁ hpl₁) hgood
      (good_foldU Fam eι Γ₀ gc hlt hstep hM hM0 G code hcode letterOf hgcd hdmax hall hκ hκ0 hv hv0 hEl hEl' hEn hEn'
        (nextMember Fam i tacc.word) (s + tacc.word.length) _ c _ _ htl₁ hpl₁ hlet₁
        hlive₂ hdE)
      (classLetters_of_eq G letterOf s hjoinword (classLetters_take G letterOf s tacc.word ps _ hlet))
      (by rw [hjoinword]; exact hlive₁) hNj hevals
      (evals_jvU (hcp := hcp) (nextMember Fam i tacc.word) (s + tacc.word.length) _ c _ _ htl₁ hpl₁ hlet₁ hlive₂ hNc
          hdE)
    exact evals_combJvU (hcp := hcp) i s ν d (c' :: cs) outs.tail (ts.drop c.leaves) (ps.drop (countSome (ts.take
        c.leaves)))
      (R.dEdgeDim (outs.headD none) :: dimsRev) _ (kacc * R.dEdgeDim (outs.headD none))
      (tacc.word ++ ps.take (countSome (ts.take c.leaves)))
      (ITree.node tacc (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))) _ _ hstepn.1
      (eval_nodeU Fam eι Γ₀ gc R.conj (Fintype.card R.Reg) i (nextMember Fam i tacc.word) s accF
        (V.foldU Fam eι Γ₀ gc (nextMember Fam i tacc.word) (s + tacc.word.length) (R.dEdgeDim (outs.headD none)) c
          (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))) accT
        (V.trackU (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))
        (kacc * R.dEdgeDim (outs.headD none)) kacc (R.dEdgeDim (outs.headD none))
        (fun i' b₁ b₂ => if i' = b₁ * R.dEdgeDim (outs.headD none) + b₂ then 1 else 0) hdim (dim_trackU _ _ _ _) _ _
        heval (jvU_eval Fam eι Γ₀ gc R.conj (Fintype.card R.Reg) (nextMember Fam i tacc.word) (s + tacc.word.length)
          (R.dEdgeDim (outs.headD none)) c _ _ htl₁ hpl₁))
      rfl hjoinword.symm hstepn.2 (List.cons_ne_nil _ _) (by simp; omega) (by simp; omega)
      (classLetters_of_eq G letterOf s (by rw [hjoinword, ← hall']) hlet)
      (by rw [hjoinword, ← hall']; exact hlive) hN hdk (by rw [List.length_tail]; omega) hnext x hx
end

end Mutual

end Evals

/-! ## The cap of the tree of the fold -/

section Cap

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

mutual
/-- **The tree of the fold has at least as many nodes as its tree of intervals has leaves.** -/
theorem leaves_le_size_jvU : ∀ (i : Fam.ι) (s d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters)))
    (ps : List (Fin V.pieces)), (DTree.nestU T ts ps).leaves.length ≤ (V.jvU Fam eι Γ₀ gc i s d T ts ps).size
  | _, _, _, .leaf, _, _ => le_rfl
  | _, _, _, .node _ [], _, _ => le_rfl
  | i, s, _, .node ν [c], ts, ps => by
    have h := leaves_le_size_jvU i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
      (ps.take (countSome (ts.take c.leaves)))
    rw [leaves_length_nestU_unary]
    show _ ≤ 1 + (V.jvU Fam eι Γ₀ gc i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
      (ps.take (countSome (ts.take c.leaves)))).size + 1
    omega
  | i, s, d, .node ν (c₁ :: c₂ :: cs), ts, ps =>
    leaves_le_size_combJvU i s ν d (c₂ :: cs) (R.dOutputs ν).tail (ts.drop c₁.leaves)
      (ps.drop (countSome (ts.take c₁.leaves))) [R.dEdgeDim ((R.dOutputs ν).headD none)] _
      (R.dEdgeDim ((R.dOutputs ν).headD none)) (ps.take (countSome (ts.take c₁.leaves)))
      (DTree.nestU c₁ (ts.take c₁.leaves) (ps.take (countSome (ts.take c₁.leaves))))
      (leaves_le_size_jvU i s _ c₁ _ _)
/-- **The comb of the tree of the fold has at least as many nodes as its tree of intervals has leaves.** -/
theorem leaves_le_size_combJvU : ∀ (i : Fam.ι) (s : ℕ) (ν : DNode R) (d : ℕ) (cs : List (DTree (DNode R)))
    (outs : List (Option (Option (Fin R.letters)))) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces))
    (dimsRev : List ℕ) (acc : JVTreeX L.K (ℕ × List (ℕ × ℕ))) (kacc : ℕ) (wacc : List (Fin V.pieces))
    (tacc : ITree V.pieces), tacc.leaves.length ≤ acc.size →
    (List.foldl ITree.node tacc (DTree.nestUL cs ts ps)).leaves.length ≤
      (V.combJvU Fam eι Γ₀ gc i s ν d dimsRev acc kacc wacc cs outs ts ps).size
  | _, _, _, _, [], _, _, _, _, _, _, _, _, h => h
  | i, s, _, _, [c], outs, ts, ps, _, acc, _, wacc, tacc, h => by
    have h' := leaves_le_size_jvU (nextMember Fam i wacc) (s + wacc.length) (R.dEdgeDim (outs.headD none)) c
      (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))
    show (ITree.node tacc _).leaves.length ≤ acc.size + (V.jvU Fam eι Γ₀ gc (nextMember Fam i wacc) (s + wacc.length)
      (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).size + 1
    rw [leaves_length_node]
    omega
  | i, s, ν, d, c :: c' :: cs, outs, ts, ps, dimsRev, acc, kacc, wacc, tacc, h =>
    leaves_le_size_combJvU i s ν d (c' :: cs) outs.tail (ts.drop c.leaves) (ps.drop (countSome (ts.take c.leaves)))
      (R.dEdgeDim (outs.headD none) :: dimsRev) _ (kacc * R.dEdgeDim (outs.headD none))
      (wacc ++ ps.take (countSome (ts.take c.leaves)))
      (ITree.node tacc (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))) (by
        have h' := leaves_le_size_jvU (nextMember Fam i wacc) (s + wacc.length) (R.dEdgeDim (outs.headD none)) c
          (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))
        show (ITree.node tacc _).leaves.length ≤ acc.size + (V.jvU Fam eι Γ₀ gc (nextMember Fam i wacc)
          (s + wacc.length) (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves)
            (ps.take (countSome (ts.take c.leaves)))).size + 1
        rw [leaves_length_node]
        omega)
end

/-- **The cap of the fold of the tree of intervals of a tree state** (Section 15): there is `K`,
fixed by the class type `C` and the bound `cg` of the class codes and not by the class map, such that, for every
tree whose word of pieces is live at its member, every value of its tree of the fold has encoded size at most
`K (n + 1)^K`, `n` the number of nodes of the tree of the fold. -/
theorem exists_cap_jvU (hcp : Fam.ClassParity) (snake : R.Snake) (hlt : Fam.LiveTransports) (hb : R.StandardBends)
    {dspin : ℕ}
    (hd : ∀ a, V.spin a ≤ dspin)
    (hstep : Fam.Stepwise) (hM : ∀ i, (V.memberOf Fam i).ActMul) (hA : ∀ i, (V.memberOf Fam i).ActAdj)
    (hJ : ∀ (i : Fam.ι) (A : List (Fin V.pieces)) (C : Type) [DecidableEq C] (cls : Fin A.length → C)
      (D : (V.memberOf Fam i).NMor [] A),
      D.ω = opCoords (V := (V.memberOf Fam i).toShared) A ((V.memberOf Fam i).classAverageOp A cls) →
        ocomp laws (pieceProj laws V.reader (Fam.F i).comp A) (act laws V.pass A D.1) = act laws V.pass A D.1)
    (hM0 : 0 < M) (C : Type) [Fintype C] [DecidableEq C] {dmax cg : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax) :
    ∃ K : ℕ, ∀ (gc : ℕ → ℕ) (G : ℕ → C) (code : C → ℕ), Function.Injective code →
      ∀ (letterOf : C → Option (Fin V.pieces)), gc = code ∘ G → (∀ k, gc k ≤ cg) →
      ∀ (i : Fam.ι) (d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)),
      ts.length = T.leaves → ps.length = countSome ts →
      (∀ q (hq : q < ps.length), letterOf (G q) = some ps[q]) → (Fam.F i).LiveWord ps →
      d ≤ (R.dimMax dmax + 1) ^ R.lenMax →
      ∀ x ∈ (V.jvU Fam eι Γ₀ gc i 0 d T ts ps).evals (P := recPres L) R.conj (Fintype.card R.Reg) (V.keyExt M),
        (valXBits (recPres L) (V.keyExt M)).size x ≤ K * ((V.jvU Fam eι Γ₀ gc i 0 d T ts ps).size + 1) ^ K := by
  classical
  obtain ⟨D₀, B₀, hD₀, hleafK⟩ := exists_leafKeys_bound Fam eι
  obtain ⟨Tw, hTw⟩ : ∃ Tw, Tw = Fintype.card R.Reg * V.winBound + V.winBound + 1 := ⟨_, rfl⟩
  have hall : ∀ t : ITree V.pieces, t.SmallLeaves → ∀ X ∈ V.allKeysOf Fam eι t,
      KeyBounded D₀ B₀ Tw t.leaves.length X :=
    fun t ht => allKeysOf_bounded Fam eι hD₀ (by omega) (by omega) (by omega) hleafK t ht
  obtain ⟨Dκ, Bκ, hκ0, hκ⟩ := R.exists_coeffVals_bound laws
  obtain ⟨Dv, Bv, hv0, hv⟩ := exists_posVec_bound (V := V.toShared)
  obtain ⟨Dl, Bl, hDl, hfaml⟩ := exists_leafFam_bound Fam eι
  obtain ⟨DΓ, BΓ, hDΓ, hΓb⟩ := exists_coordinateBound_fintype (P := recPres L)
    fun x : Fin (Γ₀ ++ lineUnits R).length × (R.Reg × Unit) × (R.Reg × Unit) =>
      (Γ₀ ++ lineUnits R).get x.1 x.2.1 x.2.2
  have hΓ : ∀ G' ∈ Γ₀ ++ lineUnits R, MatBound (recPres L) DΓ BΓ G' := by
    intro G' hG'
    obtain ⟨j, rfl⟩ := List.get_of_mem hG'
    exact ⟨hDΓ, fun p q => hΓb (j, p, q)⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Dκ * Dκ * sDen (recPres L) * Dv * sDen (recPres L) +
      R.dimMax dmax * ((recPres L).dimension * (recPres L).dimension * ((recPres L).dimension *
        (recPres L).dimension * Bκ * Bκ * sNum (recPres L)) * Bv * sNum (recPres L)) +
      Dκ * sDen (recPres L) * sDen (recPres L) +
      (R.dimMax dmax + 1) ^ R.lenMax * (R.dimMax dmax + 1) ^ R.lenMax * ((recPres L).dimension *
        (recPres L).dimension * (recPres L).dimension * (recPres L).dimension * Bκ * Fintype.card R.Reg *
          sNum (recPres L) * sNum (recPres L)) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := treeFoldX_cap_level hdmax (famConst L R D₀ B₀ Tw dmax + (Dl + Bl))
    (5 * Nat.size (heightBase L R D₀ B₀ Tw dmax))
    (M * (1 + Fintype.card R.Reg * Fintype.card R.Reg + (2 * V.pieces + 8 * V.pieces * V.winBound +
      32 * (1 + Fintype.card R.Reg * Fintype.card R.Reg) * V.pieces * V.winBound * V.winBound))) 3
    (7 * Nat.size (E + DΓ + BΓ + sDen (recPres L) + sNum (recPres L) + (recPres L).dimension +
      Fintype.card R.Reg + dmax + 2)) ((Γ₀ ++ lineUnits R).length * (R.dimMax dmax + 1) ^ R.lenMax)
    (Fintype.card R.Reg + dmax)
    (2 * natBitEncoding.size M + 2 * (2 * natBitEncoding.size V.pieces + natBitEncoding.size cg + 2) + 3)
    (Fintype.card R.Reg * (2 ^ Fintype.card C * Fintype.card R.Reg)) (dspin * Fintype.card C) R.conj
    (Fintype.card R.Reg) (V.keyExt M)
  refine ⟨K, fun gc G code hcode letterOf hgcd hgcb i d T ts ps hl hps hlet hlive hdk x hx =>
    hK _ _ (fun y hy => ?_) x hx⟩
  exact evals_jvU (hcp := hcp) Fam eι Γ₀ gc G code letterOf snake hlt hb hd hstep hM hA hJ hM0 hcode hgcd hdmax
    (Nat.le_add_right _ _)
    (fun i U x hx cls D hD => leafU_bound Fam eι hdmax hDl (Nat.le_add_left _ _) hfaml (Γ₀ ++ lineUnits R) i U x hx
      cls D hD) hall le_rfl
    (fun n => (Nat.mul_le_mul_left M (codeCount_le n)).trans (le_of_eq (by ring)))
    hΓ le_rfl le_rfl hgcb le_rfl hκ hκ0 hv hv0 (by omega) (by omega) (by omega) (by omega) i 0 d T ts ps hl hps
    (fun q hq => by rw [Nat.zero_add]; exact hlet q hq) hlive (leaves_le_size_jvU Fam eι Γ₀ gc i 0 d T ts ps) hdk
    y hy

end Cap

end VerificationData

end SymPlGH.Evaluation.Odd.Record

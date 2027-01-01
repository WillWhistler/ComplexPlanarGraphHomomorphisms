module

public import SymPlGH.Evaluation.Odd.Record.FoldXAt
public import SymPlGH.Evaluation.Odd.Record.FamLevelsAt
public import SymPlGH.Evaluation.Odd.Record.KeyLevelsAt
public import SymPlGH.Evaluation.Odd.Record.HeightCapXAt
public import SymPlGH.Evaluation.Odd.Record.Cap.CapU

/-!
# The cap of the tree of the fold of a tree state at the members of a family

Lemma 15.24 (all resulting bit lengths are polynomial), Lemma 15.17.

Every value of the tree of the fold of a tree state at the members of a family (`PhaseWire.jvU`) is the value of a
node of the tree with keys and vectors (`PhaseWire.foldU`, its joins `PhaseWire.joinU`, its leaves `PhaseWire.leafU`)
with its extra component. When the transport along the word is defined and the word is read at its member, every such
value has the bounds of `ValBounds` at the number of leaves of the node (`PhaseWire.evals_jvU`): the family of the node
is bounded at that level (`PhaseFamily.foldTree_eval_bounded`, the leaves bounded by finiteness over the members,
`PhaseWire.exists_leafFamAt_bound`), it has polynomially many members by the rank of the corner projection
(`PhaseComp.rank_stateMat_corner_poly`), its keys are keys of that level (`PhaseWire.keysAt_bounded_of_leaf`),
polynomially many (`PhaseAction.codeCount_le`), its vectors are those of a track of that level with boundedly many
vectors, its labels have bounded entries and its extra component has linear size (`PhaseWire.extAt_size_le`). The
facts used at one node are collected in `PhaseWire.GoodNode`, the bounds of one node in `PhaseWire.valBounds_of_good`.
The tree of the fold has at least as many nodes as its tree of intervals has leaves, so the cap of the fold at levels
bounds every value of the tree of the fold by `K (n + 1)^K`, `n` its number of nodes (`PhaseWire.exists_cap_jvU`).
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

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- A leaf label is among all the leaf labels. -/
theorem mem_leafAllLabels_of_mem_leafLabels {U : List (Fin V.pieces)} {ℓ : List (ℕ × ℕ)} (h : ℓ ∈ C.leafLabels U) :
    ℓ ∈ V.leafAllLabels U := by
  unfold leafLabels at h
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp h
  exact List.get_mem _ _

end PhaseComp

namespace PhaseFamily

variable {V : VerShared R laws} {A : PhaseAction V} {F : PhaseFamily A}

/-- **The right part of a word read at a member is read at the member reached after the left part**, when the
transport along the word is defined. -/
theorem liveWord_right_nextMember (hF : F.Laws) (hlive : F.LivePropagates) (i : F.ι) (P Q : List (Fin V.pieces))
    (hsome : (F.trm i (P ++ Q)).isSome) (h : (F.F i).LiveWord (P ++ Q)) : (F.F (F.nextMember i P)).LiveWord Q :=
  fun p hp => hlive i P (F.nextMember i P) (trm_left_of_isSome hF i P Q hsome) p (h p (List.mem_append_right P hp))

end PhaseFamily

namespace PhaseWire

open VerificationData (idCoeff codesAt famBounded_one_of dim_le_pow one_le_lenMax leaves_length_pos)
open VerShared (VTrack trackU combU leafAllLabels_entries leaves_length_nestU_unary leaves_length_node
  leaves_length_le_foldl cls_of_letters classLetters_of_eq classLetters_drop classLetters_take trackBounded_leaf
  trackBounded_node trackU_bounded vops_opBounded posDimU_le exists_posVec_bound dim_trackU)
open VerShared (opCoords classAverageOp)

variable {V : VerShared R laws} {A : PhaseAction V}

/-! ## The leaves -/

section Leaves

variable (Wa : PhaseWire A) (F : PhaseFamily A) {M : ℕ} (eι : F.ι ≃ Fin M)

include eι in
/-- **One coordinate bound of the families of the leaves at all members**: the families at every member of the flagged
labels of every member, on the words of at most one piece. -/
theorem exists_leafFamAt_bound : ∃ D B : ℕ, 0 < D ∧ ∀ (i j : F.ι) (U : List (Fin V.pieces)), U.length ≤ 1 →
    ∀ s, MatBound (recPres L) D B
      (PhaseComp.labelFamily U ((F.F i).pieceClassCorner U) ((F.F j).leafLabels U) s) := by
  classical
  have : Fintype F.ι := Fintype.ofEquiv (Fin M) eι.symm
  obtain ⟨D, B, hD, h⟩ := exists_coordinateBound_fintype (P := recPres L)
    fun x : (Σ ijo : F.ι × F.ι × Option (Fin V.pieces),
        Fin ((F.F ijo.2.1).leafLabels ijo.2.2.toList).length ×
          (R.Reg × WordIdx R.letterDim (ijo.2.2.toList.map V.base)) × (R.Reg × Unit)) =>
      PhaseComp.labelFamily x.1.2.2.toList ((F.F x.1.1).pieceClassCorner x.1.2.2.toList)
        ((F.F x.1.2.1).leafLabels x.1.2.2.toList) x.2.1 x.2.2.1 x.2.2.2
  refine ⟨D, B, hD, fun i j U hU s => ⟨hD, fun p q => ?_⟩⟩
  obtain ⟨o, rfl⟩ : ∃ o : Option (Fin V.pieces), U = o.toList := by
    match U, hU with
    | [], _ => exact ⟨none, rfl⟩
    | [a], _ => exact ⟨some a, rfl⟩
  exact h ⟨(i, j, o), s, p, q⟩

/-- **The leaves of the tree with keys and vectors at the members**: words of at most one piece with the values of a
leaf at a member. -/
def IsLeafAt (Γ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (U : List (Fin V.pieces)) (x : NodeVal L.K) :
    Prop :=
  U.length ≤ 1 ∧ ∃ (j : F.ι) (k : ℕ) (cf : ℕ → ℕ → L.K), x = Wa.leafValAt F Γ j U k cf

variable {Wa F}

/-- **The family of a leaf is of level `1`** at every member reading its word, and its labels have entries at most
`|R| + dmax`. -/
theorem leafAt_bound {D B Kf dmax : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax) (hD : 0 < D) (hKf : D + B ≤ Kf)
    (hfam : ∀ (i j : F.ι) (U : List (Fin V.pieces)), U.length ≤ 1 → ∀ s, MatBound (recPres L) D B
      (PhaseComp.labelFamily U ((F.F i).pieceClassCorner U) ((F.F j).leafLabels U) s))
    (Γ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) {Cl : Type} [Fintype Cl] [DecidableEq Cl] (i : F.ι)
    (U : List (Fin V.pieces)) (x : NodeVal L.K) (hx : Wa.IsLeafAt F Γ U x) (hl : (F.F i).LiveWord U)
    (cls : Fin U.length → Cl) (D' : (F.F i).NMor [] U) (hD' : D'.ω = opCoords U (V.classAverageOp U cls)) :
    U.length ≤ 1 ∧ FamBounded Kf 1 (PhaseComp.labelFamily U D' x.2.2) ∧
      ∀ ℓ ∈ x.2.2, ∀ p ∈ ℓ, p.1 ≤ Fintype.card R.Reg + dmax ∧ p.2 ≤ Fintype.card R.Reg + dmax := by
  obtain ⟨hU, j, k, cf, rfl⟩ := hx
  obtain rfl := (F.F i).eq_pieceClassCorner hU hl cls D' hD'
  exact ⟨hU, famBounded_one_of hD hKf (hfam i j U hU),
    fun ℓ hℓ => leafAllLabels_entries hdmax (PhaseComp.mem_leafAllLabels_of_mem_leafLabels hℓ)⟩

end Leaves

/-! ## The levels, the keys and the leaves of the tree -/

section Fold

variable (Wa : PhaseWire A) (F : PhaseFamily A) (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

mutual
/-- **The number of leaves of the tree with keys is that of its tree of intervals.** -/
theorem leafCount_foldU : ∀ (i : F.ι) (s d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters)))
    (ps : List (Fin V.pieces)),
    (Wa.foldU F Γ₀ gc i s d T ts ps).leafCount = (DTree.nestU T ts ps).leaves.length
  | _, _, _, .leaf, _, _ => rfl
  | _, _, _, .node _ [], _, _ => rfl
  | i, s, _, .node ν [c], ts, ps =>
    (congrArg (fun n => 1 + n) (leafCount_foldU i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
      (ps.take (countSome (ts.take c.leaves))))).trans (leaves_length_nestU_unary ν c ts ps).symm
  | i, s, d, .node ν (c₁ :: c₂ :: cs), ts, ps =>
    leafCount_combFoldU i s ν d (c₂ :: cs) (R.dOutputs ν).tail (ts.drop c₁.leaves)
      (ps.drop (countSome (ts.take c₁.leaves))) [R.dEdgeDim ((R.dOutputs ν).headD none)] _
      (Wa.foldU F Γ₀ gc i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves))))
      (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves)))) _ (leafCount_foldU _ _ _ c₁ _ _)
/-- **The number of leaves of the comb of the children of a node.** -/
theorem leafCount_combFoldU : ∀ (i : F.ι) (s : ℕ) (ν : DNode R) (d : ℕ) (cs : List (DTree (DNode R)))
    (outs : List (Option (Option (Fin R.letters)))) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces))
    (dimsRev : List ℕ) (tacc : ITree V.pieces) (accF : V.FoldTree tacc.word) (accT : VTrack (V := V) tacc)
    (kacc : ℕ), accF.leafCount = tacc.leaves.length →
    (Wa.combFoldU F Γ₀ gc i s ν d dimsRev accF accT kacc cs outs ts ps).leafCount =
      (List.foldl ITree.node tacc (DTree.nestUL cs ts ps)).leaves.length
  | _, _, _, _, [], _, _, _, _, _, _, _, _, h => h
  | i, s, _, _, [c], outs, ts, ps, _, tacc, accF, _, _, h =>
    (congrArg (fun n => accF.leafCount + n) (leafCount_foldU (F.nextMember i tacc.word) (s + tacc.word.length)
      (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))).trans
      ((congrArg (· + _) h).trans (leaves_length_node _ _).symm)
  | i, s, ν, d, c :: c' :: cs, outs, ts, ps, dimsRev, tacc, accF, _, _, h =>
    leafCount_combFoldU i s ν d (c' :: cs) outs.tail (ts.drop c.leaves) (ps.drop (countSome (ts.take c.leaves)))
      (R.dEdgeDim (outs.headD none) :: dimsRev)
      (ITree.node tacc (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))) _ _ _
      ((congrArg (fun n => accF.leafCount + n) (leafCount_foldU (F.nextMember i tacc.word)
        (s + tacc.word.length) (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves)
        (ps.take (countSome (ts.take c.leaves))))).trans ((congrArg (· + _) h).trans (leaves_length_node _ _).symm))
end

variable {Wa F Γ₀ gc} in
/-- The keys of a join of the tree with keys are keys of its level, when the transport along its word is defined. -/
theorem keysAt_joinU {D₀ B₀ Tw : ℕ}
    (hall : ∀ (t : ITree V.pieces) (i : F.ι), t.SmallLeaves → (F.trm i t.word).isSome →
      ∀ X ∈ Wa.keysAt F i t, KeyBounded D₀ B₀ Tw t.leaves.length X)
    (i : F.ι) (s : ℕ) {lt rt : ITree V.pieces} (lF : V.FoldTree lt.word) (rF : V.FoldTree rt.word)
    (a : VTrack (V := V) lt) (b : VTrack (V := V) rt) (k : ℕ) (κ : ℕ → ℕ → ℕ → L.K) (hsl : lt.SmallLeaves)
    (hsr : rt.SmallLeaves) (hcl : lF.leafCount = lt.leaves.length) (hcr : rF.leafCount = rt.leaves.length)
    (hkl : lF.KeysAt D₀ B₀ Tw) (hkr : rF.KeysAt D₀ B₀ Tw) (hsome : (F.trm i (ITree.node lt rt).word).isSome) :
    (Wa.joinU F Γ₀ gc i s lF rF a b k κ).KeysAt D₀ B₀ Tw := by
  refine ⟨fun X hX => ?_, hkl, hkr⟩
  have h := hall (.node lt rt) i ⟨hsl, hsr⟩ hsome X hX
  rw [leaves_length_node, ← hcl, ← hcr] at h
  exact h

mutual
/-- **The keys of every join of the tree with keys are keys of its level**, when the transport along its word is
defined. -/
theorem keysAt_foldU (hF : F.Laws) {D₀ B₀ Tw : ℕ}
    (hall : ∀ (t : ITree V.pieces) (i : F.ι), t.SmallLeaves → (F.trm i t.word).isSome →
      ∀ X ∈ Wa.keysAt F i t, KeyBounded D₀ B₀ Tw t.leaves.length X) :
    ∀ (i : F.ι) (s d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)),
    ts.length = T.leaves → ps.length = countSome ts → (F.trm i ps).isSome →
    (Wa.foldU F Γ₀ gc i s d T ts ps).KeysAt D₀ B₀ Tw
  | _, _, _, .leaf, _, _, _, _, _ => trivial
  | _, _, _, .node _ [], _, _, _, _, _ => trivial
  | i, s, d, .node ν [c], ts, ps, hl, hps, hsome => by
    have hlc : ts.length = c.leaves := by simpa [DTree.leaves, DTree.leavesL] using hl
    have htk : ts.take c.leaves = ts := List.take_of_length_le (by omega)
    have hpk : ps.take (countSome ts) = ps := List.take_of_length_le (by omega)
    have hword : (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word = ps := by
      rw [htk, hpk]
      exact DTree.word_nestU c ts ps hlc hps
    have hwn : (ITree.node (ITree.leaf ([] : List (Fin V.pieces)))
        (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))).word = ps := by
      rw [show (ITree.node (ITree.leaf ([] : List (Fin V.pieces)))
        (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))).word =
          [] ++ (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word from rfl,
        List.nil_append, hword]
    exact keysAt_joinU hall i s _ _ _ _ d _ (by exact Nat.zero_le 1) (DTree.smallLeaves_nestU c _ _) rfl
      (leafCount_foldU Wa F Γ₀ gc i s _ c _ _) trivial
      (keysAt_foldU hF hall i s _ c _ _ (by rw [htk]; exact hlc) (by rw [htk, hpk]; exact hps)
        (by rw [htk, hpk]; exact hsome))
      (by rw [hwn]; exact hsome)
  | i, s, d, .node ν (c₁ :: c₂ :: cs), ts, ps, hl, hps, hsome => by
    have hlsum : ts.length = c₁.leaves + DTree.leavesL (c₂ :: cs) := by
      simpa [DTree.leaves, DTree.leavesL] using hl
    have hsplit := DTree.countSome_take_add_drop ts c₁.leaves
    have htl₁ : (ts.take c₁.leaves).length = c₁.leaves := by simp; omega
    have hpl₁ : (ps.take (countSome (ts.take c₁.leaves))).length = countSome (ts.take c₁.leaves) := by
      simp; omega
    have hword₁ : (DTree.nestU c₁ (ts.take c₁.leaves) (ps.take (countSome (ts.take c₁.leaves)))).word =
        ps.take (countSome (ts.take c₁.leaves)) := DTree.word_nestU c₁ _ _ htl₁ hpl₁
    have hsome₁ : (F.trm i (ps.take (countSome (ts.take c₁.leaves)))).isSome := by
      have h := PhaseFamily.trm_left_of_isSome hF i (ps.take (countSome (ts.take c₁.leaves)))
        (ps.drop (countSome (ts.take c₁.leaves))) (by rw [List.take_append_drop]; exact hsome)
      rw [h]
      rfl
    exact keysAt_combFoldU hF hall i s ν d (c₂ :: cs) (R.dOutputs ν).tail (ts.drop c₁.leaves)
      (ps.drop (countSome (ts.take c₁.leaves))) [R.dEdgeDim ((R.dOutputs ν).headD none)] _
      (Wa.foldU F Γ₀ gc i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves))))
      (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves)))) _ (DTree.smallLeaves_nestU c₁ _ _)
      (leafCount_foldU Wa F Γ₀ gc _ _ _ c₁ _ _) (keysAt_foldU hF hall _ _ _ c₁ _ _ htl₁ hpl₁ hsome₁)
      (by simp; omega) (by simp; omega) (by rw [hword₁, List.take_append_drop]; exact hsome)
/-- **The keys of every join of the comb of the children of a node are keys of its level.** -/
theorem keysAt_combFoldU (hF : F.Laws) {D₀ B₀ Tw : ℕ}
    (hall : ∀ (t : ITree V.pieces) (i : F.ι), t.SmallLeaves → (F.trm i t.word).isSome →
      ∀ X ∈ Wa.keysAt F i t, KeyBounded D₀ B₀ Tw t.leaves.length X) :
    ∀ (i : F.ι) (s : ℕ) (ν : DNode R) (d : ℕ) (cs : List (DTree (DNode R)))
    (outs : List (Option (Option (Fin R.letters)))) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces))
    (dimsRev : List ℕ) (tacc : ITree V.pieces) (accF : V.FoldTree tacc.word) (accT : VTrack (V := V) tacc)
    (kacc : ℕ), tacc.SmallLeaves → accF.leafCount = tacc.leaves.length → accF.KeysAt D₀ B₀ Tw →
    ts.length = DTree.leavesL cs → ps.length = countSome ts → (F.trm i (tacc.word ++ ps)).isSome →
    (Wa.combFoldU F Γ₀ gc i s ν d dimsRev accF accT kacc cs outs ts ps).KeysAt D₀ B₀ Tw
  | _, _, _, _, [], _, _, _, _, _, _, _, _, _, _, h, _, _, _ => h
  | i, s, _, d, [c], outs, ts, ps, _, tacc, _, _, _, hs, hc, hk, htl, hps, hsome => by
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
    exact keysAt_joinU hall i s _ _ _ _ d _ hs (DTree.smallLeaves_nestU c _ _) hc
      (leafCount_foldU Wa F Γ₀ gc _ _ _ c _ _) hk
      (keysAt_foldU hF hall _ _ _ c _ _ (by rw [htk]; exact hlc) (by rw [htk, hpk]; exact hps)
        (by rw [htk, hpk]; exact PhaseFamily.trm_right_of_isSome hF i tacc.word ps hsome))
      (by rw [hwn]; exact hsome)
  | i, s, ν, d, c :: c' :: cs, outs, ts, ps, dimsRev, tacc, accF, _, _, hs, hc, hk, htl, hps, hsome => by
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
    have hsome₁ : (F.trm i (tacc.word ++ ps.take (countSome (ts.take c.leaves)))).isSome := by
      have h := PhaseFamily.trm_left_of_isSome hF i (tacc.word ++ ps.take (countSome (ts.take c.leaves)))
        (ps.drop (countSome (ts.take c.leaves))) (by rw [← hall']; exact hsome)
      rw [h]
      rfl
    have hkc := keysAt_foldU hF hall (F.nextMember i tacc.word) (s + tacc.word.length)
      (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))) htl₁ hpl₁
      (PhaseFamily.trm_right_of_isSome hF i tacc.word _ hsome₁)
    exact keysAt_combFoldU hF hall i s ν d (c' :: cs) outs.tail (ts.drop c.leaves)
      (ps.drop (countSome (ts.take c.leaves))) (R.dEdgeDim (outs.headD none) :: dimsRev)
      (ITree.node tacc (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))) _ _ _
      ⟨hs, DTree.smallLeaves_nestU c _ _⟩
      ((congrArg (fun n => accF.leafCount + n) (leafCount_foldU Wa F Γ₀ gc (F.nextMember i tacc.word)
        (s + tacc.word.length) (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves)
        (ps.take (countSome (ts.take c.leaves))))).trans ((congrArg (· + _) hc).trans (leaves_length_node _ _).symm))
      (keysAt_joinU hall i s _ _ _ _ _ _ hs (DTree.smallLeaves_nestU c _ _) hc
        (leafCount_foldU Wa F Γ₀ gc _ _ _ c _ _) hk hkc (by rw [hjoinword]; exact hsome₁))
      (by simp; omega) (by simp; omega) (by rw [hjoinword, ← hall']; exact hsome)
end

/-- The cap tree of a leaf of length at most `1` is a leaf, at the members of a family. -/
theorem isLeafAt_leafU (i : F.ι) {U : List (Fin V.pieces)} (hU : U.length ≤ 1) (k : ℕ) (cf : ℕ → ℕ → L.K) :
    (Wa.leafU F Γ₀ i U k cf).LeavesAt (Wa.IsLeafAt F (Γ₀ ++ lineUnits R)) :=
  ⟨hU, i, k, cf, rfl⟩

mutual
/-- **The leaves of the tree with keys are leaves of words of at most one piece.** -/
theorem leavesAt_foldU : ∀ (i : F.ι) (s d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters)))
    (ps : List (Fin V.pieces)),
    (Wa.foldU F Γ₀ gc i s d T ts ps).LeavesAt (Wa.IsLeafAt F (Γ₀ ++ lineUnits R))
  | i, _, d, .leaf, _, _ => isLeafAt_leafU Wa F Γ₀ i (by split_ifs <;> simp) d idCoeff
  | i, _, d, .node _ [], _, _ => isLeafAt_leafU Wa F Γ₀ i (U := []) (Nat.zero_le 1) d _
  | i, s, _, .node _ [c], _, _ =>
    ⟨isLeafAt_leafU Wa F Γ₀ i (U := []) (Nat.zero_le 1) 1 _, leavesAt_foldU i s _ c _ _⟩
  | i, s, d, .node ν (c₁ :: c₂ :: cs), ts, ps =>
    leavesAt_combFoldU i s ν d (c₂ :: cs) (R.dOutputs ν).tail (ts.drop c₁.leaves)
      (ps.drop (countSome (ts.take c₁.leaves))) [R.dEdgeDim ((R.dOutputs ν).headD none)] _
      (Wa.foldU F Γ₀ gc i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves))))
      (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves)))) _ (leavesAt_foldU _ _ _ c₁ _ _)
/-- **The leaves of the comb of the children of a node are leaves of words of at most one piece.** -/
theorem leavesAt_combFoldU : ∀ (i : F.ι) (s : ℕ) (ν : DNode R) (d : ℕ) (cs : List (DTree (DNode R)))
    (outs : List (Option (Option (Fin R.letters)))) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces))
    (dimsRev : List ℕ) (tacc : ITree V.pieces) (accF : V.FoldTree tacc.word) (accT : VTrack (V := V) tacc)
    (kacc : ℕ), accF.LeavesAt (Wa.IsLeafAt F (Γ₀ ++ lineUnits R)) →
    (Wa.combFoldU F Γ₀ gc i s ν d dimsRev accF accT kacc cs outs ts ps).LeavesAt
      (Wa.IsLeafAt F (Γ₀ ++ lineUnits R))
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

variable (Wa : PhaseWire A) (F : PhaseFamily A) {M : ℕ} (eι : F.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

/-- **The extra component of a node has size linear in the length of its word.** -/
theorem extAt_size_le {cg : ℕ} (hgc : ∀ k, gc k ≤ cg) (i : F.ι) (s : ℕ) (W : List (Fin V.pieces)) :
    (A.keyExtAt).bits.size (extAt F eι gc i s W) ≤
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

/-- **The facts of a node of the tree with keys used for its bounds**: valid at the member `i` for the class map at the
offset `s`, its subtree with the keys of the levels of its joins and the leaves of the tree with keys, as many leaves
as its tree of intervals `t`, the keys of `t` at `i`, the vectors of a track of the level of `t` with at most `kmax`
vectors, and leaves of at most one piece. -/
def GoodNode {Cl : Type} [Fintype Cl] [DecidableEq Cl] (G : ℕ → Cl) (D₀ B₀ Tw E kmax : ℕ) (i : F.ι) (s : ℕ)
    (t : ITree V.pieces) (τ : V.FoldTree t.word) (S : VTrack (V := V) t) : Prop :=
  PhaseFamily.FoldValid F i t.word (fun q => G (s + q.val)) τ ∧ τ.KeysAt D₀ B₀ Tw ∧
    τ.LeavesAt (Wa.IsLeafAt F (Γ₀ ++ lineUnits R)) ∧ τ.leafCount = t.leaves.length ∧
    τ.ops = Wa.keysAt F i t ∧ τ.vops = S.vops (Γ₀ ++ lineUnits R) ∧ V.TrackBounded E t.leaves.length S ∧
    S.dim ≤ kmax ∧ t.SmallLeaves

variable {Wa F eι Γ₀ gc}

/-- **The values of a node of the tree with keys have the bounds of `ValBounds` at its number of
leaves** (Lemma 15.24): for a node with the facts of `GoodNode` whose class map refines its pieces, the transport
along its word defined and its word read at its member. -/
theorem valBounds_of_good (hA : A.Laws) (hF : F.Laws) (hAL : ∀ i, (F.F i).ActionLaws) (hlive : F.LivePropagates)
    {dspin : ℕ} (hd : ∀ a, V.spin a ≤ dspin) {Cl : Type} [Fintype Cl] [DecidableEq Cl] (G : ℕ → Cl)
    {Kf D₀ B₀ Tw dmax Ko co Kv cv Ke E DΓ BΓ kmax cg N : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax)
    (hKf : famConst L R D₀ B₀ Tw dmax ≤ Kf)
    (hleaf : ∀ (i : F.ι) (U : List (Fin V.pieces)) (x : NodeVal L.K), Wa.IsLeafAt F (Γ₀ ++ lineUnits R) U x →
      (F.F i).LiveWord U → ∀ (cls : Fin U.length → Cl) (D : (F.F i).NMor [] U),
      D.ω = opCoords U (V.classAverageOp U cls) →
        U.length ≤ 1 ∧ FamBounded Kf 1 (PhaseComp.labelFamily U D x.2.2) ∧
          ∀ ℓ ∈ x.2.2, ∀ p ∈ ℓ, p.1 ≤ Fintype.card R.Reg + dmax ∧ p.2 ≤ Fintype.card R.Reg + dmax)
    (hall : ∀ (t : ITree V.pieces) (i : F.ι), t.SmallLeaves → (F.trm i t.word).isSome →
      ∀ X ∈ Wa.keysAt F i t, KeyBounded D₀ B₀ Tw t.leaves.length X)
    (hKo : 5 * Nat.size (heightBase L R D₀ B₀ Tw dmax) ≤ Ko) (hco : ∀ n, A.codeCount n ≤ co * (n + 1) ^ 3)
    (hΓ : ∀ G' ∈ Γ₀ ++ lineUnits R, MatBound (recPres L) DΓ BΓ G')
    (hKv : 7 * Nat.size (E + DΓ + BΓ + sDen (recPres L) + sNum (recPres L) + (recPres L).dimension +
      Fintype.card R.Reg + dmax + 2) ≤ Kv)
    (hcv : (Γ₀ ++ lineUnits R).length * kmax ≤ cv) (hgc : ∀ k, gc k ≤ cg)
    (hKe : 2 * natBitEncoding.size M + 2 * (2 * natBitEncoding.size V.pieces + natBitEncoding.size cg + 2) + 3 ≤ Ke)
    {i : F.ι} {s : ℕ} {t : ITree V.pieces} {τ : V.FoldTree t.word} {S : VTrack (V := V) t}
    (hg : Wa.GoodNode F Γ₀ G D₀ B₀ Tw E kmax i s t τ S) (hN : t.leaves.length ≤ N)
    (hcls : ∀ a b : Fin t.word.length, G (s + a.val) = G (s + b.val) → t.word.get a = t.word.get b)
    (hsome : (F.trm i t.word).isSome) (hlw : (F.F i).LiveWord t.word) :
    ValBounds R Kf Ko co 3 Kv cv (Fintype.card R.Reg + dmax) Ke
      (Fintype.card R.Reg * (2 ^ Fintype.card Cl * Fintype.card R.Reg)) (dspin * Fintype.card Cl) A.keyExtAt N
      (τ.toJV.eval (recPres L) R.conj (Fintype.card R.Reg), extAt F eι gc i s t.word) := by
  obtain ⟨hv, hkeys, hleaves, hcount, hops, hvops, hS, hdim, hsmall⟩ := hg
  obtain ⟨D, hD⟩ := PhaseComp.cornerFacts (C := F.F i) t.word Cl (fun q => G (s + q.val)) hcls hlw
  obtain ⟨labs, heval, hlen, hfam, hli, hσ, hfb, hent⟩ :=
    PhaseFamily.foldTree_eval_bounded hA hF hAL hlive hdmax hKf (Wa.IsLeafAt F (Γ₀ ++ lineUnits R)) hleaf hv hkeys
      hleaves hcls hlw D hD
  rw [hcount] at hσ hfb
  have hσ1 : 1 ≤ t.leaves.length := leaves_length_pos t
  refine ⟨t.leaves.length, t.word.map V.base, labs.length, PhaseComp.labelFamily t.word D labs, τ.ops,
    τ.vops, by rw [List.length_map]; exact hσ, hN, by simp only [heval], by simp only [heval],
    by simp only [heval], ?_, hfb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := card_le_mul_rank (PhaseComp.stateMat t.word D) (PhaseComp.labelFamily t.word D labs) hli
      fun j => (hfam.1 j).2
    have h2 := PhaseComp.rank_stateMat_corner_poly hA (hAL i) t.word hlw (fun q => G (s + q.val)) hcls D hD dspin
      fun j => hd _
    have hcard : Fintype.card (R.Reg × Unit) = Fintype.card R.Reg := by simp
    rw [hcard] at h1
    have hrk : (R.leftMul (F.F i).comp).rank ≤ Fintype.card R.Reg := Matrix.rank_le_card_width _
    have hℓ : t.word.length + 1 ≤ t.leaves.length + 1 := Nat.succ_le_succ hσ
    calc labs.length ≤ Fintype.card R.Reg * (PhaseComp.stateMat t.word D).rank := h1
      _ ≤ Fintype.card R.Reg * ((2 * (t.word.length + 1) ^ dspin) ^ Fintype.card Cl *
          (R.leftMul (F.F i).comp).rank) := Nat.mul_le_mul_left _ h2
      _ ≤ Fintype.card R.Reg * ((2 * (t.leaves.length + 1) ^ dspin) ^ Fintype.card Cl * Fintype.card R.Reg) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_left hℓ _)) _) hrk)
      _ = Fintype.card R.Reg * (2 ^ Fintype.card Cl * Fintype.card R.Reg) *
          (t.leaves.length + 1) ^ (dspin * Fintype.card Cl) := by
          simp only [mul_pow, ← pow_mul]
          ring
  · rw [hops]
    exact fun Y hY => (hall t i hsmall hsome Y hY).op_bounded hKo
  · rw [hops, length_keysAt_codeCount]
    exact (hco _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hσ) 3))
  · rw [hvops]
    exact vops_opBounded hdmax _ hΓ hKv S hS hσ1 hσ
  · rw [hvops, VTrack.length_vops]
    exact (Nat.mul_le_mul_left _ hdim).trans hcv
  · intro ℓ hℓ
    simp only [heval] at hℓ
    exact ⟨(hlen ℓ hℓ).le.trans (hσ.trans hN), hent ℓ hℓ⟩
  · refine (extAt_size_le F eι gc hgc i s t.word).trans ((Nat.mul_le_mul hKe (Nat.succ_le_succ (hσ.trans hN))).trans
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)))

end Bounds

/-! ## The facts of the nodes of the tree -/

section Nodes

variable {Wa : PhaseWire A} {F : PhaseFamily A} {Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)} {gc : ℕ → ℕ}

/-- **A leaf of the tree with keys has the facts of `GoodNode`.** -/
theorem good_leafU (hA : A.Laws) (hAL : ∀ i, (F.F i).ActionLaws) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (G : ℕ → Cl) {D₀ B₀ Tw E kmax Dκ Bκ Dv Bv dmax : ℕ}
    (hdmax : ∀ a, R.letterDim a ≤ dmax) (hκ : ∀ x ∈ R.coeffVals laws, (recPres L).CoordinateBound Dκ Bκ x)
    (hκ0 : 0 < Dκ) (hv : ∀ (U : List (Fin V.pieces)) q, MatBound (recPres L) Dv Bv (V.posVec U q)) (hv0 : 0 < Dv)
    (hEl : Dκ * Dκ * sDen (recPres L) * Dv * sDen (recPres L) ≤ E)
    (hEl' : R.dimMax dmax * ((recPres L).dimension * (recPres L).dimension * ((recPres L).dimension *
      (recPres L).dimension * Bκ * Bκ * sNum (recPres L)) * Bv * sNum (recPres L)) ≤ E)
    (i : F.ι) (s : ℕ) {U : List (Fin V.pieces)} (hU : U.length ≤ 1) (k : ℕ) (hk : k ≤ kmax) (cf : ℕ → ℕ → L.K)
    (hcf : ∀ e q, ∃ x ∈ R.coeffVals laws, ∃ y ∈ R.coeffVals laws, cf e q = x * y) :
    Wa.GoodNode F Γ₀ G D₀ B₀ Tw E kmax i s (.leaf U) (Wa.leafU F Γ₀ i U k cf) (VTrack.leaf U k cf) :=
  ⟨foldValid_leafAt (Γ₀ ++ lineUnits R) hA hAL i hU _ k cf, trivial, isLeafAt_leafU Wa F Γ₀ i hU k cf, rfl, rfl,
    rfl, trackBounded_leaf hκ hκ0 hv hv0 (posDimU_le hdmax) hEl hEl' U k cf hcf, hk, hU⟩

/-- **A join of the tree with keys has the facts of `GoodNode`** when its halves have them and the transport along its
word is defined. -/
theorem good_joinU (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) (hlive : F.LivePropagates)
    {Cl : Type} [Fintype Cl] [DecidableEq Cl] (G : ℕ → Cl) (code : Cl → ℕ) (hcode : Function.Injective code)
    (letterOf : Cl → Option (Fin V.pieces)) (hgcd : gc = code ∘ G) {D₀ B₀ Tw E kmax Dκ Bκ : ℕ}
    (hall : ∀ (t : ITree V.pieces) (i : F.ι), t.SmallLeaves → (F.trm i t.word).isSome →
      ∀ X ∈ Wa.keysAt F i t, KeyBounded D₀ B₀ Tw t.leaves.length X)
    (hκ0 : 0 < Dκ) (hEn : Dκ * sDen (recPres L) * sDen (recPres L) ≤ E)
    (hEn' : kmax * kmax * ((recPres L).dimension * (recPres L).dimension * (recPres L).dimension *
      (recPres L).dimension * Bκ * Fintype.card R.Reg * sNum (recPres L) * sNum (recPres L)) ≤ E)
    (i : F.ι) (s : ℕ) {lt rt : ITree V.pieces} {lF : V.FoldTree lt.word} {rF : V.FoldTree rt.word}
    {a : VTrack (V := V) lt} {b : VTrack (V := V) rt} (k : ℕ) (hk : k ≤ kmax) (κ : ℕ → ℕ → ℕ → L.K)
    (hκ : ∀ i b₁ b₂, (recPres L).CoordinateBound Dκ Bκ (κ i b₁ b₂))
    (hl : Wa.GoodNode F Γ₀ G D₀ B₀ Tw E kmax i s lt lF a)
    (hr : Wa.GoodNode F Γ₀ G D₀ B₀ Tw E kmax (F.nextMember i lt.word) (s + lt.word.length) rt rF b)
    (hlet : ∀ q (hq : q < (ITree.node lt rt).word.length), letterOf (G (s + q)) = some (ITree.node lt rt).word[q])
    (hsome : (F.trm i (ITree.node lt rt).word).isSome) :
    Wa.GoodNode F Γ₀ G D₀ B₀ Tw E kmax i s (.node lt rt) (Wa.joinU F Γ₀ gc i s lF rF a b k κ)
      (VTrack.node a b k κ) := by
  obtain ⟨hvl, hkl, hll, hcl, hol, hvol, hSl, hdl, hsl⟩ := hl
  obtain ⟨hvr, hkr, hlr, hcr, hor, hvor, hSr, hdr, hsr⟩ := hr
  refine ⟨foldValid_joinU hA hF hW hC hlive G code hcode letterOf hgcd i s lF rF a b k κ hvl hvr hol hor hvol hvor
      hlet hsome, keysAt_joinU hall i s lF rF a b k κ hsl hsr hcl hcr hkl hkr hsome, ⟨hll, hlr⟩, ?_, rfl, rfl,
    trackBounded_node hκ0 hEn hEn' a b k κ hκ hSl hSr hdl hdr, hk, ⟨hsl, hsr⟩⟩
  show lF.leafCount + rF.leafCount = (ITree.node lt rt).leaves.length
  rw [hcl, hcr, leaves_length_node]

/-- **The tree with keys of a tree has the facts of `GoodNode`** when the transport along its word is defined. -/
theorem good_foldU (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) (hAL : ∀ i, (F.F i).ActionLaws)
    (hlive : F.LivePropagates) {Cl : Type} [Fintype Cl] [DecidableEq Cl] (G : ℕ → Cl) (code : Cl → ℕ)
    (hcode : Function.Injective code) (letterOf : Cl → Option (Fin V.pieces)) (hgcd : gc = code ∘ G)
    {D₀ B₀ Tw E Dκ Bκ Dv Bv dmax : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax)
    (hall : ∀ (t : ITree V.pieces) (i : F.ι), t.SmallLeaves → (F.trm i t.word).isSome →
      ∀ X ∈ Wa.keysAt F i t, KeyBounded D₀ B₀ Tw t.leaves.length X)
    (hκ : ∀ x ∈ R.coeffVals laws, (recPres L).CoordinateBound Dκ Bκ x) (hκ0 : 0 < Dκ)
    (hv : ∀ (U : List (Fin V.pieces)) q, MatBound (recPres L) Dv Bv (V.posVec U q)) (hv0 : 0 < Dv)
    (hEl : Dκ * Dκ * sDen (recPres L) * Dv * sDen (recPres L) ≤ E)
    (hEl' : R.dimMax dmax * ((recPres L).dimension * (recPres L).dimension * ((recPres L).dimension *
      (recPres L).dimension * Bκ * Bκ * sNum (recPres L)) * Bv * sNum (recPres L)) ≤ E)
    (hEn : Dκ * sDen (recPres L) * sDen (recPres L) ≤ E)
    (hEn' : (R.dimMax dmax + 1) ^ R.lenMax * (R.dimMax dmax + 1) ^ R.lenMax * ((recPres L).dimension *
      (recPres L).dimension * (recPres L).dimension * (recPres L).dimension * Bκ * Fintype.card R.Reg *
        sNum (recPres L) * sNum (recPres L)) ≤ E)
    (i : F.ι) (s d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces))
    (hl : ts.length = T.leaves) (hps : ps.length = countSome ts)
    (hlet : ∀ q (hq : q < ps.length), letterOf (G (s + q)) = some ps[q]) (hsome : (F.trm i ps).isSome)
    (hd : d ≤ (R.dimMax dmax + 1) ^ R.lenMax) :
    Wa.GoodNode F Γ₀ G D₀ B₀ Tw E ((R.dimMax dmax + 1) ^ R.lenMax) i s (DTree.nestU T ts ps)
      (Wa.foldU F Γ₀ gc i s d T ts ps) (V.trackU d T ts ps) :=
  ⟨foldValid_foldU hA hF hW hC hAL hlive G code hcode letterOf hgcd i s d T ts ps hl hps hlet hsome,
    keysAt_foldU Wa F Γ₀ gc hF hall i s d T ts ps hl hps hsome, leavesAt_foldU Wa F Γ₀ gc i s d T ts ps,
    leafCount_foldU Wa F Γ₀ gc i s d T ts ps, ops_foldU Wa F Γ₀ gc i s d T ts ps,
    vops_foldU Wa F Γ₀ gc i s d T ts ps, trackU_bounded hdmax hκ hκ0 hv hv0 hEl hEl' hEn hEn' d T ts ps,
    by rw [dim_trackU]; exact hd, DTree.smallLeaves_nestU T ts ps⟩

end Nodes

/-! ## The values of the tree of the fold -/

section Evals

variable {Wa : PhaseWire A} {F : PhaseFamily A} {M : ℕ} {eι : F.ι ≃ Fin M}
  {Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)} {gc : ℕ → ℕ}
  {Cl : Type} [Fintype Cl] [DecidableEq Cl] (G : ℕ → Cl) (code : Cl → ℕ) (letterOf : Cl → Option (Fin V.pieces))
  {Kf Ko co Kv cv Ke dmax dspin N D₀ B₀ Tw E DΓ BΓ cg Dκ Bκ Dv Bv : ℕ}

local notation "VB" => ValBounds R Kf Ko co 3 Kv cv (Fintype.card R.Reg + dmax) Ke
  (Fintype.card R.Reg * (2 ^ Fintype.card Cl * Fintype.card R.Reg)) (dspin * Fintype.card Cl) A.keyExtAt N

/-- **The values of a join of the tree of the fold have the bounds of `ValBounds`** when those of its halves have
them, and the join has the facts of `GoodNode`. -/
theorem evals_node_step (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F)
    (hAL : ∀ i, (F.F i).ActionLaws) (hlive : F.LivePropagates) (hd : ∀ a, V.spin a ≤ dspin)
    (hcode : Function.Injective code) (hgcd : gc = code ∘ G) {kmax : ℕ}
    (hdmax : ∀ a, R.letterDim a ≤ dmax) (hKf : famConst L R D₀ B₀ Tw dmax ≤ Kf)
    (hleaf : ∀ (i : F.ι) (U : List (Fin V.pieces)) (x : NodeVal L.K), Wa.IsLeafAt F (Γ₀ ++ lineUnits R) U x →
      (F.F i).LiveWord U → ∀ (cls : Fin U.length → Cl) (D : (F.F i).NMor [] U),
      D.ω = opCoords U (V.classAverageOp U cls) →
        U.length ≤ 1 ∧ FamBounded Kf 1 (PhaseComp.labelFamily U D x.2.2) ∧
          ∀ ℓ ∈ x.2.2, ∀ p ∈ ℓ, p.1 ≤ Fintype.card R.Reg + dmax ∧ p.2 ≤ Fintype.card R.Reg + dmax)
    (hall : ∀ (t : ITree V.pieces) (i : F.ι), t.SmallLeaves → (F.trm i t.word).isSome →
      ∀ X ∈ Wa.keysAt F i t, KeyBounded D₀ B₀ Tw t.leaves.length X)
    (hKo : 5 * Nat.size (heightBase L R D₀ B₀ Tw dmax) ≤ Ko) (hco : ∀ n, A.codeCount n ≤ co * (n + 1) ^ 3)
    (hΓ : ∀ G' ∈ Γ₀ ++ lineUnits R, MatBound (recPres L) DΓ BΓ G')
    (hKv : 7 * Nat.size (E + DΓ + BΓ + sDen (recPres L) + sNum (recPres L) + (recPres L).dimension +
      Fintype.card R.Reg + dmax + 2) ≤ Kv)
    (hcv : (Γ₀ ++ lineUnits R).length * kmax ≤ cv) (hgcb : ∀ k, gc k ≤ cg)
    (hKe : 2 * natBitEncoding.size M + 2 * (2 * natBitEncoding.size V.pieces + natBitEncoding.size cg + 2) + 3 ≤ Ke)
    (hκ : ∀ x ∈ R.coeffVals laws, (recPres L).CoordinateBound Dκ Bκ x) (hκ0 : 0 < Dκ)
    (hEn : Dκ * sDen (recPres L) * sDen (recPres L) ≤ E)
    (hEn' : kmax * kmax * ((recPres L).dimension * (recPres L).dimension * (recPres L).dimension *
      (recPres L).dimension * Bκ * Fintype.card R.Reg * sNum (recPres L) * sNum (recPres L)) ≤ E)
    (i j : F.ι) (s : ℕ) {lt rt : ITree V.pieces} (lF : V.FoldTree lt.word) (rF : V.FoldTree rt.word)
    (a : VTrack (V := V) lt) (b : VTrack (V := V) rt) (k k₁ k₂ : ℕ) (κ : ℕ → ℕ → ℕ → L.K) (ha : a.dim = k₁)
    (hb' : b.dim = k₂) (hk : k ≤ kmax) (hκ' : ∀ i b₁ b₂, κ i b₁ b₂ ∈ R.coeffVals laws)
    (l r : JVTreeX L.K (ℕ × List (ℕ × ℕ)))
    (hl : l.eval (P := recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt =
      (lF.toJV.eval (recPres L) R.conj (Fintype.card R.Reg), extAt F eι gc i s lt.word))
    (hr : r.eval (P := recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt =
      (rF.toJV.eval (recPres L) R.conj (Fintype.card R.Reg), extAt F eι gc j (s + lt.word.length) rt.word))
    (hgl : Wa.GoodNode F Γ₀ G D₀ B₀ Tw E kmax i s lt lF a)
    (hgr : Wa.GoodNode F Γ₀ G D₀ B₀ Tw E kmax (F.nextMember i lt.word) (s + lt.word.length) rt rF b)
    (hlet : ∀ q (hq : q < (ITree.node lt rt).word.length), letterOf (G (s + q)) = some (ITree.node lt rt).word[q])
    (hsome : (F.trm i (ITree.node lt rt).word).isSome) (hlw : (F.F i).LiveWord (ITree.node lt rt).word)
    (hN : (ITree.node lt rt).leaves.length ≤ N)
    (hel : ∀ x ∈ l.evals (P := recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt, VB x)
    (her : ∀ x ∈ r.evals (P := recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt, VB x) :
    (∀ x ∈ (JVTreeX.node [] (trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) k k₁ k₂ κ) [] 0
        l r).evals (P := recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt, VB x) ∧
      Wa.GoodNode F Γ₀ G D₀ B₀ Tw E kmax i s (.node lt rt) (Wa.joinU F Γ₀ gc i s lF rF a b k κ)
        (VTrack.node a b k κ) := by
  have hg := good_joinU hA hF hW hC hlive G code hcode letterOf hgcd hall hκ0 hEn hEn' i s k hk κ
    (fun i b₁ b₂ => hκ _ (hκ' i b₁ b₂)) hgl hgr hlet hsome
  refine ⟨fun x hx => ?_, hg⟩
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact hel x hx
    · exact her x hx
  · obtain rfl := List.mem_singleton.mp hx
    have hv := valBounds_of_good (eι := eι) hA hF hAL hlive hd G hdmax hKf hleaf hall hKo hco hΓ hKv hcv hgcb hKe hg
      hN (cls_of_letters G letterOf s hlet) hsome hlw
    have e := eval_nodeU (Wa := Wa) (F := F) (eι := eι) (Γ₀ := Γ₀) (gc := gc) R.conj (Fintype.card R.Reg) i j s lF
      rF a b k k₁ k₂ κ ha hb' l r hl hr
    have hv' : VB ((JVTreeX.node [] (trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) k k₁ k₂
        κ) [] 0 l r).eval (P := recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt) := by
      rw [e]
      exact hv
    exact hv'

section Mutual

variable (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) (hAL : ∀ i, (F.F i).ActionLaws)
  (hlive : F.LivePropagates) (hd : ∀ a, V.spin a ≤ dspin) (hcode : Function.Injective code) (hgcd : gc = code ∘ G)
  (hdmax : ∀ a, R.letterDim a ≤ dmax) (hKf : famConst L R D₀ B₀ Tw dmax ≤ Kf)
  (hleaf : ∀ (i : F.ι) (U : List (Fin V.pieces)) (x : NodeVal L.K), Wa.IsLeafAt F (Γ₀ ++ lineUnits R) U x →
    (F.F i).LiveWord U → ∀ (cls : Fin U.length → Cl) (D : (F.F i).NMor [] U),
    D.ω = opCoords U (V.classAverageOp U cls) →
      U.length ≤ 1 ∧ FamBounded Kf 1 (PhaseComp.labelFamily U D x.2.2) ∧
        ∀ ℓ ∈ x.2.2, ∀ p ∈ ℓ, p.1 ≤ Fintype.card R.Reg + dmax ∧ p.2 ≤ Fintype.card R.Reg + dmax)
  (hall : ∀ (t : ITree V.pieces) (i : F.ι), t.SmallLeaves → (F.trm i t.word).isSome →
    ∀ X ∈ Wa.keysAt F i t, KeyBounded D₀ B₀ Tw t.leaves.length X)
  (hKo : 5 * Nat.size (heightBase L R D₀ B₀ Tw dmax) ≤ Ko) (hco : ∀ n, A.codeCount n ≤ co * (n + 1) ^ 3)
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

include hA hF hW hC hAL hlive hd hcode hgcd hdmax hKf hleaf hall hKo hco hΓ hKv hcv hgcb hKe hκ hκ0 hv hv0 hEl hEl'
  hEn hEn'

/-- **The value of the root of the tree with keys of a tree has the bounds of `ValBounds`**, when the transport along
its word is defined and its word is read at its member. -/
theorem valBounds_foldU (i : F.ι) (s d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters)))
    (ps : List (Fin V.pieces)) (hl : ts.length = T.leaves) (hps : ps.length = countSome ts)
    (hlet : ∀ q (hq : q < ps.length), letterOf (G (s + q)) = some ps[q]) (hsome : (F.trm i ps).isSome)
    (hlw : (F.F i).LiveWord ps) (hN : (DTree.nestU T ts ps).leaves.length ≤ N)
    (hdk : d ≤ (R.dimMax dmax + 1) ^ R.lenMax) :
    VB ((Wa.foldU F Γ₀ gc i s d T ts ps).toJV.eval (recPres L) R.conj (Fintype.card R.Reg),
      extAt F eι gc i s (DTree.nestU T ts ps).word) :=
  valBounds_of_good hA hF hAL hlive hd G hdmax hKf hleaf hall hKo hco hΓ hKv hcv hgcb hKe
    (good_foldU hA hF hW hC hAL hlive G code hcode letterOf hgcd hdmax hall hκ hκ0 hv hv0 hEl hEl' hEn hEn'
      i s d T ts ps hl hps hlet hsome hdk) hN
    (cls_of_letters G letterOf s (classLetters_of_eq G letterOf s (DTree.word_nestU T ts ps hl hps) hlet))
    (by rw [DTree.word_nestU T ts ps hl hps]; exact hsome) (by rw [DTree.word_nestU T ts ps hl hps]; exact hlw)

mutual
/-- **Every value of the tree of the fold of a tree has the bounds of `ValBounds`** (Section 15), at a level at
least its number of leaves, when the transport along its word is defined and its word is read at its member. -/
theorem evals_jvU : ∀ (i : F.ι) (s d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters)))
    (ps : List (Fin V.pieces)), ts.length = T.leaves → ps.length = countSome ts →
    (∀ q (hq : q < ps.length), letterOf (G (s + q)) = some ps[q]) → (F.trm i ps).isSome → (F.F i).LiveWord ps →
    (DTree.nestU T ts ps).leaves.length ≤ N → d ≤ (R.dimMax dmax + 1) ^ R.lenMax →
    ∀ x ∈ (Wa.jvU F eι Γ₀ gc i s d T ts ps).evals (P := recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt, VB x
  | i, s, d, .leaf, ts, ps, hl, hps, hlet, hsome, hlw, hN, hdk, x, hx => by
    obtain rfl := List.mem_singleton.mp hx
    exact valBounds_foldU G code letterOf hA hF hW hC hAL hlive hd hcode hgcd hdmax hKf hleaf hall hKo hco hΓ hKv hcv
      hgcb hKe hκ hκ0 hv hv0 hEl hEl' hEn hEn' i s d .leaf ts ps hl hps hlet hsome hlw hN hdk
  | i, s, d, .node ν [], ts, ps, hl, hps, hlet, hsome, hlw, hN, hdk, x, hx => by
    obtain rfl := List.mem_singleton.mp hx
    exact valBounds_foldU G code letterOf hA hF hW hC hAL hlive hd hcode hgcd hdmax hKf hleaf hall hKo hco hΓ hKv hcv
      hgcb hKe hκ hκ0 hv hv0 hEl hEl' hEn hEn' i s d (.node ν []) ts ps hl hps hlet hsome hlw hN hdk
  | i, s, d, .node ν [c], ts, ps, hl, hps, hlet, hsome, hlw, hN, hdk, x, hx => by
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
    have hsome' : (F.trm i (ps.take (countSome (ts.take c.leaves)))).isSome := by
      rw [htk, hpk]
      exact hsome
    have hlw' : (F.F i).LiveWord (ps.take (countSome (ts.take c.leaves))) := by
      rw [htk, hpk]
      exact hlw
    have hnil : F.nextMember i (ITree.leaf ([] : List (Fin V.pieces))).word = i := PhaseFamily.nextMember_nil hF i
    have hgr : Wa.GoodNode F Γ₀ G D₀ B₀ Tw E ((R.dimMax dmax + 1) ^ R.lenMax)
        (F.nextMember i (ITree.leaf ([] : List (Fin V.pieces))).word)
        (s + (ITree.leaf ([] : List (Fin V.pieces))).word.length)
        (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))
        (Wa.foldU F Γ₀ gc i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
          (ps.take (countSome (ts.take c.leaves))))
        (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
          (ps.take (countSome (ts.take c.leaves)))) := by
      rw [hnil]
      exact good_foldU hA hF hW hC hAL hlive G code hcode letterOf hgcd hdmax hall hκ hκ0 hv hv0 hEl hEl' hEn hEn'
        i s _ c _ _ (by rw [htk]; exact hlc) (by rw [htk, hpk]; exact hps) hlet' hsome' hdE
    have hgl := good_leafU (Wa := Wa) (F := F) (Γ₀ := Γ₀) (D₀ := D₀) (B₀ := B₀) (Tw := Tw)
      (kmax := (R.dimMax dmax + 1) ^ R.lenMax) hA hAL G hdmax hκ hκ0 hv hv0 hEl hEl' i s (U := []) (Nat.zero_le 1) 1
      (Nat.one_le_pow _ _ (Nat.succ_pos _)) (fun _ q => R.regAt R.unit q)
      fun _ q => ⟨1, R.one_mem_coeffVals laws, _, R.regAt_unit_mem laws q, (one_mul _).symm⟩
    have hwn : (ITree.node (ITree.leaf ([] : List (Fin V.pieces)))
        (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))).word = ps := by
      rw [show (ITree.node (ITree.leaf ([] : List (Fin V.pieces)))
        (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))).word =
          [] ++ (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word from rfl,
        List.nil_append, hword]
    have hsome0 : (F.trm i (ITree.leaf ([] : List (Fin V.pieces))).word).isSome := by
      show (F.trm i []).isSome
      rw [hF.trm_nil]
      rfl
    refine (evals_node_step G code letterOf hA hF hW hC hAL hlive hd hcode hgcd hdmax hKf hleaf hall hKo hco hΓ hKv
      hcv hgcb hKe hκ hκ0 hEn hEn' i i s (Wa.leafU F Γ₀ i [] 1 fun _ q => R.regAt R.unit q)
      _ (.leaf [] 1 fun _ q => R.regAt R.unit q) _ d 1 _ (fun e _ b₂ => R.dCoeff laws ν e [b₂]) rfl
      (dim_trackU _ _ _ _) hdk (fun e _ b₂ => R.dCoeff_mem laws ν e [b₂]) _ _ rfl
      (jvU_eval R.conj (Fintype.card R.Reg) i s _ c _ _ (by rw [htk]; exact hlc)
        (by rw [htk, hpk]; exact hps)) hgl hgr (classLetters_of_eq G letterOf s hwn hlet)
      (by rw [hwn]; exact hsome) (by rw [hwn]; exact hlw) hN ?_ ?_).1 x hx
    · intro y hy
      obtain rfl := List.mem_singleton.mp hy
      exact valBounds_of_good hA hF hAL hlive hd G hdmax hKf hleaf hall hKo hco hΓ hKv hcv hgcb hKe hgl
        (by rw [ITree.leaves, List.length_singleton]; omega) (fun a => Fin.elim0 a) hsome0
        (PhaseComp.liveWord_nil (F.F i))
    · exact evals_jvU i s _ c _ _ (by rw [htk]; exact hlc) (by rw [htk, hpk]; exact hps) hlet' hsome' hlw'
        (by omega) hdE
  | i, s, d, .node ν (c₁ :: c₂ :: cs), ts, ps, hl, hps, hlet, hsome, hlw, hN, hdk, x, hx => by
    have hlsum : ts.length = c₁.leaves + DTree.leavesL (c₂ :: cs) := by
      simpa [DTree.leaves, DTree.leavesL] using hl
    have hsplit := DTree.countSome_take_add_drop ts c₁.leaves
    have htl₁ : (ts.take c₁.leaves).length = c₁.leaves := by simp; omega
    have hpl₁ : (ps.take (countSome (ts.take c₁.leaves))).length = countSome (ts.take c₁.leaves) := by
      simp; omega
    have hword₁ : (DTree.nestU c₁ (ts.take c₁.leaves) (ps.take (countSome (ts.take c₁.leaves)))).word =
        ps.take (countSome (ts.take c₁.leaves)) := DTree.word_nestU c₁ _ _ htl₁ hpl₁
    have hlw₁ : (F.F i).LiveWord (ps.take (countSome (ts.take c₁.leaves))) :=
      fun p hp => hlw p (List.mem_of_mem_take hp)
    have hsome₁ : (F.trm i (ps.take (countSome (ts.take c₁.leaves)))).isSome := by
      have h := PhaseFamily.trm_left_of_isSome hF i (ps.take (countSome (ts.take c₁.leaves)))
        (ps.drop (countSome (ts.take c₁.leaves))) (by rw [List.take_append_drop]; exact hsome)
      rw [h]
      rfl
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
    exact evals_combJvU i s ν d (c₂ :: cs) (R.dOutputs ν).tail (ts.drop c₁.leaves)
      (ps.drop (countSome (ts.take c₁.leaves))) [R.dEdgeDim ((R.dOutputs ν).headD none)]
      (Wa.jvU F eι Γ₀ gc i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves))))
      (R.dEdgeDim ((R.dOutputs ν).headD none)) (ps.take (countSome (ts.take c₁.leaves)))
      (DTree.nestU c₁ (ts.take c₁.leaves) (ps.take (countSome (ts.take c₁.leaves))))
      (Wa.foldU F Γ₀ gc i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves))))
      (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves))))
      (evals_jvU i s _ c₁ _ _ htl₁ hpl₁ hlet₁ hsome₁ hlw₁ hN₁ hdE)
      (jvU_eval R.conj (Fintype.card R.Reg) i s _ c₁ _ _ htl₁ hpl₁) (dim_trackU _ _ _ _) hword₁.symm
      (good_foldU hA hF hW hC hAL hlive G code hcode letterOf hgcd hdmax hall hκ hκ0 hv hv0 hEl hEl' hEn hEn'
        i s _ c₁ _ _ htl₁ hpl₁ hlet₁ hsome₁ hdE)
      (List.cons_ne_nil _ _) (by simp; omega) (by simp; omega)
      (classLetters_of_eq G letterOf s (by rw [hword₁, List.take_append_drop]) hlet)
      (by rw [hword₁, List.take_append_drop]; exact hsome) (by rw [hword₁, List.take_append_drop]; exact hlw) hN hdk
      (by rw [List.length_tail]; omega) hk₀ x hx
/-- **Every value of the comb of the tree of the fold has the bounds of `ValBounds`.** -/
theorem evals_combJvU : ∀ (i : F.ι) (s : ℕ) (ν : DNode R) (d : ℕ) (cs : List (DTree (DNode R)))
    (outs : List (Option (Option (Fin R.letters)))) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces))
    (dimsRev : List ℕ) (acc : JVTreeX L.K (ℕ × List (ℕ × ℕ))) (kacc : ℕ) (wacc : List (Fin V.pieces))
    (tacc : ITree V.pieces) (accF : V.FoldTree tacc.word) (accT : VTrack (V := V) tacc),
    (∀ x ∈ acc.evals (P := recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt, VB x) →
    acc.eval (P := recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt =
      (accF.toJV.eval (recPres L) R.conj (Fintype.card R.Reg), extAt F eι gc i s tacc.word) →
    accT.dim = kacc → wacc = tacc.word →
    Wa.GoodNode F Γ₀ G D₀ B₀ Tw E ((R.dimMax dmax + 1) ^ R.lenMax) i s tacc accF accT →
    cs ≠ [] → ts.length = DTree.leavesL cs → ps.length = countSome ts →
    (∀ q (hq : q < (tacc.word ++ ps).length), letterOf (G (s + q)) = some (tacc.word ++ ps)[q]) →
    (F.trm i (tacc.word ++ ps)).isSome → (F.F i).LiveWord (tacc.word ++ ps) →
    (List.foldl ITree.node tacc (DTree.nestUL cs ts ps)).leaves.length ≤ N →
    d ≤ (R.dimMax dmax + 1) ^ R.lenMax → outs.length ≤ R.lenMax →
    kacc ≤ (R.dimMax dmax + 1) ^ (R.lenMax - outs.length) →
    ∀ x ∈ (Wa.combJvU F eι Γ₀ gc i s ν d dimsRev acc kacc wacc cs outs ts ps).evals (P := recPres L) R.conj
      (Fintype.card R.Reg) A.keyExtAt, VB x
  | _, _, _, _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hne, _, _, _, _, _, _, _, _, _, _, _ =>
    absurd rfl hne
  | i, s, ν, d, [c], outs, ts, ps, dimsRev, acc, kacc, wacc, tacc, accF, accT, hevals, heval, hdim, hw, hgood, _,
      htl, hps, hlet, hsome, hlw, hN, hdk, _, _, x, hx => by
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
    have hsome' : (F.trm (F.nextMember i tacc.word) (ps.take (countSome (ts.take c.leaves)))).isSome := by
      rw [htk, hpk]
      exact PhaseFamily.trm_right_of_isSome hF i tacc.word ps hsome
    have hlw' : (F.F (F.nextMember i tacc.word)).LiveWord (ps.take (countSome (ts.take c.leaves))) := by
      rw [htk, hpk]
      exact PhaseFamily.liveWord_right_nextMember hF hlive i tacc.word ps hsome hlw
    have hN' : (ITree.node tacc
        (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))).leaves.length ≤ N := hN
    have hNc : (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).leaves.length ≤ N := by
      rw [leaves_length_node] at hN'
      omega
    refine (evals_node_step G code letterOf hA hF hW hC hAL hlive hd hcode hgcd hdmax hKf hleaf hall hKo hco hΓ hKv
      hcv hgcb hKe hκ hκ0 hEn hEn' i (F.nextMember i tacc.word) s accF _ accT _ d kacc _
      (fun e b₁ b₂ => R.dCoeff laws ν e (mixDecodeRev (R.dEdgeDim (outs.headD none) :: dimsRev)
        (b₁ * R.dEdgeDim (outs.headD none) + b₂))) hdim (dim_trackU _ _ _ _) hdk
      (fun e _ _ => R.dCoeff_mem laws ν e _) acc _ heval
      (jvU_eval R.conj (Fintype.card R.Reg) (F.nextMember i tacc.word) (s + tacc.word.length) _ c _ _
        (by rw [htk]; exact hlc) (by rw [htk, hpk]; exact hps)) hgood
      (good_foldU hA hF hW hC hAL hlive G code hcode letterOf hgcd hdmax hall hκ hκ0 hv hv0 hEl hEl' hEn hEn'
        (F.nextMember i tacc.word) (s + tacc.word.length) _ c _ _ (by rw [htk]; exact hlc)
        (by rw [htk, hpk]; exact hps) hlet' hsome' hdE)
      (classLetters_of_eq G letterOf s hwn hlet) (by rw [hwn]; exact hsome) (by rw [hwn]; exact hlw) hN' hevals
      ?_).1 x hx
    exact evals_jvU (F.nextMember i tacc.word) (s + tacc.word.length) _ c _ _ (by rw [htk]; exact hlc)
      (by rw [htk, hpk]; exact hps) hlet' hsome' hlw' hNc hdE
  | i, s, ν, d, c :: c' :: cs, outs, ts, ps, dimsRev, acc, kacc, wacc, tacc, accF, accT, hevals, heval, hdim, hw,
      hgood, _, htl, hps, hlet, hsome, hlw, hN, hdk, hol, hk, x, hx => by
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
    have hlw₁ : (F.F i).LiveWord (tacc.word ++ ps.take (countSome (ts.take c.leaves))) := fun p hp =>
      hlw p (by rw [hall']; exact List.mem_append_left _ hp)
    have hsome₁ : (F.trm i (tacc.word ++ ps.take (countSome (ts.take c.leaves)))).isSome := by
      have h := PhaseFamily.trm_left_of_isSome hF i (tacc.word ++ ps.take (countSome (ts.take c.leaves)))
        (ps.drop (countSome (ts.take c.leaves))) (by rw [← hall']; exact hsome)
      rw [h]
      rfl
    have hlet₁ := classLetters_drop G letterOf s tacc.word _
      (classLetters_take G letterOf s tacc.word ps (countSome (ts.take c.leaves)) hlet)
    have hsome₂ := PhaseFamily.trm_right_of_isSome hF i tacc.word _ hsome₁
    have hlw₂ := PhaseFamily.liveWord_right_nextMember hF hlive i tacc.word _ hsome₁ hlw₁
    have hdE : R.dEdgeDim (outs.headD none) ≤ (R.dimMax dmax + 1) ^ R.lenMax := dim_le_pow hdmax _ _ one_le_lenMax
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
    have hstepn := evals_node_step G code letterOf hA hF hW hC hAL hlive hd hcode hgcd hdmax hKf hleaf hall hKo hco hΓ
      hKv hcv hgcb hKe hκ hκ0 hEn hEn' i (F.nextMember i tacc.word) s accF
      (Wa.foldU F Γ₀ gc (F.nextMember i tacc.word) (s + tacc.word.length) (R.dEdgeDim (outs.headD none)) c
        (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))) accT
      (V.trackU (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))
      (kacc * R.dEdgeDim (outs.headD none)) kacc (R.dEdgeDim (outs.headD none))
      (fun i' b₁ b₂ => if i' = b₁ * R.dEdgeDim (outs.headD none) + b₂ then 1 else 0) hdim (dim_trackU _ _ _ _)
      (hnext.trans hpow') (fun i' b₁ b₂ => by
        split_ifs
        · exact R.one_mem_coeffVals laws
        · exact R.zero_mem_coeffVals laws) acc
      (Wa.jvU F eι Γ₀ gc (F.nextMember i tacc.word) (s + tacc.word.length) (R.dEdgeDim (outs.headD none)) c
        (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))) heval
      (jvU_eval R.conj (Fintype.card R.Reg) (F.nextMember i tacc.word) (s + tacc.word.length)
        (R.dEdgeDim (outs.headD none)) c _ _ htl₁ hpl₁) hgood
      (good_foldU hA hF hW hC hAL hlive G code hcode letterOf hgcd hdmax hall hκ hκ0 hv hv0 hEl hEl' hEn hEn'
        (F.nextMember i tacc.word) (s + tacc.word.length) _ c _ _ htl₁ hpl₁ hlet₁ hsome₂ hdE)
      (classLetters_of_eq G letterOf s hjoinword (classLetters_take G letterOf s tacc.word ps _ hlet))
      (by rw [hjoinword]; exact hsome₁) (by rw [hjoinword]; exact hlw₁) hNj hevals
      (evals_jvU (F.nextMember i tacc.word) (s + tacc.word.length) _ c _ _ htl₁ hpl₁ hlet₁ hsome₂ hlw₂ hNc hdE)
    exact evals_combJvU i s ν d (c' :: cs) outs.tail (ts.drop c.leaves) (ps.drop (countSome (ts.take c.leaves)))
      (R.dEdgeDim (outs.headD none) :: dimsRev) _ (kacc * R.dEdgeDim (outs.headD none))
      (tacc.word ++ ps.take (countSome (ts.take c.leaves)))
      (ITree.node tacc (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))) _ _ hstepn.1
      (eval_nodeU R.conj (Fintype.card R.Reg) i (F.nextMember i tacc.word) s accF
        (Wa.foldU F Γ₀ gc (F.nextMember i tacc.word) (s + tacc.word.length) (R.dEdgeDim (outs.headD none)) c
          (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))) accT
        (V.trackU (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))
        (kacc * R.dEdgeDim (outs.headD none)) kacc (R.dEdgeDim (outs.headD none))
        (fun i' b₁ b₂ => if i' = b₁ * R.dEdgeDim (outs.headD none) + b₂ then 1 else 0) hdim (dim_trackU _ _ _ _) _ _
        heval (jvU_eval R.conj (Fintype.card R.Reg) (F.nextMember i tacc.word) (s + tacc.word.length)
          (R.dEdgeDim (outs.headD none)) c _ _ htl₁ hpl₁))
      rfl hjoinword.symm hstepn.2 (List.cons_ne_nil _ _) (by simp; omega) (by simp; omega)
      (classLetters_of_eq G letterOf s (by rw [hjoinword, ← hall']) hlet)
      (by rw [hjoinword, ← hall']; exact hsome) (by rw [hjoinword, ← hall']; exact hlw) hN hdk
      (by rw [List.length_tail]; omega) hnext x hx
end

end Mutual

end Evals

/-! ## The cap of the tree of the fold -/

section Cap

variable (Wa : PhaseWire A) (F : PhaseFamily A) {M : ℕ} (eι : F.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

mutual
/-- **The tree of the fold has at least as many nodes as its tree of intervals has leaves.** -/
theorem leaves_le_size_jvU : ∀ (i : F.ι) (s d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters)))
    (ps : List (Fin V.pieces)), (DTree.nestU T ts ps).leaves.length ≤ (Wa.jvU F eι Γ₀ gc i s d T ts ps).size
  | _, _, _, .leaf, _, _ => le_rfl
  | _, _, _, .node _ [], _, _ => le_rfl
  | i, s, _, .node ν [c], ts, ps => by
    have h := leaves_le_size_jvU i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
      (ps.take (countSome (ts.take c.leaves)))
    rw [leaves_length_nestU_unary]
    show _ ≤ 1 + (Wa.jvU F eι Γ₀ gc i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
      (ps.take (countSome (ts.take c.leaves)))).size + 1
    omega
  | i, s, d, .node ν (c₁ :: c₂ :: cs), ts, ps =>
    leaves_le_size_combJvU i s ν d (c₂ :: cs) (R.dOutputs ν).tail (ts.drop c₁.leaves)
      (ps.drop (countSome (ts.take c₁.leaves))) [R.dEdgeDim ((R.dOutputs ν).headD none)] _
      (R.dEdgeDim ((R.dOutputs ν).headD none)) (ps.take (countSome (ts.take c₁.leaves)))
      (DTree.nestU c₁ (ts.take c₁.leaves) (ps.take (countSome (ts.take c₁.leaves))))
      (leaves_le_size_jvU i s _ c₁ _ _)
/-- **The comb of the tree of the fold has at least as many nodes as its tree of intervals has leaves.** -/
theorem leaves_le_size_combJvU : ∀ (i : F.ι) (s : ℕ) (ν : DNode R) (d : ℕ) (cs : List (DTree (DNode R)))
    (outs : List (Option (Option (Fin R.letters)))) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces))
    (dimsRev : List ℕ) (acc : JVTreeX L.K (ℕ × List (ℕ × ℕ))) (kacc : ℕ) (wacc : List (Fin V.pieces))
    (tacc : ITree V.pieces), tacc.leaves.length ≤ acc.size →
    (List.foldl ITree.node tacc (DTree.nestUL cs ts ps)).leaves.length ≤
      (Wa.combJvU F eι Γ₀ gc i s ν d dimsRev acc kacc wacc cs outs ts ps).size
  | _, _, _, _, [], _, _, _, _, _, _, _, _, h => h
  | i, s, _, _, [c], outs, ts, ps, _, acc, _, wacc, tacc, h => by
    have h' := leaves_le_size_jvU (F.nextMember i wacc) (s + wacc.length) (R.dEdgeDim (outs.headD none)) c
      (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))
    show (ITree.node tacc _).leaves.length ≤ acc.size + (Wa.jvU F eι Γ₀ gc (F.nextMember i wacc) (s + wacc.length)
      (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).size + 1
    rw [leaves_length_node]
    omega
  | i, s, ν, d, c :: c' :: cs, outs, ts, ps, dimsRev, acc, kacc, wacc, tacc, h =>
    leaves_le_size_combJvU i s ν d (c' :: cs) outs.tail (ts.drop c.leaves) (ps.drop (countSome (ts.take c.leaves)))
      (R.dEdgeDim (outs.headD none) :: dimsRev) _ (kacc * R.dEdgeDim (outs.headD none))
      (wacc ++ ps.take (countSome (ts.take c.leaves)))
      (ITree.node tacc (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))) (by
        have h' := leaves_le_size_jvU (F.nextMember i wacc) (s + wacc.length) (R.dEdgeDim (outs.headD none)) c
          (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))
        show (ITree.node tacc _).leaves.length ≤ acc.size + (Wa.jvU F eι Γ₀ gc (F.nextMember i wacc)
          (s + wacc.length) (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves)
            (ps.take (countSome (ts.take c.leaves)))).size + 1
        rw [leaves_length_node]
        omega)
end

/-- **The cap of the fold of the tree of intervals of a tree state at the members of a family**
(Section 15): there is `K`, fixed by the class type `Cl` and the bound `cg` of the class codes and not by the class map,
such that, for every tree whose word of pieces is read at its member and along which the transport from its member is
defined, every value of its tree of the fold has encoded size at most `K (n + 1)^K`, `n` the number of nodes of the
tree of the fold. -/
theorem exists_cap_jvU (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F)
    (hAL : ∀ i, (F.F i).ActionLaws) (hlive : F.LivePropagates) {dspin : ℕ} (hd : ∀ a, V.spin a ≤ dspin)
    (Cl : Type) [Fintype Cl] [DecidableEq Cl] {dmax cg : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax) :
    ∃ K : ℕ, ∀ (gc : ℕ → ℕ) (G : ℕ → Cl) (code : Cl → ℕ), Function.Injective code →
      ∀ (letterOf : Cl → Option (Fin V.pieces)), gc = code ∘ G → (∀ k, gc k ≤ cg) →
      ∀ (i : F.ι) (d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)),
      ts.length = T.leaves → ps.length = countSome ts →
      (∀ q (hq : q < ps.length), letterOf (G q) = some ps[q]) → (F.trm i ps).isSome → (F.F i).LiveWord ps →
      d ≤ (R.dimMax dmax + 1) ^ R.lenMax →
      ∀ x ∈ (Wa.jvU F eι Γ₀ gc i 0 d T ts ps).evals (P := recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt,
        (valXBits (recPres L) A.keyExtAt).size x ≤ K * ((Wa.jvU F eι Γ₀ gc i 0 d T ts ps).size + 1) ^ K := by
  classical
  obtain ⟨D₀, B₀, hD₀, hleafK⟩ := exists_leafKeysAt_bound Wa F eι
  obtain ⟨Tw, hTw⟩ : ∃ Tw, Tw = Fintype.card R.Reg * A.winBound + A.winBound + 1 := ⟨_, rfl⟩
  have hall : ∀ (t : ITree V.pieces) (i : F.ι), t.SmallLeaves → (F.trm i t.word).isSome →
      ∀ X ∈ Wa.keysAt F i t, KeyBounded D₀ B₀ Tw t.leaves.length X :=
    fun t i ht hs => keysAt_bounded_of_leaf hA hF hW hC hD₀ (by omega) (by omega) (by omega) hleafK t i ht hs
  obtain ⟨Dκ, Bκ, hκ0, hκ⟩ := R.exists_coeffVals_bound laws
  obtain ⟨Dv, Bv, hv0, hv⟩ := exists_posVec_bound (V := V)
  obtain ⟨Dl, Bl, hDl, hfaml⟩ := exists_leafFamAt_bound F eι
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
    (1 + Fintype.card R.Reg * Fintype.card R.Reg + (2 * V.pieces + 8 * V.pieces * A.winBound +
      32 * (1 + Fintype.card R.Reg * Fintype.card R.Reg) * V.pieces * A.winBound * A.winBound)) 3
    (7 * Nat.size (E + DΓ + BΓ + sDen (recPres L) + sNum (recPres L) + (recPres L).dimension +
      Fintype.card R.Reg + dmax + 2)) ((Γ₀ ++ lineUnits R).length * (R.dimMax dmax + 1) ^ R.lenMax)
    (Fintype.card R.Reg + dmax)
    (2 * natBitEncoding.size M + 2 * (2 * natBitEncoding.size V.pieces + natBitEncoding.size cg + 2) + 3)
    (Fintype.card R.Reg * (2 ^ Fintype.card Cl * Fintype.card R.Reg)) (dspin * Fintype.card Cl) R.conj
    (Fintype.card R.Reg) A.keyExtAt
  refine ⟨K, fun gc G code hcode letterOf hgcd hgcb i d T ts ps hl hps hlet hsome hlw hdk x hx =>
    hK _ _ (fun y hy => ?_) x hx⟩
  exact evals_jvU G code letterOf hA hF hW hC hAL hlive hd hcode hgcd hdmax (Nat.le_add_right _ _)
    (fun i U x hx hl cls D hD => leafAt_bound hdmax hDl (Nat.le_add_left _ _) hfaml (Γ₀ ++ lineUnits R) i U x hx hl
      cls D hD) hall le_rfl A.codeCount_le hΓ le_rfl le_rfl hgcb le_rfl hκ hκ0 hv hv0 (by omega) (by omega)
    (by omega) (by omega) i 0 d T ts ps hl hps (fun q hq => by rw [Nat.zero_add]; exact hlet q hq) hsome hlw
    (leaves_le_size_jvU Wa F eι Γ₀ gc i 0 d T ts ps) hdk y hy

end Cap

end PhaseWire

end SymPlGH.Evaluation.Odd.Record

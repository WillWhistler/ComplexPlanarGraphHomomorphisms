module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapFold
public import SymPlGH.Evaluation.Odd.Record.FoldXU
public import SymPlGH.Evaluation.Odd.Record.Member.MemberLabels

/-!
# The tree of the fold along any vector track

Lemma 15.24 (the
cap system along its own tree, read in the labels by `⟨P e_i, g_j⟩ = ⟨e_i, g_j⟩`).

Along any vector track of a tree of intervals, the tree of the fold with the key extension (`jvOfTrack`) has the
values of the leaves of the tree with keys and vectors (`foldOfTrack`) with their extra components, and at every join
the vector scheme of the track and the Gram key `0`; it computes at its root the values of the root of `foldOfTrack`
with the extra component of its word (`jvOfTrack_eval`). On the tree of intervals with one-child joins of a tree,
the tree with keys and vectors and the tree of the fold are those of the track of the tree (`foldU_eq_foldOfTrack`,
`jvU_eq_jvOfTrack`). The tables, labels and extra component of the root depend neither on the track nor on the line
matrices (`forgetV_jvOfTrack`): only the vector tables do.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinCore JoinProg
open scoped BigOperators

namespace VerificationData
open VerShared (dim_trackU)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

section Track

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

variable (V) in
/-- **The tree of the fold along a track** at the member `i` of its left end, its positions starting at the offset
`s`: the values of the leaves of the tree with keys and vectors with their extra components, and at every join the
vector scheme of the track and the Gram key `0`. -/
def jvOfTrack : (i : Fam.ι) → (s : ℕ) → {t : ITree V.pieces} → V.VTrack t → JVTreeX L.K (ℕ × List (ℕ × ℕ))
  | i, s, _, .leaf U k A => .leaf (V.leafVal Fam eι (Γ₀ ++ lineUnits R) i U k A) (V.extU Fam eι gc i s U)
  | i, s, _, .node (l := l) a b k κ => .node []
      (trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) k a.dim b.dim κ) [] 0
      (jvOfTrack i s a) (jvOfTrack (nextMember Fam i l.word) (s + l.word.length) b)

/-- The tree of the fold along a leaf track is a leaf carrying the leaf value and the extension of
    the word. -/
theorem jvOfTrack_leaf (i : Fam.ι) (s : ℕ) (U : List (Fin V.pieces)) (k : ℕ) (A : ℕ → ℕ → L.K) :
    V.jvOfTrack Fam eι Γ₀ gc i s (.leaf U k A) =
      .leaf (V.leafVal Fam eι (Γ₀ ++ lineUnits R) i U k A) (V.extU Fam eι gc i s U) :=
  rfl

/-- The tree of the fold along a node track is a node whose scheme is the track scheme of the two
    subtracks. -/
theorem jvOfTrack_node (i : Fam.ι) (s : ℕ) {l r : ITree V.pieces} (a : V.VTrack l) (b : V.VTrack r) (k : ℕ)
    (κ : ℕ → ℕ → ℕ → L.K) :
    V.jvOfTrack Fam eι Γ₀ gc i s (.node a b k κ) =
      .node [] (trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) k a.dim b.dim κ) [] 0
        (V.jvOfTrack Fam eι Γ₀ gc i s a) (V.jvOfTrack Fam eι Γ₀ gc (nextMember Fam i l.word) (s + l.word.length) b) :=
  rfl

/-- **The tree of the fold along a track computes the values of the tree with keys and vectors** (Section 15):
its root has the values of the root of `foldOfTrack` and the extra component of its word. -/
theorem jvOfTrack_eval (conj : L.K →+* L.K) (c : ℕ) : ∀ (i : Fam.ι) (s : ℕ) {t : ITree V.pieces} (S : V.VTrack t),
    (V.jvOfTrack Fam eι Γ₀ gc i s S).eval (P := recPres L) conj c (V.keyExt M) =
      ((V.foldOfTrack Fam eι Γ₀ gc i s S).toJV.eval (recPres L) conj c, V.extU Fam eι gc i s t.word)
  | _, _, _, .leaf _ _ _ => rfl
  | i, s, _, .node (l := l) a b k κ =>
    eval_nodeU Fam eι Γ₀ gc conj c i (nextMember Fam i l.word) s (V.foldOfTrack Fam eι Γ₀ gc i s a)
      (V.foldOfTrack Fam eι Γ₀ gc (nextMember Fam i l.word) (s + l.word.length) b) a b k a.dim b.dim κ rfl rfl _ _
      (jvOfTrack_eval conj c i s a) (jvOfTrack_eval conj c _ _ b)

/-! ## The tree of a tree state along its track -/


mutual
/-- **The tree of the fold of a tree is the tree of the fold along the track of the tree**, on a tree whose leaves
carry the pieces of its letters. -/
theorem jvU_eq_jvOfTrack (hstep : Fam.Stepwise) : ∀ (i : Fam.ι) (s d : ℕ) (T : DTree (DNode R))
    (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)), ts.length = T.leaves →
    ps.length = countSome ts →
    V.jvU Fam eι Γ₀ gc i s d T ts ps = V.jvOfTrack Fam eι Γ₀ gc i s (V.trackU d T ts ps)
  | _, _, _, .leaf, _, _, _, _ => rfl
  | _, _, _, .node _ [], _, _, _, _ => rfl
  | i, s, d, .node ν [c], ts, ps, hl, hps => by
    have hlc : ts.length = c.leaves := by simpa [DTree.leaves, DTree.leavesL] using hl
    have htk : ts.take c.leaves = ts := List.take_of_length_le (by omega)
    have hpk : ps.take (countSome ts) = ps := List.take_of_length_le (by omega)
    have IH := jvU_eq_jvOfTrack hstep i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
      (ps.take (countSome (ts.take c.leaves))) (by rw [htk]; exact hlc) (by rw [htk, hpk]; exact hps)
    have hc : V.jvU Fam eι Γ₀ gc i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
          (ps.take (countSome (ts.take c.leaves))) =
        V.jvOfTrack Fam eι Γ₀ gc (nextMember Fam i (ITree.leaf ([] : List (Fin V.pieces))).word)
          (s + (ITree.leaf ([] : List (Fin V.pieces))).word.length)
          (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
            (ps.take (countSome (ts.take c.leaves)))) :=
      IH.trans (congrArg (fun j => V.jvOfTrack Fam eι Γ₀ gc j s
        (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
          (ps.take (countSome (ts.take c.leaves))))) (nextMember_nil Fam hstep i).symm)
    have hv : trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) d 1
        (R.dEdgeDim ((R.dOutputs ν).headD none)) (fun e _ b₂ => R.dCoeff laws ν e [b₂]) =
        trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) d 1
          (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
            (ps.take (countSome (ts.take c.leaves)))).dim (fun e _ b₂ => R.dCoeff laws ν e [b₂]) := by
      rw [dim_trackU]
    exact congrArg₂ (fun v r => JVTreeX.node [] v [] 0 (JVTreeX.leaf (V.leafVal Fam eι (Γ₀ ++ lineUnits R) i [] 1
      fun _ q => R.regAt R.unit q) (V.extU Fam eι gc i s [])) r) hv hc
  | i, s, d, .node ν (c₁ :: c₂ :: cs), ts, ps, hl, hps => by
    have hlsum : ts.length = c₁.leaves + DTree.leavesL (c₂ :: cs) := by
      simpa [DTree.leaves, DTree.leavesL] using hl
    have hsplit := DTree.countSome_take_add_drop ts c₁.leaves
    have htl₁ : (ts.take c₁.leaves).length = c₁.leaves := by simp; omega
    have hpl₁ : (ps.take (countSome (ts.take c₁.leaves))).length = countSome (ts.take c₁.leaves) := by
      simp; omega
    exact combJvU_eq_jvOfTrack hstep i s ν d (c₂ :: cs) (R.dOutputs ν).tail (ts.drop c₁.leaves)
      (ps.drop (countSome (ts.take c₁.leaves))) [R.dEdgeDim ((R.dOutputs ν).headD none)]
      (V.jvU Fam eι Γ₀ gc i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves))))
      (R.dEdgeDim ((R.dOutputs ν).headD none)) (ps.take (countSome (ts.take c₁.leaves)))
      (DTree.nestU c₁ (ts.take c₁.leaves) (ps.take (countSome (ts.take c₁.leaves))))
      (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves))))
      (jvU_eq_jvOfTrack hstep i s _ c₁ _ _ htl₁ hpl₁) (dim_trackU _ _ _ _)
      (DTree.word_nestU c₁ _ _ htl₁ hpl₁).symm (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
/-- **The comb of the tree of the fold is the tree of the fold along the comb of the tracks.** -/
theorem combJvU_eq_jvOfTrack (hstep : Fam.Stepwise) (i : Fam.ι) (s : ℕ) (ν : DNode R) (d : ℕ) :
    ∀ (cs : List (DTree (DNode R))) (outs : List (Option (Option (Fin R.letters))))
    (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)) (dimsRev : List ℕ)
    (acc : JVTreeX L.K (ℕ × List (ℕ × ℕ))) (kacc : ℕ) (wacc : List (Fin V.pieces)) (tacc : ITree V.pieces)
    (accT : V.VTrack tacc),
    acc = V.jvOfTrack Fam eι Γ₀ gc i s accT → accT.dim = kacc → wacc = tacc.word →
    ts.length = DTree.leavesL cs → ps.length = countSome ts →
    V.combJvU Fam eι Γ₀ gc i s ν d dimsRev acc kacc wacc cs outs ts ps =
      V.jvOfTrack Fam eι Γ₀ gc i s (V.combU ν d dimsRev accT kacc cs outs ts ps)
  | [], _, _, _, _, _, _, _, _, _, hacc, _, _, _, _ => hacc
  | [c], outs, ts, ps, dimsRev, acc, kacc, wacc, tacc, accT, hacc, hdim, hw, htl, hps => by
    subst hacc hdim hw
    have hlc : ts.length = c.leaves := by simpa [DTree.leavesL] using htl
    have htk : ts.take c.leaves = ts := List.take_of_length_le (by omega)
    have hpk : ps.take (countSome ts) = ps := List.take_of_length_le (by omega)
    have IH := jvU_eq_jvOfTrack hstep (nextMember Fam i tacc.word) (s + tacc.word.length)
      (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))
      (by rw [htk]; exact hlc) (by rw [htk, hpk]; exact hps)
    have hv : trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) d accT.dim
        (R.dEdgeDim (outs.headD none)) (fun e b₁ b₂ => R.dCoeff laws ν e
          (mixDecodeRev (R.dEdgeDim (outs.headD none) :: dimsRev) (b₁ * R.dEdgeDim (outs.headD none) + b₂))) =
        trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) d accT.dim
          (V.trackU (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves)
            (ps.take (countSome (ts.take c.leaves)))).dim (fun e b₁ b₂ => R.dCoeff laws ν e
          (mixDecodeRev (R.dEdgeDim (outs.headD none) :: dimsRev) (b₁ * R.dEdgeDim (outs.headD none) + b₂))) := by
      rw [dim_trackU]
    exact congrArg₂ (fun v r => JVTreeX.node [] v [] 0 (V.jvOfTrack Fam eι Γ₀ gc i s accT) r) hv IH
  | c :: c' :: cs, outs, ts, ps, dimsRev, acc, kacc, wacc, tacc, accT, hacc, hdim, hw, htl, hps => by
    subst hacc hdim hw
    have hlsum : ts.length = c.leaves + DTree.leavesL (c' :: cs) := by simpa [DTree.leavesL] using htl
    have hsplit := DTree.countSome_take_add_drop ts c.leaves
    have htl₁ : (ts.take c.leaves).length = c.leaves := by simp; omega
    have hpl₁ : (ps.take (countSome (ts.take c.leaves))).length = countSome (ts.take c.leaves) := by
      simp; omega
    have IH := jvU_eq_jvOfTrack hstep (nextMember Fam i tacc.word) (s + tacc.word.length)
      (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))) htl₁ hpl₁
    have hv : trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg)
        (accT.dim * R.dEdgeDim (outs.headD none)) accT.dim (R.dEdgeDim (outs.headD none))
        (fun i' b₁ b₂ => if i' = b₁ * R.dEdgeDim (outs.headD none) + b₂ then (1 : L.K) else 0) =
        trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg)
          (accT.dim * R.dEdgeDim (outs.headD none)) accT.dim
          (V.trackU (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves)
            (ps.take (countSome (ts.take c.leaves)))).dim
          (fun i' b₁ b₂ => if i' = b₁ * R.dEdgeDim (outs.headD none) + b₂ then (1 : L.K) else 0) := by
      rw [dim_trackU]
    exact combJvU_eq_jvOfTrack hstep i s ν d (c' :: cs) outs.tail (ts.drop c.leaves)
      (ps.drop (countSome (ts.take c.leaves))) (R.dEdgeDim (outs.headD none) :: dimsRev) _
      (accT.dim * R.dEdgeDim (outs.headD none)) (tacc.word ++ ps.take (countSome (ts.take c.leaves)))
      (ITree.node tacc (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))))
      (.node accT (V.trackU (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves)
          (ps.take (countSome (ts.take c.leaves))))
        (accT.dim * R.dEdgeDim (outs.headD none))
        fun i' b₁ b₂ => if i' = b₁ * R.dEdgeDim (outs.headD none) + b₂ then 1 else 0)
      (congrArg₂ (fun v r => JVTreeX.node [] v [] 0 (V.jvOfTrack Fam eι Γ₀ gc i s accT) r) hv IH) rfl
      (by rw [ITree.word_node, DTree.word_nestU c _ _ htl₁ hpl₁])
      (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
end

/-! ## The values other than the vector tables -/

/-- The tables, labels and extra component of a leaf: those of the family of the leaf, whatever its vectors. -/
theorem forgetV_leafVal (Γ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (i : Fam.ι) (U : List (Fin V.pieces))
    (k : ℕ) (A : ℕ → ℕ → L.K) (e : ℕ × List (ℕ × ℕ)) :
    forgetV (V.leafVal Fam eι Γ i U k A, e) =
      (semTab R (V.leafFam Fam i U) (V.allKeysOf Fam eι (.leaf U)), V.leafLabels Fam i U, e) :=
  rfl

/-- **The tables, labels and extra component of the root do not depend on the track nor on the line matrices**
(Section 15): only the vector tables read the vectors. -/
theorem forgetV_jvOfTrack (Γ₀' : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (conj : L.K →+* L.K) (c : ℕ)
    (i : Fam.ι) (s : ℕ) {t : ITree V.pieces} (S₁ S₂ : V.VTrack t) :
    forgetV ((V.jvOfTrack Fam eι Γ₀ gc i s S₁).eval (P := recPres L) conj c (V.keyExt M)) =
      forgetV ((V.jvOfTrack Fam eι Γ₀' gc i s S₂).eval (P := recPres L) conj c (V.keyExt M)) := by
  induction S₁ generalizing i s with
  | leaf U k A =>
    cases S₂ with
    | leaf _ k' A' =>
      exact (forgetV_leafVal Fam eι (Γ₀ ++ lineUnits R) i U k A (V.extU Fam eι gc i s U)).trans
        (forgetV_leafVal Fam eι (Γ₀' ++ lineUnits R) i U k' A' (V.extU Fam eι gc i s U)).symm
  | @node l r a₁ b₁ k κ iha ihb =>
    cases S₂ with
    | node a₂ b₂ k' κ' =>
      rw [jvOfTrack_node, jvOfTrack_node]
      exact forgetV_joinValX conj c (V.keyExt M) []
        (trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) k a₁.dim b₁.dim κ)
        (trackScheme (Γ₀' ++ lineUnits R).length Γ₀'.length (Fintype.card R.Reg) k' a₂.dim b₂.dim κ') [] 0
        (iha i s a₂) (ihb (nextMember Fam i l.word) (s + l.word.length) b₂)

end Track

end VerificationData

end SymPlGH.Evaluation.Odd.Record

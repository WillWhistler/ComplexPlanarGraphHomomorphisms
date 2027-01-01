module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapFoldAt
public import SymPlGH.Evaluation.Odd.Record.FoldXAt
public import SymPlGH.Evaluation.Odd.Record.Cap.CapFoldTrack

/-!
# The tree of the fold along any vector track at the members of a family

Lemma 15.24 (the
cap system along its own tree, read in the labels by `⟨P e_i, g_j⟩ = ⟨e_i, g_j⟩`), Lemma 15.17.

Along any vector track of a tree of intervals, the tree of the fold with the key extension at the members of a family
(`PhaseWire.jvOfTrack`) has the values of the leaves of the tree with keys and vectors (`PhaseWire.foldOfTrack`) with
their extra components, and at every join the vector scheme of the track and the Gram key `0`; it computes at its root
the values of the root of `foldOfTrack` with the extra component of its word (`PhaseWire.jvOfTrack_eval`). On the tree
of intervals with one-child joins of a tree, the tree with keys and vectors and the tree of the fold are those of the
track of the tree (`PhaseWire.foldU_eq_foldOfTrack`, `PhaseWire.jvU_eq_jvOfTrack`). The tables, labels and extra
component of the root depend neither on the track nor on the line matrices (`PhaseWire.forgetV_jvOfTrack`): only the
vector tables do.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinCore JoinProg
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseWire

open VerShared (VTrack dim_trackU)

variable {V : VerShared R laws} {A : PhaseAction V} (Wa : PhaseWire A) (F : PhaseFamily A) {M : ℕ}
  (eι : F.ι ≃ Fin M) (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

/-- **The tree of the fold along a track** at the member `i` of its left end, its positions starting at the offset
`s`: the values of the leaves of the tree with keys and vectors with their extra components, and at every join the
vector scheme of the track and the Gram key `0`. -/
def jvOfTrack : (i : F.ι) → (s : ℕ) → {t : ITree V.pieces} → VTrack (V := V) t → JVTreeX L.K (ℕ × List (ℕ × ℕ))
  | i, s, _, .leaf U k cf => .leaf (Wa.leafValAt F (Γ₀ ++ lineUnits R) i U k cf) (extAt F eι gc i s U)
  | i, s, _, .node (l := l) a b k κ => .node []
      (trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) k a.dim b.dim κ) [] 0
      (jvOfTrack i s a) (jvOfTrack (F.nextMember i l.word) (s + l.word.length) b)

/-- The tree of the fold along a leaf track, at the members of a family, is a leaf carrying the
    leaf value and the extension at the member. -/
theorem jvOfTrack_leaf (i : F.ι) (s : ℕ) (U : List (Fin V.pieces)) (k : ℕ) (cf : ℕ → ℕ → L.K) :
    Wa.jvOfTrack F eι Γ₀ gc i s (.leaf U k cf) =
      .leaf (Wa.leafValAt F (Γ₀ ++ lineUnits R) i U k cf) (extAt F eι gc i s U) :=
  rfl

/-- The tree of the fold along a node track, at the members of a family, is a node whose scheme is
    the track scheme of the two subtracks. -/
theorem jvOfTrack_node (i : F.ι) (s : ℕ) {l r : ITree V.pieces} (a : VTrack (V := V) l) (b : VTrack (V := V) r)
    (k : ℕ) (κ : ℕ → ℕ → ℕ → L.K) :
    Wa.jvOfTrack F eι Γ₀ gc i s (.node a b k κ) =
      .node [] (trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) k a.dim b.dim κ) [] 0
        (Wa.jvOfTrack F eι Γ₀ gc i s a) (Wa.jvOfTrack F eι Γ₀ gc (F.nextMember i l.word) (s + l.word.length) b) :=
  rfl

/-- **The tree of the fold along a track computes the values of the tree with keys and vectors** (Section 15):
its root has the values of the root of `foldOfTrack` and the extra component of its word. -/
theorem jvOfTrack_eval (conj : L.K →+* L.K) (c : ℕ) : ∀ (i : F.ι) (s : ℕ) {t : ITree V.pieces}
    (S : VTrack (V := V) t),
    (Wa.jvOfTrack F eι Γ₀ gc i s S).eval (P := recPres L) conj c A.keyExtAt =
      ((Wa.foldOfTrack F Γ₀ gc i s S).toJV.eval (recPres L) conj c, extAt F eι gc i s t.word)
  | _, _, _, .leaf _ _ _ => rfl
  | i, s, _, .node (l := l) a b k κ =>
    eval_nodeU (Wa := Wa) (Γ₀ := Γ₀) conj c i (F.nextMember i l.word) s (Wa.foldOfTrack F Γ₀ gc i s a)
      (Wa.foldOfTrack F Γ₀ gc (F.nextMember i l.word) (s + l.word.length) b) a b k a.dim b.dim κ rfl rfl _ _
      (jvOfTrack_eval conj c i s a) (jvOfTrack_eval conj c _ _ b)

variable {Wa F eι Γ₀ gc}

/-! ## The tree of a tree state along its track -/


mutual
/-- **The tree of the fold of a tree is the tree of the fold along the track of the tree**, on a tree whose leaves
carry the pieces of its letters. -/
theorem jvU_eq_jvOfTrack (hF : F.Laws) : ∀ (i : F.ι) (s d : ℕ) (T : DTree (DNode R))
    (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)), ts.length = T.leaves →
    ps.length = countSome ts →
    Wa.jvU F eι Γ₀ gc i s d T ts ps = Wa.jvOfTrack F eι Γ₀ gc i s (V.trackU d T ts ps)
  | _, _, _, .leaf, _, _, _, _ => rfl
  | _, _, _, .node _ [], _, _, _, _ => rfl
  | i, s, d, .node ν [c], ts, ps, hl, hps => by
    have hlc : ts.length = c.leaves := by simpa [DTree.leaves, DTree.leavesL] using hl
    have htk : ts.take c.leaves = ts := List.take_of_length_le (by omega)
    have hpk : ps.take (countSome ts) = ps := List.take_of_length_le (by omega)
    have IH := jvU_eq_jvOfTrack hF i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
      (ps.take (countSome (ts.take c.leaves))) (by rw [htk]; exact hlc) (by rw [htk, hpk]; exact hps)
    have hc : Wa.jvU F eι Γ₀ gc i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
          (ps.take (countSome (ts.take c.leaves))) =
        Wa.jvOfTrack F eι Γ₀ gc (F.nextMember i (ITree.leaf ([] : List (Fin V.pieces))).word)
          (s + (ITree.leaf ([] : List (Fin V.pieces))).word.length)
          (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
            (ps.take (countSome (ts.take c.leaves)))) :=
      IH.trans (congrArg (fun j => Wa.jvOfTrack F eι Γ₀ gc j s
        (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
          (ps.take (countSome (ts.take c.leaves))))) (PhaseFamily.nextMember_nil hF i).symm)
    have hv : trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) d 1
        (R.dEdgeDim ((R.dOutputs ν).headD none)) (fun e _ b₂ => R.dCoeff laws ν e [b₂]) =
        trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) d 1
          (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
            (ps.take (countSome (ts.take c.leaves)))).dim (fun e _ b₂ => R.dCoeff laws ν e [b₂]) := by
      rw [dim_trackU]
    exact congrArg₂ (fun v r => JVTreeX.node [] v [] 0 (JVTreeX.leaf (Wa.leafValAt F (Γ₀ ++ lineUnits R) i [] 1
      fun _ q => R.regAt R.unit q) (extAt F eι gc i s [])) r) hv hc
  | i, s, d, .node ν (c₁ :: c₂ :: cs), ts, ps, hl, hps => by
    have hlsum : ts.length = c₁.leaves + DTree.leavesL (c₂ :: cs) := by
      simpa [DTree.leaves, DTree.leavesL] using hl
    have hsplit := DTree.countSome_take_add_drop ts c₁.leaves
    have htl₁ : (ts.take c₁.leaves).length = c₁.leaves := by simp; omega
    have hpl₁ : (ps.take (countSome (ts.take c₁.leaves))).length = countSome (ts.take c₁.leaves) := by
      simp; omega
    exact combJvU_eq_jvOfTrack hF i s ν d (c₂ :: cs) (R.dOutputs ν).tail (ts.drop c₁.leaves)
      (ps.drop (countSome (ts.take c₁.leaves))) [R.dEdgeDim ((R.dOutputs ν).headD none)]
      (Wa.jvU F eι Γ₀ gc i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves))))
      (R.dEdgeDim ((R.dOutputs ν).headD none)) (ps.take (countSome (ts.take c₁.leaves)))
      (DTree.nestU c₁ (ts.take c₁.leaves) (ps.take (countSome (ts.take c₁.leaves))))
      (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves))))
      (jvU_eq_jvOfTrack hF i s _ c₁ _ _ htl₁ hpl₁) (dim_trackU _ _ _ _)
      (DTree.word_nestU c₁ _ _ htl₁ hpl₁).symm (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
/-- **The comb of the tree of the fold is the tree of the fold along the comb of the tracks.** -/
theorem combJvU_eq_jvOfTrack (hF : F.Laws) (i : F.ι) (s : ℕ) (ν : DNode R) (d : ℕ) :
    ∀ (cs : List (DTree (DNode R))) (outs : List (Option (Option (Fin R.letters))))
    (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)) (dimsRev : List ℕ)
    (acc : JVTreeX L.K (ℕ × List (ℕ × ℕ))) (kacc : ℕ) (wacc : List (Fin V.pieces)) (tacc : ITree V.pieces)
    (accT : VTrack (V := V) tacc),
    acc = Wa.jvOfTrack F eι Γ₀ gc i s accT → accT.dim = kacc → wacc = tacc.word →
    ts.length = DTree.leavesL cs → ps.length = countSome ts →
    Wa.combJvU F eι Γ₀ gc i s ν d dimsRev acc kacc wacc cs outs ts ps =
      Wa.jvOfTrack F eι Γ₀ gc i s (V.combU ν d dimsRev accT kacc cs outs ts ps)
  | [], _, _, _, _, _, _, _, _, _, hacc, _, _, _, _ => hacc
  | [c], outs, ts, ps, dimsRev, acc, kacc, wacc, tacc, accT, hacc, hdim, hw, htl, hps => by
    subst hacc hdim hw
    have hlc : ts.length = c.leaves := by simpa [DTree.leavesL] using htl
    have htk : ts.take c.leaves = ts := List.take_of_length_le (by omega)
    have hpk : ps.take (countSome ts) = ps := List.take_of_length_le (by omega)
    have IH := jvU_eq_jvOfTrack hF (F.nextMember i tacc.word) (s + tacc.word.length)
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
    exact congrArg₂ (fun v r => JVTreeX.node [] v [] 0 (Wa.jvOfTrack F eι Γ₀ gc i s accT) r) hv IH
  | c :: c' :: cs, outs, ts, ps, dimsRev, acc, kacc, wacc, tacc, accT, hacc, hdim, hw, htl, hps => by
    subst hacc hdim hw
    have hlsum : ts.length = c.leaves + DTree.leavesL (c' :: cs) := by simpa [DTree.leavesL] using htl
    have hsplit := DTree.countSome_take_add_drop ts c.leaves
    have htl₁ : (ts.take c.leaves).length = c.leaves := by simp; omega
    have hpl₁ : (ps.take (countSome (ts.take c.leaves))).length = countSome (ts.take c.leaves) := by
      simp; omega
    have IH := jvU_eq_jvOfTrack hF (F.nextMember i tacc.word) (s + tacc.word.length)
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
    exact combJvU_eq_jvOfTrack hF i s ν d (c' :: cs) outs.tail (ts.drop c.leaves)
      (ps.drop (countSome (ts.take c.leaves))) (R.dEdgeDim (outs.headD none) :: dimsRev) _
      (accT.dim * R.dEdgeDim (outs.headD none)) (tacc.word ++ ps.take (countSome (ts.take c.leaves)))
      (ITree.node tacc (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))))
      (.node accT (V.trackU (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves)
          (ps.take (countSome (ts.take c.leaves))))
        (accT.dim * R.dEdgeDim (outs.headD none))
        fun i' b₁ b₂ => if i' = b₁ * R.dEdgeDim (outs.headD none) + b₂ then 1 else 0)
      (congrArg₂ (fun v r => JVTreeX.node [] v [] 0 (Wa.jvOfTrack F eι Γ₀ gc i s accT) r) hv IH) rfl
      (by rw [ITree.word_node, DTree.word_nestU c _ _ htl₁ hpl₁])
      (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
end

/-! ## The values other than the vector tables -/

/-- The tables, labels and extra component of a leaf: those of the family of the leaf, whatever its vectors. -/
theorem forgetV_leafValAt (Γ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (i : F.ι)
    (U : List (Fin V.pieces)) (k : ℕ) (cf : ℕ → ℕ → L.K) (e : ℕ × List (ℕ × ℕ)) :
    forgetV (Wa.leafValAt F Γ i U k cf, e) =
      (semTab R (leafFamAt F i U) (Wa.keysAt F i (.leaf U)), (F.F i).leafLabels U, e) :=
  rfl

/-- **The tables, labels and extra component of the root do not depend on the track nor on the line matrices**
(Section 15): only the vector tables read the vectors. -/
theorem forgetV_jvOfTrack (Γ₀' : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (conj : L.K →+* L.K) (c : ℕ)
    (i : F.ι) (s : ℕ) {t : ITree V.pieces} (S₁ S₂ : VTrack (V := V) t) :
    forgetV ((Wa.jvOfTrack F eι Γ₀ gc i s S₁).eval (P := recPres L) conj c A.keyExtAt) =
      forgetV ((Wa.jvOfTrack F eι Γ₀' gc i s S₂).eval (P := recPres L) conj c A.keyExtAt) := by
  induction S₁ generalizing i s with
  | leaf U k cf =>
    cases S₂ with
    | leaf _ k' cf' =>
      exact (forgetV_leafValAt (Γ₀ ++ lineUnits R) i U k cf (extAt F eι gc i s U)).trans
        (forgetV_leafValAt (Γ₀' ++ lineUnits R) i U k' cf' (extAt F eι gc i s U)).symm
  | @node l r a₁ b₁ k κ iha ihb =>
    cases S₂ with
    | node a₂ b₂ k' κ' =>
      rw [jvOfTrack_node, jvOfTrack_node]
      exact forgetV_joinValX conj c A.keyExtAt []
        (trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) k a₁.dim b₁.dim κ)
        (trackScheme (Γ₀' ++ lineUnits R).length Γ₀'.length (Fintype.card R.Reg) k' a₂.dim b₂.dim κ') [] 0
        (iha i s a₂) (ihb (F.nextMember i l.word) (s + l.word.length) b₂)

end PhaseWire

end SymPlGH.Evaluation.Odd.Record

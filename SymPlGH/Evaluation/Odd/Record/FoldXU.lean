module

public import SymPlGH.Evaluation.Odd.Record.FoldTreeU
public import SymPlGH.Evaluation.Odd.Record.JoinFoldX

/-!
# The tree of intervals of a tree state as a tree of the fold with the key extension

See Section 15.

The fold of the program reads the keys of a join through the key extension (`keyExt`): the extra component of a node
is the code of the member at its left end and the list of the pieces of its positions with their class codes (`extU`);
at a join the extension prints the schemes of all members (`allSchOf`) and the test keys of the member (`testsAt`)
from the extra components of the two halves, and the extra component of the join is that of its left half followed by
the list of the right half. The tree of the fold (`jvU`, `combJvU`) has the values of the leaves of the tree with keys
and vectors (`foldU`), its joins carrying only their vector schemes and the Gram key; it computes at its root the
values of the root of `foldU` with the extra component of its word (`jvU_eval`).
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

section FoldX

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

variable (V) in
/-- **The extra component of a node** at the member `i`, its positions starting at the offset `s`: the code of the
member and the list of the pieces of the word with their class codes. -/
def extU (i : Fam.ι) (s : ℕ) (W : List (Fin V.pieces)) : ℕ × List (ℕ × ℕ) :=
  ((eι i).val, (W.map Fin.val).zip (codesAt gc s W.length))

/-- The codes of `a + b` positions from `s` are the codes of `a` positions followed by the codes of `b` positions from
`s + a`. -/
theorem codesAt_add (s a b : ℕ) : codesAt gc s (a + b) = codesAt gc s a ++ codesAt gc (s + a) b := by
  unfold codesAt
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp [Function.comp, Nat.add_assoc]

/-- The key extension along a word has one entry per letter. -/
theorem length_extU (i : Fam.ι) (s : ℕ) (W : List (Fin V.pieces)) : (V.extU Fam eι gc i s W).2.length = W.length := by
  simp [extU, codesAt]

/-- **The extension at a join prints the schemes and the test keys of the join**: from the extra components of the
halves, the schemes of all members at the lengths of the halves and the test keys of the member of the left half at
the pieces and class codes of the join, and the extra component of the join. -/
theorem joinValX_keyExt (conj : L.K →+* L.K) (c : ℕ) (i : Fam.ι) (s : ℕ) (A B : List (Fin V.pieces))
    (vsch : List (List (VTerm L.K))) (gram : ℕ) (x₁ x₂ : NodeVal L.K) (j : Fam.ι) :
    joinValX (P := recPres L) conj c (V.keyExt M) [] vsch [] gram (x₁, V.extU Fam eι gc i s A)
        (x₂, V.extU Fam eι gc j (s + A.length) B) =
      (joinVal (recPres L) conj c (V.allSchOf M A.length B.length) vsch
          (V.testsAt Fam eι i ((A ++ B).map Fin.val) (codesAt gc s (A ++ B).length)) gram x₁ x₂,
        V.extU Fam eι gc i s (A ++ B)) := by
  have hlen₁ := length_extU Fam eι gc i s A
  have hlen₂ := length_extU Fam eι gc j (s + A.length) B
  have hzip : (V.extU Fam eι gc i s A).2 ++ (V.extU Fam eι gc j (s + A.length) B).2 =
      ((A ++ B).map Fin.val).zip (codesAt gc s (A ++ B).length) := by
    simp only [extU, List.map_append, List.length_append, codesAt_add]
    rw [List.zip_append (by simp [codesAt])]
  have hlenAB : (codesAt gc s (A ++ B).length).length = ((A ++ B).map Fin.val).length := by simp [codesAt]
  have hsch : (V.keyExt M).schP.run (V.extU Fam eι gc i s A, V.extU Fam eι gc j (s + A.length) B) =
      V.allSchOf M A.length B.length := by
    change (V.allSchProgram M).run (((eι i).val, (V.extU Fam eι gc i s A).2),
      ((eι j).val, (V.extU Fam eι gc j (s + A.length) B).2)) = _
    rw [allSchProgram_run, hlen₁, hlen₂]
  have htests : (V.keyExt M).testsProgram.run (V.extU Fam eι gc i s A, V.extU Fam eι gc j (s + A.length) B) =
      V.testsAt Fam eι i ((A ++ B).map Fin.val) (codesAt gc s (A ++ B).length) := by
    change V.testsAtProgram.run (((eι i).val, (V.extU Fam eι gc i s A).2),
      ((eι j).val, (V.extU Fam eι gc j (s + A.length) B).2)) = _
    rw [testsAtProgram_run, hzip, List.map_fst_zip hlenAB.symm.le, List.map_snd_zip hlenAB.le, List.length_zip,
      List.length_map, hlenAB, List.length_map, min_self]
    unfold testsAt
    rw [List.length_map]
  have hpost : ∀ (k : ℕ) (T : Tab (recPres L).K), (V.keyExt M).postP.run
      (((V.extU Fam eι gc i s A, V.extU Fam eι gc j (s + A.length) B), k), T) =
        ([], V.extU Fam eι gc i s (A ++ B)) := by
    intro k T
    change (V.keyExt M).postP.run (((((eι i).val, (V.extU Fam eι gc i s A).2),
      ((eι j).val, (V.extU Fam eι gc j (s + A.length) B).2)), k), T) = _
    rw [keyExt_postP, hzip]
    rfl
  simp only [joinValX, joinValXp, joinValXv, List.nil_append, hsch, htests, hpost, List.append_nil, List.length_nil,
    Prod.mk.eta]
  exact Prod.ext rfl rfl

variable (V) in
mutual
/-- **The tree of the fold of the tree of intervals with one-child joins**: the values of the leaves of `foldU` with
their extra components, and at every join its vector scheme and the Gram key `0`. -/
def jvU (i : Fam.ι) (s d : ℕ) : (T : DTree (DNode R)) → (ts : List (Option (Fin R.letters))) →
    (ps : List (Fin V.pieces)) → JVTreeX L.K (ℕ × List (ℕ × ℕ))
  | .leaf, ts, ps => .leaf (V.leafVal Fam eι (Γ₀ ++ lineUnits R) i (if (ts.headD none).isSome then ps.take 1 else [])
      d idCoeff) (V.extU Fam eι gc i s (if (ts.headD none).isSome then ps.take 1 else []))
  | .node ν [], _, _ => .leaf (V.leafVal Fam eι (Γ₀ ++ lineUnits R) i [] d
      fun e q => R.dCoeff laws ν e [] * R.regAt R.unit q) (V.extU Fam eι gc i s [])
  | .node ν [c], ts, ps => .node [] (trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) d 1
        (R.dEdgeDim ((R.dOutputs ν).headD none)) fun e _ b₂ => R.dCoeff laws ν e [b₂]) [] 0
      (.leaf (V.leafVal Fam eι (Γ₀ ++ lineUnits R) i [] 1 fun _ q => R.regAt R.unit q) (V.extU Fam eι gc i s []))
      (jvU i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
        (ps.take (countSome (ts.take c.leaves))))
  | .node ν (c₁ :: c₂ :: cs), ts, ps => combJvU i s ν d [R.dEdgeDim ((R.dOutputs ν).headD none)]
      (jvU i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves))))
      (R.dEdgeDim ((R.dOutputs ν).headD none)) (ps.take (countSome (ts.take c₁.leaves))) (c₂ :: cs)
      (R.dOutputs ν).tail (ts.drop c₁.leaves) (ps.drop (countSome (ts.take c₁.leaves)))
/-- **The comb of the children of a node in the tree of the fold**, after an accumulated left part with `kacc`
vectors on the word `wacc`. -/
def combJvU (i : Fam.ι) (s : ℕ) (ν : DNode R) (d : ℕ) (dimsRev : List ℕ) (acc : JVTreeX L.K (ℕ × List (ℕ × ℕ)))
    (kacc : ℕ) (wacc : List (Fin V.pieces)) : (cs : List (DTree (DNode R))) →
    (outs : List (Option (Option (Fin R.letters)))) → (ts : List (Option (Fin R.letters))) →
    (ps : List (Fin V.pieces)) → JVTreeX L.K (ℕ × List (ℕ × ℕ))
  | [], _, _, _ => acc
  | [c], outs, ts, ps => .node [] (trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) d kacc
        (R.dEdgeDim (outs.headD none)) fun e b₁ b₂ => R.dCoeff laws ν e
          (mixDecodeRev (R.dEdgeDim (outs.headD none) :: dimsRev) (b₁ * R.dEdgeDim (outs.headD none) + b₂))) [] 0
      acc (jvU (nextMember Fam i wacc) (s + wacc.length) (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves)
        (ps.take (countSome (ts.take c.leaves))))
  | c :: c' :: cs, outs, ts, ps => combJvU i s ν d (R.dEdgeDim (outs.headD none) :: dimsRev)
      (.node [] (trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg)
          (kacc * R.dEdgeDim (outs.headD none)) kacc (R.dEdgeDim (outs.headD none))
          fun i' b₁ b₂ => if i' = b₁ * R.dEdgeDim (outs.headD none) + b₂ then 1 else 0) [] 0
        acc (jvU (nextMember Fam i wacc) (s + wacc.length) (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves)
          (ps.take (countSome (ts.take c.leaves)))))
      (kacc * R.dEdgeDim (outs.headD none)) (wacc ++ ps.take (countSome (ts.take c.leaves))) (c' :: cs)
      outs.tail (ts.drop c.leaves) (ps.drop (countSome (ts.take c.leaves)))
end

/-- **A join of the tree of the fold computes the values of the join with keys and vectors**: from the values of its
halves, those of the halves of `joinU` with the extra components of their words, the member of the right half any. -/
theorem eval_nodeU (conj : L.K →+* L.K) (c : ℕ) (i j : Fam.ι) (s : ℕ) {lt rt : ITree V.pieces}
    (lF : V.FoldTree lt.word) (rF : V.FoldTree rt.word) (a : V.VTrack lt) (b : V.VTrack rt) (k k₁ k₂ : ℕ)
    (κ : ℕ → ℕ → ℕ → L.K) (ha : a.dim = k₁) (hb : b.dim = k₂) (l r : JVTreeX L.K (ℕ × List (ℕ × ℕ)))
    (hl : l.eval (P := recPres L) conj c (V.keyExt M) =
      (lF.toJV.eval (recPres L) conj c, V.extU Fam eι gc i s lt.word))
    (hr : r.eval (P := recPres L) conj c (V.keyExt M) =
      (rF.toJV.eval (recPres L) conj c, V.extU Fam eι gc j (s + lt.word.length) rt.word)) :
    (JVTreeX.node [] (trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) k k₁ k₂ κ) [] 0 l r).eval
        (P := recPres L) conj c (V.keyExt M) =
      ((V.joinU Fam eι Γ₀ gc i s lF rF a b k κ).toJV.eval (recPres L) conj c,
        V.extU Fam eι gc i s (ITree.node lt rt).word) := by
  subst ha hb
  refine (JVTreeX.eval_node (P := recPres L) conj c (V.keyExt M) _ _ _ _ l r).trans ?_
  rw [hl, hr]
  exact joinValX_keyExt Fam eι gc conj c i s lt.word rt.word _ 0 _ _ j

mutual
/-- **The tree of the fold computes the values of the tree with keys and vectors** (Section 15): its root has the
values of the root of `foldU` and the extra component of its word. -/
theorem jvU_eval (conj : L.K →+* L.K) (c : ℕ) : ∀ (i : Fam.ι) (s d : ℕ) (T : DTree (DNode R))
    (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)), ts.length = T.leaves →
    ps.length = countSome ts →
    (V.jvU Fam eι Γ₀ gc i s d T ts ps).eval (P := recPres L) conj c (V.keyExt M) =
      ((V.foldU Fam eι Γ₀ gc i s d T ts ps).toJV.eval (recPres L) conj c,
        V.extU Fam eι gc i s (DTree.nestU T ts ps).word)
  | _, _, _, .leaf, _, _, _, _ => rfl
  | _, _, _, .node _ [], _, _, _, _ => rfl
  | i, s, d, .node ν [c'], ts, ps, hl, hps => by
    have hlc : ts.length = c'.leaves := by simpa [DTree.leaves, DTree.leavesL] using hl
    have htk : ts.take c'.leaves = ts := List.take_of_length_le (by omega)
    have hpk : ps.take (countSome ts) = ps := List.take_of_length_le (by omega)
    have IH := jvU_eval conj c i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c' (ts.take c'.leaves)
      (ps.take (countSome (ts.take c'.leaves))) (by rw [htk]; exact hlc) (by rw [htk, hpk]; exact hps)
    exact eval_nodeU Fam eι Γ₀ gc conj c i i s (V.leafU Fam eι Γ₀ i [] 1 fun _ q => R.regAt R.unit q)
      (V.foldU Fam eι Γ₀ gc i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c' (ts.take c'.leaves)
        (ps.take (countSome (ts.take c'.leaves))))
      (.leaf [] 1 fun _ q => R.regAt R.unit q)
      (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c' (ts.take c'.leaves)
        (ps.take (countSome (ts.take c'.leaves)))) d 1 (R.dEdgeDim ((R.dOutputs ν).headD none))
      (fun e _ b₂ => R.dCoeff laws ν e [b₂]) rfl (dim_trackU _ _ _ _) _ _ rfl IH
  | i, s, d, .node ν (c₁ :: c₂ :: cs), ts, ps, hl, hps => by
    have hlsum : ts.length = c₁.leaves + DTree.leavesL (c₂ :: cs) := by
      simpa [DTree.leaves, DTree.leavesL] using hl
    have hsplit := DTree.countSome_take_add_drop ts c₁.leaves
    have htl₁ : (ts.take c₁.leaves).length = c₁.leaves := by simp; omega
    have hpl₁ : (ps.take (countSome (ts.take c₁.leaves))).length = countSome (ts.take c₁.leaves) := by
      simp; omega
    have IH := jvU_eval conj c i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
      (ps.take (countSome (ts.take c₁.leaves))) htl₁ hpl₁
    exact combJvU_eval conj c i s ν d (c₂ :: cs) (R.dOutputs ν).tail (ts.drop c₁.leaves)
      (ps.drop (countSome (ts.take c₁.leaves))) [R.dEdgeDim ((R.dOutputs ν).headD none)] _
      (R.dEdgeDim ((R.dOutputs ν).headD none)) (ps.take (countSome (ts.take c₁.leaves)))
      (DTree.nestU c₁ (ts.take c₁.leaves) (ps.take (countSome (ts.take c₁.leaves))))
      (V.foldU Fam eι Γ₀ gc i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves))))
      (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves)))) IH (dim_trackU _ _ _ _)
      (DTree.word_nestU c₁ _ _ htl₁ hpl₁).symm (by rw [List.length_drop]; omega)
      (by rw [List.length_drop]; omega)
/-- **The comb of the tree of the fold computes the values of the comb with keys and vectors.** -/
theorem combJvU_eval (conj : L.K →+* L.K) (c : ℕ) : ∀ (i : Fam.ι) (s : ℕ) (ν : DNode R) (d : ℕ)
    (cs : List (DTree (DNode R))) (outs : List (Option (Option (Fin R.letters))))
    (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)) (dimsRev : List ℕ)
    (acc : JVTreeX L.K (ℕ × List (ℕ × ℕ))) (kacc : ℕ) (wacc : List (Fin V.pieces)) (tacc : ITree V.pieces)
    (accF : V.FoldTree tacc.word) (accT : V.VTrack tacc),
    acc.eval (P := recPres L) conj c (V.keyExt M) =
      (accF.toJV.eval (recPres L) conj c, V.extU Fam eι gc i s tacc.word) →
    accT.dim = kacc → wacc = tacc.word → ts.length = DTree.leavesL cs → ps.length = countSome ts →
    (V.combJvU Fam eι Γ₀ gc i s ν d dimsRev acc kacc wacc cs outs ts ps).eval (P := recPres L) conj c
        (V.keyExt M) =
      ((V.combFoldU Fam eι Γ₀ gc i s ν d dimsRev accF accT kacc cs outs ts ps).toJV.eval (recPres L) conj c,
        V.extU Fam eι gc i s (List.foldl ITree.node tacc (DTree.nestUL cs ts ps)).word)
  | _, _, _, _, [], _, _, _, _, _, _, _, _, _, _, hacc, _, _, _, _ => hacc
  | i, s, ν, d, [c'], outs, ts, ps, dimsRev, acc, kacc, wacc, tacc, accF, accT, hacc, hdim, hw, htl, hps => by
    subst hw
    have hlc : ts.length = c'.leaves := by simpa [DTree.leavesL] using htl
    have htk : ts.take c'.leaves = ts := List.take_of_length_le (by omega)
    have hpk : ps.take (countSome ts) = ps := List.take_of_length_le (by omega)
    have IH := jvU_eval conj c (nextMember Fam i tacc.word) (s + tacc.word.length) (R.dEdgeDim (outs.headD none)) c'
      (ts.take c'.leaves) (ps.take (countSome (ts.take c'.leaves))) (by rw [htk]; exact hlc)
      (by rw [htk, hpk]; exact hps)
    exact eval_nodeU Fam eι Γ₀ gc conj c i (nextMember Fam i tacc.word) s accF
      (V.foldU Fam eι Γ₀ gc (nextMember Fam i tacc.word) (s + tacc.word.length) (R.dEdgeDim (outs.headD none)) c'
        (ts.take c'.leaves) (ps.take (countSome (ts.take c'.leaves))))
      accT (V.trackU (R.dEdgeDim (outs.headD none)) c' (ts.take c'.leaves) (ps.take (countSome (ts.take c'.leaves))))
      d kacc (R.dEdgeDim (outs.headD none))
      (fun e b₁ b₂ => R.dCoeff laws ν e (mixDecodeRev (R.dEdgeDim (outs.headD none) :: dimsRev)
        (b₁ * R.dEdgeDim (outs.headD none) + b₂))) hdim (dim_trackU _ _ _ _) _ _ hacc IH
  | i, s, ν, d, c' :: c'' :: cs, outs, ts, ps, dimsRev, acc, kacc, wacc, tacc, accF, accT, hacc, hdim, hw, htl,
      hps => by
    subst hw
    have hlsum : ts.length = c'.leaves + DTree.leavesL (c'' :: cs) := by simpa [DTree.leavesL] using htl
    have hsplit := DTree.countSome_take_add_drop ts c'.leaves
    have htl₁ : (ts.take c'.leaves).length = c'.leaves := by simp; omega
    have hpl₁ : (ps.take (countSome (ts.take c'.leaves))).length = countSome (ts.take c'.leaves) := by
      simp; omega
    have IH := jvU_eval conj c (nextMember Fam i tacc.word) (s + tacc.word.length) (R.dEdgeDim (outs.headD none)) c'
      (ts.take c'.leaves) (ps.take (countSome (ts.take c'.leaves))) htl₁ hpl₁
    have hnode := eval_nodeU Fam eι Γ₀ gc conj c i (nextMember Fam i tacc.word) s accF
      (V.foldU Fam eι Γ₀ gc (nextMember Fam i tacc.word) (s + tacc.word.length) (R.dEdgeDim (outs.headD none)) c'
        (ts.take c'.leaves) (ps.take (countSome (ts.take c'.leaves))))
      accT (V.trackU (R.dEdgeDim (outs.headD none)) c' (ts.take c'.leaves) (ps.take (countSome (ts.take c'.leaves))))
      (kacc * R.dEdgeDim (outs.headD none)) kacc (R.dEdgeDim (outs.headD none))
      (fun i' b₁ b₂ => if i' = b₁ * R.dEdgeDim (outs.headD none) + b₂ then 1 else 0) hdim (dim_trackU _ _ _ _) _ _
      hacc IH
    exact combJvU_eval conj c i s ν d (c'' :: cs) outs.tail (ts.drop c'.leaves)
      (ps.drop (countSome (ts.take c'.leaves))) (R.dEdgeDim (outs.headD none) :: dimsRev) _
      (kacc * R.dEdgeDim (outs.headD none)) (tacc.word ++ ps.take (countSome (ts.take c'.leaves)))
      (ITree.node tacc (DTree.nestU c' (ts.take c'.leaves) (ps.take (countSome (ts.take c'.leaves))))) _
      (.node accT (V.trackU (R.dEdgeDim (outs.headD none)) c' (ts.take c'.leaves)
          (ps.take (countSome (ts.take c'.leaves))))
        (kacc * R.dEdgeDim (outs.headD none))
        fun i' b₁ b₂ => if i' = b₁ * R.dEdgeDim (outs.headD none) + b₂ then 1 else 0) hnode rfl
      (by rw [show (ITree.node tacc (DTree.nestU c' (ts.take c'.leaves)
          (ps.take (countSome (ts.take c'.leaves))))).word =
          tacc.word ++ (DTree.nestU c' (ts.take c'.leaves) (ps.take (countSome (ts.take c'.leaves)))).word from rfl,
        DTree.word_nestU c' _ _ htl₁ hpl₁])
      (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
end

end FoldX

end VerificationData

end SymPlGH.Evaluation.Odd.Record

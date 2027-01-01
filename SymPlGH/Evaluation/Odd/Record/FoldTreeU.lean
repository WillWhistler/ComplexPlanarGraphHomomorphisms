module

public import SymPlGH.Evaluation.Odd.Record.UnaryTrack
public import SymPlGH.Evaluation.Odd.Record.LeafValues
public import SymPlGH.Evaluation.Odd.Record.FamilySteps

/-!
# The tree of intervals of a tree state with its keys and vectors, valid at the members of a family

See Section 15.

Along the tree of intervals with one-child joins (`DTree.nestU`) and its track (`trackU`), the tree with keys and
vectors (`foldU`, `combFoldU`) has at every join the keys of all members (`allKeysOf`), the vectors of the join of the
two tracks, the schemes of all members (`allSchOf`), the scheme of the track (`trackScheme`), the test keys of the
member at the left end of the join for the class codes of its positions (`testsAt`) and the Gram key `0` (`joinU`); at
every leaf its values at its member (`leafU`). The member of the right half of a join is the member reached after the
left half (`nextMember`), and the class code of a position is read from a function of the global position, the
positions of a subtree starting at an offset.

When the transport along the whole word is defined, the tree is valid at the member of its left end for the class map
read at the offset (`foldValid_foldU`), so the fold computes at its root the values of the family of its node
(`foldTree_eval`).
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
open VerShared (VTrack)
open VerShared (blockEquiv classAverageOp clsL clsR opCoords permOp)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

section Fold

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

/-- **The member reached after a word**, the member itself when the transport ends. -/
def nextMember (i : Fam.ι) (A : List (Fin V.pieces)) : Fam.ι := (Fam.trm i A).getD i

/-- **The class codes of the positions of a word of length `n` at the offset `s`.** -/
def codesAt (s n : ℕ) : List ℕ := (List.range n).map fun k => gc (s + k)

variable (V) in
/-- **A join of the tree of intervals with its keys and vectors** at the member `i`, the positions of the join starting
at the offset `s`: the keys of all members, the vectors of the join of two tracks, the schemes of all members, the
scheme of the track, the test keys of `i` for the class codes of its positions, and the Gram key `0`. -/
def joinU (i : Fam.ι) (s : ℕ) {lt rt : ITree V.pieces} (lF : V.FoldTree lt.word) (rF : V.FoldTree rt.word)
    (a : V.VTrack lt) (b : V.VTrack rt) (k : ℕ) (κ : ℕ → ℕ → ℕ → L.K) : V.FoldTree (ITree.node lt rt).word :=
  .node lF rF (V.allKeysOf Fam eι (.node lt rt)) ((VTrack.node a b k κ).vops (Γ₀ ++ lineUnits R))
    (V.allSchOf M lt.word.length rt.word.length)
    (trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) k a.dim b.dim κ)
    (V.testsAt Fam eι i ((ITree.node lt rt).word.map Fin.val) (codesAt gc s (ITree.node lt rt).word.length)) 0

variable (V) in
/-- **A leaf of the tree of intervals with its values** at the member `i`, for the leaf of a track with `k` vectors and
coefficients `A`. -/
def leafU (i : Fam.ι) (U : List (Fin V.pieces)) (k : ℕ) (A : ℕ → ℕ → L.K) : V.FoldTree (ITree.leaf U).word :=
  .leaf U (V.leafVal Fam eι (Γ₀ ++ lineUnits R) i U k A) (V.allKeysOf Fam eι (.leaf U))
    ((VTrack.leaf (V := V) U k A).vops (Γ₀ ++ lineUnits R))

variable (V) in
mutual
/-- **The tree of intervals with one-child joins of a tree with its keys and vectors**, at the member `i` of its left
end, its positions starting at the offset `s`, on the edge above the tree of dimension `d`. -/
def foldU (i : Fam.ι) (s d : ℕ) : (T : DTree (DNode R)) → (ts : List (Option (Fin R.letters))) →
    (ps : List (Fin V.pieces)) → V.FoldTree (DTree.nestU T ts ps).word
  | .leaf, ts, ps => V.leafU Fam eι Γ₀ i (if (ts.headD none).isSome then ps.take 1 else []) d idCoeff
  | .node ν [], _, _ => V.leafU Fam eι Γ₀ i [] d fun e q => R.dCoeff laws ν e [] * R.regAt R.unit q
  | .node ν [c], ts, ps => V.joinU Fam eι Γ₀ gc i s (V.leafU Fam eι Γ₀ i [] 1 fun _ q => R.regAt R.unit q)
      (foldU i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
        (ps.take (countSome (ts.take c.leaves))))
      (.leaf [] 1 fun _ q => R.regAt R.unit q)
      (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
        (ps.take (countSome (ts.take c.leaves)))) d fun e _ b₂ => R.dCoeff laws ν e [b₂]
  | .node ν (c₁ :: c₂ :: cs), ts, ps => combFoldU i s ν d [R.dEdgeDim ((R.dOutputs ν).headD none)]
      (foldU i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves))))
      (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves))))
      (R.dEdgeDim ((R.dOutputs ν).headD none)) (c₂ :: cs) (R.dOutputs ν).tail (ts.drop c₁.leaves)
      (ps.drop (countSome (ts.take c₁.leaves)))
/-- **The comb of the children of a node** with keys and vectors, after an accumulated left part. -/
def combFoldU (i : Fam.ι) (s : ℕ) (ν : DNode R) (d : ℕ) (dimsRev : List ℕ) {tacc : ITree V.pieces}
    (accF : V.FoldTree tacc.word) (accT : V.VTrack tacc) (kacc : ℕ) : (cs : List (DTree (DNode R))) →
    (outs : List (Option (Option (Fin R.letters)))) → (ts : List (Option (Fin R.letters))) →
    (ps : List (Fin V.pieces)) → V.FoldTree (List.foldl ITree.node tacc (DTree.nestUL cs ts ps)).word
  | [], _, _, _ => accF
  | [c], outs, ts, ps => V.joinU Fam eι Γ₀ gc i s accF
      (foldU (nextMember Fam i tacc.word) (s + tacc.word.length) (R.dEdgeDim (outs.headD none)) c
        (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))
      accT (V.trackU (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))
      d fun e b₁ b₂ => R.dCoeff laws ν e (mixDecodeRev (R.dEdgeDim (outs.headD none) :: dimsRev)
        (b₁ * R.dEdgeDim (outs.headD none) + b₂))
  | c :: c' :: cs, outs, ts, ps => combFoldU i s ν d (R.dEdgeDim (outs.headD none) :: dimsRev)
      (V.joinU Fam eι Γ₀ gc i s accF
        (foldU (nextMember Fam i tacc.word) (s + tacc.word.length) (R.dEdgeDim (outs.headD none)) c
          (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))
        accT (V.trackU (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))
        (kacc * R.dEdgeDim (outs.headD none))
        fun i' b₁ b₂ => if i' = b₁ * R.dEdgeDim (outs.headD none) + b₂ then 1 else 0)
      (.node accT (V.trackU (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves)
          (ps.take (countSome (ts.take c.leaves))))
        (kacc * R.dEdgeDim (outs.headD none))
        fun i' b₁ b₂ => if i' = b₁ * R.dEdgeDim (outs.headD none) + b₂ then 1 else 0)
      (kacc * R.dEdgeDim (outs.headD none)) (c' :: cs) outs.tail (ts.drop c.leaves)
      (ps.drop (countSome (ts.take c.leaves)))
end

/-! ## The keys and the vectors of the tree -/

mutual
/-- **The keys of the root of the tree are the keys of all members at its word.** -/
theorem ops_foldU (i : Fam.ι) (s d : ℕ) : ∀ (T : DTree (DNode R)) (ts : List (Option (Fin R.letters)))
    (ps : List (Fin V.pieces)), (V.foldU Fam eι Γ₀ gc i s d T ts ps).ops = V.allKeysOf Fam eι (DTree.nestU T ts ps)
  | .leaf, _, _ => rfl
  | .node _ [], _, _ => rfl
  | .node _ [_], _, _ => rfl
  | .node ν (c₁ :: c₂ :: cs), _, _ => ops_combFoldU i s ν d (c₂ :: cs) _ _ _ _ _ _ _ _
    (ops_foldU i s _ c₁ _ _) (List.cons_ne_nil _ _)
/-- The keys of the fold over the children of a node are all keys of the tree of intervals of the nested children,
when the keys of the accumulated tree are. -/
theorem ops_combFoldU (i : Fam.ι) (s : ℕ) (ν : DNode R) (d : ℕ) : ∀ (cs : List (DTree (DNode R)))
    (outs : List (Option (Option (Fin R.letters)))) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces))
    (dimsRev : List ℕ) (tacc : ITree V.pieces) (accF : V.FoldTree tacc.word) (accT : V.VTrack tacc) (kacc : ℕ),
    accF.ops = V.allKeysOf Fam eι tacc → cs ≠ [] →
    (V.combFoldU Fam eι Γ₀ gc i s ν d dimsRev accF accT kacc cs outs ts ps).ops =
      V.allKeysOf Fam eι (List.foldl ITree.node tacc (DTree.nestUL cs ts ps))
  | [], _, _, _, _, _, _, _, _, _, h => absurd rfl h
  | [_], _, _, _, _, _, _, _, _, _, _ => rfl
  | _ :: c' :: cs, _, _, _, _, _, _, _, _, _, _ =>
    ops_combFoldU i s ν d (c' :: cs) _ _ _ _ _ _ _ _ rfl (List.cons_ne_nil _ _)
end

mutual
/-- **The vectors of the root of the tree are the vectors of the root of the track.** -/
theorem vops_foldU (i : Fam.ι) (s d : ℕ) : ∀ (T : DTree (DNode R)) (ts : List (Option (Fin R.letters)))
    (ps : List (Fin V.pieces)),
    (V.foldU Fam eι Γ₀ gc i s d T ts ps).vops = (V.trackU d T ts ps).vops (Γ₀ ++ lineUnits R)
  | .leaf, _, _ => rfl
  | .node _ [], _, _ => rfl
  | .node _ [_], _, _ => rfl
  | .node ν (c₁ :: c₂ :: cs), _, _ => vops_combFoldU i s ν d (c₂ :: cs) _ _ _ _ _ _ _ _
    (vops_foldU i s _ c₁ _ _) (List.cons_ne_nil _ _)
/-- The vectors of the fold over the children of a node are those of the combined track of the children, when the
vectors of the accumulated tree are. -/
theorem vops_combFoldU (i : Fam.ι) (s : ℕ) (ν : DNode R) (d : ℕ) : ∀ (cs : List (DTree (DNode R)))
    (outs : List (Option (Option (Fin R.letters)))) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces))
    (dimsRev : List ℕ) (tacc : ITree V.pieces) (accF : V.FoldTree tacc.word) (accT : V.VTrack tacc) (kacc : ℕ),
    accF.vops = accT.vops (Γ₀ ++ lineUnits R) → cs ≠ [] →
    (V.combFoldU Fam eι Γ₀ gc i s ν d dimsRev accF accT kacc cs outs ts ps).vops =
      (V.combU ν d dimsRev accT kacc cs outs ts ps).vops (Γ₀ ++ lineUnits R)
  | [], _, _, _, _, _, _, _, _, _, h => absurd rfl h
  | [_], _, _, _, _, _, _, _, _, _, _ => rfl
  | _ :: c' :: cs, _, _, _, _, _, _, _, _, _, _ =>
    vops_combFoldU i s ν d (c' :: cs) _ _ _ _ _ _ _ _ rfl (List.cons_ne_nil _ _)
end

/-! ## Validity -/

/-- **The class codes of a class map read at an offset.** -/
theorem classCodes_offset {C : Type} (G : ℕ → C) (code : C → ℕ) (s n : ℕ) :
    classCodes (fun k : Fin n => G (s + k.val)) code = codesAt (code ∘ G) s n := by
  apply List.ext_getElem (by simp [classCodes, codesAt])
  intro k h1 h2
  simp [classCodes, codesAt]

end Fold
end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
section Fold
variable {M : ℕ} (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

/-- The classes of the left part of `A ++ B` at an offset are the classes at the same offset. -/
theorem clsL_offset {C : Type} (G : ℕ → C) (s : ℕ) (A B : List (Fin V.pieces)) :
    clsL A B (fun k : Fin (A ++ B).length => G (s + k.val)) = fun k : Fin A.length => G (s + k.val) := by
  funext a
  simp [clsL, blockEquiv]

/-- The classes of the right part of `A ++ B` at an offset are the classes shifted by the length of `A`. -/
theorem clsR_offset {C : Type} (G : ℕ → C) (s : ℕ) (A B : List (Fin V.pieces)) :
    clsR A B (fun k : Fin (A ++ B).length => G (s + k.val)) =
      fun k : Fin B.length => G (s + A.length + k.val) := by
  funext b
  simp [clsR, blockEquiv, Nat.add_assoc]

end Fold
end VerShared

namespace VerificationData
open VerShared (VTrack VTrack.vSchemeSplits clsL_offset clsR_offset)

open VerShared (blockEquiv classAverageOp clsL clsR opCoords permOp)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
section Fold
variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

/-- **The transport along a word whose extension is transported is defined.** -/
theorem trm_left_of_isSome (hstep : Fam.Stepwise) (i : Fam.ι) (A B : List (Fin V.pieces))
    (h : (Fam.trm i (A ++ B)).isSome) : Fam.trm i A = some (nextMember Fam i A) := by
  rw [VerFamily.trm_append hstep] at h
  unfold nextMember
  cases hA : Fam.trm i A with
  | none => rw [hA] at h; simp at h
  | some j => rfl

/-- In a stepwise family, a defined transfer along `A ++ B` gives a defined transfer along `B` from the member after
`A`. -/
theorem trm_right_of_isSome (hstep : Fam.Stepwise) (i : Fam.ι) (A B : List (Fin V.pieces))
    (h : (Fam.trm i (A ++ B)).isSome) : (Fam.trm (nextMember Fam i A) B).isSome := by
  have hA := trm_left_of_isSome Fam hstep i A B h
  rw [VerFamily.trm_append hstep, hA] at h
  simpa using h

/-- **The rest of a word of live pieces is live at the member reached after its beginning.** -/
theorem liveWord_right_nextMember (hlt : Fam.LiveTransports) (hstep : Fam.Stepwise) (i : Fam.ι)
    (A B : List (Fin V.pieces)) (h : (Fam.F i).LiveWord (A ++ B)) : (Fam.F (nextMember Fam i A)).LiveWord B :=
  hlt.right (trm_left_of_isSome Fam hstep i A B (hlt.isSome i _ h)) h

/-- A list of naturals below the length of a list, as indices. -/
def finsOf {α : Type} (ops : List α) (l : List ℕ) (h : ∀ q ∈ l, q < ops.length) : List (Fin ops.length) :=
  l.attach.map fun q => ⟨q.1, h q.1 q.2⟩

/-- The values of the indices of a list of positions below the length are the positions. -/
theorem finsOf_val {α : Type} (ops : List α) (l : List ℕ) (h : ∀ q ∈ l, q < ops.length) :
    (finsOf ops l h).map Fin.val = l := by
  simp [finsOf]

/-- **The test keys of a member index keys of all members.** -/
theorem testsAt_lt (t : ITree V.pieces) (i : Fam.ι) (cs : List ℕ) :
    ∀ q ∈ V.testsAt Fam eι i (t.word.map Fin.val) cs, q < (V.allKeysOf Fam eι t).length := by
  intro q hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
  have hc' := testCodesOf_lt t cs hc
  rw [length_allKeysOf, List.length_map]
  have hi := (eι i).isLt
  calc (eι i).val * V.codeCount t.word.length + c < ((eι i).val + 1) * V.codeCount t.word.length := by
        rw [Nat.succ_mul]; omega
    _ ≤ M * V.codeCount t.word.length := Nat.mul_le_mul_right _ hi

/-- **The first key of all members is the unit.** -/
theorem allKeysOf_get_zero (hM0 : 0 < M) (t : ITree V.pieces) (h : 0 < (V.allKeysOf Fam eι t).length) :
    (V.allKeysOf Fam eι t).get ⟨0, h⟩ = 1 := by
  have hc := codeCount_pos (V := V) t.word.length
  have e := allKeysOf_getD Fam eι t (eι.symm ⟨0, hM0⟩) (c := 0) hc
  rw [Equiv.apply_symm_apply, Nat.zero_mul, Nat.add_zero] at e
  rw [List.get_eq_getElem, ← List.getD_eq_getElem _ (0 : Matrix _ _ L.K) h, e,
    List.getD_eq_getElem _ _ (by rw [length_memberKeys]; exact hc)]
  exact keysOf_get_zero (V := V.memberOf Fam (eι.symm ⟨0, hM0⟩)) t _

/-- **A join is valid at the member of its left end** (Section 15): with its halves valid at the member
of the left end and at the member reached after the left half, the keys and the vectors of the halves those of all
members and of the tracks, the letters of the classes the pieces, and the transport along the word of the join
defined. -/
theorem foldValid_joinU (hlt : Fam.LiveTransports) (hstep : Fam.Stepwise) (hM0 : 0 < M) {C : Type} [Fintype C]
    [DecidableEq C] (G : ℕ → C)
    (code : C → ℕ) (hcode : Function.Injective code) (letterOf : C → Option (Fin V.pieces)) (hgc : gc = code ∘ G)
    (i : Fam.ι) (s : ℕ) {lt rt : ITree V.pieces} (lF : V.FoldTree lt.word) (rF : V.FoldTree rt.word)
    (a : V.VTrack lt) (b : V.VTrack rt) (k : ℕ) (κ : ℕ → ℕ → ℕ → L.K)
    (hl : FoldValid Fam i lt.word (fun q => G (s + q.val)) lF)
    (hr : FoldValid Fam (nextMember Fam i lt.word) rt.word (fun q => G (s + lt.word.length + q.val)) rF)
    (hlo : lF.ops = V.allKeysOf Fam eι lt) (hro : rF.ops = V.allKeysOf Fam eι rt)
    (hlv : lF.vops = a.vops (Γ₀ ++ lineUnits R)) (hrv : rF.vops = b.vops (Γ₀ ++ lineUnits R))
    (hlet : ∀ q (hq : q < (ITree.node lt rt).word.length), letterOf (G (s + q)) = some (ITree.node lt rt).word[q])
    (hlive : (Fam.F i).LiveWord (ITree.node lt rt).word) :
    FoldValid Fam i (ITree.node lt rt).word (fun q => G (s + q.val)) (V.joinU Fam eι Γ₀ gc i s lF rF a b k κ) := by
  have hcls : ∀ x y : Fin (ITree.node lt rt).word.length, G (s + x.val) = G (s + y.val) →
      (ITree.node lt rt).word.get x = (ITree.node lt rt).word.get y := by
    intro x y hxy
    refine Option.some_injective _ ?_
    rw [List.get_eq_getElem, List.get_eq_getElem, ← hlet x.val x.isLt, ← hlet y.val y.isLt, hxy]
  have hcodes : classCodes (fun q : Fin (ITree.node lt rt).word.length => G (s + q.val)) code =
      codesAt gc s (ITree.node lt rt).word.length := by
    rw [classCodes_offset, hgc]
  have hlt' := testsAt_lt Fam eι (.node lt rt) i (codesAt gc s (ITree.node lt rt).word.length)
  have hpos : 0 < (V.allKeysOf Fam eι (.node lt rt)).length := by
    rw [length_allKeysOf]
    exact Nat.mul_pos hM0 (codeCount_pos _)
  have htr := trm_left_of_isSome Fam hstep i lt.word rt.word (hlt.isSome i _ hlive)
  have hl' : FoldValid Fam i lt.word
      (clsL lt.word rt.word (fun q : Fin (lt.word ++ rt.word).length => G (s + q.val))) lF := by
    rw [clsL_offset]
    exact hl
  have hr' : FoldValid Fam (nextMember Fam i lt.word) rt.word
      (clsR lt.word rt.word (fun q : Fin (lt.word ++ rt.word).length => G (s + q.val))) rF := by
    rw [clsR_offset]
    exact hr
  have hW1 : ∀ g ∈ classThreeCycles (fun q : Fin (lt.word ++ rt.word).length => G (s + q.val)),
      ∀ S : (V.memberOf Fam i).NMor [] (lt.word ++ rt.word),
        S.ω = opCoords (V := (V.memberOf Fam i).toShared) (lt.word ++ rt.word) ((V.memberOf Fam i).permOp (lt.word ++
            rt.word) g) →
          ∃ n, (V.memberOf Fam i).stateMat (lt.word ++ rt.word) S =
            (V.allKeysOf Fam eι (.node lt rt)).get ((finsOf (V.allKeysOf Fam eι (.node lt rt)) _ hlt').get n) := by
    intro g hg S hS
    obtain ⟨q, hq, hst⟩ := allKeys_tests_complete Fam eι (.node lt rt) i _ code hcls g hg S hS
    rw [hcodes, ← finsOf_val (V.allKeysOf Fam eι (.node lt rt)) _ hlt'] at hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    obtain ⟨n, hn⟩ := List.get_of_mem hx
    refine ⟨n, hst.trans ?_⟩
    rw [hn, List.get_eq_getElem, List.getD_eq_getElem _ _ x.isLt]
  have hW2 : ∀ n, ∃ g ∈ classThreeCycles (fun q : Fin (lt.word ++ rt.word).length => G (s + q.val)),
      ∃ S : (V.memberOf Fam i).NMor [] (lt.word ++ rt.word),
        S.ω = opCoords (V := (V.memberOf Fam i).toShared) (lt.word ++ rt.word) ((V.memberOf Fam i).permOp (lt.word ++
            rt.word) g) ∧
          (V.memberOf Fam i).stateMat (lt.word ++ rt.word) S =
            (V.allKeysOf Fam eι (.node lt rt)).get ((finsOf (V.allKeysOf Fam eι (.node lt rt)) _ hlt').get n) := by
    intro n
    obtain ⟨q, hqd⟩ : ∃ q, q = ((finsOf (V.allKeysOf Fam eι (.node lt rt)) _ hlt').get n).val := ⟨_, rfl⟩
    have hmem : q ∈ V.testsAt Fam eι i ((ITree.node lt rt).word.map Fin.val)
        (codesAt gc s (ITree.node lt rt).word.length) := by
      have h := List.mem_map_of_mem (f := Fin.val) (List.get_mem (finsOf (V.allKeysOf Fam eι (.node lt rt)) _ hlt') n)
      rw [finsOf_val] at h
      rw [hqd]
      exact h
    rw [← hcodes] at hmem
    obtain ⟨g, hg, S, hS, hst⟩ := allKeys_tests_sound Fam eι (.node lt rt) i _ code hcode hcls hlive q hmem
    refine ⟨g, hg, S, hS, hst.trans ?_⟩
    rw [hqd, List.getD_eq_getElem _ _ ((finsOf (V.allKeysOf Fam eι (.node lt rt)) _ hlt').get n).isLt]
    rfl
  have hv := FoldValid.node i (nextMember Fam i lt.word) (fun q : Fin (lt.word ++ rt.word).length => G (s + q.val))
    lF rF (V.allKeysOf Fam eι (.node lt rt)) ((VTrack.node a b k κ).vops (Γ₀ ++ lineUnits R))
    (V.allSchOf M lt.word.length rt.word.length)
    (trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) k a.dim b.dim κ)
    (finsOf (V.allKeysOf Fam eι (.node lt rt)) _ hlt') ⟨0, hpos⟩ htr hl' hr' (List.ne_nil_of_length_pos hpos)
    (by rw [hlo, hro]; exact allKeys_schemeSplits Fam eι lt rt)
    (by rw [hlv, hrv]; exact VTrack.vSchemeSplits Γ₀ a b k κ)
    (allKeysOf_get_zero Fam eι hM0 (.node lt rt) hpos) hW1 hW2
  have e := finsOf_val (V.allKeysOf Fam eι (.node lt rt)) _ hlt'
  have hτ : V.joinU Fam eι Γ₀ gc i s lF rF a b k κ = .node lF rF (V.allKeysOf Fam eι (.node lt rt))
      ((VTrack.node a b k κ).vops (Γ₀ ++ lineUnits R)) (V.allSchOf M lt.word.length rt.word.length)
      (trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) k a.dim b.dim κ)
      ((finsOf (V.allKeysOf Fam eι (.node lt rt)) _ hlt').map Fin.val) (⟨0, hpos⟩ : Fin _).val := by
    rw [e]
    rfl
  rw [hτ]
  exact hv

end Fold
end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
section Fold
variable {M : ℕ} (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

/-- The letters of the classes along a word carry over to an equal word. -/
theorem classLetters_of_eq {C : Type} (G : ℕ → C) (letterOf : C → Option (Fin V.pieces)) (s : ℕ)
    {W W' : List (Fin V.pieces)} (h : W = W') (hl : ∀ q (hq : q < W'.length), letterOf (G (s + q)) = some W'[q]) :
    ∀ q (hq : q < W.length), letterOf (G (s + q)) = some W[q] := by
  subst h
  exact hl

/-- The letters of the classes along `A ++ ps` give the letters along `ps` after `A`. -/
theorem classLetters_drop {C : Type} (G : ℕ → C) (letterOf : C → Option (Fin V.pieces)) (s : ℕ)
    (A ps : List (Fin V.pieces)) (hl : ∀ q (hq : q < (A ++ ps).length), letterOf (G (s + q)) = some (A ++ ps)[q]) :
    ∀ q (hq : q < ps.length), letterOf (G (s + A.length + q)) = some ps[q] := by
  intro q hq
  have h := hl (A.length + q) (by simp; omega)
  rw [List.getElem_append_right (by omega)] at h
  simpa [Nat.add_assoc] using h

/-- The letters of the classes along `A ++ ps` give the letters along `A ++ ps.take n`. -/
theorem classLetters_take {C : Type} (G : ℕ → C) (letterOf : C → Option (Fin V.pieces)) (s : ℕ)
    (A ps : List (Fin V.pieces)) (n : ℕ)
    (hl : ∀ q (hq : q < (A ++ ps).length), letterOf (G (s + q)) = some (A ++ ps)[q]) :
    ∀ q (hq : q < (A ++ ps.take n).length), letterOf (G (s + q)) = some (A ++ ps.take n)[q] := by
  intro q hq
  have hq' : q < (A ++ ps).length := by simp at hq ⊢; omega
  rw [hl q hq']
  by_cases hqa : q < A.length
  · rw [List.getElem_append_left hqa, List.getElem_append_left hqa]
  · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega), List.getElem_take]

end Fold
end VerShared

namespace VerificationData
open VerShared (classLetters_drop classLetters_of_eq classLetters_take)

open VerShared (blockEquiv classAverageOp clsL clsR opCoords permOp)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
section Fold
variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

/-- In a stepwise family, the member after the empty word is the member itself. -/
theorem nextMember_nil (hstep : Fam.Stepwise) (i : Fam.ι) : nextMember Fam i ([] : List (Fin V.pieces)) = i := by
  obtain ⟨_, h⟩ := hstep
  unfold nextMember
  rw [(h i).1]
  rfl

variable {Γ₀} in
mutual
/-- **The tree of intervals with one-child joins is valid at the member of its left end** (Section 15): when its
word is live at that member and the letters of the classes are the pieces. -/
theorem foldValid_foldU (hlt : Fam.LiveTransports) (hstep : Fam.Stepwise) (hM : ∀ i, (V.memberOf Fam i).ActMul)
    (hM0 : 0 < M) {C : Type} [Fintype C] [DecidableEq C] (G : ℕ → C) (code : C → ℕ) (hcode : Function.Injective code)
    (letterOf : C → Option (Fin V.pieces)) (hgc : gc = code ∘ G) : ∀ (i : Fam.ι) (s d : ℕ) (T : DTree (DNode R))
    (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)), ts.length = T.leaves →
    ps.length = countSome ts → (∀ q (hq : q < ps.length), letterOf (G (s + q)) = some ps[q]) →
    (Fam.F i).LiveWord ps →
    FoldValid Fam i (DTree.nestU T ts ps).word (fun q => G (s + q.val)) (V.foldU Fam eι Γ₀ gc i s d T ts ps)
  | i, _, d, .leaf, ts, ps, _, _, _, _ =>
    foldValid_leaf Fam eι (Γ₀ ++ lineUnits R) hM hM0 i (U := if (ts.headD none).isSome then ps.take 1 else [])
      (by split_ifs <;> simp) _ d idCoeff
  | i, _, d, .node _ [], _, _, _, _, _, _ =>
    foldValid_leaf Fam eι (Γ₀ ++ lineUnits R) hM hM0 i (U := []) (Nat.zero_le 1) _ d _
  | i, s, _, .node ν [c], ts, ps, hl, hps, hlet, hlive => by
    have hlc : ts.length = c.leaves := by simpa [DTree.leaves, DTree.leavesL] using hl
    have htk : ts.take c.leaves = ts := List.take_of_length_le (by omega)
    have hpk : ps.take (countSome ts) = ps := List.take_of_length_le (by omega)
    have hword : (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word = ps := by
      rw [htk, hpk]
      exact DTree.word_nestU c ts ps hlc hps
    have hc := foldValid_foldU hlt hstep hM hM0 G code hcode letterOf hgc i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c
      (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))) (by rw [htk]; exact hlc)
      (by rw [htk, hpk]; exact hps) (by rw [htk, hpk]; exact hlet) (by rw [htk, hpk]; exact hlive)
    have hr : FoldValid Fam (nextMember Fam i (ITree.leaf ([] : List (Fin V.pieces))).word)
        (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word
        (fun q => G (s + (ITree.leaf ([] : List (Fin V.pieces))).word.length + q.val))
        (V.foldU Fam eι Γ₀ gc i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
          (ps.take (countSome (ts.take c.leaves)))) := by
      have e1 : nextMember Fam i (ITree.leaf ([] : List (Fin V.pieces))).word = i := nextMember_nil Fam hstep i
      have e2 : (fun q : Fin (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word.length =>
          G (s + (ITree.leaf ([] : List (Fin V.pieces))).word.length + q.val)) = fun q => G (s + q.val) := by
        funext q
        simp [ITree.word]
      rw [e1, e2]
      exact hc
    have hwn : (ITree.node (ITree.leaf ([] : List (Fin V.pieces)))
        (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))).word = ps := by
      rw [show (ITree.node (ITree.leaf ([] : List (Fin V.pieces)))
        (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))).word =
          [] ++ (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word from rfl,
        List.nil_append, hword]
    exact foldValid_joinU Fam eι Γ₀ gc hlt hstep hM0 G code hcode letterOf hgc i s _ _ _ _ _ _
      (foldValid_leaf Fam eι (Γ₀ ++ lineUnits R) hM hM0 i (by simp) _ 1 _) hr rfl (ops_foldU Fam eι Γ₀ gc _ _ _ _ _ _)
      rfl (vops_foldU Fam eι Γ₀ gc _ _ _ _ _ _) (classLetters_of_eq G letterOf s hwn hlet) (by rw [hwn]; exact hlive)
  | i, s, _, .node ν (c₁ :: c₂ :: cs), ts, ps, hl, hps, hlet, hlive => by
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
    have hc₁ := foldValid_foldU hlt hstep hM hM0 G code hcode letterOf hgc i s (R.dEdgeDim ((R.dOutputs ν).headD none))
      c₁ (ts.take c₁.leaves) (ps.take (countSome (ts.take c₁.leaves))) htl₁ hpl₁
      (fun q hq => by
        rw [List.getElem_take]
        exact hlet q (by simp at hq; omega)) hlive₁
    exact foldValid_combFoldU hlt hstep hM hM0 G code hcode letterOf hgc i s ν _ (c₂ :: cs) _ (ts.drop c₁.leaves)
      (ps.drop (countSome (ts.take c₁.leaves))) _ _ _ _ _ hc₁ (ops_foldU Fam eι Γ₀ gc _ _ _ _ _ _)
      (vops_foldU Fam eι Γ₀ gc _ _ _ _ _ _) (List.cons_ne_nil _ _) (by simp; omega) (by simp; omega)
      (classLetters_of_eq G letterOf s (by rw [hword₁, List.take_append_drop]) hlet)
      (by rw [hword₁, List.take_append_drop]; exact hlive)
/-- **The comb of the children of a node is valid at the member of its left end.** -/
theorem foldValid_combFoldU (hlt : Fam.LiveTransports) (hstep : Fam.Stepwise) (hM : ∀ i, (V.memberOf Fam i).ActMul)
    (hM0 : 0 < M) {C : Type} [Fintype C] [DecidableEq C] (G : ℕ → C) (code : C → ℕ) (hcode : Function.Injective code)
    (letterOf : C → Option (Fin V.pieces)) (hgc : gc = code ∘ G) : ∀ (i : Fam.ι) (s : ℕ) (ν : DNode R) (d : ℕ)
    (cs : List (DTree (DNode R))) (outs : List (Option (Option (Fin R.letters))))
    (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)) (dimsRev : List ℕ) (tacc : ITree V.pieces)
    (accF : V.FoldTree tacc.word) (accT : V.VTrack tacc) (kacc : ℕ),
    FoldValid Fam i tacc.word (fun q => G (s + q.val)) accF → accF.ops = V.allKeysOf Fam eι tacc →
    accF.vops = accT.vops (Γ₀ ++ lineUnits R) → cs ≠ [] → ts.length = DTree.leavesL cs →
    ps.length = countSome ts →
    (∀ q (hq : q < (tacc.word ++ ps).length), letterOf (G (s + q)) = some (tacc.word ++ ps)[q]) →
    (Fam.F i).LiveWord (tacc.word ++ ps) →
    FoldValid Fam i (List.foldl ITree.node tacc (DTree.nestUL cs ts ps)).word (fun q => G (s + q.val))
      (V.combFoldU Fam eι Γ₀ gc i s ν d dimsRev accF accT kacc cs outs ts ps)
  | _, _, _, _, [], _, _, _, _, _, _, _, _, _, _, _, hne, _, _, _, _ => absurd rfl hne
  | i, s, ν, d, [c], outs, ts, ps, dimsRev, tacc, accF, accT, kacc, hacc, hao, hav, _, htl, hps, hlet, hlive => by
    have hlc : ts.length = c.leaves := by simpa [DTree.leavesL] using htl
    have htk : ts.take c.leaves = ts := List.take_of_length_le (by omega)
    have hpk : ps.take (countSome ts) = ps := List.take_of_length_le (by omega)
    have hword : (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word = ps := by
      rw [htk, hpk]
      exact DTree.word_nestU c ts ps hlc hps
    have hc := foldValid_foldU hlt hstep hM hM0 G code hcode letterOf hgc (nextMember Fam i tacc.word)
      (s + tacc.word.length) (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves)
      (ps.take (countSome (ts.take c.leaves))) (by rw [htk]; exact hlc) (by rw [htk, hpk]; exact hps)
      (by rw [htk, hpk]; exact classLetters_drop G letterOf s tacc.word ps hlet)
      (by rw [htk, hpk]; exact liveWord_right_nextMember Fam hlt hstep i tacc.word ps hlive)
    have hwn : (ITree.node tacc
        (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))).word = tacc.word ++ ps := by
      rw [show (ITree.node tacc (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))).word =
        tacc.word ++ (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word from rfl, hword]
    exact foldValid_joinU Fam eι Γ₀ gc hlt hstep hM0 G code hcode letterOf hgc i s accF _ accT _ d _ hacc hc hao
      (ops_foldU Fam eι Γ₀ gc _ _ _ _ _ _) hav (vops_foldU Fam eι Γ₀ gc _ _ _ _ _ _)
      (classLetters_of_eq G letterOf s hwn hlet) (by rw [hwn]; exact hlive)
  | i, s, ν, d, c :: c' :: cs, outs, ts, ps, dimsRev, tacc, accF, accT, kacc, hacc, hao, hav, _, htl, hps, hlet,
      hlive => by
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
    have hall : tacc.word ++ ps = (tacc.word ++ ps.take (countSome (ts.take c.leaves))) ++
        ps.drop (countSome (ts.take c.leaves)) := by
      rw [List.append_assoc, List.take_append_drop]
    have hlive₁ : (Fam.F i).LiveWord (tacc.word ++ ps.take (countSome (ts.take c.leaves))) := fun p hp =>
      hlive p (by rw [hall]; exact List.mem_append_left _ hp)
    have hc := foldValid_foldU hlt hstep hM hM0 G code hcode letterOf hgc (nextMember Fam i tacc.word)
      (s + tacc.word.length) (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves)
      (ps.take (countSome (ts.take c.leaves))) htl₁ hpl₁
      (classLetters_drop G letterOf s tacc.word _ (classLetters_take G letterOf s tacc.word ps _ hlet))
      (liveWord_right_nextMember Fam hlt hstep i tacc.word _ hlive₁)
    have hj := foldValid_joinU Fam eι Γ₀ gc hlt hstep hM0 G code hcode letterOf hgc i s accF _ accT _
      (kacc * R.dEdgeDim (outs.headD none))
      (fun i' b₁ b₂ => if i' = b₁ * R.dEdgeDim (outs.headD none) + b₂ then 1 else 0) hacc hc hao
      (ops_foldU Fam eι Γ₀ gc _ _ _ _ _ _) hav (vops_foldU Fam eι Γ₀ gc _ _ _ _ _ _)
      (classLetters_of_eq G letterOf s hjoinword (classLetters_take G letterOf s tacc.word ps _ hlet))
      (by rw [hjoinword]; exact hlive₁)
    exact foldValid_combFoldU hlt hstep hM hM0 G code hcode letterOf hgc i s ν d (c' :: cs) outs.tail
      (ts.drop c.leaves) (ps.drop (countSome (ts.take c.leaves))) _ _ _ _ _ hj rfl rfl (List.cons_ne_nil _ _)
      (by simp; omega) (by simp; omega)
      (classLetters_of_eq G letterOf s (by rw [hjoinword, ← hall]) hlet)
      (by rw [hjoinword, ← hall]; exact hlive)
end

/-- **The tree of intervals with one-child joins computes the values of the family of its word**
(Section 15): for a corner of the word at the member `i`, so that the word is live there, the root of the tree at `i`
computes the tables at the keys of all members and the vector tables at the vectors of the root of the track of the
family of projected ambient vectors of its labels, the family of the node of the word at `i`. -/
theorem foldU_eval (hcp : Fam.ClassParity) (hlt : Fam.LiveTransports) (hstep : Fam.Stepwise)
    (hM : ∀ i, (V.memberOf Fam i).ActMul) (hA : ∀ i, (V.memberOf Fam i).ActAdj)
    (hJ : ∀ (i : Fam.ι) (A : List (Fin V.pieces)) (C : Type) [DecidableEq C] (cls : Fin A.length → C)
      (D : (V.memberOf Fam i).NMor [] A),
      D.ω = opCoords (V := (V.memberOf Fam i).toShared) A ((V.memberOf Fam i).classAverageOp A cls) →
        ocomp laws (pieceProj laws V.reader (Fam.F i).comp A) (act laws V.pass A D.1) = act laws V.pass A D.1)
    (hM0 : 0 < M) {C : Type} [Fintype C] [DecidableEq C] (G : ℕ → C) (code : C → ℕ)
    (hcode : Function.Injective code) (letterOf : C → Option (Fin V.pieces)) (hgc : gc = code ∘ G) (i : Fam.ι)
    (d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces))
    (hl : ts.length = T.leaves) (hps : ps.length = countSome ts)
    (hlet : ∀ q (hq : q < ps.length), letterOf (G q) = some ps[q])
    (D : (V.memberOf Fam i).NMor [] (DTree.nestU T ts ps).word)
    (hD : D.ω = opCoords (V := (V.memberOf Fam i).toShared) (DTree.nestU T ts ps).word
      ((V.memberOf Fam i).classAverageOp (DTree.nestU T ts ps).word fun q => G q.val)) :
    ∃ labs : List (List (ℕ × ℕ)),
      (V.foldU Fam eι Γ₀ gc i 0 d T ts ps).toJV.eval (recPres L) R.conj (Fintype.card R.Reg) =
        (semTab R ((V.memberOf Fam i).labelFamily _ D labs) (V.allKeysOf Fam eι (DTree.nestU T ts ps)),
          vTab R ((V.memberOf Fam i).labelFamily _ D labs) ((V.trackU d T ts ps).vops (Γ₀ ++ lineUnits R)), labs) ∧
      (∀ ℓ ∈ labs, ℓ.length = (DTree.nestU T ts ps).word.length) ∧
      IsNodeFamily laws ((V.memberOf Fam i).stateMat _ D) ((V.memberOf Fam i).labelFamily _ D labs) ∧
      LinearIndependent L.K ((V.memberOf Fam i).labelFamily _ D labs) := by
  have hword := DTree.word_nestU T ts ps hl hps
  have hcls : ∀ a b : Fin (DTree.nestU T ts ps).word.length, G (0 + a.val) = G (0 + b.val) →
      (DTree.nestU T ts ps).word.get a = (DTree.nestU T ts ps).word.get b := by
    intro a b hab
    have hl' := classLetters_of_eq G letterOf 0 hword (fun q hq => by rw [Nat.zero_add]; exact hlet q hq)
    refine Option.some_injective _ ?_
    rw [List.get_eq_getElem, List.get_eq_getElem, ← hl' a.val a.isLt, ← hl' b.val b.isLt, hab]
  have hD' : D.ω = opCoords (V := (V.memberOf Fam i).toShared) (DTree.nestU T ts ps).word
      ((V.memberOf Fam i).classAverageOp (DTree.nestU T ts ps).word fun q => G (0 + q.val)) := by
    simp only [Nat.zero_add]
    exact hD
  have hlive : (Fam.F i).LiveWord ps := by
    have h := liveWord_of_corner (V := V.memberOf Fam i) hcls hD'
    rw [hword] at h
    exact h
  have hv := foldValid_foldU Fam eι gc (Γ₀ := Γ₀) hlt hstep hM hM0 G code hcode letterOf hgc i 0 d T ts ps hl hps
    (fun q hq => by rw [Nat.zero_add]; exact hlet q hq) hlive
  obtain ⟨labs, hrun, hlen, hfam, hli⟩ := foldTree_eval Fam hcp hlt hM hA hJ hv hcls D hD'
  refine ⟨labs, ?_, hlen, hfam, hli⟩
  rw [hrun, ops_foldU, vops_foldU]

end Fold

end VerificationData

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Evaluation.Odd.Record.LeafValuesAt
public import SymPlGH.Evaluation.Odd.Record.KeyTestsAt
public import SymPlGH.Evaluation.Odd.Record.FamilyCodesAt
public import SymPlGH.Evaluation.Odd.Record.FoldTreeU

/-!
# The tree of intervals of a tree state with its keys and vectors at the members of a family

See Section 15.

Along the tree of intervals with one-child joins (`DTree.nestU`) and its track (`trackU`), the tree with keys and
vectors at the members of a family (`PhaseWire.foldU`, `PhaseWire.combFoldU`) has at every join at the member `i` the
keys of the join at `i` (`PhaseWire.keysAt`), the vectors of the join of the two tracks, the schemes of the join
(`PhaseAction.schOf`), the scheme of the track, the test codes for the class codes of its positions
(`VerShared.testCodesOf`) and the Gram key `0` (`PhaseWire.joinU`); at every leaf its values at its member
(`PhaseWire.leafU`). The member of the right half of a join is the member reached after the left half
(`PhaseFamily.nextMember`), and the class code of a position is read from a function of the global position, the
positions of a subtree starting at an offset.

When the transport along the whole word is defined, the tree is valid at the member of its left end for the class map
read at the offset (`PhaseWire.foldValid_foldU`), so on a word read at that member the fold computes at its root the
values of the family of its node (`PhaseWire.foldU_eval`).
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

open VerificationData (idCoeff codesAt classCodes classCodes_offset finsOf finsOf_val classThreeCycles)
open VerShared (VTrack trackU combU clsL_offset clsR_offset classLetters_of_eq classLetters_drop classLetters_take
  testCodesOf)
open VerShared (opCoords classAverageOp permOp clsL clsR)

variable {V : VerShared R laws} {A : PhaseAction V} (Wa : PhaseWire A) (F : PhaseFamily A)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

/-- **A join of the tree of intervals with its keys and vectors** at the member `i`, the positions of the join
starting at the offset `s`: the keys of the join at `i`, the vectors of the join of two tracks, the schemes of the
join, the scheme of the track, the test codes for the class codes of its positions, and the Gram key `0`. -/
def joinU (i : F.ι) (s : ℕ) {lt rt : ITree V.pieces} (lF : V.FoldTree lt.word) (rF : V.FoldTree rt.word)
    (a : VTrack (V := V) lt) (b : VTrack (V := V) rt) (k : ℕ) (κ : ℕ → ℕ → ℕ → L.K) :
    V.FoldTree (ITree.node lt rt).word :=
  .node lF rF (Wa.keysAt F i (.node lt rt)) ((VTrack.node a b k κ).vops (Γ₀ ++ lineUnits R))
    (A.schOf lt.word.length rt.word.length)
    (trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) k a.dim b.dim κ)
    (V.testCodesOf ((ITree.node lt rt).word.map Fin.val) (codesAt gc s (ITree.node lt rt).word.length)) 0

/-- **A leaf of the tree of intervals with its values** at the member `i`, for the leaf of a track with `k` vectors and
coefficients `cf`. -/
def leafU (i : F.ι) (U : List (Fin V.pieces)) (k : ℕ) (cf : ℕ → ℕ → L.K) : V.FoldTree (ITree.leaf U).word :=
  .leaf U (Wa.leafValAt F (Γ₀ ++ lineUnits R) i U k cf) (Wa.keysAt F i (.leaf U))
    ((VTrack.leaf (V := V) U k cf).vops (Γ₀ ++ lineUnits R))

mutual
/-- **The tree of intervals with one-child joins of a tree with its keys and vectors**, at the member `i` of its left
end, its positions starting at the offset `s`, on the edge above the tree of dimension `d`. -/
def foldU (i : F.ι) (s d : ℕ) : (T : DTree (DNode R)) → (ts : List (Option (Fin R.letters))) →
    (ps : List (Fin V.pieces)) → V.FoldTree (DTree.nestU T ts ps).word
  | .leaf, ts, ps => Wa.leafU F Γ₀ i (if (ts.headD none).isSome then ps.take 1 else []) d idCoeff
  | .node ν [], _, _ => Wa.leafU F Γ₀ i [] d fun e q => R.dCoeff laws ν e [] * R.regAt R.unit q
  | .node ν [c], ts, ps => Wa.joinU F Γ₀ gc i s (Wa.leafU F Γ₀ i [] 1 fun _ q => R.regAt R.unit q)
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
def combFoldU (i : F.ι) (s : ℕ) (ν : DNode R) (d : ℕ) (dimsRev : List ℕ) {tacc : ITree V.pieces}
    (accF : V.FoldTree tacc.word) (accT : VTrack (V := V) tacc) (kacc : ℕ) : (cs : List (DTree (DNode R))) →
    (outs : List (Option (Option (Fin R.letters)))) → (ts : List (Option (Fin R.letters))) →
    (ps : List (Fin V.pieces)) → V.FoldTree (List.foldl ITree.node tacc (DTree.nestUL cs ts ps)).word
  | [], _, _, _ => accF
  | [c], outs, ts, ps => Wa.joinU F Γ₀ gc i s accF
      (foldU (F.nextMember i tacc.word) (s + tacc.word.length) (R.dEdgeDim (outs.headD none)) c
        (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))
      accT (V.trackU (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))
      d fun e b₁ b₂ => R.dCoeff laws ν e (mixDecodeRev (R.dEdgeDim (outs.headD none) :: dimsRev)
        (b₁ * R.dEdgeDim (outs.headD none) + b₂))
  | c :: c' :: cs, outs, ts, ps => combFoldU i s ν d (R.dEdgeDim (outs.headD none) :: dimsRev)
      (Wa.joinU F Γ₀ gc i s accF
        (foldU (F.nextMember i tacc.word) (s + tacc.word.length) (R.dEdgeDim (outs.headD none)) c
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
/-- **The keys of the root of the tree are the keys of its word at its member.** -/
theorem ops_foldU (i : F.ι) (s d : ℕ) : ∀ (T : DTree (DNode R)) (ts : List (Option (Fin R.letters)))
    (ps : List (Fin V.pieces)), (Wa.foldU F Γ₀ gc i s d T ts ps).ops = Wa.keysAt F i (DTree.nestU T ts ps)
  | .leaf, _, _ => rfl
  | .node _ [], _, _ => rfl
  | .node _ [_], _, _ => rfl
  | .node ν (c₁ :: c₂ :: cs), _, _ => ops_combFoldU i s ν d (c₂ :: cs) _ _ _ _ _ _ _ _
    (ops_foldU i s _ c₁ _ _) (List.cons_ne_nil _ _)
/-- The keys of the fold over the children of a node are the keys, at the member, of the tree of intervals of the
nested children, when the keys of the accumulated tree are. -/
theorem ops_combFoldU (i : F.ι) (s : ℕ) (ν : DNode R) (d : ℕ) : ∀ (cs : List (DTree (DNode R)))
    (outs : List (Option (Option (Fin R.letters)))) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces))
    (dimsRev : List ℕ) (tacc : ITree V.pieces) (accF : V.FoldTree tacc.word) (accT : VTrack (V := V) tacc)
    (kacc : ℕ), accF.ops = Wa.keysAt F i tacc → cs ≠ [] →
    (Wa.combFoldU F Γ₀ gc i s ν d dimsRev accF accT kacc cs outs ts ps).ops =
      Wa.keysAt F i (List.foldl ITree.node tacc (DTree.nestUL cs ts ps))
  | [], _, _, _, _, _, _, _, _, _, h => absurd rfl h
  | [_], _, _, _, _, _, _, _, _, _, _ => rfl
  | _ :: c' :: cs, _, _, _, _, _, _, _, _, _, _ =>
    ops_combFoldU i s ν d (c' :: cs) _ _ _ _ _ _ _ _ rfl (List.cons_ne_nil _ _)
end

mutual
/-- **The vectors of the root of the tree are the vectors of the root of the track.** -/
theorem vops_foldU (i : F.ι) (s d : ℕ) : ∀ (T : DTree (DNode R)) (ts : List (Option (Fin R.letters)))
    (ps : List (Fin V.pieces)),
    (Wa.foldU F Γ₀ gc i s d T ts ps).vops = (V.trackU d T ts ps).vops (Γ₀ ++ lineUnits R)
  | .leaf, _, _ => rfl
  | .node _ [], _, _ => rfl
  | .node _ [_], _, _ => rfl
  | .node ν (c₁ :: c₂ :: cs), _, _ => vops_combFoldU i s ν d (c₂ :: cs) _ _ _ _ _ _ _ _
    (vops_foldU i s _ c₁ _ _) (List.cons_ne_nil _ _)
/-- The vectors of the fold over the children of a node are those of the combined track of the children, when the
vectors of the accumulated tree are. -/
theorem vops_combFoldU (i : F.ι) (s : ℕ) (ν : DNode R) (d : ℕ) : ∀ (cs : List (DTree (DNode R)))
    (outs : List (Option (Option (Fin R.letters)))) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces))
    (dimsRev : List ℕ) (tacc : ITree V.pieces) (accF : V.FoldTree tacc.word) (accT : VTrack (V := V) tacc)
    (kacc : ℕ), accF.vops = accT.vops (Γ₀ ++ lineUnits R) → cs ≠ [] →
    (Wa.combFoldU F Γ₀ gc i s ν d dimsRev accF accT kacc cs outs ts ps).vops =
      (V.combU ν d dimsRev accT kacc cs outs ts ps).vops (Γ₀ ++ lineUnits R)
  | [], _, _, _, _, _, _, _, _, _, h => absurd rfl h
  | [_], _, _, _, _, _, _, _, _, _, _ => rfl
  | _ :: c' :: cs, _, _, _, _, _, _, _, _, _, _ =>
    vops_combFoldU i s ν d (c' :: cs) _ _ _ _ _ _ _ _ rfl (List.cons_ne_nil _ _)
end

/-! ## Validity -/

variable {Wa F Γ₀ gc}

/-- **A join is valid at the member of its left end** (Section 15): with its halves valid
at the member of the left end and at the member reached after the left half, the keys and the vectors of the halves
those of their words at their members and of the tracks, the letters of the classes the pieces, the transport along
the word of the join defined and the pieces read at a member read at the members reached from it. -/
theorem foldValid_joinU (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F)
    (hlive : F.LivePropagates) {Cl : Type} [Fintype Cl] [DecidableEq Cl] (G : ℕ → Cl) (code : Cl → ℕ)
    (hcode : Function.Injective code) (letterOf : Cl → Option (Fin V.pieces)) (hgc : gc = code ∘ G)
    (i : F.ι) (s : ℕ) {lt rt : ITree V.pieces} (lF : V.FoldTree lt.word) (rF : V.FoldTree rt.word)
    (a : VTrack (V := V) lt) (b : VTrack (V := V) rt) (k : ℕ) (κ : ℕ → ℕ → ℕ → L.K)
    (hl : PhaseFamily.FoldValid F i lt.word (fun q => G (s + q.val)) lF)
    (hr : PhaseFamily.FoldValid F (F.nextMember i lt.word) rt.word (fun q => G (s + lt.word.length + q.val)) rF)
    (hlo : lF.ops = Wa.keysAt F i lt) (hro : rF.ops = Wa.keysAt F (F.nextMember i lt.word) rt)
    (hlv : lF.vops = a.vops (Γ₀ ++ lineUnits R)) (hrv : rF.vops = b.vops (Γ₀ ++ lineUnits R))
    (hlet : ∀ q (hq : q < (ITree.node lt rt).word.length), letterOf (G (s + q)) = some (ITree.node lt rt).word[q])
    (hsome : (F.trm i (ITree.node lt rt).word).isSome) :
    PhaseFamily.FoldValid F i (ITree.node lt rt).word (fun q => G (s + q.val))
      (Wa.joinU F Γ₀ gc i s lF rF a b k κ) := by
  have hcls : ∀ x y : Fin (ITree.node lt rt).word.length, G (s + x.val) = G (s + y.val) →
      (ITree.node lt rt).word.get x = (ITree.node lt rt).word.get y := by
    intro x y hxy
    refine Option.some_injective _ ?_
    rw [List.get_eq_getElem, List.get_eq_getElem, ← hlet x.val x.isLt, ← hlet y.val y.isLt, hxy]
  have hcodes : classCodes (fun q : Fin (ITree.node lt rt).word.length => G (s + q.val)) code =
      codesAt gc s (ITree.node lt rt).word.length := by
    rw [classCodes_offset, hgc]
  have hlt' : ∀ q ∈ V.testCodesOf ((ITree.node lt rt).word.map Fin.val) (codesAt gc s (ITree.node lt rt).word.length),
      q < (Wa.keysAt F i (.node lt rt)).length :=
    fun q hq => testCodesOf_lt_keysAt (Wa := Wa) i (.node lt rt) _ hq
  have hpos : 0 < (Wa.keysAt F i (.node lt rt)).length := by
    rw [length_keysAt]
    omega
  have htr := PhaseFamily.trm_left_of_isSome hF i lt.word rt.word hsome
  have hl' : PhaseFamily.FoldValid F i lt.word
      (clsL lt.word rt.word (fun q : Fin (lt.word ++ rt.word).length => G (s + q.val))) lF := by
    rw [clsL_offset]
    exact hl
  have hr' : PhaseFamily.FoldValid F (F.nextMember i lt.word) rt.word
      (clsR lt.word rt.word (fun q : Fin (lt.word ++ rt.word).length => G (s + q.val))) rF := by
    rw [clsR_offset]
    exact hr
  have hW1 : (F.F i).LiveWord (lt.word ++ rt.word) →
      ∀ g ∈ classThreeCycles (fun q : Fin (lt.word ++ rt.word).length => G (s + q.val)),
      ∀ S : (F.F i).NMor [] (lt.word ++ rt.word),
        S.ω = opCoords (lt.word ++ rt.word) (V.permOp (lt.word ++ rt.word) g) →
          ∃ n, PhaseComp.stateMat (lt.word ++ rt.word) S =
            (Wa.keysAt F i (.node lt rt)).get ((finsOf (Wa.keysAt F i (.node lt rt)) _ hlt').get n) := by
    intro hlw g hg S hS
    obtain ⟨q, hq, hst⟩ := keysAt_tests_complete (Wa := Wa) hA hF hlive i (.node lt rt) hsome hlw _ code hcls g hg S hS
    rw [hcodes, ← finsOf_val (Wa.keysAt F i (.node lt rt)) _ hlt'] at hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    obtain ⟨n, hn⟩ := List.get_of_mem hx
    refine ⟨n, hst.trans ?_⟩
    rw [hn, List.get_eq_getElem, List.getD_eq_getElem _ _ x.isLt]
  have hW2 : (F.F i).LiveWord (lt.word ++ rt.word) →
      ∀ n, ∃ g ∈ classThreeCycles (fun q : Fin (lt.word ++ rt.word).length => G (s + q.val)),
      ∃ S : (F.F i).NMor [] (lt.word ++ rt.word),
        S.ω = opCoords (lt.word ++ rt.word) (V.permOp (lt.word ++ rt.word) g) ∧
          PhaseComp.stateMat (lt.word ++ rt.word) S =
            (Wa.keysAt F i (.node lt rt)).get ((finsOf (Wa.keysAt F i (.node lt rt)) _ hlt').get n) := by
    intro hlw n
    obtain ⟨q, hqd⟩ : ∃ q, q = ((finsOf (Wa.keysAt F i (.node lt rt)) _ hlt').get n).val := ⟨_, rfl⟩
    have hmem : q ∈ V.testCodesOf ((ITree.node lt rt).word.map Fin.val)
        (codesAt gc s (ITree.node lt rt).word.length) := by
      have h := List.mem_map_of_mem (f := Fin.val) (List.get_mem (finsOf (Wa.keysAt F i (.node lt rt)) _ hlt') n)
      rw [finsOf_val] at h
      rw [hqd]
      exact h
    rw [← hcodes] at hmem
    obtain ⟨g, hg, S, hS, hst⟩ := keysAt_tests_sound (Wa := Wa) hA hF hlive i (.node lt rt) hsome hlw _ code hcode
      hcls q hmem
    refine ⟨g, hg, S, hS, hst.trans ?_⟩
    rw [hqd, List.getD_eq_getElem _ _ ((finsOf (Wa.keysAt F i (.node lt rt)) _ hlt').get n).isLt]
    rfl
  have hv := PhaseFamily.FoldValid.node i (F.nextMember i lt.word)
    (fun q : Fin (lt.word ++ rt.word).length => G (s + q.val))
    lF rF (Wa.keysAt F i (.node lt rt)) ((VTrack.node a b k κ).vops (Γ₀ ++ lineUnits R))
    (A.schOf lt.word.length rt.word.length)
    (trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) k a.dim b.dim κ)
    (finsOf (Wa.keysAt F i (.node lt rt)) _ hlt') ⟨0, hpos⟩ htr hl' hr' (List.ne_nil_of_length_pos hpos)
    (by rw [hlo, hro]; exact keysAt_schemeSplits hA hF hW hC lt rt htr)
    (by rw [hlv, hrv]; exact VTrack.vSchemeSplits Γ₀ a b k κ)
    (keysAt_get_zero i (.node lt rt) hpos) hW1 hW2
  have e := finsOf_val (Wa.keysAt F i (.node lt rt)) _ hlt'
  have hτ : Wa.joinU F Γ₀ gc i s lF rF a b k κ = .node lF rF (Wa.keysAt F i (.node lt rt))
      ((VTrack.node a b k κ).vops (Γ₀ ++ lineUnits R)) (A.schOf lt.word.length rt.word.length)
      (trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) k a.dim b.dim κ)
      ((finsOf (Wa.keysAt F i (.node lt rt)) _ hlt').map Fin.val) (⟨0, hpos⟩ : Fin _).val := by
    rw [e]
    rfl
  rw [hτ]
  exact hv

mutual
/-- **The tree of intervals with one-child joins is valid at the member of its left end** (Section 15): when the
transport along its word is defined and the letters of the classes are the pieces. -/
theorem foldValid_foldU (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F)
    (hAL : ∀ i, (F.F i).ActionLaws) (hlive : F.LivePropagates) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (G : ℕ → Cl) (code : Cl → ℕ) (hcode : Function.Injective code) (letterOf : Cl → Option (Fin V.pieces))
    (hgc : gc = code ∘ G) : ∀ (i : F.ι) (s d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters)))
    (ps : List (Fin V.pieces)), ts.length = T.leaves → ps.length = countSome ts →
    (∀ q (hq : q < ps.length), letterOf (G (s + q)) = some ps[q]) → (F.trm i ps).isSome →
    PhaseFamily.FoldValid F i (DTree.nestU T ts ps).word (fun q => G (s + q.val)) (Wa.foldU F Γ₀ gc i s d T ts ps)
  | i, _, d, .leaf, ts, ps, _, _, _, _ =>
    foldValid_leafAt (Γ₀ ++ lineUnits R) hA hAL i (U := if (ts.headD none).isSome then ps.take 1 else [])
      (by split_ifs <;> simp) _ d idCoeff
  | i, _, d, .node _ [], _, _, _, _, _, _ =>
    foldValid_leafAt (Γ₀ ++ lineUnits R) hA hAL i (U := []) (Nat.zero_le 1) _ d _
  | i, s, _, .node ν [c], ts, ps, hl, hps, hlet, hsome => by
    have hlc : ts.length = c.leaves := by simpa [DTree.leaves, DTree.leavesL] using hl
    have htk : ts.take c.leaves = ts := List.take_of_length_le (by omega)
    have hpk : ps.take (countSome ts) = ps := List.take_of_length_le (by omega)
    have hword : (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word = ps := by
      rw [htk, hpk]
      exact DTree.word_nestU c ts ps hlc hps
    have hc := foldValid_foldU hA hF hW hC hAL hlive G code hcode letterOf hgc i s
      (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))
      (by rw [htk]; exact hlc) (by rw [htk, hpk]; exact hps) (by rw [htk, hpk]; exact hlet)
      (by rw [htk, hpk]; exact hsome)
    have hr : PhaseFamily.FoldValid F (F.nextMember i (ITree.leaf ([] : List (Fin V.pieces))).word)
        (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word
        (fun q => G (s + (ITree.leaf ([] : List (Fin V.pieces))).word.length + q.val))
        (Wa.foldU F Γ₀ gc i s (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
          (ps.take (countSome (ts.take c.leaves)))) := by
      have e1 : F.nextMember i (ITree.leaf ([] : List (Fin V.pieces))).word = i :=
        PhaseFamily.nextMember_nil hF i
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
    exact foldValid_joinU hA hF hW hC hlive G code hcode letterOf hgc i s _ _ _ _ _ _
      (foldValid_leafAt (Γ₀ ++ lineUnits R) hA hAL i (by simp) _ 1 _) hr rfl
      (by
        rw [show F.nextMember i (ITree.leaf ([] : List (Fin V.pieces))).word = i from PhaseFamily.nextMember_nil hF i]
        exact ops_foldU Wa F Γ₀ gc _ _ _ _ _ _)
      rfl (vops_foldU Wa F Γ₀ gc _ _ _ _ _ _) (classLetters_of_eq G letterOf s hwn hlet) (by rw [hwn]; exact hsome)
  | i, s, _, .node ν (c₁ :: c₂ :: cs), ts, ps, hl, hps, hlet, hsome => by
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
    have hc₁ := foldValid_foldU hA hF hW hC hAL hlive G code hcode letterOf hgc i s
      (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves) (ps.take (countSome (ts.take c₁.leaves)))
      htl₁ hpl₁ (fun q hq => by
        rw [List.getElem_take]
        exact hlet q (by simp at hq; omega)) hsome₁
    exact foldValid_combFoldU hA hF hW hC hAL hlive G code hcode letterOf hgc i s ν _ (c₂ :: cs) _
      (ts.drop c₁.leaves) (ps.drop (countSome (ts.take c₁.leaves))) _ _ _ _ _ hc₁
      (ops_foldU Wa F Γ₀ gc _ _ _ _ _ _) (vops_foldU Wa F Γ₀ gc _ _ _ _ _ _) (List.cons_ne_nil _ _)
      (by simp; omega) (by simp; omega)
      (classLetters_of_eq G letterOf s (by rw [hword₁, List.take_append_drop]) hlet)
      (by rw [hword₁, List.take_append_drop]; exact hsome)
/-- **The comb of the children of a node is valid at the member of its left end.** -/
theorem foldValid_combFoldU (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F)
    (hAL : ∀ i, (F.F i).ActionLaws) (hlive : F.LivePropagates) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (G : ℕ → Cl) (code : Cl → ℕ) (hcode : Function.Injective code) (letterOf : Cl → Option (Fin V.pieces))
    (hgc : gc = code ∘ G) : ∀ (i : F.ι) (s : ℕ) (ν : DNode R) (d : ℕ)
    (cs : List (DTree (DNode R))) (outs : List (Option (Option (Fin R.letters))))
    (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)) (dimsRev : List ℕ) (tacc : ITree V.pieces)
    (accF : V.FoldTree tacc.word) (accT : VTrack (V := V) tacc) (kacc : ℕ),
    PhaseFamily.FoldValid F i tacc.word (fun q => G (s + q.val)) accF → accF.ops = Wa.keysAt F i tacc →
    accF.vops = accT.vops (Γ₀ ++ lineUnits R) → cs ≠ [] → ts.length = DTree.leavesL cs →
    ps.length = countSome ts →
    (∀ q (hq : q < (tacc.word ++ ps).length), letterOf (G (s + q)) = some (tacc.word ++ ps)[q]) →
    (F.trm i (tacc.word ++ ps)).isSome →
    PhaseFamily.FoldValid F i (List.foldl ITree.node tacc (DTree.nestUL cs ts ps)).word (fun q => G (s + q.val))
      (Wa.combFoldU F Γ₀ gc i s ν d dimsRev accF accT kacc cs outs ts ps)
  | _, _, _, _, [], _, _, _, _, _, _, _, _, _, _, _, hne, _, _, _, _ => absurd rfl hne
  | i, s, ν, d, [c], outs, ts, ps, dimsRev, tacc, accF, accT, kacc, hacc, hao, hav, _, htl, hps, hlet, hsome => by
    have hlc : ts.length = c.leaves := by simpa [DTree.leavesL] using htl
    have htk : ts.take c.leaves = ts := List.take_of_length_le (by omega)
    have hpk : ps.take (countSome ts) = ps := List.take_of_length_le (by omega)
    have hword : (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word = ps := by
      rw [htk, hpk]
      exact DTree.word_nestU c ts ps hlc hps
    have hc := foldValid_foldU hA hF hW hC hAL hlive G code hcode letterOf hgc (F.nextMember i tacc.word)
      (s + tacc.word.length) (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves)
      (ps.take (countSome (ts.take c.leaves))) (by rw [htk]; exact hlc) (by rw [htk, hpk]; exact hps)
      (by rw [htk, hpk]; exact classLetters_drop G letterOf s tacc.word ps hlet)
      (by rw [htk, hpk]; exact PhaseFamily.trm_right_of_isSome hF i tacc.word ps hsome)
    have hwn : (ITree.node tacc
        (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))).word = tacc.word ++ ps := by
      rw [show (ITree.node tacc (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))).word =
        tacc.word ++ (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word from rfl, hword]
    exact foldValid_joinU hA hF hW hC hlive G code hcode letterOf hgc i s accF _ accT _ d _ hacc hc hao
      (ops_foldU Wa F Γ₀ gc _ _ _ _ _ _) hav (vops_foldU Wa F Γ₀ gc _ _ _ _ _ _)
      (classLetters_of_eq G letterOf s hwn hlet) (by rw [hwn]; exact hsome)
  | i, s, ν, d, c :: c' :: cs, outs, ts, ps, dimsRev, tacc, accF, accT, kacc, hacc, hao, hav, _, htl, hps, hlet,
      hsome => by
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
    have hsome₁ : (F.trm i (tacc.word ++ ps.take (countSome (ts.take c.leaves)))).isSome := by
      have h := PhaseFamily.trm_left_of_isSome hF i (tacc.word ++ ps.take (countSome (ts.take c.leaves)))
        (ps.drop (countSome (ts.take c.leaves))) (by rw [← hall]; exact hsome)
      rw [h]
      rfl
    have hc := foldValid_foldU hA hF hW hC hAL hlive G code hcode letterOf hgc (F.nextMember i tacc.word)
      (s + tacc.word.length) (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves)
      (ps.take (countSome (ts.take c.leaves))) htl₁ hpl₁
      (classLetters_drop G letterOf s tacc.word _ (classLetters_take G letterOf s tacc.word ps _ hlet))
      (PhaseFamily.trm_right_of_isSome hF i tacc.word _ hsome₁)
    have hj := foldValid_joinU hA hF hW hC hlive G code hcode letterOf hgc i s accF _ accT _
      (kacc * R.dEdgeDim (outs.headD none))
      (fun i' b₁ b₂ => if i' = b₁ * R.dEdgeDim (outs.headD none) + b₂ then 1 else 0) hacc hc hao
      (ops_foldU Wa F Γ₀ gc _ _ _ _ _ _) hav (vops_foldU Wa F Γ₀ gc _ _ _ _ _ _)
      (classLetters_of_eq G letterOf s hjoinword (classLetters_take G letterOf s tacc.word ps _ hlet))
      (by rw [hjoinword]; exact hsome₁)
    exact foldValid_combFoldU hA hF hW hC hAL hlive G code hcode letterOf hgc i s ν d (c' :: cs) outs.tail
      (ts.drop c.leaves) (ps.drop (countSome (ts.take c.leaves))) _ _ _ _ _ hj rfl rfl (List.cons_ne_nil _ _)
      (by simp; omega) (by simp; omega)
      (classLetters_of_eq G letterOf s (by rw [hjoinword, ← hall]) hlet)
      (by rw [hjoinword, ← hall]; exact hsome)
end

/-- **The tree of intervals with one-child joins computes the values of the family of its word**
(Section 15): for a word read at the member `i` along which the transport is defined, the pieces read at a
member being read at the members reached from it, and a corner of the word at `i`, the root of the tree at `i`
computes the tables at the keys of the word at `i` and the vector tables at the vectors of the root of the track of
the family of projected ambient vectors of its labels, the family of the node of the word at `i`. -/
theorem foldU_eval (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) (hAL : ∀ i, (F.F i).ActionLaws)
    (hlive : F.LivePropagates) {Cl : Type} [Fintype Cl] [DecidableEq Cl] (G : ℕ → Cl) (code : Cl → ℕ)
    (hcode : Function.Injective code) (letterOf : Cl → Option (Fin V.pieces)) (hgc : gc = code ∘ G) (i : F.ι)
    (d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces))
    (hl : ts.length = T.leaves) (hps : ps.length = countSome ts)
    (hlet : ∀ q (hq : q < ps.length), letterOf (G q) = some ps[q])
    (hsome : (F.trm i ps).isSome) (hlw : (F.F i).LiveWord ps)
    (D : (F.F i).NMor [] (DTree.nestU T ts ps).word)
    (hD : D.ω = opCoords (DTree.nestU T ts ps).word (V.classAverageOp (DTree.nestU T ts ps).word fun q => G q.val)) :
    ∃ labs : List (List (ℕ × ℕ)),
      (Wa.foldU F Γ₀ gc i 0 d T ts ps).toJV.eval (recPres L) R.conj (Fintype.card R.Reg) =
        (semTab R (PhaseComp.labelFamily _ D labs) (Wa.keysAt F i (DTree.nestU T ts ps)),
          vTab R (PhaseComp.labelFamily _ D labs) ((V.trackU d T ts ps).vops (Γ₀ ++ lineUnits R)), labs) ∧
      (∀ ℓ ∈ labs, ℓ.length = (DTree.nestU T ts ps).word.length) ∧
      IsNodeFamily laws (PhaseComp.stateMat _ D) (PhaseComp.labelFamily _ D labs) ∧
      LinearIndependent L.K (PhaseComp.labelFamily _ D labs) := by
  have hword := DTree.word_nestU T ts ps hl hps
  have hcls : ∀ a b : Fin (DTree.nestU T ts ps).word.length, G (0 + a.val) = G (0 + b.val) →
      (DTree.nestU T ts ps).word.get a = (DTree.nestU T ts ps).word.get b := by
    intro a b hab
    have hl' := classLetters_of_eq G letterOf 0 hword (fun q hq => by rw [Nat.zero_add]; exact hlet q hq)
    refine Option.some_injective _ ?_
    rw [List.get_eq_getElem, List.get_eq_getElem, ← hl' a.val a.isLt, ← hl' b.val b.isLt, hab]
  have hD' : D.ω = opCoords (DTree.nestU T ts ps).word
      (V.classAverageOp (DTree.nestU T ts ps).word fun q => G (0 + q.val)) := by
    simp only [Nat.zero_add]
    exact hD
  have hv := foldValid_foldU (Wa := Wa) (F := F) (Γ₀ := Γ₀) (gc := gc) hA hF hW hC hAL hlive G code hcode letterOf
    hgc i 0 d T ts ps hl hps (fun q hq => by rw [Nat.zero_add]; exact hlet q hq) hsome
  obtain ⟨labs, hrun, hlen, hfam, hli⟩ := PhaseFamily.foldTree_eval hA hF hAL hlive hv hcls
    (by rw [hword]; exact hlw) D hD'
  refine ⟨labs, ?_, hlen, hfam, hli⟩
  rw [hrun, ops_foldU, vops_foldU]

end PhaseWire

end SymPlGH.Evaluation.Odd.Record

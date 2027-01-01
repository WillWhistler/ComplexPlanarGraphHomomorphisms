module

public import SymPlGH.Evaluation.Odd.Record.UnaryNestTree
public import SymPlGH.Evaluation.Odd.Record.TrackSum
public import SymPlGH.Evaluation.Odd.Record.NodeFamily

/-!
# The vector track of a represented tree along its tree of intervals with one-child joins

See Section 15.

Along the tree of intervals with one-child joins (`DTree.nestU`) the vectors of a distributed tree are carried with no
coefficient table passed down (`trackU`): every node holds, on the edge above it of dimension `d`, its own `d` vectors.
A leaf holds the vectors of its position at the codes of its edge; a node without children the unit times its
coefficients; a node with one child the join of the unit on the empty word with the vectors of its child, combined by
its coefficients (`chainOn_nil_left`, `sum_regAt_unit_multVec`); a node with at least two children the comb of the
vectors of its children (`combU`, as `combT` with the identity coefficients), its coefficients at the top. The vector
`e` of the track is the flat vector `e` of the tree (`trackU_vec`), so the root of the track of a represented map is
the map (`trackU_root`). The leaves of the tree have at most one piece (`DTree.smallLeaves_nestU`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinCore JoinProg
open scoped BigOperators

namespace DTree

open ITree

variable {ν α : Type} {p : ℕ}

mutual
/-- **The leaves of the tree of intervals with one-child joins have at most one piece.** -/
theorem smallLeaves_nestU : ∀ (T : DTree ν) (ts : List (Option α)) (ps : List (Fin p)), SmallLeaves (nestU T ts ps)
  | leaf, ts, ps => by
    change (if (ts.headD none).isSome then ps.take 1 else []).length ≤ 1
    split_ifs <;> simp
  | node _ [], _, _ => Nat.zero_le 1
  | node _ [c], ts, ps => ⟨Nat.zero_le 1, smallLeaves_nestU c _ _⟩
  | node _ (c₁ :: c₂ :: cs), ts, ps => by
    change SmallLeaves (nestComb (nestUL (c₁ :: c₂ :: cs) ts ps))
    have hall := smallLeaves_nestUL (c₁ :: c₂ :: cs) ts ps
    cases h : nestUL (c₁ :: c₂ :: cs) ts ps with
    | nil => exact Nat.zero_le 1
    | cons t rest =>
      rw [h] at hall
      exact smallLeaves_foldl rest t (hall t (by simp)) fun s hs => hall s (by simp [hs])
/-- The unary nested trees of trees with small leaves have small leaves. -/
theorem smallLeaves_nestUL : ∀ (cs : List (DTree ν)) (ts : List (Option α)) (ps : List (Fin p)),
    ∀ t ∈ nestUL cs ts ps, SmallLeaves t
  | [], _, _ => by simp [nestUL]
  | c :: cs, ts, ps => by
    intro t ht
    simp only [nestUL, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact smallLeaves_nestU c _ _
    · exact smallLeaves_nestUL cs _ _ t ht
end

end DTree

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (idCoeff)

/-! ## The track -/

variable (V) in
mutual
/-- **The vector track of a tree along its tree of intervals with one-child joins**, on the edge above the tree of
dimension `d`. -/
def trackU (d : ℕ) : (T : DTree (DNode R)) → (ts : List (Option (Fin R.letters))) →
    (ps : List (Fin V.pieces)) → V.VTrack (DTree.nestU T ts ps)
  | .leaf, ts, ps => .leaf (if (ts.headD none).isSome then ps.take 1 else []) d idCoeff
  | .node ν [], _, _ => .leaf [] d (fun e q => R.dCoeff laws ν e [] * R.regAt R.unit q)
  | .node ν [c], ts, ps => .node (.leaf [] 1 fun _ q => R.regAt R.unit q)
      (trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
        (ps.take (countSome (ts.take c.leaves)))) d fun e _ b₂ => R.dCoeff laws ν e [b₂]
  | .node ν (c₁ :: c₂ :: cs), ts, ps => combU ν d [R.dEdgeDim ((R.dOutputs ν).headD none)]
      (trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves))))
      (R.dEdgeDim ((R.dOutputs ν).headD none)) (c₂ :: cs) (R.dOutputs ν).tail (ts.drop c₁.leaves)
      (ps.drop (countSome (ts.take c₁.leaves)))
/-- **The comb of the children of a node** after an accumulated left part `acc` with `kacc` vectors: the products with
the next children, and at the last child the coefficients of the node. -/
def combU (ν : DNode R) (d : ℕ) (dimsRev : List ℕ) {tacc : ITree V.pieces} (acc : V.VTrack tacc) (kacc : ℕ) :
    (cs : List (DTree (DNode R))) → (outs : List (Option (Option (Fin R.letters)))) →
    (ts : List (Option (Fin R.letters))) → (ps : List (Fin V.pieces)) →
    V.VTrack (List.foldl ITree.node tacc (DTree.nestUL cs ts ps))
  | [], _, _, _ => acc
  | [c], outs, ts, ps => .node acc
      (trackU (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))) d
      (fun e b₁ b₂ => R.dCoeff laws ν e (mixDecodeRev (R.dEdgeDim (outs.headD none) :: dimsRev)
        (b₁ * R.dEdgeDim (outs.headD none) + b₂)))
  | c :: c' :: cs, outs, ts, ps => combU ν d (R.dEdgeDim (outs.headD none) :: dimsRev)
      (.node acc (trackU (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))
        (kacc * R.dEdgeDim (outs.headD none))
        (fun i b₁ b₂ => if i = b₁ * R.dEdgeDim (outs.headD none) + b₂ then 1 else 0))
      (kacc * R.dEdgeDim (outs.headD none)) (c' :: cs) outs.tail (ts.drop c.leaves)
      (ps.drop (countSome (ts.take c.leaves)))
end

open VerificationData (sum_regAt_unit_multVec)

/-- The comb has the dimension of the node. -/
theorem dim_combU (ν : DNode R) (d : ℕ) : ∀ (cs : List (DTree (DNode R)))
    (outs : List (Option (Option (Fin R.letters)))) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces))
    (dimsRev : List ℕ) (tacc : ITree V.pieces) (acc : V.VTrack tacc) (kacc : ℕ), cs ≠ [] →
    (V.combU ν d dimsRev acc kacc cs outs ts ps).dim = d
  | [], _, _, _, _, _, _, _, h => absurd rfl h
  | [_], _, _, _, _, _, _, _, _ => rfl
  | _ :: c' :: cs, _, _, _, _, _, _, _, _ => dim_combU ν d (c' :: cs) _ _ _ _ _ _ _ (List.cons_ne_nil _ _)

/-- The track has the dimension of the edge above the tree. -/
theorem dim_trackU : ∀ (d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)),
    (V.trackU d T ts ps).dim = d
  | _, .leaf, _, _ => rfl
  | _, .node _ [], _, _ => rfl
  | _, .node _ [_], _, _ => rfl
  | d, .node ν (_ :: c₂ :: cs), _, _ => dim_combU ν d (c₂ :: cs) _ _ _ _ _ _ _ (List.cons_ne_nil _ _)

/-- **The unit on the empty word is the vector of the coefficient row of the unit.** -/
theorem leafVecs_nil_unit : V.leafVecs [] (fun _ q => R.regAt R.unit q) 0 =
    ambVec laws (([] : List (Fin V.pieces)).map V.base) [] :=
  sum_regAt_unit_multVec

/-- **The join of the unit on the empty word with a vector** is the vector. -/
theorem chainOn_unit_left (B : List (Fin V.pieces))
    (Y : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K) :
    chainOn (ITree.leaf ([] : List (Fin V.pieces))).word B (V.leafVecs [] (fun _ q => R.regAt R.unit q) 0) Y = Y := by
  show chainOn [] B (V.leafVecs [] (fun _ q => R.regAt R.unit q) 0) Y = Y
  rw [leafVecs_nil_unit]
  exact chainOn_nil_left B Y

open VerificationData (chainMatL_single_none chainMatL_single_some flatVec_leaf idCoeff length_mixDecodeRev
  mixDecodeRev_cons_add prodFlat_single sum_indicator_mul sum_regAt_unit_multVec trackT_idCoeff_vec wfl_append)

mutual
/-- **The vectors of the track of a tree are its flat vectors.** -/
theorem trackU_vec : ∀ (d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)),
    DTree.WF (R.distAlphabet laws) T → ts.length = T.leaves →
    DTree.leafDims (R.distAlphabet laws) d T = ts.map R.posDim → ts.filterMap id = ps.map V.base → ∀ e < d,
    (V.trackU d T ts ps).vec e = R.flatVec laws T d ts ((DTree.nestU T ts ps).word.map V.base) e
  | d, .leaf, ts, ps, _, hl, hd, hw, e, he => by
    obtain ⟨o, rfl⟩ : ∃ o, ts = [o] := List.length_eq_one_iff.mp (by simpa [DTree.leaves] using hl)
    have hdo : d = R.posDim o := by simpa [DTree.leafDims] using hd
    subst hdo
    cases o with
    | none =>
      obtain rfl : ps = [] := (List.map_eq_nil_iff (f := V.base)).mp (by simpa using hw.symm)
      change ∑ q ∈ Finset.range R.rdim, (idCoeff : ℕ → ℕ → L.K) e q • R.multVec laws q =
        R.flatVec laws .leaf R.rdim [none] [] e
      rw [trackT_idCoeff_vec R.rdim e (show e < R.rdim from he), flatVec_leaf R.rdim none [] e he,
        (chainMatL_single_none (laws := laws)).2]
    | some a =>
      obtain ⟨P, rfl, hP⟩ : ∃ P, ps = [P] ∧ V.base P = a := by
        have h1 : ps.map V.base = [a] := by simpa using hw.symm
        obtain ⟨P, hP⟩ := List.length_eq_one_iff.mp (by simpa using congrArg List.length h1)
        subst hP
        exact ⟨P, rfl, by simpa using h1⟩
      subst hP
      change ∑ q ∈ Finset.range (R.posDim (some (V.base P))), (idCoeff : ℕ → ℕ → L.K) e q •
          R.letterVec laws (V.base P) q =
        R.flatVec laws .leaf (R.posDim (some (V.base P))) [some (V.base P)] [V.base P] e
      rw [trackT_idCoeff_vec _ _ he, flatVec_leaf _ _ _ _ he, chainMatL_single_some]
  | d, .node ν [], ts, ps, hwf, hl, _, hw, e, _ => by
    have hts : ts = [] := List.length_eq_zero_iff.mp (by simpa [DTree.leaves, DTree.leavesL] using hl)
    subst hts
    obtain rfl : ps = [] := (List.map_eq_nil_iff (f := V.base)).mp (by simpa using hw.symm)
    have ho : R.dOutputs ν = [] := List.length_eq_zero_iff.mp (by simpa using hwf.1)
    change ∑ q ∈ Finset.range R.rdim, (R.dCoeff laws ν e [] * R.regAt R.unit q) • R.multVec laws q =
      R.flatVec laws (.node ν []) d [] [] e
    have hf : R.flatVec laws (.node ν []) d [] [] e =
        R.dCoeff laws ν e [] • (1 : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × Unit) L.K) := by
      unfold RecordDatum.flatVec
      simp only [DTree.leafDims, ho, DTree.leafDimsL, boxSum, DTree.sem, DTree.semL, ite_true]
      rw [RecordDatum.chainMatL_nil_nil]
    rw [hf, ← sum_regAt_unit_multVec, Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [smul_smul]
  | d, .node ν [c], ts, ps, hwf, hl, hd, hw, e, _ => by
    obtain ⟨hlen, hwc, -⟩ := hwf
    obtain ⟨o, ho⟩ : ∃ o, R.dOutputs ν = [o] := List.length_eq_one_iff.mp hlen
    have hlc : ts.length = c.leaves := by simpa [DTree.leaves, DTree.leavesL] using hl
    have hts : ts.take c.leaves = ts := List.take_of_length_le (by omega)
    have hdc : DTree.leafDims (R.distAlphabet laws) (R.dEdgeDim o) c = ts.map R.posDim := by
      have h := hd
      simp only [DTree.leafDims, ho, DTree.leafDimsL, List.append_nil] at h
      exact h
    have hps' : ps.take (countSome ts) = ps := by rw [countSome_eq_length hw, List.take_length]
    have hc := trackU_vec (R.dEdgeDim o) c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))) hwc
      (by rw [hts]; exact hlc) (by rw [hts]; exact hdc) (by rw [hts, hps']; exact hw)
    change (VTrack.node (.leaf [] 1 fun _ q => R.regAt R.unit q)
      (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c (ts.take c.leaves)
        (ps.take (countSome (ts.take c.leaves)))) d fun e _ b₂ => R.dCoeff laws ν e [b₂]).vec e = _
    rw [VTrack.vec_node_range]
    simp only [VTrack.dim_leaf, dim_trackU, ho, List.headD_cons, Finset.sum_range_one, VTrack.vec_leaf,
      chainOn_unit_left]
    rw [R.flatVec_node laws ν [c] d ts _ _ (by rw [ho]; rfl), ho]
    simp only [List.map_cons, List.map_nil, boxSum_singleton]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hc j (Finset.mem_range.mp hj), prodFlat_single _ _ _ _ _ hwc]
    exact congrArg (fun t => R.dCoeff laws ν e [j] • R.flatVec laws c (R.dEdgeDim o) t
      ((DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word.map V.base) j) hts
  | d, .node ν (c₁ :: c₂ :: cs), ts, ps, hwf, hl, hd, hw, e, _ => by
    obtain ⟨hlen, hwc₁, hwfl⟩ := hwf
    obtain ⟨o₁, outs', ho⟩ : ∃ o₁ outs', R.dOutputs ν = o₁ :: outs' := by
      cases h : R.dOutputs ν with
      | nil =>
        have h' : (R.dOutputs ν).length = (c₁ :: c₂ :: cs).length := hlen
        simp [h] at h'
      | cons o₁ outs' => exact ⟨o₁, outs', rfl⟩
    have hlen' : outs'.length = (c₂ :: cs).length := by
      have h' : (R.dOutputs ν).length = (c₁ :: c₂ :: cs).length := hlen
      rw [ho] at h'
      simpa using h'
    have hlsum : ts.length = c₁.leaves + DTree.leavesL (c₂ :: cs) := by
      simpa [DTree.leaves, DTree.leavesL] using hl
    have hd' : DTree.leafDims (R.distAlphabet laws) (R.dEdgeDim o₁) c₁ ++
        DTree.leafDimsL (R.distAlphabet laws) outs' (c₂ :: cs) = ts.map R.posDim := by
      have h := hd
      simp only [DTree.leafDims, ho, DTree.leafDimsL] at h
      exact h
    have hl₁ := DTree.length_leafDims (R.distAlphabet laws) (R.dEdgeDim o₁) c₁ hwc₁
    have hdc₁ : DTree.leafDims (R.distAlphabet laws) (R.dEdgeDim o₁) c₁ = (ts.take c₁.leaves).map R.posDim := by
      rw [List.map_take, ← hd', List.take_left' hl₁]
    have hdr' : DTree.leafDimsL (R.distAlphabet laws) outs' (c₂ :: cs) = (ts.drop c₁.leaves).map R.posDim := by
      rw [List.map_drop, ← hd', List.drop_left' hl₁]
    obtain ⟨hw₁, hw₂⟩ := letters_take_drop V.base ts ps hw c₁.leaves
    have htl₁ : (ts.take c₁.leaves).length = c₁.leaves := by simp; omega
    have hpl₁ : (ps.take (countSome (ts.take c₁.leaves))).length = countSome (ts.take c₁.leaves) := by
      rw [← countSome_eq_length hw₁]
    have hword₁ : (DTree.nestU c₁ (ts.take c₁.leaves) (ps.take (countSome (ts.take c₁.leaves)))).word =
        ps.take (countSome (ts.take c₁.leaves)) := DTree.word_nestU c₁ _ _ htl₁ hpl₁
    have hacc : ∀ b < R.dEdgeDim o₁, (V.trackU (R.dEdgeDim o₁) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves)))).vec b = R.prodFlat laws [c₁] [o₁] (ts.take c₁.leaves)
          ((DTree.nestU c₁ (ts.take c₁.leaves) (ps.take (countSome (ts.take c₁.leaves)))).word.map V.base)
          (mixDecodeRev [R.dEdgeDim o₁] b) := by
      intro b hb
      rw [trackU_vec _ c₁ _ _ hwc₁ htl₁ hdc₁ hw₁ b hb]
      have hm : mixDecodeRev [R.dEdgeDim o₁] b = [b] := by simp [mixDecodeRev, Nat.mod_eq_of_lt hb]
      rw [hm, prodFlat_single _ _ _ _ _ hwc₁]
    change (V.combU ν d [R.dEdgeDim ((R.dOutputs ν).headD none)]
      (V.trackU (R.dEdgeDim ((R.dOutputs ν).headD none)) c₁ (ts.take c₁.leaves)
        (ps.take (countSome (ts.take c₁.leaves))))
      (R.dEdgeDim ((R.dOutputs ν).headD none)) (c₂ :: cs) (R.dOutputs ν).tail (ts.drop c₁.leaves)
      (ps.drop (countSome (ts.take c₁.leaves)))).vec e =
        R.flatVec laws (.node ν (c₁ :: c₂ :: cs)) d ts
          ((List.foldl ITree.node (DTree.nestU c₁ (ts.take c₁.leaves) (ps.take (countSome (ts.take c₁.leaves))))
            (DTree.nestUL (c₂ :: cs) (ts.drop c₁.leaves) (ps.drop (countSome (ts.take c₁.leaves))))).word.map
              V.base) e
    simp only [ho, List.headD_cons, List.tail_cons]
    rw [combU_vec ν d (c₂ :: cs) outs' (ts.drop c₁.leaves) (ps.drop (countSome (ts.take c₁.leaves)))
      [R.dEdgeDim o₁] _ _ (R.dEdgeDim o₁) [c₁] [o₁] (ts.take c₁.leaves) (List.cons_ne_nil _ _) hlen' hwfl
      (by simp; omega) hdr' hw₂ rfl ⟨hwc₁, trivial⟩ (by simp [DTree.leavesL]; omega) (by rw [hw₁, hword₁])
      (by simp) (by simp) (dim_trackU _ _ _ _) hacc e]
    simp only [R.flatVec_node laws ν (c₁ :: c₂ :: cs) d ts _ _ hlen, ho]
    rw [show [c₁] ++ c₂ :: cs = c₁ :: c₂ :: cs from rfl, show [o₁] ++ outs' = o₁ :: outs' from rfl,
      List.take_append_drop]
/-- **The vectors of the comb of a node**: the coefficients of the node applied to the flat vectors of all the
children. -/
theorem combU_vec (ν : DNode R) (d : ℕ) : ∀ (cs : List (DTree (DNode R)))
    (outs : List (Option (Option (Fin R.letters)))) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces))
    (dimsRev : List ℕ) (tacc : ITree V.pieces) (acc : V.VTrack tacc) (kacc : ℕ) (csd : List (DTree (DNode R)))
    (outsd : List (Option (Option (Fin R.letters)))) (tsd : List (Option (Fin R.letters))),
    cs ≠ [] → outs.length = cs.length → DTree.WFL (R.distAlphabet laws) cs → ts.length = DTree.leavesL cs →
    DTree.leafDimsL (R.distAlphabet laws) outs cs = ts.map R.posDim → ts.filterMap id = ps.map V.base →
    outsd.length = csd.length → DTree.WFL (R.distAlphabet laws) csd → tsd.length = DTree.leavesL csd →
    tsd.filterMap id = tacc.word.map V.base → kacc = (outsd.map R.dEdgeDim).prod →
    dimsRev = (outsd.map R.dEdgeDim).reverse → acc.dim = kacc →
    (∀ b < kacc, acc.vec b = R.prodFlat laws csd outsd tsd (tacc.word.map V.base) (mixDecodeRev dimsRev b)) →
    ∀ e, (V.combU ν d dimsRev acc kacc cs outs ts ps).vec e =
      boxSum ((outsd ++ outs).map R.dEdgeDim) fun js => R.dCoeff laws ν e js •
        R.prodFlat laws (csd ++ cs) (outsd ++ outs) (tsd ++ ts)
          ((List.foldl ITree.node tacc (DTree.nestUL cs ts ps)).word.map V.base) js
  | [], _, _, _, _, _, _, _, _, _, _, hne, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd rfl hne
  | [c], outs, ts, ps, dimsRev, tacc, acc, kacc, csd, outsd, tsd, _, hol, hwfl, htl, hdl, hw, hod, hwd, htd, hwd',
      hk, hdr, hdim, hinv, e => by
    obtain ⟨o, rfl⟩ : ∃ o, outs = [o] := List.length_eq_one_iff.mp (by simpa using hol)
    have hwc : DTree.WF (R.distAlphabet laws) c := hwfl.1
    have hlc : ts.length = c.leaves := by simpa [DTree.leavesL] using htl
    have hts : ts.take c.leaves = ts := List.take_of_length_le (by omega)
    have hps' : ps.take (countSome ts) = ps := by rw [countSome_eq_length hw, List.take_length]
    have hdc : DTree.leafDims (R.distAlphabet laws) (R.dEdgeDim o) c = ts.map R.posDim := by
      simpa [DTree.leafDimsL] using hdl
    have hSv : ∀ b < R.dEdgeDim o, (V.trackU (R.dEdgeDim o) c (ts.take c.leaves)
        (ps.take (countSome (ts.take c.leaves)))).vec b = R.flatVec laws c (R.dEdgeDim o) (ts.take c.leaves)
          ((DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word.map V.base) b :=
      fun b hb => trackU_vec _ c _ _ hwc (by rw [hts]; exact hlc) (by rw [hts]; exact hdc)
        (by rw [hts, hps']; exact hw) b hb
    have hjl : ∀ b, (mixDecodeRev dimsRev b).length = csd.length := fun b => by
      rw [length_mixDecodeRev, hdr, List.length_reverse, List.length_map, hod]
    have hkp : dimsRev.prod = kacc := by rw [hdr, List.prod_reverse, hk]
    have hrev : (R.dEdgeDim o :: dimsRev).reverse = (outsd ++ [o]).map R.dEdgeDim := by
      rw [List.reverse_cons, hdr, List.reverse_reverse, List.map_append, List.map_singleton]
    have hts' : tsd ++ ts.take c.leaves = tsd ++ ts := by rw [hts]
    obtain ⟨F, hF⟩ : ∃ F : List ℕ → Matrix (R.Reg × WordIdx R.letterDim ((tacc.word ++
        (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word).map V.base))
          (R.Reg × Unit) L.K,
        F = fun js => R.dCoeff laws ν e js •
          R.prodFlat laws (csd ++ [c]) (outsd ++ [o]) (tsd ++ ts)
            ((tacc.word ++ (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word).map
              V.base) js := ⟨_, rfl⟩
    have hterm : ∀ b₁ ∈ Finset.range kacc, ∀ b₂ ∈ Finset.range (R.dEdgeDim o),
        R.dCoeff laws ν e (mixDecodeRev (R.dEdgeDim o :: dimsRev) (b₁ * R.dEdgeDim o + b₂)) •
          chainOn tacc.word (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word
            (acc.vec b₁) ((V.trackU (R.dEdgeDim o) c (ts.take c.leaves)
              (ps.take (countSome (ts.take c.leaves)))).vec b₂) =
          F (mixDecodeRev (R.dEdgeDim o :: dimsRev) (b₁ * R.dEdgeDim o + b₂)) := by
      intro b₁ hb₁ b₂ hb₂
      rw [hF, hinv b₁ (Finset.mem_range.mp hb₁), hSv b₂ (Finset.mem_range.mp hb₂),
        chainOn_prodFlat _ _ csd c outsd o tsd (ts.take c.leaves) _ b₂ hwd hwc hod (hjl b₁) htd hwd', hts',
        mixDecodeRev_cons_add _ _ _ _ (Finset.mem_range.mp hb₂)]
    have hsum : ∑ b₁ ∈ Finset.range kacc, ∑ b₂ ∈ Finset.range (R.dEdgeDim o),
        F (mixDecodeRev (R.dEdgeDim o :: dimsRev) (b₁ * R.dEdgeDim o + b₂)) =
          boxSum ((outsd ++ [o]).map R.dEdgeDim) F := by
      rw [← sum_range_mul_split kacc (R.dEdgeDim o) (fun b => F (mixDecodeRev (R.dEdgeDim o :: dimsRev) b)),
        show kacc * R.dEdgeDim o = (R.dEdgeDim o :: dimsRev).prod by rw [List.prod_cons, hkp, Nat.mul_comm],
        sum_mixDecodeRev, hrev]
    have hrhs : (boxSum ((outsd ++ [o]).map R.dEdgeDim) fun js => R.dCoeff laws ν e js •
          R.prodFlat laws (csd ++ [c]) (outsd ++ [o]) (tsd ++ ts)
            ((List.foldl ITree.node tacc (DTree.nestUL [c] ts ps)).word.map V.base) js) =
        boxSum ((outsd ++ [o]).map R.dEdgeDim) F := by
      rw [hF]
      rfl
    rw [hrhs, ← hsum]
    change (VTrack.node acc (V.trackU (R.dEdgeDim o) c (ts.take c.leaves)
        (ps.take (countSome (ts.take c.leaves)))) d (fun e b₁ b₂ =>
          R.dCoeff laws ν e (mixDecodeRev (R.dEdgeDim o :: dimsRev) (b₁ * R.dEdgeDim o + b₂)))).vec e = _
    rw [VTrack.vec_node_range, hdim, dim_trackU]
    exact Finset.sum_congr rfl fun b₁ hb₁ => Finset.sum_congr rfl fun b₂ hb₂ => hterm b₁ hb₁ b₂ hb₂
  | c :: c' :: cs, outs, ts, ps, dimsRev, tacc, acc, kacc, csd, outsd, tsd, _, hol, hwfl, htl, hdl, hw, hod, hwd,
      htd, hwd', hk, hdr, hdim, hinv, e => by
    obtain ⟨o, outs', rfl⟩ : ∃ o outs', outs = o :: outs' := by
      cases outs with
      | nil => simp at hol
      | cons o outs' => exact ⟨o, outs', rfl⟩
    have hol' : outs'.length = (c' :: cs).length := by simpa using hol
    obtain ⟨hwc, hwfl'⟩ := hwfl
    have hlsum : ts.length = c.leaves + DTree.leavesL (c' :: cs) := by simpa [DTree.leavesL] using htl
    have hd' : DTree.leafDims (R.distAlphabet laws) (R.dEdgeDim o) c ++
        DTree.leafDimsL (R.distAlphabet laws) outs' (c' :: cs) = ts.map R.posDim := by
      simpa [DTree.leafDimsL] using hdl
    have hl₁ := DTree.length_leafDims (R.distAlphabet laws) (R.dEdgeDim o) c hwc
    have hdc : DTree.leafDims (R.distAlphabet laws) (R.dEdgeDim o) c = (ts.take c.leaves).map R.posDim := by
      rw [List.map_take, ← hd', List.take_left' hl₁]
    have hdr' : DTree.leafDimsL (R.distAlphabet laws) outs' (c' :: cs) = (ts.drop c.leaves).map R.posDim := by
      rw [List.map_drop, ← hd', List.drop_left' hl₁]
    obtain ⟨hw₁, hw₂⟩ := letters_take_drop V.base ts ps hw c.leaves
    have htl₁ : (ts.take c.leaves).length = c.leaves := by simp; omega
    have hpl₁ : (ps.take (countSome (ts.take c.leaves))).length = countSome (ts.take c.leaves) := by
      rw [← countSome_eq_length hw₁]
    have hword : (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word =
        ps.take (countSome (ts.take c.leaves)) := DTree.word_nestU c _ _ htl₁ hpl₁
    have hSv : ∀ b < R.dEdgeDim o, (V.trackU (R.dEdgeDim o) c (ts.take c.leaves)
        (ps.take (countSome (ts.take c.leaves)))).vec b = R.flatVec laws c (R.dEdgeDim o) (ts.take c.leaves)
          ((DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word.map V.base) b :=
      fun b hb => trackU_vec _ c _ _ hwc htl₁ hdc hw₁ b hb
    have hjl : ∀ b, (mixDecodeRev dimsRev b).length = csd.length := fun b => by
      rw [length_mixDecodeRev, hdr, List.length_reverse, List.length_map, hod]
    have hinv' : ∀ i < kacc * R.dEdgeDim o, (VTrack.node acc (V.trackU (R.dEdgeDim o) c
        (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))) (kacc * R.dEdgeDim o)
          (fun i b₁ b₂ => if i = b₁ * R.dEdgeDim o + b₂ then 1 else 0)).vec i =
        R.prodFlat laws (csd ++ [c]) (outsd ++ [o]) (tsd ++ ts.take c.leaves)
          ((tacc.word ++ (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word).map V.base)
          (mixDecodeRev (R.dEdgeDim o :: dimsRev) i) := by
      intro i hi
      have hn : 0 < R.dEdgeDim o := Nat.pos_of_ne_zero fun h => by simp [h] at hi
      rw [VTrack.vec_node_range, hdim, dim_trackU, sum_indicator_mul _ _ _ hi
          (fun b₁ b₂ => chainOn tacc.word _ (acc.vec b₁) ((V.trackU (R.dEdgeDim o) c
            (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).vec b₂)),
        hinv _ ((Nat.div_lt_iff_lt_mul hn).mpr hi), hSv _ (Nat.mod_lt _ hn),
        chainOn_prodFlat _ _ csd c outsd o tsd (ts.take c.leaves) _ _ hwd hwc hod (hjl _) htd hwd']
      rfl
    change (V.combU ν d (R.dEdgeDim o :: dimsRev) (VTrack.node acc (V.trackU (R.dEdgeDim o)
        c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))) (kacc * R.dEdgeDim o)
          (fun i b₁ b₂ => if i = b₁ * R.dEdgeDim o + b₂ then 1 else 0))
        (kacc * R.dEdgeDim o) (c' :: cs) outs' (ts.drop c.leaves) (ps.drop (countSome (ts.take c.leaves)))).vec e = _
    rw [combU_vec ν d (c' :: cs) outs' (ts.drop c.leaves) (ps.drop (countSome (ts.take c.leaves)))
      (R.dEdgeDim o :: dimsRev) _ _ (kacc * R.dEdgeDim o) (csd ++ [c]) (outsd ++ [o]) (tsd ++ ts.take c.leaves)
      (List.cons_ne_nil _ _) hol' hwfl' (by simp; omega) hdr' hw₂ (by simp [hod])
      (wfl_append csd [c] hwd ⟨hwc, trivial⟩)
      (by rw [List.length_append, DTree.leavesL_append (R.distAlphabet laws) csd [c], htd, htl₁]; simp [DTree.leavesL])
      (by
        rw [List.filterMap_append, hwd', hw₁]
        show _ = (tacc.word ++ (DTree.nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word).map
          V.base
        rw [List.map_append, hword])
      (by rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, hk])
      (by rw [List.map_append, List.map_singleton, List.reverse_append, hdr]; rfl) rfl hinv' e]
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.take_append_drop]
    rfl
end

open VerificationData (flatVec_cast letters_slotTypes)

/-- **The root of the track of a represented map is the map** (Section 15): for a map `M : R → F(w)`
represented by a tree `T` with position types `ts`, and pieces `ps` over `w`, the vector of the track of `T` along its
tree of intervals with one-child joins is `M` read on the word of the tree. -/
theorem trackU_root {w : List (Fin R.letters)} (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))) (hrep : R.TreeRep laws M (some (T, ts)))
    (ps : List (Fin V.pieces)) (hps : ps.map V.base = w) (h : (DTree.nestU T ts ps).word.map V.base = w) :
    (V.trackU 1 T ts ps).vec 0 =
      M.submatrix (Equiv.prodCongr (Equiv.refl R.Reg) (Equiv.cast (congrArg (WordIdx R.letterDim) h))) id := by
  have hM := R.flat_of_treeRep laws M T ts hrep
  obtain ⟨s, rfl, hwf, hlv, hdims, -, -, -⟩ := hrep
  rw [trackU_vec 1 T _ ps hwf hlv.symm hdims (by rw [letters_slotTypes, hps]) 0 Nat.one_pos, flatVec_cast h, hM]
  rfl

end VerShared

end SymPlGH.Evaluation.Odd.Record

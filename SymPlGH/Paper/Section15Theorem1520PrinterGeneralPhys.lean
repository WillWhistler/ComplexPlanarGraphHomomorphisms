module

public import SymPlGH.Paper.Section15Theorem1520PrinterGeneralTrees
public import SymPlGH.Evaluation.Odd.Record.TraceTrees

/-!
# The physical trees with a dictionary, and the pairing of their contour trees

See Section 15 (Theorem 15.20, Step 7).

The physical trees of the distributed trees with dictionary nodes are built as those of the record (`xphysOf`,
`xphysRootOf`): the lines of `R` are carried on the edges, every leaf position closes the line through it, and the root
joins the output and the input line. Their coordinates are the values of the distributed trees with the lines at the
ends of their intervals (`xphysRootOf_spec`); for a represented map `F` the pairing of the pinned tree against the
query tree is `Σ_i Σ_p conj((K F)(p, i)) F(p, i)` (`xcontourPair_eq`).

* `XPNode`, `xpCoeff`, `XPhysCodes`, `xphysAlphabet`, `xphysOf`, `xphysRootOf`;
* `xsemA`, `xsemA_eq`, `xsemA_of_rep`;
* `xphysRootOf_spec`, `xfrontLetter_physAlphabet`, `xcontourPair_eq`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet)
open SymPlGH.Evaluation.Odd.Phase (TreeAlphabet PTree pvalue sumCodes sumCodes_congr ContourData pairValue)
open SymPlGH.Evaluation.Odd.Phase (sumCodes_append sumCodes_mul sumCodes_mul_right sumCodes_sum)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation}


/-- The physical node types with a dictionary, of the side `s` (the tree `u` or the tree `v`): the root, a node of
the distributed tree, and a leaf position of a type; and the nodes of the zero tree on a word
(a join of two subtrees, an empty end, a letter), all with coefficient zero. -/
inductive XPNode (R : RecordDatum L) (D : R.NodeDict) where
  | root (s : Bool)
  | inner (s : Bool) (ν : XNode R D)
  | slot (s : Bool) (o : Option (Fin R.letters))
  | blankJoin
  | blankEnd
  | blankLetter (a : Fin R.letters)


namespace RecordDatum

variable (R : RecordDatum L) (laws : R.Laws) (D : R.NodeDict)

/-! ## The physical alphabet with a dictionary -/

/-- The input edge type of a physical node. -/
def xpIn : XPNode R D → PEdge R
  | .root _ => .root
  | .inner _ ν => .aug (R.xInput D ν)
  | .slot _ o => .aug (some o)
  | .blankJoin => .aug none
  | .blankEnd => .aug none
  | .blankLetter _ => .aug none

/-- The outputs of a physical node: physical letters and child edges, in order. -/
def xpOuts : XPNode R D → List (Fin R.physSites.types ⊕ PEdge R)
  | .root _ => [.inl R.physRoot, .inr (.aug none)]
  | .inner _ ν => (R.xOutputs D ν).map fun t => .inr (.aug t)
  | .slot _ none => []
  | .slot _ (some a) => [.inl (R.physLetter a)]
  | .blankJoin => [.inr (.aug none), .inr (.aug none)]
  | .blankEnd => []
  | .blankLetter a => [.inl (R.physLetter a)]

/-- **The coefficients of the physical nodes**, through the ring map `f s` of the side `s`. -/
def xpCoeff {M : Type} [CommRing M] (f : Bool → L.K →+* M) : XPNode R D → ℕ → List ℕ → M
  | .root _, i, pre => match pre with
    | [r, J] => if J = r + R.rdim * i then 1 else 0
    | _ => 0
  | .slot s o, i, pre => f s (if jOf (R.posDim o) i < R.posDim o then
      R.chainSeg laws [o] [jOf (R.posDim o) i] (R.lOf (R.posDim o) i) (R.rOf (R.posDim o) i) pre
    else 0)
  | .inner s ν, i, pre =>
      f s (R.xCoeff laws D ν (jOf (R.dEdgeDim (R.xInput D ν)) i) (R.zipCodes (R.xOutputs D ν) pre)) *
        R.link (R.lOf (R.dEdgeDim (R.xInput D ν)) i) (R.rOf (R.dEdgeDim (R.xInput D ν)) i)
          (R.xOutputs D ν) pre
  | .blankJoin, _, _ => 0
  | .blankEnd, _, _ => 0
  | .blankLetter _, _, _ => 0

/-- **Numberings of the physical node and edge types.** -/
structure XPhysCodes where
  nodes : ℕ
  enc : XPNode R D → Fin nodes
  dec : Fin nodes → XPNode R D
  dec_enc : ∀ p, dec (enc p) = p
  edges : ℕ
  encE : PEdge R → Fin edges
  decE : Fin edges → PEdge R
  decE_encE : ∀ e, decE (encE e) = e

/-- **The physical tree alphabet** of the numbering `C`, over a field `M` with the ring maps `f`. -/
abbrev xphysAlphabet (C : R.XPhysCodes D) (M : ExactFieldPresentation) (f : Bool → L.K →+* M.K) :
    TreeAlphabet M R.physSites where
  edges := C.edges
  edgeDim e := R.pEdgeDim (C.decE e)
  root := C.encE .root
  nodes := C.nodes
  input k := C.encE (R.xpIn D (C.dec k))
  outputs k := (R.xpOuts D (C.dec k)).map (Sum.map id C.encE)
  coeff k i pre := R.xpCoeff laws D f (C.dec k) i pre

mutual
/-- **The physical tree of a distributed tree** with the types of its leaf positions. -/
def xphysOf (s : Bool) : DTree (XNode R D) → List (Option (Fin R.letters)) → PTree (XPNode R D)
  | .leaf, ts => .node (.slot s (ts.headD none)) []
  | .node ν cs, ts => .node (.inner s ν) (xphysOfL s cs ts)
/-- The physical trees of a list of children. -/
def xphysOfL (s : Bool) : List (DTree (XNode R D)) → List (Option (Fin R.letters)) →
    List (PTree (XPNode R D))
  | [], _ => []
  | c :: cs, ts => xphysOf s c (ts.take c.leaves) :: xphysOfL s cs (ts.drop c.leaves)
end

/-- The physical tree with its root node. -/
def xphysRootOf (s : Bool) (T : DTree (XNode R D)) (ts : List (Option (Fin R.letters))) :
    PTree (XPNode R D) :=
  .node (.root s) [R.xphysOf D s T ts]



/-! ## Distributed trees with the lines at the ends of their intervals -/

/-! ## Distributed trees with the lines at the ends of their intervals -/

mutual
/-- **The value of a distributed tree with the lines of `R` at the two ends of its interval**:
its input index `e`, the line `σL` leaving on the left and the line `σR` entering on the right,
at the letter codes `xs` of its interval, for leaf positions of types `ts`. -/
def xsemA : DTree (XNode R D) → List (Option (Fin R.letters)) → ℕ → ℕ → ℕ → List ℕ → L.K
  | .leaf, ts, e, σL, σR, xs =>
      if e < R.posDim (ts.headD none) then R.chainSeg laws ts [e] σL σR xs else 0
  | .node ν cs, ts, e, σL, σR, xs => xsemAL ν e [] σL σR (R.xOutputs D ν) cs ts xs
/-- The value of a node from its first children: the indices `pre` of the children read so far,
the line `σL` left of the remaining children. -/
def xsemAL (ν : XNode R D) (e : ℕ) : List ℕ → ℕ → ℕ → List (Option (Option (Fin R.letters))) →
    List (DTree (XNode R D)) → List (Option (Fin R.letters)) → List ℕ → L.K
  | pre, σL, σR, [], [], _, _ => if σL = σR then R.xCoeff laws D ν e pre else 0
  | pre, σL, σR, t :: tts, c :: cs, ts, xs =>
      ∑ j ∈ Finset.range (R.dEdgeDim t), ∑ μ ∈ Finset.range R.rdim,
        xsemA c (ts.take c.leaves) j σL μ (xs.take (R.nLetters (ts.take c.leaves))) *
          xsemAL ν e (pre ++ [j]) μ σR tts cs (ts.drop c.leaves)
            (xs.drop (R.nLetters (ts.take c.leaves)))
  | _, _, _, [], _ :: _, _, _ => 0
  | _, _, _, _ :: _, [], _, _ => 0
end

mutual
/-- **The lines at the ends of the interval give the contraction with the chain.** -/
theorem xsemA_eq : ∀ (T : DTree (XNode R D)) (d : ℕ) (ts : List (Option (Fin R.letters)))
    (e σL σR : ℕ) (xs : List ℕ), DTree.WF (R.xAlphabet laws D) T →
    DTree.leafDims (R.xAlphabet laws D) d T = ts.map R.posDim → xs.length = R.nLetters ts →
    σL < R.rdim →
    R.xsemA laws D T ts e σL σR xs =
      sumCodes (ts.map R.posDim) fun cs =>
        DTree.sem (R.xAlphabet laws D) T e cs * R.chainSeg laws ts cs σL σR xs
  | .leaf, d, ts, e, σL, σR, xs, _, hd, _, _ => by
    match ts, hd with
    | [o], hd =>
      simp only [DTree.leafDims, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hd
      subst hd
      simp only [xsemA, List.headD_cons, List.map_cons, List.map_nil, sumCodes, DTree.sem,
        List.cons.injEq, and_true, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_range]
      rfl
  | .node ν cs, d, ts, e, σL, σR, xs, hw, hd, hx, hL => by
    simp only [xsemA, DTree.sem]
    exact xsemAL_eq ν e [] σL σR (R.xOutputs D ν) cs ts xs hw.1 hw.2 hd hx hL
/-- The semantics at a node is the chain segment of the semantics of its children. -/
theorem xsemAL_eq (ν : XNode R D) (e : ℕ) : ∀ (pre : List ℕ) (σL σR : ℕ)
    (tts : List (Option (Option (Fin R.letters)))) (cs : List (DTree (XNode R D)))
    (ts : List (Option (Fin R.letters))) (xs : List ℕ), tts.length = cs.length →
    DTree.WFL (R.xAlphabet laws D) cs →
    DTree.leafDimsL (R.xAlphabet laws D) tts cs = ts.map R.posDim →
    xs.length = R.nLetters ts → σL < R.rdim →
    R.xsemAL laws D ν e pre σL σR tts cs ts xs =
      sumCodes (ts.map R.posDim) fun codes =>
        DTree.semL (R.xAlphabet laws D) ν e pre tts cs codes * R.chainSeg laws ts codes σL σR xs
  | pre, σL, σR, [], [], ts, xs, _, _, hd, hx, _ => by
    have hts : ts = [] := by
      simpa [DTree.leafDimsL] using hd.symm
    subst hts
    have hxs : xs = [] := by simpa [nLetters] using hx
    subst hxs
    simp only [xsemAL, List.map_nil, sumCodes, DTree.semL, ite_true, chainSeg, mul_ite, mul_one,
      mul_zero]
  | pre, σL, σR, t :: tts, c :: cs, ts, xs, hl, hw, hd, hx, hL => by
    have hlc : (DTree.leafDims (R.xAlphabet laws D) (R.dEdgeDim t) c).length = c.leaves :=
      DTree.length_leafDims (R.xAlphabet laws D) _ c hw.1
    have hd' : DTree.leafDims (R.xAlphabet laws D) (R.dEdgeDim t) c ++
        DTree.leafDimsL (R.xAlphabet laws D) tts cs = ts.map R.posDim := hd
    have h1 : DTree.leafDims (R.xAlphabet laws D) (R.dEdgeDim t) c =
        (ts.take c.leaves).map R.posDim := by
      rw [List.map_take, ← hd', ← hlc, List.take_left' rfl]
    have h2 : DTree.leafDimsL (R.xAlphabet laws D) tts cs = (ts.drop c.leaves).map R.posDim := by
      rw [List.map_drop, ← hd', ← hlc, List.drop_left' rfl]
    have hlen1 : (ts.take c.leaves).length = c.leaves := by
      rw [← List.length_map (f := R.posDim), ← h1, hlc]
    have hn : R.nLetters ts = R.nLetters (ts.take c.leaves) + R.nLetters (ts.drop c.leaves) := by
      rw [← R.nLetters_append, List.take_append_drop]
    have hx1 : (xs.take (R.nLetters (ts.take c.leaves))).length = R.nLetters (ts.take c.leaves) := by
      rw [List.length_take]
      omega
    have hx2 : (xs.drop (R.nLetters (ts.take c.leaves))).length = R.nLetters (ts.drop c.leaves) := by
      rw [List.length_drop]
      omega
    rw [xsemAL]
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun μ hμ => by
      rw [xsemA_eq c (R.dEdgeDim t) (ts.take c.leaves) j σL μ _ hw.1 h1 hx1 hL,
        xsemAL_eq ν e (pre ++ [j]) μ σR tts cs (ts.drop c.leaves) _ (by simpa using hl) hw.2 h2 hx2
          (Finset.mem_range.mp hμ)]]
    have hts := List.take_append_drop c.leaves ts
    have hxs := List.take_append_drop (R.nLetters (ts.take c.leaves)) xs
    conv_rhs => rw [← hts, List.map_append, sumCodes_append]
    rw [sumCodes_congr _ _ (fun c1 => ∑ j ∈ Finset.range (R.dEdgeDim t), ∑ μ ∈ Finset.range R.rdim,
      (DTree.sem (R.xAlphabet laws D) c j c1 *
        R.chainSeg laws (ts.take c.leaves) c1 σL μ (xs.take (R.nLetters (ts.take c.leaves)))) *
      sumCodes ((ts.drop c.leaves).map R.posDim) fun c2 =>
        DTree.semL (R.xAlphabet laws D) ν e (pre ++ [j]) tts cs c2 *
          R.chainSeg laws (ts.drop c.leaves) c2 μ σR (xs.drop (R.nLetters (ts.take c.leaves))))
      fun c1 hc1 _ => ?_]
    · rw [sumCodes_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sumCodes_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [sumCodes_mul_right]
    · rw [sumCodes_congr _ _ (fun c2 => ∑ j ∈ Finset.range (R.dEdgeDim t), ∑ μ ∈ Finset.range R.rdim,
        (DTree.sem (R.xAlphabet laws D) c j c1 *
          R.chainSeg laws (ts.take c.leaves) c1 σL μ (xs.take (R.nLetters (ts.take c.leaves)))) *
        (DTree.semL (R.xAlphabet laws D) ν e (pre ++ [j]) tts cs c2 *
          R.chainSeg laws (ts.drop c.leaves) c2 μ σR (xs.drop (R.nLetters (ts.take c.leaves)))))
        fun c2 _ _ => ?_]
      · rw [sumCodes_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [sumCodes_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [sumCodes_mul]
      · have hc1' : c1.length = c.leaves := by rw [hc1]; simpa using hlen1
        rw [DTree.semL, List.take_left' hc1', List.drop_left' hc1']
        conv_lhs => rw [← hxs]
        rw [R.chainSeg_append laws _ _ _ _ _ _ σL σR hL (by rw [hc1]; simp) hx1, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun μ _ => ?_
        ring
  | _, _, _, [], _ :: _, _, _, hl, _, _, _, _ => by simp at hl
  | _, _, _, _ :: _, [], _, _, hl, _, _, _, _ => by simp at hl
end


/-- **The value of the tree with its lines is the entry of the represented map.** -/
theorem xsemA_of_rep {w : List (Fin R.letters)}
    (M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (T : DTree (XNode R D))
    (ts : List (Option (Fin R.letters))) (hrep : R.XTreeRep laws D M (some (T, ts)))
    (r i : R.Reg) (x : WordIdx R.letterDim w) :
    R.xsemA laws D T ts 0 r.val i.val (R.wordCodes w x) = M (r, x) (i, ()) := by
  obtain ⟨s, rfl, hT, _, hdims, _, _, hcol⟩ := hrep
  have hc := congrFun (hcol i) (r, x)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hc
  rw [hc]
  simp only [chainCol, R.chain_eq_chainSeg laws]
  rw [R.sum_SIdx_codes s fun cs => DTree.sem (R.xAlphabet laws D) T 0 cs *
    R.chainSeg laws (R.slotTypes s) cs r.val i.val (R.wordCodes w x)]
  rw [R.xsemA_eq laws D T 1 (R.slotTypes s) 0 r.val i.val _ hT hdims
    (by rw [R.nLetters_slotTypes, R.length_wordCodes]) r.isLt]



/-! ## The values of the physical trees -/

section Eval

open SymPlGH.Evaluation.Odd.Phase (pvalue pvalueL nodeCoordinates nodeWord)

variable (C : R.XPhysCodes D) (M : ExactFieldPresentation) (f : Bool → L.K →+* M.K)

/-- The leaf types of a leaf are a single filled slot. -/
theorem xts_of_leafTypes_leaf {t : Option (Option (Fin R.letters))} {ts : List (Option (Fin R.letters))}
    (h : DTree.leafTypes (R.xAlphabet laws D) t .leaf = ts.map some) :
    ∃ o, ts = [o] ∧ t = some o := by
  match ts, h with
  | [o], h =>
    simp only [DTree.leafTypes, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    exact ⟨o, rfl, h⟩

mutual
/-- **The leaf word of a physical tree** is the word of the letters of its positions. -/
theorem xword_physOf (s : Bool) : ∀ (T : DTree (XNode R D)) (ts : List (Option (Fin R.letters))),
    DTree.WF (R.xAlphabet laws D) T → T.leaves = ts.length →
    (pvalue (R.xphysAlphabet laws D C M f) (PTree.map C.enc (R.xphysOf D s T ts))).2.1 =
      (ts.filterMap id).map R.physLetter
  | .leaf, ts, _, hl => by
    match ts, hl with
    | [o], _ =>
      cases o with
      | none => simp [xphysOf, PTree.map, PTree.mapL, pvalue, pvalueL, C.dec_enc, xpOuts, nodeWord]
      | some a => simp [xphysOf, PTree.map, PTree.mapL, pvalue, pvalueL, C.dec_enc, xpOuts, nodeWord]
  | .node ν cs, ts, hw, hl => by
    simp only [xphysOf, PTree.map, pvalue, C.dec_enc, xpOuts, List.map_map]
    exact xword_physOfL s (R.xOutputs D ν) cs ts hw.1 hw.2 hl
/-- The word of physical trees is the physical letters of their filled slots. -/
theorem xword_physOfL (s : Bool) : ∀ (tts : List (Option (Option (Fin R.letters))))
    (cs : List (DTree (XNode R D))) (ts : List (Option (Fin R.letters))),
    tts.length = cs.length → DTree.WFL (R.xAlphabet laws D) cs → DTree.leavesL cs = ts.length →
    nodeWord (R.xphysAlphabet laws D C M f)
      (tts.map (Sum.map id C.encE ∘ fun t => Sum.inr (PEdge.aug t)))
      (pvalueL (R.xphysAlphabet laws D C M f) (PTree.mapL C.enc (R.xphysOfL D s cs ts))) =
      (ts.filterMap id).map R.physLetter
  | [], [], ts, _, _, hl => by
    have : ts = [] := List.length_eq_zero_iff.mp (by simpa [DTree.leavesL] using hl.symm)
    subst this
    simp [xphysOfL, PTree.mapL, pvalueL, nodeWord]
  | t :: tts, c :: cs, ts, hl, hw, hlv => by
    have hc : c.leaves ≤ ts.length := by simp [DTree.leavesL] at hlv; omega
    simp only [List.map_cons, Function.comp_apply, Sum.map_inr, xphysOfL, PTree.mapL, pvalueL,
      nodeWord]
    rw [xword_physOf s c (ts.take c.leaves) hw.1 (by simp; omega),
      xword_physOfL s tts cs (ts.drop c.leaves) (by simpa using hl) hw.2
        (by simp [DTree.leavesL] at hlv; simp; omega)]
    rw [← List.map_append, ← List.filterMap_append, List.take_append_drop]
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _ => by simp at hl
end


/-- The leaf types of a list split into those of the first tree and the rest. -/
theorem xsplit_leafTypesL (t : Option (Option (Fin R.letters)))
    (tts : List (Option (Option (Fin R.letters)))) (c : DTree (XNode R D)) (cs : List (DTree (XNode R D)))
    (ts : List (Option (Fin R.letters))) (hw : DTree.WF (R.xAlphabet laws D) c)
    (h : DTree.leafTypesL (R.xAlphabet laws D) (t :: tts) (c :: cs) = ts.map some) :
    DTree.leafTypes (R.xAlphabet laws D) t c = (ts.take c.leaves).map some ∧
      DTree.leafTypesL (R.xAlphabet laws D) tts cs = (ts.drop c.leaves).map some ∧
      (ts.take c.leaves).length = c.leaves := by
  have hlc := DTree.length_leafTypes (R.xAlphabet laws D) t c hw
  have h' : DTree.leafTypes (R.xAlphabet laws D) t c ++ DTree.leafTypesL (R.xAlphabet laws D) tts cs =
      ts.map some := h
  have e1 : DTree.leafTypes (R.xAlphabet laws D) t c = (ts.take c.leaves).map some := by
    rw [List.map_take, ← h', ← hlc, List.take_left' rfl]
  refine ⟨e1, ?_, ?_⟩
  · rw [List.map_drop, ← h', ← hlc, List.drop_left' rfl]
  · rw [← List.length_map (f := (some : Option (Fin R.letters) → _)), ← e1, hlc]

/-- The word of a physical tree has one entry per letter. -/
theorem xlength_word_physOf (s : Bool) (T : DTree (XNode R D)) (ts : List (Option (Fin R.letters)))
    (hT : DTree.WF (R.xAlphabet laws D) T) (hl : T.leaves = ts.length) :
    (pvalue (R.xphysAlphabet laws D C M f) (PTree.map C.enc (R.xphysOf D s T ts))).2.1.length =
      R.nLetters ts := by
  rw [R.xword_physOf laws D C M f s T ts hT hl, List.length_map]
  rfl

mutual
/-- **The coordinates of a physical tree** are the values of the distributed tree with the lines
of `R` at the two ends of its interval, read through the ring map of its side. -/
theorem xcoords_physOf (hr : 0 < R.rdim) (s : Bool) : ∀ (T : DTree (XNode R D))
    (t : Option (Option (Fin R.letters))) (ts : List (Option (Fin R.letters))) (i : ℕ) (xs : List ℕ),
    DTree.WF (R.xAlphabet laws D) T → DTree.Typed (R.xAlphabet laws D) t T →
    DTree.leafTypes (R.xAlphabet laws D) t T = ts.map some → xs.length = R.nLetters ts →
    (pvalue (R.xphysAlphabet laws D C M f) (PTree.map C.enc (R.xphysOf D s T ts))).2.2 i xs =
      f s (R.xsemA laws D T ts (jOf (R.dEdgeDim t) i) (R.lOf (R.dEdgeDim t) i) (R.rOf (R.dEdgeDim t) i)
        xs)
  | .leaf, t, ts, i, xs, _, _, htys, hx => by
    obtain ⟨o, rfl, rfl⟩ := R.xts_of_leafTypes_leaf laws D htys
    cases o with
    | none =>
      have hxs : xs = [] := by simpa [nLetters] using hx
      subst hxs
      simp [xphysOf, PTree.map, PTree.mapL, pvalue, pvalueL, C.dec_enc, xpOuts, nodeCoordinates,
        xpCoeff, xsemA, dEdgeDim]
    | some a =>
      match xs, hx with
      | [y], _ =>
        simp [xphysOf, PTree.map, PTree.mapL, pvalue, pvalueL, C.dec_enc, xpOuts, nodeCoordinates,
          xpCoeff, xsemA, dEdgeDim]
  | .node ν cs, t, ts, i, xs, hw, hty, htys, hx => by
    obtain ⟨hin, htyL⟩ := hty
    subst hin
    simp only [xphysOf, PTree.map, pvalue, C.dec_enc, xpOuts, List.map_map]
    rw [xcoords_physOfL hr s ν i [] [] (R.xOutputs D ν) cs ts xs (by simp) rfl hw.1 hw.2 htyL htys hx
      (by simpa [lineAfter] using R.lOf_lt hr _ i)]
    simp [linkPre, lineAfter, zipCodes, xsemA]
/-- The coordinates of physical trees are the coordinates of the trees with augmented edges. -/
theorem xcoords_physOfL (hr : 0 < R.rdim) (s : Bool) (ν : XNode R D) (i : ℕ) :
    ∀ (outsPre : List (Option (Option (Fin R.letters)))) (preJ : List ℕ)
    (outsRest : List (Option (Option (Fin R.letters)))) (cs : List (DTree (XNode R D)))
    (ts : List (Option (Fin R.letters))) (xs : List ℕ),
    outsPre ++ outsRest = R.xOutputs D ν → preJ.length = outsPre.length → outsRest.length = cs.length →
    DTree.WFL (R.xAlphabet laws D) cs → DTree.TypedL (R.xAlphabet laws D) outsRest cs →
    DTree.leafTypesL (R.xAlphabet laws D) outsRest cs = ts.map some → xs.length = R.nLetters ts →
    R.lineAfter (R.lOf (R.dEdgeDim (R.xInput D ν)) i) outsPre preJ < R.rdim →
    nodeCoordinates (R.xphysAlphabet laws D C M f) (C.enc (.inner s ν)) i preJ
        (outsRest.map (Sum.map id C.encE ∘ fun t => Sum.inr (PEdge.aug t)))
        (pvalueL (R.xphysAlphabet laws D C M f) (PTree.mapL C.enc (R.xphysOfL D s cs ts))) xs =
      R.linkPre (R.lOf (R.dEdgeDim (R.xInput D ν)) i) outsPre preJ *
        f s (R.xsemAL laws D ν (jOf (R.dEdgeDim (R.xInput D ν)) i) (R.zipCodes outsPre preJ)
          (R.lineAfter (R.lOf (R.dEdgeDim (R.xInput D ν)) i) outsPre preJ)
          (R.rOf (R.dEdgeDim (R.xInput D ν)) i) outsRest cs ts xs)
  | outsPre, preJ, [], [], ts, xs, hout, hpre, _, _, _, htys, hx, _ => by
    have hts : ts = [] := by simpa [DTree.leafTypesL] using htys.symm
    subst hts
    have hxs : xs = [] := by simpa [nLetters] using hx
    subst hxs
    simp only [List.append_nil] at hout
    subst hout
    simp only [List.map_nil, xphysOfL, PTree.mapL, pvalueL, nodeCoordinates, C.dec_enc, xpCoeff, xsemAL]
    rw [R.link_eq _ _ _ _ hpre]
    split_ifs
    · rw [mul_one, mul_comm]
    · rw [mul_zero, mul_zero, map_zero, mul_zero]
  | outsPre, preJ, t :: rest, c :: cs, ts, xs, hout, hpre, hl, hw, hty, htys, hx, hlam => by
    obtain ⟨h1, h2, hlen1⟩ := R.xsplit_leafTypesL laws D t rest c cs ts hw.1 htys
    have hn : R.nLetters ts = R.nLetters (ts.take c.leaves) + R.nLetters (ts.drop c.leaves) := by
      rw [← R.nLetters_append, List.take_append_drop]
    have hwl := R.xlength_word_physOf laws D C M f s c (ts.take c.leaves) hw.1 hlen1.symm
    simp only [List.map_cons, Function.comp_apply, Sum.map_inr, xphysOfL, PTree.mapL, pvalueL,
      nodeCoordinates]
    rw [hwl]
    rw [Fin.sum_univ_eq_sum_range (fun J => (pvalue (R.xphysAlphabet laws D C M f)
      (PTree.map C.enc (R.xphysOf D s c (ts.take c.leaves)))).2.2 J (xs.take (R.nLetters (ts.take c.leaves))) *
        nodeCoordinates (R.xphysAlphabet laws D C M f) (C.enc (.inner s ν)) i (preJ ++ [J])
          (rest.map (Sum.map id C.encE ∘ fun t => Sum.inr (PEdge.aug t)))
          (pvalueL (R.xphysAlphabet laws D C M f) (PTree.mapL C.enc (R.xphysOfL D s cs (ts.drop c.leaves))))
          (xs.drop (R.nLetters (ts.take c.leaves)))), C.decE_encE]
    change ∑ J ∈ Finset.range (R.dEdgeDim t * (R.rdim * R.rdim)), _ = _
    rw [Finset.sum_congr rfl fun J hJ => by
      rw [xcoords_physOf hr s c t (ts.take c.leaves) J _ hw.1 hty.1 h1 (by rw [List.length_take]; omega),
        xcoords_physOfL hr s ν i (outsPre ++ [t]) (preJ ++ [J]) rest cs (ts.drop c.leaves) _
          (by simp [hout]) (by simp [hpre]) (by simpa using hl) hw.2 hty.2 h2
          (by rw [List.length_drop]; omega)
          (by rw [R.lineAfter_snoc _ _ _ _ _ hpre]; exact R.rOf_lt (Finset.mem_range.mp hJ)),
        R.linkPre_snoc _ _ _ _ _ hpre, R.lineAfter_snoc _ _ _ _ _ hpre, R.zipCodes_snoc _ _ _ _ hpre]]
    rw [R.sum_range_augJ]
    conv_rhs => rw [xsemAL, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < R.dEdgeDim t := Finset.mem_range.mp hj
    rw [Finset.sum_eq_single (R.lineAfter (R.lOf (R.dEdgeDim (R.xInput D ν)) i) outsPre preJ)]
    · rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [R.jOf_augJ hj', R.lOf_augJ hj' hlam, R.rOf_augJ hj' hlam, map_mul]
      simp only [ite_true, mul_one]
      ring
    · intro l hl hne
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [R.lOf_augJ hj' (Finset.mem_range.mp hl)]
      simp [hne]
    · intro h
      exact absurd (Finset.mem_range.mpr hlam) h
  | _, _, [], _ :: _, _, _, _, _, hl, _, _, _, _, _ => by simp at hl
  | _, _, _ :: _, [], _, _, _, _, hl, _, _, _, _, _ => by simp at hl
end


open SymPlGH.Evaluation.Odd.Phase (PWT PWTL childCount) in
mutual
/-- **Physical trees are well typed**, with the input edge of their root distributed edge type. -/
theorem xpwt_physOf (s : Bool) : ∀ (T : DTree (XNode R D)) (t : Option (Option (Fin R.letters)))
    (ts : List (Option (Fin R.letters))), DTree.WF (R.xAlphabet laws D) T →
    DTree.Typed (R.xAlphabet laws D) t T → DTree.leafTypes (R.xAlphabet laws D) t T = ts.map some →
    PWT (R.xphysAlphabet laws D C M f) (PTree.map C.enc (R.xphysOf D s T ts)) ∧
      ((pvalue (R.xphysAlphabet laws D C M f) (PTree.map C.enc (R.xphysOf D s T ts))).1 = C.encE (.aug t))
  | .leaf, t, ts, _, _, htys => by
    obtain ⟨o, rfl, rfl⟩ := R.xts_of_leafTypes_leaf laws D htys
    cases o with
    | none =>
      refine ⟨⟨?_, ?_, trivial⟩, ?_⟩ <;>
        simp [xphysOf, PTree.map, PTree.mapL, pvalue, pvalueL, childCount, C.dec_enc, xpOuts, xpIn]
    | some a =>
      refine ⟨⟨?_, ?_, trivial⟩, ?_⟩ <;>
        simp [xphysOf, PTree.map, PTree.mapL, pvalue, pvalueL, childCount, C.dec_enc, xpOuts, xpIn]
  | .node ν cs, t, ts, hw, hty, htys => by
    obtain ⟨hin, htyL⟩ := hty
    subst hin
    obtain ⟨h1, h2, h3⟩ := xpwtL_physOfL s (R.xOutputs D ν) cs ts hw.1 hw.2 htyL htys
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [childCount, C.dec_enc, xpOuts, List.map_map]
      rw [h1]
      simp [List.filter_map, Function.comp_def, hw.1]
    · simp only [C.dec_enc, xpOuts, List.map_map]
      rw [h2]
      simp [List.filterMap_map, Function.comp_def]
    · exact h3
    · simp [xphysOf, PTree.map, pvalue, C.dec_enc, xpIn]
/-- Physical trees of well-formed trees are well-typed. -/
theorem xpwtL_physOfL (s : Bool) : ∀ (tts : List (Option (Option (Fin R.letters))))
    (cs : List (DTree (XNode R D))) (ts : List (Option (Fin R.letters))), tts.length = cs.length →
    DTree.WFL (R.xAlphabet laws D) cs → DTree.TypedL (R.xAlphabet laws D) tts cs →
    DTree.leafTypesL (R.xAlphabet laws D) tts cs = ts.map some →
    ((pvalueL (R.xphysAlphabet laws D C M f) (PTree.mapL C.enc (R.xphysOfL D s cs ts))).length = cs.length) ∧
      ((pvalueL (R.xphysAlphabet laws D C M f) (PTree.mapL C.enc (R.xphysOfL D s cs ts))).map Prod.fst =
        tts.map fun t => C.encE (.aug t)) ∧
      PWTL (R.xphysAlphabet laws D C M f) (PTree.mapL C.enc (R.xphysOfL D s cs ts))
  | [], [], ts, _, _, _, _ => ⟨rfl, rfl, trivial⟩
  | t :: tts, c :: cs, ts, hl, hw, hty, htys => by
    obtain ⟨e1, e2, _⟩ := R.xsplit_leafTypesL laws D t tts c cs ts hw.1 htys
    obtain ⟨p1, p2⟩ := xpwt_physOf s c t (ts.take c.leaves) hw.1 hty.1 e1
    obtain ⟨q1, q2, q3⟩ := xpwtL_physOfL s tts cs (ts.drop c.leaves) (by simpa using hl) hw.2 hty.2 e2
    simp only [xphysOfL, PTree.mapL, pvalueL, List.length_cons, List.map_cons, q1, q2, p2]
    exact ⟨by simp, by simp, p1, q3⟩
  | [], _ :: _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _, _ => by simp at hl
end


open SymPlGH.Evaluation.Odd.Phase (PWT PWTL childCount) in
/-- **The physical tree with its root**: well typed, with the root edge, the leaf word of the line
of `R` followed by the letters of the positions, and coordinates `u(τ; r, xs)` the value of the
distributed tree between the output line `r` and the input line `τ`. -/
theorem xphysRootOf_spec (hr : 0 < R.rdim) (s : Bool) (T : DTree (XNode R D))
    (ts : List (Option (Fin R.letters))) (hT : DTree.WF (R.xAlphabet laws D) T)
    (hty : DTree.Typed (R.xAlphabet laws D) none T)
    (htys : DTree.leafTypes (R.xAlphabet laws D) none T = ts.map some) :
    PWT (R.xphysAlphabet laws D C M f) (PTree.map C.enc (R.xphysRootOf D s T ts)) ∧
      (pvalue (R.xphysAlphabet laws D C M f) (PTree.map C.enc (R.xphysRootOf D s T ts))).1 = C.encE .root ∧
      (pvalue (R.xphysAlphabet laws D C M f) (PTree.map C.enc (R.xphysRootOf D s T ts))).2.1 =
        R.physRoot :: (ts.filterMap id).map R.physLetter ∧
      ∀ (r τ : ℕ) (xs : List ℕ), r < R.rdim → τ < R.rdim → xs.length = R.nLetters ts →
        (pvalue (R.xphysAlphabet laws D C M f) (PTree.map C.enc (R.xphysRootOf D s T ts))).2.2 τ (r :: xs) =
          f s (R.xsemA laws D T ts 0 r τ xs) := by
  have hlv : T.leaves = ts.length := by
    rw [← DTree.length_leafTypes (R.xAlphabet laws D) none T hT, htys, List.length_map]
  obtain ⟨p1, p2⟩ := R.xpwt_physOf laws D C M f s T none ts hT hty htys
  have hw := R.xword_physOf laws D C M f s T ts hT hlv
  refine ⟨⟨?_, ?_, p1, trivial⟩, ?_, ?_, fun r τ xs hr' hτ hx => ?_⟩
  · simp [PTree.mapL, pvalueL, childCount, C.dec_enc, xpOuts]
    rfl
  · simp [PTree.mapL, pvalueL, C.dec_enc, xpOuts, p2]
    rfl
  · simp [xphysRootOf, PTree.map, pvalue, C.dec_enc, xpIn]
  · simp [xphysRootOf, PTree.map, PTree.mapL, pvalue, pvalueL, C.dec_enc, xpOuts, nodeWord, hw]
  · have hwl := R.xlength_word_physOf laws D C M f s T ts hT hlv
    simp only [xphysRootOf, PTree.map, PTree.mapL, pvalue, pvalueL, C.dec_enc, xpOuts, List.map_cons,
      List.map_nil, Sum.map_inl, Sum.map_inr, id, nodeCoordinates, List.headD_cons, List.tail_cons,
      List.nil_append]
    rw [hwl, ← hx, List.take_length]
    rw [Fin.sum_univ_eq_sum_range (fun J => (pvalue (R.xphysAlphabet laws D C M f)
      (PTree.map C.enc (R.xphysOf D s T ts))).2.2 J xs * R.xpCoeff laws D f (.root s) τ ([r] ++ [J])),
      C.decE_encE]
    change ∑ J ∈ Finset.range (R.dEdgeDim none * (R.rdim * R.rdim)), _ = _
    have hJ : r + R.rdim * τ < R.dEdgeDim none * (R.rdim * R.rdim) := by
      simp only [dEdgeDim, one_mul]
      nlinarith
    rw [Finset.sum_eq_single (r + R.rdim * τ)]
    · simp only [List.singleton_append, xpCoeff, ite_true, mul_one]
      rw [R.xcoords_physOf laws D C M f hr s T none ts _ xs hT hty htys hx]
      congr 1
      have e : r + R.rdim * τ = R.augJ (R.dEdgeDim none) 0 r τ := by simp [augJ, dEdgeDim]
      rw [e, R.jOf_augJ (by simp [dEdgeDim]), R.lOf_augJ (by simp [dEdgeDim]) hr',
        R.rOf_augJ (by simp [dEdgeDim]) hr']
    · intro J _ hne
      simp [xpCoeff, hne]
    · intro h
      exact absurd (Finset.mem_range.mpr hJ) h

end Eval


/-- **Every physical node has its letters in front**: its outputs are child edges after at most one letter. -/
theorem xfrontLetter_physAlphabet (C : R.XPhysCodes D) (M : ExactFieldPresentation) (f : Bool → L.K →+* M.K)
    (k : Fin C.nodes) : ContourData.FrontLetter (R.xphysAlphabet laws D C M f) k := by
  show (∃ es : List (Fin C.edges), (R.xpOuts D (C.dec k)).map (Sum.map id C.encE) = es.map Sum.inr) ∨
    ∃ (a : Fin R.physSites.types) (es : List (Fin C.edges)),
      (R.xpOuts D (C.dec k)).map (Sum.map id C.encE) = .inl a :: es.map Sum.inr
  rcases C.dec k with s | ⟨s, ν⟩ | ⟨s, _ | a⟩ | _ | _ | a
  · exact Or.inr ⟨R.physRoot, [C.encE (.aug none)], rfl⟩
  · refine Or.inl ⟨(R.xOutputs D ν).map fun t => C.encE (.aug t), ?_⟩
    simp [xpOuts]
  · exact Or.inl ⟨[], rfl⟩
  · exact Or.inr ⟨R.physLetter a, [], rfl⟩
  · exact Or.inl ⟨[C.encE (.aug none), C.encE (.aug none)], rfl⟩
  · exact Or.inl ⟨[], rfl⟩
  · exact Or.inr ⟨R.physLetter a, [], rfl⟩


/-- The physical alphabet read in the field of the datum, the same on the two sides. -/
abbrev xphysAlphabetId (C : R.XPhysCodes D) : TreeAlphabet L R.physSites :=
  R.xphysAlphabet laws D C L (fun _ => RingHom.id L.K)

/-- The physical tree of a distributed tree, in the physical alphabet read in the field of the datum. -/
abbrev xphysTreeOf (C : R.XPhysCodes D) (T₀ : DTree (XNode R D)) (ts : List (Option (Fin R.letters))) :
    PTree (Fin (R.xphysAlphabetId laws D C).nodes) :=
  PTree.map C.enc (R.xphysRootOf D false T₀ ts)

/-- **The pairing of the pinned tree against the query tree of a physical tree** (Section 15): for a contour
and the physical tree of a represented map `F`, the coefficient with the reading `δ` is
`Σ_i Σ_(r,x) conj((K F)((r,x), i)) F((r,x), i)`, where `K` is the contour map along the leaves from the contour index
`0` to the contour index `0`. -/
theorem xcontourPair_eq (hr : 0 < R.rdim) (C : R.XPhysCodes D) (C' : ContourData L R.physSites) (hdim : 0 < C'.dim)
    (τ : ℕ → Fin C'.types) {w : List (Fin R.letters)}
    (F : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (T₀ : DTree (XNode R D))
    (ts : List (Option (Fin R.letters))) (hF : R.XTreeRep laws D F (some (T₀, ts))) :
    ∑ i : Fin ((ContourData.alphabet (R.xphysAlphabetId laws D C) C').edgeDim
        (ContourData.alphabet (R.xphysAlphabetId laws D C) C').root),
      ∑ j : Fin ((ContourData.alphabet (R.xphysAlphabetId laws D C) C').edgeDim
        (ContourData.alphabet (R.xphysAlphabetId laws D C) C').root),
        (if (i : ℕ) = j then 1 else 0) *
          (pairValue (ContourData.alphabet (R.xphysAlphabetId laws D C) C') R.conj
            (ContourData.contourTree (R.xphysAlphabetId laws D C) C' false τ 0 (R.xphysTreeOf laws D C T₀ ts))
            (ContourData.contourTree (R.xphysAlphabetId laws D C) C' true τ 0 (R.xphysTreeOf laws D C T₀ ts))).2.2 i j =
      ∑ i : R.Reg, ∑ r : R.Reg, ∑ x : WordIdx R.letterDim w,
        R.conj (∑ r' : R.Reg, ∑ y : WordIdx R.letterDim w,
          ContourData.chainVal C' τ 0 (R.physRoot :: w.map R.physLetter) (r.val :: R.wordCodes w x)
            (r'.val :: R.wordCodes w y) 0 0 * F (r', y) (i, ())) * F (r, x) (i, ()) := by
  obtain ⟨s, hts, hT, _, _, hty, htys, _⟩ := id hF
  obtain ⟨pu, hroot, hword, cu⟩ :=
    R.xphysRootOf_spec laws D C L (fun _ => RingHom.id L.K) hr false T₀ ts hT hty htys
  have haf := allFront_of (R.xfrontLetter_physAlphabet laws D C L (fun _ => RingHom.id L.K))
    (R.xphysTreeOf laws D C T₀ ts)
  have hw : (ts.filterMap id).map R.physLetter = w.map R.physLetter := by rw [hts, R.filterMap_slotTypes]
  have hword' : (pvalue (R.xphysAlphabetId laws D C) (R.xphysTreeOf laws D C T₀ ts)).2.1 =
      R.physRoot :: w.map R.physLetter := by rw [hword, hw]
  have hE : (R.xphysAlphabetId laws D C).edgeDim
      (pvalue (R.xphysAlphabetId laws D C) (R.xphysTreeOf laws D C T₀ ts)).1 = R.rdim := by
    rw [hroot]
    simp [C.decE_encE, pEdgeDim]
  have hE' : (R.xphysAlphabetId laws D C).edgeDim (R.xphysAlphabetId laws D C).root = R.rdim := by
    simp [C.decE_encE, pEdgeDim]
  have hnl : ∀ x : WordIdx R.letterDim w, (R.wordCodes w x).length = R.nLetters ts := fun x => by
    rw [R.length_wordCodes, hts, R.nLetters_slotTypes]
  have hval : ∀ (i : R.Reg) (r : R.Reg) (x : WordIdx R.letterDim w),
      (pvalue (R.xphysAlphabetId laws D C) (R.xphysTreeOf laws D C T₀ ts)).2.2 i.val
        (r.val :: R.wordCodes w x) = F (r, x) (i, ()) := fun i r x => by
    rw [cu r.val i.val _ r.isLt i.isLt (hnl x)]
    exact R.xsemA_of_rep laws D F T₀ ts hF r i x
  have hpin : ∀ (i m m' : ℕ) (xs : List ℕ), i < R.rdim → m < C'.dim →
      (pvalue (ContourData.alphabet (R.xphysAlphabetId laws D C) C')
        (ContourData.contourTree (R.xphysAlphabetId laws D C) C' false τ 0
          (R.xphysTreeOf laws D C T₀ ts))).2.2 (ContourData.cJ R.rdim C'.dim i m m') xs =
        if m = 0 ∧ m' = 0 then (pvalue (R.xphysAlphabetId laws D C) (R.xphysTreeOf laws D C T₀ ts)).2.2 i xs else 0 := by
    intro i m m' xs hi hm
    have h := ContourData.pvalue_pinTree (R.xphysAlphabetId laws D C) C' τ hdim 0
      (R.xphysTreeOf laws D C T₀ ts) pu haf i m m' xs (by rw [hE]; exact hi) hm
    rw [hE] at h
    exact h
  have hqry : ∀ (i : ℕ) (xs : List ℕ), i < R.rdim →
      (pvalue (ContourData.alphabet (R.xphysAlphabetId laws D C) C')
        (ContourData.contourTree (R.xphysAlphabetId laws D C) C' true τ 0
          (R.xphysTreeOf laws D C T₀ ts))).2.2 i xs =
        sumCodes ((R.physRoot :: w.map R.physLetter).map R.physSites.spin) fun ys =>
          ContourData.chainVal C' τ 0 (R.physRoot :: w.map R.physLetter) xs ys 0 0 *
            (pvalue (R.xphysAlphabetId laws D C) (R.xphysTreeOf laws D C T₀ ts)).2.2 i ys := by
    intro i xs hi
    have h := ContourData.pvalue_queryTree (R.xphysAlphabetId laws D C) C' τ hdim 0
      (R.xphysTreeOf laws D C T₀ ts) pu haf i 0 0 xs (by rw [hE]; exact hi) hdim
    rw [hE, hword'] at h
    simpa [ContourData.cJ] using h
  obtain ⟨-, -, -, -, hm⟩ := SymPlGH.Evaluation.Odd.Phase.pairValue_spec
    (ContourData.alphabet (R.xphysAlphabetId laws D C) C') R.conj
    (ContourData.contourTree (R.xphysAlphabetId laws D C) C' false τ 0 (R.xphysTreeOf laws D C T₀ ts))
    (ContourData.contourTree (R.xphysAlphabetId laws D C) C' true τ 0 (R.xphysTreeOf laws D C T₀ ts))
    (ContourData.sameShape_contourTree _ C' τ 0 _)
    (ContourData.pwt_contourTree _ C' false τ 0 _ pu) (ContourData.pwt_contourTree _ C' true τ 0 _ pu)
  have hwc : (pvalue (ContourData.alphabet (R.xphysAlphabetId laws D C) C')
      (ContourData.contourTree (R.xphysAlphabetId laws D C) C' false τ 0
        (R.xphysTreeOf laws D C T₀ ts))).2.1 = R.physRoot :: w.map R.physLetter := by
    rw [ContourData.word_contourTree _ C' false τ 0 _, hword']
  simp only [Fin.val_inj, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_eq_sum_range (fun I => (pairValue (ContourData.alphabet (R.xphysAlphabetId laws D C) C') R.conj
    (ContourData.contourTree (R.xphysAlphabetId laws D C) C' false τ 0 (R.xphysTreeOf laws D C T₀ ts))
    (ContourData.contourTree (R.xphysAlphabetId laws D C) C' true τ 0 (R.xphysTreeOf laws D C T₀ ts))).2.2 I I)]
  show ∑ I ∈ Finset.range ((R.xphysAlphabetId laws D C).edgeDim (R.xphysAlphabetId laws D C).root * (C'.dim * C'.dim)),
    _ = _
  rw [hE', ContourData.sum_range_cJ]
  refine (Fin.sum_univ_eq_sum_range _ _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [ContourData.sum_sum_zero hdim hdim]
  · have h0 : ContourData.cJ R.rdim C'.dim i.val 0 0 = i.val := by simp [ContourData.cJ]
    rw [hm, hwc, R.sumCodes_physRoot]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
    rw [hpin i.val 0 0 _ i.isLt hdim, ite_eq_left (And.intro rfl rfl), hval, h0, hqry i.val _ i.isLt,
      R.sumCodes_physRoot]
    congr 2
    refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hval]
  · intro m hm0 m' _ hne
    rw [hm]
    refine (sumCodes_congr _ _ (fun _ => 0) fun l _ _ => ?_).trans (sumCodes_const_zero _)
    rw [hpin i.val m m' l i.isLt (Finset.mem_range.mp hm0), ite_eq_right hne, mul_zero]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

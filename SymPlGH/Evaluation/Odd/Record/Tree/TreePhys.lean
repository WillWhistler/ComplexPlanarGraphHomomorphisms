module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeFormat
public import SymPlGH.Evaluation.Odd.Record.SumRangeMul

/-!
# The physical tree alphabet of a record

See Section 15.

The physical trees are the distributed trees with the lines of `R` carried on their edges: an
edge of type `t` carries the index of `t` together with the line leaving its interval on the left
and the line entering it on the right; every leaf position becomes a node closing the line
through the position (a product of `R` at a multiplier position, the right action through the
passage at a letter position, with the letter as a physical leaf); the root node joins the
output line of `R` (the first physical leaf) and the input line (the root edge).

* `physSites`: the letters of the datum with their dimensions, and the line of `R`.
* `PEdge`, `PNode`: the physical edge and node types; `pEdgeDim`, `pIn`, `pOuts`, `pCoeff` (the
  coefficients through a ring map, chosen by the side of the tree).
* `PhysCodes`: numberings of the node and edge types; `physAlphabet`.
* `physOf`: the physical tree of a distributed tree.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet)
open SymPlGH.Evaluation.Odd.Phase (TreeAlphabet PTree)
open scoped BigOperators

/-- The physical edge types: the root edge (the input line of `R`) and the edge of a distributed
edge type with its two lines. -/
inductive PEdge {L : ExactFieldPresentation} (R : RecordDatum L) where
  | root
  | aug (t : Option (Option (Fin R.letters)))

/-- The physical node types of the side `s` (the tree `u` or the tree `v`): the root, a node of
the distributed tree, and a leaf position of a type; and the nodes of the zero tree on a word
(a join of two subtrees, an empty end, a letter), all with coefficient zero. -/
inductive PNode {L : ExactFieldPresentation} (R : RecordDatum L) where
  | root (s : Bool)
  | inner (s : Bool) (ν : DNode R)
  | slot (s : Bool) (o : Option (Fin R.letters))
  | blankJoin
  | blankEnd
  | blankLetter (a : Fin R.letters)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **The physical letters**: the letters of the datum with their dimensions, then the line of
`R`. -/
def physSites : SiteAlphabet :=
  ⟨R.letters + 1, fun i => if h : i.val < R.letters then R.letterDim ⟨i.val, h⟩ else R.rdim,
    fun _ _ => 0⟩

/-- The physical letter of a letter of the datum. -/
def physLetter (a : Fin R.letters) : Fin R.physSites.types := a.castSucc

/-- The physical letter of the line of `R`. -/
def physRoot : Fin R.physSites.types := Fin.last R.letters

/-- The dimension of a physical edge. -/
def pEdgeDim : PEdge R → ℕ
  | .root => R.rdim
  | .aug t => R.dEdgeDim t * (R.rdim * R.rdim)

/-- The code of an index `j` of a distributed edge of dimension `D` with its two lines. -/
def augJ (D j l r : ℕ) : ℕ := j + D * (l + R.rdim * r)

/-- The index of a distributed edge of dimension `D` from a physical code. -/
def jOf (D J : ℕ) : ℕ := J % D

/-- The left line from a physical code. -/
def lOf (D J : ℕ) : ℕ := J / D % R.rdim

/-- The right line from a physical code. -/
def rOf (D J : ℕ) : ℕ := J / D / R.rdim

/-- The input edge type of a physical node. -/
def pIn : PNode R → PEdge R
  | .root _ => .root
  | .inner _ ν => .aug (R.dInput ν)
  | .slot _ o => .aug (some o)
  | .blankJoin => .aug none
  | .blankEnd => .aug none
  | .blankLetter _ => .aug none

/-- The outputs of a physical node: physical letters and child edges, in order. -/
def pOuts : PNode R → List (Fin R.physSites.types ⊕ PEdge R)
  | .root _ => [.inl R.physRoot, .inr (.aug none)]
  | .inner _ ν => (R.dOutputs ν).map fun t => .inr (.aug t)
  | .slot _ none => []
  | .slot _ (some a) => [.inl (R.physLetter a)]
  | .blankJoin => [.inr (.aug none), .inr (.aug none)]
  | .blankEnd => []
  | .blankLetter a => [.inl (R.physLetter a)]

/-- The links of the lines of the children of a node: each child's left line is the right line
of the child before it (the left line `σL` for the first), the last right line is `σR`. -/
def link {M : Type} [Semiring M] : ℕ → ℕ → List (Option (Option (Fin R.letters))) → List ℕ → M
  | σL, σR, [], [] => if σL = σR then 1 else 0
  | σL, σR, t :: ts, J :: Js =>
      (if R.lOf (R.dEdgeDim t) J = σL then 1 else 0) * link (R.rOf (R.dEdgeDim t) J) σR ts Js
  | _, _, _, _ => 0

/-- The distributed indices of the children from their physical codes. -/
def zipCodes (ts : List (Option (Option (Fin R.letters)))) (Js : List ℕ) : List ℕ :=
  List.zipWith (fun t J => jOf (R.dEdgeDim t) J) ts Js

/-- **The coefficients of the physical nodes**, through the ring map `f s` of the side `s`. -/
def pCoeff {M : Type} [CommRing M] (f : Bool → L.K →+* M) : PNode R → ℕ → List ℕ → M
  | .root _, i, pre => match pre with
    | [r, J] => if J = r + R.rdim * i then 1 else 0
    | _ => 0
  | .slot s o, i, pre => f s (if jOf (R.posDim o) i < R.posDim o then
      R.chainSeg laws [o] [jOf (R.posDim o) i] (R.lOf (R.posDim o) i) (R.rOf (R.posDim o) i) pre
    else 0)
  | .inner s ν, i, pre =>
      f s (R.dCoeff laws ν (jOf (R.dEdgeDim (R.dInput ν)) i) (R.zipCodes (R.dOutputs ν) pre)) *
        R.link (R.lOf (R.dEdgeDim (R.dInput ν)) i) (R.rOf (R.dEdgeDim (R.dInput ν)) i)
          (R.dOutputs ν) pre
  | .blankJoin, _, _ => 0
  | .blankEnd, _, _ => 0
  | .blankLetter _, _, _ => 0

/-- **Numberings of the physical node and edge types.** -/
structure PhysCodes where
  nodes : ℕ
  enc : PNode R → Fin nodes
  dec : Fin nodes → PNode R
  dec_enc : ∀ p, dec (enc p) = p
  edges : ℕ
  encE : PEdge R → Fin edges
  decE : Fin edges → PEdge R
  decE_encE : ∀ e, decE (encE e) = e

/-- **The physical tree alphabet** of the numbering `C`, over a field `M` with the ring maps `f`. -/
abbrev physAlphabet (C : R.PhysCodes) (M : ExactFieldPresentation) (f : Bool → L.K →+* M.K) :
    TreeAlphabet M R.physSites where
  edges := C.edges
  edgeDim e := R.pEdgeDim (C.decE e)
  root := C.encE .root
  nodes := C.nodes
  input k := C.encE (R.pIn (C.dec k))
  outputs k := (R.pOuts (C.dec k)).map (Sum.map id C.encE)
  coeff k i pre := R.pCoeff laws f (C.dec k) i pre

mutual
/-- **The physical tree of a distributed tree** with the types of its leaf positions. -/
def physOf (s : Bool) : DTree (DNode R) → List (Option (Fin R.letters)) → PTree (PNode R)
  | .leaf, ts => .node (.slot s (ts.headD none)) []
  | .node ν cs, ts => .node (.inner s ν) (physOfL s cs ts)
/-- The physical trees of a list of children. -/
def physOfL (s : Bool) : List (DTree (DNode R)) → List (Option (Fin R.letters)) →
    List (PTree (PNode R))
  | [], _ => []
  | c :: cs, ts => physOf s c (ts.take c.leaves) :: physOfL s cs (ts.drop c.leaves)
end

/-- The physical tree with its root node. -/
def physRootOf (s : Bool) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))) :
    PTree (PNode R) :=
  .node (.root s) [R.physOf s T ts]


/-! ## Codes of the physical edges -/

/-- A sum over `range (a * b)` splits as a double sum over `j + a * m`. -/
alias sum_range_mul_eq := SymPlGH.Evaluation.Odd.Record.sum_range_mul_eq

/-- A sum over the augmented range splits into sums over the edge, line and register indices. -/
theorem sum_range_augJ {M : Type} [AddCommMonoid M] (D : ℕ) (g : ℕ → M) :
    ∑ J ∈ Finset.range (D * (R.rdim * R.rdim)), g J =
      ∑ j ∈ Finset.range D, ∑ l ∈ Finset.range R.rdim, ∑ r ∈ Finset.range R.rdim, g (R.augJ D j l r) := by
  rw [sum_range_mul_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_range_mul_eq]
  rfl

/-- The edge index of an augmented index is the edge index. -/
theorem jOf_augJ {D j l r : ℕ} (hj : j < D) : jOf D (R.augJ D j l r) = j := by
  simp [jOf, augJ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- The line index of an augmented index is the line index. -/
theorem lOf_augJ {D j l r : ℕ} (hj : j < D) (hl : l < R.rdim) : R.lOf D (R.augJ D j l r) = l := by
  have hD : 0 < D := by omega
  simp only [lOf, augJ]
  rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hj, Nat.zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hl]

/-- The register index of an augmented index is the register index. -/
theorem rOf_augJ {D j l r : ℕ} (hj : j < D) (hl : l < R.rdim) : R.rOf D (R.augJ D j l r) = r := by
  have hD : 0 < D := by omega
  have hr : 0 < R.rdim := by omega
  simp only [rOf, augJ]
  rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hj, Nat.zero_add, Nat.add_mul_div_left _ _ hr,
    Nat.div_eq_of_lt hl, Nat.zero_add]

/-- The line index is below the register dimension. -/
theorem lOf_lt (hr : 0 < R.rdim) (D J : ℕ) : R.lOf D J < R.rdim := Nat.mod_lt _ hr

/-- The register index of an index in range is below the register dimension. -/
theorem rOf_lt {D J : ℕ} (hJ : J < D * (R.rdim * R.rdim)) : R.rOf D J < R.rdim := by
  have h0 : 0 < D * (R.rdim * R.rdim) := by omega
  have hD : 0 < D := Nat.pos_of_ne_zero fun h => by simp [h] at h0
  have hr : 0 < R.rdim := Nat.pos_of_ne_zero fun h => by simp [h] at h0
  simp only [rOf]
  rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos hD hr)]
  calc J < D * (R.rdim * R.rdim) := hJ
    _ = R.rdim * (D * R.rdim) := by ring

/-! ## The links of the lines -/

/-- The links of the lines of the first children, without the last check. -/
def linkPre {M : Type} [Semiring M] : ℕ → List (Option (Option (Fin R.letters))) → List ℕ → M
  | _, [], [] => 1
  | σL, t :: ts, J :: Js =>
      (if R.lOf (R.dEdgeDim t) J = σL then 1 else 0) * linkPre (R.rOf (R.dEdgeDim t) J) ts Js
  | _, _, _ => 0

/-- The line after the first children. -/
def lineAfter : ℕ → List (Option (Option (Fin R.letters))) → List ℕ → ℕ
  | _, t :: ts, J :: Js => lineAfter (R.rOf (R.dEdgeDim t) J) ts Js
  | σL, _, _ => σL

/-- The link factor is the indicator that the line after the edges is `σR`. -/
theorem link_eq {M : Type} [Semiring M] : ∀ (σL σR : ℕ) (ts : List (Option (Option (Fin R.letters))))
    (Js : List ℕ), Js.length = ts.length →
    (R.link σL σR ts Js : M) = R.linkPre σL ts Js * (if R.lineAfter σL ts Js = σR then 1 else 0)
  | σL, σR, [], [], _ => by
    simp only [link, linkPre, lineAfter, one_mul]
    rfl
  | σL, σR, t :: ts, J :: Js, h => by
    simp only [link, linkPre, lineAfter]
    rw [link_eq _ σR ts Js (by simpa using h), mul_assoc]
    rfl
  | _, _, [], _ :: _, h => by simp at h
  | _, _, _ :: _, [], h => by simp at h

/-- The link prefix of a snoc is the link prefix times the next link indicator. -/
theorem linkPre_snoc {M : Type} [Semiring M] : ∀ (σL : ℕ) (ts : List (Option (Option (Fin R.letters))))
    (Js : List ℕ) (t : Option (Option (Fin R.letters))) (J : ℕ), Js.length = ts.length →
    (R.linkPre σL (ts ++ [t]) (Js ++ [J]) : M) =
      R.linkPre σL ts Js * (if R.lOf (R.dEdgeDim t) J = R.lineAfter σL ts Js then 1 else 0)
  | σL, [], [], t, J, _ => by
    simp only [List.nil_append, linkPre, lineAfter, mul_one, one_mul]
    rfl
  | σL, t' :: ts, J' :: Js, t, J, h => by
    simp only [List.cons_append, linkPre, lineAfter]
    rw [linkPre_snoc _ ts Js t J (by simpa using h), mul_assoc]
    rfl
  | _, [], _ :: _, _, _, h => by simp at h
  | _, _ :: _, [], _, _, h => by simp at h

/-- The line after a snoc is the register index of the last edge. -/
theorem lineAfter_snoc : ∀ (σL : ℕ) (ts : List (Option (Option (Fin R.letters)))) (Js : List ℕ)
    (t : Option (Option (Fin R.letters))) (J : ℕ), Js.length = ts.length →
    R.lineAfter (σL) (ts ++ [t]) (Js ++ [J]) = R.rOf (R.dEdgeDim t) J
  | σL, [], [], t, J, _ => by simp [lineAfter]
  | σL, t' :: ts, J' :: Js, t, J, h => by
    simp only [List.cons_append, lineAfter]
    exact lineAfter_snoc _ ts Js t J (by simpa using h)
  | _, [], _ :: _, _, _, h => by simp at h
  | _, _ :: _, [], _, _, h => by simp at h

/-- The zipped codes of a snoc end with the edge index of the last edge. -/
theorem zipCodes_snoc (ts : List (Option (Option (Fin R.letters)))) (Js : List ℕ)
    (t : Option (Option (Fin R.letters))) (J : ℕ) (h : Js.length = ts.length) :
    R.zipCodes (ts ++ [t]) (Js ++ [J]) = R.zipCodes ts Js ++ [jOf (R.dEdgeDim t) J] := by
  simp only [zipCodes]
  rw [List.zipWith_append (by omega)]
  rfl


/-! ## The values of the physical trees -/

section Eval

open SymPlGH.Evaluation.Odd.Phase (pvalue pvalueL nodeCoordinates nodeWord)

variable (C : R.PhysCodes) (M : ExactFieldPresentation) (f : Bool → L.K →+* M.K)

/-- The leaf types of a leaf are a single filled slot. -/
theorem ts_of_leafTypes_leaf {t : Option (Option (Fin R.letters))} {ts : List (Option (Fin R.letters))}
    (h : DTree.leafTypes (R.distAlphabet laws) t .leaf = ts.map some) :
    ∃ o, ts = [o] ∧ t = some o := by
  match ts, h with
  | [o], h =>
    simp only [DTree.leafTypes, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    exact ⟨o, rfl, h⟩

mutual
/-- **The leaf word of a physical tree** is the word of the letters of its positions. -/
theorem word_physOf (s : Bool) : ∀ (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))),
    DTree.WF (R.distAlphabet laws) T → T.leaves = ts.length →
    (pvalue (R.physAlphabet laws C M f) (PTree.map C.enc (R.physOf s T ts))).2.1 =
      (ts.filterMap id).map R.physLetter
  | .leaf, ts, _, hl => by
    match ts, hl with
    | [o], _ =>
      cases o with
      | none => simp [physOf, PTree.map, PTree.mapL, pvalue, pvalueL, C.dec_enc, pOuts, nodeWord]
      | some a => simp [physOf, PTree.map, PTree.mapL, pvalue, pvalueL, C.dec_enc, pOuts, nodeWord]
  | .node ν cs, ts, hw, hl => by
    simp only [physOf, PTree.map, pvalue, C.dec_enc, pOuts, List.map_map]
    exact word_physOfL s (R.dOutputs ν) cs ts hw.1 hw.2 hl
/-- The word of physical trees is the physical letters of their filled slots. -/
theorem word_physOfL (s : Bool) : ∀ (tts : List (Option (Option (Fin R.letters))))
    (cs : List (DTree (DNode R))) (ts : List (Option (Fin R.letters))),
    tts.length = cs.length → DTree.WFL (R.distAlphabet laws) cs → DTree.leavesL cs = ts.length →
    nodeWord (R.physAlphabet laws C M f)
      (tts.map (Sum.map id C.encE ∘ fun t => Sum.inr (PEdge.aug t)))
      (pvalueL (R.physAlphabet laws C M f) (PTree.mapL C.enc (R.physOfL s cs ts))) =
      (ts.filterMap id).map R.physLetter
  | [], [], ts, _, _, hl => by
    have : ts = [] := List.length_eq_zero_iff.mp (by simpa [DTree.leavesL] using hl.symm)
    subst this
    simp [physOfL, PTree.mapL, pvalueL, nodeWord]
  | t :: tts, c :: cs, ts, hl, hw, hlv => by
    have hc : c.leaves ≤ ts.length := by simp [DTree.leavesL] at hlv; omega
    simp only [List.map_cons, Function.comp_apply, Sum.map_inr, physOfL, PTree.mapL, pvalueL,
      nodeWord]
    rw [word_physOf s c (ts.take c.leaves) hw.1 (by simp; omega),
      word_physOfL s tts cs (ts.drop c.leaves) (by simpa using hl) hw.2
        (by simp [DTree.leavesL] at hlv; simp; omega)]
    rw [← List.map_append, ← List.filterMap_append, List.take_append_drop]
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _ => by simp at hl
end


/-- The leaf types of a list split into those of the first tree and the rest. -/
theorem split_leafTypesL (t : Option (Option (Fin R.letters)))
    (tts : List (Option (Option (Fin R.letters)))) (c : DTree (DNode R)) (cs : List (DTree (DNode R)))
    (ts : List (Option (Fin R.letters))) (hw : DTree.WF (R.distAlphabet laws) c)
    (h : DTree.leafTypesL (R.distAlphabet laws) (t :: tts) (c :: cs) = ts.map some) :
    DTree.leafTypes (R.distAlphabet laws) t c = (ts.take c.leaves).map some ∧
      DTree.leafTypesL (R.distAlphabet laws) tts cs = (ts.drop c.leaves).map some ∧
      (ts.take c.leaves).length = c.leaves := by
  have hlc := DTree.length_leafTypes (R.distAlphabet laws) t c hw
  have h' : DTree.leafTypes (R.distAlphabet laws) t c ++ DTree.leafTypesL (R.distAlphabet laws) tts cs =
      ts.map some := h
  have e1 : DTree.leafTypes (R.distAlphabet laws) t c = (ts.take c.leaves).map some := by
    rw [List.map_take, ← h', ← hlc, List.take_left' rfl]
  refine ⟨e1, ?_, ?_⟩
  · rw [List.map_drop, ← h', ← hlc, List.drop_left' rfl]
  · rw [← List.length_map (f := (some : Option (Fin R.letters) → _)), ← e1, hlc]

/-- The word of a physical tree has one entry per letter. -/
theorem length_word_physOf (s : Bool) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters)))
    (hT : DTree.WF (R.distAlphabet laws) T) (hl : T.leaves = ts.length) :
    (pvalue (R.physAlphabet laws C M f) (PTree.map C.enc (R.physOf s T ts))).2.1.length =
      R.nLetters ts := by
  rw [R.word_physOf laws C M f s T ts hT hl, List.length_map]
  rfl

mutual
/-- **The coordinates of a physical tree** are the values of the distributed tree with the lines
of `R` at the two ends of its interval, read through the ring map of its side. -/
theorem coords_physOf (hr : 0 < R.rdim) (s : Bool) : ∀ (T : DTree (DNode R))
    (t : Option (Option (Fin R.letters))) (ts : List (Option (Fin R.letters))) (i : ℕ) (xs : List ℕ),
    DTree.WF (R.distAlphabet laws) T → DTree.Typed (R.distAlphabet laws) t T →
    DTree.leafTypes (R.distAlphabet laws) t T = ts.map some → xs.length = R.nLetters ts →
    (pvalue (R.physAlphabet laws C M f) (PTree.map C.enc (R.physOf s T ts))).2.2 i xs =
      f s (R.semA laws T ts (jOf (R.dEdgeDim t) i) (R.lOf (R.dEdgeDim t) i) (R.rOf (R.dEdgeDim t) i)
        xs)
  | .leaf, t, ts, i, xs, _, _, htys, hx => by
    obtain ⟨o, rfl, rfl⟩ := R.ts_of_leafTypes_leaf laws htys
    cases o with
    | none =>
      have hxs : xs = [] := by simpa [nLetters] using hx
      subst hxs
      simp [physOf, PTree.map, PTree.mapL, pvalue, pvalueL, C.dec_enc, pOuts, nodeCoordinates,
        pCoeff, semA, dEdgeDim]
    | some a =>
      match xs, hx with
      | [y], _ =>
        simp [physOf, PTree.map, PTree.mapL, pvalue, pvalueL, C.dec_enc, pOuts, nodeCoordinates,
          pCoeff, semA, dEdgeDim]
  | .node ν cs, t, ts, i, xs, hw, hty, htys, hx => by
    obtain ⟨hin, htyL⟩ := hty
    subst hin
    simp only [physOf, PTree.map, pvalue, C.dec_enc, pOuts, List.map_map]
    rw [coords_physOfL hr s ν i [] [] (R.dOutputs ν) cs ts xs (by simp) rfl hw.1 hw.2 htyL htys hx
      (by simpa [lineAfter] using R.lOf_lt hr _ i)]
    simp [linkPre, lineAfter, zipCodes, semA]
/-- The coordinates of physical trees are the coordinates of the trees with augmented edges. -/
theorem coords_physOfL (hr : 0 < R.rdim) (s : Bool) (ν : DNode R) (i : ℕ) :
    ∀ (outsPre : List (Option (Option (Fin R.letters)))) (preJ : List ℕ)
    (outsRest : List (Option (Option (Fin R.letters)))) (cs : List (DTree (DNode R)))
    (ts : List (Option (Fin R.letters))) (xs : List ℕ),
    outsPre ++ outsRest = R.dOutputs ν → preJ.length = outsPre.length → outsRest.length = cs.length →
    DTree.WFL (R.distAlphabet laws) cs → DTree.TypedL (R.distAlphabet laws) outsRest cs →
    DTree.leafTypesL (R.distAlphabet laws) outsRest cs = ts.map some → xs.length = R.nLetters ts →
    R.lineAfter (R.lOf (R.dEdgeDim (R.dInput ν)) i) outsPre preJ < R.rdim →
    nodeCoordinates (R.physAlphabet laws C M f) (C.enc (.inner s ν)) i preJ
        (outsRest.map (Sum.map id C.encE ∘ fun t => Sum.inr (PEdge.aug t)))
        (pvalueL (R.physAlphabet laws C M f) (PTree.mapL C.enc (R.physOfL s cs ts))) xs =
      R.linkPre (R.lOf (R.dEdgeDim (R.dInput ν)) i) outsPre preJ *
        f s (R.semAL laws ν (jOf (R.dEdgeDim (R.dInput ν)) i) (R.zipCodes outsPre preJ)
          (R.lineAfter (R.lOf (R.dEdgeDim (R.dInput ν)) i) outsPre preJ)
          (R.rOf (R.dEdgeDim (R.dInput ν)) i) outsRest cs ts xs)
  | outsPre, preJ, [], [], ts, xs, hout, hpre, _, _, _, htys, hx, _ => by
    have hts : ts = [] := by simpa [DTree.leafTypesL] using htys.symm
    subst hts
    have hxs : xs = [] := by simpa [nLetters] using hx
    subst hxs
    simp only [List.append_nil] at hout
    subst hout
    simp only [List.map_nil, physOfL, PTree.mapL, pvalueL, nodeCoordinates, C.dec_enc, pCoeff, semAL]
    rw [R.link_eq _ _ _ _ hpre]
    split_ifs
    · rw [mul_one, mul_comm]
    · rw [mul_zero, mul_zero, map_zero, mul_zero]
  | outsPre, preJ, t :: rest, c :: cs, ts, xs, hout, hpre, hl, hw, hty, htys, hx, hlam => by
    obtain ⟨h1, h2, hlen1⟩ := R.split_leafTypesL laws t rest c cs ts hw.1 htys
    have hn : R.nLetters ts = R.nLetters (ts.take c.leaves) + R.nLetters (ts.drop c.leaves) := by
      rw [← R.nLetters_append, List.take_append_drop]
    have hwl := R.length_word_physOf laws C M f s c (ts.take c.leaves) hw.1 hlen1.symm
    simp only [List.map_cons, Function.comp_apply, Sum.map_inr, physOfL, PTree.mapL, pvalueL,
      nodeCoordinates]
    rw [hwl]
    rw [Fin.sum_univ_eq_sum_range (fun J => (pvalue (R.physAlphabet laws C M f)
      (PTree.map C.enc (R.physOf s c (ts.take c.leaves)))).2.2 J (xs.take (R.nLetters (ts.take c.leaves))) *
        nodeCoordinates (R.physAlphabet laws C M f) (C.enc (.inner s ν)) i (preJ ++ [J])
          (rest.map (Sum.map id C.encE ∘ fun t => Sum.inr (PEdge.aug t)))
          (pvalueL (R.physAlphabet laws C M f) (PTree.mapL C.enc (R.physOfL s cs (ts.drop c.leaves))))
          (xs.drop (R.nLetters (ts.take c.leaves)))), C.decE_encE]
    change ∑ J ∈ Finset.range (R.dEdgeDim t * (R.rdim * R.rdim)), _ = _
    rw [Finset.sum_congr rfl fun J hJ => by
      rw [coords_physOf hr s c t (ts.take c.leaves) J _ hw.1 hty.1 h1 (by rw [List.length_take]; omega),
        coords_physOfL hr s ν i (outsPre ++ [t]) (preJ ++ [J]) rest cs (ts.drop c.leaves) _
          (by simp [hout]) (by simp [hpre]) (by simpa using hl) hw.2 hty.2 h2
          (by rw [List.length_drop]; omega)
          (by rw [R.lineAfter_snoc _ _ _ _ _ hpre]; exact R.rOf_lt (Finset.mem_range.mp hJ)),
        R.linkPre_snoc _ _ _ _ _ hpre, R.lineAfter_snoc _ _ _ _ _ hpre, R.zipCodes_snoc _ _ _ _ hpre]]
    rw [R.sum_range_augJ]
    conv_rhs => rw [semAL, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < R.dEdgeDim t := Finset.mem_range.mp hj
    rw [Finset.sum_eq_single (R.lineAfter (R.lOf (R.dEdgeDim (R.dInput ν)) i) outsPre preJ)]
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
theorem pwt_physOf (s : Bool) : ∀ (T : DTree (DNode R)) (t : Option (Option (Fin R.letters)))
    (ts : List (Option (Fin R.letters))), DTree.WF (R.distAlphabet laws) T →
    DTree.Typed (R.distAlphabet laws) t T → DTree.leafTypes (R.distAlphabet laws) t T = ts.map some →
    PWT (R.physAlphabet laws C M f) (PTree.map C.enc (R.physOf s T ts)) ∧
      ((pvalue (R.physAlphabet laws C M f) (PTree.map C.enc (R.physOf s T ts))).1 = C.encE (.aug t))
  | .leaf, t, ts, _, _, htys => by
    obtain ⟨o, rfl, rfl⟩ := R.ts_of_leafTypes_leaf laws htys
    cases o with
    | none =>
      refine ⟨⟨?_, ?_, trivial⟩, ?_⟩ <;>
        simp [physOf, PTree.map, PTree.mapL, pvalue, pvalueL, childCount, C.dec_enc, pOuts, pIn]
    | some a =>
      refine ⟨⟨?_, ?_, trivial⟩, ?_⟩ <;>
        simp [physOf, PTree.map, PTree.mapL, pvalue, pvalueL, childCount, C.dec_enc, pOuts, pIn]
  | .node ν cs, t, ts, hw, hty, htys => by
    obtain ⟨hin, htyL⟩ := hty
    subst hin
    obtain ⟨h1, h2, h3⟩ := pwtL_physOfL s (R.dOutputs ν) cs ts hw.1 hw.2 htyL htys
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [childCount, C.dec_enc, pOuts, List.map_map]
      rw [h1]
      simp [List.filter_map, Function.comp_def, hw.1]
    · simp only [C.dec_enc, pOuts, List.map_map]
      rw [h2]
      simp [List.filterMap_map, Function.comp_def]
    · exact h3
    · simp [physOf, PTree.map, pvalue, C.dec_enc, pIn]
/-- Physical trees of well-formed trees are well-typed. -/
theorem pwtL_physOfL (s : Bool) : ∀ (tts : List (Option (Option (Fin R.letters))))
    (cs : List (DTree (DNode R))) (ts : List (Option (Fin R.letters))), tts.length = cs.length →
    DTree.WFL (R.distAlphabet laws) cs → DTree.TypedL (R.distAlphabet laws) tts cs →
    DTree.leafTypesL (R.distAlphabet laws) tts cs = ts.map some →
    ((pvalueL (R.physAlphabet laws C M f) (PTree.mapL C.enc (R.physOfL s cs ts))).length = cs.length) ∧
      ((pvalueL (R.physAlphabet laws C M f) (PTree.mapL C.enc (R.physOfL s cs ts))).map Prod.fst =
        tts.map fun t => C.encE (.aug t)) ∧
      PWTL (R.physAlphabet laws C M f) (PTree.mapL C.enc (R.physOfL s cs ts))
  | [], [], ts, _, _, _, _ => ⟨rfl, rfl, trivial⟩
  | t :: tts, c :: cs, ts, hl, hw, hty, htys => by
    obtain ⟨e1, e2, _⟩ := R.split_leafTypesL laws t tts c cs ts hw.1 htys
    obtain ⟨p1, p2⟩ := pwt_physOf s c t (ts.take c.leaves) hw.1 hty.1 e1
    obtain ⟨q1, q2, q3⟩ := pwtL_physOfL s tts cs (ts.drop c.leaves) (by simpa using hl) hw.2 hty.2 e2
    simp only [physOfL, PTree.mapL, pvalueL, List.length_cons, List.map_cons, q1, q2, p2]
    exact ⟨by simp, by simp, p1, q3⟩
  | [], _ :: _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _, _ => by simp at hl
end


open SymPlGH.Evaluation.Odd.Phase (PWT PWTL childCount) in
/-- **The physical tree with its root**: well typed, with the root edge, the leaf word of the line
of `R` followed by the letters of the positions, and coordinates `u(τ; r, xs)` the value of the
distributed tree between the output line `r` and the input line `τ`. -/
theorem physRootOf_spec (hr : 0 < R.rdim) (s : Bool) (T : DTree (DNode R))
    (ts : List (Option (Fin R.letters))) (hT : DTree.WF (R.distAlphabet laws) T)
    (hty : DTree.Typed (R.distAlphabet laws) none T)
    (htys : DTree.leafTypes (R.distAlphabet laws) none T = ts.map some) :
    PWT (R.physAlphabet laws C M f) (PTree.map C.enc (R.physRootOf s T ts)) ∧
      (pvalue (R.physAlphabet laws C M f) (PTree.map C.enc (R.physRootOf s T ts))).1 = C.encE .root ∧
      (pvalue (R.physAlphabet laws C M f) (PTree.map C.enc (R.physRootOf s T ts))).2.1 =
        R.physRoot :: (ts.filterMap id).map R.physLetter ∧
      ∀ (r τ : ℕ) (xs : List ℕ), r < R.rdim → τ < R.rdim → xs.length = R.nLetters ts →
        (pvalue (R.physAlphabet laws C M f) (PTree.map C.enc (R.physRootOf s T ts))).2.2 τ (r :: xs) =
          f s (R.semA laws T ts 0 r τ xs) := by
  have hlv : T.leaves = ts.length := by
    rw [← DTree.length_leafTypes (R.distAlphabet laws) none T hT, htys, List.length_map]
  obtain ⟨p1, p2⟩ := R.pwt_physOf laws C M f s T none ts hT hty htys
  have hw := R.word_physOf laws C M f s T ts hT hlv
  refine ⟨⟨?_, ?_, p1, trivial⟩, ?_, ?_, fun r τ xs hr' hτ hx => ?_⟩
  · simp [PTree.mapL, pvalueL, childCount, C.dec_enc, pOuts]
    rfl
  · simp [PTree.mapL, pvalueL, C.dec_enc, pOuts, p2]
    rfl
  · simp [physRootOf, PTree.map, pvalue, C.dec_enc, pIn]
  · simp [physRootOf, PTree.map, PTree.mapL, pvalue, pvalueL, C.dec_enc, pOuts, nodeWord, hw]
  · have hwl := R.length_word_physOf laws C M f s T ts hT hlv
    simp only [physRootOf, PTree.map, PTree.mapL, pvalue, pvalueL, C.dec_enc, pOuts, List.map_cons,
      List.map_nil, Sum.map_inl, Sum.map_inr, id, nodeCoordinates, List.headD_cons, List.tail_cons,
      List.nil_append]
    rw [hwl, ← hx, List.take_length]
    rw [Fin.sum_univ_eq_sum_range (fun J => (pvalue (R.physAlphabet laws C M f)
      (PTree.map C.enc (R.physOf s T ts))).2.2 J xs * R.pCoeff laws f (.root s) τ ([r] ++ [J])),
      C.decE_encE]
    change ∑ J ∈ Finset.range (R.dEdgeDim none * (R.rdim * R.rdim)), _ = _
    have hJ : r + R.rdim * τ < R.dEdgeDim none * (R.rdim * R.rdim) := by
      simp only [dEdgeDim, one_mul]
      nlinarith
    rw [Finset.sum_eq_single (r + R.rdim * τ)]
    · simp only [List.singleton_append, pCoeff, ite_true, mul_one]
      rw [R.coords_physOf laws C M f hr s T none ts _ xs hT hty htys hx]
      congr 1
      have e : r + R.rdim * τ = R.augJ (R.dEdgeDim none) 0 r τ := by simp [augJ, dEdgeDim]
      rw [e, R.jOf_augJ (by simp [dEdgeDim]), R.lOf_augJ (by simp [dEdgeDim]) hr',
        R.rOf_augJ (by simp [dEdgeDim]) hr']
    · intro J _ hne
      simp [pCoeff, hne]
    · intro h
      exact absurd (Finset.mem_range.mpr hJ) h

end Eval

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

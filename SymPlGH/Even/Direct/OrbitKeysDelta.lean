module

public import SymPlGH.Even.Direct.OrbitKeysState

/-!
# The nodes of an owner after given numbers of nodes and copies

See Lemma 14.34.

The nodes an owner writes depend on the nodes before them only through their number, and on the intervals of copies
before them only through the number of copies (`ownerNodes_delta`): the same nodes are written after `n` nodes and `R`
copies by the delta form (`ownerNodesD`). Their number and the new intervals of copies do not depend on `n`, `R` or the
start of the port places (`ownerNodesD_shape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns

/-! ## Pairs written after `n` nodes -/

/-- **Two nodes pushed after `n` nodes** and the new nodes `d`, with their pair. -/
def push2D (n : ℕ) (d : List KNode) (a b : KNode) : List KNode × (ℕ × ℕ) :=
  (d ++ [a, b], (n + d.length, n + d.length + 1))

/-- Pushing a node pair on an extended node list is pushing it on the extension, offset by the old
length. -/
theorem push2_D (ns d : List KNode) (a b : KNode) :
    push2 (ns ++ d) a b = (ns ++ (push2D ns.length d a b).1, (push2D ns.length d a b).2) := by
  simp [push2, push2D]

/-- The pair of concatenation nodes of two pairs, written on an extension at offset `n`. -/
def pairCatD (n : ℕ) (d : List KNode) (x y : ℕ × ℕ) : List KNode × (ℕ × ℕ) :=
  push2D n d (.cat x.1 y.1) (.cat x.2 y.2)

/-- The pair of sub nodes of a pair, written on an extension at offset `n`. -/
def pairSubD (n : ℕ) (d : List KNode) (x : ℕ × ℕ) (k l : ℕ) : List KNode × (ℕ × ℕ) :=
  push2D n d (.sub x.1 k l) (.sub x.2 k l)

/-- The pair of dual nodes of a pair, with the two components exchanged, written on an extension at
offset `n`. -/
def pairRevD (n : ℕ) (d : List KNode) (x : ℕ × ℕ) : List KNode × (ℕ × ℕ) := push2D n d (.dual x.2) (.dual x.1)

/-- The pair of empty nodes, written on an extension at offset `n`. -/
def pairEmptyD (n : ℕ) (d : List KNode) : List KNode × (ℕ × ℕ) := push2D n d .empty .empty

/-- The concatenation pair on an extended node list is the offset form on the extension. -/
theorem pairCat_D (ns d : List KNode) (x y : ℕ × ℕ) :
    pairCat (ns ++ d) x y = (ns ++ (pairCatD ns.length d x y).1, (pairCatD ns.length d x y).2) :=
  push2_D ns d _ _

/-- The sub pair on an extended node list is the offset form on the extension. -/
theorem pairSub_D (ns d : List KNode) (x : ℕ × ℕ) (k l : ℕ) :
    pairSub (ns ++ d) x k l = (ns ++ (pairSubD ns.length d x k l).1, (pairSubD ns.length d x k l).2) :=
  push2_D ns d _ _

/-- The dual pair on an extended node list is the offset form on the extension. -/
theorem pairRev_D (ns d : List KNode) (x : ℕ × ℕ) :
    pairRev (ns ++ d) x = (ns ++ (pairRevD ns.length d x).1, (pairRevD ns.length d x).2) :=
  push2_D ns d _ _

/-- The empty pair on an extended node list is the offset form on the extension. -/
theorem pairEmpty_D (ns d : List KNode) :
    pairEmpty (ns ++ d) = (ns ++ (pairEmptyD ns.length d).1, (pairEmptyD ns.length d).2) :=
  push2_D ns d _ _

/-- One binary digit of the repetition, after `n` nodes. -/
def repBitD (n : ℕ) (x : ℕ × ℕ) (st : List KNode × (ℕ × ℕ)) (b : Bool) : List KNode × (ℕ × ℕ) :=
  if b then pairCatD n (pairCatD n st.1 st.2 st.2).1 (pairCatD n st.1 st.2 st.2).2 x else pairCatD n st.1 st.2 st.2

/-- A pair repeated `k` times, after `n` nodes. -/
def pairRepD (n : ℕ) (d : List KNode) (x : ℕ × ℕ) (k : ℕ) : List KNode × (ℕ × ℕ) :=
  k.bits.reverse.foldl (repBitD n x) (pairEmptyD n d)

/-- The repetition bit on an extended node list is the offset form on the extension. -/
theorem repBit_D (ns : List KNode) (x : ℕ × ℕ) (d : List KNode) (q : ℕ × ℕ) (b : Bool) :
    repBit x (ns ++ d, q) b = (ns ++ (repBitD ns.length x (d, q) b).1, (repBitD ns.length x (d, q) b).2) := by
  unfold repBit repBitD
  cases b
  · exact pairCat_D ns d q q
  · simp only [↓reduceIte]
    rw [pairCat_D ns d q q, pairCat_D]

/-- Folding the repetition bit on an extended node list is the offset fold on the extension. -/
theorem foldl_repBit_D (ns : List KNode) (x : ℕ × ℕ) : ∀ (bs : List Bool) (d : List KNode) (q : ℕ × ℕ),
    bs.foldl (repBit x) (ns ++ d, q) =
      (ns ++ (bs.foldl (repBitD ns.length x) (d, q)).1, (bs.foldl (repBitD ns.length x) (d, q)).2)
  | [], d, q => rfl
  | b :: bs, d, q => by
      rw [List.foldl_cons, List.foldl_cons, repBit_D]
      exact foldl_repBit_D ns x bs _ _

/-- The repetition pair on an extended node list is the offset form on the extension. -/
theorem pairRep_D (ns d : List KNode) (x : ℕ × ℕ) (k : ℕ) :
    pairRep (ns ++ d) x k = (ns ++ (pairRepD ns.length d x k).1, (pairRepD ns.length d x k).2) := by
  unfold pairRep pairRepD
  rw [pairEmpty_D]
  exact foldl_repBit_D ns x _ _ _

/-! ## The records written after `n` nodes and `R` copies -/

/-- The keys of the coordinates `P₀ ≤ μ < P₀ + h`, after `n` nodes and `R` copies. -/
def isoLowerD (n R pb L : ℕ) (blocks : List (ℕ × ℕ × ℕ)) (d : List KNode) (rl : List (ℕ × ℕ × ℕ)) (P₀ h : ℕ) :
    (List KNode × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ) :=
  let np := min h (L - P₀)
  let ivs := repIvs blocks (P₀ + np - L) (P₀ + h - L)
  let a := pairSubD n d (0, 1) (pb + P₀) np
  let b := pairSubD n a.1 (2, 3) (R + repLen rl) (repLen ivs)
  let c := pairCatD n b.1 a.2 b.2
  ((c.1, rl ++ ivs), c.2)

/-- The isolated lower part on an extended state is the offset form on the extension. -/
theorem isoLower_D (pb L : ℕ) (blocks : List (ℕ × ℕ × ℕ)) (ns d : List KNode) (reps rl : List (ℕ × ℕ × ℕ))
    (P₀ h : ℕ) :
    isoLower pb L blocks (ns ++ d) (reps ++ rl) P₀ h =
      ((ns ++ (isoLowerD ns.length (repLen reps) pb L blocks d rl P₀ h).1.1,
        reps ++ (isoLowerD ns.length (repLen reps) pb L blocks d rl P₀ h).1.2),
        (isoLowerD ns.length (repLen reps) pb L blocks d rl P₀ h).2) := by
  simp only [isoLower, isoLowerD, pairSub_D, pairCat_D, repLen_append, List.append_assoc]

/-- The keys of an isolated interval, after `n` nodes and `R` copies. -/
def isoPartD (n R pb L : ℕ) (blocks : List (ℕ × ℕ × ℕ)) (bits : ℕ → Bool) (d : List KNode)
    (rl : List (ℕ × ℕ × ℕ)) (P₀ w : ℕ) (ρ : Bool) (f : ℕ) : (List KNode × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ) :=
  let lo := isoLowerD n R pb L blocks d rl P₀ (if ρ then (w + 1) / 2 else w)
  if ρ then
    let s := pairSubD n lo.1.1 lo.2 0 (w / 2)
    let rv := pairRevD n s.1 (pairFlip (bits f) s.2)
    let c := pairCatD n rv.1 lo.2 rv.2
    ((c.1, lo.1.2), c.2)
  else lo

/-- The isolated part on an extended state is the offset form on the extension. -/
theorem isoPart_D (pb L : ℕ) (blocks : List (ℕ × ℕ × ℕ)) (bits : ℕ → Bool) (ns d : List KNode)
    (reps rl : List (ℕ × ℕ × ℕ)) (P₀ w : ℕ) (ρ : Bool) (f : ℕ) :
    isoPart pb L blocks bits (ns ++ d) (reps ++ rl) P₀ w ρ f =
      ((ns ++ (isoPartD ns.length (repLen reps) pb L blocks bits d rl P₀ w ρ f).1.1,
        reps ++ (isoPartD ns.length (repLen reps) pb L blocks bits d rl P₀ w ρ f).1.2),
        (isoPartD ns.length (repLen reps) pb L blocks bits d rl P₀ w ρ f).2) := by
  unfold isoPart isoPartD
  rw [isoLower_D]
  cases ρ
  · rfl
  · simp only [↓reduceIte, pairSub_D, pairRev_D, pairCat_D]

/-- A slice of a pair, after `n` nodes. -/
def slicePairD (n : ℕ) (d : List KNode) (root : ℕ × ℕ) (s l : ℕ) (ρ : Bool) : List KNode × (ℕ × ℕ) :=
  if ρ then pairRevD n (pairSubD n d root s l).1 (pairSubD n d root s l).2 else pairSubD n d root s l

/-- The slice pair on an extended node list is the offset form on the extension. -/
theorem slicePair_D (ns d : List KNode) (root : ℕ × ℕ) (s l : ℕ) (ρ : Bool) :
    slicePair (ns ++ d) root s l ρ = (ns ++ (slicePairD ns.length d root s l ρ).1,
      (slicePairD ns.length d root s l ρ).2) := by
  unfold slicePair slicePairD
  cases ρ
  · exact pairSub_D ns d root s l
  · simp only [↓reduceIte, pairSub_D, pairRev_D]

/-- One slice of a batch of a source winner, after `n` nodes. -/
def sliceStepD (n : ℕ) (bits : ℕ → Bool) (root : ℕ × ℕ) (acc : List KNode × (ℕ × ℕ)) (x : ℕ × ℕ × Bool × ℕ) :
    List KNode × (ℕ × ℕ) :=
  pairCatD n (slicePairD n acc.1 root x.1 x.2.1 x.2.2.1).1 acc.2
    (pairFlip (bits x.2.2.2) (slicePairD n acc.1 root x.1 x.2.1 x.2.2.1).2)

/-- Folding the slice step on an extended node list is the offset fold on the extension. -/
theorem foldl_sliceStep_D (bits : ℕ → Bool) (root : ℕ × ℕ) (ns : List KNode) :
    ∀ (sl : List (ℕ × ℕ × Bool × ℕ)) (d : List KNode) (q : ℕ × ℕ),
      sl.foldl (sliceStep bits root) (ns ++ d, q) = (ns ++ (sl.foldl (sliceStepD ns.length bits root) (d, q)).1,
        (sl.foldl (sliceStepD ns.length bits root) (d, q)).2)
  | [], d, q => rfl
  | x :: sl, d, q => by
      rw [List.foldl_cons, List.foldl_cons]
      have e : sliceStep bits root (ns ++ d, q) x = (ns ++ (sliceStepD ns.length bits root (d, q) x).1,
          (sliceStepD ns.length bits root (d, q) x).2) := by
        unfold sliceStep sliceStepD
        simp only [slicePair_D, pairCat_D]
      rw [e]
      exact foldl_sliceStep_D bits root ns sl _ _

/-- A block repeated `k` times, alternating for an odd code, after `n` nodes. -/
def altRepD (n : ℕ) (d : List KNode) (Z : ℕ × ℕ) (k : ℕ) (b lead : Bool) : List KNode × (ℕ × ℕ) :=
  if b then
    let y := pairCatD n d (pairFlip true Z) Z
    let r := pairRepD n y.1 y.2 (k / 2)
    if k % 2 = 1 then (if lead then pairCatD n r.1 Z r.2 else pairCatD n r.1 r.2 (pairFlip true Z)) else r
  else pairRepD n d Z k

/-- The alternating repetition on an extended node list is the offset form on the extension. -/
theorem altRep_D (ns d : List KNode) (Z : ℕ × ℕ) (k : ℕ) (b lead : Bool) :
    altRep (ns ++ d) Z k b lead = (ns ++ (altRepD ns.length d Z k b lead).1, (altRepD ns.length d Z k b lead).2) := by
  unfold altRep altRepD
  cases b
  · exact pairRep_D ns d Z k
  · simp only [↓reduceIte]
    rw [pairCat_D, pairRep_D]
    split_ifs
    · rw [pairCat_D]
    · rw [pairCat_D]
    · rfl

/-- **One record of the reconstruction of the keys, after `n` nodes and `R` copies.** -/
def recStepD (n R pb L : ℕ) (blocks : List (ℕ × ℕ × ℕ)) (bits : ℕ → Bool) (st : KSt) : CRecord ℕ → KSt
  | .iso w ρ f =>
      let pt := isoPartD n R pb L blocks bits st.1 st.2.1 st.2.2.1 w ρ f
      let rt := pairCatD n pt.1.1 st.2.2.2 pt.2
      (rt.1, pt.1.2, st.2.2.1 + w, rt.2)
  | .move l s ρ f =>
      let rv := slicePairD n st.1 st.2.2.2 s l ρ
      let rt := pairCatD n rv.1 st.2.2.2 (pairFlip (bits f) rv.2)
      (rt.1, st.2.1, st.2.2.1 + min l (st.2.2.1 - s), rt.2)
  | .batch k t sl img =>
      if img then
        let tot := (sl.map fun x => x.2.1).sum
        let sb := pairSubD n st.1 st.2.2.2 (st.2.2.1 - tot) tot
        let pt := altRepD n sb.1 sb.2 k (bits t) false
        let rt := pairCatD n pt.1 st.2.2.2 pt.2
        (rt.1, st.2.1, st.2.2.1 + k * min tot st.2.2.1, rt.2)
      else
        let z := sl.foldl (sliceStepD n bits st.2.2.2) (pairEmptyD n st.1)
        let pt := altRepD n z.1 z.2 k (bits t) true
        let rt := pairCatD n pt.1 st.2.2.2 pt.2
        (rt.1, st.2.1, st.2.2.1 + k * (sl.map fun x => min x.2.1 (st.2.2.1 - x.1)).sum, rt.2)

/-- The record step on an extended state is the offset form on the extension. -/
theorem recStep_D (pb L : ℕ) (blocks : List (ℕ × ℕ × ℕ)) (bits : ℕ → Bool) (ns : List KNode)
    (reps : List (ℕ × ℕ × ℕ)) (st : KSt) (r : CRecord ℕ) :
    recStep pb L blocks bits (ns ++ st.1, reps ++ st.2.1, st.2.2.1, st.2.2.2) r =
      (ns ++ (recStepD ns.length (repLen reps) pb L blocks bits st r).1,
        reps ++ (recStepD ns.length (repLen reps) pb L blocks bits st r).2.1,
        (recStepD ns.length (repLen reps) pb L blocks bits st r).2.2.1,
        (recStepD ns.length (repLen reps) pb L blocks bits st r).2.2.2) := by
  obtain ⟨d, rl, len, q⟩ := st
  cases r with
  | iso w ρ f =>
      simp only [recStep, recStepD, isoPart_D, pairCat_D]
  | move l s ρ f =>
      simp only [recStep, recStepD, slicePair_D, pairCat_D]
  | batch k t sl img =>
      cases img
      · simp only [recStep, recStepD, Bool.false_eq_true, ↓reduceIte]
        rw [show pairEmpty (ns ++ d) = (ns ++ (pairEmptyD ns.length d).1, (pairEmptyD ns.length d).2) from
          pairEmpty_D ns d, foldl_sliceStep_D, altRep_D, pairCat_D]
      · simp only [recStep, recStepD, ↓reduceIte, pairSub_D, altRep_D, pairCat_D]

/-- Folding the record step on an extended state is the offset fold on the extension. -/
theorem foldl_recStep_D (pb L : ℕ) (blocks : List (ℕ × ℕ × ℕ)) (bits : ℕ → Bool) (ns : List KNode)
    (reps : List (ℕ × ℕ × ℕ)) : ∀ (rs : List (CRecord ℕ)) (st : KSt),
      rs.foldl (recStep pb L blocks bits) (ns ++ st.1, reps ++ st.2.1, st.2.2.1, st.2.2.2) =
        (ns ++ (rs.foldl (recStepD ns.length (repLen reps) pb L blocks bits) st).1,
          reps ++ (rs.foldl (recStepD ns.length (repLen reps) pb L blocks bits) st).2.1,
          (rs.foldl (recStepD ns.length (repLen reps) pb L blocks bits) st).2.2.1,
          (rs.foldl (recStepD ns.length (repLen reps) pb L blocks bits) st).2.2.2)
  | [], st => rfl
  | r :: rs, st => by
      rw [List.foldl_cons, List.foldl_cons, recStep_D]
      exact foldl_recStep_D pb L blocks bits ns reps rs _

/-- One root after `n` nodes. -/
def rootStepD (n L root : ℕ) (acc : List KNode × List (ℕ × ℕ)) (b : ℕ × ℕ × ℕ) : List KNode × List (ℕ × ℕ) :=
  (acc.1 ++ [KNode.sub root (L + b.2.1) b.2.2], acc.2 ++ [(b.1, n + acc.1.length)])

/-- Folding the root step on an extended node list is the offset fold on the extension. -/
theorem foldl_rootStep_D (L root : ℕ) (ns : List KNode) : ∀ (bl : List (ℕ × ℕ × ℕ)) (d : List KNode)
    (rs : List (ℕ × ℕ)), bl.foldl (rootStep L root) (ns ++ d, rs) =
      (ns ++ (bl.foldl (rootStepD ns.length L root) (d, rs)).1, (bl.foldl (rootStepD ns.length L root) (d, rs)).2)
  | [], d, rs => rfl
  | b :: bl, d, rs => by
      rw [List.foldl_cons, List.foldl_cons]
      have e : rootStep L root (ns ++ d, rs) b = (ns ++ (rootStepD ns.length L root (d, rs) b).1,
          (rootStepD ns.length L root (d, rs) b).2) := by
        simp [rootStep, rootStepD, List.append_assoc]
      rw [e]
      exact foldl_rootStep_D L root ns bl _ _

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **The nodes of the keys of an owner after `n` nodes and `R` copies**: the new nodes, the new intervals of copies
and the roots of its words. -/
def ownerNodesD (n R : ℕ) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (TP : TablePieces listOne tsrc)
    (p : MacroState) (pb : ℕ) (r : SymPlGH.Record.Direct.Expr) : List KNode × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  let S := ownerSys listOne tsrc TP p.1.1 r
  let st := (runRecordsF S).1.foldl (recStepD n R pb (r.tgtPos p.1.1).length (blocksFrom p.1.1 0 r.addresses)
    (bitOf (runRecordsF S).2)) ((pairEmptyD n []).1, [], 0, (pairEmptyD n []).2)
  let rt := (blocksFrom p.1.1 0 r.addresses).foldl (rootStepD n (r.tgtPos p.1.1).length st.2.2.2.1) (st.1, [])
  (rt.1, st.2.1, rt.2)

/-- **The nodes an owner writes are the nodes of the delta form** after the number of nodes and copies before it. -/
theorem ownerNodes_delta (TP : TablePieces listOne tsrc) (p : MacroState) (pb : ℕ) (r : SymPlGH.Record.Direct.Expr)
    (ns : List KNode) (reps : List (ℕ × ℕ × ℕ)) :
    ownerNodes listOne tsrc TP p pb r ns reps =
      (ns ++ (ownerNodesD ns.length (repLen reps) listOne tsrc TP p pb r).1,
        reps ++ (ownerNodesD ns.length (repLen reps) listOne tsrc TP p pb r).2.1,
        (ownerNodesD ns.length (repLen reps) listOne tsrc TP p pb r).2.2) := by
  unfold ownerNodes ownerNodesD
  have h0 := pairEmpty_D ns []
  rw [List.append_nil] at h0
  simp only
  rw [h0]
  have h1 := foldl_recStep_D pb (r.tgtPos p.1.1).length
    (blocksFrom p.1.1 0 r.addresses) (bitOf (runRecordsF (ownerSys listOne tsrc TP p.1.1 r)).2) ns reps
    (runRecordsF (ownerSys listOne tsrc TP p.1.1 r)).1 ((pairEmptyD ns.length []).1, [], 0, (pairEmptyD ns.length []).2)
  simp only [List.append_nil] at h1
  rw [h1, foldl_rootStep_D]

/-! ## The shape of the delta form -/

/-- The offset push adds two nodes. -/
theorem push2D_len (n : ℕ) (d : List KNode) (a b : KNode) : (push2D n d a b).1.length = d.length + 2 := by
  simp [push2D]

/-- The offset repetition bit adds four nodes for a set bit and two otherwise. -/
theorem repBitD_len (n : ℕ) (x : ℕ × ℕ) (st : List KNode × (ℕ × ℕ)) (b : Bool) :
    (repBitD n x st b).1.length = st.1.length + if b then 4 else 2 := by
  unfold repBitD pairCatD
  cases b <;> simp [push2D_len]

/-- Folding the offset repetition bit adds the nodes of its bits. -/
theorem foldl_repBitD_len (n : ℕ) (x : ℕ × ℕ) : ∀ (bs : List Bool) (st : List KNode × (ℕ × ℕ)),
    (bs.foldl (repBitD n x) st).1.length = st.1.length + (bs.map fun b => if b then 4 else 2).sum
  | [], st => by simp
  | b :: bs, st => by
      rw [List.foldl_cons, foldl_repBitD_len n x bs, repBitD_len]
      simp only [List.map_cons, List.sum_cons]
      omega

/-- The offset repetition pair adds two nodes plus the nodes of the bits of `k`. -/
theorem pairRepD_len (n : ℕ) (d : List KNode) (x : ℕ × ℕ) (k : ℕ) :
    (pairRepD n d x k).1.length = d.length + 2 + (k.bits.reverse.map fun b => if b then 4 else 2).sum := by
  unfold pairRepD pairEmptyD
  rw [foldl_repBitD_len, push2D_len]

/-- The offset slice pair adds four nodes for a reversed slice and two otherwise. -/
theorem slicePairD_len (n : ℕ) (d : List KNode) (root : ℕ × ℕ) (s l : ℕ) (ρ : Bool) :
    (slicePairD n d root s l ρ).1.length = d.length + if ρ then 4 else 2 := by
  unfold slicePairD pairRevD pairSubD
  cases ρ <;> simp [push2D_len]

/-- Folding the offset slice step adds the nodes of its slices. -/
theorem foldl_sliceStepD_len (n : ℕ) (bits : ℕ → Bool) (root : ℕ × ℕ) : ∀ (sl : List (ℕ × ℕ × Bool × ℕ))
    (st : List KNode × (ℕ × ℕ)), (sl.foldl (sliceStepD n bits root) st).1.length =
      st.1.length + (sl.map fun x => (if x.2.2.1 then 4 else 2) + 2).sum
  | [], st => by simp
  | x :: sl, st => by
      rw [List.foldl_cons, foldl_sliceStepD_len n bits root sl]
      simp only [sliceStepD, pairCatD, push2D_len, slicePairD_len, List.map_cons, List.sum_cons]
      omega

/-- The number of nodes added by the offset alternating repetition, in closed form. -/
theorem altRepD_len (n : ℕ) (d : List KNode) (Z : ℕ × ℕ) (k : ℕ) (b lead : Bool) :
    (altRepD n d Z k b lead).1.length = d.length + if b then
      2 + (2 + ((k / 2).bits.reverse.map fun b => if b then 4 else 2).sum) + (if k % 2 = 1 then 2 else 0)
      else 2 + (k.bits.reverse.map fun b => if b then 4 else 2).sum := by
  unfold altRepD
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, pairRepD_len]
    omega
  · simp only [↓reduceIte]
    split_ifs <;> simp only [pairCatD, push2D_len, pairRepD_len] <;> omega

/-- The offset isolated lower part adds six nodes and its repetition intervals. -/
theorem isoLowerD_shape (n R pb L : ℕ) (blocks : List (ℕ × ℕ × ℕ)) (d : List KNode) (rl : List (ℕ × ℕ × ℕ))
    (P₀ h : ℕ) : (isoLowerD n R pb L blocks d rl P₀ h).1.1.length = d.length + 6 ∧
      (isoLowerD n R pb L blocks d rl P₀ h).1.2 = rl ++ repIvs blocks (P₀ + min h (L - P₀) - L) (P₀ + h - L) := by
  refine ⟨?_, rfl⟩
  simp only [isoLowerD, pairCatD, pairSubD, push2D_len]

/-- The offset isolated part adds six or twelve nodes and its repetition intervals. -/
theorem isoPartD_shape (n R pb L : ℕ) (blocks : List (ℕ × ℕ × ℕ)) (bits : ℕ → Bool) (d : List KNode)
    (rl : List (ℕ × ℕ × ℕ)) (P₀ w : ℕ) (ρ : Bool) (f : ℕ) :
    (isoPartD n R pb L blocks bits d rl P₀ w ρ f).1.1.length = d.length + (if ρ then 12 else 6) ∧
      (isoPartD n R pb L blocks bits d rl P₀ w ρ f).1.2 = rl ++ repIvs blocks
        (P₀ + min (if ρ then (w + 1) / 2 else w) (L - P₀) - L) (P₀ + (if ρ then (w + 1) / 2 else w) - L) := by
  obtain ⟨h1, h2⟩ := isoLowerD_shape n R pb L blocks d rl P₀ (if ρ then (w + 1) / 2 else w)
  unfold isoPartD
  cases ρ
  · simpa using ⟨h1, h2⟩
  · simp only [↓reduceIte, pairCatD, pairRevD, pairSubD, push2D_len] at h1 h2 ⊢
    exact ⟨by omega, h2⟩

/-- **The shape of one record**: the number of new nodes, the intervals of copies and the length of the word do not
depend on the numbers of nodes and copies before, the start of the port places, or the pairs. -/
theorem recStepD_shape (n₁ n₂ R₁ R₂ pb₁ pb₂ L : ℕ) (blocks : List (ℕ × ℕ × ℕ)) (bits : ℕ → Bool) {st₁ st₂ : KSt}
    (h1 : st₁.1.length = st₂.1.length) (h2 : st₁.2.1 = st₂.2.1) (h3 : st₁.2.2.1 = st₂.2.2.1) (r : CRecord ℕ) :
    (recStepD n₁ R₁ pb₁ L blocks bits st₁ r).1.length = (recStepD n₂ R₂ pb₂ L blocks bits st₂ r).1.length ∧
      (recStepD n₁ R₁ pb₁ L blocks bits st₁ r).2.1 = (recStepD n₂ R₂ pb₂ L blocks bits st₂ r).2.1 ∧
      (recStepD n₁ R₁ pb₁ L blocks bits st₁ r).2.2.1 = (recStepD n₂ R₂ pb₂ L blocks bits st₂ r).2.2.1 := by
  cases r with
  | iso w ρ f =>
      obtain ⟨a1, a2⟩ := isoPartD_shape n₁ R₁ pb₁ L blocks bits st₁.1 st₁.2.1 st₁.2.2.1 w ρ f
      obtain ⟨b1, b2⟩ := isoPartD_shape n₂ R₂ pb₂ L blocks bits st₂.1 st₂.2.1 st₂.2.2.1 w ρ f
      simp only [recStepD, pairCatD, push2D_len]
      rw [a1, b1, a2, b2, h1, h2, h3]
      exact ⟨rfl, rfl, rfl⟩
  | move l s ρ f =>
      simp only [recStepD, pairCatD, push2D_len, slicePairD_len]
      rw [h1, h2, h3]
      exact ⟨rfl, rfl, rfl⟩
  | batch k t sl img =>
      cases img
      · simp only [recStepD, Bool.false_eq_true, ↓reduceIte, pairCatD, push2D_len, altRepD_len,
          foldl_sliceStepD_len, pairEmptyD]
        rw [h1, h2, h3]
        exact ⟨rfl, rfl, rfl⟩
      · simp only [recStepD, ↓reduceIte, pairCatD, push2D_len, altRepD_len, pairSubD]
        rw [h1, h2, h3]
        exact ⟨rfl, rfl, rfl⟩

/-- Folding the offset record step gives states of the same shape from states of the same shape. -/
theorem foldl_recStepD_shape (n₁ n₂ R₁ R₂ pb₁ pb₂ L : ℕ) (blocks : List (ℕ × ℕ × ℕ)) (bits : ℕ → Bool) :
    ∀ (rs : List (CRecord ℕ)) {st₁ st₂ : KSt}, st₁.1.length = st₂.1.length → st₁.2.1 = st₂.2.1 →
      st₁.2.2.1 = st₂.2.2.1 →
      (rs.foldl (recStepD n₁ R₁ pb₁ L blocks bits) st₁).1.length =
          (rs.foldl (recStepD n₂ R₂ pb₂ L blocks bits) st₂).1.length ∧
        (rs.foldl (recStepD n₁ R₁ pb₁ L blocks bits) st₁).2.1 = (rs.foldl (recStepD n₂ R₂ pb₂ L blocks bits) st₂).2.1
  | [], _, _, h1, h2, _ => ⟨h1, h2⟩
  | r :: rs, st₁, st₂, h1, h2, h3 => by
      obtain ⟨g1, g2, g3⟩ := recStepD_shape n₁ n₂ R₁ R₂ pb₁ pb₂ L blocks bits h1 h2 h3 r
      exact foldl_recStepD_shape n₁ n₂ R₁ R₂ pb₁ pb₂ L blocks bits rs g1 g2 g3

/-- Folding the offset root step gives states of the same shape from states of the same shape. -/
theorem foldl_rootStepD_shape (n₁ n₂ L root₁ root₂ : ℕ) : ∀ (bl : List (ℕ × ℕ × ℕ)) {a₁ a₂ : List KNode × List (ℕ × ℕ)},
    a₁.1.length = a₂.1.length → a₁.2.map Prod.fst = a₂.2.map Prod.fst →
      (bl.foldl (rootStepD n₁ L root₁) a₁).1.length = (bl.foldl (rootStepD n₂ L root₂) a₂).1.length ∧
        (bl.foldl (rootStepD n₁ L root₁) a₁).2.map Prod.fst = (bl.foldl (rootStepD n₂ L root₂) a₂).2.map Prod.fst
  | [], _, _, h1, h2 => ⟨h1, h2⟩
  | b :: bl, a₁, a₂, h1, h2 => by
      refine foldl_rootStepD_shape n₁ n₂ L root₁ root₂ bl ?_ ?_
      · simp [rootStepD, h1]
      · simp [rootStepD, h2]

/-- **The shape of the delta form of an owner**: the number of its new nodes, its new intervals of copies and the
addresses of its roots do not depend on the numbers of nodes and copies before it or the start of its port places. -/
theorem ownerNodesD_shape (TP : TablePieces listOne tsrc) (p : MacroState) (r : SymPlGH.Record.Direct.Expr)
    (n₁ n₂ R₁ R₂ pb₁ pb₂ : ℕ) :
    (ownerNodesD n₁ R₁ listOne tsrc TP p pb₁ r).1.length = (ownerNodesD n₂ R₂ listOne tsrc TP p pb₂ r).1.length ∧
      (ownerNodesD n₁ R₁ listOne tsrc TP p pb₁ r).2.1 = (ownerNodesD n₂ R₂ listOne tsrc TP p pb₂ r).2.1 ∧
      (ownerNodesD n₁ R₁ listOne tsrc TP p pb₁ r).2.2.map Prod.fst =
        (ownerNodesD n₂ R₂ listOne tsrc TP p pb₂ r).2.2.map Prod.fst := by
  unfold ownerNodesD
  simp only
  obtain ⟨f1, f2⟩ := foldl_recStepD_shape n₁ n₂ R₁ R₂ pb₁ pb₂ (r.tgtPos p.1.1).length (blocksFrom p.1.1 0 r.addresses)
    (bitOf (runRecordsF (ownerSys listOne tsrc TP p.1.1 r)).2) (runRecordsF (ownerSys listOne tsrc TP p.1.1 r)).1
    (st₁ := ((pairEmptyD n₁ []).1, [], 0, (pairEmptyD n₁ []).2))
    (st₂ := ((pairEmptyD n₂ []).1, [], 0, (pairEmptyD n₂ []).2)) (by simp [pairEmptyD, push2D_len]) rfl rfl
  obtain ⟨g1, g2⟩ := foldl_rootStepD_shape n₁ n₂ (r.tgtPos p.1.1).length _ _ (blocksFrom p.1.1 0 r.addresses) f1
    (a₁ := (_, [])) (a₂ := (_, [])) rfl
  exact ⟨g1, f2, g2⟩

/-! ## The keys of a state from the delta forms of its owners -/

/-- **The counts of a node of the state**: the new nodes and copies of an owner; none at a coupon. -/
def vertCount (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (TP : TablePieces listOne tsrc)
    (p : MacroState) (v : MacroVertex) : ℕ × ℕ :=
  match v.1 with
  | .inl _ => (0, 0)
  | .inr r => ((ownerNodesD 0 0 listOne tsrc TP p 0 r).1.length, repLen (ownerNodesD 0 0 listOne tsrc TP p 0 r).2.1)

/-- **The offsets of the node `j` of the state**: the nodes (after the sources), the copies and the port places
before it. -/
def vertOffsets (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (TP : TablePieces listOne tsrc)
    (p : MacroState) (j : ℕ) : ℕ × ℕ × ℕ :=
  (4 + ((p.1.2.2.take j).map fun v => (vertCount listOne tsrc TP p v).1).sum,
    ((p.1.2.2.take j).map fun v => (vertCount listOne tsrc TP p v).2).sum,
    ((p.1.2.2.take j).map fun v => (portSegsZero p v).length).sum)

/-- **The writing of the node `j` of the state** at its offsets. -/
def vertOut (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (TP : TablePieces listOne tsrc)
    (p : MacroState) (j : ℕ) (v : MacroVertex) : List KNode × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  match v.1 with
  | .inl _ => ([], [], [])
  | .inr r => ownerNodesD (vertOffsets listOne tsrc TP p j).1 (vertOffsets listOne tsrc TP p j).2.1 listOne tsrc TP p
      (vertOffsets listOne tsrc TP p j).2.2 r

/-- **The straight-line program of the keys of a state from the delta forms of its owners** at their offsets. -/
def keyWordD (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (TP : TablePieces listOne tsrc)
    (p : MacroState) : KeySLP :=
  (sourceNodes ++ (p.1.2.2.mapIdx (vertOut listOne tsrc TP p)).flatMap Prod.fst,
    (p.1.2.2.mapIdx (vertOut listOne tsrc TP p)).flatMap (fun o => o.2.1),
    (p.1.2.2.mapIdx (vertOut listOne tsrc TP p)).flatMap (fun o => o.2.2))

/-- The output of a vertex has the counts of the vertex. -/
theorem vertOut_count (TP : TablePieces listOne tsrc) (p : MacroState) (j : ℕ) (v : MacroVertex) :
    (vertOut listOne tsrc TP p j v).1.length = (vertCount listOne tsrc TP p v).1 ∧
      repLen (vertOut listOne tsrc TP p j v).2.1 = (vertCount listOne tsrc TP p v).2 := by
  unfold vertOut vertCount
  cases v.1 with
  | inl _ => exact ⟨rfl, rfl⟩
  | inr r =>
      obtain ⟨h1, h2, -⟩ := ownerNodesD_shape TP p r (vertOffsets listOne tsrc TP p j).1 0
        (vertOffsets listOne tsrc TP p j).2.1 0 (vertOffsets listOne tsrc TP p j).2.2 0
      exact ⟨h1, by rw [h2]⟩

/-- The repetition length of a flat map is the sum of the repetition lengths. -/
theorem repLen_flatMap {α : Type} (g : α → List (ℕ × ℕ × ℕ)) :
    ∀ l : List α, repLen (l.flatMap g) = (l.map fun a => repLen (g a)).sum
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, repLen_append, repLen_flatMap g l, List.map_cons, List.sum_cons]

/-- Taking a prefix commutes with an indexed map. -/
theorem take_mapIdx {α β : Type} (f : ℕ → α → β) (l : List α) (j : ℕ) :
    (l.mapIdx f).take j = (l.take j).mapIdx f := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

/-- **The state after the first `j` nodes of the state** is the sources and the writings of those nodes at their
offsets. -/
theorem foldl_vertStep_take (TP : TablePieces listOne tsrc) (p : MacroState) :
    ∀ j ≤ p.1.2.2.length, (p.1.2.2.take j).foldl (vertStep listOne tsrc TP p) (sourceNodes, [], [], 0) =
      (sourceNodes ++ ((p.1.2.2.take j).mapIdx (vertOut listOne tsrc TP p)).flatMap Prod.fst,
        ((p.1.2.2.take j).mapIdx (vertOut listOne tsrc TP p)).flatMap (fun o => o.2.1),
        ((p.1.2.2.take j).mapIdx (vertOut listOne tsrc TP p)).flatMap (fun o => o.2.2),
        ((p.1.2.2.take j).map fun v => (portSegsZero p v).length).sum)
  | 0, _ => by simp
  | j + 1, hj => by
      have hjl : j < p.1.2.2.length := hj
      have ih := foldl_vertStep_take TP p j (by omega)
      have htake : p.1.2.2.take (j + 1) = p.1.2.2.take j ++ [p.1.2.2[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hjl]
        rfl
      have hlen : (p.1.2.2.take j).length = j := by simp; omega
      rw [htake, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, List.mapIdx_append, hlen]
      simp only [List.mapIdx_singleton, Nat.zero_add, List.flatMap_append, List.flatMap_singleton,
        List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      -- the counts so far
      have hcnt : ((p.1.2.2.take j).mapIdx (vertOut listOne tsrc TP p)).map (fun o => o.1.length) =
          (p.1.2.2.take j).map fun v => (vertCount listOne tsrc TP p v).1 := by
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        simp only [List.getElem_map, List.getElem_mapIdx]
        exact (vertOut_count TP p i _).1
      have hrep : ((p.1.2.2.take j).mapIdx (vertOut listOne tsrc TP p)).map (fun o => repLen o.2.1) =
          (p.1.2.2.take j).map fun v => (vertCount listOne tsrc TP p v).2 := by
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        simp only [List.getElem_map, List.getElem_mapIdx]
        exact (vertOut_count TP p i _).2
      have hns : (sourceNodes ++ ((p.1.2.2.take j).mapIdx (vertOut listOne tsrc TP p)).flatMap Prod.fst).length =
          (vertOffsets listOne tsrc TP p j).1 := by
        rw [List.length_append, List.length_flatMap, hcnt]
        rfl
      have hreps : repLen (((p.1.2.2.take j).mapIdx (vertOut listOne tsrc TP p)).flatMap (fun o => o.2.1)) =
          (vertOffsets listOne tsrc TP p j).2.1 := by
        simp only [vertOffsets]
        rw [← hrep, repLen_flatMap]
      unfold vertStep
      cases hv : (p.1.2.2[j]).1 with
      | inl l =>
          simp only [vertOut, hv, List.append_nil]
      | inr r =>
          simp only [vertOut, hv]
          rw [ownerNodes_delta, hns, hreps]
          simp only [List.append_assoc]
          rfl

/-- **The straight-line program of the keys is the program of the delta forms of the owners.** -/
theorem keyWord_eq_keyWordD (TP : TablePieces listOne tsrc) (p : MacroState) :
    keyWord listOne tsrc TP p = keyWordD listOne tsrc TP p := by
  have h := foldl_vertStep_take TP p p.1.2.2.length le_rfl
  rw [List.take_length] at h
  unfold keyWord keyFold keyWordD
  rw [h]

/-- **The program of the delta forms gives the keys of the recipe words** (Lemma 14.34). -/
theorem keyWordD_ok (TP : TablePieces listOne tsrc) {p : MacroState} (hF : SegFacts listOne tsrc p)
    (hown : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.CircleTyped p.1.1 listOne tsrc) :
    KeySLPOK p (termKey listOne tsrc p) (keyWordD listOne tsrc TP p) := by
  rw [← keyWord_eq_keyWordD]
  exact keyWord_ok TP hF hown

/-- **The copies of the program of the delta forms are at most the letters keyed by their own copies.** -/
theorem keyWordD_budget (TP : TablePieces listOne tsrc) {p : MacroState} (hF : SegFacts listOne tsrc p)
    (hown : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.CircleTyped p.1.1 listOne tsrc) :
    ((keyWordD listOne tsrc TP p).2.1.map fun r => r.2.2).sum ≤ (repLetters listOne tsrc p).length := by
  rw [← keyWord_eq_keyWordD]
  exact keyWord_budget TP hF hown

end SymPlGH.Record.Direct.OrbitKeys

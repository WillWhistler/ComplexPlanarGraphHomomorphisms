module

public import SymPlGH.Paper.Section15EntryFormPrinted
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeKeepRule
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeBlocksFlat
public import SymPlGH.Paper.Section15TreeMapCapsProgram
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeVerticesSize
public import SymPlGH.Evaluation.Odd.Record.OverlapInputProgram
public import SymPlGH.Evaluation.Odd.Record.OverlapTokensProgram
public import SymPlGH.Evaluation.Odd.Record.Wire.WireTermTokens

/-!
# The form of one entry for every tree map into the string (Section 15, Theorem 15.20)

Theorem 15.20 is stated for a labelling `z` that passes the gate, with the string `T` at its points, and for every
nonzero tree map `u` into `T`. A tree map into `T` is a tree state without grows on the word of `T`, read at every
position (so that it lands in the pieces of `T`), with the renumberings of its edges as labels and the root edge cut by
`h`, that is with top label one. Together with the cap system of `T` it is the tree of a shaped input: the input with
the tree replaced by `u`, the root label one and the top label of the caps one (`treeMapInput`). This input passes the
gate, is read at every position and lies in the domain of the embedded inputs, so the form of one entry at every cut
(`EntryRouteClassInputs.FormAtEveryCutPrinted`) applies to it.

* `treeMapInput`: the shaped input of a tree map into the string of a shaped input with natural letter caps;
* `treeMapInput_gate`, `treeMapInput_isRead`, `treeMapInput_dom`: it passes the gate, is read and lies in the domain;
* `EntryRouteClassInputs.FormAtEveryTreeMap`: the form of one entry for every tree map into the string, at every cut,
  with one finite list, the scalar `reading(u^* u)` and the zero test at every cut under `h`, and the printer;
* `EntryRouteClassInputs.FormAtEveryCutPrinted.everyTreeMap`, `EntryRouteClassInputs.entryForm_everyTreeMap`,
  `entryForm_everyTreeMap`: Theorem 15.20 for every tree map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record
open RecordDatum RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

section TreeMapInput

variable {L : ExactFieldPresentation} {R : RecordDatum L} (W : R.WireLetters)

/-- **The shaped input of a tree map into the string of an input** (Theorem 15.20): the tree state `t` read at every
position, with labels `ℓ`, beside the cap system of `x`, with the root label one and the top label of the caps one. -/
def treeMapBase (x : ShapedInput R) (t : Expr R.signature [] x.word) (ht : Bend.IsFlatTreeState t)
    (ℓ : Expr.Labels R.Perms R.readerCount (Bend.readAll t)) : ShapedInput R where
  word := x.word
  tree := Bend.readAll t
  caps := x.caps
  isTree := Bend.readAll_flat ht
  isCaps := x.isCaps
  rootLabel := 1
  treeLabels := ℓ
  capLabels := R.setTop x.caps x.capLabels

/-- **The shaped input of a tree map into the string of an input**, carried to the datum with the wire adjoined. -/
def treeMapInput (x : ShapedInput R) (t : Expr R.signature [] x.word) (ht : Bend.IsFlatTreeState t)
    (ℓ : Expr.Labels R.Perms R.readerCount (Bend.readAll t)) : ShapedInput (R.adjoinWire W) :=
  wembInput W (treeMapBase x t ht ℓ)

variable (x : ShapedInput R) (t : Expr R.signature [] x.word) (ht : Bend.IsFlatTreeState t)
  (ℓ : Expr.Labels R.Perms R.readerCount (Bend.readAll t))

theorem treeMapInput_word : (treeMapInput W x t ht ℓ).word = x.word.map wemb := rfl

theorem treeMapInput_tree : (treeMapInput W x t ht ℓ).tree = wembExpr W (Bend.readAll t) := rfl

theorem treeMapInput_treeLabels :
    (treeMapInput W x t ht ℓ).treeLabels = wembLabels W (Bend.readAll t) ℓ := rfl

/-- **The input of a tree map of top label one passes the gate.** -/
theorem treeMapInput_gate (h1 : R.topLabel (Bend.readAll t) ℓ = 1) : (treeMapInput W x t ht ℓ).gate := by
  refine (gate_wembInput W _).2 ⟨rfl, ?_⟩
  show R.topLabel x.caps (R.setTop x.caps x.capLabels) * R.topLabel (Bend.readAll t) ℓ = 1
  rw [topLabel_setTop, h1, one_mul]

/-- **The input of a tree map is read at every position.** -/
theorem treeMapInput_isRead : (treeMapInput W x t ht ℓ).IsRead :=
  isRead_wembInput W ⟨t, ht, rfl⟩

/-- **The input of a tree map into the string of an input with natural letter caps lies in the domain.** -/
theorem treeMapInput_dom {laws : R.Laws} (hx : R.LetterCapInput laws x) :
    wembLetterDom W laws (treeMapInput W x t ht ℓ) :=
  wembLetterDom_wembInput W laws (x := treeMapBase x t ht ℓ) hx

end TreeMapInput

section Pieces

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The word of pieces is fixed by the selecting readers** (Theorem 15.20, the string `T`): two shaped inputs on
one word whose last recorded reader slot agrees at every position select the same word of pieces. -/
theorem pieceWordAt_eq_of_readSlot (S : VerShared R laws)
    (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin S.pieces) {y y' : ShapedInput R}
    (hw : y.word = y'.word)
    (hs : ∀ q < y.word.length, R.readSlot (treeVertices R.slotAct y.tree y.treeLabels) q =
      R.readSlot (treeVertices R.slotAct y'.tree y'.treeLabels) q) :
    S.pieceWordAt pa y = S.pieceWordAt pa y' := by
  obtain ⟨w, t, c, ht, hc, k, ℓt, ℓc⟩ := y
  obtain ⟨w', t', c', ht', hc', k', ℓt', ℓc'⟩ := y'
  simp only at hw hs
  subst hw
  simp only [VerShared.pieceWordAt, treeSel]
  congr 1
  funext i
  have h := hs i i.2
  simp only [RecordDatum.readSlot] at h
  simp only [RecordDatum.pieceOfTable, RecordDatum.selectingSlot, h]

end Pieces

section Clusters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-- **The blocks at the nonempty clusters**: the blocks of a block list with at least one position. -/
def clusterBlocks {m : ℕ} (bl : List (Fin m × List ℕ)) : List (Fin m × List ℕ) :=
  bl.filter fun kp => decide (0 < kp.2.length)

theorem flatMap_clusterBlocks {m : ℕ} (bl : List (Fin m × List ℕ)) :
    (clusterBlocks bl).flatMap Prod.snd = bl.flatMap Prod.snd := by
  induction bl with
  | nil => rfl
  | cons kp bl ih =>
    unfold clusterBlocks at ih ⊢
    by_cases h : 0 < kp.2.length
    · simp [List.filter_cons, h, ih]
    · have h0 : kp.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [List.filter_cons, h, ih, h0]

theorem map_snd_clusterBlocks {m : ℕ} (bl : List (Fin m × List ℕ)) :
    (clusterBlocks bl).map Prod.snd = (bl.map Prod.snd).filter fun ps => decide (0 < ps.length) := by
  induction bl with
  | nil => rfl
  | cons kp bl ih =>
    unfold clusterBlocks at ih ⊢
    by_cases h : 0 < kp.2.length <;> simp [List.filter_cons, h, ih]

theorem prod_map_clusterBlocks {m : ℕ} (coeff : Fin m → List ℕ → ℂ) (idx : List ℕ) (bl : List (Fin m × List ℕ)) :
    ((bl.map fun b => (coeff b.1, b.2)).map fun b => b.1 (b.2.map fun q => idx.getD q 0)).prod =
      ((bl.filter fun kp => !decide (0 < kp.2.length)).map fun kp => coeff kp.1 []).prod *
        (((clusterBlocks bl).map fun b => (coeff b.1, b.2)).map
          fun b => b.1 (b.2.map fun q => idx.getD q 0)).prod := by
  induction bl with
  | nil => simp [clusterBlocks]
  | cons kp bl ih =>
    unfold clusterBlocks at ih ⊢
    by_cases h : 0 < kp.2.length
    · simp only [List.map_cons, List.prod_cons, List.filter_cons, h, decide_true, Bool.not_true,
        Bool.false_eq_true, ite_false, ite_true] at ih ⊢
      rw [ih]
      ring
    · have h0 : kp.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp only [List.map_cons, List.prod_cons, List.filter_cons, h, decide_false, Bool.not_false,
        ite_true, Bool.false_eq_true, ite_false] at ih ⊢
      rw [ih, h0]
      simp only [List.map_nil]
      ring

/-- **The product vector of a block list is the product vector of its blocks at nonempty clusters times the
coordinates of the other blocks at the empty index** (the Koszul sign only reads the concatenated positions). -/
theorem blockProductC_clusterBlocks {p m : ℕ} (parity : Fin p → ℕ → ZMod 2) (coeff : Fin m → List ℕ → ℂ)
    (word : List (Fin p)) (bl : List (Fin m × List ℕ)) (idx : List ℕ) :
    blockProductC parity coeff word bl idx =
      ((bl.filter fun kp => !decide (0 < kp.2.length)).map fun kp => coeff kp.1 []).prod *
        blockProductC parity coeff word (clusterBlocks bl) idx := by
  rw [blockProductC_eq_blkProd, blockProductC_eq_blkProd]
  unfold blkProd
  have hfm : ((clusterBlocks bl).map fun b => (coeff b.1, b.2)).flatMap Prod.snd =
      (bl.map fun b => (coeff b.1, b.2)).flatMap Prod.snd := by
    simp only [List.flatMap_map]
    exact flatMap_clusterBlocks bl
  rw [hfm, prod_map_clusterBlocks coeff idx bl]
  ring

/-- The coordinates at the empty index of blocks of unit norm have unit norm together. -/
theorem star_mul_prod_eq_one {m : ℕ} (coeff : Fin m → List ℕ → ℂ) (bl : List (Fin m × List ℕ))
    (h : ∀ kp ∈ bl, star (coeff kp.1 []) * coeff kp.1 [] = 1) :
    star ((bl.map fun kp => coeff kp.1 []).prod) * (bl.map fun kp => coeff kp.1 []).prod = 1 := by
  induction bl with
  | nil => simp
  | cons kp bl ih =>
    simp only [List.map_cons, List.prod_cons, star_mul']
    have h1 := h kp List.mem_cons_self
    have h2 := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
    calc star (coeff kp.1 []) * star (bl.map fun kp => coeff kp.1 []).prod *
          (coeff kp.1 [] * (bl.map fun kp => coeff kp.1 []).prod) =
        (star (coeff kp.1 []) * coeff kp.1 []) *
          (star (bl.map fun kp => coeff kp.1 []).prod * (bl.map fun kp => coeff kp.1 []).prod) := by ring
      _ = 1 := by rw [h1, h2, one_mul]

/-- A homogeneous unit block without sites has a coordinate of unit norm at the empty index. -/
theorem unitBlock_nil (S : VerShared R laws) {k : Fin S.blockCount} (hu : UnitBlock S k)
    (hs : S.blockSites k = []) : star (S.blockCoeff k []) * S.blockCoeff k [] = 1 := by
  obtain ⟨-, hn⟩ := hu
  revert hn
  generalize S.blockSites k = l at hs ⊢
  subst hs
  intro hn
  rw [Fintype.sum_unique] at hn
  exact hn

/-- **The graded projection of the product vector is that of the blocks at nonempty clusters**, when the blocks
without positions are homogeneous unit blocks sitting on no sites. -/
theorem blockSpinor_clusterBlocks (S : VerShared R laws) (U : List (Fin S.pieces))
    (bl : List (Fin S.blockCount × List ℕ))
    (hbl : ∀ kp ∈ bl, kp.2.map (fun q => U[q]?) = (S.blockSites kp.1).map some)
    (hu : ∀ kp ∈ bl, UnitBlock S kp.1) :
    vecMulVec (blockSpinor S U bl) (star (blockSpinor S U bl)) =
        vecMulVec (blockSpinor S U (clusterBlocks bl)) (star (blockSpinor S U (clusterBlocks bl))) ∧
      ∑ s : WordIdx S.spin U, star (blockSpinor S U bl s) * blockSpinor S U bl s =
        ∑ s : WordIdx S.spin U, star (blockSpinor S U (clusterBlocks bl) s) * blockSpinor S U (clusterBlocks bl) s := by
  set lam := ((bl.filter fun kp => !decide (0 < kp.2.length)).map fun kp => S.blockCoeff kp.1 []).prod with hlam
  have hlam1 : star lam * lam = 1 := by
    refine star_mul_prod_eq_one S.blockCoeff _ fun kp hkp => ?_
    have hmem := (List.mem_filter.mp hkp)
    have h0 : kp.2 = [] := List.eq_nil_of_length_eq_zero (by simpa using hmem.2)
    have hs := hbl kp hmem.1
    rw [h0, List.map_nil] at hs
    exact unitBlock_nil S (hu kp hmem.1) (List.map_eq_nil_iff.mp hs.symm)
  have hψ : ∀ s, blockSpinor S U bl s = lam * blockSpinor S U (clusterBlocks bl) s := fun s =>
    blockProductC_clusterBlocks S.parity S.blockCoeff U bl _
  have hlam2 : lam * star lam = 1 := by rw [mul_comm]; exact hlam1
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [vecMulVec_apply, Pi.star_apply, hψ, star_mul']
    calc lam * blockSpinor S U (clusterBlocks bl) i * (star lam * star (blockSpinor S U (clusterBlocks bl) j)) =
        (lam * star lam) * (blockSpinor S U (clusterBlocks bl) i * star (blockSpinor S U (clusterBlocks bl) j)) := by
          ring
      _ = _ := by rw [hlam2, one_mul]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [hψ, star_mul']
    calc star lam * star (blockSpinor S U (clusterBlocks bl) s) * (lam * blockSpinor S U (clusterBlocks bl) s) =
        (star lam * lam) * (star (blockSpinor S U (clusterBlocks bl) s) * blockSpinor S U (clusterBlocks bl) s) := by
          ring
      _ = _ := by rw [hlam1, one_mul]

theorem chartAt_zero {S : VerShared R laws} {rd : R.PieceReaders S.base} {Ch : W.LocalCharts rd} {e' : W.Atom}
    (ρ : W.AtomReading Ch.ty S.spin S.parity e') (g : R.Perms) (U : List (Fin S.pieces)) :
    chartAt Ch ρ g U (0 : R.OMap (U.map S.base) (U.map S.base)) = 0 := by
  unfold chartAt
  rw [otwist_zero', bend_zero, ocut_zero, AtomReading.op_zero]

/-- **The form of one entry at the nonempty clusters**: dropping the blocks without positions keeps the form of one
entry. -/
theorem FormAt.clusterBlocks {S : VerShared R laws} {rd : R.PieceReaders S.base} {Ch : W.LocalCharts rd}
    {e' : W.Atom} {ρ : W.AtomReading Ch.ty S.spin S.parity e'} {g : R.Perms} {z : R.Reg → L.K}
    {U : List (Fin S.pieces)} {D : R.OMap (U.map S.base) (U.map S.base)} {bl : List (Fin S.blockCount × List ℕ)}
    {Listed : Fin S.blockCount → Prop} (hF : FormAt S Ch ρ g z U D bl Listed) :
    FormAt S Ch ρ g z U D (clusterBlocks bl) Listed := by
  obtain ⟨hsites, μ, hμ0, hch, hrest⟩ := hF
  have hsub : ∀ kp ∈ EntryForm.clusterBlocks bl, kp ∈ bl := fun kp hkp => (List.mem_filter.mp hkp).1
  refine ⟨fun kp hkp => hsites kp (hsub kp hkp), ?_⟩
  by_cases hD : D = 0
  · refine ⟨0, fun _ => hD, ?_, fun h => absurd hD h⟩
    rw [hD, chartAt_zero, zero_smul]
  · obtain ⟨hall, hn, c, hμ, htr⟩ := hrest hD
    obtain ⟨hpp, hnn⟩ := blockSpinor_clusterBlocks S U bl hsites fun kp hkp => (hall kp hkp).2
    refine ⟨μ, hμ0, by rw [hch, hpp], fun _ => ⟨fun kp hkp => hall kp (hsub kp hkp), by rw [← hnn]; exact hn,
      c, hμ, htr⟩⟩

/-- **The printed scalar at the nonempty clusters.** -/
theorem PrintedScalar.clusterBlocks {S : VerShared R laws} {rd : R.PieceReaders S.base} {Ch : W.LocalCharts rd}
    {e' : W.Atom} {ρ : W.AtomReading Ch.ty S.spin S.parity e'} {g : R.Perms} {z : R.Reg → L.K}
    {U : List (Fin S.pieces)} {D : R.OMap (U.map S.base) (U.map S.base)} {bl : List (Fin S.blockCount × List ℕ)}
    {Listed : Fin S.blockCount → Prop} (hF : FormAt S Ch ρ g z U D bl Listed) {b : Bool} {s : L.K}
    (hP : PrintedScalar S Ch ρ g z U D bl b s) : PrintedScalar S Ch ρ g z U D (EntryForm.clusterBlocks bl) b s := by
  obtain ⟨hb, hs, htr, hch⟩ := hP
  refine ⟨hb, hs, htr, ?_⟩
  by_cases hD : D = 0
  · rw [hch, hs.mpr hD, map_zero, zero_smul, zero_smul]
  · obtain ⟨hsites, μ, -, -, hrest⟩ := hF
    obtain ⟨hall, -⟩ := hrest hD
    rw [hch, (blockSpinor_clusterBlocks S U bl hsites fun kp hkp => (hall kp hkp).2).1]

end Clusters

section ClusterProgram

open SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- **The blocks at the nonempty clusters as a program.** -/
def clusterBlocksProgram (m : ℕ) :
    Program (List (Fin m × List ℕ)) (List (Fin m × List ℕ))
      (listBitEncoding (prodBitEncoding (finBitEncoding m) (listBitEncoding natBitEncoding)))
      (listBitEncoding (prodBitEncoding (finBitEncoding m) (listBitEncoding natBitEncoding))) :=
  filterFramedList (lessThan.comp
    ((constant (prodBitEncoding (finBitEncoding m) (listBitEncoding natBitEncoding)) natBitEncoding 0).fanout
      ((lengthFramedList natBitEncoding).comp (projectSecond (finBitEncoding m) (listBitEncoding natBitEncoding)))))

theorem clusterBlocksProgram_run (m : ℕ) (bl : List (Fin m × List ℕ)) :
    (clusterBlocksProgram m).run bl = clusterBlocks bl := by
  unfold clusterBlocksProgram clusterBlocks
  rw [filterFramedList_run]
  congr 1

end ClusterProgram

section Close

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record.Bend (castExpr)

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- The renumbering of a coupon type of the datum in the datum with the wire adjoined, as a program. -/
def wembCouponNatProgram : Program ℕ ℕ NB NB :=
  let ltC := lessThan.comp ((Program.identity NB).fanout (constant NB NB R.coupons))
  let ltD := lessThan.comp ((Program.identity NB).fanout (constant NB NB (R.coupons + R.letters)))
  let add2 := add.comp ((Program.identity NB).fanout (constant NB NB 2))
  let add4 := add.comp ((Program.identity NB).fanout (constant NB NB 4))
  (selectByBool NB).comp (ltC.fanout ((Program.identity NB).fanout
    ((selectByBool NB).comp (ltD.fanout (add2.fanout add4)))))

theorem wembCouponNatProgram_run (k : ℕ) : (wembCouponNatProgram R).run k = wembCouponNat (R := R) k := by
  simp only [wembCouponNatProgram, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run,
    lessThan_run, add_run, selectByBool_run, wembCouponNat, decide_eq_true_eq]

/-- The token of an image, as a program. -/
def wembTokenProgram : Program ExprToken ExprToken TKB TKB :=
  let tag : Program ExprToken ℕ TKB NB := projectFirst NB NL
  let dat : Program ExprToken (List ℕ) TKB NL := projectSecond NB NL
  let isN (m : ℕ) : Program ExprToken Bool TKB boolBitEncoding := equal.comp (tag.fanout (constant TKB NB m))
  let add2 := add.comp ((Program.identity NB).fanout (constant NB NB 2))
  let t0 : Program ExprToken ExprToken TKB TKB :=
    (constant TKB NB 0).fanout ((mapFramedList (wembCouponNatProgram R)).comp dat)
  let t12 : Program ExprToken ExprToken TKB TKB := tag.fanout ((mapFramedList add2).comp dat)
  (selectByBool TKB).comp ((isN 0).fanout (t0.fanout ((selectByBool TKB).comp
    ((orBoolProgram.comp ((isN 1).fanout (isN 2))).fanout (t12.fanout (Program.identity TKB))))))

theorem wembTokenProgram_run (tk : ExprToken) : (wembTokenProgram R).run tk = wembToken (R := R) tk := by
  obtain ⟨t, l⟩ := tk
  simp only [wembTokenProgram, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run,
    projectFirst_run, projectSecond_run, equal_run, orBoolProgram_run, selectByBool_run, mapFramedList_run,
    wembToken, decide_eq_true_eq, Bool.or_eq_true]
  by_cases h0 : t = 0
  · subst h0
    simp only [↓reduceIte]
    congr 1
    exact List.map_congr_left fun k _ => wembCouponNatProgram_run R k
  · simp only [h0, ↓reduceIte]
    by_cases h12 : t = 1 ∨ t = 2
    · simp only [h12, ↓reduceIte]
      congr 1
    · simp only [h12, ↓reduceIte]

/-- The table of the duals of the letter codes. -/
def dualTab : List ℕ := (List.range R.letters).map (dualN R)

theorem dualOf_dualTab : dualOf (dualTab R) = dualN R := by
  funext a
  unfold dualOf dualTab
  by_cases h : a < R.letters
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h, dualN]

variable {R}

theorem nil_reverse_append (w : List (Fin R.letters)) : ([] : List (Fin R.letters)).reverse ++ w = w := by simp

/-- **The input with the canonical caps**: the word of an input with natural letter caps closed by the canonical
letter caps of its word, with the labels one. -/
def capsBase (hdd : ∀ a, R.dual (R.dual a) = a) (laws : R.Laws) (x₀ : ShapedInput R)
    (hx₀ : R.LetterCapInput laws x₀) : ShapedInput R where
  word := x₀.word
  tree := x₀.tree
  caps := castExpr (nil_reverse_append x₀.word) rfl
    (RecordDatum.scanCaps R [] x₀.word (RecordDatum.capRun_eq_nil_of_capsUse R hdd hx₀.1))
  isTree := x₀.isTree
  isCaps := (RecordDatum.CapsUse.castDom (nil_reverse_append x₀.word) (RecordDatum.scanCaps_capsUse _ RecordDatum.isLetterCap_datumCap [] x₀.word
    (RecordDatum.capRun_eq_nil_of_capsUse R hdd hx₀.1))).is_cap_system
  rootLabel := 1
  treeLabels := x₀.treeLabels
  capLabels := oneLabels _ ((noReads_castExpr (nil_reverse_append x₀.word) rfl _).2
    (RecordDatum.noReads_scanCaps [] x₀.word _))

theorem capsBase_letterCapInput (hdd : ∀ a, R.dual (R.dual a) = a) (laws : R.Laws) (x₀ : ShapedInput R)
    (hx₀ : R.LetterCapInput laws x₀) : R.LetterCapInput laws (capsBase hdd laws x₀ hx₀) :=
  ⟨RecordDatum.CapsUse.castDom (nil_reverse_append x₀.word) (RecordDatum.letterCapInput_scanCaps laws [] x₀.word _).1,
    RecordDatum.CapsUse.castDom (nil_reverse_append x₀.word) (RecordDatum.letterCapInput_scanCaps laws [] x₀.word _).2⟩

theorem tokens_capsBase (hdd : ∀ a, R.dual (R.dual a) = a) (laws : R.Laws) (x₀ : ShapedInput R)
    (hx₀ : R.LetterCapInput laws x₀) :
    (capsBase hdd laws x₀ hx₀).caps.tokens =
      RecordDatum.scanTokN (dualOf (dualTab R)) (R.coupons + R.letters) [] (x₀.word.map Fin.val) := by
  show (castExpr (nil_reverse_append x₀.word) rfl
    (RecordDatum.scanCaps R [] x₀.word (RecordDatum.capRun_eq_nil_of_capsUse R hdd hx₀.1))).tokens = _
  rw [Bend.tokens_castExpr, RecordDatum.tokens_scanCaps, dualOf_dualTab]
  rfl

theorem encode_capsBase (hdd : ∀ a, R.dual (R.dual a) = a) (laws : R.Laws) (x₀ : ShapedInput R)
    (hx₀ : R.LetterCapInput laws x₀) {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) :
    Expr.encode code hr (capsBase hdd laws x₀ hx₀).caps (R.setTop _ (capsBase hdd laws x₀ hx₀).capLabels) =
      List.replicate (capsBase hdd laws x₀ hx₀).caps.tokens.length (code 1) := by
  have hnr : Expr.NoReads (capsBase hdd laws x₀ hx₀).caps :=
    (noReads_castExpr (nil_reverse_append x₀.word) rfl _).2 (RecordDatum.noReads_scanCaps [] x₀.word _)
  have key : ∀ {w : List (Fin R.letters)} (c : Expr R.signature w []) (h : Expr.NoReads c),
      Expr.encode code hr c (R.setTop c (oneLabels c h)) = List.replicate c.tokens.length (code 1) := by
    intro w c h
    rw [RecordDatum.setTop_oneLabels, encode_oneLabels, arity_eq_length_tokens _ h]
  exact key _ hnr

variable (W : R.WireLetters)

omit R in
/-- Token words read as framed lists of tokens. -/
def tokAsList : Program (List ExprToken) (List ExprToken) tokensBits TKL := Program.identity tokensBits

omit R in
/-- Framed lists of tokens read as token words. -/
def listAsTok : Program (List ExprToken) (List ExprToken) TKL tokensBits := Program.identity TKL

omit R in
theorem tokAsList_run (x : List ExprToken) : tokAsList.run x = x := rfl

omit R in
theorem listAsTok_run (x : List ExprToken) : listAsTok.run x = x := rfl

/-- The word of letter codes of a tree map, read from its token word and the codes of its labels. -/
def wordOfInputProgram {d : ℕ} (X : TreeFold.XTables) {M tb : ℕ} (hT : TreeFold.TableBound X.toFoldTables M tb) :
    Program (List ExprToken × List (Fin d)) (List ℕ)
      (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) NL :=
  (TreeFold.wordProgram X.toFoldTables).comp ((TreeFold.treeVerticesProgram hT).comp
    (((wembTokensInvProgram (R := R)).comp (tokAsList.comp
      (projectFirst tokensBits (listBitEncoding (finBitEncoding d))))).fanout
      ((TreeFold.labelValsProgram d).comp (projectSecond tokensBits (listBitEncoding (finBitEncoding d))))))

/-- The token word of the canonical caps of the word of a tree map, carried to the datum with the wire adjoined. -/
def capTokProgram {d : ℕ} (X : TreeFold.XTables) {M tb : ℕ} (hT : TreeFold.TableBound X.toFoldTables M tb) :
    Program (List ExprToken × List (Fin d)) (List ExprToken)
      (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) TKL :=
  (mapFramedList (wembTokenProgram R)).comp ((scanTokProgram (dualTab R) (R.coupons + R.letters)).comp
    (wordOfInputProgram (R := R) X hT))

/-- **The closing program**: from the token word and the codes of the labels of a tree map into the string of an
input with natural letter caps, the token word and the codes of the labels of the tree map closed by the canonical
caps of the string (`capsBase`), the root label one. -/
def closeProgram {d : ℕ} (code : R.Perms ↪ Fin d) (X : TreeFold.XTables) {M tb : ℕ}
    (hT : TreeFold.TableBound X.toFoldTables M tb) :
    Program (List ExprToken × List (Fin d)) (List ExprToken × List (Fin d))
      (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
      (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) :=
  let IE := prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))
  let toks : Program (List ExprToken × List (Fin d)) (List ExprToken) IE TKL :=
    tokAsList.comp (projectFirst tokensBits (listBitEncoding (finBitEncoding d)))
  let codes : Program (List ExprToken × List (Fin d)) (List (Fin d)) IE (listBitEncoding (finBitEncoding d)) :=
    projectSecond tokensBits (listBitEncoding (finBitEncoding d))
  let caps := capTokProgram (R := R) X hT
  let ctoks := listAsTok.comp <| (appendFramedList TKB).comp (((appendFramedList TKB).comp (toks.fanout caps)).fanout
    (constant IE TKL [(3, [])]))
  let ccodes := (consFramedList (finBitEncoding d)).comp ((constant IE (finBitEncoding d) (code 1)).fanout
    ((appendFramedList (finBitEncoding d)).comp (codes.fanout
      ((mapFramedList (constant TKB (finBitEncoding d) (code 1))).comp caps))))
  ctoks.fanout ccodes

/-- **The closing program closes every tree map** into the string of an input with natural letter caps. -/
theorem closeProgram_run (hdd : ∀ a, R.dual (R.dual a) = a) (laws : R.Laws) {d : ℕ} (code : R.Perms ↪ Fin d)
    (X : TreeFold.XTables) {M tb : ℕ} (hT : TreeFold.TableBound X.toFoldTables M tb)
    (hout : ∀ k : Fin R.signature.coupons, X.outLetters k.val = (R.signature.output k).map Fin.val)
    (hact : ∀ (g : R.Perms) (a : Fin R.letters) (i : ℕ), X.actNat (code g).val a.val i = R.slotAct g a i)
    (hin : ∀ k : Fin R.signature.coupons, k.val ∈ X.emptyIn ↔ R.signature.input k = [])
    (hrd : ∀ a, (R.adjoinWire W).readerCount a ≤ d) (x₀ : ShapedInput R) (hx₀ : R.LetterCapInput laws x₀)
    (t₀ : Expr R.signature [] x₀.word) (ht₀ : Bend.IsFlatTreeState t₀)
    (ℓ : Expr.Labels R.Perms R.readerCount (Bend.readAll t₀)) :
    (closeProgram code X hT).run ((wembExpr W (Bend.readAll t₀)).tokens,
        Expr.encode code hrd (wembExpr W (Bend.readAll t₀)) (wembLabels W (Bend.readAll t₀) ℓ)) =
      ((treeMapInput W (capsBase hdd laws x₀ hx₀) t₀ ht₀ ℓ).expr.tokens,
        Expr.encode code hrd (treeMapInput W (capsBase hdd laws x₀ hx₀) t₀ ht₀ ℓ).expr
          (treeMapInput W (capsBase hdd laws x₀ hx₀) t₀ ht₀ ℓ).labels) := by
  have hrb : ∀ a, R.readerCount a ≤ d := fun b => hrd (wemb b)
  have henc : Expr.encode code hrd (wembExpr W (Bend.readAll t₀)) (wembLabels W (Bend.readAll t₀) ℓ) =
      Expr.encode code hrb (Bend.readAll t₀) ℓ := encode_wembExpr W code hrd _ ℓ
  have hbase : (wembTokensInvProgram (R := R)).run (wembExpr W (Bend.readAll t₀)).tokens = (Bend.readAll t₀).tokens := by
    rw [wembTokensInvProgram_run, map_wembTokenInv_tokens]
  have hvs := TreeFold.treeVerticesProgram_run hT code hrb hout hact hin (Bend.readAll t₀) ℓ
  have hw := TreeFold.wordOfC_treeVertices X.toFoldTables code hout (act := R.slotAct) (Bend.readAll_flat ht₀) ℓ
  have hcaps : ((scanTokProgram (dualTab R) (R.coupons + R.letters)).run (x₀.word.map Fin.val)).map
      (wembToken (R := R)) = (wembExpr W (capsBase hdd laws x₀ hx₀).caps).tokens := by
    rw [scanTokProgram_run, ← tokens_capsBase hdd laws x₀ hx₀, tokens_wembExpr]
  have hcl : (closeProgram code X hT).run ((wembExpr W (Bend.readAll t₀)).tokens,
        Expr.encode code hrd (wembExpr W (Bend.readAll t₀)) (wembLabels W (Bend.readAll t₀) ℓ)) =
      ((wembExpr W (Bend.readAll t₀)).tokens ++ (wembExpr W (capsBase hdd laws x₀ hx₀).caps).tokens ++ [(3, [])],
        code 1 :: (Expr.encode code hrd (wembExpr W (Bend.readAll t₀)) (wembLabels W (Bend.readAll t₀) ℓ) ++
          ((wembExpr W (capsBase hdd laws x₀ hx₀).caps).tokens.map fun _ => code 1))) := by
    have hword : (wordOfInputProgram (R := R) X hT).run ((wembExpr W (Bend.readAll t₀)).tokens,
        Expr.encode code hrd (wembExpr W (Bend.readAll t₀)) (wembLabels W (Bend.readAll t₀) ℓ)) =
        x₀.word.map Fin.val := by
      simp only [wordOfInputProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
        tokAsList_run, TreeFold.labelValsProgram_run]
      rw [henc, hbase, hvs, TreeFold.wordProgram_run, hw]
    have hct : (capTokProgram (R := R) X hT).run ((wembExpr W (Bend.readAll t₀)).tokens,
        Expr.encode code hrd (wembExpr W (Bend.readAll t₀)) (wembLabels W (Bend.readAll t₀) ℓ)) =
        (wembExpr W (capsBase hdd laws x₀ hx₀).caps).tokens := by
      simp only [capTokProgram, Program.comp_run]
      rw [hword, mapFramedList_run, ← hcaps]
      exact List.map_congr_left fun tk _ => wembTokenProgram_run R tk
    simp only [closeProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      tokAsList_run, listAsTok_run, appendFramedList_run, constant_run, consFramedList_run, mapFramedList_run]
    rw [hct]
    rfl
  rw [hcl]
  refine Prod.ext rfl ?_
  show _ = code 1 :: (Expr.encode code hrd (wembExpr W (Bend.readAll t₀)) (wembLabels W (Bend.readAll t₀) ℓ) ++
    Expr.encode code hrd (wembExpr W (capsBase hdd laws x₀ hx₀).caps)
      (wembLabels W (capsBase hdd laws x₀ hx₀).caps (R.setTop _ (capsBase hdd laws x₀ hx₀).capLabels)))
  have h2 : Expr.encode code hrd (wembExpr W (capsBase hdd laws x₀ hx₀).caps)
      (wembLabels W (capsBase hdd laws x₀ hx₀).caps (R.setTop _ (capsBase hdd laws x₀ hx₀).capLabels)) =
      List.replicate (capsBase hdd laws x₀ hx₀).caps.tokens.length (code 1) :=
    (encode_wembExpr W code hrd _ _).trans (encode_capsBase hdd laws x₀ hx₀ code hrb)
  rw [h2]
  simp [tokens_wembExpr, Function.comp_def, List.map_const']

/-- **A closing program exists for every coding of the labels.** -/
theorem exists_closeProgram (hdd : ∀ a, R.dual (R.dual a) = a) (laws : R.Laws) {d : ℕ} (code : R.Perms ↪ Fin d) :
    ∃ close : Program (List ExprToken × List (Fin d)) (List ExprToken × List (Fin d))
      (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
      (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))),
      ∀ (hrd : ∀ a, (R.adjoinWire W).readerCount a ≤ d) (x₀ : ShapedInput R) (hx₀ : R.LetterCapInput laws x₀)
        (t₀ : Expr R.signature [] x₀.word) (ht₀ : Bend.IsFlatTreeState t₀)
        (ℓ : Expr.Labels R.Perms R.readerCount (Bend.readAll t₀)),
        close.run ((wembExpr W (Bend.readAll t₀)).tokens,
            Expr.encode code hrd (wembExpr W (Bend.readAll t₀)) (wembLabels W (Bend.readAll t₀) ℓ)) =
          ((treeMapInput W (capsBase hdd laws x₀ hx₀) t₀ ht₀ ℓ).expr.tokens,
            Expr.encode code hrd (treeMapInput W (capsBase hdd laws x₀ hx₀) t₀ ht₀ ℓ).expr
              (treeMapInput W (capsBase hdd laws x₀ hx₀) t₀ ht₀ ℓ).labels) := by
  obtain ⟨X, M, tb, hout, hact, hin, hT⟩ := TreeFold.exists_xtables (S := R.signature) code R.slotAct R.readerBound
    R.slotAct_large
  exact ⟨closeProgram code X hT, fun hrd x₀ hx₀ t₀ ht₀ ℓ =>
    closeProgram_run W hdd laws code X hT hout hact hin hrd x₀ hx₀ t₀ ht₀ ℓ⟩

end Close

section Route

open SymPlGH.Evaluation.Odd.Overlap (RawProductPair rawProductPairBits)
open SymPlGH.Complexity SymPlGH.Complexity.Structured

variable {p : ℕ} {Pp : Presentation p p} {Rp : ResiduePalette Pp} {D : FramedProductData Pp Rp} {period : ℕ}

/-- **The form of one entry for every tree map** (Theorem 15.20, 15-oddweight lines 4190–4235): one finite list of
homogeneous unit vectors, and at every atom `e` the data at `e` with a program `tp` fixed before the input.

The tree maps quantified over: for every shaped input `x₀` of the datum with natural letter caps (its word is the word
of letters of `T`), a tree state `t₀` without grows on that word (the tensors of the nodes are the coupons of the
signature, the renumberings of the edges are the slot labels), read at every position, `u = readAll t₀`, with labels
`ℓ` of top label one (the root edge cut by `h`), carried along `wemb`: the tree of `treeMapInput`
(`treeMapInput_tree`). For each of them, with `U` the word of pieces selected by the last reader at every position of
`u` moved by `g⁻¹`:
* `U` is the string `T`: an input `y` on the same word whose moved last readers agree with those of `u` selects the
  same word of pieces;
* the twisted readers of the pieces of `U` fix `u` (it is a map into the string);
* the density of `u` at `e` has the form of one entry (`FormAt`) with a block list `bl`, whose positions are the
  nonempty clusters of the vertices of `u`, in order, the clusters covering every position once;
* the printed zero test `b` and scalar `s` (`PrintedScalar`); at a cut `e ≤ h`, `s = reading(u^* u)`, and `b` decides
  whether `u`, cut by the root, vanishes;
* `tp` prints `U`, `bl`, `b` and `s` from the token word of `u` and the codes of its labels alone: it closes `u` by
  the canonical letter caps of its word (`closeProgram`, `capsBase`), the duality of the letters being an
  involution. -/
def EntryRouteClassInputs.FormAtEveryTreeMap {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    (c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (vec : ι → List ℕ → ℂ),
    (∀ j, ∃ (n : ℕ) (sp : Fin n → ℕ) (par : Fin n → ℕ → ZMod 2) (M : List (Fin n)),
      Spinor.Homogeneous par (fun s : WordIdx sp M => vec j (wordIdxNats s)) ∧
        ∑ s : WordIdx sp M, star (vec j (wordIdxNats s)) * vec j (wordIdxNats s) = 1 ∧
        ∀ l, (∀ s : WordIdx sp M, wordIdxNats s ≠ l) → vec j l = 0) ∧
    ∀ e : (WireCell.lifts A.C).Atom,
      ∃ (g : (I.datum.adjoinWire A.W).Perms) (e' : (WireCell.lifts A.C).Atom)
        (S : VerShared (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW))
        (K : (WireCell.lifts A.C).PassingCorner S) (_hK : (I.datum.adjoinWire A.W).prod e'.1 K.c = e'.1)
        (ρ : (WireCell.lifts A.C).AtomReading K.Ch.ty S.spin S.parity e')
        (pa : (a : Fin (I.datum.adjoinWire A.W).letters) →
          Option (Fin ((I.datum.adjoinWire A.W).readerCount a)) → Fin S.pieces)
        (tp : ∀ {d : ℕ} (_code : (I.datum.adjoinWire A.W).Perms ↪ Fin d),
          Program (List ExprToken × List (Fin d))
            ((List (Fin S.pieceAlphabet.types) × List (Fin S.blockCount × List ℕ)) × (Bool × I.L.K))
            (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
            (prodBitEncoding (prodBitEncoding (listBitEncoding (finBitEncoding S.pieceAlphabet.types))
              (listBitEncoding (prodBitEncoding (finBitEncoding S.blockCount) (listBitEncoding natBitEncoding))))
              (prodBitEncoding boolBitEncoding (fieldBits I.L)))),
        e.1 = (I.datum.adjoinWire A.W).slotAction g *ᵥ e'.1 ∧
        (I.datum.adjoinWire A.W).prod e'.1 c₀ = e'.1 ∧ ρ.Laws ∧
        ∀ (x₀ : ShapedInput I.datum), I.datum.LetterCapInput I.laws x₀ →
        ∀ (t₀ : Expr I.datum.signature [] x₀.word) (ht₀ : Bend.IsFlatTreeState t₀)
          (ℓ : Expr.Labels I.datum.Perms I.datum.readerCount (Bend.readAll t₀)),
          I.datum.topLabel (Bend.readAll t₀) ℓ = 1 →
          ∃ (hU : (S.pieceWordAt pa ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹)).map S.base = (treeMapInput A.W x₀ t₀ ht₀ ℓ).word)
            (bl : List (Fin S.blockCount × List ℕ)) (b : Bool) (s : I.L.K),
            (∀ y : ShapedInput (I.datum.adjoinWire A.W), y.word = (treeMapInput A.W x₀ t₀ ht₀ ℓ).word →
              (∀ q < y.word.length, (I.datum.adjoinWire A.W).readSlot (treeVertices (I.datum.adjoinWire A.W).slotAct ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹).tree
                  ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹).treeLabels) q =
                (I.datum.adjoinWire A.W).readSlot (treeVertices (I.datum.adjoinWire A.W).slotAct (y.moved g⁻¹).tree (y.moved g⁻¹).treeLabels) q) →
              (S.pieceWordAt pa ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹)) = S.pieceWordAt pa (y.moved g⁻¹)) ∧
            ocomp (adjoinWire_laws I.laws A.hW) (readerWord (adjoinWire_laws I.laws A.hW) (S.slotTwist g).reader (S.pieceWordAt pa ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹)))
                (ocast (I.datum.adjoinWire A.W) rfl hU.symm
                  (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) (treeMapInput A.W x₀ t₀ ht₀ ℓ).tree (treeMapInput A.W x₀ t₀ ht₀ ℓ).treeLabels)) =
              (ocast (I.datum.adjoinWire A.W) rfl hU.symm
                  (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) (treeMapInput A.W x₀ t₀ ht₀ ℓ).tree (treeMapInput A.W x₀ t₀ ht₀ ℓ).treeLabels)) ∧
            FormAt S K.Ch ρ g e.1 (S.pieceWordAt pa ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹))
              (cutStateDensity (adjoinWire_laws I.laws A.hW) (S.slotTwist g) e.1 (S.pieceWordAt pa ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹))
                (ocast (I.datum.adjoinWire A.W) rfl hU.symm
                  (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) (treeMapInput A.W x₀ t₀ ht₀ ℓ).tree (treeMapInput A.W x₀ t₀ ht₀ ℓ).treeLabels))) bl
              (fun k => ∃ j, vec j = S.blockCoeff k) ∧
            bl.map Prod.snd = ((treeVertices (I.datum.adjoinWire A.W).slotAct ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹).tree
              ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹).treeLabels).map TreeVertex.positions).filter (fun ps => decide (0 < ps.length)) ∧
            (allPositions (treeVertices (I.datum.adjoinWire A.W).slotAct ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹).tree
              ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹).treeLabels)).Perm (List.range (treeMapInput A.W x₀ t₀ ht₀ ℓ).word.length) ∧
            PrintedScalar S K.Ch ρ g e.1 (S.pieceWordAt pa ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹))
              (cutStateDensity (adjoinWire_laws I.laws A.hW) (S.slotTwist g) e.1 (S.pieceWordAt pa ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹))
                (ocast (I.datum.adjoinWire A.W) rfl hU.symm
                  (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) (treeMapInput A.W x₀ t₀ ht₀ ℓ).tree (treeMapInput A.W x₀ t₀ ht₀ ℓ).treeLabels))) bl b s ∧
            ((I.datum.adjoinWire A.W).prod e.1 (I.datum.adjoinWire A.W).root = e.1 →
              s = ∑ i, (I.datum.adjoinWire A.W).reading i * (I.datum.adjoinWire A.W).gramValue
                (atUnit ((I.datum.adjoinWire A.W).regAlgebra (adjoinWire_laws I.laws A.hW))
                  (ocast (I.datum.adjoinWire A.W) rfl hU.symm
                  (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) (treeMapInput A.W x₀ t₀ ht₀ ℓ).tree (treeMapInput A.W x₀ t₀ ht₀ ℓ).treeLabels))) i) ∧
            ((I.datum.adjoinWire A.W).prod e.1 (I.datum.adjoinWire A.W).root = e.1 →
              (b = true ↔ (atUnit ((I.datum.adjoinWire A.W).regAlgebra (adjoinWire_laws I.laws A.hW))
                  (ocast (I.datum.adjoinWire A.W) rfl hU.symm
                  (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) (treeMapInput A.W x₀ t₀ ht₀ ℓ).tree (treeMapInput A.W x₀ t₀ ht₀ ℓ).treeLabels))) *
                  (I.datum.adjoinWire A.W).cutMat (I.datum.adjoinWire A.W).root = 0)) ∧
            ∀ {d : ℕ} (code : (I.datum.adjoinWire A.W).Perms ↪ Fin d) (hrd : ∀ a, (I.datum.adjoinWire A.W).readerCount a ≤ d),
              (tp code).run ((wembExpr A.W (Bend.readAll t₀)).tokens,
                  Expr.encode code hrd (wembExpr A.W (Bend.readAll t₀)) (wembLabels A.W (Bend.readAll t₀) ℓ)) =
                ((S.pieceWordAt pa ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹), bl), (b, s))

/-- **The form of one entry at every cut gives it for every tree map** (Theorem 15.20): the input of a tree map of top
label one into the string of an input with natural letter caps passes the gate, is read and lies in the domain; the
blocks without positions are dropped (`FormAt.clusterBlocks`). -/
theorem EntryRouteClassInputs.FormAtEveryCutPrinted.everyTreeMap {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} {A : EntryRouteClassInputs I hatoms}
    {c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K} (h : EntryRouteClassInputs.FormAtEveryCutPrinted A c₀) :
    EntryRouteClassInputs.FormAtEveryTreeMap A c₀ := by
  classical
  obtain ⟨ι, hfin, vec, hvec, hall⟩ := h
  refine ⟨ι, hfin, vec, hvec, fun e => ?_⟩
  obtain ⟨g, e', S, K, hK, ρ, pa, ov, sc, hee, hc, hρ, hx⟩ := hall e
  let BL := listBitEncoding (prodBitEncoding (finBitEncoding S.blockCount) (listBitEncoding natBitEncoding))
  choose cl hcl using fun (d : ℕ) (code : (I.datum.adjoinWire A.W).Perms ↪ Fin d) =>
    exists_closeProgram (R := I.datum) A.W I.dual_dual I.laws code
  let ovF := @fun d (code : (I.datum.adjoinWire A.W).Perms ↪ Fin d) => ((projectFirst _ _).comp (ov code)).fanout
      ((clusterBlocksProgram S.blockCount).comp ((projectFirst BL BL).comp ((projectSecond _ _).comp (ov code))))
  refine ⟨g, e', S, K, hK, ρ, pa, @fun d code => ((ovF d code).comp (cl d code)).fanout
      ((projectFirst _ _).comp ((sc code).comp (cl d code))), hee, hc, hρ, fun x₀ hx₀ t₀ ht₀ ℓ h1 => ?_⟩
  have h1' : (I.datum.adjoinWire A.W).topLabel (treeMapInput A.W x₀ t₀ ht₀ ℓ).tree
      (treeMapInput A.W x₀ t₀ ht₀ ℓ).treeLabels = 1 :=
    (topLabel_wembExpr A.W (Bend.readAll t₀) ℓ).trans h1
  have hx₀' := capsBase_letterCapInput (R := I.datum) I.dual_dual I.laws x₀ hx₀
  obtain ⟨hU, blT, blC, bT, bC, sT, sC, -, hFT, hpT, hprT, hPT, hsT, hzT, -, -, -, -, -, hpr⟩ :=
    hx (treeMapInput A.W (capsBase (R := I.datum) I.dual_dual I.laws x₀ hx₀) t₀ ht₀ ℓ) (treeMapInput_gate A.W (capsBase (R := I.datum) I.dual_dual I.laws x₀ hx₀) t₀ ht₀ ℓ h1)
      (treeMapInput_isRead A.W (capsBase (R := I.datum) I.dual_dual I.laws x₀ hx₀) t₀ ht₀ ℓ) (treeMapInput_dom A.W (capsBase (R := I.datum) I.dual_dual I.laws x₀ hx₀) t₀ ht₀ ℓ hx₀')
  refine ⟨hU, clusterBlocks blT, bT, sT, fun y hy hs => pieceWordAt_eq_of_readSlot S pa hy.symm fun q hq => hs q (hy ▸ hq), hprT,
    hFT.clusterBlocks, by rw [map_snd_clusterBlocks, hpT]; rfl,
    treeVertices_positions_flat _ ((treeMapInput A.W x₀ t₀ ht₀ ℓ).moved g⁻¹).isTree _,
    PrintedScalar.clusterBlocks hFT hPT, hsT h1', hzT h1',
    @fun d code hrd => ?_⟩
  set x := treeMapInput A.W (capsBase (R := I.datum) I.dual_dual I.laws x₀ hx₀) t₀ ht₀ ℓ with hxdef
  have hlen : (Expr.encode code hrd x.expr x.labels).length = Expr.arity x.expr := Expr.length_encode code hrd _ _
  let z : Fin (Expr.arity x.expr) → Fin d := fun i => (Expr.encode code hrd x.expr x.labels)[i.val]'(by rw [hlen]; exact i.2)
  have hz' : List.ofFn z = Expr.encode code hrd x.expr x.labels := by
    apply List.ext_getElem (by rw [List.length_ofFn, hlen])
    intro i h1 h2
    simp [z]
  have hz : Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) := by
    rw [hz', ← List.append_nil (Expr.encode code hrd x.expr x.labels), Expr.decode_encode]
  obtain ⟨hov, hsc⟩ := hpr code hrd z hz
  rw [hz'] at hov hsc
  have hcl' := hcl d code hrd x₀ hx₀ t₀ ht₀ ℓ
  rw [Program.fanout_run]
  erw [Program.comp_run, Program.comp_run, Program.comp_run, hcl']
  rw [← hxdef, Program.fanout_run]
  erw [Program.comp_run, Program.comp_run, Program.comp_run, Program.comp_run, hov, clusterBlocksProgram_run, hsc]
  erw [Program.comp_run, hov]
  rfl

/-- **Theorem 15.20 for every tree map**: `EntryRouteClassInputs.FormAtEveryTreeMap` holds at every atom `c₀` of the
scalars passing the embedded letters read as one, when the datum with the wire adjoined has the snake identities and
standard bends and the datum has the root scalar law. -/
theorem EntryRouteClassInputs.entryForm_everyTreeMap {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    {c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K}
    (hc₀ : ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) (hs : (I.datum.adjoinWire A.W).Snake)
    (hb : (I.datum.adjoinWire A.W).StandardBends) (hRS : I.datum.RootScalarAt I.laws) :
    EntryRouteClassInputs.FormAtEveryTreeMap A c₀ :=
  (EntryRouteClassInputs.entryForm_atEveryCut_printed A hc₀ hζ hs hb hRS).everyTreeMap

/-- **Theorem 15.20 for every tree map, at every record frame**: at every record frame of the codes of the verification
component, the fused record inputs `I` have inputs `A` of the route at the class corners and an atom `c₀` of the
scalars passing the embedded letters read as one, and at every such atom the form of one entry holds for every tree
map into the string of every input with natural letter caps, at every cut, with one finite list and the printer
(`EntryRouteClassInputs.FormAtEveryTreeMap`). -/
theorem entryForm_everyTreeMap {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (N : FrobNewCodes S) (Np : N.Placement) (hN : RNatCodes cell Np)
    {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (SymPlGH.Even.Record.pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
    (E : X.ExtendedReaders) {q' : ℕ}
    (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
    (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q')
    (hF : RNatFrameFacts cell Np R' (cell.cellFrameSlot N Cd false cell.lastSlotL)
      (cell.cellFrameSlot N Cd true cell.lastSlotR) X E CL PF) :
    let I := X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws
    ∃ A : EntryRouteClassInputs I hF.atoms,
      (∃ c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K,
        ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ ∧
          ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) ∧
      ∀ (c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K),
        ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ →
        ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1 → EntryRouteClassInputs.FormAtEveryTreeMap A c₀ := by
  intro I
  obtain ⟨A, hex, hall⟩ := entryForm_atEveryCut_printed C hs finite roots pair S cell N Np hN R' X E CL PF hF
  exact ⟨A, hex, fun c₀ hc₀ hζ => (hall c₀ hc₀ hζ).everyTreeMap⟩

end Route

end SymPlGH.Paper.EntryForm

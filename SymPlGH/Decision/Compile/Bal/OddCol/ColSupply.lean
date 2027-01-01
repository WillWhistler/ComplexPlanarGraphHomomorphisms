module

public import SymPlGH.Decision.Compile.Bal.OddCol.ColIdsRow
public import SymPlGH.Decision.Compile.Bal.OrdPal.RowLayout

/-!
# The column part of the supply of the sorted odd branch

Section 43 with Theorem 44.2, Section 44 and Theorem 45.2, completeness direction.
At a skeleton whose declared slots are those of the odd branch (`oddDecl`), a column table in the flat reading of
balanced data that reads the letters of the shape as the realization of the corner does and the outer letters of a
grading part as further letters (`ExtFacts`) gives the column part of a certificate with bridges: the appended slots
`colTl` after the skeleton, padded to an index `N₀` after which the slots of the grading part follow, with the action
slots of its outer letters holding the flat actions of the data (`OuterSlots`); the layout `colLay` computed at the
skeleton with the outer letters; and the further identities `colEx`. At every completion (`colSupply`):

* the shape reads the layout, and the column checks at the column shape pass: the core checks of the column form
  with the palette and the pull back of the branch, the checks of the branch, the checks of the symmetric part of
  the shape, the size identities, and the further identities of the branch are listed;
* the header and the further identities of the column part hold.

The proof reads the completion with the outer letters in the balanced data (`balFacts_completion`: `BalFacts`),
places the declared and appended slots, and evaluates the identities there (`idOK_colEx`); the layout and the
identities computed at the skeleton are those of the column shape (`SameFrame`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram SymPlGH.Decision.Spaces
open SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Cols SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Compile.Bal.RowsTok SymPlGH.Decision.Compile.Bal.RowsEnc SymPlGH.Decision.Compile.Bal.RowsRd
open SymPlGH.Decision.Branch SymPlGH.Decision.Run SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Pair (BalObj BimFunctor)
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Bounded

universe u v

/-- The flat left actions of balanced data on a letter are boxed in its size. -/
theorem boxed_fL_bal (Db : BalData) (c i : ℕ) : Boxed (Db.dimU c) (Db.dimU c) (Db.fL [c] i) := by
  show Boxed _ _ (Db.flatL (leafW c) i)
  unfold BalData.flatL
  split
  · have h := boxed_matE (Db.bnum (leafW c)) (Db.bnum (leafW c))
      (BalObj.bL Db.A (leafW c) (Db.F.b ⟨i, by assumption⟩))
    have hs : szL Db.dimU (wflatU (leafW c)) = Db.dimU c := by rw [wflatU_leafW, BalData.szL_single]
    intro a b hab
    exact h a b (by rw [hs]; exact hab)
  · exact fun _ _ _ => rfl

/-- The flat right actions of balanced data on a letter are boxed in its size. -/
theorem boxed_fR_bal (Db : BalData) (c i : ℕ) : Boxed (Db.dimU c) (Db.dimU c) (Db.fR [c] i) := by
  show Boxed _ _ (Db.flatR (leafW c) i)
  unfold BalData.flatR
  split
  · have h := boxed_matE (Db.bnum (leafW c)) (Db.bnum (leafW c))
      (BalObj.bR Db.A (leafW c) (MulOpposite.op (Db.F.b ⟨i, by assumption⟩)))
    have hs : szL Db.dimU (wflatU (leafW c)) = Db.dimU c := by rw [wflatU_leafW, BalData.szL_single]
    intro a b hab
    exact h a b (by rw [hs]; exact hab)
  · exact fun _ _ _ => rfl

/-- **The outer action slots of a grading part** after the index `N₀` of the slots `gtl`: for every outer letter
(code `nT + 1 + m`) and every basis element of the reference, its left and right action slots are slots of `gtl` with
the size of the letter in the data and the flat actions of the data. -/
def OuterSlots (Db : BalData) (nT : ℕ) (g : GPart) (N₀ : ℕ) (gtl : List DSlot) : Prop :=
  ∀ m < g.outer.length, ∀ i < Db.F.k,
    (∃ j < gtl.length, (g.outer.getD m default).2.1.getD i 0 = N₀ + j ∧
      (gtl.getD j DSlot.empty).1 = Db.dimU (nT + 1 + m) ∧ (gtl.getD j DSlot.empty).2.1 = Db.dimU (nT + 1 + m) ∧
        (gtl.getD j DSlot.empty).2.2.2 = Db.fL [nT + 1 + m] i) ∧
    (∃ j < gtl.length, (g.outer.getD m default).2.2.getD i 0 = N₀ + j ∧
      (gtl.getD j DSlot.empty).1 = Db.dimU (nT + 1 + m) ∧ (gtl.getD j DSlot.empty).2.1 = Db.dimU (nT + 1 + m) ∧
        (gtl.getD j DSlot.empty).2.2.2 = Db.fR [nT + 1 + m] i)

/-! ### The checks of the layout -/

section Checks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : MonoidalDagger C} {r : FlatCat d} {eta : FM} {cc : CycCode} [NeZero cc.2.2.1] {cL : Bool → ℕ}
  {iota : OddSort (2 ^ (cc.1 + 1)) → FM} (T : FlatTab r eta cc cL iota) {f s' : Shape} {N k : ℕ}

/-- A row of the table is a row of the layout. -/
theorem hasRowC_rowLhs {dd : RowD} (hdd : dd ∈ T.rows) :
    hasRowC (colLay T f N k) (rowLhs f N k cc cL T.cols dd).1 (rowLhs f N k cc cL T.cols dd).2 = true := by
  obtain ⟨i, hi⟩ : ∃ i, (dd, i) ∈ T.rows.zipIdx := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hdd
    exact ⟨i, List.mem_zipIdx_iff_getElem?.2 (by simp [List.getElem?_eq_getElem hi])⟩
  unfold hasRowC
  refine List.any_eq_true.2 ⟨_, List.mem_map.2 ⟨(dd, i), hi, rfl⟩, ?_⟩
  simp

/-- The join of every two columns is a listed row. -/
theorem mem_rows_join {a b : ℕ} (ha : a < T.cols.length) (hb : b < T.cols.length) :
    (Sum.inr (Sum.inl (a, b)) : RowD) ∈ T.rows := by
  simp only [FlatTab.rows, rowDs, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inr ⟨a, ha, b, hb, rfl⟩))

/-- The bend of every column by each cup is a listed row. -/
theorem mem_rows_bend (y : Bool) {a : ℕ} (ha : a < T.cols.length) :
    (Sum.inr (Sum.inr (Sum.inl (y, a))) : RowD) ∈ T.rows := by
  simp only [FlatTab.rows, rowDs, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  refine Or.inl (Or.inr ⟨y, by cases y <;> simp, a, ha, rfl⟩)

/-- Every leaf entry is a listed row. -/
theorem mem_rows_leaf {l : ℕ} (hl : l < (oddLeafD cc).length) :
    (Sum.inr (Sum.inr (Sum.inr l)) : RowD) ∈ T.rows := by
  simp only [FlatTab.rows, rowDs, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inr ⟨l, hl, rfl⟩

/-- **The tested word of the layout of the column part**: `2 · 2^(t+1)` letters `W`. -/
theorem toRows_colLay : (colLay T f N k).toRows.2.2.1 = List.replicate (2 * 2 ^ (cc.1 + 1)) (cL false) := by
  show litCodes (litLC cL N k) (List.replicate (2 * 2 ^ (cc.1 + 1)) 0) = _
  have h := litCodes_litLC cL N k (List.replicate (2 * 2 ^ (cc.1 + 1)) false)
  rw [List.map_replicate, List.map_replicate] at h
  exact h

variable (hfr : SameFrame s' f)
include hfr

/-- **The required rows are listed** (`rowsOKC`). -/
theorem rowsOKC_colLay : rowsOKC s' (colLay T f N k) = true := by
  simp only [rowsOKC, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨?_, fun a ha b hb => ?_⟩, fun cu hcu a ha => ?_⟩
  · have h := hasRowC_rowLhs T (f := f) (N := N) (k := k) (dd := Sum.inl ())
      (by simp [FlatTab.rows, rowDs])
    simpa [rowLhs, colLay] using h
  · obtain ⟨i, hi, rfl⟩ := mem_layColsC ha
    obtain ⟨j, hj, rfl⟩ := mem_layColsC hb
    have h := hasRowC_rowLhs T (f := f) (N := N) (k := k) (mem_rows_join T hi hj)
    simp only [rowLhs, getD_layColsC hi, getD_layColsC hj] at h
    rw [hfr.joinLhsC]
    exact h
  · obtain ⟨i, hi, rfl⟩ := mem_layColsC ha
    have hcu' : ∃ y, cu = cupOf cc y := by
      simp only [colLay, cupsC, List.mem_cons, List.mem_nil_iff, or_false] at hcu
      rcases hcu with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    obtain ⟨y, rfl⟩ := hcu'
    have h := hasRowC_rowLhs T (f := f) (N := N) (k := k) (mem_rows_bend T y hi)
    simp only [rowLhs, getD_layColsC hi] at h
    rw [hfr.bendLhsC]
    exact h

/-- **The leaf rows are listed** (`leafOKC`). -/
theorem leafOKC_colLay : leafOKC s' (colLay T f N k) (oddLeafD cc) = true := by
  simp only [leafOKC, List.all_eq_true]
  intro kw hkw
  obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hkw
  have h := hasRowC_rowLhs T (f := f) (N := N) (k := k) (mem_rows_leaf T hl)
  simp only [rowLhs, List.getD_eq_getElem _ _ hl] at h
  rw [hfr.leafLhsC]
  exact h

omit hfr in
/-- **The terms of the layout are typed at the column shape** (`termsOKC`): the original generators are read off
the terms. -/
theorem termsOKC_colShape {S : Shape} {g : GPart} {lay : ColsLayout}
    (h : ∀ r ∈ lay.2.2.2.2, ∀ t ∈ r.2.2, ∃ a ∈ lay.2.1, a.1 = t.2) : termsOKC (colShape S g lay) lay = true := by
  simp only [termsOKC, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  intro r hr t ht
  obtain ⟨a, ha, hat⟩ := h r hr t ht
  refine ⟨a, ha, hat, (a.2, r.2.1, t.1), ?_, ⟨rfl, rfl⟩, rfl⟩
  show (a.2, r.2.1, t.1) ∈ origGens lay
  unfold origGens
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨r, hr, List.mem_flatMap.2 ⟨t, ht,
    List.mem_flatMap.2 ⟨a, ha, ?_⟩⟩⟩)
  simp [hat]

omit hfr in
/-- **The images are generators of the column shape and the cups have images** (`gensOKC`). -/
theorem gensOKC_colShape {S : Shape} {g : GPart} {lay : ColsLayout}
    (h : ∀ cu ∈ lay.1.2.2.1, ∃ im ∈ lay.2.2.2.1, im.2.1 = cu.1 ∧ im.2.2.1 = [] ∧ im.2.2.2 = [cu.2.1, cu.2.2]) :
    gensOKC (colShape S g lay) lay = true := by
  simp only [gensOKC, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  refine ⟨fun im him => ⟨(litCodes lay.1.2.2.2.2 im.2.2.1, litCodes lay.1.2.2.2.2 im.2.2.2, im.1), ?_, ⟨rfl, rfl⟩,
    rfl⟩, fun cu hcu => ?_⟩
  · exact List.mem_append_right _ (List.mem_map.2 ⟨im, him, rfl⟩)
  · obtain ⟨im, him, h1, h2, h3⟩ := h cu hcu
    exact ⟨im, him, ⟨h1, h2⟩, h3⟩

omit hfr in
/-- Every term of every row of the column layout refers to a listed column. -/
theorem terms_colLay : ∀ rr ∈ (colLay T f N k).2.2.2.2, ∀ t ∈ rr.2.2, ∃ a ∈ (colLay T f N k).2.1, a.1 = t.2 := by
  intro rr hr t ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ht
  obtain ⟨hi, hx⟩ := List.mem_zipIdx' hp
  have hj' := List.mem_range.1 hj
  have hmem : p.1 ∈ T.rows := by rw [hx]; exact List.getElem_mem hi
  have hc : (T.rowT p.1 j).2 < T.cols.length := by
    rcases mem_rowDs hmem with h | ⟨a, b, ha, hb, h⟩ | ⟨y, a, ha, h⟩ | ⟨l, -, h⟩ <;> rw [h]
    · exact (T.empty_typed j hj').1
    · exact (T.join_typed a ha b hb j hj').1
    · exact (T.bend_typed y a ha j hj').1
    · exact (T.leaf_typed _ j hj').1
  refine ⟨(N + k + 6 + (T.rowT p.1 j).2, (T.cols.getD (T.rowT p.1 j).2 ([], 0)).1), ?_, rfl⟩
  unfold colLay layColsC
  refine List.mem_map.2 ⟨(T.cols[(T.rowT p.1 j).2], (T.rowT p.1 j).2), List.mem_zipIdx_iff_getElem?.2 ?_, ?_⟩
  · simp [List.getElem?_eq_getElem hc]
  · simp [List.getElem?_eq_getElem hc]

omit hfr in
/-- Every cup of the column layout has a listed image with the empty left side and the two literals
    of the cup. -/
theorem cups_colLay : ∀ cu ∈ (colLay T f N k).1.2.2.1, ∃ im ∈ (colLay T f N k).2.2.2.1,
    im.2.1 = cu.1 ∧ im.2.2.1 = [] ∧ im.2.2.2 = [cu.2.1, cu.2.2] := by
  intro cu hcu
  simp only [colLay, cupsC, List.mem_cons, List.mem_nil_iff, or_false] at hcu
  rcases hcu with rfl | rfl
  · exact ⟨(N + k + 4, 1, [], [0, 1]), by simp [colLay], rfl, rfl, rfl⟩
  · exact ⟨(N + k + 5, 2 ^ (cc.1 + 1) - 1, [], [1, 0]), by simp [colLay], rfl, rfl, rfl⟩

/-- **The checks of the odd branch on the layout pass** (`oddColsCheck`). -/
theorem oddColsCheck_colLay : oddColsCheck cc s' (colLay T f N k) = true := by
  unfold oddColsCheck
  rw [leafOKC_colLay T hfr]
  simp [oddCupsOK, cupListed, oddSortsOK, oddTestedOK, colLay, cupsC, litLC]

omit hfr in
/-- **The codes of the layout are codes of letters** (`codesOKC`). -/
theorem codesOKC_colLay (hc_l : ∀ b, cL b ≠ 0 ∧ cL b ≤ s'.dims.length)
    (hcols : ∀ a ∈ T.cols, ∀ c ∈ a.1, c ≠ 0 ∧ c ≤ s'.dims.length) : codesOKC s' (colLay T f N k) = true := by
  unfold codesOKC
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨fun c hc => ?_, fun x hx => ?_⟩
  · rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨a, ha, hca⟩ := List.mem_flatMap.1 hc
      obtain ⟨i, hi, rfl⟩ := mem_layColsC ha
      exact hcols _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi) c hca
    · obtain ⟨x, hx, hcx⟩ := List.mem_flatMap.1 hc
      simp only [colLay, litLC, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl
      · rw [List.mem_singleton.1 hcx]; exact hc_l false
      · rw [List.mem_singleton.1 hcx]; exact hc_l true
  · simp only [colLay, litLC, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl <;> simp

end Checks

/-- **The palette comes first** at a shape whose declared slots are those of the odd branch. -/
theorem palOK_oddDecl {cc : CycCode} [NeZero cc.2.2.1] {iota : OddSort (2 ^ (cc.1 + 1)) → FM} {S : Shape}
    {A : ℕ → FM} (h : S.SlotsAt A 0 (oddDecl cc iota)) : palOK (oddPal cc) S.view = true := by
  unfold palOK
  rw [decide_eq_true_eq]
  show Encodable.encode (S.mats.take (oddPal cc).length) = _
  congr 1
  have hlenP : (oddPal cc).length = (oddGens cc).length := by simp [oddPal]
  have hent : ∀ j (hj : j < (oddPal cc).length), S.mats.getD j (0, 0, none) =
      ((oddPal cc)[j].1, (oddPal cc)[j].2.1, some (oddPal cc)[j].2.2) := fun j hj => by
    have hj' : j < (oddDecl cc iota).length := by rw [length_oddDecl]; omega
    have := (h j hj').1
    rw [Nat.zero_add] at this
    rw [this]
    have hjp : j < (oddPalSlots cc).length := by rw [length_oddPalSlots]; omega
    have e1 : (oddDecl cc iota)[j] = (oddPalSlots cc)[j] := by
      unfold oddDecl
      exact List.getElem_append_left hjp
    rw [e1]
    simp [oddPalSlots, DSlot.entry]
  have hlen : (oddPal cc).length ≤ S.mats.length := by
    by_contra hlt
    have := hent S.mats.length (Nat.lt_of_not_le hlt)
    rw [List.getD_eq_default _ _ le_rfl] at this
    simp at this
  apply List.ext_getElem
  · simpa using hlen
  · intro j h1 h2
    have hj : j < (oddPal cc).length := by simpa using h2
    have e := hent j hj
    rw [List.getD_eq_getElem _ _ (lt_of_lt_of_le hj hlen)] at e
    rw [List.getElem_take, e, List.getElem_map]

section Supply

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) {z : C} (hz : 𝟙 z = 0)

/-- **Balanced data reading the letters of a realized shape and the outer letters of a grading part**: the
reference of the realization, the sizes of the letters of the shape and of the outer letters, and the flat actions of
the realization at the codes of the shape. -/
structure ExtFacts (Db : BalData) (g : GPart) : Prop where
  kdim : Db.F.k = F.k
  dim : ∀ g', Db.dim g' = (bimDims G R D z ++ g.outer.map (·.1)).getD g' 0
  lact : ∀ c ≤ (bimDims G R D z).length, ∀ i, Db.fL [c] i = (bimBal G R D hz).fL [c] i
  ract : ∀ c ≤ (bimDims G R D z).length, ∀ i, Db.fR [c] i = (bimBal G R D hz).fR [c] i

variable {G R D hz} {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)} {s₀ : Shape} {A₀ : ℕ → FM}

/-- The letter of the `m`-th outer letter in the balanced data has its listed dimension. -/
theorem ExtFacts.dimU {Db : BalData} {g : GPart} (hD : ExtFacts G R D hz Db g) {m : ℕ} (hm : m < g.outer.length) :
    Db.dimU ((bimDims G R D z).length + 1 + m) = (g.outer.getD m default).1 := by
  rw [show (bimDims G R D z).length + 1 + m = (bimDims G R D z).length + m + 1 by omega, BalData.dimU_succ, hD.dim,
    List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by simpa using hm), List.getD_eq_getElem _ _ hm, List.getElem_map]

/-- **A completion with the outer letters is read in the balanced data**: its sizes, reference and action slots are
those of the data, at the codes of the shape through the realization of the corner and at the outer codes through
the outer action slots. -/
theorem balFacts_completion (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) {Db : BalData}
    {g : GPart} (hD : ExtFacts G R D hz Db g) {pre : List DSlot} {N₀ : ℕ} (hN : s₀.mats.length + pre.length ≤ N₀)
    {gtl : List DSlot} (hout : OuterSlots Db (bimDims G R D z).length g N₀ gtl) (ex : List (List MTok × List MTok)) :
    BalFacts Db ((s₀.extend (padSlots s₀.mats.length N₀ pre gtl) ex).fillUniv.withOuter g.outer)
      (s₀.extendA A₀ (padSlots s₀.mats.length N₀ pre gtl)) := by
  set tl := padSlots s₀.mats.length N₀ pre gtl with htl
  set S := (s₀.extend tl ex).fillUniv with hS
  have hR := hF.real_shape tl ex
  have hSd : S.dims = bimDims G R D z := hF.dims
  have hSk : S.kdim = F.k := hF.kdim
  have hnT : S.dims.length = (bimDims G R D z).length := by rw [hSd]
  -- the outer slots of the completion
  have hslot : ∀ j < gtl.length, S.rows (N₀ + j) = (gtl.getD j DSlot.empty).1 ∧
      S.cols (N₀ + j) = (gtl.getD j DSlot.empty).2.1 ∧
      (Boxed (gtl.getD j DSlot.empty).1 (gtl.getD j DSlot.empty).2.1 (gtl.getD j DSlot.empty).2.2.2 →
        S.mat (s₀.extendA A₀ tl) (N₀ + j) = (gtl.getD j DSlot.empty).2.2.2) := by
    intro j hj
    rw [List.getD_eq_getElem _ _ hj]
    refine ⟨Shape.rows_extend_padSlots s₀ ex gtl hN hj, Shape.cols_extend_padSlots s₀ ex gtl hN hj, fun hb => ?_⟩
    exact Shape.mat_extend_padSlots s₀ ex A₀ gtl hN hj hb
  -- the actions at every code
  have hact : ∀ (L : Bool), ∀ c, ∀ i < (S.withOuter g.outer).kdim,
      (if L then Db.fL [c] i else Db.fR [c] i) = fbox ((S.withOuter g.outer).cdim c) ((S.withOuter g.outer).cdim c)
        ((S.withOuter g.outer).mat (s₀.extendA A₀ tl)
          (if L then (S.withOuter g.outer).actLIdx c i else (S.withOuter g.outer).actRIdx c i)) := by
    intro L c i hi
    have hi' : i < F.k := by rw [← hSk]; exact hi
    by_cases hc : c ≤ S.dims.length
    · rw [Shape.withOuter_cdim S g.outer hc, Shape.withOuter_mat]
      cases L
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Shape.withOuter_actRIdx S g.outer hc, hD.ract c (by rw [← hnT]; exact hc), hR.fR_eq c hi]
      · simp only [↓reduceIte]
        rw [Shape.withOuter_actLIdx S g.outer hc, hD.lact c (by rw [← hnT]; exact hc), hR.fL_eq c hi]
    · by_cases hc' : c ≤ S.dims.length + g.outer.length
      · obtain ⟨m, rfl⟩ : ∃ m, c = S.dims.length + 1 + m := ⟨c - S.dims.length - 1, by omega⟩
        have hm : m < g.outer.length := by omega
        have hdU := hD.dimU hm
        rw [← hnT] at hdU
        rw [Shape.withOuter_cdim_outer S g.outer hm, Shape.withOuter_mat]
        obtain ⟨⟨jL, hjL, eL, rL, cL', mL⟩, ⟨jR, hjR, eR, rR, cR', mR⟩⟩ := hout m hm i (by rw [hD.kdim]; exact hi')
        rw [← hnT] at rL cL' mL rR cR' mR
        cases L
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Shape.withOuter_actRIdx_outer S g.outer hm, eR]
          obtain ⟨-, -, hm'⟩ := hslot jR hjR
          rw [hm' (by rw [rR, cR', mR]; exact boxed_fR_bal Db _ i), mR, ← hdU,
            fbox_of_boxed (boxed_fR_bal Db _ i)]
        · simp only [↓reduceIte]
          rw [Shape.withOuter_actLIdx_outer S g.outer hm, eL]
          obtain ⟨-, -, hm'⟩ := hslot jL hjL
          rw [hm' (by rw [rL, cL', mL]; exact boxed_fL_bal Db _ i), mL, ← hdU,
            fbox_of_boxed (boxed_fL_bal Db _ i)]
      · have h0 : (S.withOuter g.outer).cdim c = 0 := by
          have hc0 : c ≠ 0 := by omega
          simp only [Shape.cdim, Shape.dim, Shape.withOuter_dims, hc0, ↓reduceIte]
          exact List.getD_eq_default _ _ (by simp; omega)
        have h0' : Db.dimU c = 0 := by
          rcases c with _ | c
          · omega
          · show Db.dim c = 0
            rw [hD.dim, List.getD_eq_default _ _ (by simp; omega)]
        rw [h0]
        cases L
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hb := boxed_fR_bal Db c i
          rw [h0'] at hb
          exact fbox_zero_of_boxed hb _
        · simp only [↓reduceIte]
          have hb := boxed_fL_bal Db c i
          rw [h0'] at hb
          exact fbox_zero_of_boxed hb _
  refine ⟨hD.kdim.trans hSk.symm, by show 0 < S.kdim; rw [hSk]; exact hk, fun g' => ?_,
    fun c i hi => by simpa using hact true c i hi, fun c i hi => by simpa using hact false c i hi, ?_⟩
  · rw [hD.dim g']
    show _ = (S.dims ++ g.outer.map (·.1)).getD g' 0
    rw [hSd]
  · intro c hc i hi
    have hi' : i < F.k := by rw [← hSk]; exact hi
    by_cases hcs : c ≤ S.dims.length
    · have h := hF.actSz_extend tl ex (c := c) (by rw [← hF.dims] at hnT; exact hcs) i hi
      rw [Shape.withOuter_actLIdx S g.outer hcs, Shape.withOuter_actRIdx S g.outer hcs,
        Shape.withOuter_cdim S g.outer hcs]
      exact h
    · obtain ⟨m, rfl⟩ : ∃ m, c = S.dims.length + 1 + m := ⟨c - S.dims.length - 1, by omega⟩
      have hm : m < g.outer.length := by
        simp only [Shape.withOuter_dims, List.length_append, List.length_map] at hc; omega
      have hdU := hD.dimU hm
      rw [← hnT] at hdU
      obtain ⟨⟨jL, hjL, eL, rL, cL', -⟩, ⟨jR, hjR, eR, rR, cR', -⟩⟩ := hout m hm i (by rw [hD.kdim]; exact hi')
      rw [← hnT] at rL cL' rR cR'
      rw [Shape.withOuter_actLIdx_outer S g.outer hm, Shape.withOuter_actRIdx_outer S g.outer hm, eL, eR,
        Shape.withOuter_cdim_outer S g.outer hm]
      obtain ⟨r1, c1, -⟩ := hslot jL hjL
      obtain ⟨r2, c2, -⟩ := hslot jR hjR
      exact ⟨r1.trans (rL.trans hdU), c1.trans (cL'.trans hdU), r2.trans (rR.trans hdU), c2.trans (cR'.trans hdU)⟩

/-- **The checks of the symmetric part of a completion pass** (`blkShapeOK`). -/
theorem blkShapeOK_completion (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (tl : List DSlot)
    (ex : List (List MTok × List MTok)) : blkShapeOK (s₀.extend tl ex).fillUniv = true := by
  simp only [blkShapeOK, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨Shape.univB_fillUniv _, (Shape.symOKb_iff _).2 (hF.symShapeOK_extend tl ex)⟩, ?_⟩, ?_⟩
  · show 0 < s₀.kdim
    rw [hF.kdim]; exact hk
  · show s₀.nsym ≤ s₀.dims.length
    rw [hF.nsym, hF.dims]
    simp [bimDims]

/-- Slots placed in a shape stay placed in its extensions. -/
theorem slotsAt_extend_left {s : Shape} {A : ℕ → FM} {r : ℕ} {ds : List DSlot} (h : s.SlotsAt A r ds)
    (hlen : r + ds.length ≤ s.mats.length) (tl : List DSlot) (extra : List (List MTok × List MTok)) :
    (s.extend tl extra).fillUniv.SlotsAt (s.extendA A tl) r ds := by
  intro j hj
  have hk : r + j < s.mats.length := by omega
  refine ⟨?_, ?_⟩
  · show (s.mats ++ tl.map DSlot.entry).getD (r + j) (0, 0, none) = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]
    exact (h j hj).1
  · rw [Shape.extendA_lt s tl A hk]
    exact (h j hj).2

/-- A slot list whose entries are not the default entry fits in the matrices of a shape holding it. -/
alias slotsAt_len := SymPlGH.Decision.Compile.Bal.OrdPal.slotsAt_length_le

/-- **The checks of the column part at a completion** (the column-form checks of `oddRVbrg` other than the
decoding): the shape reads the layout; at the column shape the core checks of the column form with the palette and
the pull back of the branch and the checks of the branch pass; the symmetric part of the shape passes its checks;
the size identities of the column shape and the further identities of the branch are listed. -/
structure ColPass (cc : CycCode) [NeZero cc.2.2.1] (S : Shape) (g : GPart) (lay : ColsLayout) : Prop where
  layout : S.layout ColsLayout = some lay
  core : colsCore (colShape S g lay) lay (oddPal cc) (oddPull cc) = true
  check : oddColsCheck cc (colShape S g lay) lay = true
  shape : blkShapeOK S = true
  size : blkSzOK (colShape S g lay) lay = true
  more : (oddMore cc (colShape S g lay) lay).all (fun e => memE e S.extra) = true

/-- The layout of the column part at a skeleton and a grading part. -/
abbrev FlatTab.layAt {r : FlatCat d} {eta : FM} {cc : CycCode} [NeZero cc.2.2.1] {cL : Bool → ℕ}
    {iota : OddSort (2 ^ (cc.1 + 1)) → FM} (T : FlatTab r eta cc cL iota) (s₀ : Shape) (g : GPart) : ColsLayout :=
  colLay T (s₀.withOuter g.outer) s₀.mats.length s₀.kdim

/-- The appended slots of the column part followed by the slots `mid`, padded to `N₀`, followed by the slots
`gtl`. -/
abbrev FlatTab.tlAt {r : FlatCat d} {eta : FM} {cc : CycCode} [NeZero cc.2.2.1] {cL : Bool → ℕ}
    {iota : OddSort (2 ^ (cc.1 + 1)) → FM} (T : FlatTab r eta cc cL iota) (s₀ : Shape) (A₀ : ℕ → FM) (N₀ : ℕ)
    (mid gtl : List DSlot) : List DSlot :=
  padSlots s₀.mats.length N₀ (T.colTl s₀.kdim (s₀.trL A₀) ++ mid) gtl

/-- The header and the further identities of the column part. -/
abbrev FlatTab.exAt {r : FlatCat d} {eta : FM} {cc : CycCode} [NeZero cc.2.2.1] {cL : Bool → ℕ}
    {iota : OddSort (2 ^ (cc.1 + 1)) → FM} (T : FlatTab r eta cc cL iota) (s₀ : Shape) (g : GPart) :
    List (List MTok × List MTok) :=
  headerPair (Encodable.encode (T.layAt s₀ g)) :: colEx cc (s₀.withOuter g.outer) (T.layAt s₀ g)

/-- **The column part of the supply of the sorted odd branch** (Sections 43 and 44; Theorem 44.2): at a skeleton
whose declared slots are those of the odd branch, a column table in balanced data reading the letters of the shape
and the outer letters of a grading part, with valid codes and isometric encodings of the sorts, and slots `gtl` of
the grading part after `N₀` holding the outer actions, the completion by the appended slots `T.tlAt` (with any slots
`mid` after those of the column part) and the further identities `T.exAt` followed by any identities `gex` passes the
column checks, and the header and the further identities of the column part hold. -/
theorem colSupply {cc : CycCode} [NeZero cc.2.2.1] {iota : OddSort (2 ^ (cc.1 + 1)) → FM}
    (hF : SkelFacts G R D hz prm bnd (oddDecl cc iota) Gs s₀ A₀) (hk : 0 < F.k) {Db : BalData} {g : GPart}
    (hD : ExtFacts G R D hz Db g) {cL : Bool → ℕ}
    (hc_l : ∀ b, cL b ≠ 0 ∧ cL b ≤ (bimDims G R D z).length + g.outer.length)
    (T : FlatTab Db.flatCat (etaV Db.F) cc cL iota)
    (hcols : ∀ a ∈ T.cols, ∀ c ∈ a.1, c ≠ 0 ∧ c ≤ (bimDims G R D z).length + g.outer.length)
    (hiota : ∀ y, Boxed (litQ cc ^ sortK cc y) (litQ cc) (iota y))
    (hiso : ∀ y, fmul (litQ cc) (litQ cc ^ sortK cc y) (litQ cc) (fadj (litQ cc ^ sortK cc y) (litQ cc) (iota y))
      (iota y) = fid (litQ cc))
    {N₀ : ℕ} {mid : List DSlot} (hN : s₀.mats.length + (T.colTl s₀.kdim (s₀.trL A₀) ++ mid).length ≤ N₀)
    {gtl : List DSlot} (hout : OuterSlots Db (bimDims G R D z).length g N₀ gtl) (gex : List (List MTok × List MTok)) :
    ColPass cc (s₀.extend (T.tlAt s₀ A₀ N₀ mid gtl) (T.exAt s₀ g ++ gex)).fillUniv g (T.layAt s₀ g) ∧
      ∀ e ∈ T.exAt s₀ g, (s₀.extend (T.tlAt s₀ A₀ N₀ mid gtl) (T.exAt s₀ g ++ gex)).fillUniv.IdOK
        (s₀.extendA A₀ (T.tlAt s₀ A₀ N₀ mid gtl)) e := by
  set tl := T.tlAt s₀ A₀ N₀ mid gtl with htl
  set ex := T.exAt s₀ g ++ gex with hex
  set S := (s₀.extend tl ex).fillUniv with hS
  set A := s₀.extendA A₀ tl with hA
  have hB : BalFacts Db (S.withOuter g.outer) A := balFacts_completion hF hk hD hN hout ex
  have hfrW : SameFrame (S.withOuter g.outer) (s₀.withOuter g.outer) := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hfrC : SameFrame (colShape S g (T.layAt s₀ g)) (s₀.withOuter g.outer) := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hlenW : (S.withOuter g.outer).dims.length = (bimDims G R D z).length + g.outer.length := by
    show (S.dims ++ g.outer.map (·.1)).length = _
    rw [show S.dims = bimDims G R D z from hF.dims]
    simp
  have hcL' : ∀ b, cL b ≠ 0 ∧ cL b ≤ (S.withOuter g.outer).dims.length := by rw [hlenW]; exact hc_l
  have hcols' : ∀ a ∈ T.cols, ∀ c ∈ a.1, c ≠ 0 ∧ c ≤ (S.withOuter g.outer).dims.length := by
    rw [hlenW]; exact hcols
  -- the slots
  have hsl : (S.withOuter g.outer).SlotsAt A s₀.mats.length (T.colTl s₀.kdim (s₀.trL A₀)) := by
    have h := Shape.slotsAt_extend s₀ A₀ [] (T.colTl s₀.kdim (s₀.trL A₀))
      (mid ++ List.replicate (N₀ - s₀.mats.length - (T.colTl s₀.kdim (s₀.trL A₀) ++ mid).length) DSlot.empty ++ gtl)
      ex
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at h
    have e : T.colTl s₀.kdim (s₀.trL A₀) ++ (mid ++ List.replicate (N₀ - s₀.mats.length -
        (T.colTl s₀.kdim (s₀.trL A₀) ++ mid).length) DSlot.empty ++ gtl) = tl := by
      rw [htl]
      simp only [FlatTab.tlAt, padSlots, List.append_assoc]
    rw [e] at h
    exact h
  have hdecl : (S.withOuter g.outer).SlotsAt A 0 (oddDecl cc iota) := by
    have hne : oddDecl cc iota ≠ [] := List.ne_nil_of_length_pos (by rw [length_oddDecl]; positivity)
    have hent : ∀ x ∈ oddDecl cc iota, x.entry ≠ (0, 0, none) := by
      intro x hx
      unfold oddDecl at hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
        simp [DSlot.entry]
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
        simp only [DSlot.entry, ne_eq, Prod.mk.injEq, not_and]
        intro _ h
        exact absurd h (NeZero.ne _)
    have hd0 : s₀.SlotsAt A₀ 0 (oddDecl cc iota) := fun j hj => by simpa using hF.head j hj
    exact slotsAt_extend_left hd0 (slotsAt_len hd0 hne hent) tl ex
  have ht : ∀ i < (S.withOuter g.outer).kdim, s₀.trL A₀ i = (S.withOuter g.outer).trL A i := by
    intro i _
    have e : (S.withOuter g.outer).trL A i = S.trL A i := by
      unfold Shape.trL
      rw [Shape.withOuter_regL]
      rfl
    rw [e, hS, hA, hF.trL_extend tl ex i]
  have hids := idOK_colEx hB T hsl ht hcols' hcL' hdecl hiota hiso
  rw [hfrW.colLay T s₀.mats.length (S.withOuter g.outer).kdim,
    show (S.withOuter g.outer).kdim = s₀.kdim from rfl] at hids
  have hcodes : ∀ a ∈ (T.layAt s₀ g).2.1, ∀ c ∈ a.2, c ≠ 0 ∧ c ≤ (S.withOuter g.outer).dims.length := by
    intro a ha c hc
    obtain ⟨i, hi, rfl⟩ := mem_layColsC ha
    exact hcols' _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi) c hc
  have hXr : (T.layAt s₀ g).toRows.2.2.1 = List.replicate (2 * 2 ^ (cc.1 + 1)) (cL false) := toRows_colLay T
  have hX : ∀ c ∈ (T.layAt s₀ g).toRows.2.2.1, c ≠ 0 ∧ c ≤ (S.withOuter g.outer).dims.length := by
    rw [hXr]; intro c hc; rw [List.eq_of_mem_replicate hc]; exact hcL' false
  rw [hfrW.colEx cc hcodes hX] at hids
  have hmem : ∀ e ∈ colEx cc (s₀.withOuter g.outer) (T.layAt s₀ g), e ∈ S.extra :=
    fun e he => List.mem_cons_of_mem _ (List.mem_append_left _ he)
  have hcodesC : ∀ a ∈ (T.layAt s₀ g).2.1, ∀ c ∈ a.2, c ≠ 0 ∧ c ≤ (colShape S g (T.layAt s₀ g)).dims.length :=
    hcodes
  have hXC : ∀ c ∈ (T.layAt s₀ g).toRows.2.2.1, c ≠ 0 ∧ c ≤ (colShape S g (T.layAt s₀ g)).dims.length := hX
  refine ⟨⟨Shape.layout_of_extra (l := colEx cc (s₀.withOuter g.outer) (T.layAt s₀ g) ++ gex) rfl, ?_,
    oddColsCheck_colLay T hfrC, blkShapeOK_completion hF hk tl ex, ?_, ?_⟩, ?_⟩
  · -- the core checks
    have hbas : basisOK S.view (T.layAt s₀ g).toRows = true := by
      have h := Shape.basisOK_bool_extend s₀ ((T.tlRest s₀.kdim (s₀.trL A₀) ++ mid) ++
        List.replicate (N₀ - s₀.mats.length - (T.colTl s₀.kdim (s₀.trL A₀) ++ mid).length) DSlot.empty ++ gtl) ex
        (lay := (T.layAt s₀ g).toRows) rfl
      have e : basisSlots s₀.kdim ++ ((T.tlRest s₀.kdim (s₀.trL A₀) ++ mid) ++
          List.replicate (N₀ - s₀.mats.length - (T.colTl s₀.kdim (s₀.trL A₀) ++ mid).length) DSlot.empty ++ gtl) =
          tl := by
        rw [htl]
        simp only [FlatTab.tlAt, FlatTab.colTl, padSlots, List.append_assoc]
      rw [e] at h
      exact h
    simp only [colsCore, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨palOK_oddDecl (S := colShape S g (T.layAt s₀ g)) hdecl, codesOKC_colLay T hcL' hcols'⟩,
      rowsOKC_colLay T hfrC⟩, termsOKC_colShape (terms_colLay T)⟩, gensOKC_colShape (cups_colLay T)⟩, hbas⟩,
      fun e he => ?_⟩
    rw [hfrC.colIds] at he
    exact memE_of_mem' (hmem e (by simp only [colEx, List.mem_append]; exact Or.inl (Or.inl (Or.inl he))))
  · -- the size identities
    simp only [blkSzOK, List.all_eq_true]
    intro e he
    rw [hfrC.blkSz hcodesC, gl'_canonG hXC, hfrC.csz, ← gl'_canonG (s := s₀.withOuter g.outer) hX] at he
    refine memE_of_mem' (hmem e ?_)
    simp only [colEx, List.mem_append, List.mem_singleton] at he ⊢
    rcases he with he | he
    · exact Or.inl (Or.inr he)
    · exact Or.inr he
  · -- the identities of the branch
    simp only [List.all_eq_true]
    intro e he
    rw [hfrC.oddMore] at he
    exact memE_of_mem' (hmem e (by simp only [colEx, List.mem_append]; exact Or.inl (Or.inl (Or.inr he))))
  · -- the identities hold
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact Shape.idOK_headerPair _
    · exact hids e he

end Supply

end SymPlGH.Decision.Compile.Bal.OddCol

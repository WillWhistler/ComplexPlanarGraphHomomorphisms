module

public import SymPlGH.Paper.Section44WithinVB1Cut
public import SymPlGH.Decision.Compile.Bal.OddCol.SizeCol
public import SymPlGH.Paper.Section44RepresentativeDepth
public import SymPlGH.Paper.Section44PrintedPeriod

/-!
# Rule (VB1) at the completion of the cut table: the layout

Section 41.4, (VB1), on the layout of the column part of the completion of the proof of Theorem 44.4 (Table 45.bounds,
row 17): the basis, the cups, the literal letters, the images, the columns, the rows and their keys, the words and the
slots named by the layout.

* `colLay_*`: the clauses at the layout of any column table after `N` slots with `k` basis columns.
* `vb1Q_*`: the clauses at the completion.
* `reps_length_le_nRep`, `wd_length_le_lRep`: the representatives number at most `n_rep` and have at most `l_rep`
  letters (Theorem 44.4, Step 3).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents Matrix
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Cols
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Branch SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Paper.PrintedRows

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-! ### The layout of a column table -/

section GenLay

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : MonoidalDagger C} {r : FlatCat d} {eta : FM} {cc : CycCode} [NeZero cc.2.2.1] {cL : Bool → ℕ}
  {iota : OddSort (2 ^ (cc.1 + 1)) → FM} (T : FlatTab r eta cc cL iota) (f : Shape) (N k : ℕ)

/-- The layout has one column for each column of the table. -/
theorem colLay_cols_length : (colLay T f N k).2.1.length = T.cols.length := by
  simp [colLay, layColsC]

/-- The rows of the layout: the empty row, the join rows, the bend rows and the leaf rows. -/
theorem colLay_rows_length : (colLay T f N k).2.2.2.2.length =
    1 + T.cols.length * T.cols.length + 2 * T.cols.length + (oddLeafD cc).length := by
  simp only [colLay, colRows, List.length_map, List.length_zipIdx]
  exact length_rowDs _ _

/-- The column of every term of a row is a column of the table. -/
theorem rowT_lt {dd : RowD} (hdd : dd ∈ T.rows) {j : ℕ} (hj : j < T.M) : (T.rowT dd j).2 < T.cols.length := by
  rcases mem_rowDs hdd with h | ⟨a, b, ha, hb, h⟩ | ⟨y, a, ha, h⟩ | ⟨l, -, h⟩ <;> rw [h]
  · exact (T.empty_typed j hj).1
  · exact (T.join_typed a ha b hb j hj).1
  · exact (T.bend_typed y a ha j hj).1
  · exact (T.leaf_typed _ j hj).1

/-- **The terms of the rows**: `M` terms in every row, at the coefficient slots and the column slots. -/
theorem colLay_terms {L : ℕ} (hL : N + k + 6 + T.cols.length + T.rows.length * T.M ≤ L) :
    ∀ rr ∈ (colLay T f N k).2.2.2.2, rr.2.2.length = T.M ∧
      ∀ t ∈ rr.2.2, t.1 < L ∧ t.2 ∈ (colLay T f N k).2.1.map Prod.fst := by
  intro rr hr
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
  obtain ⟨hi, hx⟩ := List.mem_zipIdx' hp
  have hmem : p.1 ∈ T.rows := by rw [hx]; exact List.getElem_mem hi
  refine ⟨by simp, fun t ht => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ht
  have hj' := List.mem_range.1 hj
  have hc := rowT_lt T hmem hj'
  have hpM : (p.2 + 1) * T.M ≤ T.rows.length * T.M := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at hpM
  refine ⟨?_, ?_⟩
  · show N + k + 6 + T.cols.length + p.2 * T.M + j < L
    omega
  · refine List.mem_map.2 ⟨(N + k + 6 + (T.rowT p.1 j).2, (T.cols.getD (T.rowT p.1 j).2 ([], 0)).1), ?_, rfl⟩
    unfold colLay layColsC
    refine List.mem_map.2 ⟨(T.cols[(T.rowT p.1 j).2], (T.rowT p.1 j).2), List.mem_zipIdx_iff_getElem?.2 ?_, ?_⟩
    · simp [List.getElem?_eq_getElem hc]
    · simp [List.getElem?_eq_getElem hc]

/-- **The columns are at the column slots.** -/
theorem colLay_cols_lt : ∀ a ∈ (colLay T f N k).2.1, a.1 < N + k + 6 + T.cols.length := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := mem_layColsC ha
  show N + k + 6 + i < _
  omega

/-- **The slots named by the layout** are below a bound past the slots of the column part and the palette. -/
theorem colLay_laySlots_lt {L : ℕ} (hL : N + k + 6 + T.cols.length + T.rows.length * T.M ≤ L)
    (hP : 2 ^ (cc.1 + 1) ≤ L) : ∀ i ∈ laySlots (colLay T f N k), i < L := by
  have h2 : 2 ≤ 2 ^ (cc.1 + 1) := by
    have := Nat.one_lt_two_pow (n := cc.1 + 1) (by omega)
    omega
  have hT := colLay_terms T f N k hL
  have hC := colLay_cols_lt T f N k
  intro i hi
  unfold laySlots at hi
  simp only [List.mem_cons, List.mem_append] at hi
  rcases hi with rfl | rfl | ((((hc | hb) | hl) | hcol) | him) | hr
  · show N + k < L; omega
  · show N + k + 3 < L; omega
  · simp only [colLay, cupsC, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> omega
  · simp only [colLay, basIdx, List.mem_map, List.mem_range] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    omega
  · simp only [colLay, litLC, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> omega
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hcol
    have := hC a ha
    omega
  · simp only [colLay, List.flatMap_cons, List.flatMap_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.append_nil] at him
    rcases him with (rfl | rfl) | (rfl | rfl) <;> omega
  · obtain ⟨rr, hrr, ht⟩ := List.mem_flatMap.1 hr
    obtain ⟨t, ht2, rfl⟩ := List.mem_map.1 ht
    exact ((hT rr hrr).2 t ht2).1

/-- **The literal letters are single letters and the columns are words of letters** below a bound on the codes. -/
theorem colLay_words {Dm : ℕ} (hcL : ∀ b, cL b ≤ Dm) (hcols : ∀ a ∈ T.cols, ∀ c ∈ a.1, c ≤ Dm) :
    (∀ x ∈ (colLay T f N k).1.2.2.2.2, x.1.length = 1 ∧ ∀ c ∈ x.1, c ≤ Dm) ∧
      ∀ a ∈ (colLay T f N k).2.1, ∀ c ∈ a.2, c ≤ Dm := by
  refine ⟨fun x hx => ?_, fun a ha c hc => ?_⟩
  · simp only [colLay, litLC, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;>
      exact ⟨rfl, fun c hc => by rw [List.mem_singleton.1 hc]; exact hcL _⟩
  · obtain ⟨i, hi, rfl⟩ := mem_layColsC ha
    rw [List.getD_eq_getElem _ _ hi] at hc
    exact hcols _ (List.getElem_mem hi) c hc

/-- **The rows of the layout are rows that validity asks for**, at any shape with the frame of the shape of the
rows, and their terms read columns. -/
theorem colLay_rowKeys {L : ℕ} (hL : N + k + 6 + T.cols.length + T.rows.length * T.M ≤ L) {S : Shape}
    (hS : SameFrame S f) : ∀ rr ∈ (colLay T f N k).2.2.2.2,
      (rr.1, rr.2.1) ∈ reqRowKeys S (colLay T f N k) (oddLeafD cc) ∧
        ∀ t ∈ rr.2.2, t.2 ∈ (colLay T f N k).2.1.map Prod.fst := by
  intro rr hr
  refine ⟨?_, fun t ht => ((colLay_terms T f N k hL rr hr).2 t ht).2⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
  obtain ⟨hi, hx⟩ := List.mem_zipIdx' hp
  have hmem : p.1 ∈ T.rows := by rw [hx]; exact List.getElem_mem hi
  have hlc : (layColsC N k T.cols).length = T.cols.length := by simp [layColsC]
  show ((rowLhs f N k cc cL T.cols p.1).1, (rowLhs f N k cc cL T.cols p.1).2) ∈ _
  rcases mem_rowDs hmem with h | ⟨a, b, ha, hb, h⟩ | ⟨y, a, ha, h⟩ | ⟨l, hl, h⟩ <;> rw [h]
  · exact List.mem_cons_self
  · refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2
      ⟨_, getD_mem_of_lt (0, []) (hlc ▸ ha : a < (layColsC N k T.cols).length),
        List.mem_map.2 ⟨_, getD_mem_of_lt (0, []) (hlc ▸ hb : b < (layColsC N k T.cols).length), ?_⟩⟩)))
    simp only [rowLhs, hS.joinLhsC]
    rfl
  · refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
      ⟨cupOf cc y, ?_, List.mem_map.2 ⟨_, getD_mem_of_lt (0, [])
        (hlc ▸ ha : a < (layColsC N k T.cols).length), ?_⟩⟩)))
    · cases y <;> simp [colLay, cupOf, cupsC]
    · simp only [rowLhs, hS.bendLhsC]
      rfl
  · refine List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.2
      ⟨_, getD_mem_of_lt ([], []) hl, ?_⟩))
    simp only [rowLhs, hS.leafLhsC]
    rfl

end GenLay

/-! ### The representatives -/

section Reps

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {Od : OddDetectorData d} {G₀ : BimFunctor d F}
  {x : OddInts} {c : SheetCode} {w : PrimCert} (I : OddColumnInputs x c w Od G₀)

/-- The cyclic datum of a certificate has the exponent `t` of the certificate. -/
theorem cc_fst_eq : I.cc.1 = w.t := by
  have h := I.cc_eq
  simp only [cycOf, Option.some.injEq] at h
  rw [← h]
  rfl

/-- The period of the certificate is the printed period of the exponent of its cyclic datum. -/
theorem printedPeriod_eq_of_inputs : printedPeriod w = printedPeriodOf I.cc.1 := by
  rw [cc_fst_eq I]
  rfl

/-- The printed period of an exponent is at least `2^t`. -/
theorem two_pow_le_printedPeriodOf (t : ℕ) : 2 ^ t ≤ printedPeriodOf t := by
  unfold printedPeriodOf
  split_ifs with h
  · omega
  · exact le_rfl

/-- The number `N` of the table is at most `n_rep` at the order of the certificate. -/
theorem tabN_le_nRep (hx1 : x.1 = w.n) : I.tabN ≤ nRep w.n (printedPeriod w) := by
  show oddTableN (oddTableQ x.1 x.2.1) x.2.1 ≤ _
  rw [I.period_eq, printedPeriod_eq_of_inputs I, ← hx1]
  exact oddTableN_le_nRep x.1 I.cc.1

/-- **The table has at most `n_rep` representatives** (Theorem 44.4, Step 3) at the order of the certificate. -/
theorem reps_length_le_nRep (RT : I.RealTable) (hx1 : x.1 = w.n) :
    RT.reps.length ≤ nRep w.n (printedPeriod w) :=
  RT.len_le.trans (tabN_le_nRep I hx1)

/-- **The representatives have at most `l_rep` letters** (Theorem 44.4, Step 3): at depth below `N` and the leaf bound
`3 · 2^{t+1}`, a representative has at most `2^N · 3 · 2^{t+1} ≤ 3ℓ 2^{n_rep}` letters. -/
theorem wd_length_le_lRep (RT : I.RealTable) (hx1 : x.1 = w.n) (hdep : ∀ r ∈ RT.reps, r.2.depth < I.tabN)
    (hleaf : x.2.2.1 = 3 * 2 ^ (I.cc.1 + 1)) : ∀ r ∈ RT.reps, r.2.wd.length ≤ lRep w.n (printedPeriod w) := by
  intro r hr
  have h1 := I.wd_length_le r.2
  have hd : r.2.depth + 1 ≤ nRep w.n (printedPeriod w) := (hdep r hr).trans_le (tabN_le_nRep I hx1)
  have hp : 2 ^ I.cc.1 ≤ printedPeriod w := by
    rw [printedPeriod_eq_of_inputs I]; exact two_pow_le_printedPeriodOf _
  have h2 : 2 ^ (r.2.depth + 1) ≤ 2 ^ nRep w.n (printedPeriod w) := Nat.pow_le_pow_right (by norm_num) hd
  unfold lRep
  rw [hleaf] at h1
  calc r.2.wd.length ≤ 2 ^ r.2.depth * (3 * 2 ^ (I.cc.1 + 1)) := h1
    _ = 3 * 2 ^ I.cc.1 * 2 ^ (r.2.depth + 1) := by rw [pow_succ, pow_succ]; ring
    _ ≤ 3 * printedPeriod w * 2 ^ nRep w.n (printedPeriod w) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) h2

end Reps

/-! ### The completion -/

section Completion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
    (symMoveGens e R D (listedGens Gs)))
  (inp : GradedInputs (symMoveGens e R D (listedGens Gs)) gc) [Fintype inp.ι]
  {x : OddInts} {c : SheetCode} {w : PrimCert} (I : OddColumnInputs x c w Od G₀)
  (UB : UnitBridges (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs))
    (𝟙 (𝟙_ (TargetRanges (naturalDagger Od.Xs)))))
  (hz : 𝟙 z = 0)
  (hO2 : 2 ≤ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))).length)
  (RT : I.RealTable)
  (T : GradTab (tcSymReal Od G₀ e) R D z
    (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))) Gs)
  (hci : T.CutIns)
  (hk : 0 < F.k) (N₀ : ℕ) {prm : PairInts} {bnd : SkelInts → ℕ} (s₀ : Shape) (A₀ : ℕ → FM)
  (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀)

include hF

local notation "OO" => natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))
local notation "LL" => ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl
local notation "CT" => CarrierLetters.flatTab RT (LL) hk
local notation "TL" => tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "EX" => exOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "CP" => colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀
local notation "GP" => GradTab.gpartOf T hz F.k N₀ []
local notation "LAY" => colLayOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀

/-- The completion holds the slots of the skeleton and of the column part. -/
theorem mats_length_ge_colPre : s₀.mats.length + (CP).length ≤ (s₀.extend (TL) (EX)).mats.length := by
  have e1 : (s₀.extend (TL) (EX)).mats.length = s₀.mats.length + (TL).length := by
    show (s₀.mats ++ (TL).map DSlot.entry).length = _
    rw [List.length_append, List.length_map]
  rw [e1]
  unfold tlOf padSlots
  simp only [List.length_append]
  omega

/-- **The slots of the column part are slots of the completion.** -/
theorem colSlots_le : s₀.mats.length + s₀.kdim + 6 + (CT).cols.length + (CT).rows.length * (CT).M ≤
    (s₀.extend (TL) (EX)).mats.length := by
  have h := mats_length_ge_colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
  have e2 : (CP).length = s₀.kdim + 6 + (CT).cols.length + (CT).rows.length * (CT).M := (CT).length_colTl _ _
  omega

/-- **The palette is among the slots of the completion.** -/
theorem palette_le : 2 ^ (I.cc.1 + 1) ≤ (s₀.extend (TL) (EX)).mats.length := by
  have hne : oddDecl I.cc I.iota ≠ [] := List.ne_nil_of_length_pos (by rw [length_oddDecl]; positivity)
  have hent : ∀ x ∈ oddDecl I.cc I.iota, x.entry ≠ (0, 0, none) := by
    intro x hx
    unfold oddDecl at hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
      simp [DSlot.entry]
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      simp only [DSlot.entry, ne_eq, Prod.mk.injEq, not_and]
      intro _ h
      exact absurd h (NeZero.ne _)
  have hd0 : s₀.SlotsAt A₀ 0 (oddDecl I.cc I.iota) := fun j hj => by simpa using hF.head j hj
  have h1 := slotsAt_len hd0 hne hent
  rw [length_oddDecl] at h1
  have h2 := mats_length_ge_colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
  omega

/-- The shape on which the layout is read is the completion with the outer letters: the graded table has a bridge. -/
theorem layShape_eq (hT : T.Fits) :
    layShape (s₀.extend (TL) (EX)) (GP) = (s₀.extend (TL) (EX)).fillUniv.withOuter (GP).outer := by
  have hb : (GP).brg ≠ [] := by
    intro h
    have := T.length_brg_gpartOf hz F.k N₀ []
    rw [h] at this
    exact absurd hT.nI (by simp [← this])
  simp only [layShape, hb, ↓reduceIte]

/-- The codes of the carriers are below the number of the letters of the shape of the layout. -/
theorem cL_le_layShape (hT : T.Fits) (b : Bool) :
    (LL).cL b ≤ (layShape (s₀.extend (TL) (EX)) (GP)).dims.length := by
  rw [layShape_eq Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF hT]
  have e5 : (GP).outer.length = (OO).length := by
    simp [GradTab.gpartOf, GPart.outer, outerEntries]
  have hd : ((s₀.extend (TL) (EX)).fillUniv.withOuter (GP).outer).dims.length =
      (bimDims (tcSymReal Od G₀ e) R D z).length + (OO).length := by
    show ((s₀.extend (TL) (EX)).fillUniv.dims ++ (GP).outer.map (·.1)).length = _
    rw [show (s₀.extend (TL) (EX)).fillUniv.dims = bimDims (tcSymReal Od G₀ e) R D z from hF.dims]
    simp [e5]
  rw [hd]
  rw [← carrierCode_cL Od G₀ e R D z Gs gc inp I UB hz hO2 b]
  cases b <;> simp [carrierCode]

/-- **(VB1), the basis**: `kdim` basis columns at slots of the completion. -/
theorem vb1Q_layBasis : (LAY).1.2.2.2.1.length = (s₀.extend (TL) (EX)).kdim ∧
    ∀ i ∈ (LAY).1.2.2.2.1, i < (s₀.extend (TL) (EX)).mats.length := by
  have h := colSlots_le Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
  refine ⟨by simp [colLayOf, FlatTab.layAt, colLay, basIdx], fun i hi => ?_⟩
  simp only [colLayOf, FlatTab.layAt, colLay, basIdx, List.mem_map, List.mem_range] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  omega

/-- **(VB1), the cups**: two carrier cups. -/
theorem vb1Q_layCups : (LAY).1.2.2.1.length = 2 := rfl

/-- **(VB1), the literal letters**: two literal letters. -/
theorem vb1Q_layLits : (LAY).1.2.2.2.2.length = 2 := rfl

/-- **(VB1), the images**: an image for each cup. -/
theorem vb1Q_layImages : (LAY).2.2.2.1.length = 2 := rfl

/-- **(VB1), row 17**: the strings of the representatives have length at most `l_rep`. -/
theorem vb1Q_rep_le (hrepL : ∀ r ∈ RT.reps, r.2.wd.length ≤ lRep w.n (printedPeriod w)) :
    ∀ a ∈ (LAY).2.1, a.2.length ≤ lRep w.n (printedPeriod w) := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := mem_layColsC ha
  show ((CT).cols.getD i ([], 0)).1.length ≤ _
  rw [List.getD_eq_getElem _ _ hi]
  rcases CarrierLetters.col_mem RT (LL) (List.getElem_mem hi) with h | ⟨r, hr, h⟩
  · rw [h]; exact Nat.zero_le _
  · rw [h, CarrierLetters.codes_eq, List.length_map]
    exact hrepL r hr

/-- **(VB1), the columns**: the zero column and one for each representative, at slots of the completion. -/
theorem vb1Q_layCols (hrepN : RT.reps.length ≤ nRep w.n (printedPeriod w)) :
    (LAY).2.1.length ≤ nRep w.n (printedPeriod w) + 1 ∧
      ∀ a ∈ (LAY).2.1, a.1 < (s₀.extend (TL) (EX)).mats.length := by
  have h := colSlots_le Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
  refine ⟨?_, fun a ha => ?_⟩
  · rw [colLay_cols_length, length_colsCT]
    omega
  · have := colLay_cols_lt (CT) (s₀.withOuter (GP).outer) s₀.mats.length s₀.kdim a ha
    omega

/-- **(VB1), the rows**: the empty row, a join row for each ordered pair of columns, two bend rows for each column,
the leaf rows; each with one term for each leaf and one more, at slots of the completion. -/
theorem vb1Q_layRows : (LAY).2.2.2.2.length ≤ 1 + (LAY).2.1.length ^ 2 + 2 * (LAY).2.1.length +
      (OddPal.oddLeafD ((SymPlGH.Decision.Branch.cycOf c w).getD default)).length ∧
    ∀ rr ∈ (LAY).2.2.2.2, rr.2.2.length ≤ I.m + 1 ∧
      ∀ t ∈ rr.2.2, t.1 < (s₀.extend (TL) (EX)).mats.length := by
  have hT := colLay_terms (CT) (s₀.withOuter (GP).outer) s₀.mats.length s₀.kdim (colSlots_le Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF)
  refine ⟨?_, fun rr hr => ⟨(hT rr hr).1.le, fun t ht => ((hT rr hr).2 t ht).1⟩⟩
  rw [colLay_rows_length, colLay_cols_length, I.cc_eq, Option.getD_some, sq]

/-- **(VB1), the words**: the literal letters are the two legs, each one wire; the words of the columns are words of
letters. -/
theorem vb1Q_layWords (hT : T.Fits) :
    (∀ y ∈ (LAY).1.2.2.2.2, y.1.length = 1 ∧
      ∀ c ∈ y.1, c ≤ (layShape (s₀.extend (TL) (EX)) (GP)).dims.length) ∧
    ∀ a ∈ (LAY).2.1, ∀ c ∈ a.2, c ≤ (layShape (s₀.extend (TL) (EX)) (GP)).dims.length := by
  have hcL := cL_le_layShape Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF hT
  refine colLay_words (CT) (s₀.withOuter (GP).outer) s₀.mats.length s₀.kdim hcL fun a ha c hc => ?_
  rcases carrierCodes_col Od G₀ e R D z Gs gc inp I UB hz hO2 RT ha c hc with rfl | rfl
  exacts [hcL false, hcL true]

/-- **(VB1), the keys of the rows**: the rows are rows that validity asks for, and their terms read columns. -/
theorem vb1Q_layRowKeys (hT : T.Fits) : ∀ rr ∈ (LAY).2.2.2.2,
    (rr.1, rr.2.1) ∈ reqRowKeys (layShape (s₀.extend (TL) (EX)) (GP)) (LAY)
      (OddPal.oddLeafD ((SymPlGH.Decision.Branch.cycOf c w).getD default)) ∧
    ∀ t ∈ rr.2.2, t.2 ∈ (LAY).2.1.map Prod.fst := by
  rw [layShape_eq Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF hT, I.cc_eq, Option.getD_some]
  exact colLay_rowKeys (CT) (s₀.withOuter (GP).outer) s₀.mats.length s₀.kdim (colSlots_le Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF)
    ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **(VB1), the slots of the layout**: the slots named by the layout are slots of the completion. -/
theorem vb1Q_laySlots_lt : ∀ i ∈ laySlots (LAY), i < (s₀.extend (TL) (EX)).mats.length :=
  colLay_laySlots_lt (CT) (s₀.withOuter (GP).outer) s₀.mats.length s₀.kdim (colSlots_le Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF)
    (palette_le Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF)

end Completion

end SymPlGH.Decision.Compile.Bal.OddCol

module

public import SymPlGH.Paper.Section44WithinBoundsVB1
public import SymPlGH.Paper.Section44WithinBoundsRowsB

/-!
# Rule (VB1) as a test

`vb1AtB c w s g lay dZ` decides `VB1At c w s g lay dZ` (`vb1AtB_iff`), and `withinVB1B` decides `WithinVB1`
(`withinVB1B_iff`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Run SymPlGH.Decision.Branch

/-! ### Bounded lists as tests -/

/-- `ListIn` as a test. -/
def listInB {α : Type} [DecidableEq α] (A : List α) (n : ℕ) (l : List α) : Bool :=
  decide (l.length ≤ n) && l.all fun x => memE x A

theorem listInB_iff {α : Type} [DecidableEq α] (A : List α) (n : ℕ) (l : List α) :
    listInB A n l = true ↔ ListIn A n l := by
  simp [listInB, ListIn, memE]

/-- `TableIn` as a test. -/
def tableInB {α : Type} [DecidableEq α] (A : List α) (r c : ℕ) (t : List (List α)) : Bool :=
  decide (t.length = r) && t.all fun row => decide (row.length = c) && row.all fun x => memE x A

theorem tableInB_iff {α : Type} [DecidableEq α] (A : List α) (r c : ℕ) (t : List (List α)) :
    tableInB A r c t = true ↔ TableIn A r c t := by
  simp [tableInB, TableIn, memE]

instance : DecidablePred SymTok := fun t => inferInstanceAs (Decidable (_ = _))

/-! ### The outer letters -/

/-- `OuterRows` as a test. -/
def outerRowsB (n ℓ : ℕ) (g : GPart) : Bool :=
  let F := g.fac.length
  let R := (allRules g.fac).length
  let A := outerN g
  decide (g.outer.length = 2 + (4 * F + R + 2 * A) + 2 * g.brg.length) && decide (outerN g ≤ g.ans.length) &&
  (List.range g.outer.length).all fun i =>
    let d := (g.outer.getD i (0, [], [])).1
    (!decide (i < 2) || decide (d ≤ dLeg n)) &&
    (!decide (2 ≤ i ∧ i < 2 + 4 * F) || decide (d ≤ dGrade n ℓ)) &&
    (!decide (2 + 4 * F ≤ i ∧ i < 2 + 4 * F + R) || decide (d ≤ dRel n ℓ)) &&
    (!decide (2 + 4 * F + R + A ≤ i ∧ i < 2 + (4 * F + R + 2 * A)) || decide (d ≤ dRel n ℓ)) &&
    (!decide (2 + (4 * F + R + 2 * A) ≤ i) || decide (d ≤ dConn n))

theorem outerRowsB_iff (n ℓ : ℕ) (g : GPart) : outerRowsB n ℓ g = true ↔ OuterRows n ℓ g := by
  simp only [outerRowsB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨hl, hN⟩, h⟩
    refine ⟨hl, hN, fun i hi h2 => ?_, fun i hi h1 h2 => ?_, fun i hi h1 h2 => ?_, fun i hi h1 h2 => ?_,
      fun i hi h1 => ?_⟩
    · exact ((h i hi).1.1.1.1.resolve_left (not_not.2 h2))
    · exact ((h i hi).1.1.1.2.resolve_left (not_not.2 ⟨h1, h2⟩))
    · exact ((h i hi).1.1.2.resolve_left (not_not.2 ⟨h1, h2⟩))
    · exact ((h i hi).1.2.resolve_left (not_not.2 ⟨h1, h2⟩))
    · exact ((h i hi).2.resolve_left (not_not.2 h1))
  · intro h
    refine ⟨⟨h.length_eq, h.outerN_le⟩, fun i hi => ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · by_cases h2 : i < 2
      · exact Or.inr (h.leg_le i hi h2)
      · exact Or.inl h2
    · by_cases h2 : 2 ≤ i ∧ i < 2 + 4 * g.fac.length
      · exact Or.inr (h.grade_le i hi h2.1 h2.2)
      · exact Or.inl h2
    · by_cases h2 : 2 + 4 * g.fac.length ≤ i ∧ i < 2 + 4 * g.fac.length + (allRules g.fac).length
      · exact Or.inr (h.rel_le i hi h2.1 h2.2)
      · exact Or.inl h2
    · by_cases h2 : 2 + 4 * g.fac.length + (allRules g.fac).length + outerN g ≤ i ∧
          i < 2 + (4 * g.fac.length + (allRules g.fac).length + 2 * outerN g)
      · exact Or.inr (h.carried_le i hi h2.1 h2.2)
      · exact Or.inl h2
    · by_cases h2 : 2 + (4 * g.fac.length + (allRules g.fac).length + 2 * outerN g) ≤ i
      · exact Or.inr (h.conn_le i hi h2)
      · exact Or.inl h2

/-- `ProofBounds` as a test. -/
def proofBoundsB (dZ : ℕ) (g : GPart) : Bool :=
  (List.range g.outer.length).all fun i =>
    !decide (2 + 4 * g.fac.length + (allRules g.fac).length ≤ i ∧
      i < 2 + 4 * g.fac.length + (allRules g.fac).length + outerN g) ||
    decide ((g.outer.getD i (0, [], [])).1 ≤ dZ)

theorem proofBoundsB_iff (dZ : ℕ) (g : GPart) : proofBoundsB dZ g = true ↔ ProofBounds dZ g := by
  simp only [proofBoundsB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨fun i hi h1 h2 => (h i hi).resolve_left (not_not.2 ⟨h1, h2⟩)⟩
  · intro h i hi
    by_cases h2 : 2 + 4 * g.fac.length + (allRules g.fac).length ≤ i ∧
        i < 2 + 4 * g.fac.length + (allRules g.fac).length + outerN g
    · exact Or.inr (h.carriedDim_le i hi h2.1 h2.2)
    · exact Or.inl h2

/-! ### The test of (VB1) -/

/-- The first further identity is the header of the layout and the others are required. -/
def headerB (ids : Ids) (lay : Cols.ColsLayout) (extra : Ids) : Bool :=
  match extra with
  | [] => false
  | h :: rest => decide (h = headerPair (Encodable.encode lay)) && listInB ids ids.length rest

theorem headerB_iff (ids : Ids) (lay : Cols.ColsLayout) (extra : Ids) :
    headerB ids lay extra = true ↔ ∃ rest, extra = headerPair (Encodable.encode lay) :: rest ∧
      ListIn ids ids.length rest := by
  cases extra with
  | nil => simp [headerB]
  | cons h rest =>
    simp only [headerB, Bool.and_eq_true, decide_eq_true_eq, listInB_iff, List.cons.injEq]
    constructor
    · rintro ⟨rfl, hr⟩; exact ⟨rest, ⟨rfl, rfl⟩, hr⟩
    · rintro ⟨r, ⟨rfl, rfl⟩, hr⟩; exact ⟨rfl, hr⟩

/-- **Rule (VB1) as a test.** -/
def vb1AtB (c : SheetCode) (w : PrimCert) (s : Shape) (g : GPart) (lay : Cols.ColsLayout) (dZ : ℕ) : Bool :=
  let M := s.mats.length
  let leaves := OddPal.oddLeafD ((SymPlGH.Decision.Branch.cycOf c w).getD default)
  (s.queries.all fun e => decide (e.2.2 = [])) && decide (g.mems = []) &&
  decide ((s.queries.map fun e => (e.1, e.2.1)).Nodup) &&
  (s.queries.all fun e => decide (Prog.nrm s.fillUniv e.1 = e.1) &&
    memE (e.1, e.2.1) (reqQueryKeys w s.fillUniv g lay)) &&
  headerB (reqIdsAll c w s g lay ++ dimIdsAll s.fillUniv g) lay s.extra &&
  decide (M ≤ matsN0 c w + s.kdim + 2 * s.kdim * g.outer.length + gSlotCount g + g.wraps.length) &&
  (s.mats.all fun m => decide (m.1 ≤ slotSizeB c w) && decide (m.2.1 ≤ slotSizeB c w) &&
    (decide (m.2.2 = none) || (List.range s.kdim).any (fun i => decide (m.2.2 = some (unitCol s.kdim i))) ||
      (litConsts c w).any fun lit => decide (m.2.2 = some lit))) &&
  tableInB (List.range M) s.nsym s.nsym s.swaps && tableInB (List.range M) s.nsym s.nrem s.remPass &&
  tableInB (List.range M) (s.dims.length + 1) s.kdim s.actL &&
  tableInB (List.range M) (s.dims.length + 1) s.kdim s.actR &&
  (s.bmaps.all fun b => decide (b.1 ≤ s.nrem) && decide (b.2.1 ≤ s.nrem) && decide (b.2.2.2 < M)) &&
  decide (s.eblocks.length ≤ s.nrem + 1) &&
  (s.eblocks.all fun row => decide (row.length ≤ s.nrem) &&
    row.all fun blk => blk.all fun x => decide (x.1 ≤ s.nrem) && decide (x.2.2 < M)) &&
  (s.symGens.all fun t => decide (t.2.2 < M) && decide (SymTok t.1) && decide (SymTok t.2.1)) &&
  (s.bmaps.all fun b => decide (SymTok b.2.2.1)) &&
  (s.eblocks.all fun row => row.all fun blk => blk.all fun x => decide (SymTok x.2.1)) &&
  decide (s.catGens.length ≤ s.sharpItems.length + (origGens lay).length) &&
  (s.catGens.all fun e => decide (e.2.2 < M) &&
    ((s.sharpItems.any fun x => decide (e.1 = x.1) && decide (e.2.1 = x.2.1)) ||
      (origGens lay).any fun o => decide (olc e.1 = olc o.1) && decide (olc e.2.1 = olc o.2.1) &&
        decide (e.2.2 = o.2.2))) &&
  decide (lay.1.2.2.2.1.length = s.kdim) && (lay.1.2.2.2.1.all fun i => decide (i < M)) &&
  (lay.2.1.all fun a => decide (a.2.length ≤ lRep w.n (printedPeriod w))) &&
  decide (lay.1.2.2.1.length = 2) && decide (lay.1.2.2.2.2.length = 2) && decide (lay.2.2.2.1.length = 2) &&
  decide (lay.2.1.length ≤ nRep w.n (printedPeriod w) + 1) && (lay.2.1.all fun a => decide (a.1 < M)) &&
  decide (lay.2.2.2.2.length ≤ 1 + lay.2.1.length ^ 2 + 2 * lay.2.1.length + leaves.length) &&
  (lay.2.2.2.2.all fun r => decide (r.2.2.length ≤ OddCol.oddLeafN (candInts c w) + 1) &&
    r.2.2.all fun t => decide (t.1 < M)) &&
  ((laySlots lay).all fun k => decide (k < M)) && ((gSlots g).all fun k => decide (k < M)) &&
  (lay.1.2.2.2.2.all fun x => decide (x.1.length = 1) &&
    x.1.all fun c => decide (c ≤ (layShape s g).dims.length)) &&
  (lay.2.1.all fun a => a.2.all fun c => decide (c ≤ (layShape s g).dims.length)) &&
  (lay.2.2.2.2.all fun r => memE (r.1, r.2.1) (reqRowKeys (layShape s g) lay leaves) &&
    r.2.2.all fun t => memE t.2 (lay.2.1.map Prod.fst)) &&
  (g.lets.all fun ℓ => memE ℓ.1 (allLets g.fac)) && (g.rules.all fun r => memE r.1 (allRules g.fac)) &&
  (g.wraps.all fun wr => decide (wr.1 < g.lets.length) && decide (wr.2.1 ≤ s.dims.length)) &&
  decide (g.lets.length ≤ 2 * g.fac.length) && decide (g.basis.length = s.kdim) &&
  decide (g.wraps.length ≤ g.lets.length * (s.dims.length + 1)) &&
  decide (g.rules.length ≤ (allRules g.fac).length) &&
  outerRowsB w.n (printedPeriod w) g &&
  (g.outer.all fun o => decide (o.2.1.length = s.kdim) && decide (o.2.2.length = s.kdim)) &&
  decide (g.ans.length ≤ 3 * g.brg.length ^ 2) &&
  (g.ans.all fun a => decide (a.1.length ≤ 4) && decide (a.2.1.length ≤ g.fac.length)) &&
  (g.rules.all fun r => decide (r.2.1.1.length = 1)) && (g.ans.all fun a => decide (a.2.2.1.1.length ≤ 1)) &&
  proofBoundsB dZ g

theorem vb1AtB_iff (c : SheetCode) (w : PrimCert) (s : Shape) (g : GPart) (lay : Cols.ColsLayout) (dZ : ℕ) :
    vb1AtB c w s g lay dZ = true ↔ VB1At c w s g lay dZ := by
  simp only [vb1AtB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    memE, tableInB_iff, headerB_iff, outerRowsB_iff, proofBoundsB_iff, List.mem_range, exists_eq_right, and_assoc,
    or_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22,
      h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44,
      h45, h46, h47, h48⟩
    exact ⟨h1, h2, ⟨h3, h4⟩, h5, h6, h7, h8, h9, h10, h11, h12, ⟨h13, h14⟩, h15, ⟨h16, h17⟩, ⟨h18, h19⟩,
      ⟨h20, h21⟩, h22, h23, h24, h25, ⟨h26, h27⟩, ⟨h28, h29⟩, ⟨h30, h31⟩, ⟨h32, h33⟩, h34, ⟨h35, h36, h37⟩, h38,
      h39, h40, h41, ⟨h42, h43⟩, ⟨h44, h45⟩, ⟨h46, h47⟩, h48⟩
  · intro h
    exact ⟨h.queries_bare, h.mems_nil, h.queries_req.1, h.queries_req.2, h.header, h.mats_len, h.mats_entries,
      h.swaps, h.remPass, h.actL, h.actR, h.bmaps, h.eblocks.1, h.eblocks.2, h.symGens, h.symToks.1, h.symToks.2,
      h.catGens.1, h.catGens.2, h.layBasis.1, h.layBasis.2, h.rep_le, h.layCups, h.layLits, h.layImages,
      h.layCols.1, h.layCols.2, h.layRows.1, h.layRows.2, h.slots_lt.1, h.slots_lt.2, h.layWords.1, h.layWords.2,
      h.layRowKeys, h.gKeys.1, h.gKeys.2.1, h.gKeys.2.2, h.lets, h.basis, h.wraps, h.rules, h.outer.1, h.outer.2,
      h.ans.1, h.ans.2, h.presLen.1, h.presLen.2, h.proof⟩

/-! ### The tests are computable -/

section Comp

open Primrec

variable {α : Type} [Primcodable α]

theorem pr_listInB {β : Type} [Primcodable β] [DecidableEq β] {A : α → List β} {n : α → ℕ} {l : α → List β}
    (hA : Primrec A) (hn : Primrec n) (hl : Primrec l) : Primrec fun a => listInB (A a) (n a) (l a) :=
  Primrec.and.comp (pdle (list_length.comp hl) hn) (primrec_all hl (primrec_memE snd (hA.comp fst)).to₂)

theorem pr_tableInB {β : Type} [Primcodable β] [DecidableEq β] {A : α → List β} {r c : α → ℕ}
    {t : α → List (List β)} (hA : Primrec A) (hr : Primrec r) (hc : Primrec c) (ht : Primrec t) :
    Primrec fun a => tableInB (A a) (r a) (c a) (t a) :=
  Primrec.and.comp (Primrec.eq.comp (list_length.comp ht) hr).decide
    (primrec_all ht (Primrec.and.comp (Primrec.eq.comp (list_length.comp snd) (hc.comp fst)).decide
      (primrec_all snd (primrec_memE snd (hA.comp (fst.comp fst))).to₂)).to₂)

/-- The tokens of the right-nested word on a list of exchangeable letters. -/
def symTokOf (l : List Bool) : List ℕ :=
  if l = [] then [0] else l.map (fun b => b.toNat + 2) ++ List.replicate (l.length - 1) 1

theorem encW_canonL_eq : ∀ l : List Bool,
    encW (SymPlGH.Decision.Spaces.Pair.wmap Bool.toNat (canonL l)) = symTokOf l
  | [] => rfl
  | [a] => by simp [canonL, encW, SymPlGH.Decision.Spaces.Pair.wmap, symTokOf]
  | a :: b :: l => by
    rw [canonL, SymPlGH.Decision.Spaces.Pair.wmap, encW, encW_canonL_eq (b :: l)]
    simp only [SymPlGH.Decision.Spaces.Pair.wmap, encW, symTokOf, List.cons_ne_nil, if_false, List.map_cons,
      List.length_cons, Nat.add_sub_cancel]
    rw [show l.length + 1 = l.length + 1 from rfl, List.replicate_succ']
    simp

theorem symTok_iff (t : List ℕ) : SymTok t ↔ t = symTokOf (symLetters t) := by
  unfold SymTok; rw [encW_canonL_eq]

theorem pr_symLetters : Primrec symLetters :=
  (listFilterMap Primrec.id (Primrec.ite (Primrec.nat_le.comp (const 2) snd)
    (option_some.comp (Primrec.eq.comp snd (const 3)).decide) (const none)).to₂).of_eq fun _ => rfl

theorem pr_symTokOf : Primrec symTokOf := by
  have hl : Primrec fun l : List Bool => l.map (fun b => b.toNat + 2) :=
    list_map Primrec.id (Primrec.nat_add.comp (Primrec.ite (Primrec.eq.comp snd (const true))
      (const 1) (const 0)) (const 2)).to₂ |>.of_eq fun l => by
        congr 1; funext b; cases b <;> rfl
  exact (Primrec.ite (Primrec.eq.comp Primrec.id (const [])) (const [0])
    (list_append.comp hl (Primrec.list_replicate.comp (Primrec.nat_sub.comp list_length (const 1))
      (const 1)))).of_eq fun _ => rfl

theorem pr_symTokB : Primrec fun t : List ℕ => decide (SymTok t) :=
  (Primrec.eq.comp Primrec.id (pr_symTokOf.comp pr_symLetters)).decide.of_eq fun t => by
    simp [symTok_iff]

/-- The argument of the required rows: the shape, the layout and the leaf states. -/
abbrev RowKeyArg := (Shape × Cols.ColsLayout) × List (List MTok × List ℕ)

theorem reqRowKeys_primrec : Primrec fun x : RowKeyArg => reqRowKeys x.1.1 x.1.2 x.2 := by
  have hs : Primrec fun x : RowKeyArg => x.1.1 := fst.comp fst
  have hlay : Primrec fun x : RowKeyArg => x.1.2 := snd.comp fst
  have hw : Primrec fun x : RowKeyArg => x.2 := snd
  have hbas := Cols.cl_bas.comp hlay
  have hL := Cols.cl_L.comp hlay
  have hcols := Cols.cl_cols.comp hlay
  have hjoin : Primrec fun x : RowKeyArg => x.1.2.2.1.flatMap fun a => x.1.2.2.1.map fun b =>
      (Cols.joinLhsC x.1.1 x.1.2.1.2.2.2.1 a b, a.2 ++ b.2) := by
    have inner : Primrec₂ fun (y : RowKeyArg × (ℕ × List ℕ)) (b : ℕ × List ℕ) =>
        (Cols.joinLhsC y.1.1.1 y.1.1.2.1.2.2.2.1 y.2 b, y.2.2 ++ b.2) :=
      (Primrec.pair (Cols.joinLhsC_primrec.comp (Primrec.pair (Primrec.pair (hs.comp (fst.comp fst))
        (hbas.comp (fst.comp fst))) (Primrec.pair (snd.comp fst) snd)))
        (list_append.comp (snd.comp (snd.comp fst)) (snd.comp snd))).to₂
    exact list_flatMap hcols (list_map (hcols.comp fst) inner).to₂
  have hbend : Primrec fun x : RowKeyArg => x.1.2.1.2.2.1.flatMap fun cu => x.1.2.2.1.map fun a =>
      (Cols.bendLhsC x.1.1 x.1.2.1.2.2.2.1 x.1.2.1.2.2.2.2 cu a,
        Cols.sortW x.1.2.1.2.2.2.2 cu.2.1 ++ (a.2 ++ Cols.sortW x.1.2.1.2.2.2.2 cu.2.2)) := by
    have inner : Primrec₂ fun (y : RowKeyArg × (ℕ × ℕ × ℕ)) (a : ℕ × List ℕ) =>
        (Cols.bendLhsC y.1.1.1 y.1.1.2.1.2.2.2.1 y.1.1.2.1.2.2.2.2 y.2 a,
          Cols.sortW y.1.1.2.1.2.2.2.2 y.2.2.1 ++ (a.2 ++ Cols.sortW y.1.1.2.1.2.2.2.2 y.2.2.2)) :=
      (Primrec.pair (Cols.bendLhsC_primrec.comp (Primrec.pair (Primrec.pair (hs.comp (fst.comp fst))
        (Primrec.pair (hbas.comp (fst.comp fst)) (hL.comp (fst.comp fst)))) (Primrec.pair (snd.comp fst) snd)))
        (list_append.comp (Cols.sortW_primrec.comp (hL.comp (fst.comp fst)) (fst.comp (snd.comp (snd.comp fst))))
          (list_append.comp (snd.comp snd) (Cols.sortW_primrec.comp (hL.comp (fst.comp fst))
            (snd.comp (snd.comp (snd.comp fst))))))).to₂
    exact list_flatMap (Cols.cl_cups.comp hlay) (list_map (hcols.comp fst) inner).to₂
  have hleaf : Primrec fun x : RowKeyArg => x.2.map fun kw =>
      (Cols.leafLhsC x.1.1 x.1.2.1.2.2.2.2 x.1.2.1.1 kw.1 kw.2, Cols.litCodes x.1.2.1.2.2.2.2 kw.2) := by
    have henc : Primrec fun y : RowKeyArg × (List MTok × List ℕ) =>
        Cols.encLit y.1.1.1 y.1.1.2.1.2.2.2.2 y.1.1.2.1.1 y.2.2 :=
      Cols.encLit_primrec.comp (Primrec.pair (Primrec.pair (hs.comp fst) (Primrec.pair (hL.comp fst)
        (Cols.cl_eta.comp (hlay.comp fst)))) (snd.comp snd))
    exact list_map hw (Primrec.pair ((list_append.comp (list_append.comp henc (fst.comp snd))
      (const [((2, 0, 0) : MTok)])).of_eq fun _ => rfl)
      (Cols.litCodes_primrec.comp (hL.comp fst) (snd.comp snd))).to₂
  exact (list_cons.comp (Primrec.pair (list_cons.comp (Primrec.pair (const 0) (Primrec.pair (Cols.cl_eta.comp hlay)
    (const 0))) (const [])) (const [])) (list_append.comp (list_append.comp hjoin hbend) hleaf)).of_eq
    fun _ => rfl

theorem reqRowKeys_computable : Computable fun x : RowKeyArg => reqRowKeys x.1.1 x.1.2 x.2 :=
  reqRowKeys_primrec.to_comp

theorem queriesOf_eq (s : Shape) (t : (ℕ × List ℕ) × (ℕ × List ℕ)) : queriesOf s t = s.spaceKeys t := by
  unfold queriesOf Shape.spaceKeys
  simp only [Bool.decide_and]

theorem reqQueries_computable :
    Computable fun x : (Shape × GPart) × Cols.ColsLayout => reqQueries x.1.1 x.1.2 x.2 := by
  have hs : Computable fun x : (Shape × GPart) × Cols.ColsLayout => x.1.1 := Computable.fst.comp Computable.fst
  have hk : Computable₂ fun (x : (Shape × GPart) × Cols.ColsLayout) (t : (ℕ × List ℕ) × (ℕ × List ℕ)) =>
      x.1.1.spaceKeys t :=
    (spaceKeys_computable.comp (Computable.pair (hs.comp Computable.fst) Computable.snd) :).to₂
  have hT : Computable fun x : (Shape × GPart) × Cols.ColsLayout => testsAtFn x.1.1 x.2.toRows [] :=
    (testsAtFn_computable.comp (Computable.pair (Computable.pair hs
      (Cols.toRows_primrec.to_comp.comp Computable.snd)) (Computable.const [])) :)
  have hk1 : Computable₂ fun (x : (Shape × GPart) × Cols.ColsLayout) (t : TestSpec) => x.1.1.spaceKeys t.1 :=
    (hk.comp Computable.fst (Computable.fst.comp Computable.snd :
      Computable fun z : ((Shape × GPart) × Cols.ColsLayout) × TestSpec => z.2.1)).to₂
  have h1 : Computable fun x : (Shape × GPart) × Cols.ColsLayout =>
      (testsAtFn x.1.1 x.2.toRows []).flatMap fun t => x.1.1.spaceKeys t.1 := comp_flatMap hT hk1
  have hD : Computable fun x : (Shape × GPart) × Cols.ColsLayout => decEntsLay x.1.1 x.1.2 x.2 :=
    decEntsLay_computable
  have hk2 : Computable₂ fun (x : (Shape × GPart) × Cols.ColsLayout) (e : DecE) => x.1.1.spaceKeys e.1 :=
    (hk.comp Computable.fst (Computable.fst.comp Computable.snd :
      Computable fun z : ((Shape × GPart) × Cols.ColsLayout) × DecE => z.2.1)).to₂
  have h2 : Computable fun x : (Shape × GPart) × Cols.ColsLayout =>
      (decEntsLay x.1.1 x.1.2 x.2).flatMap fun e => x.1.1.spaceKeys e.1 := comp_flatMap hD hk2
  have hb : Primrec fun x : (Shape × GPart) × Cols.ColsLayout => x.1.2.brg := GPart.brg_primrec.comp (snd.comp fst)
  have hc : Computable fun x : (Shape × GPart) × Cols.ColsLayout => decide (x.1.2.brg = []) :=
    ((Primrec.eq.comp hb (const [])).decide :).to_comp
  refine (Computable.cond hc h1 h2).of_eq fun x => ?_
  unfold reqQueries
  by_cases hb : x.1.2.brg = [] <;> simp [hb, queriesOf_eq]

/-- Removing repetitions from a list is primitive recursive. -/
theorem dedup_primrec {α : Type} [Primcodable α] [DecidableEq α] : Primrec (List.dedup : List α → List α) := by
  have hm : PrimrecPred fun p : List α × (α × List α) => ∃ a ∈ p.2.2, a = p.2.1 :=
    (PrimrecRel.exists_mem_list Primrec.eq).comp (snd.comp snd) (fst.comp snd)
  have H : Primrec₂ fun (_ : List α) (p : α × List α) => if ∃ a ∈ p.2, a = p.1 then p.2 else p.1 :: p.2 :=
    (Primrec.ite hm (snd.comp snd) (list_cons.comp (fst.comp snd) (snd.comp snd))).to₂
  have h := list_foldr (σ := List α) Primrec.id (const []) H
  refine h.of_eq fun l => ?_
  simp only [id]
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons, ih]
    by_cases ha : a ∈ l
    · rw [List.dedup_cons_of_mem ha, if_pos ⟨a, List.mem_dedup.2 ha, rfl⟩]
    · rw [List.dedup_cons_of_notMem ha, if_neg (by rintro ⟨b, hb, rfl⟩; exact ha (List.mem_dedup.1 hb))]

theorem oddTestsAt_computable :
    Computable fun x : PrimCert × ((Shape × GPart) × Cols.ColsLayout) => oddTestsAt x.1 x.2.1.1 x.2.1.2 x.2.2 := by
  have hn : Primrec PrimCert.n :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd : Primrec fun w : PrimCert => w.2)))
  have hp : Computable fun x : PrimCert × ((Shape × GPart) × Cols.ColsLayout) => mixedPairs x.1.n 3 :=
    mixedPairs_primrec.to_comp.comp (hn.to_comp.comp Computable.fst) (Computable.const 3)
  have hs : Computable fun x : PrimCert × ((Shape × GPart) × Cols.ColsLayout) => x.2.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.snd)
  have hd : Computable fun x : PrimCert × ((Shape × GPart) × Cols.ColsLayout) => x.2 := Computable.snd
  have h1 : Computable fun x : PrimCert × ((Shape × GPart) × Cols.ColsLayout) =>
      testsAtFn x.2.1.1 x.2.2.toRows (mixedPairs x.1.n 3) :=
    Computable.comp (f := fun y : (Shape × RowsLayout) × List ((ℕ × ℕ) × (ℕ × ℕ)) => testsAtFn y.1.1 y.1.2 y.2)
      (g := fun x : PrimCert × ((Shape × GPart) × Cols.ColsLayout) => ((x.2.1.1, x.2.2.toRows), mixedPairs x.1.n 3))
      testsAtFn_computable
      (Computable.pair (Computable.pair hs (Cols.toRows_primrec.to_comp.comp (Computable.snd.comp hd))) hp)
  have h2 : Computable fun x : PrimCert × ((Shape × GPart) × Cols.ColsLayout) =>
      decTests x.2.1.1 x.2.1.2 x.2.2 (mixedPairs x.1.n 3) :=
    Computable.comp (f := fun y : DecL × List ((ℕ × ℕ) × (ℕ × ℕ)) => decTests y.1.1.1 y.1.1.2 y.1.2 y.2)
      (g := fun x : PrimCert × ((Shape × GPart) × Cols.ColsLayout) => (x.2, mixedPairs x.1.n 3))
      decTests_computable (Computable.pair hd hp)
  have h0 : Computable fun x : PrimCert × ((Shape × GPart) × Cols.ColsLayout) => decide (x.2.1.2.brg = []) :=
    Primrec.eq.decide.to_comp.comp (GPart.brg_primrec.to_comp.comp (Computable.snd.comp (Computable.fst.comp hd)))
      (Computable.const [])
  exact (Computable.cond h0 h1 h2).of_eq fun x => by
    unfold oddTestsAt; by_cases h : x.2.1.2.brg = [] <;> simp [h]

theorem reqQueryKeys_computable :
    Computable fun x : PrimCert × ((Shape × GPart) × Cols.ColsLayout) => reqQueryKeys x.1 x.2.1.1 x.2.1.2 x.2.2 := by
  have hs : Computable fun x : PrimCert × ((Shape × GPart) × Cols.ColsLayout) => x.2.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.snd)
  have hr : Computable fun x : PrimCert × ((Shape × GPart) × Cols.ColsLayout) =>
      x.2.1.1.readKeys (oddTestsAt x.1 x.2.1.1 x.2.1.2 x.2.2) :=
    Computable.comp (f := fun y : Shape × List TestSpec => y.1.readKeys y.2)
      (g := fun x : PrimCert × ((Shape × GPart) × Cols.ColsLayout) => (x.2.1.1, oddTestsAt x.1 x.2.1.1 x.2.1.2 x.2.2))
      Shape.readKeys_computable (Computable.pair hs oddTestsAt_computable)
  have hq : Computable fun x : PrimCert × ((Shape × GPart) × Cols.ColsLayout) => reqQueries x.2.1.1 x.2.1.2 x.2.2 :=
    Computable.comp (f := fun y : (Shape × GPart) × Cols.ColsLayout => reqQueries y.1.1 y.1.2 y.2)
      (g := fun x : PrimCert × ((Shape × GPart) × Cols.ColsLayout) => x.2) reqQueries_computable Computable.snd
  have hmk : Computable fun x : PrimCert × ((Shape × GPart) × Cols.ColsLayout) => x.2.1.1.memQueryKeys x.2.1.2 :=
    memQueryKeys_computable.comp hs (Computable.snd.comp (Computable.fst.comp Computable.snd))
  have hl : Computable fun x : PrimCert × ((Shape × GPart) × Cols.ColsLayout) => reqQueries x.2.1.1 x.2.1.2 x.2.2 ++
      x.2.1.1.memQueryKeys x.2.1.2 ++ x.2.1.1.readKeys (oddTestsAt x.1 x.2.1.1 x.2.1.2 x.2.2) :=
    Computable.list_append.comp (Computable.list_append.comp hq hmk) hr
  have hn : Computable₂ fun (x : PrimCert × ((Shape × GPart) × Cols.ColsLayout)) (q : List ℕ × List ℕ) =>
      (Prog.nrm x.2.1.1 q.1, q.2) := by
    have h1 : Computable fun z : (PrimCert × ((Shape × GPart) × Cols.ColsLayout)) × (List ℕ × List ℕ) =>
        Prog.nrm z.1.2.1.1 z.2.1 :=
      Computable.comp (f := fun y : Shape × List ℕ => Prog.nrm y.1 y.2)
        (g := fun z : (PrimCert × ((Shape × GPart) × Cols.ColsLayout)) × (List ℕ × List ℕ) => (z.1.2.1.1, z.2.1))
        nrmC_computable (Computable.pair (hs.comp Computable.fst) (Computable.fst.comp Computable.snd))
    exact (Computable.pair h1 (Computable.snd.comp Computable.snd)).to₂
  have hm : Computable fun x : PrimCert × ((Shape × GPart) × Cols.ColsLayout) =>
      (reqQueries x.2.1.1 x.2.1.2 x.2.2 ++ x.2.1.1.memQueryKeys x.2.1.2 ++
        x.2.1.1.readKeys (oddTestsAt x.1 x.2.1.1 x.2.1.2 x.2.2)).map fun q => (Prog.nrm x.2.1.1 q.1, q.2) :=
    comp_map hl hn
  have hd : Computable fun x : PrimCert × ((Shape × GPart) × Cols.ColsLayout) =>
      ((reqQueries x.2.1.1 x.2.1.2 x.2.2 ++ x.2.1.1.memQueryKeys x.2.1.2 ++
        x.2.1.1.readKeys (oddTestsAt x.1 x.2.1.1 x.2.1.2 x.2.2)).map fun q => (Prog.nrm x.2.1.1 q.1, q.2)).dedup :=
    Computable.comp (f := (List.dedup : List (List ℕ × List ℕ) → List (List ℕ × List ℕ))) dedup_primrec.to_comp hm
  refine hd.of_eq fun x => ?_
  unfold reqQueryKeys
  rfl

theorem reqIdsGraded_primrec : Primrec₂ reqIdsGraded := by
  have hs : Primrec fun x : Shape × GPart => x.1 := fst
  have hg : Primrec fun x : Shape × GPart => x.2 := snd
  have V : Primrec fun x : Shape × GPart => ltabOf x.1 x.2 := pr_ltabOf
  have h2 : Primrec fun x : Shape × GPart =>
      if x.2.lets.length = 0 then [] else (slotsG x.1 x.2).flatMap fun y => rdIds (ltabOf x.1 x.2) y.1 y.2.1 y.2.2 := by
    have q : Primrec₂ fun (x : Shape × GPart) (y : List ℕ × List ℕ × ℕ) => rdIds (ltabOf x.1 x.2) y.1 y.2.1 y.2.2 :=
      (pr_rdIds.comp (Primrec.pair (V.comp fst) snd) :).to₂
    have hf : Primrec fun x : Shape × GPart => (slotsG x.1 x.2).flatMap fun y => rdIds (ltabOf x.1 x.2) y.1 y.2.1 y.2.2 :=
      list_flatMap pr_slotsG q
    exact Primrec.ite (Primrec.eq.comp (list_length.comp (GPart.lets_primrec.comp hg)) (const 0)) (const []) hf
  have h3 : Primrec fun x : Shape × GPart => x.2.ans.flatMap (ansIds (ltabOf x.1 x.2) x.2.lets x.2.fac) := by
    have q : Primrec₂ fun (x : Shape × GPart) (a : AnsC) => ansIds (ltabOf x.1 x.2) x.2.lets x.2.fac a :=
      (pr_ansIds.comp (Primrec.pair (V.comp fst) (Primrec.pair (GPart.lets_primrec.comp (hg.comp fst))
        (Primrec.pair (GPart.fac_primrec.comp (hg.comp fst)) snd))) :).to₂
    exact list_flatMap (GPart.ans_primrec.comp hg) q
  have h4 : Primrec fun x : Shape × GPart => if x.2.brg = [] then [] else brgIds (ltabOf x.1 x.2) x.2.brg := by
    have hb : Primrec fun x : Shape × GPart => x.2.brg := GPart.brg_primrec.comp hg
    have hbr : Primrec fun x : Shape × GPart => brgIds (ltabOf x.1 x.2) x.2.brg :=
      (pr_brgIds.comp (Primrec.pair V hb) :)
    exact Primrec.ite (Primrec.eq.comp hb (const [])) (const []) hbr
  exact (list_append.comp (list_append.comp (list_append.comp pr_reqIds h2) h3) h4).to₂.of_eq fun _ _ => rfl


/-- The argument of the required identities: the code with the certificate of Lemma 45.1, the shape with its
grading part, and its layout. -/
abbrev IdsArg := (SheetCode × PrimCert) × (Shape × GPart) × Cols.ColsLayout

theorem slotIdsOf_primrec : Primrec₂ slotIdsOf :=
  (list_map (list_range.comp fst) (Primrec.pair (list_cons.comp (Primrec.pair (const 0) (Primrec.pair snd
    (const 0))) (const [])) (snd.comp fst)).to₂).to₂.of_eq fun _ _ => rfl

instance instPrimcodableDecE : Primcodable DecE :=
  inferInstanceAs (Primcodable (((ℕ × List ℕ) × (ℕ × List ℕ)) × (ℕ × ℕ) × (List MTok × List MTok)))

instance instPrimcodableTestT :
    Primcodable (List (List ℕ × List ℕ × List MTok) × List (List MTok × List MTok)) :=
  inferInstanceAs (Primcodable (List (List ℕ × List ℕ × List (ℕ × ℕ × ℕ)) ×
    List (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ))))

/-- The identities of the recorded dimensions of the conjugates are computed primitively recursively. -/
theorem dimIdsAll_primrec : Primrec fun x : Shape × GPart => dimIdsAll x.1 x.2 :=
  (list_flatMap (list_range.comp (list_length.comp (GPart.wraps_primrec.comp snd))) pr_wrapDimIds.to₂).of_eq
    fun _ => rfl

theorem reqIdsAll_computable :
    Computable fun x : IdsArg => reqIdsAll x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2 := by
  have hc : Computable fun x : IdsArg => x.1.1 := Computable.fst.comp Computable.fst
  have hw : Computable fun x : IdsArg => x.1.2 := Computable.snd.comp Computable.fst
  have hs0 : Computable fun x : IdsArg => x.2.1.1 := Computable.fst.comp (Computable.fst.comp Computable.snd)
  have hg : Computable fun x : IdsArg => x.2.1.2 := Computable.snd.comp (Computable.fst.comp Computable.snd)
  have hlay : Computable fun x : IdsArg => x.2.2 := Computable.snd.comp Computable.snd
  have hs : Computable fun x : IdsArg => x.2.1.1.fillUniv := (Shape.fillUniv_computable.comp hs0 :)
  have hpull : Computable fun x : IdsArg => OddPal.oddPullW x.1.1 x.1.2 :=
    (OddPal.oddPullW_computable.comp hc hw :)
  have hrows : Computable fun x : IdsArg => x.2.2.toRows := (Cols.toRows_primrec.to_comp.comp hlay :)
  have hmore : ∀ {t : IdsArg → Shape}, Computable t → Computable fun x : IdsArg => oddMoreW x.1.1 x.1.2 (t x) x.2.2 :=
    fun ht => (oddMoreW_computable.comp (Computable.pair (Computable.pair hc (Computable.pair ht hw)) hlay) :)
  have hcolIds : ∀ {t : IdsArg → Shape}, Computable t → Computable fun x : IdsArg =>
      Cols.colIds (t x) x.2.2 (OddPal.oddPullW x.1.1 x.1.2) :=
    fun ht => (Cols.colIds_primrec.to_comp.comp (Computable.pair ht hlay) hpull :)
  have hbr : Computable fun x : IdsArg => blkReq x.2.1.1.fillUniv x.2.2.toRows :=
    (blkReq_computable.comp (Computable.pair hs hrows) :)
  have hsz : Computable fun x : IdsArg => sizeReq x.2.1.1.fillUniv x.2.2.toRows :=
    (sizeReq_primrec.to_comp.comp (Computable.pair hs hrows) :)
  have hplain : Computable fun x : IdsArg => reqIdsPlain x.1.1 x.1.2 x.2.1.1.fillUniv x.2.2 :=
    (Computable.list_append.comp (Computable.list_append.comp (Computable.list_append.comp (hcolIds hs) hbr) hsz)
      (hmore hs)).of_eq fun _ => rfl
  have ht : Computable fun x : IdsArg => colShape x.2.1.1.fillUniv x.2.1.2 x.2.2 :=
    (colShape_primrec.to_comp.comp (Computable.pair (Computable.pair hs hg) hlay) :)
  have hV : Computable fun x : IdsArg => ltabOf x.2.1.1.fillUniv x.2.1.2 := (pr_ltabOf.to_comp.comp hs hg :)
  have hrdq : Computable₂ fun (x : IdsArg) (e : List ℕ × List ℕ × ℕ) =>
      rdIds (ltabOf x.2.1.1.fillUniv x.2.1.2) (olc e.1) (olc e.2.1) e.2.2 := by
    have e1 : Computable fun z : IdsArg × (List ℕ × List ℕ × ℕ) => z.2.1 := Computable.fst.comp Computable.snd
    have e2 : Computable fun z : IdsArg × (List ℕ × List ℕ × ℕ) => z.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have h1 : Computable fun z : IdsArg × (List ℕ × List ℕ × ℕ) => olc z.2.1 := olc_primrec.to_comp.comp e1
    have h2 : Computable fun z : IdsArg × (List ℕ × List ℕ × ℕ) => olc z.2.2.1 := olc_primrec.to_comp.comp e2
    have h3 : Computable fun z : IdsArg × (List ℕ × List ℕ × ℕ) => z.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    exact (pr_rdIds.to_comp.comp (Computable.pair (hV.comp Computable.fst) (Computable.pair h1 (Computable.pair h2 h3)))
      :).to₂
  have hrd : Computable fun x : IdsArg => (origGens x.2.2).flatMap fun e =>
      rdIds (ltabOf x.2.1.1.fillUniv x.2.1.2) (olc e.1) (olc e.2.1) e.2.2 :=
    comp_flatMap (origGens_primrec.to_comp.comp hlay :) hrdq
  have hdl : Computable fun x : IdsArg => decEntsLay x.2.1.1.fillUniv x.2.1.2 x.2.2 :=
    (decEntsLay_computable.comp (Computable.pair (Computable.pair hs hg) hlay) :)
  have hM : Computable fun x : IdsArg => x.2.1.1.fillUniv.mats.length :=
    (Computable.list_length.comp (Shape.mats_primrec.to_comp.comp hs) :)
  have hslq : Computable₂ fun (x : IdsArg) (e : DecE) =>
      slotIdsOf x.2.1.1.fillUniv.mats.length e.2.2.1 ++ slotIdsOf x.2.1.1.fillUniv.mats.length e.2.2.2 := by
    have h1 : Computable fun z : IdsArg × DecE => z.2.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have h2 : Computable fun z : IdsArg × DecE => z.2.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    exact (Computable.list_append.comp (slotIdsOf_primrec.to_comp.comp (hM.comp Computable.fst) h1)
      (slotIdsOf_primrec.to_comp.comp (hM.comp Computable.fst) h2) :).to₂
  have hslot : Computable fun x : IdsArg => (decEntsLay x.2.1.1.fillUniv x.2.1.2 x.2.2).flatMap fun e =>
      slotIdsOf x.2.1.1.fillUniv.mats.length e.2.2.1 ++ slotIdsOf x.2.1.1.fillUniv.mats.length e.2.2.2 :=
    comp_flatMap hdl hslq
  have hat : Computable fun x : IdsArg => (ansTestsAll x.2.1.1.fillUniv x.2.1.2 x.2.2).flatMap Prod.snd :=
    comp_flatMap (ansTestsAll_primrec.to_comp.comp (Computable.pair (Computable.pair hs hg) hlay) :)
      (Computable.snd.comp Computable.snd :
        Computable fun z : IdsArg × (List (List ℕ × List ℕ × List MTok) × List (List MTok × List MTok)) => z.2.2).to₂
  have hbsz : Computable fun x : IdsArg => Cols.blkSz (colShape x.2.1.1.fillUniv x.2.1.2 x.2.2) x.2.2 ++
      [decSzId (colShape x.2.1.1.fillUniv x.2.1.2 x.2.2, x.2.2)] :=
    (Computable.list_append.comp (blkSz_primrec.to_comp.comp (Computable.pair ht hlay))
      (Computable.list_cons.comp (decSzId_primrec.to_comp.comp (Computable.pair ht hlay))
        (Computable.const [])) :)
  have hbrg : Computable fun x : IdsArg => reqIdsBrg x.1.1 x.1.2 x.2.1.1.fillUniv x.2.1.2 x.2.2 :=
    (Computable.list_append.comp (Computable.list_append.comp (Computable.list_append.comp
      (Computable.list_append.comp (Computable.list_append.comp (hcolIds ht) hbsz) (hmore ht)) hrd) hat)
      hslot).of_eq fun _ => rfl
  have hb : Primrec fun x : IdsArg => x.2.1.2.brg := GPart.brg_primrec.comp (snd.comp (fst.comp snd))
  have hcase : Computable fun x : IdsArg => decide (x.2.1.2.brg = []) :=
    ((Primrec.eq.comp hb (const [])).decide :).to_comp
  have hgr : Computable fun x : IdsArg => reqIdsGraded x.2.1.1.fillUniv x.2.1.2 :=
    (reqIdsGraded_primrec.to_comp.comp hs hg :)
  have hse : Computable fun x : IdsArg => x.2.1.1.fillUniv.slotEqIds := (slotEqIds_computable.comp hs :)
  refine (Computable.list_append.comp (Computable.list_append.comp (Computable.cond hcase hplain hbrg) hgr)
    hse).of_eq fun x => ?_
  unfold reqIdsAll
  by_cases hb : x.2.1.2.brg = [] <;> simp [hb]

end Comp

end SymPlGH.Paper.PrintedRows

module

public import SymPlGH.Paper.Section14RecordProgramPieces
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# The exponents of the fixed scalars of a record in polynomial time (Lemma 14.38)

The exponent of a fixed scalar `c` in a record (`Record.scalarExponents`) counts the nodes `scalar c _` below the
content of the first face, with their multiplicity in `Record.below`. The counts below every node within `f` steps
form a table (`belowCounts`): a node counts itself, if it is a node `scalar c _`, and the counts of the nodes it
refers to within one step fewer. The tables are computed one step at a time by a fold of `|exprs| + 1` steps
(`scalarCountProgram`); a count within `f` steps is less than `4^f`, so the tables have polynomially many bits.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram lengthProgram_run
  bandProgram bandProgram_run eqP eqP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run addP addP_run)

/-! ## The counts in closed form -/

/-- A node of an expression is a node `scalar c _`. -/
def isScalarC (c : ℕ) : ENode → Bool
  | .scalar c' _ => decide (c' = c)
  | _ => false

/-- The sum of the entries of a table at the nodes that a node refers to. -/
def refsSum (T : List ℕ) (e : ENode) : ℕ := (e.refs.map fun j => T.getD j 0).sum

/-- **The counts below every node**, within `f` steps. -/
def belowCounts (r : Record) (c : ℕ) : ℕ → List ℕ
  | 0 => List.replicate r.exprs.length 0
  | f + 1 => (List.range r.exprs.length).map fun i =>
      (if isScalarC c (r.exprs.getD i (.cup 0)) then 1 else 0) + refsSum (belowCounts r c f) (r.exprs.getD i (.cup 0))

theorem getD_belowCounts_off (r : Record) (c : ℕ) {i : ℕ} (hi : r.exprs.length ≤ i) :
    ∀ f, (belowCounts r c f).getD i 0 = 0
  | 0 => by simp [belowCounts, List.getD_eq_getElem?_getD, hi]
  | f + 1 => by simp [belowCounts, List.getD_eq_getElem?_getD, hi]

/-- **The counts are the counts of the nodes below.** -/
theorem count_below (r : Record) (c : ℕ) : ∀ (f i : ℕ),
    ((r.below f i).filter fun j => isScalarC c (r.exprs.getD j (.cup 0))).length = (belowCounts r c f).getD i 0
  | 0, i => by
      rw [Record.below]
      by_cases hi : i < r.exprs.length
      · simp [belowCounts, List.getD_eq_getElem?_getD, hi]
      · rw [getD_belowCounts_off r c (by omega)]; rfl
  | f + 1, i => by
      have hfm : ∀ l : List ℕ, ((l.flatMap (r.below f)).filter fun j => isScalarC c (r.exprs.getD j (.cup 0))).length =
          (l.map fun j => (belowCounts r c f).getD j 0).sum := by
        intro l
        induction l with
        | nil => rfl
        | cons a l ih => simp only [List.flatMap_cons, List.filter_append, List.length_append, ih, List.map_cons,
            List.sum_cons, count_below r c f a]
      rw [Record.below, List.filter_cons]
      by_cases hi : i < r.exprs.length
      · have e : (belowCounts r c (f + 1)).getD i 0 =
            (if isScalarC c (r.exprs.getD i (.cup 0)) then 1 else 0) +
              refsSum (belowCounts r c f) (r.exprs.getD i (.cup 0)) := by
          simp [belowCounts, List.getD_eq_getElem?_getD, hi]
        rw [e, refsSum]
        split <;> simp only [List.length_cons, hfm] <;> simp <;> omega
      · have hc : r.exprs.getD i (.cup 0) = .cup 0 := by
          rw [List.getD_eq_getElem?_getD]; simp [show r.exprs.length ≤ i by omega]
        rw [getD_belowCounts_off r c (by omega), hc]
        simp [isScalarC, ENode.refs]

theorem scalarExponents_eq (r : Record) (c : ℕ) :
    r.scalarExponents c = (belowCounts r c (r.exprs.length + 1)).getD (r.faces.headD ([], [], 0)).2.2 0 := by
  rw [← count_below]
  unfold Record.scalarExponents
  congr 2

/-! ## The machine -/

/-- The entry of the fold: the scalar and the expressions. -/
abbrev entryBits : BitEncoding (ℕ × List ENode) := prodBitEncoding NB (listBitEncoding enodeBits)

/-- The input of one entry of the table: a node with the table, the scalar and the expressions. -/
abbrev cellBits : BitEncoding (ℕ × (List ℕ × (ℕ × List ENode))) := prodBitEncoding NB (prodBitEncoding LNB entryBits)

/-- The fields of the node of an entry. -/
def cellFields : Program (ℕ × (List ℕ × (ℕ × List ENode))) ENodeFields cellBits enodeFieldsBits :=
  enodeFieldsP (getDP (projectFirst NB _) ((projectSecond NB _).comp ((projectSecond LNB _).comp
    (projectSecond NB _))) (.cup 0))

/-- The entry of the table at the `k`-th number of the node. -/
def cellAt (k : ℕ) : Program (ℕ × (List ℕ × (ℕ × List ENode))) ℕ cellBits NB :=
  getDP (getDP (natProgram k) ((projectFirst LNB _).comp ((projectSecond NB _).comp cellFields)) 0)
    ((projectFirst LNB _).comp (projectSecond NB _)) 0

/-- The tag of the node of an entry. -/
def cellTag : Program (ℕ × (List ℕ × (ℕ × List ENode))) ℕ cellBits NB := (projectFirst NB _).comp cellFields

/-- **The machine of one entry of the next table.** -/
def cellProgram : Program (ℕ × (List ℕ × (ℕ × List ENode))) ℕ cellBits NB :=
  let tag := cellTag
  let a0 := getDP (natProgram 0) ((projectFirst LNB _).comp ((projectSecond NB _).comp cellFields)) 0
  let cc := (projectFirst NB _).comp ((projectSecond LNB _).comp (projectSecond NB _))
  let sc := ifProgram (bandProgram (isNatProgram tag 7) (eqP a0 cc)) (natProgram 1) (natProgram 0)
  let s01 := addP (cellAt 0) (cellAt 1)
  let any (ks : List ℕ) : Program _ Bool cellBits BB := ks.foldr (fun k b => SymPlGH.Record.Direct.CoreProg.borProgram
    (isNatProgram tag k) b) (constant _ BB false)
  addP sc (ifProgram (any [2, 6, 11, 12]) s01 (ifProgram (isNatProgram tag 15) (addP s01 (cellAt 2))
    (ifProgram (any [3, 7]) (cellAt 1) (ifProgram (any [4, 5, 13]) (cellAt 0) (natProgram 0)))))

theorem cellProgram_run (i : ℕ) (T : List ℕ) (c : ℕ) (exprs : List ENode) :
    cellProgram.run (i, T, c, exprs) =
      (if isScalarC c (exprs.getD i (.cup 0)) then 1 else 0) + refsSum T (exprs.getD i (.cup 0)) := by
  simp only [cellProgram, cellAt, cellTag, cellFields, addP_run, ifProgram_run, bandProgram_run, isNatProgram_run, eqP_run, getDP_run,
    natProgram_run, Program.comp_run, Function.comp_apply, projectFirst_run, projectSecond_run, enodeFieldsP_run,
    List.foldr_cons, List.foldr_nil, SymPlGH.Record.Direct.CoreProg.borProgram_run, constant_run]
  cases exprs.getD i (.cup 0) <;>
    simp [ENode.fields, isScalarC, refsSum, ENode.refs] <;> omega

/-- The step of the fold: the next table. -/
def tableStep : Program (List ℕ × (ℕ × List ENode)) (List ℕ) (prodBitEncoding LNB entryBits) LNB :=
  mapWithProgram (indicesP ((projectSecond NB _).comp (projectSecond LNB entryBits))) cellProgram

theorem tableStep_run (T : List ℕ) (c : ℕ) (exprs : List ENode) :
    tableStep.run (T, c, exprs) = (List.range exprs.length).map fun i =>
      (if isScalarC c (exprs.getD i (.cup 0)) then 1 else 0) + refsSum T (exprs.getD i (.cup 0)) := by
  simp only [tableStep, mapWithProgram_run, indicesP_run, Program.comp_run, Function.comp_apply, projectSecond_run]
  exact List.map_congr_left fun i _ => cellProgram_run i T c exprs

theorem stateAfter_countStep (r : Record) (c : ℕ) : ∀ f,
    stateAfter tableStep.run (List.replicate r.exprs.length 0) (List.replicate f (c, r.exprs)) = belowCounts r c f
  | 0 => rfl
  | f + 1 => by
      rw [List.replicate_succ', stateAfter_append_singleton, stateAfter_countStep r c f, tableStep_run]
      rfl

theorem refsSum_le (T : List ℕ) (B : ℕ) (hT : ∀ e ∈ T, e ≤ B) (e : ENode) : refsSum T e ≤ 3 * B := by
  have hg : ∀ j, T.getD j 0 ≤ B := fun j => by
    rw [List.getD_eq_getElem?_getD]
    rcases h : T[j]? with _ | x
    · simp
    · exact hT x (List.mem_of_getElem? h)
  have hs : ∀ l : List ℕ, (l.map fun j => T.getD j 0).sum ≤ l.length * B := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; have := hg a; nlinarith
  have hl : e.refs.length ≤ 3 := by cases e <;> simp [ENode.refs]
  have := hs e.refs
  unfold refsSum
  nlinarith

theorem belowCounts_le (r : Record) (c : ℕ) : ∀ f, ∀ e ∈ belowCounts r c f, e < 4 ^ f
  | 0, e, he => by rw [belowCounts] at he; rw [List.eq_of_mem_replicate he]; simp
  | f + 1, e, he => by
      simp only [belowCounts, List.mem_map, List.mem_range] at he
      obtain ⟨i, -, rfl⟩ := he
      have h := refsSum_le (belowCounts r c f) (4 ^ f - 1) (fun e he => by
        have := belowCounts_le r c f e he; omega) (r.exprs.getD i (.cup 0))
      have h4 : 1 ≤ 4 ^ f := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ]
      split <;> omega

/-- The input of the count: the scalar and the record. -/
abbrev countInBits : BitEncoding (ℕ × Record) := prodBitEncoding NB recordData

/-- The expressions of the record of the input. -/
def countExprs : Program (ℕ × Record) (List ENode) countInBits (listBitEncoding enodeBits) :=
  exprsP (projectSecond NB recordData)

/-- The first table: zero at every node. -/
def countInit : Program (ℕ × Record) (List ℕ) countInBits LNB := mapWithProgram (indicesP countExprs) (constant _ NB 0)

/-- The entries of the fold: the scalar and the expressions, `|exprs| + 1` times. -/
def countEntries : Program (ℕ × Record) (List (ℕ × List ENode)) countInBits (listBitEncoding entryBits) :=
  mapWithProgram (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (natProgram 0) (indicesP countExprs))
    (inProgram ((projectFirst NB recordData).fanout countExprs))

/-- The node of the content of the first face. -/
def countRoot : Program (ℕ × Record) ℕ countInBits NB :=
  (projectSecond _ NB).comp ((projectSecond LNB _).comp (getDP (natProgram 0) (facesP (projectSecond NB recordData))
    ([], [], 0)))

theorem countInit_run (c : ℕ) (r : Record) : countInit.run (c, r) = List.replicate r.exprs.length 0 := by
  simp [countInit, countExprs, List.map_const']

theorem countEntries_run (c : ℕ) (r : Record) :
    countEntries.run (c, r) = List.replicate (r.exprs.length + 1) (c, r.exprs) := by
  simp [countEntries, countExprs, List.map_const', List.replicate_succ]

theorem countRoot_run (c : ℕ) (r : Record) : countRoot.run (c, r) = (r.faces.headD ([], [], 0)).2.2 := by
  simp only [countRoot, Program.comp_run, Function.comp_apply, projectSecond_run, getDP_run, natProgram_run, facesP_run]
  cases r.faces <;> rfl

/-- **The exponent of a fixed scalar in a record**, in polynomial time. -/
def scalarCountProgram : Program (ℕ × Record) ℕ countInBits NB :=
  getDP countRoot ((projectSecond unaryNatBitEncoding LNB).comp
    ((cappedThreadFold LNB entryBits tableStep []).comp
      (((physicalMonomialBudget countInBits 16 3).fanout countInit).fanout countEntries))) 0

theorem natSize_pow_four (f : ℕ) {e : ℕ} (h : e < 4 ^ f) : NB.size e ≤ 2 * f := by
  rw [natBitEncoding_size_eq_natSize, Nat.size_le]
  calc e < 4 ^ f := h
    _ = 2 ^ (2 * f) := by rw [pow_mul]; norm_num

theorem length_exprs_le (c : ℕ) (r : Record) : r.exprs.length ≤ countInBits.size (c, r) := by
  have h1 := length_le_listBitEncodingSize enodeBits r.exprs
  have h2 : (listBitEncoding enodeBits).size r.exprs ≤ recordData.size r := by
    change _ ≤ recordFieldsBits.size r.fields
    simp only [recordFieldsBits, prodBitEncoding_size, Record.fields]
    omega
  have h3 : recordData.size r ≤ countInBits.size (c, r) := by simp only [countInBits, prodBitEncoding_size]; omega
  omega

theorem countPrefix (c : ℕ) (r : Record) : ∀ consumed remaining : List (ℕ × List ENode),
    List.replicate (r.exprs.length + 1) (c, r.exprs) = consumed ++ remaining →
    LNB.size (stateAfter tableStep.run (List.replicate r.exprs.length 0) consumed) ≤
      16 * (countInBits.size (c, r) + 1) ^ 3 := by
  intro consumed remaining h
  have hL := length_exprs_le c r
  have hc : consumed = List.replicate consumed.length (c, r.exprs) :=
    List.eq_replicate_iff.2 ⟨rfl, fun y hy => List.eq_of_mem_replicate (h ▸ List.mem_append_left _ hy)⟩
  have hcl : consumed.length ≤ r.exprs.length + 1 := by have := congrArg List.length h; simp at this; omega
  rw [hc, stateAfter_countStep]
  have hb := listBitEncoding_size_le natBitEncoding (belowCounts r c consumed.length) (2 * consumed.length)
    fun e he => natSize_pow_four _ (belowCounts_le r c _ e he)
  have hlen : (belowCounts r c consumed.length).length = r.exprs.length := by
    cases consumed.length <;> simp [belowCounts]
  change LNB.size _ ≤ _ at hb
  rw [hlen] at hb
  have h1 : r.exprs.length * (2 * consumed.length + 1) ≤
      countInBits.size (c, r) * (2 * countInBits.size (c, r) + 3) := Nat.mul_le_mul hL (by omega)
  nlinarith

theorem scalarCountProgram_run (c : ℕ) (r : Record) : scalarCountProgram.run (c, r) = r.scalarExponents c := by
  have e : scalarCountProgram.run (c, r) = (((cappedThreadFold LNB entryBits tableStep []).run
      (((physicalMonomialBudget countInBits 16 3).run (c, r), countInit.run (c, r)), countEntries.run (c, r))).2).getD
        (countRoot.run (c, r)) 0 := by
    simp only [scalarCountProgram, getDP_run]
    rfl
  rw [e, physicalMonomialBudget_run, countInit_run, countEntries_run, countRoot_run,
    cappedThreadFold_run_of_prefixBound _ _ _ _ _ _ _ (countPrefix c r)]
  simp only [foldWords_eq_stateAfter]
  rw [stateAfter_countStep, scalarExponents_eq]

end SymPlGH.Paper.Section14Record

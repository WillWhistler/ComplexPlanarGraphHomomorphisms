module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapFoldTrack
public import SymPlGH.Evaluation.Odd.Record.EntriesProgram
public import SymPlGH.Evaluation.Odd.Record.CombEntriesProgram

/-!
# The entries of the fold of the ambient vector of a label

Lemma 15.24 (the cap system read in the labels by `⟨P e_i, g_j⟩ = ⟨e_i, g_j⟩`).

The fold of the ambient vector of a label `ℓ` runs on the tree of intervals of the fold of the cap system, with the same
keys and members; only the vectors of its leaves and the vector schemes of its joins differ. Its preorder entries are
read from those of the fold along any track of the same tree (`relabelEntries`): a leaf entry keeps its member code and
its pieces with their class codes and takes the values of the leaf at the coefficient rows of the label read at the
position of its pieces (`labelRows`: the unit at the empty word, the row of the label at a piece); a join entry takes
the scheme of the track of one ambient vector (`vschA`) (`relabel_preEntries`). As a program, the position of the
pieces of an entry is the number of pieces of the entries before it (`relabelProgram`, `relabelProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinCore JoinProg KeyProg CombProg
open scoped BigOperators

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## The rows of a label at a leaf -/

/-- The pairs of pieces and class codes of an entry. -/
def entryChunk {K : Type} (e : EntryU K) : List (ℕ × ℕ) := e.1.2.2.2

variable (R) in
/-- The coefficient row of the unit of `R` over the vectors of the multiplier position. -/
def unitRow : List L.K := (List.range R.rdim).map fun q => R.regAt R.unit q

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (codesAt rowsCoeff unitRow)

variable (V) in
/-- **The coefficient rows of the ambient vector of a label at a leaf** whose pieces with their class codes are
`chunk`, starting at the position `s` of the word: the unit at the empty word, the row of the label read at its entry
`s` at a piece. -/
def labelRows (ℓ : List (ℕ × ℕ)) (s : ℕ) (chunk : List (ℕ × ℕ)) : List (List L.K) :=
  if chunk.length = 0 then [unitRow R] else [V.rowOf (chunk.getD 0 (0, 0)).1 ℓ s]

/-- The label rows of a chunk form one row. -/
theorem length_labelRows (ℓ : List (ℕ × ℕ)) (s : ℕ) (chunk : List (ℕ × ℕ)) :
    (V.labelRows ℓ s chunk).length = 1 := by
  unfold labelRows
  split <;> rfl

/-- **The rows of a label give the coefficients of its ambient vector at a leaf** of at most one piece. -/
theorem rowsCoeff_labelRows (ℓ : List (ℕ × ℕ)) (s : ℕ) (gc : ℕ → ℕ) {U : List (Fin V.pieces)} (hU : U.length ≤ 1)
    (q : ℕ) (hq : q < V.posDimU U) :
    rowsCoeff (V.labelRows ℓ s ((U.map Fin.val).zip (codesAt gc s U.length))) 0 q =
      V.ambLeafCoeff U (ℓ.drop s) q := by
  match U, hU with
  | [], _ =>
    have hq' : q < R.rdim := hq
    simp only [labelRows, List.map_nil, List.zip_nil_left, List.length_nil, ite_true, rowsCoeff, List.getD_cons_zero,
      unitRow]
    rw [List.getD_eq_getElem _ _ (by simpa using hq'), List.getElem_map, List.getElem_range]
    rfl
  | [P], _ =>
    have hc : ((([P] : List (Fin V.pieces)).map Fin.val).zip (codesAt gc s 1)) = [(P.val, gc s)] := by
      simp [codesAt]
    rw [List.length_singleton, hc]
    simp only [labelRows, List.length_singleton, Nat.one_ne_zero, ite_false, rowsCoeff, List.getD_cons_zero]
    exact V.getD_rowOf P ℓ s q
  | _ :: _ :: _, h => exact absurd h (by simp)

end VerShared

namespace VerificationData
open VerShared (VTrack dim_ambTrack length_labelRows rowsCoeff_labelRows)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## The entries of the fold of a label -/

section Entries

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

variable (R) in
/-- **The vector scheme of a join of the track of one ambient vector**: one vector on each half and at the join, the
product of the two. -/
def vschA (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) : List (List (VTerm L.K)) :=
  trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) 1 1 1
    fun i c₁ c₂ => if c₁ = i ∧ c₂ = i then 1 else 0

variable (V) in
/-- **The entry of the fold of the ambient vector of a label** read from an entry at the same node, the pieces of the
entry starting at the position `s`: the values of a leaf at the rows of the label, the scheme of one ambient vector at
a join. -/
def relabelEntry (ℓ : List (ℕ × ℕ)) (s : ℕ) (e : EntryU L.K) : EntryU L.K :=
  if e.1.1 then ((true, ((V.leafProgram Fam eι (Γ₀ ++ lineUnits R)).run ((e.1.2.2.2.map Prod.fst, e.1.2.2.1),
      V.labelRows ℓ s e.1.2.2.2), e.1.2.2)), ([], ([], ([], 0))))
  else joinEntryU (vschA R Γ₀)

variable (V) in
/-- **The entries of the fold of the ambient vector of a label** from the entries of a fold on the same tree, the
pieces of the first entry starting at the position `s`. -/
def relabelEntries (ℓ : List (ℕ × ℕ)) : ℕ → List (EntryU L.K) → List (EntryU L.K)
  | _, [] => []
  | s, e :: es => V.relabelEntry Fam eι Γ₀ ℓ s e :: relabelEntries ℓ (s + (entryChunk e).length) es

/-- **The pieces of the entries of the fold along a track are the pieces of its word.** -/
theorem chunks_preEntries_jvOfTrack : ∀ (i : Fam.ι) (s : ℕ) {t : ITree V.pieces} (S : V.VTrack t),
    (((V.jvOfTrack Fam eι Γ₀ gc i s S).preEntries (x₀U L.K)).map fun e => (entryChunk e).length).sum =
      t.word.length
  | i, s, _, .leaf U k A => by
    rw [jvOfTrack_leaf]
    simp only [JVTreeX.preEntries, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      entryChunk]
    exact length_extU Fam eι gc i s U
  | i, s, _, .node (l := l) a b k κ => by
    rw [jvOfTrack_node]
    simp only [JVTreeX.preEntries, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
      chunks_preEntries_jvOfTrack i s a, chunks_preEntries_jvOfTrack _ _ b, ITree.word_node, List.length_append]
    simp [entryChunk, x₀U]
/-- **The entries of the fold of a label at every position**: the entry at `t` read at the position of the pieces of
the entries before it. -/
theorem relabelEntries_eq_range (ℓ : List (ℕ × ℕ)) (d : EntryU L.K) : ∀ (s : ℕ) (es : List (EntryU L.K)),
    V.relabelEntries Fam eι Γ₀ ℓ s es = (List.range es.length).map fun t =>
      V.relabelEntry Fam eι Γ₀ ℓ (s + ((es.take t).map entryChunk).flatten.length) (es[t]?.getD d)
  | _, [] => rfl
  | s, e :: es => by
    rw [relabelEntries, relabelEntries_eq_range ℓ d _ es, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, List.take_succ_cons, List.map_cons, List.flatten_cons, List.length_append,
      List.getElem?_cons_succ, Nat.add_assoc]


end Entries

/-! ## The program -/

section Program

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K))

end Program
end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (unitRow)
section Program
variable {M : ℕ} (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K))

variable (V) in
/-- **The coefficient rows of a label at a leaf as a program** (`labelRows`), on the label, the position and the pieces
with their class codes. -/
def labelRowsP : Program (List (ℕ × ℕ) × (ℕ × List (ℕ × ℕ))) (List (List (recPres L).K))
    (prodBitEncoding PL (prodBitEncoding NB PL)) (LeafProg.KLL L) :=
  let I := prodBitEncoding PL (prodBitEncoding NB PL)
  let ℓ : Program _ (List (ℕ × ℕ)) I PL := projectFirst PL _
  let s : Program _ ℕ I NB := (projectFirst NB PL).comp (projectSecond PL _)
  let chunk : Program _ (List (ℕ × ℕ)) I PL := (projectSecond NB PL).comp (projectSecond PL _)
  let p : Program _ ℕ I NB := (projectFirst NB NB).comp ((getAt PB (0, 0)).comp ((kConst 0).fanout chunk))
  let row := (rowOfProgram L (Fintype.card R.Reg) V.rowTab).comp (ℓ.fanout (s.fanout p))
  kIf (LeafProg.KLL L) (kEq ((lengthFramedList PB).comp chunk) (kConst 0))
    (constant I (LeafProg.KLL L) [unitRow R]) ((singletonFramedList (LeafProg.KL L)).comp row)

/-- The label-rows program computes the label rows. -/
theorem labelRowsP_run (ℓ : List (ℕ × ℕ)) (s : ℕ) (chunk : List (ℕ × ℕ)) :
    (V.labelRowsP).run (ℓ, (s, chunk)) = V.labelRows ℓ s chunk := by
  simp only [labelRowsP, kIf_run, kEq_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, lengthFramedList_run, singletonFramedList_run, selectFramedListGetD_run]
  rw [← V.rowOf_eq_run]
  rcases chunk with _ | ⟨p, chunk⟩ <;> rfl

end Program
end VerShared

namespace VerificationData
open VerShared (labelRowsP_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
section Program
variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K))

/-- The pairs of pieces and class codes of an entry as a program. -/
def chunkP : Program (EntryU (recPres L).K) (List (ℕ × ℕ)) (entryUBits L) PL :=
  (projectSecond NB PL).comp ((projectSecond (nodeValBits (recPres L)) entryCtxBits).comp
    ((projectSecond BB _).comp (projectFirst _ (joinDataBits (recPres L)))))

variable (V) in
/-- **The entry of the fold of a label as a program** (`relabelEntry`), on the label, the position of the pieces of the
entry and the entry. -/
def relabelEntryP : Program (List (ℕ × ℕ) × (ℕ × EntryU (recPres L).K)) (EntryU (recPres L).K)
    (prodBitEncoding PL (prodBitEncoding NB (entryUBits L))) (entryUBits L) :=
  let I := prodBitEncoding PL (prodBitEncoding NB (entryUBits L))
  let ℓ : Program _ (List (ℕ × ℕ)) I PL := projectFirst PL _
  let s : Program _ ℕ I NB := (projectFirst NB (entryUBits L)).comp (projectSecond PL _)
  let e : Program _ (EntryU (recPres L).K) I (entryUBits L) := (projectSecond NB (entryUBits L)).comp (projectSecond PL _)
  let head := (projectFirst _ (joinDataBits (recPres L))).comp e
  let flag := (projectFirst BB _).comp head
  let ctx := (projectSecond (nodeValBits (recPres L)) entryCtxBits).comp ((projectSecond BB _).comp head)
  let m := (projectFirst NB PL).comp ctx
  let chunk := (projectSecond NB PL).comp ctx
  let rows := (V.labelRowsP).comp (ℓ.fanout (s.fanout chunk))
  let val := (V.leafProgram Fam eι (Γ₀ ++ lineUnits R)).comp
    ((((mapFramedList (projectFirst NB NB)).comp chunk).fanout m).fanout rows)
  let leafE := ((constant I BB true).fanout (val.fanout ctx)).fanout
    (constant I (joinDataBits (recPres L)) ([], ([], ([], 0))))
  let joinE := constant I (entryUBits L) (joinEntryU (vschA R Γ₀))
  (selectByBool (entryUBits L)).comp (flag.fanout (leafE.fanout joinE))

/-- The relabelling program computes the relabelled entry. -/
theorem relabelEntryP_run (ℓ : List (ℕ × ℕ)) (s : ℕ) (e : EntryU L.K) :
    (V.relabelEntryP Fam eι Γ₀).run (ℓ, (s, e)) = V.relabelEntry Fam eι Γ₀ ℓ s e := by
  obtain ⟨⟨flag, x, m, chunk⟩, jd⟩ := e
  simp only [relabelEntryP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    selectByBool_run, mapFramedList_run, labelRowsP_run]
  cases flag <;> rfl

variable (V) in
/-- **The entries of the fold of a label as a program** (`relabelEntries` from the position `0`): the entry at `t` read
at the number of pieces of the entries before it. -/
def relabelProgram : Program (List (ℕ × ℕ) × List (EntryU (recPres L).K)) (List (EntryU (recPres L).K))
    (prodBitEncoding PL (listBitEncoding (entryUBits L))) (listBitEncoding (entryUBits L)) :=
  let XB := prodBitEncoding PL (listBitEncoding (entryUBits L))
  let IB := prodBitEncoding NB XB
  let es : Program (List (ℕ × ℕ) × List (EntryU (recPres L).K)) (List (EntryU (recPres L).K)) XB
    (listBitEncoding (entryUBits L)) := projectSecond PL _
  let t : Program (ℕ × (List (ℕ × ℕ) × List (EntryU (recPres L).K))) ℕ IB NB := projectFirst NB XB
  let x : Program (ℕ × (List (ℕ × ℕ) × List (EntryU (recPres L).K))) (List (ℕ × ℕ) × List (EntryU (recPres L).K))
    IB XB := projectSecond NB XB
  let ℓ := (projectFirst PL (listBitEncoding (entryUBits L))).comp x
  let esI := (projectSecond PL (listBitEncoding (entryUBits L))).comp x
  let chunks := (mapFramedList chunkP).comp esI
  let off := (lengthFramedList PB).comp ((flattenFramedList PB).comp ((takeFramedList PL).comp (t.fanout chunks)))
  let e := (getAt (entryUBits L) (joinEntryU [])).comp (t.fanout esI)
  mapOver ((rangeLen (entryUBits L)).comp es) ((V.relabelEntryP Fam eι Γ₀).comp (ℓ.fanout (off.fanout e)))

/-- **The program of the entries of the fold of a label computes them** (Section 15). -/
theorem relabelProgram_run (ℓ : List (ℕ × ℕ)) (es : List (EntryU L.K)) :
    (V.relabelProgram Fam eι Γ₀).run (ℓ, es) = V.relabelEntries Fam eι Γ₀ ℓ 0 es := by
  rw [relabelEntries_eq_range Fam eι Γ₀ ℓ (joinEntryU []) 0 es]
  simp only [relabelProgram, mapOver_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    rangeLen_run, mapFramedList_run, takeFramedList_run, flattenFramedList_run, lengthFramedList_run,
    selectFramedListGetD_run, Nat.zero_add]
  refine List.map_congr_left fun t _ => ?_
  rw [← List.map_take]
  exact relabelEntryP_run Fam eι Γ₀ ℓ _ _

end Program

end VerificationData

end SymPlGH.Evaluation.Odd.Record

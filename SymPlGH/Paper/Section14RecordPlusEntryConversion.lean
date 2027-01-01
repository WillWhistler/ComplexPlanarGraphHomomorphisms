module

public import SymPlGH.Paper.Section14RecordPlusEntryBridgeRoot
public import SymPlGH.Even.Direct.Core.CoreListOps
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramBasics

/-!
# The conversion of the tuples as a program (Lemma 14.37)

The conversion of a public tuple of labels to a private one, for the entry of the table of `D⁺` through its
evaluation expression, is a program on the queries (`conversionP`). From the input it reads the sources of the
private positions (`srcP`) and the forced labels of the public variables (`forcedP`). From the query it reads a
proposed private tuple (`propP`). It rejects a tuple that misses a forced label, and otherwise fills every kept
position with its public label and every added one with the proposed label. Its run on a tuple of the public
positions has the form required by the comparison on the sites (`conversionP_run_ofFn`): reject off the forced
labels, otherwise the site tuple of the proposal.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run enumProgram enumProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run optMapProgram optMapProgram_run)

variable {Ctx : Type} {cb : BitEncoding Ctx} {d : ℕ}

/-- The test of one forced label at a public tuple: absent, or the label of the tuple at its position. -/
def forcedOKb (forced : List (Option (Fin d))) (y : List (Fin d)) : Bool :=
  (forced.mapIdx fun i o => (o.isNone || decide (y[i]? = o))).all id

/-- The private tuple of the kept positions filled from a public tuple and the added ones from a proposal. -/
def fillTuple (dflt : Fin d) (src : List (Option ℕ)) (y w : List (Fin d)) : List (Fin d) :=
  src.mapIdx fun j o => match o with
    | some i => if i < y.length then y.getD i dflt else w.getD j dflt
    | none => w.getD j dflt

theorem forcedOKb_iff (forced : List (Option (Fin d))) (y : List (Fin d)) :
    forcedOKb forced y = true ↔ ForcedOK forced y := by
  unfold forcedOKb ForcedOK
  rw [List.all_eq_true]
  constructor
  · intro h i c hi
    have hlt : i < forced.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hi
      cases hi
    have hfi : forced[i] = some c := by
      rw [List.getElem?_eq_getElem hlt] at hi
      exact Option.some.inj hi
    have := h _ (List.mem_mapIdx.mpr ⟨i, by simpa using hlt, rfl⟩)
    simp only [List.getElem_mapIdx, hfi, Option.isNone_some, Bool.false_or, id, decide_eq_true_eq] at this
    exact this
  · intro h b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hb
    cases ho : forced[i] with
    | none => rfl
    | some c =>
        have := h i c (by rw [List.getElem?_eq_getElem hi, ho])
        simp [this]

theorem map_mapIdx_pairC {α β : Type} (g : ℕ × α → β) (l : List α) :
    (l.mapIdx fun k a => (k, a)).map g = l.mapIdx fun k a => g (k, a) := by
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp

variable (dflt : Fin d)

local notation "FB" => finBitEncoding d
local notation "LFB" => listBitEncoding (finBitEncoding d)

/-- The test of one forced label, as a program on an entry of the enumerated forced labels and the query. -/
def forcedEntryP :
    Program ((ℕ × Option (Fin d)) × RecordEntryQuery Ctx d) Bool
      (prodBitEncoding (prodBitEncoding NB (optionBitEncoding FB)) (recordEntryQueryBits cb)) BB :=
  let E := prodBitEncoding (prodBitEncoding NB (optionBitEncoding FB)) (recordEntryQueryBits (d := d) cb)
  let ent : Program ((ℕ × Option (Fin d)) × RecordEntryQuery Ctx d) (ℕ × Option (Fin d)) E _ :=
    projectFirst _ _
  let qry : Program ((ℕ × Option (Fin d)) × RecordEntryQuery Ctx d) (RecordEntryQuery Ctx d) E _ :=
    projectSecond _ _
  let idx := (projectFirst NB (optionBitEncoding FB)).comp ent
  let o := (projectSecond NB (optionBitEncoding FB)).comp ent
  let y := (projectSecond cb LFB).comp qry
  let look := (selectOptionalFramedList FB).comp (idx.fanout y)
  (ofFiniteDomain (prodBitEncoding (optionBitEncoding FB) (optionBitEncoding FB)) BB
    (fun p : Option (Fin d) × Option (Fin d) => p.1.isNone || decide (p.2 = p.1))).comp (o.fanout look)

@[simp] theorem forcedEntryP_run (e : ℕ × Option (Fin d)) (q : RecordEntryQuery Ctx d) :
    (forcedEntryP (cb := cb)).run (e, q) = (e.2.isNone || decide (q.2[e.1]? = e.2)) := by
  simp [forcedEntryP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    selectOptionalFramedList_run, ofFiniteDomain_run]

/-- **The test of the forced labels** of a query. -/
def forcedOKP (forcedP : Program Ctx (List (Option (Fin d))) cb (listBitEncoding (optionBitEncoding FB))) :
    Program (RecordEntryQuery Ctx d) Bool (recordEntryQueryBits cb) BB :=
  allBoolFramedListProgram.comp (mapWithProgram (enumProgram (forcedP.comp (projectFirst cb LFB))) forcedEntryP)

theorem forcedOKP_run (forcedP : Program Ctx (List (Option (Fin d))) cb (listBitEncoding (optionBitEncoding FB)))
    (q : RecordEntryQuery Ctx d) : (forcedOKP forcedP).run q = forcedOKb (forcedP.run q.1) q.2 := by
  unfold forcedOKP
  rw [Bool.eq_iff_iff, Program.comp_run, allBoolFramedListProgram_eq_true_iff, mapWithProgram_run, enumProgram_run]
  unfold forcedOKb
  simp only [Program.comp_run, projectFirst_run, map_mapIdx_pairC, forcedEntryP_run, List.all_eq_true, id]

/-- The fill of one private position, as a program on an entry of the enumerated sources, the proposal and the
query. -/
def fillEntryP :
    Program ((ℕ × Option ℕ) × (List (Fin d) × RecordEntryQuery Ctx d)) (Fin d)
      (prodBitEncoding (prodBitEncoding NB (optionBitEncoding NB)) (prodBitEncoding LFB (recordEntryQueryBits cb)))
      FB :=
  let E := prodBitEncoding (prodBitEncoding NB (optionBitEncoding NB))
    (prodBitEncoding LFB (recordEntryQueryBits (d := d) cb))
  let ent : Program ((ℕ × Option ℕ) × (List (Fin d) × RecordEntryQuery Ctx d)) (ℕ × Option ℕ) E _ :=
    projectFirst _ _
  let rest : Program ((ℕ × Option ℕ) × (List (Fin d) × RecordEntryQuery Ctx d)) (List (Fin d) ×
      RecordEntryQuery Ctx d) E _ := projectSecond _ _
  let j := (projectFirst NB (optionBitEncoding NB)).comp ent
  let o := (projectSecond NB (optionBitEncoding NB)).comp ent
  let w := (projectFirst LFB (recordEntryQueryBits (d := d) cb)).comp rest
  let y := (projectSecond cb LFB).comp ((projectSecond LFB (recordEntryQueryBits (d := d) cb)).comp rest)
  let dw := getDP j w dflt
  let i := (optionGetD NB 0).comp o
  ifProgram ((optionIsSome NB).comp o)
    (ifProgram (ltP i ((lengthFramedList FB).comp y)) (getDP i y dflt) dw) dw

@[simp] theorem fillEntryP_run (e : ℕ × Option ℕ) (w : List (Fin d)) (q : RecordEntryQuery Ctx d) :
    (fillEntryP dflt (cb := cb)).run (e, (w, q)) = match e.2 with
      | some i => if i < q.2.length then q.2.getD i dflt else w.getD e.1 dflt
      | none => w.getD e.1 dflt := by
  rcases e with ⟨j, o⟩
  cases o with
  | none =>
      simp [fillEntryP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
        optionIsSome_run]
  | some i =>
      simp [fillEntryP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
        optionIsSome_run, optionGetD_run, lengthFramedList_run]
      by_cases hi : i < q.2.length <;> simp [hi]

/-- The private tuple filled from the query and a proposal, as a program. -/
def fillP (srcP : Program Ctx (List (Option ℕ)) cb (listBitEncoding (optionBitEncoding NB))) :
    Program (List (Fin d) × RecordEntryQuery Ctx d) (List (Fin d)) (prodBitEncoding LFB (recordEntryQueryBits cb))
      LFB :=
  mapWithProgram (enumProgram (srcP.comp ((projectFirst cb LFB).comp (projectSecond LFB (recordEntryQueryBits cb)))))
    (fillEntryP dflt)

theorem fillP_run (srcP : Program Ctx (List (Option ℕ)) cb (listBitEncoding (optionBitEncoding NB)))
    (w : List (Fin d)) (q : RecordEntryQuery Ctx d) :
    (fillP dflt srcP).run (w, q) = fillTuple dflt (srcP.run q.1) q.2 w := by
  unfold fillP fillTuple
  rw [mapWithProgram_run, enumProgram_run]
  simp only [Program.comp_run, projectFirst_run, projectSecond_run, map_mapIdx_pairC, fillEntryP_run]

/-- **The conversion of the tuples**: reject a query missing a forced label; otherwise fill the private positions from
the query at the kept positions and from the proposal at the added ones, and reject where there is no proposal. -/
def conversionP (srcP : Program Ctx (List (Option ℕ)) cb (listBitEncoding (optionBitEncoding NB)))
    (forcedP : Program Ctx (List (Option (Fin d))) cb (listBitEncoding (optionBitEncoding FB)))
    (propP : Program (RecordEntryQuery Ctx d) (Option (List (Fin d))) (recordEntryQueryBits cb)
      (optionBitEncoding LFB)) :
    Program (RecordEntryQuery Ctx d) (Option (List (Fin d))) (recordEntryQueryBits cb) (optionBitEncoding LFB) :=
  ifProgram (forcedOKP forcedP) (optMapProgram propP (Program.identity _) (fillP dflt srcP) [] [])
    (constant _ _ none)

theorem conversionP_run (srcP : Program Ctx (List (Option ℕ)) cb (listBitEncoding (optionBitEncoding NB)))
    (forcedP : Program Ctx (List (Option (Fin d))) cb (listBitEncoding (optionBitEncoding FB)))
    (propP : Program (RecordEntryQuery Ctx d) (Option (List (Fin d))) (recordEntryQueryBits cb)
      (optionBitEncoding LFB)) (q : RecordEntryQuery Ctx d) :
    (conversionP dflt srcP forcedP propP).run q =
      if forcedOKb (forcedP.run q.1) q.2 then (propP.run q).map (fillTuple dflt (srcP.run q.1) q.2) else none := by
  unfold conversionP
  rw [ifProgram_run, forcedOKP_run, optMapProgram_run]
  simp only [Program.identity_run, fillP_run, constant_run]

/-- The fill of a tuple of the public positions is the site tuple of the proposal read with the default. -/
theorem fillTuple_ofFn {M N : ℕ} (src : List (Option ℕ)) (hl : src.length = M) (z : Fin N → Fin d)
    (w : List (Fin d)) :
    fillTuple dflt src (List.ofFn z) w =
      List.ofFn (siteTuple (srcFin (N := N) src : Fin M → Option (Fin N)) z fun j => w.getD j.val dflt) := by
  subst hl
  apply List.ext_getElem (by simp [fillTuple])
  intro j h₁ h₂
  simp only [fillTuple, List.getElem_mapIdx, List.getElem_ofFn, siteTuple, srcFin]
  have hj : j < src.length := by simpa [fillTuple] using h₁
  rw [List.getElem?_eq_getElem hj, Option.bind_some]
  cases hs : src[j] with
  | none => rfl
  | some i =>
      by_cases hi : i < N
      · simp [hi, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      · simp [hi]

/-- **The conversion has the form of the comparison on the sites**: at a tuple of the public positions it rejects
off the forced labels and otherwise gives the site tuple of the proposal. -/
theorem conversionP_run_ofFn (srcP : Program Ctx (List (Option ℕ)) cb (listBitEncoding (optionBitEncoding NB)))
    (forcedP : Program Ctx (List (Option (Fin d))) cb (listBitEncoding (optionBitEncoding FB)))
    (propP : Program (RecordEntryQuery Ctx d) (Option (List (Fin d))) (recordEntryQueryBits cb)
      (optionBitEncoding LFB)) (x : Ctx) {M N : ℕ} (hs : (srcP.run x).length = M) (hf : (forcedP.run x).length = N)
    (z : Fin N → Fin d) :
    (conversionP dflt srcP forcedP propP).run (x, List.ofFn z) =
      if ∀ i c, forcedFin (forcedP.run x) i = some c → z i = c then
        ((propP.run (x, List.ofFn z)).map fun w (j : Fin M) => w.getD j.val dflt).map
          fun w => List.ofFn (siteTuple (srcFin (srcP.run x)) z w)
      else none := by
  rw [conversionP_run]
  have hb : forcedOKb (forcedP.run x) (List.ofFn z) = true ↔
      ∀ i c, forcedFin (forcedP.run x) i = some c → z i = c := by
    rw [forcedOKb_iff]
    exact forcedOK_ofFn_iff _ hf z
  by_cases hc : ∀ i c, forcedFin (forcedP.run x) i = some c → z i = c
  · rw [if_pos (hb.mpr hc), if_pos hc, Option.map_map]
    refine congrArg (fun f => Option.map f _) (funext fun w => ?_)
    exact fillTuple_ofFn dflt _ hs z w
  · have : forcedOKb (forcedP.run x) (List.ofFn z) = false := by
      cases h : forcedOKb (forcedP.run x) (List.ofFn z)
      · rfl
      · exact absurd (hb.mp h) hc
    rw [this, if_neg hc]
    rfl

end SymPlGH.Paper.Section14Record

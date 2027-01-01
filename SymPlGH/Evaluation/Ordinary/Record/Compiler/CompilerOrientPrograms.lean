module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerWalkTables

/-!
# Programs for the pairing, the edge mate and the orientation

Theorem 17.23 with Lemma 17.9: costed programs for `fieldLegs`, `sigmaN`, `tauN`,
`rhoN`, `orbitMinN` and `outN` of `CompilerScan`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Geometry Strand

abbrev CompilerOrientPrograms.KI := prodBitEncoding natBitEncoding wctxBits
open CompilerOrientPrograms

/-- The client of `fieldLegs`. -/
def fieldLegClient : Program (WCtx × (ℕ × WalkStep)) (List ℕ)
    (prodBitEncoding wctxBits (prodBitEncoding natBitEncoding stepCodeBits)) natsBits := by
  let I := prodBitEncoding wctxBits (prodBitEncoding natBitEncoding stepCodeBits)
  let c := projectFirst wctxBits (prodBitEncoding natBitEncoding stepCodeBits)
  let j := (projectFirst natBitEncoding stepCodeBits).comp (projectSecond wctxBits _)
  let some := (optionIsSome natBitEncoding).comp (sigmaPartProgram.comp (j.fanout c))
  exact (selectByBool natsBits).comp (some.fanout ((constant I natsBits []).fanout
    ((singletonFramedList natBitEncoding).comp j)))

/-- `fieldLegs`. -/
def fieldLegsProgram : Program WCtx (List ℕ) wctxBits natsBits :=
  (flattenFramedList natBitEncoding).comp ((indexedRetainedWordRow fieldLegClient).comp
    ((Program.identity wctxBits).fanout (projectFirst _ natsBits)))

/-- Flattening the singletons of the elements failing `P` filters the list by `¬P`. -/
theorem flatten_map_singleton (l : List ℕ) (P : ℕ → Bool) :
    (l.map fun j => if P j then [] else [j]).flatten = l.filter fun j => !P j := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : P x <;> simp [h, ih]

/-- The field legs program lists the field legs of the walk. -/
theorem fieldLegsProgram_run (steps : List WalkStep) :
    fieldLegsProgram.run (wctxOf steps) = fieldLegs steps := by
  simp only [fieldLegsProgram, Program.comp_run, Program.fanout_run, Program.identity_run,
    projectFirst_run, indexedRetainedWordRow_run, flattenFramedList_run]
  rw [mapIdx_eq_map_range _ _ (0, 0)]
  have e : ∀ j ∈ List.range (wctxOf steps).1.length,
      fieldLegClient.run (wctxOf steps, (j, (wctxOf steps).1.getD j (0, 0))) =
        if (sigmaPart steps j).isSome then [] else [j] := by
    intro j hj
    have hj' : j ≤ steps.length := (List.mem_range.mp hj).le
    simp only [fieldLegClient, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      optionIsSome_run, selectByBool_run, constant_run, singletonFramedList_run]
    rw [sigmaPartProgram_run steps j hj']
  rw [List.map_congr_left e, flatten_map_singleton]
  unfold fieldLegs
  apply List.filter_congr
  intro j _
  cases sigmaPart steps j <;> simp

/-- `sigmaN`. -/
def sigmaNProgram : Program (ℕ × WCtx) ℕ KI natBitEncoding := by
  let sp := sigmaPartProgram
  let fl := fieldLegsProgram.comp kCtx
  let i := (firstIndexFramedList natBitEncoding).comp (kPos.fanout fl)
  let len := (lengthFramedList natBitEncoding).comp fl
  let i1 := successor.comp i
  let im1 := subtract.comp (i.fanout (constant KI natBitEncoding 1))
  let pick := fun (x : Program (ℕ × WCtx) ℕ KI natBitEncoding) =>
    (selectByBool natBitEncoding).comp ((lessThan.comp (x.fanout len)).fanout
      (((selectFramedListGetD natBitEncoding 0).comp (x.fanout fl)).fanout kPos))
  let even := (ofFiniteDomain boolBitEncoding boolBitEncoding (!·)).comp (parity.comp i)
  let fieldCase := (selectByBool natBitEncoding).comp (even.fanout ((pick i1).fanout (pick im1)))
  exact (selectByBool natBitEncoding).comp (((optionIsSome natBitEncoding).comp sp).fanout
    (((optionGetD natBitEncoding 0).comp sp).fanout fieldCase))

/-- `getD` as a selection between `getElem?` and the default. -/
theorem getD_eq_select (l : List ℕ) (x d : ℕ) :
    l.getD x d = if x < l.length then l[x]?.getD 0 else d := by
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h
  · simp [List.getElem?_eq_getElem h]
  · simp [List.getElem?_eq_none (show l.length ≤ x by omega)]

/-- The `σ` program computes the `σ` partner of step `k`. -/
theorem sigmaNProgram_run (steps : List WalkStep) (k : ℕ) (hk : k ≤ steps.length) :
    sigmaNProgram.run (k, wctxOf steps) = sigmaN steps k := by
  simp only [sigmaNProgram, Program.comp_run, Program.fanout_run, selectByBool_run, kPos_run, kCtx_run,
    optionIsSome_run, optionGetD_run, firstIndexFramedList_run, lengthFramedList_run, successor_run,
    subtract_run, constant_run, lessThan_run, selectFramedListGetD_run, parity_run, ofFiniteDomain_run]
  rw [sigmaPartProgram_run steps k hk, fieldLegsProgram_run]
  unfold sigmaN
  cases sigmaPart steps k with
  | some j => rfl
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [getD_eq_select, getD_eq_select]
    by_cases h : (fieldLegs steps).idxOf k % 2 = 1 <;> simp [h]

/-! ## The edge mate -/

/-- The position found by a search program is at most the number of steps. -/
theorem findPosition_le {R : Type} {rbits : BitEncoding R}
    (test : Program ((R × WCtx) × (ℕ × WalkStep)) Bool
      (prodBitEncoding (prodBitEncoding rbits wctxBits) (prodBitEncoding natBitEncoding stepCodeBits))
      boolBitEncoding) (r : R) (c : WCtx) : (findPosition test).run (r, c) ≤ c.1.length := by
  rw [findPosition_run]
  have := List.findIdx_le_length (p := fun j => test.run ((r, c), (j, c.1.getD j (0, 0))))
    (xs := List.range c.1.length)
  simpa using this

/-- The test of the mate of an off-tree leg. -/
def mateTest : WTest := by
  let edgeOf := (projectSecond natBitEncoding natBitEncoding).comp ((projectSecond natBitEncoding stepCodeBits).comp
    (projectSecond (prodBitEncoding natBitEncoding wctxBits) (prodBitEncoding natBitEncoding stepCodeBits)))
  let edgeK := (projectSecond natBitEncoding natBitEncoding).comp
    ((selectFramedListGetD stepCodeBits (0, 0)).comp (tParam.fanout ((projectFirst _ natsBits).comp tCtx)))
  let ne := (ofFiniteDomain boolBitEncoding boolBitEncoding (!·)).comp (equal.comp (tPos.fanout tParam))
  exact andBoolProgram.comp (ne.fanout (andBoolProgram.comp
    ((equal.comp (tTag.fanout (constant _ natBitEncoding 2))).fanout (equal.comp (edgeOf.fanout edgeK)))))

/-- `childAt` at every position. -/
def childAtAllProgram : Program (ℕ × WCtx) ℕ KI natBitEncoding :=
  add.comp (childAtProgram.fanout (subtract.comp (kPos.fanout
    ((lengthFramedList stepCodeBits).comp ((projectFirst _ natsBits).comp kCtx)))))

/-- The child counter program computes the child counter at any step. -/
theorem childAtAllProgram_run (steps : List WalkStep) (k : ℕ) :
    childAtAllProgram.run (k, wctxOf steps) = childAt steps k := by
  simp only [childAtAllProgram, Program.comp_run, Program.fanout_run, add_run, subtract_run, kPos_run,
    kCtx_run, projectFirst_run, lengthFramedList_run]
  by_cases hk : k ≤ steps.length
  · rw [childAtProgram_run steps k hk]; simp [wctxOf, show k - steps.length = 0 by omega]
  · simp only [childAtProgram, Program.comp_run, successor_run, countPositions_run]
    simp only [Program.comp_run, Program.fanout_run, andBoolProgram_run, lessThan_run, equal_run,
      constant_run, tPos_run, tParam_run, tTag_run, wctxOf]
    obtain ⟨t, rfl⟩ : ∃ t, k = steps.length + t := ⟨k - steps.length, by omega⟩
    have h1 : (List.range steps.length).filter (fun j => decide (j < steps.length + t) &&
        decide ((steps.getD j (0, 0)).1 = 0)) =
        (List.range steps.length).filter (fun j => decide ((steps.getD j (0, 0)).1 = 0)) := by
      apply List.filter_congr; intro j hj; have := List.mem_range.mp hj
      simp [show j < steps.length + t by omega]
    have h2 : (List.filter (fun j => decide ((steps.getD j (0, 0)).1 = 0))
        (List.map (fun x => steps.length + x) (List.range t))).length = t := by
      rw [List.filter_eq_self.mpr]
      · simp
      · intro j hj; simp at hj; obtain ⟨a, -, rfl⟩ := hj
        simp [List.getD_eq_getElem?_getD]
    simp only [childAt, List.range_add, List.filter_append, List.length_append, tagAt_eq, h1]
    erw [h2]
    rw [Nat.add_sub_cancel_left]
    have e : ∀ a b : ℕ, a = b → a + 1 + t = 1 + (b + t) := by intros; omega
    exact e _ _ rfl

/-- `tauN`. -/
def tauNProgram : Program (ℕ × WCtx) ℕ KI natBitEncoding := by
  let tag := (projectFirst natBitEncoding natBitEncoding).comp kStep
  let t0 := upOfProgram.comp ((childAtAllProgram.comp (kPos.fanout kCtx)).fanout kCtx)
  let t1 := downIntoProgram.comp (kVert.fanout kCtx)
  let t2 := findPosition mateTest
  exact (selectByBool natBitEncoding).comp ((equal.comp (tag.fanout (constant KI natBitEncoding 0))).fanout
    (t0.fanout ((selectByBool natBitEncoding).comp ((equal.comp (tag.fanout (constant KI natBitEncoding 1))).fanout
      (t1.fanout t2)))))

/-- The `τ` partner returned is at most the number of steps. -/
theorem tauNProgram_le (k : ℕ) (c : WCtx) : tauNProgram.run (k, c) ≤ c.1.length := by
  simp only [tauNProgram, Program.comp_run, Program.fanout_run, selectByBool_run]
  split_ifs
  · exact findPosition_le _ _ _
  · exact findPosition_le _ _ _
  · exact findPosition_le _ _ _

/-- The `τ` program computes the `τ` partner of step `k`. -/
theorem tauNProgram_run (steps : List WalkStep) (k : ℕ) :
    tauNProgram.run (k, wctxOf steps) = tauN steps k := by
  have hc : (wctxOf steps).1 = steps := rfl
  simp only [tauNProgram, Program.comp_run, Program.fanout_run, selectByBool_run, kStep_run, kPos_run,
    kCtx_run, kVert_run, equal_run, constant_run]
  rw [childAtAllProgram_run steps k]
  simp only [hc, upOfProgram_run, downIntoProgram_run, findPosition_run, projectFirst_run]
  unfold tauN
  simp only [tagAt_eq, vertexAt, wctxOf]
  simp only [List.getD_eq_getElem?_getD, decide_eq_true_eq]
  split_ifs
  · rfl
  · rfl
  · apply findIdx_congr_mem
    intro j _
    simp [mateTest, edgeAt, List.getD_eq_getElem?_getD]

/-- `rhoN`. -/
def rhoNProgram : Program (ℕ × WCtx) ℕ KI natBitEncoding :=
  tauNProgram.comp (sigmaNProgram.fanout kCtx)

/-- The `ρ` image returned is at most the number of steps. -/
theorem rhoNProgram_le (k : ℕ) (c : WCtx) : rhoNProgram.run (k, c) ≤ c.1.length :=
  tauNProgram_le _ _

/-- The `ρ` program computes the image of step `k` under `σ ∘ τ`. -/
theorem rhoNProgram_run (steps : List WalkStep) (k : ℕ) (hk : k ≤ steps.length) :
    rhoNProgram.run (k, wctxOf steps) = rhoN steps k := by
  simp only [rhoNProgram, Program.comp_run, Program.fanout_run, kCtx_run]
  rw [sigmaNProgram_run steps k hk, tauNProgram_run steps _]
  rfl

/-! ## The orbit minimum and the orientation -/

/-- The state of the orbit fold: the context, the current point, the minimum so far. -/
abbrev OrbState := WCtx × ℕ × ℕ

/-- Bits of the orbit state. -/
abbrev orbStateBits : BitEncoding OrbState :=
  prodBitEncoding wctxBits (prodBitEncoding natBitEncoding natBitEncoding)

/-- One step of the orbit fold. -/
def orbStep (st : OrbState) : OrbState :=
  (st.1, rhoNProgram.run (st.2.1, st.1), min st.2.2 st.2.1)

/-- The client of the orbit fold. -/
def orbClient : Program (OrbState × WalkStep) OrbState (prodBitEncoding orbStateBits stepCodeBits)
    orbStateBits := by
  let st := projectFirst orbStateBits stepCodeBits
  let c := (projectFirst wctxBits _).comp st
  let cur := (projectFirst natBitEncoding natBitEncoding).comp ((projectSecond wctxBits _).comp st)
  let m := (projectSecond natBitEncoding natBitEncoding).comp ((projectSecond wctxBits _).comp st)
  let mn := (selectByBool natBitEncoding).comp ((lessThan.comp (cur.fanout m)).fanout (cur.fanout m))
  exact c.fanout ((rhoNProgram.comp (cur.fanout c)).fanout mn)

/-- The orbit client performs one orbit step. -/
theorem orbClient_run (st : OrbState) (s : WalkStep) : orbClient.run (st, s) = orbStep st := by
  obtain ⟨c, cur, m⟩ := st
  simp only [orbClient, orbStep, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    selectByBool_run, lessThan_run]
  congr 2
  split_ifs with h
  · simp at h; omega
  · simp at h; omega

/-- Iterating the orbit client folds the orbit step. -/
theorem orbClient_iterate (initial : OrbState) (consumed : List WalkStep) :
    stateAfter orbClient.run initial consumed = consumed.foldl (fun st _ => orbStep st) initial := by
  induction consumed generalizing initial with
  | nil => rfl
  | cons s rest ih =>
    simp only [stateAfter, List.foldl_cons] at ih ⊢
    rw [orbClient_run]; exact ih _

/-- The orbit fold stays bounded by the number of steps. -/
theorem orbFold_bound : ∀ (L : List WalkStep) (c : WCtx) (x m : ℕ),
    let r := L.foldl (fun st _ => orbStep st) (c, x, m)
    r.1 = c ∧ r.2.1 ≤ max x c.1.length ∧ r.2.2 ≤ m
  | [], _, _, _ => by simp
  | _ :: L, c, x, m => by
    obtain ⟨a1, a2, a3⟩ := orbFold_bound L c (rhoNProgram.run (x, c)) (min m x)
    have hr := rhoNProgram_le x c
    have e : orbStep (c, x, m) = (c, rhoNProgram.run (x, c), min m x) := rfl
    simp only [List.foldl_cons, e]
    refine ⟨a1, ?_, ?_⟩ <;> omega

/-- The intermediate orbit states have polynomially bounded size. -/
theorem orb_prefixBound :
    IntermediateStateSizeBound orbStateBits stepCodeBits orbClient.run (monomialMajorant 8 1) := by
  intro initial entries consumed remaining _
  obtain ⟨c, x, m⟩ := initial
  rw [orbClient_iterate]
  obtain ⟨h1, h2, h3⟩ := orbFold_bound consumed c x m
  set r := consumed.foldl (fun st _ => orbStep st) (c, x, m)
  have hlen : c.1.length ≤ wctxBits.size c := by
    have := length_le_listSize stepCodeBits c.1
    simp only [wctxBits, prodBitEncoding_size]; omega
  have s2 := natBitEncoding_size_mono (show r.2.1 ≤ x + c.1.length by omega)
  have s2' := natBitEncoding_size_add_le x c.1.length
  have s2'' : natBitEncoding.size c.1.length ≤ c.1.length := by
    rw [natBitEncoding_size_eq_natSize]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have s3 := natBitEncoding_size_mono h3
  have hr : orbStateBits.size r = 2 * wctxBits.size r.1 + 1 +
      (2 * natBitEncoding.size r.2.1 + 1 + natBitEncoding.size r.2.2) := by
    simp only [orbStateBits, prodBitEncoding_size]
  have hi : orbStateBits.size (c, x, m) = 2 * wctxBits.size c + 1 +
      (2 * natBitEncoding.size x + 1 + natBitEncoding.size m) := by
    simp only [orbStateBits, prodBitEncoding_size]
  rw [monomialMajorant_eval, pow_one, show (inputEncoding orbStateBits stepCodeBits).size ((c, x, m), entries) =
    2 * orbStateBits.size (c, x, m) + 1 + (listBitEncoding stepCodeBits).size entries from
      prodBitEncoding_size _ _ _, hr, h1]
  omega

/-- **The orbit minimum** of a position. -/
def orbitMinProgram : Program (ℕ × WCtx) ℕ KI natBitEncoding := by
  let fold := threadedListFold orbStateBits stepCodeBits orbClient 8 1 orb_prefixBound
  let init : Program (ℕ × WCtx) OrbState KI orbStateBits := kCtx.fanout (kPos.fanout kPos)
  exact ((projectSecond natBitEncoding natBitEncoding).comp (projectSecond wctxBits _)).comp
    (fold.comp (init.fanout ((projectFirst _ natsBits).comp kCtx)))

/-- The orbit fold computes the minimum of the orbit visited so far. -/
theorem orbFold_eq (steps : List WalkStep) : ∀ (L : List WalkStep) (x m : ℕ), x ≤ steps.length →
    (L.foldl (fun st _ => orbStep st) (wctxOf steps, x, m)).2.2 =
      ((List.range L.length).map fun t => (rhoN steps)^[t] x).foldl min m
  | [], _, _, _ => rfl
  | _ :: L, x, m, hx => by
    have e : orbStep (wctxOf steps, x, m) = (wctxOf steps, rhoN steps x, min m x) := by
      simp [orbStep, rhoNProgram_run steps x hx]
    have hle : rhoN steps x ≤ steps.length := by
      rw [← rhoNProgram_run steps x hx]; exact rhoNProgram_le x _
    rw [List.foldl_cons, e, List.length_cons, orbFold_eq steps L _ _ hle, List.range_succ_eq_map, List.map_cons, List.foldl_cons, List.map_map]
    simp only [Function.iterate_zero, id]
    congr 1

/-- The orbit minimum program computes the orbit minimum of step `k`. -/
theorem orbitMinProgram_run (steps : List WalkStep) (k : ℕ) (hk : k ≤ steps.length) :
    orbitMinProgram.run (k, wctxOf steps) = orbitMinN steps k := by
  simp only [orbitMinProgram, Program.comp_run, Program.fanout_run, kCtx_run, kPos_run, projectFirst_run,
    projectSecond_run, threadedListFold_run, foldWords_eq_stateAfter, orbClient_iterate]
  rw [show (wctxOf steps).1 = steps from rfl, orbFold_eq steps steps k k hk]
  rfl

/-- **The orientation** of a position. -/
def outNProgram : Program (ℕ × WCtx) Bool KI boolBitEncoding :=
  lessThan.comp (orbitMinProgram.fanout (orbitMinProgram.comp (tauNProgram.fanout kCtx)))

/-- The out-leg program decides whether step `k` is an outgoing leg. -/
theorem outNProgram_run (steps : List WalkStep) (k : ℕ) (hk : k ≤ steps.length) :
    outNProgram.run (k, wctxOf steps) = outN steps k := by
  simp only [outNProgram, Program.comp_run, Program.fanout_run, kCtx_run, lessThan_run]
  have ht := tauNProgram_le k (wctxOf steps)
  rw [orbitMinProgram_run steps k hk, tauNProgram_run steps k,
    orbitMinProgram_run steps _ (by rw [← tauNProgram_run steps k]; exact ht)]
  rfl

end SymPlGH.Evaluation.Ordinary.TypedRecord

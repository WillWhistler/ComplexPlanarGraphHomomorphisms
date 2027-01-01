module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.WitnessRaw
public import SymPlGH.Evaluation.Odd.Overlap.Programs.TestValid
public import SymPlGH.Evaluation.Odd.Overlap.Programs.ResolvedStep
public import SymPlGH.Evaluation.Odd.Overlap.Programs.ZeroTestProgram
public import SymPlGH.Complexity.Structured.FramedListZipDefault

/-!
# The programs of the support witness of a resolution step

Theorem 15.22 (an explicit implementation of the complete-tuple tests, each test using one
invocation at the next depth), Lemmas 12.7 and 12.8.

For the steps of the bra blocks the tests read the labels of the block (`braLiveProgram`,
`braSameProgram`). For the cap steps the test builds the norm or kernel test pair of the step
(`normRawProgram`, `kernRawProgram`; the empty pair when the cut is beyond the word), its labels
(`labelList`, `kernLabelList`), computes its record by one overlap program at the next level for the
compressed twisted spinors (`Resolved.entryProgram`) and tests it against zero (`zeroFlag`); the
kernel test also compares the points of the two labels at the cut (`agreeTable`).
`Resolved.exists_witnessPrograms`: the four programs with their run specifications.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace WitnessProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured Resolved Tests Twist
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {m : Fin S.types → ℕ}
  {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}
  (K : ResCorners.Corners C m r) (spinors : SpinorList L S) (c0 : Fin K.S'.types)

/-- The empty pair. -/
def emptyRaw (n : ℕ) : RawProductPair S n := ([], ([], []))

/-- The empty product pair is valid. -/
theorem emptyRaw_valid {L' : ExactFieldPresentation} (sp : SpinorList L' S) : OverlapValid sp (emptyRaw sp.size) :=
  ⟨⟨⟨List.nodup_nil, by simp [emptyRaw]⟩, by simp [emptyRaw, positions]⟩,
    ⟨⟨List.nodup_nil, by simp [emptyRaw]⟩, by simp [emptyRaw, positions]⟩⟩

private abbrev IB := overlapInstanceBits (spinors.map K.ι)
abbrev WitnessPrograms.EB := prodBitEncoding (overlapInstanceBits (spinors.map K.ι)) natBitEncoding
open WitnessPrograms
abbrev WitnessPrograms.ZB (d : ℕ) := listBitEncoding (finBitEncoding d)
abbrev WitnessPrograms.TI := OverlapInstance ((twistSpinors spinors).map K.ι)

section Step

variable {α : Type} (enc : BitEncoding α)

/-- The raw pair of a step input. -/
def rawS : Program ((OverlapInstance (spinors.map K.ι) × ℕ) × α) (RawProductPair S spinors.size)
    (prodBitEncoding (EB K spinors) enc) (rawProductPairBits S spinors.size) :=
  (Program.eraseSubtype (rawProductPairBits S spinors.size) (OverlapValid (spinors.map K.ι))).comp
    ((projectFirst (overlapInstanceBits (spinors.map K.ι)) natBitEncoding).comp (projectFirst (EB K spinors) enc))

/-- The number of bra blocks of a step input. -/
def braN : Program ((OverlapInstance (spinors.map K.ι) × ℕ) × α) ℕ (prodBitEncoding (EB K spinors) enc)
    natBitEncoding :=
  (lengthFramedList (Doubling.blockBits spinors.size)).comp ((braOf spinors.size).comp (rawS K spinors enc))

/-- The length of the word of a step input. -/
def wordN : Program ((OverlapInstance (spinors.map K.ι) × ℕ) × α) ℕ (prodBitEncoding (EB K spinors) enc)
    natBitEncoding :=
  (lengthFramedList (finBitEncoding S.types)).comp ((wordOf spinors.size).comp (rawS K spinors enc))

/-- The cut of the step: `i - #bra + shift`. -/
def cutS (shift : ℕ) : Program ((OverlapInstance (spinors.map K.ι) × ℕ) × α) ℕ (prodBitEncoding (EB K spinors) enc)
    natBitEncoding :=
  addP (subP (stepOf K spinors enc) (braN K spinors enc)) (cst _ shift)

/-- The program returns the length of the word. -/
theorem wordN_run (x : OverlapInstance (spinors.map K.ι)) (i : ℕ) (a : α) :
    (wordN K spinors enc).run ((x, i), a) = x.val.1.length := rfl
/-- The program returns the shifted cut index. -/
theorem cutS_run (shift : ℕ) (x : OverlapInstance (spinors.map K.ι)) (i : ℕ) (a : α) :
    (cutS K spinors enc shift).run ((x, i), a) = i - x.val.2.2.length + shift := by
  simp only [cutS, addP_run, subP_run, cst_run]
  rfl

/-- **The test pair of a step**, certified: the pair built by `build` at the cut when `ok`, the empty
pair otherwise. -/
def testInst (build : Program (RawProductPair S spinors.size × ℕ) (RawProductPair S (twistSpinors spinors).size)
      (prodBitEncoding (rawProductPairBits S spinors.size) natBitEncoding)
      (rawProductPairBits S (twistSpinors spinors).size))
    (cut : Program ((OverlapInstance (spinors.map K.ι) × ℕ) × α) ℕ (prodBitEncoding (EB K spinors) enc)
      natBitEncoding)
    (ok : Program ((OverlapInstance (spinors.map K.ι) × ℕ) × α) Bool (prodBitEncoding (EB K spinors) enc)
      boolBitEncoding)
    (hok : ∀ x i a, ok.run ((x, i), a) = true →
      OverlapValid ((twistSpinors spinors).map K.ι) (build.run (x.val, cut.run ((x, i), a)))) :
    Program ((OverlapInstance (spinors.map K.ι) × ℕ) × α) (TI K spinors) (prodBitEncoding (EB K spinors) enc)
      (overlapInstanceBits ((twistSpinors spinors).map K.ι)) :=
  (iteProgram ok (build.comp ((rawS K spinors enc).fanout cut))
    (constant _ (rawProductPairBits S (twistSpinors spinors).size) (emptyRaw _))).certifyOutput
    (predicate := OverlapValid ((twistSpinors spinors).map K.ι)) fun input => by
      obtain ⟨⟨x, i⟩, a⟩ := input
      change OverlapValid _ (if ok.run ((x, i), a) then build.run (x.val, cut.run ((x, i), a)) else emptyRaw _)
      split_ifs with h
      · exact hok x i a h
      · exact emptyRaw_valid _

/-- The test instance program builds the test product pair. -/
theorem testInst_val (build : Program (RawProductPair S spinors.size × ℕ) (RawProductPair S (twistSpinors spinors).size)
      (prodBitEncoding (rawProductPairBits S spinors.size) natBitEncoding)
      (rawProductPairBits S (twistSpinors spinors).size))
    (cut : Program ((OverlapInstance (spinors.map K.ι) × ℕ) × α) ℕ (prodBitEncoding (EB K spinors) enc)
      natBitEncoding)
    (ok : Program ((OverlapInstance (spinors.map K.ι) × ℕ) × α) Bool (prodBitEncoding (EB K spinors) enc)
      boolBitEncoding)
    (hok : ∀ x i a, ok.run ((x, i), a) = true →
      OverlapValid ((twistSpinors spinors).map K.ι) (build.run (x.val, cut.run ((x, i), a))))
    (x : OverlapInstance (spinors.map K.ι)) (i : ℕ) (a : α)
    (h : ok.run ((x, i), a) = true) :
    ((testInst K spinors enc build cut ok hok).run ((x, i), a)).val = build.run (x.val, cut.run ((x, i), a)) := by
  simp only [testInst, Program.certifyOutput_run_val, iteProgram_run, h, ↓reduceIte]
  rfl

/-- The markers of the word of a test pair. -/
def testMarks (inst : Program ((OverlapInstance (spinors.map K.ι) × ℕ) × α) (TI K spinors)
      (prodBitEncoding (EB K spinors) enc) (overlapInstanceBits ((twistSpinors spinors).map K.ι))) :
    Program ((OverlapInstance (spinors.map K.ι) × ℕ) × α) (List Unit) (prodBitEncoding (EB K spinors) enc)
      (listBitEncoding unitBitEncoding) :=
  (mapFramedList (constant (finBitEncoding S.types) unitBitEncoding ())).comp
    ((wordOf (twistSpinors spinors).size).comp
      ((Program.eraseSubtype (rawProductPairBits S (twistSpinors spinors).size)
        (OverlapValid ((twistSpinors spinors).map K.ι))).comp inst))

/-- The marks of a test instance have one entry per letter. -/
theorem testMarks_length (inst) (x : OverlapInstance (spinors.map K.ι)) (i : ℕ) (a : α) :
    ((testMarks K spinors enc inst).run ((x, i), a)).length = (inst.run ((x, i), a)).val.1.length := by
  change ((inst.run ((x, i), a)).val.1.map fun _ => ()).length = _
  simp

end Step

/-! ### The norm test -/

/-- `j ≤ n` for the cut `i - #bra + 1`. -/
def normOk : Program ((OverlapInstance (spinors.map K.ι) × ℕ) × List (Fin (labelCount m))) Bool
    (prodBitEncoding (EB K spinors) (ZB (labelCount m))) boolBitEncoding :=
  ltP (cutS K spinors _ 1) (addP (wordN K spinors _) (cst _ 1))

/-- A passing norm check gives a valid norm test. -/
theorem normOk_hok (x : OverlapInstance (spinors.map K.ι)) (i : ℕ) (a : List (Fin (labelCount m)))
    (h : (normOk K spinors).run ((x, i), a) = true) :
    OverlapValid ((twistSpinors spinors).map K.ι)
      ((normRawProgram spinors).run (x.val, (cutS K spinors (ZB (labelCount m)) 1).run ((x, i), a))) := by
  have h' : i - x.val.2.2.length + 1 ≤ x.val.1.length := by
    have := h
    simp only [normOk, ltP_run, cutS_run, addP_run, wordN_run, cst_run, decide_eq_true_eq] at this
    omega
  rw [normRawProgram_run spinors _ _ (lengths_of_valid spinors K.ι x), cutS_run]
  exact norm_valid spinors K.ι x _ h'

/-- The norm test pair of a step. -/
def normInst : Program ((OverlapInstance (spinors.map K.ι) × ℕ) × List (Fin (labelCount m))) (TI K spinors)
    (prodBitEncoding (EB K spinors) (ZB (labelCount m))) (overlapInstanceBits ((twistSpinors spinors).map K.ι)) :=
  testInst K spinors _ (normRawProgram spinors) (cutS K spinors _ 1) (normOk K spinors) (normOk_hok K spinors)

/-- The labels of the norm test word of a step. -/
def normLabels' : Program ((OverlapInstance (spinors.map K.ι) × ℕ) × List (Fin (labelCount m)))
    (List (Fin (labelCount m))) (prodBitEncoding (EB K spinors) (ZB (labelCount m))) (ZB (labelCount m)) :=
  (labelList normLabelEntry).comp
    (((testMarks K spinors _ (normInst K spinors)).fanout
      ((cutS K spinors _ 1).fanout (wordN K spinors _))).fanout
      (projectSecond (EB K spinors) (ZB (labelCount m))))

/-- The overlap program at the next level for the compressed twisted spinors. -/
abbrev NextProgram := OverlapProgram (Compress.compressedSpinors K.data K.conjE ((twistSpinors spinors).map K.ι)) K.conjE

/-- **The norm test of a step**: the record of the norm test pair is nonzero. -/
def normLive (P' : NextProgram K spinors) :
    Program ((OverlapInstance (spinors.map K.ι) × ℕ) × List (Fin (labelCount m))) Bool
      (prodBitEncoding (EB K spinors) (ZB (labelCount m))) boolBitEncoding :=
  let v := (entryProgram K (twistSpinors spinors) c0 P').comp ((normInst K spinors).fanout (normLabels' K spinors))
  iteProgram ((Doubling.zeroFlag K.E).comp v) (constant _ boolBitEncoding false) (constant _ boolBitEncoding true)

/-- The norm live program decides the norm liveness relation. -/
theorem normLive_run (P' : NextProgram K spinors) (x : OverlapInstance (spinors.map K.ι)) (i : ℕ)
    (hi : x.val.2.2.length ≤ i) (hn : i < x.val.2.2.length + x.val.1.length)
    (z : Fin x.val.1.length → Fin (labelCount m)) :
    (normLive K spinors c0 P').run ((x, i), List.ofFn z) = true ↔
      NormLive K spinors c0 x (i - x.val.2.2.length + 1) z := by
  set j := i - x.val.2.2.length + 1 with hj
  have hjn : j ≤ x.val.1.length := by omega
  have hok : (normOk K spinors).run ((x, i), List.ofFn z) = true := by
    simp only [normOk, ltP_run, cutS_run, addP_run, wordN_run, cst_run, decide_eq_true_eq]
    omega
  have hinst : ((normInst K spinors).run ((x, i), List.ofFn z)).val = normRaw spinors x.val j := by
    rw [normInst, testInst_val (h := hok), normRawProgram_run spinors _ _ (lengths_of_valid spinors K.ι x),
      cutS_run]
  set inst := (normInst K spinors).run ((x, i), List.ofFn z) with hinstdef
  have hlab : (normLabels' K spinors).run ((x, i), List.ofFn z) =
      List.ofFn (normLabels j z inst.val.1.length) := by
    have e : (normLabels' K spinors).run ((x, i), List.ofFn z) =
        (List.range ((testMarks K spinors _ (normInst K spinors)).run ((x, i), List.ofFn z)).length).map
          fun q => normLabelEntry.run ((q, ((cutS K spinors _ 1).run ((x, i), List.ofFn z),
            (wordN K spinors _).run ((x, i), List.ofFn z))), List.ofFn z) := rfl
    rw [e, testMarks_length, ofFn_normLabels, cutS_run, wordN_run]
    simp only [normLabelEntry_run, hj]
    rfl
  have e : (normLive K spinors c0 P').run ((x, i), List.ofFn z) =
      if (Doubling.zeroFlag K.E).run ((entryProgram K (twistSpinors spinors) c0 P').run
        (inst, (normLabels' K spinors).run ((x, i), List.ofFn z))) then false else true := rfl
  rw [e, hlab, entryProgram_run]
  have hval : OverlapValid ((twistSpinors spinors).map K.ι) (normRaw spinors x.val j) := hinst ▸ inst.2
  have key : ∀ (y : TI K spinors) (hy : y.val = normRaw spinors x.val j),
      record K (twistSpinors spinors) c0 y (normLabels j z y.val.1.length) = normRecord K spinors c0 x j hval z := by
    intro y hy
    obtain ⟨yv, yp⟩ := y
    simp only at hy
    subst hy
    rfl
  have hrec := key inst hinst
  rw [hrec]
  constructor
  · intro h
    refine ⟨hval, fun h0 => ?_⟩
    rw [(Doubling.zeroFlag_run _).mpr h0] at h
    simp at h
  · rintro ⟨v, hv⟩
    have hz : (Doubling.zeroFlag K.E).run (normRecord K spinors c0 x j hval z) = false := by
      by_contra hc
      exact hv ((Doubling.zeroFlag_run _).mp (by simpa using hc))
    rw [hz]
    rfl

/-! ### The kernel test -/

/-- `j < n` for the cut `i - #bra`. -/
def kernOk {α : Type} (enc : BitEncoding α) :
    Program ((OverlapInstance (spinors.map K.ι) × ℕ) × α) Bool (prodBitEncoding (EB K spinors) enc) boolBitEncoding :=
  ltP (cutS K spinors enc 0) (wordN K spinors enc)

/-- A passing kernel check gives a valid kernel test. -/
theorem kernOk_hok {α : Type} (enc : BitEncoding α) (x : OverlapInstance (spinors.map K.ι)) (i : ℕ) (a : α)
    (h : (kernOk K spinors enc).run ((x, i), a) = true) :
    OverlapValid ((twistSpinors spinors).map K.ι)
      ((kernRawProgram spinors).run (x.val, (cutS K spinors enc 0).run ((x, i), a))) := by
  have h' : i - x.val.2.2.length + 0 < x.val.1.length := by
    have := h
    simp only [kernOk, ltP_run, cutS_run, wordN_run, decide_eq_true_eq] at this
    exact this
  rw [kernRawProgram_run spinors _ _ (lengths_of_valid spinors K.ι x), cutS_run]
  exact kern_valid spinors K.ι x _ h'

abbrev WitnessPrograms.ZZ (d : ℕ) := prodBitEncoding (ZB d) (ZB d)

/-- The kernel test pair of a step. -/
def kernInst : Program ((OverlapInstance (spinors.map K.ι) × ℕ) × (List (Fin (labelCount m)) × List (Fin (labelCount m))))
    (TI K spinors) (prodBitEncoding (EB K spinors) (ZZ (labelCount m)))
    (overlapInstanceBits ((twistSpinors spinors).map K.ι)) :=
  testInst K spinors _ (kernRawProgram spinors) (cutS K spinors _ 0) (kernOk K spinors _) (kernOk_hok K spinors _)

/-- The labels of the kernel test word of a step. -/
def kernLabels' : Program ((OverlapInstance (spinors.map K.ι) × ℕ) × (List (Fin (labelCount m)) × List (Fin (labelCount m))))
    (List (Fin (labelCount m))) (prodBitEncoding (EB K spinors) (ZZ (labelCount m))) (ZB (labelCount m)) :=
  kernLabelList.comp
    (((testMarks K spinors _ (kernInst K spinors)).fanout
      ((cutS K spinors _ 0).fanout (wordN K spinors _))).fanout
      (projectSecond (EB K spinors) (ZZ (labelCount m))))

/-- The points of two labels at a type agree. -/
def agreeTable (p : (Fin S.types × Fin (labelCount m)) × Fin (labelCount m)) : Bool := by
  classical
  exact decide (∀ ht : 0 < m p.1.1, pointOf m p.1.2 p.1.1 ht = pointOf m p.2 p.1.1 ht)

/-- The agreement flags of the points at every position. -/
def agreeFlags : Program ((OverlapInstance (spinors.map K.ι) × ℕ) × (List (Fin (labelCount m)) × List (Fin (labelCount m))))
    (List Bool) (prodBitEncoding (EB K spinors) (ZZ (labelCount m))) (listBitEncoding boolBitEncoding) :=
  let Z := ZB (labelCount m)
  let zz := projectSecond (EB K spinors) (ZZ (labelCount m))
  let w := (wordOf spinors.size).comp (rawS K spinors (ZZ (labelCount m)))
  let s1 := (zipFramedListsWithDefault (finBitEncoding S.types) (finBitEncoding (labelCount m)) (label0 m)).comp
    (w.fanout ((projectFirst Z Z).comp zz))
  let s2 := (zipFramedListsWithDefault (prodBitEncoding (finBitEncoding S.types) (finBitEncoding (labelCount m)))
    (finBitEncoding (labelCount m)) (label0 m)).comp (s1.fanout ((projectSecond Z Z).comp zz))
  (mapFramedList (ofFiniteDomain (prodBitEncoding (prodBitEncoding (finBitEncoding S.types)
    (finBitEncoding (labelCount m))) (finBitEncoding (labelCount m))) boolBitEncoding agreeTable)).comp s2

/-- **The kernel test of a step**: agreeing points at the cut and a nonzero record of the kernel test
pair. -/
def kernLive (P' : NextProgram K spinors) :
    Program ((OverlapInstance (spinors.map K.ι) × ℕ) × (List (Fin (labelCount m)) × List (Fin (labelCount m))))
      Bool (prodBitEncoding (EB K spinors) (ZZ (labelCount m))) boolBitEncoding :=
  let v := (entryProgram K (twistSpinors spinors) c0 P').comp ((kernInst K spinors).fanout (kernLabels' K spinors))
  let agree := (selectFramedListGetD boolBitEncoding false).comp ((cutS K spinors _ 0).fanout (agreeFlags K spinors))
  iteProgram agree (iteProgram ((Doubling.zeroFlag K.E).comp v) (constant _ boolBitEncoding false) (constant _ boolBitEncoding true))
    (constant _ boolBitEncoding false)

/-- The agreement flags decide where two label tuples agree on a point. -/
theorem agree_run (x : OverlapInstance (spinors.map K.ι)) (i : ℕ) (j : ℕ) (hj : j < x.val.1.length)
    (a b : Fin x.val.1.length → Fin (labelCount m)) :
    ((agreeFlags K spinors).run ((x, i), (List.ofFn a, List.ofFn b)))[j]?.getD false = true ↔
      PointAgree x.val.1 ⟨j, hj⟩ rfl a b := by
  classical
  have e : (agreeFlags K spinors).run ((x, i), (List.ofFn a, List.ofFn b)) =
      ((x.val.1.mapIdx fun k t => (t, (List.ofFn a)[k]?.getD (label0 m))).mapIdx fun k p =>
        (p, (List.ofFn b)[k]?.getD (label0 m))).map agreeTable := rfl
  rw [e, List.getElem?_map, List.getElem?_mapIdx, List.getElem?_mapIdx, List.getElem?_eq_getElem hj]
  simp only [Option.map_some, Option.getD_some, List.getElem?_ofFn, hj, agreeTable, decide_eq_true_eq]
  simp [PointAgree]

/-- The kernel live program decides the kernel liveness relation. -/
theorem kernLive_run (P' : NextProgram K spinors) (x : OverlapInstance (spinors.map K.ι)) (i : ℕ)
    (hi : x.val.2.2.length ≤ i) (hn : i < x.val.2.2.length + x.val.1.length)
    (a b : Fin x.val.1.length → Fin (labelCount m)) :
    (kernLive K spinors c0 P').run ((x, i), (List.ofFn a, List.ofFn b)) = true ↔
      KernLive K spinors c0 x (i - x.val.2.2.length) a b := by
  set j := i - x.val.2.2.length with hj
  have hjn : j < x.val.1.length := by omega
  have hok : (kernOk K spinors (ZZ (labelCount m))).run ((x, i), (List.ofFn a, List.ofFn b)) = true := by
    simp only [kernOk, ltP_run, cutS_run, wordN_run, decide_eq_true_eq]
    omega
  have hinst : ((kernInst K spinors).run ((x, i), (List.ofFn a, List.ofFn b))).val = kernRaw spinors x.val x.val j := by
    rw [kernInst, testInst_val (h := hok), kernRawProgram_run spinors _ _ (lengths_of_valid spinors K.ι x),
      cutS_run, add_zero]
  set inst := (kernInst K spinors).run ((x, i), (List.ofFn a, List.ofFn b)) with hinstdef
  have hlab : (kernLabels' K spinors).run ((x, i), (List.ofFn a, List.ofFn b)) =
      List.ofFn (kernLabels j a b inst.val.1.length) := by
    have e : (kernLabels' K spinors).run ((x, i), (List.ofFn a, List.ofFn b)) =
        (List.range ((testMarks K spinors _ (kernInst K spinors)).run ((x, i), (List.ofFn a, List.ofFn b))).length).map
          fun q => kernLabelEntry.run ((q, ((cutS K spinors _ 0).run ((x, i), (List.ofFn a, List.ofFn b)),
            (wordN K spinors _).run ((x, i), (List.ofFn a, List.ofFn b)))), (List.ofFn a, List.ofFn b)) := rfl
    rw [e, testMarks_length, ofFn_kernLabels, cutS_run, wordN_run, add_zero]
    simp only [kernLabelEntry_run, hj]
    rfl
  have hagree := agree_run K spinors x i j hjn a b
  have e : (kernLive K spinors c0 P').run ((x, i), (List.ofFn a, List.ofFn b)) =
      if ((agreeFlags K spinors).run ((x, i), (List.ofFn a, List.ofFn b)))[(cutS K spinors _ 0).run
          ((x, i), (List.ofFn a, List.ofFn b))]?.getD false then
        (if (Doubling.zeroFlag K.E).run ((entryProgram K (twistSpinors spinors) c0 P').run
          (inst, (kernLabels' K spinors).run ((x, i), (List.ofFn a, List.ofFn b)))) then false else true)
      else false := rfl
  rw [e, cutS_run, add_zero, ← hj, hlab, entryProgram_run]
  have hval : OverlapValid ((twistSpinors spinors).map K.ι) (kernRaw spinors x.val x.val j) := hinst ▸ inst.2
  have key : ∀ (y : TI K spinors) (hy : y.val = kernRaw spinors x.val x.val j),
      record K (twistSpinors spinors) c0 y (kernLabels j a b y.val.1.length) = kernRecord K spinors c0 x j hval a b := by
    intro y hy
    obtain ⟨yv, yp⟩ := y
    simp only at hy
    subst hy
    rfl
  have hrec := key inst hinst
  rw [hrec]
  unfold KernLive
  by_cases hA : ((agreeFlags K spinors).run ((x, i), (List.ofFn a, List.ofFn b)))[j]?.getD false = true
  · simp only [hA, ↓reduceIte]
    have hPA := hagree.mp hA
    constructor
    · intro h
      refine ⟨hjn, hPA, hval, fun h0 => ?_⟩
      rw [(Doubling.zeroFlag_run _).mpr h0] at h
      simp at h
    · rintro ⟨-, -, v, hv⟩
      have hz : (Doubling.zeroFlag K.E).run (kernRecord K spinors c0 x j hval a b) = false := by
        by_contra hc
        exact hv ((Doubling.zeroFlag_run _).mp (by simpa using hc))
      rw [hz]
      rfl
  · simp only [hA, Bool.false_eq_true, ↓reduceIte, false_iff, not_exists, not_and]
    intro _ hPA
    exact absurd (hagree.mpr hPA) hA

/-! ### The four programs -/

/-- **The test of the step** `i`. -/
def keepProgram (P' : NextProgram K spinors) :
    Program ((OverlapInstance (spinors.map K.ι) × ℕ) × List (Fin (labelCount m))) Bool
      (prodBitEncoding (EB K spinors) (ZB (labelCount m))) boolBitEncoding :=
  iteProgram (ltP (stepOf K spinors _) (braN K spinors _)) (braLiveProgram K spinors c0) (normLive K spinors c0 P')

/-- **The comparison of the step** `i`. -/
def sameProgram (P' : NextProgram K spinors) :
    Program ((OverlapInstance (spinors.map K.ι) × ℕ) × (List (Fin (labelCount m)) × List (Fin (labelCount m))))
      Bool (prodBitEncoding (EB K spinors) (ZZ (labelCount m))) boolBitEncoding :=
  iteProgram (ltP (stepOf K spinors _) (braN K spinors _)) (braSameProgram K spinors) (kernLive K spinors c0 P')

/-- The keep program accepts exactly the label tuples passing step `i`. -/
theorem keepProgram_run (P' : NextProgram K spinors) (x : OverlapInstance (spinors.map K.ι)) (i : ℕ)
    (hn : i < x.val.2.2.length + x.val.1.length) (z : Fin x.val.1.length → Fin (labelCount m)) :
    (keepProgram K spinors c0 P').run ((x, i), List.ofFn z) = true ↔ Pass K spinors c0 x i z := by
  have e : (keepProgram K spinors c0 P').run ((x, i), List.ofFn z) =
      if decide (i < x.val.2.2.length) then (braLiveProgram K spinors c0).run ((x, i), List.ofFn z)
      else (normLive K spinors c0 P').run ((x, i), List.ofFn z) := rfl
  rw [e]
  unfold Pass
  by_cases hi : i < x.val.2.2.length
  · simp only [hi, decide_true, ↓reduceIte, ↓reduceDIte]
    exact braLiveProgram_run K spinors c0 x i hi z
  · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    exact normLive_run K spinors c0 P' x i (by omega) hn z

/-- The same program decides the sameness relation. -/
theorem sameProgram_run (P' : NextProgram K spinors) (x : OverlapInstance (spinors.map K.ι)) (i : ℕ)
    (hn : i < x.val.2.2.length + x.val.1.length) (a b : Fin x.val.1.length → Fin (labelCount m)) :
    (sameProgram K spinors c0 P').run ((x, i), (List.ofFn a, List.ofFn b)) = true ↔ Same K spinors c0 x i a b := by
  have e : (sameProgram K spinors c0 P').run ((x, i), (List.ofFn a, List.ofFn b)) =
      if decide (i < x.val.2.2.length) then (braSameProgram K spinors).run ((x, i), (List.ofFn a, List.ofFn b))
      else (kernLive K spinors c0 P').run ((x, i), (List.ofFn a, List.ofFn b)) := rfl
  rw [e]
  unfold Same
  by_cases hi : i < x.val.2.2.length
  · simp only [hi, decide_true, ↓reduceIte, ↓reduceDIte]
    exact braSameProgram_run K spinors x i hi a b
  · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    exact kernLive_run K spinors c0 P' x i (by omega) hn a b

end WitnessProg

namespace Resolved

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured WitnessProg Tests Twist
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {m : Fin S.types → ℕ}
  {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}

/-- **The programs of the support witness** of a resolution step (Theorem 15.22): the
start frame of the surviving ket blocks, the list of steps, and the two complete-tuple tests of
each step, from an overlap program at the next level. -/
theorem exists_witnessPrograms (K : ResCorners.Corners C m r) (hres : ∀ t, IsResolution C t (m t) (r t))
    (hpin : ∀ t d, r t d ∈ C.actual [] [t]) (spinors : SpinorList L S) (hsp : C.SpinorsActual spinors)
    (hcond : ∀ (k : Fin spinors.size) (i : Fin (spinors.sites k).length)
      (z : (j : Fin (spinors.sites k).length) → Fin (m (spinors.sites k)[j])), ∃ c : L.K,
        condMarginal spinors conj r k i z = c • Matrix.of fun s s' => siteEntry (r _ (z i)) s.val s'.val)
    (c0 : Fin K.S'.types)
    (hnext : ∀ spinors' : SpinorList K.E K.S',
      (ActualCollection.withZero (Corner.cornerCollection (C.map K.ι K.conjE K.hι K.hconjE) K.laws
        (ResCorners.projActual K hres hpin))).SpinorsActual spinors' →
      FullMarginals spinors' K.conjE → Nonempty (OverlapProgram spinors' K.conjE)) :
    ∃ (start : Program (OverlapInstance (spinors.map K.ι)) (SymPlGH.Record.RecordFrameCode (labelCount m))
        (overlapInstanceBits (spinors.map K.ι)) (SymPlGH.Record.recordFrameCodeBits (labelCount m)))
      (stepList : Program (OverlapInstance (spinors.map K.ι)) (List (OverlapInstance (spinors.map K.ι) × ℕ))
        (overlapInstanceBits (spinors.map K.ι))
        (listBitEncoding (prodBitEncoding (overlapInstanceBits (spinors.map K.ι)) natBitEncoding)))
      (same : Program ((OverlapInstance (spinors.map K.ι) × ℕ) ×
          (List (Fin (labelCount m)) × List (Fin (labelCount m)))) Bool
        (prodBitEncoding (prodBitEncoding (overlapInstanceBits (spinors.map K.ι)) natBitEncoding)
          (prodBitEncoding (listBitEncoding (finBitEncoding (labelCount m)))
            (listBitEncoding (finBitEncoding (labelCount m))))) boolBitEncoding)
      (keep : Program ((OverlapInstance (spinors.map K.ι) × ℕ) × List (Fin (labelCount m))) Bool
        (prodBitEncoding (prodBitEncoding (overlapInstanceBits (spinors.map K.ι)) natBitEncoding)
          (listBitEncoding (finBitEncoding (labelCount m)))) boolBitEncoding),
      (∀ x, SymPlGH.Record.RecordFrameFor (KetLive K spinors c0 x) (start.run x)) ∧
      (∀ x, stepList.run x = (List.range (x.val.2.2.length + x.val.1.length)).map fun i => (x, i)) ∧
      (∀ x i (a b : Fin x.val.1.length → Fin (labelCount m)), i < x.val.2.2.length + x.val.1.length →
        (same.run ((x, i), (List.ofFn a, List.ofFn b)) = true ↔ Same K spinors c0 x i a b)) ∧
      (∀ x i (a : Fin x.val.1.length → Fin (labelCount m)), i < x.val.2.2.length + x.val.1.length →
        (keep.run ((x, i), List.ofFn a) = true ↔ Pass K spinors c0 x i a)) := by
  have hact := Compress.compressed_spinorsActual _ K.laws (ResCorners.projActual K hres hpin) _
    (ActualCollection.spinorsActual_map C (twistSpinors spinors) (spinorsActual_twist C spinors hsp) K.ι K.conjE
      K.hι K.hconjE)
  have hfm := ResCorners.fullMarginals_compressed K (twistSpinors spinors) (condMarginal_twist hres spinors hcond)
  let P' : NextProgram K spinors := (hnext _ hact hfm).some
  exact ⟨startProgram K spinors c0, stepListProgram K spinors, sameProgram K spinors c0 P',
    keepProgram K spinors c0 P', startProgram_for K spinors c0, stepListProgram_run K spinors,
    fun x i a b hn => sameProgram_run K spinors c0 P' x i hn a b,
    fun x i a hn => keepProgram_run K spinors c0 P' x i hn a⟩

end Resolved

end SymPlGH.Evaluation.Odd.Overlap

module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QStepCodesProgram
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelStepsProgram
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GroupKinds

/-!
# The steps of the prefix witness of a type Q record as a program

See Lemmas 17.26, 12.8 and 17.27.

* `qTmplProgram`: the Q template of coded layers, its entries printed by one indexed map and its bit data by the pass over
  the coded layers (`qTmplProgram_run`).
* `qLegsProgram`: the legs of the word of a prefix, from the letters of its positions read by the labelled pass with the
  letters as strand counts (`qLegsProgram_run`).
* `qStepClient`: from the group codes, for one group its key, the template of the comparison of the prefix before it
  and the template of the test of the prefix through it (`qStepClient_run`).
* `qStepsProg`: the steps of the prefix witness of a Q record from the group codes: the step of every group, the first
  step from the step of the first guarded group with the empty comparison, the steps of the later groups and the last
  step with the templates of the last comparison and test (`qStepsProg_run`); with a program printing the group codes
  of every input, the costed print of the steps consumed by `qCapWitnessData` (`qStepsProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record Strand LabelProp

namespace Ribbon

section Compiled

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) [NeZero T.letters] {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  (s nb : Fin T.letters → ℕ) {m R : ℕ}
  (qT : Bool × Fin ((withReaders T.signature).coupons + T.letters) → List (LocalEntry m R × Bool))

/-- The kind of a code: its flag and its coupon or letter. -/
def qCodeKindProgram : Program (QCode (withReaders T.signature).coupons T.letters (1 + 2 * N))
    (Bool × Fin ((withReaders T.signature).coupons + T.letters))
    (qCodeEnc (withReaders T.signature).coupons T.letters (1 + 2 * N))
    (prodBitEncoding boolBitEncoding (finBitEncoding ((withReaders T.signature).coupons + T.letters))) :=
  let OA := refAtomLBits ((withReaders T.signature).coupons + T.letters) (1 + 2 * N)
  (projectFirst boolBitEncoding OA).fanout ((projectFirst (finBitEncoding _) (tagRefsLBits (1 + 2 * N))).comp
    (projectSecond boolBitEncoding OA))

/-- The kind program computes the kind of a code. -/
theorem qCodeKindProgram_run (o : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) :
    (qCodeKindProgram (N := N) (T := T)).run o = (o.1, o.2.1) := rfl

/-- **The flagged entries of a code, as a program.** -/
def qAtomQCP : Program (QCode (withReaders T.signature).coupons T.letters (1 + 2 * N))
    (List (RefEntryL m R ((withReaders T.signature).coupons + T.letters) (1 + 2 * N) × Bool))
    (qCodeEnc (withReaders T.signature).coupons T.letters (1 + 2 * N))
    (listBitEncoding (prodBitEncoding (refEntryLBits m R ((withReaders T.signature).coupons + T.letters) (1 + 2 * N))
      boolBitEncoding)) := by
  let nO := (withReaders T.signature).coupons + T.letters
  let A := refAtomLBits nO (1 + 2 * N)
  let LB := prodBitEncoding (qLocalEntryBits m R) boolBitEncoding
  let table := (ofFiniteDomain (prodBitEncoding boolBitEncoding (finBitEncoding nO)) (listBitEncoding LB) qT).comp
    (qCodeKindProgram (N := N) (T := T))
  let a := projectFirst A LB
  let e := (projectFirst (qLocalEntryBits m R) boolBitEncoding).comp (projectSecond A LB)
  let b := (projectSecond (qLocalEntryBits m R) boolBitEncoding).comp (projectSecond A LB)
  let mc := (projectFirst (moveCodeBits m) _).comp e
  let flag := (projectFirst boolBitEncoding (finBitEncoding R)).comp ((projectSecond (moveCodeBits m) _).comp e)
  let kind := (projectSecond boolBitEncoding (finBitEncoding R)).comp ((projectSecond (moveCodeBits m) _).comp e)
  let place : Program _ (RefEntryL m R nO (1 + 2 * N)) (prodBitEncoding A LB) (refEntryLBits m R nO (1 + 2 * N)) :=
    mc.fanout (flag.fanout (a.fanout kind))
  exact (retainedWordRow (place.fanout b)).comp ((projectSecond boolBitEncoding A).fanout table)

/-- The coded atom program computes the coded atom. -/
theorem qAtomQCP_run (o : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) :
    (qAtomQCP qT).run o = qAtomQC qT o := by
  simp [qAtomQCP, qAtomQC, placeEntryL, qCodeKindProgram_run, retainedWordRow_run]

/-- The tables of the codes as programs. -/
def qInWP : Program (QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) ℕ
    (qCodeEnc (withReaders T.signature).coupons T.letters (1 + 2 * N)) natBitEncoding :=
  (ofFiniteDomain (prodBitEncoding boolBitEncoding (finBitEncoding _)) natBitEncoding
    fun c => strandLen s (qCodeWords ρ c).1).comp (qCodeKindProgram (N := N) (T := T))

/-- The offsets of the output bits of the codes as a program. -/
def qOffsProgram : Program (QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) (List (List ℕ))
    (qCodeEnc (withReaders T.signature).coupons T.letters (1 + 2 * N))
    (listBitEncoding (listBitEncoding natBitEncoding)) :=
  (ofFiniteDomain (prodBitEncoding boolBitEncoding (finBitEncoding _))
    (listBitEncoding (listBitEncoding natBitEncoding))
    fun c => perStrand nb s (qCodeWords ρ c).2 (bitIdx nb (qCodeWords ρ c).2)).comp (qCodeKindProgram (N := N) (T := T))

/-- The numbers of output bits of the codes as a program. -/
def qBitsProgram : Program (QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) ℕ
    (qCodeEnc (withReaders T.signature).coupons T.letters (1 + 2 * N)) natBitEncoding :=
  (ofFiniteDomain (prodBitEncoding boolBitEncoding (finBitEncoding _)) natBitEncoding
    fun c => LabelProp.wordBits nb (qCodeWords ρ c).2).comp (qCodeKindProgram (N := N) (T := T))

/-- The input program computes the input widths of the codes. -/
theorem qInWP_run : (qInWP ρ s).run = qCodeInW ρ s := by
  funext o; simp [qInWP, qCodeInW, qCodeKindProgram_run]

/-- The offsets program computes the offsets of the codes. -/
theorem qOffsProgram_run : (qOffsProgram ρ s nb).run = qCodeOffs ρ s nb := by
  funext o; simp [qOffsProgram, qCodeOffs, qCodeKindProgram_run]

/-- The bits program computes the bits of the codes. -/
theorem qBitsProgram_run : (qBitsProgram ρ nb).run = qCodeBits ρ nb := by
  funext o; simp [qBitsProgram, qCodeBits, qCodeKindProgram_run]

/-- Bits of a Q template of codes. -/
abbrev qTmplBits (m R : ℕ) (N : ℕ) (T : TypedRecordTables L) :=
  qTemplateLBits m R ((withReaders T.signature).coupons + T.letters) (1 + 2 * N)
    (qSkelBits (qCodeEnc (withReaders T.signature).coupons T.letters (1 + 2 * N)))

/-- **The Q template of coded layers, as a program.** -/
def qTmplProgram : Program (List (ℕ × QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)))
    (QTemplateL m R ((withReaders T.signature).coupons + T.letters) (1 + 2 * N)
      (QSkel (QCode (withReaders T.signature).coupons T.letters (1 + 2 * N))))
    (listBitEncoding (qCodedBits (withReaders T.signature).coupons T.letters (1 + 2 * N))) (qTmplBits m R N T) :=
  (qEntriesProgram (shiftProgL (m := m) (R := R) (nA := (withReaders T.signature).coupons + T.letters)
    (nC := 1 + 2 * N)) (qAtomQCP qT)).fanout
    (skelProgram (qCodeEnc (withReaders T.signature).coupons T.letters (1 + 2 * N)) (qInWP ρ s) (qOffsProgram ρ s nb)
      (qBitsProgram ρ nb) (qCodeBound ρ s nb))

/-- The template program computes the Q template of the codes. -/
theorem qTmplProgram_run (codes : List (ℕ × QCode (withReaders T.signature).coupons T.letters (1 + 2 * N))) :
    (qTmplProgram ρ s nb qT).run codes = qTmpl ρ s nb qT codes := by
  have hB : TablesBounded (qInWP ρ s).run (qOffsProgram ρ s nb).run (qBitsProgram ρ nb).run (qCodeBound ρ s nb) := by
    rw [qInWP_run, qOffsProgram_run, qBitsProgram_run]
    exact qCodeTables_bounded ρ s nb
  have e1 : (fun k x => (shiftProgL (m := m) (R := R) (nA := (withReaders T.signature).coupons + T.letters)
      (nC := 1 + 2 * N)).run (k, x)) = shiftRefL := funext fun k => funext fun x => shiftProgL_run k x
  have e2 : (qAtomQCP (N := N) qT).run = qAtomQC qT := funext (qAtomQCP_run qT)
  simp only [qTmplProgram, Program.fanout_run, qEntriesProgram_run, skelProgram_run _ _ _ _ _ hB, e1, e2, qInWP_run,
    qOffsProgram_run, qBitsProgram_run]
  rfl

/-! ## The legs of the word of a prefix -/

/-- A letter from its number. -/
def qLetterProgram : Program ℕ (Fin T.letters) natBitEncoding (finBitEncoding T.letters) :=
  (selectFramedListGetD (finBitEncoding T.letters) 0).comp ((Program.identity natBitEncoding).fanout
    (constant natBitEncoding (listBitEncoding (finBitEncoding T.letters)) (List.finRange T.letters)))

/-- The letter program computes the letter. -/
theorem qLetterProgram_run (a : Fin T.letters) : (qLetterProgram (T := T)).run (a : ℕ) = a := by
  simp [qLetterProgram, selectFramedListGetD_run]

/-- **The legs of a word, as a program**: from the numbers of the letters and the label references of its
positions. -/
def qLegsProgram : Program (List ℕ × List (LabRef (1 + 2 * N))) (List (QLeg T.letters (1 + 2 * N)))
    (prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding (labRefBits (1 + 2 * N))))
    (listBitEncoding (qLegBits T.letters (1 + 2 * N))) := by
  let LN := listBitEncoding natBitEncoding
  let LL := listBitEncoding (labRefBits (1 + 2 * N))
  let FB := finBitEncoding T.letters
  let ls := projectFirst LL (prodBitEncoding natBitEncoding FB)
  let k := (projectFirst natBitEncoding FB).comp (projectSecond LL (prodBitEncoding natBitEncoding FB))
  let a := (projectSecond natBitEncoding FB).comp (projectSecond LL (prodBitEncoding natBitEncoding FB))
  let client := ((ofFiniteDomain FB natBitEncoding s).comp a).fanout
    (a.fanout ((selectFramedListGetD (labRefBits (1 + 2 * N)) qNoLab).comp (k.fanout ls)))
  exact (indexedRetainedWordRow client).comp ((projectSecond LN LL).fanout
    ((mapFramedList (qLetterProgram (T := T))).comp (projectFirst LN LL)))

/-- The legs program computes the letter legs. -/
theorem qLegsProgram_run (w : List (CompiledLetter N)) (ls : List (LabRef (1 + 2 * N))) :
    (qLegsProgram (N := N) s).run (w.map fun a => ((ρ.letter a : Fin T.letters) : ℕ), ls) = qLegsOf ρ s w ls := by
  simp only [qLegsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, mapFramedList_run,
    indexedRetainedWordRow_run, List.map_map, Function.comp_def, qLetterProgram_run, qLegsOf]
  refine congrArg (List.mapIdx · _) (funext fun k => funext fun a => ?_)
  simp [selectFramedListGetD_run, List.getD_eq_getElem?_getD]

/-! ## The steps -/

/-- **The step of a group, as a program**: from the group codes, the index of the group and its code, the key of the
group, the template of the comparison of the prefix before it and the template of the test of the prefix through
it. -/
def qStepClient : Program (List (GroupCode M) × (ℕ × GroupCode M))
    (QCapStepL m R ((withReaders T.signature).coupons + T.letters) (1 + 2 * N)
      (QSkel (QCode (withReaders T.signature).coupons T.letters (1 + 2 * N))))
    (TM2IndexedRetainedWordRow.entryInputEncoding (listBitEncoding (groupCodeBits M)) (groupCodeBits M))
    (qCapStepLBits m R ((withReaders T.signature).coupons + T.letters) (1 + 2 * N)
      (qSkelBits (qCodeEnc (withReaders T.signature).coupons T.letters (1 + 2 * N)))) := by
  let GB := groupCodeBits M
  let LG := listBitEncoding GB
  let I := TM2IndexedRetainedWordRow.entryInputEncoding LG GB
  let fM := finBitEncoding M
  let LN := listBitEncoding natBitEncoding
  let LT := listBitEncoding tagRefBits
  let LL := listBitEncoding (labRefBits (1 + 2 * N))
  let LA := listBitEncoding (layerBitsTL 1 1 (withReaders T.signature).coupons (1 + 2 * N))
  let GLs := qLegBits T.letters (1 + 2 * N)
  let codes := projectFirst LG (prodBitEncoding natBitEncoding GB)
  let jc := projectSecond LG (prodBitEncoding natBitEncoding GB)
  let j := (projectFirst natBitEncoding GB).comp jc
  let c := (projectSecond natBitEncoding GB).comp jc
  let pre := (takeFramedList GB).comp (j.fanout codes)
  let pre1 := (takeFramedList GB).comp ((add.comp (j.fanout (constant I natBitEncoding 1))).fanout codes)
  let st := (prefixPassProg ρ roleCode (fun a => (a : ℕ)) (m := 1) (R := 1) (fun _ => [markEntry])
    (fun _ => [markEntry])).comp pre
  let vals := (projectFirst LN (prodBitEncoding LT (prodBitEncoding LL LA))).comp st
  let r1 := (projectSecond LN (prodBitEncoding LT (prodBitEncoding LL LA))).comp st
  let rs := (projectFirst LT (prodBitEncoding LL LA)).comp r1
  let ls := (projectFirst LL LA).comp ((projectSecond LT (prodBitEncoding LL LA)).comp r1)
  let t := naturalListSum.comp ((mapFramedList (groupReadsProg ρ roleCode)).comp pre)
  let legs := (qLegsProgram (N := N) s).comp (vals.fanout ls)
  let pr := (projectSecond boolBitEncoding (prodBitEncoding natBitEncoding fM)).comp c
  let pos := (projectFirst natBitEncoding fM).comp pr
  let r := (projectSecond natBitEncoding fM).comp pr
  let n := (ofFiniteDomain fM natBitEncoding fun r => (roleCode.symm r).input.length).comp r
  let legsL := (takeFramedList GLs).comp (pos.fanout legs)
  let legsU := (takeFramedList GLs).comp (n.fanout ((dropVariableFramedList GLs).comp (pos.fanout legs)))
  let P := (compiledLayerCodesProgram ρ roleCode s).comp pre
  let P1 := (compiledLayerCodesProgram ρ roleCode s).comp pre1
  let cmp := (qTmplProgram ρ s nb qT).comp ((qCmpCodesProgram (nA := (withReaders T.signature).coupons)).comp
    (P.fanout (legsL.fanout legsU)))
  let test := (qTmplProgram ρ s nb qT).comp ((qTestCodesProgram (nL := T.letters)).comp P1)
  let key := (groupKeyProg ρ roleCode).comp (rs.fanout (ls.fanout (t.fanout c)))
  exact key.fanout (cmp.fanout test)

/-- The template of the comparison of a group. -/
def qCmpTOf (groups : List (Group N W)) (j : ℕ) :
    QTemplateL m R ((withReaders T.signature).coupons + T.letters) (1 + 2 * N)
      (QSkel (QCode (withReaders T.signature).coupons T.letters (1 + 2 * N))) :=
  qTmpl ρ s nb qT (qStepCmpCodes ρ s groups j)

/-- The template of the test of the prefix through a group. -/
def qTestTOf (groups : List (Group N W)) (j : ℕ) :
    QTemplateL m R ((withReaders T.signature).coupons + T.letters) (1 + 2 * N)
      (QSkel (QCode (withReaders T.signature).coupons T.letters (1 + 2 * N))) :=
  qTmpl ρ s nb qT (qTestCodes (qPrefixSlots ρ s groups (j + 1)))

/-- **The step program of a group computes its step**, for a group of its kind. -/
theorem qStepClient_run (groups : List (Group N W)) (j : ℕ) (g : Group N W) (hg : groups[j]? = some g)
    (hkind : GroupKind g) :
    (qStepClient ρ roleCode s nb qT).run (groups.map (encodeGroup roleCode), (j, encodeGroup roleCode g)) =
      qGroupStepQ ρ groups (qCmpTOf ρ s nb qT groups) (qTestTOf ρ s nb qT groups) j g := by
  have htake : ∀ k, (groups.map (encodeGroup roleCode)).take k = (groups.take k).map (encodeGroup roleCode) :=
    fun k => (List.map_take ..).symm
  have hreads : (((groups.take j).map (encodeGroup roleCode)).map (groupReadsProg ρ roleCode).run).sum =
      (prefixStateL ρ (stdConfig ρ.words) groups j).2.2.2 := by
    rw [prefixStateL_t, List.map_map]
    congr 1
    exact List.map_congr_left fun g' _ => groupReadsProg_run ρ roleCode g'
  have hcode1 : (encodeGroup roleCode g).2.1 = g.posOf := by cases g <;> rfl
  have hcode2 : roleCode.symm (encodeGroup roleCode g).2.2 = g.role := by
    cases g <;> simp [encodeGroup, Group.role]
  have hvals : strandsOf ρ (fun a => (a : ℕ)) (prefixStateL ρ (stdConfig ρ.words) groups j).1 =
      (prefixStateL ρ (stdConfig ρ.words) groups j).1.map fun a => ((ρ.letter a : Fin T.letters) : ℕ) := rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (groupKeyProg ρ roleCode).run (_, _, _, encodeGroup roleCode g) = _
    simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      takeFramedList_run, htake, prefixPassProg_run, naturalListSum_run, mapFramedList_run, hreads]
    exact groupKeyProg_run ρ roleCode g hkind (prefixStateL ρ (stdConfig ρ.words) groups j)
  · simp only [qStepClient, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      takeFramedList_run, dropVariableFramedList_run, htake, prefixPassProg_run, ofFiniteDomain_run, hcode1, hcode2,
      qTmplProgram_run, qCmpCodesProgram_run, compiledLayerCodesProgram_take]
    rw [← prefixStateL, hvals, qLegsProgram_run]
    simp only [qGroupStepQ, qCmpTOf, qStepCmpCodes, hg]
  · simp only [qStepClient, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      takeFramedList_run, add_run, constant_run, htake, qTmplProgram_run, qTestCodesProgram_run, compiledLayerCodesProgram_take]
    rfl

/-- The first step from a group step: its key, the empty comparison and its test. -/
def qFirstStepProgram : Program
    (QCapStepL m R ((withReaders T.signature).coupons + T.letters) (1 + 2 * N)
      (QSkel (QCode (withReaders T.signature).coupons T.letters (1 + 2 * N))))
    (QCapStepL m R ((withReaders T.signature).coupons + T.letters) (1 + 2 * N)
      (QSkel (QCode (withReaders T.signature).coupons T.letters (1 + 2 * N))))
    (qCapStepLBits m R ((withReaders T.signature).coupons + T.letters) (1 + 2 * N)
      (qSkelBits (qCodeEnc (withReaders T.signature).coupons T.letters (1 + 2 * N))))
    (qCapStepLBits m R ((withReaders T.signature).coupons + T.letters) (1 + 2 * N)
      (qSkelBits (qCodeEnc (withReaders T.signature).coupons T.letters (1 + 2 * N)))) :=
  let A := listBitEncoding natBitEncoding
  let B := qTmplBits m R N T
  (projectFirst A (prodBitEncoding B B)).fanout ((constant (prodBitEncoding A (prodBitEncoding B B)) B
    (qTmpl ρ s nb qT [])).fanout ((projectSecond B B).comp (projectSecond A (prodBitEncoding B B))))

/-- **The steps of the prefix witness of a Q record as a program**, from the group codes. -/
def qStepsProg : Program (List (GroupCode M))
    (List (QCapStepL m R ((withReaders T.signature).coupons + T.letters) (1 + 2 * N)
      (QSkel (QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)))))
    (listBitEncoding (groupCodeBits M))
    (listBitEncoding (qCapStepLBits m R ((withReaders T.signature).coupons + T.letters) (1 + 2 * N)
      (qSkelBits (qCodeEnc (withReaders T.signature).coupons T.letters (1 + 2 * N))))) := by
  let LG := listBitEncoding (groupCodeBits M)
  let SB := qCapStepLBits m R ((withReaders T.signature).coupons + T.letters) (1 + 2 * N)
    (qSkelBits (qCodeEnc (withReaders T.signature).coupons T.letters (1 + 2 * N)))
  let all := (indexedRetainedWordRow (qStepClient ρ roleCode s nb qT)).comp
    ((Program.identity LG).fanout (Program.identity LG))
  let flags := mapFramedList (projectFirst boolBitEncoding (prodBitEncoding natBitEncoding (finBitEncoding M)))
  let fg := (firstIndexFramedList boolBitEncoding).comp ((constant LG boolBitEncoding true).fanout flags)
  let first := (mapFramedList (qFirstStepProgram ρ s nb qT)).comp ((takeFramedList SB).comp
    ((constant LG natBitEncoding 1).fanout ((dropVariableFramedList SB).comp (fg.fanout all))))
  let rest := (dropVariableFramedList SB).comp ((add.comp (fg.fanout (constant LG natBitEncoding 1))).fanout all)
  let Pall := compiledLayerCodesProgram ρ roleCode s
  let last := (constant LG (listBitEncoding natBitEncoding) []).fanout
    (((qTmplProgram ρ s nb qT).comp ((qLastCmpCodesProgram (nL := T.letters)).comp Pall)).fanout
      ((qTmplProgram ρ s nb qT).comp ((qLastTestCodesProgram (nL := T.letters)).comp Pall)))
  exact (appendFramedList SB).comp (((appendFramedList SB).comp (first.fanout rest)).fanout
    ((singletonFramedList SB).comp last))

/-- **The steps program computes the steps of the prefix witness of a Q record**, when every group has its kind. -/
theorem qStepsProg_run (groups : List (Group N W)) (hkind : ∀ g ∈ groups, GroupKind g) :
    (qStepsProg ρ roleCode s nb qT).run (groups.map (encodeGroup roleCode)) = qStepsOf ρ s nb qT groups := by
  have hall : (groups.map (encodeGroup roleCode)).mapIdx (fun j c =>
      (qStepClient ρ roleCode s nb qT).run (groups.map (encodeGroup roleCode), (j, c))) =
      groups.mapIdx (qGroupStepQ ρ groups (qCmpTOf ρ s nb qT groups) (qTestTOf ρ s nb qT groups)) := by
    apply List.ext_getElem (by simp)
    intro j h1 h2
    have hj : j < groups.length := by simpa using h2
    have h := qStepClient_run ρ roleCode s nb qT groups j groups[j] (List.getElem?_eq_getElem hj)
      (hkind _ (List.getElem_mem hj))
    rw [List.getElem_mapIdx, List.getElem_mapIdx, List.getElem_map]
    rw [h]
  have hP : (compiledLayerCodesProgram ρ roleCode s).run (groups.map (encodeGroup roleCode)) =
      qPrefixSlots ρ s groups groups.length := by
    have h := compiledLayerCodesProgram_take ρ roleCode s groups groups.length
    rwa [List.take_length] at h
  simp only [qStepsProg, Program.comp_run, Program.fanout_run, constant_run, indexedRetainedWordRow_run,
    Program.identity_run, mapFramedList_run, firstIndexFramedList_run, takeFramedList_run,
    dropVariableFramedList_run, add_run, appendFramedList_run, projectFirst_run, List.map_map, Function.comp_def,
    hall, idxOf_guard_flags, singletonFramedList_run, hP, qLastCmpCodesProgram_run, qLastTestCodesProgram_run, qTmplProgram_run]
  unfold qStepsOf qCapSteps
  cases hfg : groups[firstGuard groups]? with
  | none =>
    have hle : groups.length ≤ firstGuard groups := List.getElem?_eq_none_iff.1 hfg
    simp [List.drop_eq_nil_of_le, hle, Nat.le_succ_of_le hle]
  | some g =>
    obtain ⟨hlt, hgg⟩ := List.getElem?_eq_some_iff.1 hfg
    have hdrop : (groups.mapIdx (qGroupStepQ ρ groups (qCmpTOf ρ s nb qT groups) (qTestTOf ρ s nb qT groups))).drop
        (firstGuard groups) = qGroupStepQ ρ groups (qCmpTOf ρ s nb qT groups) (qTestTOf ρ s nb qT groups)
          (firstGuard groups) g ::
        (groups.mapIdx (qGroupStepQ ρ groups (qCmpTOf ρ s nb qT groups) (qTestTOf ρ s nb qT groups))).drop
          (firstGuard groups + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt), List.getElem_mapIdx, hgg]
    rw [hdrop]
    rfl

end Compiled

/-! ## The costed print of the steps at every input -/

section Producer

open SymPlGH SymPlGH.Core SymPlGH.Record SymPlGH.GHStatement SymPlGH.Problem.CaiChen

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L} {N : ℕ} {W : Type}
  (ρ : CompiledRoles T N W) [NeZero T.letters] (hN : 0 < N) {M : ℕ} [NeZero M]
  (roleCode : CompiledRole N W ≃ Fin M) (collect : List (LineLetter N) → Option (List W))
  (code : NonemptyConnectedPublicGraphInput → SymPlGH.Geometry.PlaneTreeCode)
  (groupsP : Program NonemptyConnectedPublicGraphInput (List (GroupCode M)) nonemptyConnectedPublicGraphBits
    (listBitEncoding (groupCodeBits M)))
  (hgroups : ∀ G, groupsP.run G = (compiledGroupsOf hN ρ.words collect (code G)).map (encodeGroup roleCode))
  (s nb : Fin T.letters → ℕ) {m R : ℕ}
  (qT : Bool × Fin ((withReaders T.signature).coupons + T.letters) → List (LocalEntry m R × Bool))

/-- **The costed print of the steps of the prefix witness of a Q record** at every input. -/
def qStepsProgram : Program NonemptyConnectedPublicGraphInput
    (List (QCapStepL m R ((withReaders T.signature).coupons + T.letters) (1 + 2 * N)
      (QSkel (QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)))))
    nonemptyConnectedPublicGraphBits
    (listBitEncoding (qCapStepLBits m R ((withReaders T.signature).coupons + T.letters) (1 + 2 * N)
      (qSkelBits (qCodeEnc (withReaders T.signature).coupons T.letters (1 + 2 * N))))) :=
  (qStepsProg ρ roleCode s nb qT).comp groupsP

include hgroups in
/-- **The costed print of the steps** (the hypothesis `hstepsP` of `qCapWitnessData`): at every input it prints the
steps of the prefix witness of its compiled groups, with the templates of the comparisons and tests of the coded
layers. -/
theorem qStepsProgram_run (G : NonemptyConnectedPublicGraphInput) :
    (qStepsProgram ρ roleCode groupsP s nb qT).run G =
      qCapSteps ρ (compiledGroupsOf hN ρ.words collect (code G))
        (qCmpTOf ρ s nb qT (compiledGroupsOf hN ρ.words collect (code G)))
        (qTestTOf ρ s nb qT (compiledGroupsOf hN ρ.words collect (code G))) (qTmpl ρ s nb qT [])
        (qTmpl ρ s nb qT (qLastCmpCodes (qPrefixSlots ρ s (compiledGroupsOf hN ρ.words collect (code G))
          (compiledGroupsOf hN ρ.words collect (code G)).length)))
        (qTmpl ρ s nb qT (qLastTestCodes (qPrefixSlots ρ s (compiledGroupsOf hN ρ.words collect (code G))
          (compiledGroupsOf hN ρ.words collect (code G)).length))) := by
  rw [qStepsProgram, Program.comp_run, hgroups, qStepsProg_run ρ roleCode s nb qT _
    (groupKind_compiledGroupsOf hN ρ.words collect (code G))]
  rfl

end Producer

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

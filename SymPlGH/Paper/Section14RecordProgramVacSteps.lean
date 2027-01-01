module

public import SymPlGH.Paper.Section14RecordProgramVacChain
public import SymPlGH.Paper.Section14RecordProgramRotFace
public import SymPlGH.Paper.Section14RecordProgramLeafFace
public import SymPlGH.Paper.Section14RecordProgramEntranceSectors
public import SymPlGH.Paper.Section14RecordMoveClearVertexInvBridge
public import SymPlGH.Paper.Section14RecordMoveClearVertexInvInsert
public import SymPlGH.Paper.Section14RecordProgramHoldTag

/-!
# The steps of the vacuum by machines (proof of Theorem 14.10, `The content`)

The disk after the vacuum step (`vacDiskStepP`), a rotation of a content with its form by the letters of a list of
items (`vacRotStepP`), the juxtaposition with the base vector `β_N` (`vacJuxtStepP`) and the face beyond the stem
(`vacBeyondStepP`) are computed by machines on every input, from the machines of the operations of the kit on forms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run eqP eqP_run flatMapWithProgram flatMapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run singleProgram singleProgram_run
  isNatProgram isNatProgram_run)

local notation "consP" => SymPlGH.Evaluation.Odd.Record.EvenProg.consP

/-! ## Small parts -/

theorem itemsLetters'_eq (r : Record) (Y : List RItem) : itemsLetters' r Y = sbItemsLen r.program Y := by
  unfold itemsLetters' sbItemsLen
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro it _
  rw [itemWord_eq_S, length_itemWordS]

/-- The addresses of the letter nodes of a list of optional wires, in closed form. -/
theorem wireAddrs_eq (base : ℕ) : ∀ os : List (Option ℕ),
    wireAddrs base os = (List.range (os.flatMap Option.toList).length).map (base + ·)
  | [] => rfl
  | none :: os => by simp [wireAddrs, wireAddrs_eq base os]
  | some _ :: os => by
    rw [wireAddrs, wireAddrs_eq (base + 1) os]
    simp only [List.flatMap_cons, Option.toList_some, List.singleton_append, List.length_cons, List.range_succ_eq_map,
      List.map_cons, Nat.add_zero, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply]
    omega

section Parts

variable {J : Type} {eJ : BitEncoding J}

/-- The node `placeCup p a i`. -/
def placeCupP (p a i : Program J ℕ eJ NB) : Program J ENode eJ enodeBits :=
  plainNodeP 3 (consP p (consP a (singleProgram i))) (fun j => .placeCup (p.run j) (a.run j) (i.run j)) fun _ => by
    simp [ENode.fields]

@[simp] theorem placeCupP_run (p a i : Program J ℕ eJ NB) (j : J) :
    (placeCupP p a i).run j = .placeCup (p.run j) (a.run j) (i.run j) := rfl

/-- The stored forms with the form of the node `c` replaced by `g`. -/
def setFormsP (r : Program J Record eJ recordData) (c : Program J ℕ eJ NB) (g : Program J BVForm eJ bvformBits) :
    Program J (List BVForm) eJ (listBitEncoding bvformBits) :=
  mapWithProgram (formsP r) (ifProgram (eqP (fNodeP (entProgram bvformBits)) (inProgram c)) (inProgram g) (entProgram bvformBits))

@[simp] theorem setFormsP_run (r : Program J Record eJ recordData) (c : Program J ℕ eJ NB)
    (g : Program J BVForm eJ bvformBits) (j : J) :
    (setFormsP r c g).run j = (r.run j).forms.map fun h => if h.node = c.run j then g.run j else h := by
  simp only [setFormsP, mapWithProgram_run, formsP_run]
  apply List.map_congr_left
  intro h _
  simp only [ifProgram_run, eqP_run, fNodeP_run, entProgram_run, inProgram_run]
  by_cases e : h.node = c.run j <;> simp [e]

/-- The record with the content of the face `fi` set to `c` and the form of the node `c₀` set to `g`. -/
def setCFP (r : Program J Record eJ recordData) (fi c c₀ : Program J ℕ eJ NB) (g : Program J BVForm eJ bvformBits) :
    Program J Record eJ recordData :=
  recordP (graphP r) (vertexTreesP r) (stretchesP r) (setContentFacesP r fi c) (programP r) (exprsP r)
    (setFormsP r c₀ g) (qP r)

theorem setCFP_run (r : Program J Record eJ recordData) (fi c c₀ : Program J ℕ eJ NB)
    (g : Program J BVForm eJ bvformBits) (j : J) :
    (setCFP r fi c c₀ g).run j = ((r.run j).vacSetContent (fi.run j) (c.run j)).vacSetForm (c₀.run j) (g.run j) := by
  simp only [setCFP, recordP_run, graphP_run, vertexTreesP_run, stretchesP_run, setContentFacesP_run, programP_run,
    exprsP_run, setFormsP_run, qProgram_run, Record.vacSetContent, Record.vacSetForm]

end Parts

/-! ## The steps -/

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
variable {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
variable {J : Type} {eJ : BitEncoding J}

/-- The nodes of the emitted vector of the disk (`vacDiskNodes`). -/
def vacDiskNodesP (n j pA pAd pB : Program J ℕ eJ NB) (o : Program J (Option ℕ) eJ optNB) :
    Program J (List ENode) eJ (listBitEncoding enodeBits) :=
  ifProgram ((optionIsSome NB).comp o)
    (consP (fixedMapP (holdTagP M (constant _ BB true) ((optionGetD NB 0).comp o)) (singleProgram pB) (singleProgram pB))
      (consP (cupP pA) (consP (mtensorP n (addP n (natProgram 1))) (consP (identP pAd)
        (consP (mtensorP j (addP n (natProgram 3))) (consP (mcompP (addP n (natProgram 2)) (addP n (natProgram 4)))
          (consP (fixedP (M.baseTag.comp ((optionGetD NB 0).comp o)) (constant _ LNB []) (singleProgram pB))
            (singleProgram (applyNodeP (addP n (natProgram 5)) (addP n (natProgram 6)))))))))))
    (consP (cupP pA) (consP (identP pAd) (consP (mtensorP j (addP n (natProgram 1))) (consP (mcompP n (addP n (natProgram 2)))
      (consP (fixedP (natProgram ops.unitTag) (constant _ LNB []) (constant _ LNB []))
        (singleProgram (applyNodeP (addP n (natProgram 3)) (addP n (natProgram 4)))))))))

@[simp] theorem vacDiskNodesP_run (n j pA pAd pB : Program J ℕ eJ NB) (o : Program J (Option ℕ) eJ optNB) (x : J) :
    (vacDiskNodesP M n j pA pAd pB o).run x =
      vacDiskNodes ops ops.unitTag (n.run x) (j.run x) (pA.run x) (pAd.run x) (pB.run x) (o.run x) := by
  simp only [vacDiskNodesP, ifProgram_run, Program.comp_run, optionIsSome_run]
  by_cases hs : (o.run x).isSome = true
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs
    simp [hb, vacDiskNodes, M.baseTag_run, fixedMapP_run, holdTagP_run]
  · have hn : o.run x = none := Option.not_isSome_iff_eq_none.1 hs
    simp [hn, vacDiskNodes]

/-- The address of the emitted vector (`vacDiskNode`) and of its map (`vacDiskMap`). -/
def vacDiskNodeP (n : Program J ℕ eJ NB) (o : Program J (Option ℕ) eJ optNB) : Program J ℕ eJ NB :=
  ifProgram ((optionIsSome NB).comp o) (addP n (natProgram 7)) (addP n (natProgram 5))
def vacDiskMapP (n : Program J ℕ eJ NB) (o : Program J (Option ℕ) eJ optNB) : Program J ℕ eJ NB :=
  ifProgram ((optionIsSome NB).comp o) (addP n (natProgram 5)) (addP n (natProgram 3))

@[simp] theorem vacDiskNodeP_run (n : Program J ℕ eJ NB) (o : Program J (Option ℕ) eJ optNB) (x : J) :
    (vacDiskNodeP n o).run x = vacDiskNode (n.run x) (o.run x) := by
  simp only [vacDiskNodeP, ifProgram_run, Program.comp_run, optionIsSome_run, addP_run, natProgram_run]
  rcases o.run x with _ | b <;> rfl
@[simp] theorem vacDiskMapP_run (n : Program J ℕ eJ NB) (o : Program J (Option ℕ) eJ optNB) (x : J) :
    (vacDiskMapP n o).run x = vacDiskMap (n.run x) (o.run x) := by
  simp only [vacDiskMapP, ifProgram_run, Program.comp_run, optionIsSome_run, addP_run, natProgram_run]
  rcases o.run x with _ | b <;> rfl

/-- **The disk after the vacuum step** (`vacDiskStep`), with the tag `ops.unitTag`. -/
def vacDiskStepP (pA fi : Program J ℕ eJ NB) (fm : Program J BVForm eJ bvformBits)
    (r : Program J Record eJ recordData) : Program J Record eJ recordData :=
  let o := fRightP fm
  let pw := lengthProgram (programP r)
  let n := lengthProgram (exprsP r)
  let r₁ := recordP (graphP r) (vertexTreesP r) (stretchesP r) (facesP r)
    (appP (programP r) (consP (dualNodeP pA) (mapWithProgram (optToListP o) (letterNodeP (M.wire.comp (entProgram NB))))))
    (appP (exprsP r) (vacDiskNodesP M n (fMapP fm) pA pw (addP pw (natProgram 1)) o)) (formsP r) (qP r)
  setCFP r₁ fi (vacDiskNodeP n o) (fNodeP fm) (bvformP (vacDiskNodeP n o) o (constant _ optNB none) (vacDiskMapP n o))

theorem vacDiskStepP_run (pA fi : Program J ℕ eJ NB) (fm : Program J BVForm eJ bvformBits)
    (r : Program J Record eJ recordData) (x : J) :
    (vacDiskStepP M pA fi fm r).run x =
      vacDiskStep ops ops.unitTag (pA.run x) (fi.run x) (fm.run x) (r.run x) := by
  unfold vacDiskStep
  rw [vacDiskStepP, setCFP_run]
  simp only [recordP_run, graphP_run, vertexTreesP_run, stretchesP_run, facesP_run, appP_run, programP_run,
    SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, dualNodeP_run, mapWithProgram_run, optToListP_run, fRightP_run,
    letterNodeP_run, Program.comp_run, Function.comp_apply, entProgram_run, M.wire_run, exprsP_run, vacDiskNodesP_run,
    lengthProgram_run, fMapP_run, addP_run, natProgram_run, formsP_run, qProgram_run, vacDiskNodeP_run, fNodeP_run, bvformP_run,
    constant_run, vacDiskMapP_run, Record.pushExprs_eq_with, Record.vacPushWords]
  rcases (fm.run x).right with _ | b <;> rfl

/-- **A rotation of a content with its form by the letters of the items `Y`** (`vacRotStep`); the strings of the
items are those of `r₀`. -/
def vacRotStepP (r₀ : Program J Record eJ recordData) (Y : Program J (List RItem) eJ (listBitEncoding ritemBits))
    (rf : Program J (Record × BVForm) eJ rfBits) : Program J (Record × BVForm) eJ rfBits :=
  let r := (projectFirst recordData bvformBits).comp rf
  let f := (projectSecond recordData bvformBits).comp rf
  let ch := dualChainP (lengthProgram (programP r)) r₀ Y
  let r₁ := withProgramP r (appP (programP r) ((projectFirst _ NB).comp ch))
  ifProgram (isNatProgram (lengthProgram Y) 0) rf
    ((pushP r₁ (M.rot.rotateNodesP r₁ f ((projectSecond _ NB).comp ch) (itemsLenP (programP r₀) Y))).fanout
      (M.rot.rotateFormP r₁ f ((projectSecond _ NB).comp ch)))

theorem vacRotStepP_run (r₀ : Program J Record eJ recordData) (Y : Program J (List RItem) eJ (listBitEncoding ritemBits))
    (rf : Program J (Record × BVForm) eJ rfBits) (x : J) :
    (vacRotStepP M r₀ Y rf).run x = vacRotStep ops (r₀.run x) (Y.run x) (rf.run x) := by
  unfold vacRotStep
  simp only [vacRotStepP, ifProgram_run, isNatProgram_run, lengthProgram_run]
  by_cases hY : Y.run x = []
  · simp [hY]
  · have hl : (Y.run x).length ≠ 0 := by simpa using hY
    simp only [hl, decide_false, Bool.false_eq_true, ite_false, hY, Program.fanout_run, pushP_run,
      RotMachines.rotateNodesP_run, RotMachines.rotateFormP_run, withProgramP_run, appP_run, programP_run,
      Program.comp_run, Function.comp_apply, projectFirst_run, projectSecond_run, dualChainP_run, lengthProgram_run,
      itemsLenP_run, itemsLetters'_eq]
    rfl

/-- **The juxtaposition with the base vector `β_N` on the node `pA`** (`vacJuxtStep`). -/
def vacJuxtStepP (N pA : Program J ℕ eJ NB) (rf : Program J (Record × BVForm) eJ rfBits) :
    Program J (Record × BVForm) eJ rfBits :=
  let r := (projectFirst recordData bvformBits).comp rf
  let f₁ := (projectSecond recordData bvformBits).comp rf
  let n := lengthProgram (exprsP r)
  let fβ := bvformP n (constant _ optNB none) ((optionSome NB).comp N) (addP n (natProgram 1))
  let q := quadP f₁ fβ
  let gR := M.gatherR.comp q
  let gL := M.gatherL.comp q
  let b := lengthProgram (programP r)
  let srcW := appP (optToListP gR) (optToListP gL)
  let tgtW := appP (optToListP (fRightP f₁)) (optToListP (fLeftP f₁))
  let src := mapWithProgram (indicesP srcW) (addP (inProgram b) (entProgram NB))
  let tgt := appP (mapWithProgram (indicesP tgtW) (addP (addP (inProgram b) (inProgram (lengthProgram srcW))) (entProgram NB))) (singleProgram pA)
  let r₂ := recordP (graphP r) (vertexTreesP r) (stretchesP r) (facesP r)
    (appP (programP r) (mapWithProgram (appP srcW tgtW) (letterNodeP (M.wire.comp (entProgram NB)))))
    (appP (exprsP r) (consP (fixedP (M.baseTag.comp N) (constant _ LNB []) (singleProgram pA))
      (consP (fixedMapP (holdTagP M (constant _ BB false) N) (singleProgram pA) (singleProgram pA))
        (singleProgram (fixedMapP (M.gatherTag.comp q) src tgt)))))
    (formsP r) (qP r)
  let m := addP n (natProgram 3)
  (pushP r₂ (consP (mtensorP (fMapP f₁) (fMapP fβ)) (consP (mcompP (addP n (natProgram 2)) m)
      (consP (scalarP (M.gatherConst.comp q) (addP m (natProgram 1))) (singleProgram (juxtP (fNodeP f₁) (fNodeP fβ))))))).fanout
    (bvformP (addP m (natProgram 3)) gR gL (addP m (natProgram 2)))

theorem vacJuxtStepP_run (N pA : Program J ℕ eJ NB) (rf : Program J (Record × BVForm) eJ rfBits) (x : J) :
    (vacJuxtStepP M N pA rf).run x = vacJuxtStep ops (N.run x) (pA.run x) (rf.run x) := by
  unfold vacJuxtStep
  simp only [vacJuxtStepP, Program.fanout_run, pushP_run, recordP_run, graphP_run, vertexTreesP_run, stretchesP_run,
    facesP_run, appP_run, programP_run, mapWithProgram_run, Program.comp_run, Function.comp_apply, entProgram_run,
    letterNodeP_run, M.wire_run, optToListP_run, quadP_run, M.gatherR_run, M.gatherL_run, fRightP_run, fLeftP_run,
    exprsP_run, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, fixedP_run, M.baseTag_run, constant_run,
    singleProgram_run, identP_run, fixedMapP_run, holdTagP_run, M.gatherTag_run, indicesP_run, addP_run, inProgram_run, lengthProgram_run, formsP_run,
    qProgram_run, mtensorP_run, fMapP_run, bvformP_run, mcompP_run, natProgram_run, scalarP_run, M.gatherConst_run, juxtP_run,
    fNodeP_run, optionSome_run, projectFirst_run, projectSecond_run, Record.pushExprs_eq_with,
    Record.vacPushWords, Record.pushExpr, juxtNodes, wireNodes, wireAddrs_eq]
  refine Prod.ext ?_ (by simp [Nat.add_assoc])
  simp [List.flatMap_cons, List.map_append, List.length_flatMap, Nat.add_assoc, List.append_assoc]

/-- **The face beyond the stem after the vacuum step** (`vacBeyondStep`). -/
def vacBeyondStepP (r₀ : Program J Record eJ recordData) (N pA fj : Program J ℕ eJ NB)
    (fm : Program J BVForm eJ bvformBits) (Y₁ Y₂ : Program J (List RItem) eJ (listBitEncoding ritemBits))
    (r : Program J Record eJ recordData) : Program J Record eJ recordData :=
  let rf := vacRotStepP M r₀ Y₂ (vacJuxtStepP M N pA (vacRotStepP M r₀ Y₁ (r.fanout fm)))
  let f := (projectSecond recordData bvformBits).comp rf
  setCFP ((projectFirst recordData bvformBits).comp rf) fj (fNodeP f) (fNodeP fm) f

theorem vacBeyondStepP_run (r₀ : Program J Record eJ recordData) (N pA fj : Program J ℕ eJ NB)
    (fm : Program J BVForm eJ bvformBits) (Y₁ Y₂ : Program J (List RItem) eJ (listBitEncoding ritemBits))
    (r : Program J Record eJ recordData) (x : J) :
    (vacBeyondStepP M r₀ N pA fj fm Y₁ Y₂ r).run x =
      vacBeyondStep ops (r₀.run x) (N.run x) (pA.run x) (fj.run x) (fm.run x) (Y₁.run x) (Y₂.run x) (r.run x) := by
  unfold vacBeyondStep
  rw [vacBeyondStepP, setCFP_run]
  simp only [Program.comp_run, Function.comp_apply, projectFirst_run, projectSecond_run, fNodeP_run,
    vacRotStepP_run, vacJuxtStepP_run, Program.fanout_run]

end Steps

end SymPlGH.Paper.Section14Record

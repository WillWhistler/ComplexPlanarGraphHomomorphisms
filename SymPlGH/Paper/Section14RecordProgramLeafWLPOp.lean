module

public import SymPlGH.Paper.Section14RecordProgramLeafWLPContent

/-!
# The machine of the unshaded doubled leaf (Lemma 14.11, proof of Lemma 14.23)

The move at an unshaded doubled leaf with the emission of the kit (`wlpStep ops (leafEmission ops cT dT)`) as a
machine (`wlpStepP`), from the machines of the operations of the kit on forms (`LeafMachines`), of the fixed scalar of
an exposed wire and of the listed decoder.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run eqP eqP_run memP memP_run takeP takeP_run dropP dropP_run idxOfProgram idxOfProgram_run
  revProgram revProgram_run flattenProgram flattenProgram_run lookupDP lookupDP_run enumProgram enumProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run appP appP_run addP addP_run
  subP subP_run notP notP_run isNatProgram isNatProgram_run)
open LeafOp (slRP slDP slRP_run slDP_run)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

namespace WlpOp

variable {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
  (cTP : Program ℕ ℕ NB NB) (dTP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB)

/-- The reading of the bigon. -/
def bigonReading : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits) :=
  flattenProgram (revProgram (faceEntriesP bigonFace))

/-- The items of the reading of the bigon before `U` (`Record.bigonPre`). -/
def bigonPreP : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits) :=
  let l := appP nearU wlIntervalItems
  let it := getDP (natProgram 0) l ⟨0, none, 0⟩
  ifProgram (isNatProgram (lengthProgram l) 0) (constant _ _ [])
    (takeP (idxOfProgram (natProgram 1) (mapWithProgram bigonReading (ifProgram (sameItemP (inProgram it) (entProgram ritemBits)) (natProgram 1) (natProgram 0))))
      bigonReading)

/-- The aligned form of the bigon (`Record.leafAligned`). -/
def aligned : Program MoveIn (Record × BVForm) moveInBits rfBits :=
  wlpRotStepP M slRP bigonFormP' (wlFl bigonPreP)

/-- The record of the aligned form. -/
def alignedR : Program MoveIn Record moveInBits recordData := (projectFirst recordData bvformBits).comp (aligned M)
/-- The aligned form. -/
def alignedF : Program MoveIn BVForm moveInBits bvformBits := (projectSecond recordData bvformBits).comp (aligned M)

/-- The shore of the hub. -/
def wlSide : Program MoveIn Bool moveInBits BB := shoreAtP slRP R₂

/-- The exposed wire. -/
def mainWire : Program MoveIn (Option ℕ) moveInBits optNB :=
  ifProgram wlSide (fRightP (alignedF M)) (fLeftP (alignedF M))

/-- The emission on the aligned form. -/
def wlEmitted : Program MoveIn (Record × BVForm) moveInBits rfBits := emitStepP M cTP wlSide (alignedR M) (alignedF M)

/-- The items wlMoved to the end by the last rotation (`Record.emitMoved`). -/
def wlMoved : Program MoveIn (List (ℕ × Bool)) moveInBits itemsBits :=
  appP (ifProgram (slOrP (notP wlSide) (notP ((optionIsSome NB).comp (mainWire M)))) (constant _ _ [])
      (singleProgram ((addP (lengthProgram (programP (alignedR M))) (natProgram 1)).fanout (constant _ BB false))))
    (wlFl nearU)

/-- The run of the emission (`Record.leafRun`). -/
def wlRun : Program MoveIn (Record × BVForm) moveInBits rfBits :=
  wlpRotStepP M ((projectFirst recordData bvformBits).comp (wlEmitted M cTP))
    ((projectSecond recordData bvformBits).comp (wlEmitted M cTP)) (wlMoved M)

/-- The record of the run. -/
def runR : Program MoveIn Record moveInBits recordData := (projectFirst recordData bvformBits).comp (wlRun M cTP)
/-- The form of the run. -/
def runF : Program MoveIn BVForm moveInBits bvformBits := (projectSecond recordData bvformBits).comp (wlRun M cTP)

/-- The readout of (B2) with the node of its string. -/
def readoutP : Program MoveIn (Option (ℕ × ℕ)) moveInBits (optionBitEncoding (prodBitEncoding NB NB)) :=
  ifProgram ((optionIsSome NB).comp (mainWire M))
    ((optionSome _).comp ((dTP.comp (wlSide.fanout ((optionGetD NB 0).comp (mainWire M)))).fanout
      (addP (lengthProgram (programP (alignedR M))) (natProgram 1))))
    (constant _ _ none)

/-- The corner `P_z` of the hub. -/
def ki : Program MoveIn ℕ moveInBits NB := lpreP slRP (RP (graphP slRP) slDP)
/-- The face beyond. -/
def beyond : Program MoveIn (List ℕ × List (List RItem) × ℕ) moveInBits faceBits := faceWithP slRP ki

/-- The readout leaf of (B2) with its key. -/
def ro : Program MoveIn (Option (ℕ × ℕ × ℕ)) moveInBits (optionBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB))) :=
  let x := (optionGetD _ (0, 0)).comp (readoutP M dTP)
  ifProgram ((optionIsSome _).comp (readoutP M dTP))
    ((optionSome _).comp ((keyBoundP slRP).fanout (((projectFirst NB NB).comp x).fanout ((projectSecond NB NB).comp x))))
    (constant _ _ none)

/-- The new items of the face beyond. -/
def wlNewItems : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits) :=
  let x := (optionGetD _ (0, 0, 0)).comp (ro M dTP)
  appP wlIntervalItems (ifProgram ((optionIsSome _).comp (ro M dTP))
    (singleProgram (ritemP ((projectFirst NB _).comp x) (constant _ _ none) ((projectSecond NB NB).comp
      ((projectSecond NB _).comp x)))) (constant _ _ []))

/-- The record before the content: the program and the expressions of the wlEmitted vector. -/
def s₀ : Program MoveIn Record moveInBits recordData :=
  recordP (graphP slRP) (vertexTreesP slRP) (stretchesP slRP) (facesP slRP)
    (appP (programP slRP) (dropP (lengthProgram (programP slRP)) (programP (runR M cTP))))
    (appP (exprsP slRP) (dropP (lengthProgram (exprsP slRP)) (exprsP (runR M cTP)))) (formsP slRP) (qP slRP)

/-- The position of `P_z` in the face beyond. -/
def kiIdx : Program MoveIn ℕ moveInBits NB := idxOfProgram ki (faceDartsP beyond)

/-- The items of the stretch before `P_z`. -/
def stretchKi : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits) :=
  leafStretchItemsP slRP (RP (graphP slRP) ki)

/-- The items before the far wlSide of `U` (`Record.wlpPre`). -/
def preProgram : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits) :=
  appP (flattenProgram (revProgram (dropP (addP kiIdx (natProgram 1)) (faceEntriesP beyond)))) stretchKi

/-- The items after the far wlSide of `U` (`Record.wlpSuf`). -/
def sufP : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits) :=
  appP (dropP (ifProgram ((optionIsSome _).comp U) (natProgram 1) (natProgram 0))
      (dropP (lengthProgram stretchKi) (getDP kiIdx (faceEntriesP beyond) [])))
    (flattenProgram (revProgram (takeP kiIdx (faceEntriesP beyond))))

/-- **The content of the face beyond with its form** (`wlpContent`). -/
def content : Program MoveIn (Record × BVForm) moveInBits rfBits :=
  let x₁ := wlpRotStepP M (s₀ M cTP) (formOrP slRP (faceContentP beyond)) (wlFl preProgram)
  let x₂ := slJuxtStepP M ((projectSecond recordData bvformBits).comp x₁) ((projectFirst recordData bvformBits).comp x₁)
    (runF M cTP)
  let x₃ := wlpCloseStepP ((projectFirst recordData bvformBits).comp x₂) ((projectSecond recordData bvformBits).comp x₂)
    (itemsLenP (programP (s₀ M cTP)) (wlNewItems M dTP)) U
  wlpRotStepP M ((projectFirst recordData bvformBits).comp x₃) ((projectSecond recordData bvformBits).comp x₃)
    (wlFl (appP (wlNewItems M dTP) sufP))

/-- The cleared tree of the hub, with a default. -/
def splitD : Program MoveIn (Option (ℕ × ℕ × Bool) × ℕ × (ℕ × List ℕ)) moveInBits
    (prodBitEncoding optEntryBits (prodBitEncoding NB (prodBitEncoding NB LNB))) :=
  (optionGetD _ (none, 0, (0, []))).comp split
/-- The number of further legs of the hub. -/
def hubN : Program MoveIn ℕ moveInBits NB :=
  (projectFirst NB LNB).comp ((projectSecond NB _).comp ((projectSecond optEntryBits _).comp splitD))
/-- The tokens of the further legs of the hub. -/
def hubL : Program MoveIn (List ℕ) moveInBits LNB :=
  (projectSecond NB LNB).comp ((projectSecond NB _).comp ((projectSecond optEntryBits _).comp splitD))
/-- The readout leaf of (B2), with a default. -/
def roD : Program MoveIn (ℕ × ℕ × ℕ) moveInBits (prodBitEncoding NB (prodBitEncoding NB NB)) :=
  (optionGetD _ (0, 0, 0)).comp (ro M dTP)
/-- The fields of the readout leaf. -/
def ro₁ : Program MoveIn ℕ moveInBits NB := (projectFirst NB _).comp (roD M dTP)
def ro₂ : Program MoveIn ℕ moveInBits NB := (projectFirst NB NB).comp ((projectSecond NB _).comp (roD M dTP))
def ro₃ : Program MoveIn ℕ moveInBits NB := (projectSecond NB NB).comp ((projectSecond NB _).comp (roD M dTP))

/-- The tree of the hub after the move (`hubAfter`), on the tokens of the further legs. -/
def hubAfterP : Program MoveIn RTree moveInBits rtreeBits :=
  rtreeP (ifProgram ((optionIsSome _).comp (ro M dTP))
      (ifProgram (eqP hubN (natProgram 0)) (numsP [natProgram 2, ro₁ M dTP, ro₂ M dTP, ro₃ M dTP, natProgram 0])
        (appP (numsP [natProgram 0, addP hubN (natProgram 1), natProgram 2, ro₁ M dTP, ro₂ M dTP, ro₃ M dTP, natProgram 0]) hubL))
      (ifProgram (eqP hubN (natProgram 1)) hubL (appP (numsP [natProgram 0, hubN]) hubL)))
    (fun x' => match hubSplit ((treeAtDart R₂).run x') with
      | some (_, _, th) => hubAfter ((ro M dTP).run x') th
      | none => hubAfter ((ro M dTP).run x') .nil)
    fun x' => by
      have hsp : split.run x' = (hubSplit ((treeAtDart R₂).run x')).map hubLegs := by
        simp only [split, hubSplitP_run, rtreeCodeP_run, hubSplitCode_eq]
      have key : ∀ (o : Option (ℕ × ℕ × ℕ)) (n : ℕ) (l : List ℕ),
          (if o.isSome = true then
            (if n = 0 then [2, (o.getD (0, 0, 0)).1, (o.getD (0, 0, 0)).2.1, (o.getD (0, 0, 0)).2.2, 0]
              else [0, n + 1, 2, (o.getD (0, 0, 0)).1, (o.getD (0, 0, 0)).2.1, (o.getD (0, 0, 0)).2.2, 0] ++ l)
          else if n = 1 then l else [0, n] ++ l) = hubAfterCode o n l := by
        intro o n l
        rcases o with _ | ⟨a, b, c⟩
        · simp [hubAfterCode]
        · rcases n with _ | n <;> simp [hubAfterCode]
      simp only [ifProgram_run, Program.comp_run, Function.comp_apply, optionIsSome_run, eqP_run, natProgram_run, numsP_run,
        appP_run, addP_run, projectFirst_run, projectSecond_run, optionGetD_run, hubN, hubL, splitD, ro₁, ro₂, ro₃,
        roD, hsp, List.map_cons, List.map_nil, decide_eq_true_eq]
      rw [key]
      rcases h : hubSplit ((treeAtDart R₂).run x') with _ | ⟨U', cz, th⟩
      · simp [hubAfter_code, RForest.length, RForest.code]
      · simp [hubAfter_code, hubLegs]

/-- **The trees of the vertices after the move** (`Record.leafVertexTrees`). -/
def vtreesAfter : Program MoveIn (List (ℕ × RTree)) moveInBits (listBitEncoding vtreeBits) :=
  let v := entProgram (I := MoveIn) (eI := moveInBits) vtreeBits
  let v1 := (projectFirst NB rtreeBits).comp v
  SymPlGH.Evaluation.Odd.Record.EvenProg.consP ((leafRankP slRP slDP ki).fanout (hubAfterP M dTP))
    (mapWithProgram (filterWithProgram (vertexTreesP slRP) (notP (slOrP (eqP v1 (inProgram slDP)) (eqP v1 (inProgram R₂)))))
      ((leafRankP (inProgram slRP) (inProgram slDP) ((projectFirst NB rtreeBits).comp (entProgram vtreeBits))).fanout
        ((projectSecond NB rtreeBits).comp (entProgram vtreeBits))))

/-- **The stretches after the move** (`Record.leafStretches`). -/
def stretchesAfterW : Program MoveIn (List (ℕ × List (Bool × RTree))) moveInBits (listBitEncoding stretchBits) :=
  let i : Program (ℕ × MoveIn) ℕ (prodBitEncoding NB moveInBits) NB := entProgram NB
  mapWithProgram (filterWithProgram (shapeDartsP slRP)
      (ifProgram (leafKeepP (inProgram slRP) (inProgram slDP) i) (shadedAtP (graphP (inProgram slRP)) i) (constant _ BB false)))
    ((leafRankP (inProgram slRP) (inProgram slDP) i).fanout (ifProgram (eqP i (inProgram (RP (graphP slRP) ki)))
      (appP (stretchOfP (inProgram slRP) i) (inProgram interval)) (stretchOfP (inProgram slRP) i)))

/-- The items of a wlSide of `U` removed (`dropSide U true`). -/
def dropFarU {J : Type} {eJ : BitEncoding J} (u : Program J (Option (ℕ × ℕ × Bool)) eJ optEntryBits)
    (l : Program J (List RItem) eJ (listBitEncoding ritemBits)) : Program J (List RItem) eJ (listBitEncoding ritemBits) :=
  let k := chFstP ((optionGetD chainEntryBits (0, 0, false)).comp u)
  ifProgram ((optionIsSome _).comp u)
    (filterWithProgram l (notP (ifProgram (eqP (itKeyP (entProgram ritemBits)) (inProgram k))
      (ifProgram ((optionIsSome BB).comp (itSideP (entProgram ritemBits))) ((optionGetD BB false).comp (itSideP (entProgram ritemBits)))
        (constant _ BB false)) (constant _ BB false)))) l

/-- **The faces after the move.** -/
def wlFacesAfter : Program MoveIn (List (List ℕ × List (List RItem) × ℕ)) moveInBits (listBitEncoding faceBits) :=
  let f := entProgram (I := MoveIn) (eI := moveInBits) faceBits
  let renum := mapWithProgram (faceDartsP f) (leafRankP (inProgram (inProgram slRP)) (inProgram (inProgram slDP)) (entProgram NB))
  let mF := lengthProgram stretchKi
  let e := entProgram (I := (List ℕ × List (List RItem) × ℕ) × MoveIn)
    (eI := prodBitEncoding faceBits moveInBits) (listBitEncoding ritemBits)
  let entriesD := mapWithProgram (faceEntriesP f) (dropFarU (inProgram (inProgram U)) e)
  let k : Program ((ℕ × List RItem) × (List ℕ × List (List RItem) × ℕ) × MoveIn) ℕ _ NB :=
    (projectFirst NB _).comp (entProgram _)
  let e' : Program ((ℕ × List RItem) × (List ℕ × List (List RItem) × ℕ) × MoveIn) (List RItem) _ _ :=
    (projectSecond NB _).comp (entProgram _)
  let modified := mapWithProgram (enumProgram entriesD) (ifProgram (eqP k (inProgram (inProgram kiIdx)))
    (appP (appP (takeP (inProgram (inProgram mF)) e') (inProgram (inProgram (wlNewItems M dTP)))) (dropP (inProgram (inProgram mF)) e')) e')
  flatMapWithProgram (facesP slRP) (ifProgram (memP (inProgram slDP) (faceDartsP f)) (constant _ _ [])
    (ifProgram (memP (inProgram ki) (faceDartsP f))
      (singleProgram (renum.fanout (modified.fanout (inProgram (fNodeP ((projectSecond recordData bvformBits).comp
        (content M cTP dTP)))))))
      (singleProgram (renum.fanout ((faceEntriesP f).fanout (faceContentP f))))))

/-- **The forms after the move.** -/
def formsAfter : Program MoveIn (List BVForm) moveInBits (listBitEncoding bvformBits) :=
  appP (filterWithProgram (formsP slRP) (notP (slOrP (eqP (fNodeP (entProgram bvformBits)) (inProgram (faceContentP beyond)))
      (eqP (fNodeP (entProgram bvformBits)) (inProgram (faceContentP bigonFace))))))
    (singleProgram ((projectSecond recordData bvformBits).comp (content M cTP dTP)))

/-- **The record after the move.** -/
def recordAfter : Program MoveIn Record moveInBits recordData :=
  let x := content M cTP dTP
  recordP (leafGraphP slRP slDP) (vtreesAfter M dTP) (stretchesAfterW) (wlFacesAfter M cTP dTP)
    (programP ((projectFirst recordData bvformBits).comp x)) (exprsP ((projectFirst recordData bvformBits).comp x))
    (formsAfter M cTP dTP) (qP slRP)

end WlpOp

open WlpOp in
/-- **The machine of the move at an unshaded doubled leaf.** -/
def wlpStepP {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
    (cTP : Program ℕ ℕ NB NB) (dTP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB) :
    Program MoveIn (Option Record) moveInBits (optionBitEncoding recordData) :=
  ifProgram ((optionIsSome _).comp split) ((optionSome recordData).comp (recordAfter M cTP dTP)) (constant _ _ none)

end SymPlGH.Paper.Section14Record

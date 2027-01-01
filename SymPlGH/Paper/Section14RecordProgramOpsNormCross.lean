module

public import SymPlGH.Paper.Section14RecordProgramOpsNormP

/-!
# The machine of the rule at a crossing of the normal form (proof of Lemma 14.23, `Trees`)

The rule at a crossing (`normCrossF`, `RTree.crossOn`) reads the root of the normal form of the child on its first
tokens: an equality tensor with no further leg (the crossing is removed), a crossing (the two are merged, with the
nodes of `mergeNodes`), a readout leaf (the crossing is absorbed, with the nodes of `absorbNodes`), or anything else
(the crossing is kept). The lengths of the strings of the crossings are read in the lengths of the strings of the
program (`wordLensProgram`). `normCrossP_run`: the machine computes the rule.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run dropP dropP_run flattenProgram flattenProgram_run
  bandProgram bandProgram_run borProgram borProgram_run wordLens wordLensProgram wordLensProgram_run word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run appP appP_run singleProgram singleProgram_run
  consP consP_run notP notP_run addP addP_run)

/-- The input of the rule at a crossing. -/
abbrev CrossIn := (ℕ × ℕ × Bool) × NormV × NormS

/-- The encoding of the input of the rule at a crossing. -/
abbrev crossInBits : BitEncoding CrossIn :=
  prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB)) (prodBitEncoding normVBits normSBits)

namespace NormCross

/-- The key of the crossing. -/
def keyP : Program CrossIn ℕ crossInBits NB := (projectFirst NB _).comp (projectFirst _ _)
/-- The node of the crossing. -/
def pP : Program CrossIn ℕ crossInBits NB :=
  (projectFirst NB BB).comp ((projectSecond NB _).comp (projectFirst _ _))
/-- The passage of the crossing. -/
def cInvP : Program CrossIn Bool crossInBits BB :=
  (projectSecond NB BB).comp ((projectSecond NB _).comp (projectFirst _ _))
/-- The normal form of the child. -/
def tP : Program CrossIn RTree crossInBits rtreeBits :=
  (projectFirst rtreeBits _).comp ((projectFirst _ (listBitEncoding normStepBits)).comp
    ((projectFirst normVBits normSBits).comp (projectSecond _ _)))
/-- The steps of the child. -/
def stepsP : Program CrossIn (List NormStep) crossInBits (listBitEncoding normStepBits) :=
  (projectSecond _ (listBitEncoding normStepBits)).comp ((projectFirst normVBits normSBits).comp (projectSecond _ _))
/-- The threaded state. -/
def cStP : Program CrossIn NormS crossInBits normSBits := (projectSecond normVBits normSBits).comp (projectSecond _ _)
/-- The program. -/
def cWsP : Program CrossIn WordProgram crossInBits programBits := (projectFirst programBits NB).comp cStP
/-- The next fresh key. -/
def kfP : Program CrossIn ℕ crossInBits NB := (projectSecond programBits NB).comp cStP

@[simp] theorem keyP_run (j : CrossIn) : keyP.run j = j.1.1 := rfl
@[simp] theorem pProgram_run (j : CrossIn) : pP.run j = j.1.2.1 := rfl
@[simp] theorem cInvP_run (j : CrossIn) : cInvP.run j = j.1.2.2 := rfl
@[simp] theorem tP_run (j : CrossIn) : tP.run j = j.2.1.1.1 := rfl
@[simp] theorem stepsP_run (j : CrossIn) : stepsP.run j = j.2.1.2 := rfl
@[simp] theorem cStP_run (j : CrossIn) : cStP.run j = j.2.2 := rfl
@[simp] theorem cWsP_run (j : CrossIn) : cWsP.run j = j.2.2.1 := rfl
@[simp] theorem kfP_run (j : CrossIn) : kfP.run j = j.2.2.2 := rfl

/-- A token of the child. -/
def cTokP (k : ℕ) : Program CrossIn ℕ crossInBits NB := getDP (natProgram k) (rtreeCodeP tP) 9
/-- The child is an equality tensor with no further leg. -/
def isNilProgram : Program CrossIn Bool crossInBits BB := bandProgram (isNatProgram (cTokP 0) 0) (isNatProgram (cTokP 1) 0)
/-- The length of the string of a node of the program. -/
def lenP (x : Program CrossIn ℕ crossInBits NB) : Program CrossIn ℕ crossInBits NB :=
  getDP x (wordLensProgram.comp cWsP) 0
/-- The passage of the crossing of the child. -/
def inv₂P : Program CrossIn Bool crossInBits BB := isNatProgram (cTokP 3) 1
/-- The two passages agree. -/
def sameP : Program CrossIn Bool crossInBits BB := borProgram (bandProgram cInvP inv₂P) (bandProgram (notP cInvP) (notP inv₂P))

@[simp] theorem cTokP_run (k : ℕ) (j : CrossIn) : (cTokP k).run j = j.2.1.1.1.code.getD k 9 := by simp [cTokP]
@[simp] theorem lenP_run (x : Program CrossIn ℕ crossInBits NB) (j : CrossIn) :
    (lenP x).run j = (wordLens j.2.2.1).getD (x.run j) 0 := by simp [lenP, wordLensProgram_run]

theorem crossWord_length (ws : WordProgram) (p : ℕ) (inv : Bool) :
    (crossWord ws p inv).length = (wordLens ws).getD p 0 := by
  rw [← word_length]; unfold crossWord; split_ifs <;> simp [WordNode.dualWord]

/-! ## The merged crossing -/

/-- The node of two merged crossings (`mergeNodes`). -/
def mIdxP : Program CrossIn ℕ crossInBits NB := ifProgram sameP (lengthProgram cWsP) (addP (lengthProgram cWsP) (natProgram 1))
/-- The passage of two merged crossings. -/
def mPasP : Program CrossIn Bool crossInBits BB := ifProgram sameP cInvP (constant _ BB false)
/-- The program after two merged crossings. -/
def mWsP : Program CrossIn WordProgram crossInBits programBits :=
  appP cWsP (ifProgram sameP (singleProgram (ifProgram cInvP (catNodeQ pP (cTokP 2)) (catNodeQ (cTokP 2) pP)))
    (ifProgram cInvP (consP (dualNodeP pP) (singleProgram (catNodeQ (cTokP 2) (lengthProgram cWsP))))
      (consP (dualNodeP (cTokP 2)) (singleProgram (catNodeQ (lengthProgram cWsP) pP)))))

theorem merge_run (j : CrossIn) :
    (mIdxP.run j, mPasP.run j, mWsP.run j) =
      mergeNodes j.2.2.1 j.1.2.1 j.1.2.2 (j.2.1.1.1.code.getD 2 9) (decide (j.2.1.1.1.code.getD 3 9 = 1)) := by
  simp only [mIdxP, mPasP, mWsP, mergeNodes, ifProgram_run, sameP, borProgram_run, bandProgram_run, notP_run, cInvP_run, inv₂P,
    isNatProgram_run, cTokP_run, lengthProgram_run, cWsP_run, addP_run, natProgram_run, appP_run, singleProgram_run, consP_run, catNodeQ_run,
    dualNodeP_run, pProgram_run, constant_run, mergeNode]
  cases j.1.2.2 <;> cases decide (j.2.1.1.1.code.getD 3 9 = 1) <;> simp

/-! ## The outputs -/

/-- The case of the root of the child: `0` removed, `1` merged, `2` absorbed, `3` kept. -/
def caseOf (t : RTree) : ℕ :=
  if t.code.getD 0 9 = 0 ∧ t.code.getD 1 9 = 0 then 0 else if t.code.getD 0 9 = 1 then 1
  else if t.code.getD 0 9 = 2 then 2 else 3

/-- The case of the root of the child, read by a machine. -/
def caseP : Program CrossIn ℕ crossInBits NB :=
  ifProgram isNilProgram (natProgram 0) (ifProgram (isNatProgram (cTokP 0) 1) (natProgram 1) (ifProgram (isNatProgram (cTokP 0) 2) (natProgram 2) (natProgram 3)))

@[simp] theorem caseP_run (j : CrossIn) : caseP.run j = caseOf j.2.1.1.1 := by
  simp only [caseP, caseOf, ifProgram_run, isNilProgram, bandProgram_run, isNatProgram_run, cTokP_run, natProgram_run]
  by_cases h0 : j.2.1.1.1.code.getD 0 9 = 0 <;> by_cases h1 : j.2.1.1.1.code.getD 1 9 = 0 <;> simp [h0, h1]

/-- The tokens of the tree after the rule. -/
def toksP : Program CrossIn (List ℕ) crossInBits LNB :=
  ifProgram (isNatProgram caseP 0) (natsP [natProgram 0, natProgram 0])
  (ifProgram (isNatProgram caseP 1) (consP (natProgram 1) (consP kfP (consP mIdxP (consP (bitNatP mPasP) (dropP (natProgram 4)
      (rtreeCodeP tP))))))
  (ifProgram (isNatProgram caseP 2) (natsP [natProgram 2, kfP, cTokP 2, addP (lengthProgram cWsP) (natProgram 2), addP (cTokP 4) (natProgram 1)])
    (consP (natProgram 1) (consP keyP (consP pP (consP (bitNatP cInvP) (rtreeCodeP tP)))))))

theorem toNat_decide_eq (b : Bool) : decide (b.toNat = 1) = b := by cases b <;> rfl

theorem toksP_run (j : CrossIn) : toksP.run j = (normCrossF j.1 j.2.1 j.2.2).1.1.1.code := by
  obtain ⟨⟨key, p, inv⟩, ⟨⟨t, spl⟩, steps⟩, ws, kf⟩ := j
  have hm := merge_run ((key, p, inv), ((t, spl), steps), ws, kf)
  simp only at hm
  rcases t with ⟨_ | ⟨c, cs⟩⟩ | ⟨k₂, p₂, inv₂, c₂⟩ | ⟨kr, k, z, d⟩ | c
  · simp [toksP, caseOf, normCrossF, RTree.crossOn, RTree.code, RForest.code, RForest.length]
  · simp [toksP, caseOf, normCrossF, RTree.crossOn, RTree.code, RForest.code, RForest.length]
  · simp only [RTree.code, List.getD_cons_succ, List.getD_cons_zero, toNat_decide_eq] at hm
    simp only [toksP, ifProgram_run, isNatProgram_run, caseP_run, caseOf, RTree.code, List.getD_cons_succ, List.getD_cons_zero]
    simp [normCrossF, RTree.crossOn, RTree.code, ← hm]
  · simp [toksP, caseOf, normCrossF, RTree.crossOn, RTree.code]
  · simp [toksP, caseOf, normCrossF, RTree.crossOn, RTree.code]

/-- The tree after the rule. -/
def treeOutP : Program CrossIn RTree crossInBits rtreeBits :=
  rtreeP toksP (fun j => (normCrossF j.1 j.2.1 j.2.2).1.1.1) toksP_run

theorem treeOutP_run_eq (j : CrossIn) : treeOutP.run j = (normCrossF j.1 j.2.1 j.2.2).1.1.1 := rfl

/-- What the tree after the rule contributes to an equality tensor above. -/
def splP : Program CrossIn (List RTree) crossInBits (listBitEncoding rtreeBits) :=
  ifProgram (isNatProgram caseP 0) (constant _ (listBitEncoding rtreeBits) []) (singleProgram treeOutP)

theorem splP_run (j : CrossIn) : splP.run j = (normCrossF j.1 j.2.1 j.2.2).1.1.2 := by
  obtain ⟨⟨key, p, inv⟩, ⟨⟨t, spl⟩, steps⟩, ws, kf⟩ := j
  have ht := treeOutP_run_eq ((key, p, inv), ((t, spl), steps), ws, kf)
  simp only [splP, ifProgram_run, isNatProgram_run, caseP_run, singleProgram_run, constant_run, ht]
  rcases t with ⟨_ | ⟨c, cs⟩⟩ | ⟨k₂, p₂, inv₂, c₂⟩ | ⟨kr, k, z, d⟩ | c <;>
    simp [caseOf, normCrossF, RTree.crossOn, RTree.code, RForest.code, RForest.length, RTree.spliceOne,
      RForest.trees]

/-- The step removing the crossing. -/
def stubP : Program CrossIn NormStep crossInBits normStepBits :=
  normStepP ((natProgram 0).fanout (natsP [keyP, pP, bitNatP cInvP])) (fun j => .stub j.1.1 j.1.2.1 j.1.2.2) fun _ => by
    simp [NormStep.fields]

/-- The step merging the two crossings. -/
def mergeStepP : Program CrossIn NormStep crossInBits normStepBits :=
  normStepP ((natProgram 1).fanout (natsP [kfP, keyP, cTokP 1, lenP pP, lenP (cTokP 2), mIdxP]))
    (fun j => .merge j.2.2.2 j.1.1 (j.2.1.1.1.code.getD 1 9) ((wordLens j.2.2.1).getD j.1.2.1 0)
      ((wordLens j.2.2.1).getD (j.2.1.1.1.code.getD 2 9) 0) (mIdxP.run j)) fun _ => by
    simp [NormStep.fields]

/-- The step absorbing the crossing into the readout leaf. -/
def absorbStepP : Program CrossIn NormStep crossInBits normStepBits :=
  normStepP ((natProgram 2).fanout (natsP [kfP, keyP, cTokP 1, lenP pP, lenP (cTokP 3), addP (lengthProgram cWsP) (natProgram 2)]))
    (fun j => .absorb j.2.2.2 j.1.1 (j.2.1.1.1.code.getD 1 9) ((wordLens j.2.2.1).getD j.1.2.1 0)
      ((wordLens j.2.2.1).getD (j.2.1.1.1.code.getD 3 9) 0) (j.2.2.1.length + 2)) fun _ => by
    simp [NormStep.fields]

@[simp] theorem stubP_run (j : CrossIn) : stubP.run j = .stub j.1.1 j.1.2.1 j.1.2.2 := rfl

/-- The steps after the rule. -/
def stepsOutP : Program CrossIn (List NormStep) crossInBits (listBitEncoding normStepBits) :=
  appP stepsP (ifProgram (isNatProgram caseP 0) (singleProgram stubP) (ifProgram (isNatProgram caseP 1) (singleProgram mergeStepP)
    (ifProgram (isNatProgram caseP 2) (singleProgram absorbStepP) (constant _ (listBitEncoding normStepBits) []))))

/-- The nodes written when the crossing is absorbed (`absorbNodes`). -/
def absorbNodesP : Program CrossIn WordProgram crossInBits programBits :=
  ifProgram cInvP (consP (dualNodeP pP) (consP (catNodeQ pP (cTokP 3)) (singleProgram (catNodeQ (addP (lengthProgram cWsP) (natProgram 1))
      (lengthProgram cWsP)))))
    (consP (dualNodeP pP) (consP (catNodeQ (lengthProgram cWsP) (cTokP 3)) (singleProgram (catNodeQ (addP (lengthProgram cWsP) (natProgram 1))
      pP))))

/-- The threaded state after the rule. -/
def stateOutP : Program CrossIn NormS crossInBits normSBits :=
  ifProgram (isNatProgram caseP 1) (mWsP.fanout (addP kfP (natProgram 1)))
    (ifProgram (isNatProgram caseP 2) ((appP cWsP absorbNodesP).fanout (addP kfP (natProgram 1))) cStP)

theorem stepsOutP_run (j : CrossIn) : stepsOutP.run j = (normCrossF j.1 j.2.1 j.2.2).1.2 := by
  obtain ⟨⟨key, p, inv⟩, ⟨⟨t, spl⟩, steps⟩, ws, kf⟩ := j
  have hm := merge_run ((key, p, inv), ((t, spl), steps), ws, kf)
  simp only at hm
  rcases t with ⟨_ | ⟨c, cs⟩⟩ | ⟨k₂, p₂, inv₂, c₂⟩ | ⟨kr, k, z, d⟩ | c
  · simp [stepsOutP, caseOf, normCrossF, RTree.crossOn, RTree.code, RForest.code, RForest.length]
  · simp [stepsOutP, caseOf, normCrossF, RTree.crossOn, RTree.code, RForest.code, RForest.length]
  · simp only [RTree.code, List.getD_cons_succ, List.getD_cons_zero, toNat_decide_eq] at hm
    simp [stepsOutP, caseOf, normCrossF, RTree.crossOn, RTree.code, mergeStepP, crossWord_length, ← hm]
  · simp [stepsOutP, caseOf, normCrossF, RTree.crossOn, RTree.code, absorbStepP, crossWord_length, word_length]
  · simp [stepsOutP, caseOf, normCrossF, RTree.crossOn, RTree.code]

theorem stateOutP_run (j : CrossIn) : stateOutP.run j = (normCrossF j.1 j.2.1 j.2.2).2 := by
  obtain ⟨⟨key, p, inv⟩, ⟨⟨t, spl⟩, steps⟩, ws, kf⟩ := j
  have hm := merge_run ((key, p, inv), ((t, spl), steps), ws, kf)
  simp only at hm
  rcases t with ⟨_ | ⟨c, cs⟩⟩ | ⟨k₂, p₂, inv₂, c₂⟩ | ⟨kr, k, z, d⟩ | c
  · simp [stateOutP, caseOf, normCrossF, RTree.crossOn, RTree.code, RForest.code, RForest.length]
  · simp [stateOutP, caseOf, normCrossF, RTree.crossOn, RTree.code, RForest.code, RForest.length]
  · simp only [RTree.code, List.getD_cons_succ, List.getD_cons_zero, toNat_decide_eq] at hm
    simp [stateOutP, caseOf, normCrossF, RTree.crossOn, RTree.code, ← hm]
  · simp [stateOutP, caseOf, normCrossF, RTree.crossOn, RTree.code, absorbNodesP, absorbNodes]
  · simp [stateOutP, caseOf, normCrossF, RTree.crossOn, RTree.code]

end NormCross

open NormCross in
/-- **The machine of the rule at a crossing of the normal form.** -/
def normCrossP : Program CrossIn (NormV × NormS) crossInBits (prodBitEncoding normVBits normSBits) :=
  ((treeOutP.fanout splP).fanout stepsOutP).fanout stateOutP

theorem normCrossP_run (f : ℕ × ℕ × Bool) (v : NormV) (s : NormS) : normCrossP.run (f, v, s) = normCrossF f v s := by
  have h1 := NormCross.treeOutP_run_eq (f, v, s)
  have h2 := NormCross.splP_run (f, v, s)
  have h3 := NormCross.stepsOutP_run (f, v, s)
  have h4 := NormCross.stateOutP_run (f, v, s)
  simp only [normCrossP, Program.fanout_run, h1, h2, h3, h4]

end SymPlGH.Paper.Section14Record


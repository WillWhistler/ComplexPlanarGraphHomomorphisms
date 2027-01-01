module

public import SymPlGH.Paper.Section14RecordProgramFormsFacesT
public import SymPlGH.Paper.Section14RecordProgramEntranceFaces

/-!
# The faces of `D₀` with their forms, by machines (proof of Lemma 14.21)

Machines write the closed form of the faces with their forms from the tables (`tFormsExprsP`, `tFormsFacesP`,
`tFormsFormsP`): for the `i`-th first dart, the content of its face at the address after the contents of the faces
before it, the first with two nodes for each fixed scalar of the entrance.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Decision.Even.Open
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run natProgram natProgram_run lengthProgram lengthProgram_run takeP takeP_run
  flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run natMulProgram natMulProgram_run flattenProgram flattenProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run appP appP_run singleProgram singleProgram_run
  addP addP_run subP subP_run)

section Machine

variable {C : EntranceCodes} {w : Bool → List ℕ → ℕ → ℕ} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {B : EntranceBoxData}
  (M : EntranceFormMachines C w K ops B) (banks : Program BoardIn (List ℕ) boardInBits LNB)
  (base₀ : Program BoardIn ℕ boardInBits NB)

/-- The content of the face at a position without the scalars, written from an address. -/
def faceAtFormsP (at_ : Program (ℕ × BoardIn) ℕ siteInBits NB) :
    Program (ℕ × BoardIn) (List ENode × BVForm) siteInBits PFTree.outFBits :=
  (faceFormsEmitP M banks base₀).comp ((startAtP.fanout posB).fanout at_)

/-- The number of nodes of the content of the face at a position, without the scalars. -/
def faceSizeFP : Program (ℕ × BoardIn) ℕ siteInBits NB :=
  lengthProgram ((projectFirst (listBitEncoding enodeBits) bvformBits).comp (faceAtFormsP M banks base₀ (natProgram 0)))

/-- The fixed scalars of the entrance. -/
def sclP : Program (ℕ × BoardIn) (List ℕ) siteInBits LNB := (tScalarsP M.toEntranceMachines).comp posB

/-- The number of nodes of the content of the face at a position. -/
def contentSizeFP : Program (ℕ × BoardIn) ℕ siteInBits NB :=
  addP (faceSizeFP M banks base₀)
    (ifProgram (isNatProgram posI 0) (natMulProgram (natProgram 2) (lengthProgram (sclP M))) (natProgram 0))

/-- The address of the content of the face at a position. -/
def faceBaseFP : Program (ℕ × BoardIn) ℕ siteInBits NB :=
  sumP (mapWithProgram (takeP posI (indicesP (startsP.comp posB)))
    ((contentSizeFP M banks base₀).comp ((projectFirst NB siteInBits).fanout (posB.comp (projectSecond NB siteInBits)))))

/-- The content of the face at a position, without the scalars, at its address. -/
def faceAtBaseP : Program (ℕ × BoardIn) (List ENode × BVForm) siteInBits PFTree.outFBits :=
  faceAtFormsP M banks base₀ (faceBaseFP M banks base₀)

/-- **The nodes of the content of the face at a position.** -/
def faceNodesFP : Program (ℕ × BoardIn) (List ENode) siteInBits (listBitEncoding enodeBits) :=
  let eE := prodBitEncoding (prodBitEncoding NB NB) siteInBits
  let k : Program _ ℕ eE NB := (projectFirst NB NB).comp (projectFirst _ siteInBits)
  let c : Program _ ℕ eE NB := (projectSecond NB NB).comp (projectFirst _ siteInBits)
  let top : Program _ ℕ eE NB := addP (addP ((faceBaseFP M banks base₀).comp (projectSecond _ siteInBits))
    ((faceSizeFP M banks base₀).comp (projectSecond _ siteInBits))) (natMulProgram (natProgram 2) k)
  appP ((projectFirst _ bvformBits).comp (faceAtBaseP M banks base₀))
    (ifProgram (isNatProgram posI 0)
      (flattenProgram (mapWithProgram (enumProgram (sclP M)) (twoNodesP (scalarP c (subP top (natProgram 2))) (scalarP c (subP top (natProgram 1))))))
      (constant _ _ []))
where
  /-- Two nodes. -/
  twoNodesP {J : Type} {eJ : BitEncoding J} (a b : Program J ENode eJ enodeBits) :
      Program J (List ENode) eJ (listBitEncoding enodeBits) :=
    SymPlGH.Evaluation.Odd.Record.EvenProg.consP a (singleProgram b)

/-- **The form of the content of the face at a position.** -/
def faceFormFP : Program (ℕ × BoardIn) BVForm siteInBits bvformBits :=
  let f := (projectSecond (listBitEncoding enodeBits) bvformBits).comp (faceAtBaseP M banks base₀)
  let top := addP (faceBaseFP M banks base₀) (contentSizeFP M banks base₀)
  bvformP (subP top (natProgram 1)) (fRightP f) (fLeftP f) (subP top (natProgram 2))

/-- **The face at a position**: its walk, its reading and the node of its content. -/
def faceEntryFP : Program (ℕ × BoardIn) (List ℕ × List (List RItem) × ℕ) siteInBits faceBits :=
  let walk : Program (ℕ × BoardIn) (List ℕ) siteInBits LNB := walkP.comp (startAtP.fanout posB)
  walk.fanout ((mapWithProgram walk (itemsP.comp ((projectFirst NB siteInBits).fanout
    (posB.comp (projectSecond NB siteInBits))))).fanout (fNodeP (faceFormFP M banks base₀)))

/-- The expressions of the faces with their forms. -/
def tFormsExprsP : Program BoardIn (List ENode) boardInBits (listBitEncoding enodeBits) :=
  flatMapWithProgram (indicesP startsP) (faceNodesFP M banks base₀)

/-- The faces of the record with forms. -/
def tFormsFacesP : Program BoardIn (List (List ℕ × List (List RItem) × ℕ)) boardInBits (listBitEncoding faceBits) :=
  mapWithProgram (indicesP startsP) (faceEntryFP M banks base₀)

/-- The forms of the faces. -/
def tFormsFormsP : Program BoardIn (List BVForm) boardInBits (listBitEncoding bvformBits) :=
  mapWithProgram (indicesP startsP) (faceFormFP M banks base₀)

end Machine

section Run

variable {C : EntranceCodes} {w : Bool → List ℕ → ℕ → ℕ} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {B : EntranceBoxData}
  (M : EntranceFormMachines C w K ops B) (banks : Program BoardIn (List ℕ) boardInBits LNB)
  (base₀ : Program BoardIn ℕ boardInBits NB) (wd : ℕ → Word) (b : BoardIn)

/-- The words at the rotations of the pairs of every face are the words `wd` of their nodes. -/
def FacesWordsAt : Prop :=
  ∀ i < (tStarts b).length, ∀ p ∈ facePairsP.run ((tStarts b).getD i 0, b), (pairPFT M).WordsAt wd (p, b)

variable {M wd b}
variable (hW : FacesWordsAt M wd b)
include hW

theorem faceAtFormsP_run (at_ : Program (ℕ × BoardIn) ℕ siteInBits NB) (i : ℕ) (hi : i < (tStarts b).length) :
    (faceAtFormsP M banks base₀ at_).run (i, b) =
      (tFaceF C B w b ((tStarts b).getD i 0)).emit ops (banks.run b) (base₀.run b) wd (at_.run (i, b)) := by
  have h := faceFormsEmitP_run M banks base₀ wd ((tStarts b).getD i 0) b (at_.run (i, b)) (hW i hi)
  have e : (faceAtFormsP M banks base₀ at_).run (i, b) =
      (faceFormsEmitP M banks base₀).run (((tStarts b).getD i 0, b), at_.run (i, b)) := by
    simp only [faceAtFormsP, Program.comp_run, Program.fanout_run, startAtP_run, projectSecond_run]
  rw [e, h]

theorem faceSizeFP_run (i : ℕ) (hi : i < (tStarts b).length) :
    (faceSizeFP M banks base₀).run (i, b) = (tFaceF C B w b ((tStarts b).getD i 0)).size := by
  have h := faceAtFormsP_run banks base₀ hW (natProgram 0) i hi
  have e : (faceSizeFP M banks base₀).run (i, b) = ((faceAtFormsP M banks base₀ (natProgram 0)).run (i, b)).1.length := rfl
  rw [e, h, FTree.length_emit]

theorem contentSizeFP_run (i : ℕ) (hi : i < (tStarts b).length) :
    (contentSizeFP M banks base₀).run (i, b) = (tFaceContentF C B w b i ((tStarts b).getD i 0)).size := by
  simp only [contentSizeFP, addP_run, faceSizeFP_run banks base₀ hW i hi, ifProgram_run, isNatProgram_run, natMulProgram_run,
    natProgram_run, lengthProgram_run, sclP, Program.comp_run, Function.comp_apply, tScalarsP_run, projectFirst_run,
    projectSecond_run, tFaceContentF]
  by_cases h : i = 0 <;> simp [h, scalarsF_size]

theorem faceBaseFP_run (i : ℕ) (hi : i < (tStarts b).length) :
    (faceBaseFP M banks base₀).run (i, b) = facesBase (tFaceContentF C B w b) (tStarts b) i := by
  simp only [faceBaseFP, sumP_run, mapWithProgram_run, takeP_run, indicesP_run, Program.comp_run, Function.comp_apply,
    startsP_run, projectSecond_run, projectFirst_run, Program.fanout_run, List.take_range, facesBase]
  rw [Nat.min_eq_left hi.le]
  congr 1
  exact List.map_congr_left fun j hj => contentSizeFP_run banks base₀ hW j (by
    rw [List.mem_range] at hj; omega)

theorem faceNodesFP_run (i : ℕ) (hi : i < (tStarts b).length) :
    (faceNodesFP M banks base₀).run (i, b) = ((tFaceContentF C B w b i ((tStarts b).getD i 0)).emit ops
      (banks.run b) (base₀.run b) wd (facesBase (tFaceContentF C B w b) (tStarts b) i)).1 := by
  have hB := faceBaseFP_run banks base₀ hW i hi
  simp only [faceNodesFP, faceAtBaseP, appP_run, Program.comp_run, Function.comp_apply, projectFirst_run,
    faceAtFormsP_run banks base₀ hW _ i hi, hB, ifProgram_run, isNatProgram_run, flattenProgram_run, mapWithProgram_run, enumProgram_run, sclP,
    tScalarsP_run, projectSecond_run, faceNodesFP.twoNodesP, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run,
    singleProgram_run, scalarP_run, subP_run, addP_run, natMulProgram_run, natProgram_run, faceSizeFP_run banks base₀ hW i hi,
    constant_run, tFaceContentF]
  by_cases h : i = 0
  · subst h
    simp only [decide_true, if_true, scalarsF_emit]
    congr 1
    apply congrArg List.flatten
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp
  · simp [h]

theorem faceFormFP_run (i : ℕ) (hi : i < (tStarts b).length) :
    (faceFormFP M banks base₀).run (i, b) = ((tFaceContentF C B w b i ((tStarts b).getD i 0)).emit ops
      (banks.run b) (base₀.run b) wd (facesBase (tFaceContentF C B w b) (tStarts b) i)).2 := by
  have hB := faceBaseFP_run banks base₀ hW i hi
  rw [FTree.emit_form, ← contentSizeFP_run banks base₀ hW i hi]
  simp only [faceFormFP, faceAtBaseP, bvformP_run, subP_run, addP_run, hB, fRightP_run, fLeftP_run,
    Program.comp_run, Function.comp_apply, projectSecond_run, faceAtFormsP_run banks base₀ hW _ i hi,
    FTree.emit_form, tFaceContentF]
  by_cases h : i = 0 <;> simp [h, scalarsF_wires]

theorem tFormsExprsP_run : (tFormsExprsP M banks base₀).run b =
    (tFacesCF ops (banks.run b) (base₀.run b) wd b (tFaceContentF C B w b) 0 (tStarts b)).1 := by
  simp only [tFormsExprsP, flatMapWithProgram_run, indicesP_run, startsP_run, tFacesCF, Nat.zero_add, List.flatMap_def]
  congr 1
  exact List.map_congr_left fun i hi => faceNodesFP_run banks base₀ hW i (List.mem_range.1 hi)

theorem tFormsFacesP_run : (tFormsFacesP M banks base₀).run b =
    (tFacesCF ops (banks.run b) (base₀.run b) wd b (tFaceContentF C B w b) 0 (tStarts b)).2.1 := by
  simp only [tFormsFacesP, mapWithProgram_run, indicesP_run, startsP_run, tFacesCF, Nat.zero_add]
  refine List.map_congr_left fun i hi => ?_
  simp only [faceEntryFP, Program.fanout_run, Program.comp_run, Function.comp_apply, walkP_run, startAtP_run,
    projectSecond_run, mapWithProgram_run, itemsP_run, projectFirst_run, fNodeP_run,
    faceFormFP_run banks base₀ hW i (List.mem_range.1 hi)]

theorem tFormsFormsP_run : (tFormsFormsP M banks base₀).run b =
    (tFacesCF ops (banks.run b) (base₀.run b) wd b (tFaceContentF C B w b) 0 (tStarts b)).2.2 := by
  simp only [tFormsFormsP, mapWithProgram_run, indicesP_run, startsP_run, tFacesCF, Nat.zero_add]
  exact List.map_congr_left fun i hi => faceFormFP_run banks base₀ hW i (List.mem_range.1 hi)

end Run

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14RecordProgramVacSteps
public import SymPlGH.Paper.Section14RecordMoveWBTermVacContentRecord

/-!
# The vacuum step by a machine (proof of Theorem 14.10, `The content`)

`vacFullP` computes `Record.vacFull` on every record of the shape of the run (`vacFullP_run`): the stored form of
the content of the face of `i` (`formOfNodeP`), the trees after the vacuum left the disk (`vacTreesP`), the disk
(`vacDiskStepP`), the split of the face beyond at the place of `β_N` (`vacSplitP`) and the face beyond
(`vacBeyondStepP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run eqP eqP_run takeP takeP_run dropP dropP_run idxOfProgram idxOfProgram_run flattenProgram flattenProgram_run revProgram revProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run singleProgram singleProgram_run
  isNatProgram isNatProgram_run)

section Parts

variable {J : Type} {eJ : BitEncoding J}

/-- **The stored form of a node** (`Record.formOfNode`). -/
def formOfNodeP (r : Program J Record eJ recordData) (c : Program J ℕ eJ NB) :
    Program J (Option BVForm) eJ (optionBitEncoding bvformBits) :=
  ifProgram (isNatProgram (lengthProgram (formsOfNodeP r c)) 0) (constant _ _ none)
    ((optionSome bvformBits).comp (getDP (natProgram 0) (formsOfNodeP r c) ⟨0, none, none, 0⟩))

@[simp] theorem formOfNodeP_run (r : Program J Record eJ recordData) (c : Program J ℕ eJ NB) (j : J) :
    (formOfNodeP r c).run j = (r.run j).formOfNode (c.run j) := by
  rw [formOfNode_eq]
  simp only [formOfNodeP, ifProgram_run, isNatProgram_run, lengthProgram_run, formsOfNodeP_run, constant_run, Program.comp_run,
    optionSome_run, getDP_run, natProgram_run]
  split_ifs <;> simp_all

/-- The reading of a face (`Record.faceReading`). -/
def faceReadingP (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits) :
    Program J (List RItem) eJ (listBitEncoding ritemBits) :=
  flattenProgram (revProgram (faceEntriesP f))

@[simp] theorem faceReadingP_run (f : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits) (j : J) :
    (faceReadingP f).run j = Record.faceReading (f.run j) := by
  simp [faceReadingP, Record.faceReading]

end Parts

section Full

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
variable {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData) (i : Program I ℕ eI NB)
  (L : Program I (ℕ × Bool) eI (prodBitEncoding NB BB))

/-- The reading of the face beyond, after the trees changed. -/
def vsReadP : Program I (List RItem) eI (listBitEncoding ritemBits) :=
  faceReadingP (getDP (faceIdxP r (mgKbP r i)) (facesP (vacTreesP r i L)) ([], [], 0))

/-- The place of the far side of the joined crossing in it. -/
def vsKP : Program I ℕ eI NB :=
  let it := entProgram (eA := ritemBits) (eI := eI)
  idxOfProgram (natProgram 1) (mapWithProgram (vsReadP r i L)
    (ifProgram (SymPlGH.Record.Direct.CompileProg.andP (eqP (itKeyP it) (inProgram (keyBoundP r)))
        (SymPlGH.Record.Direct.CompileProg.andP ((optionIsSome BB).comp (itSideP it))
          ((optionGetD BB false).comp (itSideP it))))
      (natProgram 1) (natProgram 0)))

/-- **The items of the face beyond before and from the place of `β_N`** (`Record.vacSplit`). -/
def vacSplitP : Program I (List RItem × List RItem) eI
    (prodBitEncoding (listBitEncoding ritemBits) (listBitEncoding ritemBits)) :=
  let cr := vtCrossP r i
  let x := (optionGetD chainEntryBits (0, 0, false)).comp cr
  (takeP (vsKP r i L) (vsReadP r i L)).fanout
    (appP (ifProgram ((optionIsSome _).comp cr)
        (singleProgram (ritemP ((projectFirst NB _).comp x) (constant _ _ (some true))
          ((projectFirst NB BB).comp ((projectSecond NB _).comp x)))) (constant _ _ []))
      (dropP (addP (vsKP r i L) (natProgram 1)) (vsReadP r i L)))

theorem side_test (s : Option Bool) : ((s.isSome && s.getD false) = true) ↔ s = some true := by
  cases s with
  | none => simp
  | some b => cases b <;> simp

theorem vacSplitP_run (j : I) (hj : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (vacSplitP r i L).run j = (r.run j).vacSplit (i.run j) (L.run j) := by
  have hrd : (vsReadP r i L).run j = Record.faceReading (((r.run j).vacTrees (i.run j) (L.run j)).faces.getD
      ((r.run j).vacFaceIdx ((r.run j).graph.vacKb (i.run j))) ([], [], 0)) := by
    simp only [vsReadP, faceReadingP_run, getDP_run, faceIdxP_run, mgKbP_run r i j hj, facesP_run,
      vacTreesP_run r i L j hj]
    rfl
  have hk : (vsKP r i L).run j = (Record.faceReading (((r.run j).vacTrees (i.run j) (L.run j)).faces.getD
      ((r.run j).vacFaceIdx ((r.run j).graph.vacKb (i.run j))) ([], [], 0))).findIdx
        (fun it => decide (it.key = (r.run j).vacFreshKey ∧ it.side = some true)) := by
    rw [findIdx_eq_idxOf_ones, ← hrd]
    simp only [vsKP, idxOfProgram_run, natProgram_run, mapWithProgram_run]
    congr 1
    apply List.map_congr_left
    intro it _
    simp only [ifProgram_run, SymPlGH.Record.Direct.CompileProg.andP_run, eqP_run, itKeyP_run, entProgram_run, inProgram_run,
      keyBoundP_run, ← Record.vacFreshKey_eq_keyBound, Program.comp_run, optionIsSome_run, itSideP_run,
      optionGetD_run]
    by_cases h1 : it.key = (r.run j).vacFreshKey <;> rcases hs : it.side with _ | ⟨_ | _⟩ <;> simp [h1, hs]
  have hc := vtCrossP_run r i j hj
  unfold Record.vacSplit
  simp only [vacSplitP, Program.fanout_run, takeP_run, appP_run, ifProgram_run, Program.comp_run, optionIsSome_run,
    dropP_run, addP_run, natProgram_run, hrd, hk, projectFirst_run, projectSecond_run, optionGetD_run, ritemP_run,
    constant_run, singleProgram_run, hc]
  congr 1
  rcases (r.run j).vacCross (i.run j) with _ | ⟨a, b, c⟩ <;> simp

/-- **The vacuum step** (`Record.vacFull`), by a machine. -/
def vacFullP : Program I Record eI recordData :=
  let pw := lengthProgram (programP r)
  let fi := faceIdxP r i
  let fo := formOfNodeP r (faceContentP (getDP fi (facesP r) ([], [], 0)))
  let fm := (optionGetD bvformBits ⟨0, none, none, 0⟩).comp fo
  let N := (optionGetD NB 0).comp (fLeftP fm)
  let Lw := M.wire.comp N
  let r₂ := vacDiskStepP M pw fi fm (vacTreesP r i Lw)
  let fj := faceIdxP r (mgKbP r i)
  let fo₂ := formOfNodeP r (faceContentP (getDP fj (facesP r) ([], [], 0)))
  let fm₂ := (optionGetD bvformBits ⟨0, none, none, 0⟩).comp fo₂
  let sp := vacSplitP r i Lw
  ifProgram ((optionIsSome _).comp fo)
    (ifProgram ((optionIsSome _).comp (fLeftP fm))
      (ifProgram ((optionIsSome _).comp fo₂)
        (vacBeyondStepP M r N pw fj fm₂ ((projectFirst _ (listBitEncoding ritemBits)).comp sp)
          ((projectSecond (listBitEncoding ritemBits) _).comp sp) r₂)
        r₂)
      r)
    r

theorem vacFullP_run (j : I) (hj : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (vacFullP M r i).run j = (r.run j).vacFull ops (i.run j) := by
  have hfo : (formOfNodeP r (faceContentP (getDP (faceIdxP r i) (facesP r) ([], [], 0)))).run j =
      (r.run j).formOfNode ((r.run j).faces.getD ((r.run j).vacFaceIdx (i.run j)) ([], [], 0)).2.2 := by
    simp only [formOfNodeP_run, faceContentP_run, getDP_run, faceIdxP_run, facesP_run]; rfl
  have hfo₂ : (formOfNodeP r (faceContentP (getDP (faceIdxP r (mgKbP r i)) (facesP r) ([], [], 0)))).run j =
      (r.run j).formOfNode ((r.run j).faces.getD ((r.run j).vacFaceIdx ((r.run j).graph.vacKb (i.run j)))
        ([], [], 0)).2.2 := by
    simp only [formOfNodeP_run, faceContentP_run, getDP_run, faceIdxP_run, facesP_run, mgKbP_run r i j hj]; rfl
  have hfi : (faceIdxP r i).run j = (r.run j).vacFaceIdx (i.run j) := by simp only [faceIdxP_run]; rfl
  have hfj : (faceIdxP r (mgKbP r i)).run j = (r.run j).vacFaceIdx ((r.run j).graph.vacKb (i.run j)) := by
    simp only [faceIdxP_run, mgKbP_run r i j hj]; rfl
  unfold Record.vacFull
  simp only [vacFullP, ifProgram_run, Program.comp_run, optionIsSome_run, hfo, hfo₂]
  rcases h1 : (r.run j).formOfNode ((r.run j).faces.getD ((r.run j).vacFaceIdx (i.run j)) ([], [], 0)).2.2 with
    _ | fm
  · simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
  · simp only [Option.isSome_some, ite_true, fLeftP_run, Program.comp_run, optionGetD_run, hfo, h1,
      Option.getD_some]
    rcases h2 : fm.left with _ | N
    · simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    · simp only [Option.isSome_some, ite_true]
      rcases h3 : (r.run j).formOfNode
          ((r.run j).faces.getD ((r.run j).vacFaceIdx ((r.run j).graph.vacKb (i.run j))) ([], [], 0)).2.2 with
        _ | fm₂
      · simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
        rw [vacDiskStepP_run, vacTreesP_run _ _ _ j hj]
        simp only [Program.comp_run, optionGetD_run, hfo, h1, Option.getD_some, fLeftP_run, h2, M.wire_run,
          lengthProgram_run, programP_run, hfi]
      · simp only [Option.isSome_some, ite_true]
        rw [vacBeyondStepP_run, vacDiskStepP_run, vacTreesP_run _ _ _ j hj]
        simp only [Program.comp_run, projectFirst_run, projectSecond_run, vacSplitP_run _ _ _ j hj,
          optionGetD_run, hfo, hfo₂, h1, h3, Option.getD_some, fLeftP_run, h2, M.wire_run, lengthProgram_run,
          programP_run, hfi, hfj]

/-- **The vacuum step with the operations on forms** (`Record.vacRec`), by a machine. -/
theorem vacRecP_run (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : LeafMachines ops scale) (j : I) (hj : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (vacFullP M r i).run j = (r.run j).vacRec ops (i.run j) :=
  vacFullP_run M r i j hj

end Full

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14RecordPlusDecoProgramTokens
public import SymPlGH.Paper.Section14RecordProgramBits
public import SymPlGH.Even.Direct.Core.CoreListOps
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramFold

/-!
# The expansion `D⁺` from the templates of its nodes, as a program (Section 14.10)

The tokens of the expansions of the nodes of a record are written one node after the other: the template of a node
(`PlusCatalogue.nodeTemplate`) with the tokens of the earlier nodes in place of their references (`assemble`). One
step (`assembleStepP`) appends the tokens of one node; the fold over the templates (`assembleFoldP`) is capped by
`C · (s + 1) ^ e` and is the fold wherever every state fits the cap (`assembleFoldP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB ifProgram ifProgram_run optCase optCase_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run boundedFold
  boundedFold_run)

/-! ## Encodings -/

/-- The fields of a segment: a tag, the fixed tokens and the referred node. -/
def Seg.fields : Seg → Bool × List CToken × ℕ
  | .inl t => (false, t, 0)
  | .inr a => (true, [], a)

theorem Seg.fields_injective : Function.Injective Seg.fields := by
  rintro (t | a) (t' | a') h <;> simp_all [Seg.fields]

/-- The encoding of the fields of a segment. -/
abbrev segFieldsBits : BitEncoding (Bool × List CToken × ℕ) := prodBitEncoding BB (prodBitEncoding TB NB)

/-- **A segment**: its fields. -/
def segBits : BitEncoding Seg := injBits segFieldsBits Seg.fields Seg.fields_injective

/-- Optional tokens. -/
abbrev OTB : BitEncoding (Option (List CToken)) := optionBitEncoding TB

/-- The tokens of the nodes so far. -/
abbrev AccB : BitEncoding (List (Option (List CToken))) := listBitEncoding OTB

/-- A template. -/
abbrev TmB : BitEncoding (Option (List Seg)) := optionBitEncoding (listBitEncoding segBits)

/-! ## The tokens of a template -/

/-- The tokens of one segment over the tokens of the nodes so far. -/
def resolveSeg (acc : List (Option (List CToken))) : Seg → Option (List CToken)
  | .inl t => some t
  | .inr a => acc.getD a none

theorem mapM_flatten {α : Type} (f : α → Option (List CToken)) (l : List α) :
    (l.mapM f).map List.flatten =
      if (l.map f).all Option.isSome then some ((l.map f).flatMap fun o => o.getD []) else none := by
  induction l with
  | nil => simp
  | cons x l ih =>
      rw [List.mapM_cons]
      cases hx : f x with
      | none => simp [hx]
      | some t =>
          cases hl : l.mapM f with
          | none =>
              rw [hl] at ih
              simp only [Option.map_none] at ih
              have h : ¬ (l.map f).all Option.isSome = true := by
                intro h
                rw [if_pos h] at ih
                exact absurd ih (by simp)
              simp [hx, hl, h]
          | some ts =>
              rw [hl] at ih
              simp only [Option.map_some] at ih
              by_cases h : (l.map f).all Option.isSome = true
              · rw [if_pos h] at ih
                have := Option.some.inj ih
                simp [hx, hl, h, ← this]
              · rw [if_neg h] at ih
                exact absurd ih (by simp)

theorem assemble_eq (tm : Option (List Seg)) (acc : List (Option (List CToken))) :
    assemble tm (fun j => acc.getD j none) = tm.bind fun segs =>
      if (segs.map (resolveSeg acc)).all Option.isSome then
        some ((segs.map (resolveSeg acc)).flatMap fun o => o.getD [])
      else none := by
  unfold assemble
  congr 1
  funext segs
  rw [← mapM_flatten]
  apply congrArg
  apply congrArg (fun f => List.mapM f segs)
  funext g
  cases g <;> rfl

/-! ## The programs -/

/-- The tokens of one segment, from the segment and the tokens so far. -/
def resolveSegP : Program (Seg × List (Option (List CToken))) (Option (List CToken)) (prodBitEncoding segBits AccB)
    OTB :=
  let fl := (injOutP segFieldsBits Seg.fields Seg.fields_injective).comp (entProgram (eI := AccB) segBits)
  ifProgram ((projectFirst BB _).comp fl)
    (getDP ((projectSecond TB NB).comp ((projectSecond BB _).comp fl)) (projectSecond segBits AccB) none)
    ((optionSome TB).comp ((projectFirst TB NB).comp ((projectSecond BB _).comp fl)))

@[simp] theorem resolveSegP_run (g : Seg) (acc : List (Option (List CToken))) :
    resolveSegP.run (g, acc) = resolveSeg acc g := by
  cases g
  · rfl
  · simp only [resolveSegP, ifProgram_run, getDP_run]
    rfl

/-- **The tokens of a template** over the tokens so far. -/
def assembleP : Program (List (Option (List CToken)) × Option (List Seg)) (Option (List CToken))
    (prodBitEncoding AccB TmB) OTB :=
  let I := prodBitEncoding AccB TmB
  let rs : Program (List Seg × (List (Option (List CToken)) × Option (List Seg))) (List (Option (List CToken)))
      (prodBitEncoding (listBitEncoding segBits) I) (listBitEncoding OTB) :=
    mapWithProgram (entProgram (listBitEncoding segBits))
      (resolveSegP.comp ((entProgram segBits).fanout (inProgram (inProgram (projectFirst AccB TmB)))))
  optCase (projectSecond AccB TmB) []
    (ifProgram (allBoolFramedListProgram.comp ((mapFramedList (optionIsSome TB)).comp rs))
      ((optionSome TB).comp ((flattenFramedList _).comp ((mapFramedList (optionGetD TB [])).comp rs)))
      (constant _ OTB none))
    (constant I OTB none)

theorem foldl_and_true (l : List Bool) : l.foldl (fun a v => a && v) true = l.all id := by
  have key : ∀ (b : Bool) (l : List Bool), l.foldl (fun a v => a && v) b = (b && l.all id) := by
    intro b l
    induction l generalizing b with
    | nil => simp
    | cons x l ih => simp [ih, Bool.and_assoc]
  simp [key]

@[simp] theorem assembleP_run (acc : List (Option (List CToken))) (tm : Option (List Seg)) :
    assembleP.run (acc, tm) = assemble tm (fun j => acc.getD j none) := by
  rw [assemble_eq]
  simp only [assembleP]
  rw [optCase_run]
  cases tm with
  | none => simp
  | some segs =>
      simp only [ifProgram_run, Program.comp_run, allBoolFramedListProgram_run, mapFramedList_run, mapWithProgram_run,
        Program.fanout_run, entProgram_run, inProgram_run, projectFirst_run, projectSecond_run, resolveSegP_run,
        optionIsSome_run, flattenFramedList_run, optionGetD_run, optionSome_run, constant_run, Option.bind_some,
        foldl_and_true, List.map_map]
      simp only [List.all_map, Function.comp_def, id_eq, List.flatMap, optionIsSome_run, optionGetD_run,
        List.map_map]

/-- **One step**: the tokens of the next template appended to the tokens so far. -/
def assembleStepP : Program (List (Option (List CToken)) × Option (List Seg)) (List (Option (List CToken)))
    (prodBitEncoding AccB TmB) AccB :=
  appP (projectFirst AccB TmB) (singleProgram assembleP)

@[simp] theorem assembleStepP_run (acc : List (Option (List CToken))) (tm : Option (List Seg)) :
    assembleStepP.run (acc, tm) = acc ++ [assemble tm (fun j => acc.getD j none)] := by
  simp [assembleStepP, appP_run, singleProgram_run]

/-- The step of the fold on the templates. -/
def assembleStep (acc : List (Option (List CToken))) (tm : Option (List Seg)) : List (Option (List CToken)) :=
  acc ++ [assemble tm (fun j => acc.getD j none)]

/-- **The fold over the templates**, capped by `C · (s + 1) ^ e`. -/
def assembleFoldP (C e : ℕ) : Program (List (Option (List Seg))) (List (Option (List CToken)))
    (listBitEncoding TmB) AccB :=
  (boundedFold AccB TmB assembleStepP [] C e).comp
    ((constant (listBitEncoding TmB) AccB []).fanout (Program.identity _))

/-- **Where every state fits the cap, the capped fold is the fold of the templates.** -/
theorem assembleFoldP_run (C e : ℕ) (tms : List (Option (List Seg)))
    (hbound : ∀ consumed remaining, tms = consumed ++ remaining →
      AccB.size (consumed.foldl assembleStep []) ≤
        C * ((prodBitEncoding AccB (listBitEncoding TmB)).size ([], tms) + 1) ^ e) :
    (assembleFoldP C e).run tms = tms.foldl assembleStep [] := by
  have hrun : assembleStepP.run = fun x => assembleStep x.1 x.2 := by
    funext x
    obtain ⟨a, t⟩ := x
    simp [assembleStep]
  simp only [assembleFoldP, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run]
  rw [boundedFold_run]
  · simp only [hrun]
  · intro consumed remaining h
    have := hbound consumed remaining h
    rw [hrun]
    simpa [SymPlGH.Complexity.TM2ThreadedListFold.stateAfter] using this

/-- The templates of a list of nodes from the address `i` on. -/
def templatesFrom (tmOf : ℕ → ENode → Option (List Seg)) (i : ℕ) (es : List ENode) : List (Option (List Seg)) :=
  (List.range es.length).zipWith (fun k e => tmOf (i + k) e) es

theorem templatesFrom_cons (tmOf : ℕ → ENode → Option (List Seg)) (i : ℕ) (e : ENode) (es : List ENode) :
    templatesFrom tmOf i (e :: es) = tmOf i e :: templatesFrom tmOf (i + 1) es := by
  unfold templatesFrom
  rw [List.length_cons, List.range_succ_eq_map, List.zipWith_cons_cons, List.zipWith_map_left]
  simp [Nat.add_comm, Nat.add_left_comm]

/-- **The tokens of the expansions of all nodes are the fold over their templates.** -/
theorem plusFromT_eq_foldl (tmOf : ℕ → ENode → Option (List Seg)) : ∀ (i : ℕ) (acc : List (Option (List CToken)))
    (es : List ENode), plusFromT tmOf i acc es = (templatesFrom tmOf i es).foldl assembleStep acc
  | _, _, [] => rfl
  | i, acc, e :: es => by
      rw [plusFromT, templatesFrom_cons, List.foldl_cons, plusFromT_eq_foldl tmOf (i + 1)]
      rfl

end SymPlGH.Paper.Section14Record

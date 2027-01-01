module

public import SymPlGH.Paper.Section14PlusDiscFamilyCtx
public import SymPlGH.Paper.Section14RecordPlusDecoProgramBelow

/-!
# The symbolic parts of all nodes, as a capped fold (Lemma 14.36)

The tokens of the symbolic parts of the nodes are written one node after the other; a node not marked (not below
the node of the content) gets no part. One step (`discFoldStepP`) appends the tokens of one node, printed by the
program of a node; the fold (`discFoldP`) is capped by `C · (s + 1) ^ e` and prints the tokens of the symbolic fold
(`sFoldM`) wherever every state fits the cap (`discFoldP_run`).

The size of the parts of a node is measured by the number of their tokens (`partsCount`), the size of their local
tensor in the port (`partsPort`) and their largest token (`partsPay`), the lengths of the fronts forgotten; each is at
most an own part and the measures of the parts of the nodes it refers to (`StepCountSpec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run boundedFold
  boundedFold_run)

variable {P : PlusData} (Cat : PlusCatalogue P)

/-! ## The measure of the parts -/

/-- A token with the length of the front forgotten. -/
def zeroLen (t : DTok P) : DTok P := (t.1, t.2.1, t.2.2.1, t.2.2.2.1, 0)

/-- The size of optional tokens, the lengths of the fronts forgotten. -/
def tokSize0 (t : Option (List (DTok P))) : ℕ := (optionBitEncoding (dtoksBits P)).size (t.map (List.map zeroLen))

/-- **The measure of symbolic parts**: the largest of the sizes of the disc, of the construction and of three times
the local tensor in the port, the lengths of the fronts forgotten. -/
def partsMeasure (ws : WordProgram) (s : SNodeParts P) : ℕ :=
  max (tokSize0 (s.disc.map (Disc.stoks Cat ws)))
    (max (tokSize0 (s.body.map (Body.stoks Cat ws))) (3 * tokSize0 (s.port.map (Term.stoks (P := P)))))

/-- The symbolic step of the nodes, read with a program, legs, items and gaps. -/
abbrev SStep (P : PlusData) : Type :=
  WordProgram → (ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) → (ℕ → Option (List Item × List Item)) →
    List ℕ → (ℕ → SNodeParts P) → ℕ → ENode → SNodeParts P

/-- The number of optional tokens. -/
def tokCount (t : Option (List (DTok P))) : ℕ := (t.map List.length).getD 0

/-- The largest size of a token of optional tokens, the length of the front forgotten. -/
def payMax (t : Option (List (DTok P))) : ℕ := ((t.getD []).map fun x => (dtokBits P).size (zeroLen x)).foldr max 0

/-- The total size of the tokens of optional tokens, the lengths of the fronts forgotten. -/
def paySum (t : Option (List (DTok P))) : ℕ := ((t.getD []).map fun x => (dtokBits P).size (zeroLen x)).sum

/-- **The number of tokens of symbolic parts**: the largest of those of the disc, the construction and the local
tensor in the port. -/
def partsCount (ws : WordProgram) (s : SNodeParts P) : ℕ :=
  max (tokCount (s.disc.map (Disc.stoks Cat ws)))
    (max (tokCount (s.body.map (Body.stoks Cat ws))) (tokCount (s.port.map (Term.stoks (P := P)))))

/-- **The largest token of symbolic parts.** -/
def partsPay (ws : WordProgram) (s : SNodeParts P) : ℕ :=
  max (payMax (s.disc.map (Disc.stoks Cat ws)))
    (max (payMax (s.body.map (Body.stoks Cat ws))) (payMax (s.port.map (Term.stoks (P := P)))))

/-- **The size of the local tensor in the port of symbolic parts.** -/
def partsPort (s : SNodeParts P) : ℕ := paySum (s.port.map (Term.stoks (P := P)))

/-- **The size specification of a symbolic step**: at every sound context, the number of tokens of the parts of a
node is at most its own part `own` and the numbers of tokens of the parts of the nodes it refers to; so is the size of
its local tensor in its port; and its largest token is at most its own part and the largest tokens and the sizes of the
local tensors in the ports of the parts of the nodes it refers to. -/
def StepCountSpec (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (sstep : SStep P)
    (own : SDiscCtx → ℕ → ENode → ℕ) (e : ENode) : Prop :=
  ∀ (c : SDiscCtx) (senv : ℕ → SNodeParts P) (i : ℕ), c.Sound Cat →
    partsCount Cat c.1.program (sstep c.1.program (legOf c.1) c.legs c.2.2.1 senv i e) ≤
        own c i e + (e.refs.map fun a => partsCount Cat c.1.program (senv a)).sum ∧
      partsPort (sstep c.1.program (legOf c.1) c.legs c.2.2.1 senv i e) ≤
        own c i e + (e.refs.map fun a => partsPort (senv a)).sum ∧
      partsPay Cat c.1.program (sstep c.1.program (legOf c.1) c.legs c.2.2.1 senv i e) ≤
        own c i e + (e.refs.map fun a => partsPay Cat c.1.program (senv a) + partsPort (senv a)).sum

/-! ## The fold -/

/-- **An entry of the fold**: whether the node is marked, the node with its address, the context. -/
abbrev SElem : Type := (Bool × (ℕ × ENode)) × SDiscCtx

/-- The encoding of the entries. -/
abbrev selemBits : BitEncoding SElem := prodBitEncoding (prodBitEncoding BB (prodBitEncoding NB enodeBits)) sctxBits

/-- The states: the tokens of the parts of the nodes so far. -/
abbrev LTB (P : PlusData) : BitEncoding (List (TokParts P)) := listBitEncoding (tokPartsBits P)

/-- No part, as tokens. -/
def tokNone : TokParts P := (none, none, none)

variable (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (sstep : SStep P)

/-- **The symbolic parts of all nodes, the unmarked nodes without parts.** -/
def sFoldM (c : SDiscCtx) (xs : List (Bool × (ℕ × ENode))) : List (SNodeParts P) :=
  snocFold (fun acc x => if x.1 then sstep c.1.program (legOf c.1) c.legs c.2.2.1 (fun j => acc.getD j sNone) x.2.1 x.2.2
    else sNone) [] xs

variable (stepP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P))

/-- The input of the program of a node, from a state and an entry. -/
def foldInP : Program (List (TokParts P) × SElem) (SIn P) (prodBitEncoding (LTB P) selemBits) (sinBits P) :=
  let ent : Program (List (TokParts P) × SElem) SElem (prodBitEncoding (LTB P) selemBits) selemBits :=
    projectSecond _ _
  ((((projectSecond BB _).comp ((projectFirst _ sctxBits).comp ent)).fanout (projectFirst _ _)).fanout
    ((projectSecond _ sctxBits).comp ent))

/-- **One step of the fold**: the tokens of the parts of the next node appended, none for an unmarked node. -/
def discFoldStepP : Program (List (TokParts P) × SElem) (List (TokParts P)) (prodBitEncoding (LTB P) selemBits)
    (LTB P) :=
  appP (projectFirst _ _) (singleProgram (ifProgram
    ((projectFirst BB _).comp ((projectFirst _ sctxBits).comp (projectSecond _ _)))
    (stepP.comp (foldInP (P := P))) (constant _ (tokPartsBits P) tokNone)))

/-- **The fold over the nodes**, capped by `C · (s + 1) ^ e`. -/
def discFoldP (C e : ℕ) : Program (List SElem) (List (TokParts P)) (listBitEncoding selemBits) (LTB P) :=
  (boundedFold (LTB P) selemBits (discFoldStepP stepP) [] C e).comp
    ((constant (listBitEncoding selemBits) (LTB P) []).fanout (Program.identity _))

variable {Cat legOf sstep stepP}

theorem discFoldStepP_run (hspec : ∀ e, StepProgSpec Cat legOf sstep stepP e) (c : SDiscCtx) (hc : c.Sound Cat)
    (sl : List (SNodeParts P)) (x : Bool × (ℕ × ENode)) :
    (discFoldStepP stepP).run (sl.map (SNodeParts.toks Cat c.1.program), (x, c)) =
      (sl ++ [if x.1 then sstep c.1.program (legOf c.1) c.legs c.2.2.1 (fun j => sl.getD j sNone) x.2.1 x.2.2
        else sNone]).map (SNodeParts.toks Cat c.1.program) := by
  simp only [discFoldStepP, appP_run, singleProgram_run, ifProgram_run, Program.comp_run, projectFirst_run,
    projectSecond_run, constant_run, List.map_append, List.map_cons, List.map_nil]
  congr 2
  obtain ⟨b, i, e⟩ := x
  cases b
  · rfl
  · simp only [foldInP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, if_true]
    exact hspec e c sl i hc

theorem foldl_discFoldStepP (hspec : ∀ e, StepProgSpec Cat legOf sstep stepP e) (c : SDiscCtx) (hc : c.Sound Cat) :
    ∀ (xs : List (Bool × (ℕ × ENode))) (sl : List (SNodeParts P)),
      (xs.map fun x => (x, c)).foldl (fun s y => (discFoldStepP stepP).run (s, y))
          (sl.map (SNodeParts.toks Cat c.1.program)) =
        (snocFold (fun acc x => if x.1 then sstep c.1.program (legOf c.1) c.legs c.2.2.1 (fun j => acc.getD j sNone)
          x.2.1 x.2.2 else sNone) sl xs).map (SNodeParts.toks Cat c.1.program)
  | [], _ => rfl
  | x :: xs, sl => by
      rw [List.map_cons, List.foldl_cons, discFoldStepP_run hspec c hc, snocFold_cons]
      exact foldl_discFoldStepP hspec c hc xs _

/-- **Where every state fits the cap, the capped fold prints the tokens of the symbolic parts of all nodes.** -/
theorem discFoldP_run (hspec : ∀ e, StepProgSpec Cat legOf sstep stepP e) (C e : ℕ) (c : SDiscCtx) (hc : c.Sound Cat)
    (xs : List (Bool × (ℕ × ENode)))
    (hbound : ∀ k ≤ xs.length, (LTB P).size ((sFoldM legOf sstep c (xs.take k)).map (SNodeParts.toks Cat c.1.program)) ≤
      C * ((prodBitEncoding (LTB P) (listBitEncoding selemBits)).size ([], xs.map fun x => (x, c)) + 1) ^ e) :
    (discFoldP stepP C e).run (xs.map fun x => (x, c)) =
      (sFoldM legOf sstep c xs).map (SNodeParts.toks Cat c.1.program) := by
  simp only [discFoldP, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run]
  rw [boundedFold_run]
  · exact foldl_discFoldStepP hspec c hc xs []
  · intro consumed remaining h
    have hk : consumed = (xs.take consumed.length).map fun x => (x, c) := by
      have h2 := congrArg (List.take consumed.length) h
      rw [List.take_left, ← List.map_take] at h2
      exact h2.symm
    have hle : consumed.length ≤ xs.length := by
      have := congrArg List.length h; simp at this; omega
    rw [SymPlGH.Complexity.TM2ThreadedListFold.stateAfter, hk]
    have := foldl_discFoldStepP hspec c hc (xs.take consumed.length) []
    simp only [List.map_nil] at this
    rw [this]
    exact hbound _ hle

/-! ## The fold where the program of a node is right at good nodes only -/

/-- **The specification of the program of a node at the good nodes** `Good`. -/
def StepProgSpecOn (Cat : PlusCatalogue P) (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (sstep : SStep P)
    (Good : SDiscCtx → ℕ → ENode → Prop) (stepP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P))
    (e : ENode) : Prop :=
  ∀ (c : SDiscCtx) (sl : List (SNodeParts P)) (i : ℕ), c.Sound Cat → Good c i e →
    stepP.run (((i, e), sl.map (SNodeParts.toks Cat c.1.program)), c) =
      (sstep c.1.program (legOf c.1) c.legs c.2.2.1 (fun j => sl.getD j sNone) i e).toks Cat c.1.program

theorem stepProgSpecOn_of (Good : SDiscCtx → ℕ → ENode → Prop) {e : ENode}
    (h : StepProgSpec Cat legOf sstep stepP e) : StepProgSpecOn Cat legOf sstep Good stepP e :=
  fun c sl i hc _ => h c sl i hc

theorem foldl_discFoldStepP_on (Good : SDiscCtx → ℕ → ENode → Prop)
    (hspec : ∀ e, StepProgSpecOn Cat legOf sstep Good stepP e) (c : SDiscCtx) (hc : c.Sound Cat) :
    ∀ (xs : List (Bool × (ℕ × ENode))) (sl : List (SNodeParts P)), (∀ x ∈ xs, x.1 = true → Good c x.2.1 x.2.2) →
      (xs.map fun x => (x, c)).foldl (fun s y => (discFoldStepP stepP).run (s, y))
          (sl.map (SNodeParts.toks Cat c.1.program)) =
        (snocFold (fun acc x => if x.1 then sstep c.1.program (legOf c.1) c.legs c.2.2.1 (fun j => acc.getD j sNone)
          x.2.1 x.2.2 else sNone) sl xs).map (SNodeParts.toks Cat c.1.program)
  | [], _, _ => rfl
  | x :: xs, sl, hg => by
      rw [List.map_cons, List.foldl_cons, snocFold_cons]
      have hstep : (discFoldStepP stepP).run (sl.map (SNodeParts.toks Cat c.1.program), (x, c)) =
          (sl ++ [if x.1 then sstep c.1.program (legOf c.1) c.legs c.2.2.1 (fun j => sl.getD j sNone) x.2.1 x.2.2
            else sNone]).map (SNodeParts.toks Cat c.1.program) := by
        simp only [discFoldStepP, Evaluation.Odd.Record.EvenProg.appP_run, singleProgram_run, ifProgram_run,
          Program.comp_run, projectFirst_run, projectSecond_run, constant_run, List.map_append, List.map_cons,
          List.map_nil]
        congr 2
        obtain ⟨b, i, e⟩ := x
        cases b
        · rfl
        · simp only [foldInP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, if_true]
          exact hspec e c sl i hc (hg _ List.mem_cons_self rfl)
      rw [hstep]
      exact foldl_discFoldStepP_on Good hspec c hc xs _ (fun y hy => hg y (List.mem_cons_of_mem _ hy))

/-- **Where every state fits the cap and every marked node is good, the capped fold prints the tokens of the symbolic
parts of all nodes.** -/
theorem discFoldP_run_on (Good : SDiscCtx → ℕ → ENode → Prop)
    (hspec : ∀ e, StepProgSpecOn Cat legOf sstep Good stepP e) (C e : ℕ) (c : SDiscCtx) (hc : c.Sound Cat)
    (xs : List (Bool × (ℕ × ENode))) (hg : ∀ x ∈ xs, x.1 = true → Good c x.2.1 x.2.2)
    (hbound : ∀ k ≤ xs.length, (LTB P).size ((sFoldM legOf sstep c (xs.take k)).map (SNodeParts.toks Cat c.1.program)) ≤
      C * ((prodBitEncoding (LTB P) (listBitEncoding selemBits)).size ([], xs.map fun x => (x, c)) + 1) ^ e) :
    (discFoldP stepP C e).run (xs.map fun x => (x, c)) =
      (sFoldM legOf sstep c xs).map (SNodeParts.toks Cat c.1.program) := by
  simp only [discFoldP, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run]
  rw [boundedFold_run]
  · exact foldl_discFoldStepP_on Good hspec c hc xs [] hg
  · intro consumed remaining h
    have hk : consumed = (xs.take consumed.length).map fun x => (x, c) := by
      have h2 := congrArg (List.take consumed.length) h
      rw [List.take_left, ← List.map_take] at h2
      exact h2.symm
    have hle : consumed.length ≤ xs.length := by
      have := congrArg List.length h; simp at this; omega
    rw [SymPlGH.Complexity.TM2ThreadedListFold.stateAfter, hk]
    have := foldl_discFoldStepP_on Good hspec c hc (xs.take consumed.length) []
      (fun y hy => hg y (List.mem_of_mem_take hy))
    simp only [List.map_nil] at this
    rw [this]
    exact hbound _ hle

end SymPlGH.Paper.Section14Record

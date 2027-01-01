module

public import SymPlGH.Paper.Section14PlusDiscFamilyDispatch
public import SymPlGH.Paper.Section14PlusDiscFamilyStepsFixed
public import SymPlGH.Paper.Section14PlusDiscFamilyCountA
public import SymPlGH.Paper.Section14PlusDiscFamilyTableProgram
public import SymPlGH.Paper.Section14PlusDiscFamilyJuxtSize
public import SymPlGH.Paper.Section14PlusDiscFamilyJuxtCode
public import SymPlGH.Paper.Section14PlusDiscFamilyPlaceStep
public import SymPlGH.Paper.Section14PlusDiscFamilyPlaceBounds
public import SymPlGH.Paper.Section14PlusDiscFamilyMcompStep
public import SymPlGH.Paper.Section14PlusDiscFamilyMcompSize
public import SymPlGH.Paper.Section14PlusDiscFamilyLocalSize
public import SymPlGH.Paper.Section14PlusDiscFamilyRotate
public import SymPlGH.Paper.Section14PlusDiscFamilyClose
public import SymPlGH.Paper.Section14PlusDiscFamilyBend
public import SymPlGH.Paper.Section14PlusDiscFamilyRotMapStep
public import SymPlGH.Paper.Section14PlusDiscFamilyRotMapCount
public import SymPlGH.Paper.Section14PlusDiscFamilyDetStep

/-!
# The tokens of the disc of the root, as a program (Lemma 14.36)

The program of every node (`discStepP`) chooses the program of its kind; at the good nodes (the words of a fixed node
have at most `b` letters) it prints the tokens of the symbolic parts of the node (`discStepP_spec`), and the measures
of the parts of every node are bounded by the common own part (`discStepP_count`). So the capped fold over the marked
nodes prints the tokens of the symbolic disc of the root (`discRootP_exists`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (PB)
open Classical

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  (expansion : Program Record WordProgram recordData programBits)
  (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)
  (isWire : Program Letter Bool PB BB)
  (tree : Program (SIn P) (Option (TD P × ℕ)) (sinBits P) (detEvalB P)) (b : ℕ)

/-- **The program of the nodes of each kind**, by its tag. -/
def discBranch : ℕ → Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P)
  | 0 => fixedStepP CP legP legOf hleg b
  | 1 => cupStepP CP
  | 2 => sJuxtStepP
  | 3 => sPlaceCupStepP CP expansion
  | 4 => rotateStepP CP
  | 5 => closeStepP CP
  | 6 => applyStepP
  | 7 => scalarStepP
  | 8 => fixedStepP CP legP legOf hleg b
  | 9 => transportStepP
  | 10 => sDetachedStepP CP KP legP legOf hleg tree
  | 11 => sMTensorStepP
  | 12 => sMcompStepP CP expansion
  | 13 => bendStepP CP
  | 14 => identStepP CP
  | 15 => rotMapStepP CP isWire legP legOf hleg
  | _ => tokNoneP

/-- **The program of every node.** -/
def discStepP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P) :=
  dispatchP (discBranch CP KP expansion legP legOf hleg isWire tree b)

/-- The good nodes: the words of a fixed node have at most `b` letters, and the program is backward. -/
def discGood (c : SDiscCtx) (i : ℕ) (e : ENode) : Prop := goodFixed b c i e ∧ Backward c.1.program

/-- **The program of every node prints the tokens of its symbolic parts** at the good nodes. -/
theorem discStepP_spec (hW : ∀ r, expansion.run r = Cat.plusProgram r.program)
    (hwire : ∀ a, isWire.run a = decide (∃ w, a = K.wire w))
    (htree : ∀ (i : ℕ) (t : RTree) (w : ℕ) (ts : List (TokParts P)) (c : SDiscCtx) (m : Letter),
      c.Sound Cat → Backward c.1.program → (K.detached t c.1.program w).src = [m] →
      tree.run (((i, .detached t w), ts), c) =
        (sDetTree Cat c.1.program (legOf c.1) i (Cat.side m) t 2 c.2.2.1).map
          fun v => (tdOf Cat c.1.program v.1, v.2)) :
    ∀ e, StepProgSpecOn Cat legOf (sNodeParts Cat K) (discGood b)
      (discStepP CP KP expansion legP legOf hleg isWire tree b) e := by
  apply dispatchP_spec
  intro e
  cases e with
  | fixed t s g => exact fun c sl i hc hg => fixedStepP_spec CP legP legOf hleg b K t s g c sl i hc hg.1
  | fixedMap t s g => exact fun c sl i hc hg => fixedMapStepP_spec CP legP legOf hleg b K t s g c sl i hc hg.1
  | cup p => exact stepProgSpecOn_of (discGood b) (cupStepP_spec CP K legOf p)
  | juxt a b' => exact stepProgSpecOn_of (discGood b) (sJuxtStepP_spec Cat K legOf a b')
  | placeCup p a n => exact stepProgSpecOn_of (discGood b) (sPlaceCupStepP_spec CP expansion K legOf hW p a n)
  | rotate a k => exact stepProgSpecOn_of (discGood b) (fun c sl i hc => rotateStepP_spec CP c sl i a k hc)
  | close a n p => exact stepProgSpecOn_of (discGood b) (fun c sl i hc => closeStepP_spec CP c sl i a n p hc)
  | apply m a => exact stepProgSpecOn_of (discGood b) (applyStepP_spec K legOf m a)
  | scalar c0 a => exact stepProgSpecOn_of (discGood b) (scalarStepP_spec K legOf c0 a)
  | transport p w inv => exact stepProgSpecOn_of (discGood b) (transportStepP_spec K legOf p w inv)
  | detached t w =>
      exact fun c sl i hc hg => sDetachedStepP_run CP KP legP legOf hleg tree i t w _ c
        (fun j => sl.getD j sNone)
        (fun m hm => htree i t w _ c m hc hg.2 hm)
  | mtensor a b' => exact stepProgSpecOn_of (discGood b) (sMTensorStepP_spec Cat K legOf a b')
  | mcomp a b' => exact stepProgSpecOn_of (discGood b) (sMcompStepP_spec CP expansion K legOf hW a b')
  | bend a n => exact stepProgSpecOn_of (discGood b) (fun c sl i hc => bendStepP_spec CP c sl i a n hc)
  | ident p => exact stepProgSpecOn_of (discGood b) (identStepP_spec CP K legOf p)
  | rotMap tR tL j k =>
      exact stepProgSpecOn_of (discGood b) (fun c sl i hc => rotMapStepP_spec CP isWire legP legOf hleg hwire c sl i
        tR tL j k hc)

/-- **The measures of the parts of every node are bounded by the common own part.** -/
theorem discStepP_count :
    ∀ e, StepCountSpec Cat legOf (sNodeParts Cat K) (discOwn Cat legOf (sNodeParts Cat K)) e := by
  intro e
  have h128 := fun e' => fun (c : SDiscCtx) (i : ℕ) (_ : c.Sound Cat) =>
    discOwn_const Cat legOf (sNodeParts Cat K) c i e'
  cases e with
  | fixed t s g => exact (fixed_countSpec Cat K legOf t s g).discOwn_of_base
  | fixedMap t s g => exact (fixedMap_countSpec Cat K legOf t s g).discOwn_of_base
  | cup p => exact (cup_countSpec Cat K legOf p).discOwn_of_base
  | ident p => exact (ident_countSpec Cat K legOf p).discOwn_of_base
  | transport p w inv => exact (transport_countSpec Cat K legOf p w inv).discOwn_of_base
  | detached t w =>
      exact (noRefs_countSpec Cat K legOf _ rfl (fun _ _ _ _ _ _ _ => rfl)).discOwn_of_base
  | scalar c0 a => exact scalar_countSpec Cat K legOf _ c0 a
  | apply m a => exact sApplyStepP_countSpec Cat K legOf _ m a (h128 _)
  | juxt a b' => exact sJuxtStepP_countSpec Cat K legOf _ a b' (h128 _)
  | mtensor a b' => exact sMTensorStepP_countSpec Cat K legOf _ a b' (h128 _)
  | mcomp a b' => exact sMcompStepP_countSpec Cat K legOf _ a b' (h128 _)
  | placeCup p a n =>
      exact sNodeParts_placeCup_countSpec Cat K legOf _ p a n
        (fun c i _ => discOwn_place Cat legOf (sNodeParts Cat K) c i _)
  | rotate a k => exact (rotate_countSpec Cat legOf (sNodeParts Cat K) (fun _ _ _ _ _ _ _ _ => rfl) a k).discOwn_of_base
  | close a n p => exact (close_countSpec Cat legOf (sNodeParts Cat K) (fun _ _ _ _ _ _ _ _ _ => rfl) a n p).discOwn_of_base
  | bend a n => exact (bend_countSpec Cat legOf (sNodeParts Cat K) (fun _ _ _ _ _ _ _ _ => rfl) a n).discOwn_of_base
  | rotMap tR tL j k =>
      exact (rotMap_countSpec Cat K legOf (sNodeParts Cat K) (fun _ _ _ _ _ _ _ _ _ _ => rfl) tR tL j k).discOwn_of_base

/-- **The table of the symbolic parts of the marked nodes, as a program**: correct at the good nodes. -/
theorem discRootTable_exists (hW : ∀ r, expansion.run r = Cat.plusProgram r.program)
    (hwire : ∀ a, isWire.run a = decide (∃ w, a = K.wire w))
    (htree : ∀ (i : ℕ) (t : RTree) (w : ℕ) (ts : List (TokParts P)) (c : SDiscCtx) (m : Letter),
      c.Sound Cat → Backward c.1.program → (K.detached t c.1.program w).src = [m] →
      tree.run (((i, .detached t w), ts), c) =
        (sDetTree Cat c.1.program (legOf c.1) i (Cat.side m) t 2 c.2.2.1).map
          fun v => (tdOf Cat c.1.program v.1, v.2)) :
    ∃ C d, discTableCorrect Cat K legOf (discGood b)
      (discMarkedTableP (discStepP CP KP expansion legP legOf hleg isWire tree b) C d) :=
  discMarkedTableP_exists Cat K legOf (discStepP CP KP expansion legP legOf hleg isWire tree b)
    (discGood b) expansion (discStepP_spec CP KP expansion legP legOf hleg isWire tree b hW hwire htree) hW
    (discStepP_count (Cat := Cat) (K := K) legOf)

include CP KP legP hleg in
/-- **The tokens of the symbolic disc of the root, as a program**: at every sound context of a record of the run
whose nodes below the root are distinct and whose fixed nodes are good. -/
theorem discRootP_exists (hW : ∀ r, expansion.run r = Cat.plusProgram r.program)
    (hwire : ∀ a, isWire.run a = decide (∃ w, a = K.wire w))
    (htree : ∀ (i : ℕ) (t : RTree) (w : ℕ) (ts : List (TokParts P)) (c : SDiscCtx) (m : Letter),
      c.Sound Cat → Backward c.1.program → (K.detached t c.1.program w).src = [m] →
      tree.run (((i, .detached t w), ts), c) =
        (sDetTree Cat c.1.program (legOf c.1) i (Cat.side m) t 2 c.2.2.1).map
          fun v => (tdOf Cat c.1.program v.1, v.2)) :
    ∃ rootP : Program SDiscCtx (Option (List (DTok P))) sctxBits (optionBitEncoding (dtoksBits P)),
      ∀ c : SDiscCtx, RunInv K c.1 → (c.1.below (c.1.exprs.length + 1) c.1.rootNode).Nodup → c.Sound Cat →
        (∀ i e, c.1.exprs[i]? = some e → goodFixed b c i e) →
        rootP.run c = (sDiscAt (sNodeParts Cat K c.1.program (legOf c.1) c.legs c.2.2.1) c.1 c.1.rootNode).map
          (Disc.stoks Cat c.1.program) := by
  obtain ⟨C, d, ht⟩ := discRootTable_exists CP KP expansion legP legOf hleg isWire tree b hW hwire htree
  exact ⟨discMarkedRootP _, fun c hinv hn hc hg =>
    discMarkedRootP_run Cat K legOf (discGood b) _ ht c hinv hn hc (fun i e he => ⟨hg i e he, hinv.backward⟩)⟩

end SymPlGH.Paper.Section14Record


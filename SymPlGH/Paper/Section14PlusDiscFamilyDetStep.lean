module

public import SymPlGH.Paper.Section14PlusDiscFamilyDetSeal
public import SymPlGH.Paper.Section14PlusDiscFamilyRotMapStep
public import SymPlGH.Paper.Section14PlusDiscFamilyNodes

/-! Token programs for the source test and the detached disc at an actual node (Lemma 14.36). -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (PB TB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (singleProgram singleProgram_run appP appP_run
  addP addP_run)

open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run entProgram entProgram_run inProgram inProgram_run)

open SymPlGH.Record.Direct.CoreProg (lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run)

variable {P : PlusData} {Cat : PlusCatalogue P}
    (CP : Cat.Programs) {K : RecordKit} (KP : K.PlusPrograms)

variable (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)

/-- Turn an optional disc into the three fields of a detached node. -/
def detPartsP {I : Type} {eI : BitEncoding I} (a : Program I (Option (TD P)) eI (optionBitEncoding (TDB P))) :
    Program I (TokParts P) eI (tokPartsBits P) :=
  let t := (projectFirst (dtoksBits P) NB).comp ((optionGetD (TDB P) ([],0)).comp a)
  ifProgram ((optionIsSome _).comp a)
    (((optionSome _).comp t).fanout (((optionSome _).comp (bodyOneP t)).fanout (constant _ _ none)))
    (constant _ (tokPartsBits P) (none, none, none))

theorem detPartsP_run {I : Type} {eI : BitEncoding I} (a : Program I (Option (TD P)) eI (optionBitEncoding (TDB P)))
    (x : I) (ws : WordProgram) (o : Option (SDisc P)) (ho : a.run x = o.map (tdOf Cat ws)) :
    (detPartsP a).run x = (match o with
      | some D => sDiscParts D
      | none => sNone).toks Cat ws := by
  cases o with
  | none => simp [detPartsP, ifProgram_run, ho, constant_run, sNone, SNodeParts.toks]
  | some D =>
    simp only [detPartsP, ifProgram_run, Program.comp_run, optionIsSome_run, ho, Option.map_some,
      Option.isSome_some, ite_true, Program.fanout_run, optionSome_run, constant_run, optionGetD_run,
      Option.getD_some, projectFirst_run]
    rw [bodyOneP_run (Cat := Cat) ws _ x D]
    · rfl
    · simp [ho, tdOf]

abbrev sxDetTree : Program (SIn P) RTree (sinBits P) rtreeBits :=
  (optionGetD rtreeBits (.corner 0)).comp ((projectSecond _ _).comp ((projectSecond LNB _).comp ((projectSecond LNB _).comp
    ((projectSecond NB _).comp (enodeFieldsP sxE)))))

abbrev sxDetSrc : Program (SIn P) Word (sinBits P) WB :=
  KP.detSrc.comp (sxDetTree.fanout (sxWs.fanout (numP sxE 0)))

abbrev sxDetWire : Program (SIn P) Letter (sinBits P) PB := getDP (natProgram 0) (sxDetSrc KP) (0, false)

variable (tree : Program (SIn P) (Option (TD P × ℕ)) (sinBits P) (detEvalB P))

def sDetachedStepP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P) :=
  ifProgram (isNatProgram (lengthProgram (sxDetSrc KP)) 1)
    (detPartsP (sDetachedTP CP sxWs (sxDetWire KP) legP legOf hleg sxR sxI tree))
    (constant _ (tokPartsBits P) (none, none, none))

theorem sxDetSrc_run (i : ℕ) (t : RTree) (w : ℕ) (ts : List (TokParts P)) (c : SDiscCtx) :
    (sxDetSrc KP).run (((i, .detached t w), ts), c) = (K.detached t c.1.program w).src := by
  simp [sxDetSrc, sxDetTree, sxE, sxWs, sxR, numP_run, ENode.fields, KP.detSrc_run, programP_run]

theorem sDetachedStepP_run (i : ℕ) (t : RTree) (w : ℕ) (ts : List (TokParts P)) (c : SDiscCtx)
    (env : ℕ → SNodeParts P)
    (ht : ∀ m, (K.detached t c.1.program w).src = [m] →
      tree.run (((i, .detached t w), ts), c) =
        (sDetTree Cat c.1.program (legOf c.1) i (Cat.side m) t 2 c.2.2.1).map
          fun v => (tdOf Cat c.1.program v.1, v.2)) :
    (sDetachedStepP CP KP legP legOf hleg tree).run (((i, .detached t w), ts), c) =
      (sDetachedParts Cat K c.1.program (legOf c.1) c.legs c.2.2.1 env i t w).toks Cat c.1.program := by
  rw [sDetachedStepP, ifProgram_run, isNatProgram_run, lengthProgram_run, sxDetSrc_run, sDetachedParts]
  cases h : (K.detached t c.1.program w).src with
  | nil => simp [constant_run, SNodeParts.toks, sNone]
  | cons m l =>
    cases l with
    | cons => simp [constant_run, SNodeParts.toks, sNone]
    | nil =>
      simp only [List.length_cons, List.length_nil, Nat.zero_add]
      have hm : (sxDetWire KP).run (((i, .detached t w), ts), c) = m := by
        rw [sxDetWire, getDP_run, sxDetSrc_run, natProgram_run, h]
        rfl
      refine detPartsP_run _ _ _ (sDetachedDisc Cat c.1.program (legOf c.1) i m t c.2.2.1) ?_
      rw [sDetachedTP_run _ _ _ _ _ _ _ _ _ _ t c.2.2.1]
      · rw [hm]; rfl
      · rw [hm]; exact ht m h


end SymPlGH.Paper.Section14Record

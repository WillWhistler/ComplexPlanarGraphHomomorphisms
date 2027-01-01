module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyEnv
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyMcomp
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyPlace

/-! Obtaining the traces and the composition choice from the symbolic table. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CoreProg (wordLens mapWithProgram_run inProgram_run)

open SymPlGH.Record.Direct.CompileProg (PB TB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {K : RecordKit}
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData)
  (W : Program I WordProgram eI programBits) (lens gapP : Program I (List ℕ) eI LNB)
  (legsP : Program I (List (Option (List Item × List Item))) eI LAccB)
  (tabP : Program I (List (TokParts P)) eI (LTB P))


def keyNodeAtP : Program (I × ℕ) ENode (prodBitEncoding eI NB) enodeBits :=
  getDP (projectSecond eI NB) (exprsP (recP.comp (projectFirst eI NB))) (.cup 0)

theorem keyNodeAtP_run (x : I) (i : ℕ) {e : ENode} (he : (recP.run x).exprs[i]? = some e) :
    (keyNodeAtP recP).run (x,i) = e := by
  simp only [keyNodeAtP, getDP_run, exprsP_run, Program.comp_run, projectFirst_run, projectSecond_run,
    List.getD_eq_getElem?_getD, he, Option.getD_some]

def keyRefAtP (k : ℕ) : Program (I × ℕ) (TokParts P) (prodBitEncoding eI NB) (tokPartsBits P) :=
  getDP (numP (keyNodeAtP recP) k) (tabP.comp (projectFirst eI NB)) tokNone

theorem keyRefAtP_run (x : I) (i : ℕ) {e : ENode} (he : (recP.run x).exprs[i]? = some e) (k : ℕ) :
    (keyRefAtP recP tabP k).run (x,i) = (tabP.run x).getD (e.fields.2.1.getD k 0) tokNone := by
  rw [keyRefAtP, getDP_run, numP_run, keyNodeAtP_run _ _ _ he]
  rfl

def keyLegAtP (k : ℕ) : Program (I × ℕ) (Option (List Item × List Item)) (prodBitEncoding eI NB) OLegsB :=
  envLP (legsP.comp (projectFirst eI NB)) (keyNodeAtP recP) k

theorem keyLegAtP_run (x : I) (i : ℕ) {e : ENode} (he : (recP.run x).exprs[i]? = some e) (k : ℕ)
    (hl : ∀ a, (legsP.run x).getD a none = (recP.run x).exprLegs K a) :
    (keyLegAtP recP legsP k).run (x,i) = (recP.run x).exprLegs K (e.fields.2.1.getD k 0) := by
  rw [keyLegAtP, envLP_run, keyNodeAtP_run _ _ _ he]
  exact hl _

def keyTracesAtP : Program (I × ℕ) (Option (List (List Step × ℕ))) (prodBitEncoding eI NB)
    (optionBitEncoding (listBitEncoding traceBits)) :=
  let x := projectFirst eI NB
  let e := keyNodeAtP recP
  keyPlaceP CP (programP (recP.comp x)) (W.comp x) (lens.comp x) (gapP.comp x)
    (numP e 0) (numP e 2) (keyLegAtP recP legsP 1) (keyRefAtP recP tabP 1)

def keyChoiceAtP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB :=
  let x := projectFirst eI NB
  keyMcompP CP (programP (recP.comp x)) (W.comp x) (lens.comp x)
    (keyRefAtP recP tabP 0) (keyRefAtP recP tabP 1) (keyLegAtP recP legsP 1)

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (x : I) (i : ℕ)

/-- Correct symbolic table entries at the direct children of this node. -/
def KeyRefs (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (tab : List (TokParts P)) (i : ℕ) (e : ENode) : Prop :=
  ∀ a ∈ e.refs, ∃ sa, tab.getD a tokNone = SNodeParts.toks Cat r.program sa ∧
    NPRel Cat r.program sa (Record.envParts Cat K r leg i a)

variable (hw : W.run x = Cat.plusProgram (recP.run x).program)
    (hl : lens.run x = wordLens (Cat.plusProgram (recP.run x).program))
    (hL : ∀ a, (legsP.run x).getD a none = (recP.run x).exprLegs K a)

include hw hl hL in
theorem keyTracesAtP_run {p a n : ℕ} (he : (recP.run x).exprs[i]? = some (.placeCup p a n))
    (hg : gapP.run x = Record.gapPlan Cat K (recP.run x))
    (hr : KeyRefs Cat K (recP.run x) leg (tabP.run x) i (.placeCup p a n)) :
    (keyTracesAtP CP recP W lens gapP legsP tabP).run (x,i) = Record.placeData Cat K (recP.run x) leg i p a n := by
  obtain ⟨sa,ha,hra⟩ := hr a (by simp [ENode.refs])
  rw [keyTracesAtP, keyPlaceP_run _ _ _ _ _ _ _ _ _ (x,i) sa (Record.envParts Cat K (recP.run x) leg i a)]
  · rw [keyLegAtP_run _ _ _ _ he 1 hL, numP_run, numP_run, keyNodeAtP_run _ _ _ he]
    simp only [Program.comp_run, projectFirst_run, programP_run, hg, Record.placeData, ENode.fields,
      List.getD_cons_succ, List.getD_cons_zero]
    rfl
  · exact hw
  · simpa only [Program.comp_run, projectFirst_run, hw] using hl
  · rw [keyRefAtP_run _ _ _ _ he]; exact ha
  · exact hra

open Classical in
include hw hl hL in
theorem keyChoiceAtP_run {a b : ℕ} (he : (recP.run x).exprs[i]? = some (.mcomp a b))
    (hr : KeyRefs Cat K (recP.run x) leg (tabP.run x) i (.mcomp a b)) :
    (keyChoiceAtP CP recP W lens legsP tabP).run (x,i) =
      match (Record.envParts Cat K (recP.run x) leg i a).disc, (Record.envParts Cat K (recP.run x) leg i b).port,
          ((recP.run x).exprLegs K b).map Prod.snd with
      | some Δ, some t, some T => decide (t.atoms = 0 ∧ GapsOK Cat (recP.run x).program Δ T)
      | _, _, _ => false := by
  obtain ⟨sa,ha,hra⟩ := hr a (by simp [ENode.refs])
  obtain ⟨sb,hb,hrb⟩ := hr b (by simp [ENode.refs])
  rw [keyChoiceAtP, keyMcompP_run _ _ _ _ _ _ _ (x,i) sa sb
    (Record.envParts Cat K (recP.run x) leg i a) (Record.envParts Cat K (recP.run x) leg i b)]
  · rw [keyLegAtP_run _ _ _ _ he 1 hL]; rfl
  · exact hw
  · simpa only [Program.comp_run, projectFirst_run, hw] using hl
  · rw [keyRefAtP_run _ _ _ _ he]; exact ha
  · rw [keyRefAtP_run _ _ _ _ he]; exact hb
  · exact hra
  · exact hrb


end SymPlGH.Paper.Section14Composite

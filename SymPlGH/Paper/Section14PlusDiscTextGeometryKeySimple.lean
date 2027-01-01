module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyData
public import SymPlGH.Paper.Section14PlusDiscFamilyPlaceItems

/-! Reading the source of a detached node and the first items of a rotation. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run)

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData)
  (legsP : Program I (List (Option (List Item × List Item))) eI LAccB)

private theorem keySimpleNode_run (x : I) (i : ℕ) {E : ENode}
    (hE : (recP.run x).exprs[i]? = some E) : (recP.run x).exprs.getD i (.cup 0) = E := by
  simp only [List.getD_eq_getElem?_getD, hE, Option.getD_some]

/-- Read the side and expanded width of the unique source letter, if it exists. -/
def keyDetSrcP :
    Program (I × ℕ) (Option (Bool × ℕ)) (prodBitEncoding eI NB) (optionBitEncoding (prodBitEncoding BB NB)) :=
  let E := getDP (projectSecond eI NB) (exprsP (recP.comp (projectFirst eI NB))) (.cup 0)
  let F := enodeFieldsP E
  let t := (optionGetD rtreeBits (.corner 0)).comp ((projectSecond LNB _).comp ((projectSecond LNB _).comp
    ((projectSecond LNB _).comp ((projectSecond NB _).comp F))))
  let ws := programP (recP.comp (projectFirst eI NB))
  let src := KP.detSrc.comp (t.fanout (ws.fanout (numP E 0)))
  let m := getDP (natProgram 0) src (0, false)
  ifProgram (isNatProgram (lengthProgram src) 1)
    ((optionSome _).comp ((CP.side.comp m).fanout (lengthProgram (CP.wl.comp m))))
    (constant _ _ none)

theorem keyDetSrcP_run (x : I) (i : ℕ) {t : RTree} {w : ℕ}
    (hE : (recP.run x).exprs[i]? = some (.detached t w)) :
    (keyDetSrcP CP KP recP).run (x, i) = Record.detData Cat K (recP.run x) t w := by
  simp only [keyDetSrcP, ifProgram_run, isNatProgram_run, lengthProgram_run, Program.comp_run,
    Program.fanout_run, optionGetD_run, projectSecond_run, enodeFieldsP_run, programP_run,
    projectFirst_run, exprsP_run, numP_run, keySimpleNode_run recP x i hE, ENode.fields, Option.getD_some,
    List.getD_cons_zero, KP.detSrc_run, getDP_run, natProgram_run, CP.side_run, CP.wl_run,
    optionSome_run, constant_run, Record.detData]
  rcases (K.detached t (recP.run x).program w).src with _ | ⟨m, _ | ⟨m', rest⟩⟩ <;> simp

/-- First items of the target at the rotation cut, computed from the leg table. -/
def keyRotItemsP :
    Program (I × ℕ) (Option (List Item)) (prodBitEncoding eI NB) (optionBitEncoding ItemsB) :=
  let E := getDP (projectSecond eI NB) (exprsP (recP.comp (projectFirst eI NB))) (.cup 0)
  let leg := envLP (legsP.comp (projectFirst eI NB)) E 0
  let ws := programP (recP.comp (projectFirst eI NB))
  obindProgram (placeItemsP ws (numP E 1) leg) ([], []) ((optionSome ItemsB).comp srcE)

theorem keyRotItemsP_run (x : I) (i : ℕ) {a k : ℕ}
    (hE : (recP.run x).exprs[i]? = some (.rotate a k))
    (hL : (legsP.run x).getD a none = (recP.run x).exprLegs K a) :
    (keyRotItemsP recP legsP).run (x, i) = Record.rotData K (recP.run x) a k := by
  simp only [keyRotItemsP, obindProgram_run, placeItemsP_run, envLP_run, Program.comp_run, projectFirst_run,
    programP_run, getDP_run, projectSecond_run, exprsP_run, numP_run, keySimpleNode_run recP x i hE, ENode.fields, List.getD_cons_zero,
    List.getD_cons_succ, hL, optionSome_run, Record.rotData]
  cases ((recP.run x).exprLegs K a).bind (fun la => splitItems (recP.run x).program k la.2) <;> rfl


end SymPlGH.Paper.Section14Composite

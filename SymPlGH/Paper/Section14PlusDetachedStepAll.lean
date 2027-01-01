module

public import SymPlGH.Paper.Section14PlusDetachedStepVals
public import SymPlGH.Paper.Section14PlusDetachedForest
public import SymPlGH.Paper.Section14PlusDetachedWordFacts

/-!
# The step at a detached tree of a record, with the case of several further subtrees (proof of Lemma 14.36, with
Lemma 14.43)

The case of several further subtrees of an equality tensor (`forestConsCase_of`) holds from the facts of the data, the
ports of the further subtrees (`hportF_of_oldWords`), the words of the crossing of the colour and of the maps of the
subtrees, and the value of the free part of the forest. So the step at a detached tree of a record needs only the facts
of the data at its side, the values of its snake and its end, and a set of valuations imposing nothing on its keys
(`detachedStep_of_valueHyps''`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum

variable {d : ℕ} {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **The ports of the dual items of further subtrees are ports of nodes** where the words of the program are old. -/
theorem hportF_of_oldWords (ws : WordProgram) (hold : Cat.OldWords ws) :
    ∀ (cs : RForest) (l : List Item), cs.items = some l → cs.NodesBelow ws.length →
      ∀ q ∈ Cat.ports ws (dualItems l), Cat.PortOK ws q := by
  intro cs l hl hb q hq
  simp only [PlusCatalogue.ports, List.mem_flatMap, dualItems, List.mem_map, List.mem_reverse] at hq
  obtain ⟨it', ⟨it, hit, rfl⟩, hq⟩ := hq
  obtain ⟨p, x, rfl, hp⟩ := forest_items_nodes_below ws.length cs l hl hb it hit
  simp only [Item.dual, PlusCatalogue.itemPorts, List.mem_singleton] at hq
  subst hq
  exact PlusCatalogue.portOK_flatAddr hold p hp _

/-- **The step at a detached tree of a record, from the values of the datum and the spelling of the wires**: as
`detachedStep_of_valueHyps'`, the case of several further subtrees from its facts (`forestConsCase_of`). -/
theorem detachedStep_of_valueHyps'' {Dt : PTData P.R.signature d}
    (A : Set (PlusVarKey → Option (Fin d))) (legT : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (cands : Bool → List Letter)
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ}
    (H : ValueHyps Cat dimE K wk m (Record.discLeg Cat K r) r) (hold : Cat.OldWords r.program)
    (hwl : ∀ a, Cat.wl a = SymPlGH.Decision.Even.Exist.wholeWord wk a)
    (hPA : PassAppendLaw Cat dimE (fun a => a.1 ∈ Cat.oldNames))
    (hval : ∀ {u v : List (Fin P.R.letters)} (e e' : Expr P.R.signature u v),
      Expr.value P.R.letterDim P.R.signatureMat e = Expr.value P.R.letterDim P.R.signatureMat e' →
        Expr.value Dt.dim Dt.mat e = Expr.value Dt.dim Dt.mat e')
    (hDH : ∀ s, DetHyps Cat r.program Dt P.X s)
    (hV : ∀ i t w m' k l, r.exprs[i]? = some (.detached t w) → (K.detached t r.program w).src = [m'] →
      Cat.eqTwo (Cat.side m') = some k → t.items = some l →
      DetValues Cat r.program Dt P.X (Cat.side m')
        (detTwo Cat r.program (Record.discLeg Cat K r) i (treeKeys Cat (Record.discLeg Cat K r) i (Cat.side m') t 2).2
          (Cat.side m') k) (Cat.ports r.program (dualItems l)))
    (hA : ∀ i t w, r.exprs[i]? = some (.detached t w) → ∀ (penv : ℕ → NodeParts P) (envKP : ℕ → KeyParts)
      (α : PlusVarKey → Option (Fin d)), ∃ α' ∈ A,
        ∀ key ∈ (nodeDiscKeys Cat r.program (Record.discLeg Cat K r) K legs rotD penv envKP i (.detached t w)).disc,
          α' key = α key) :
    ∀ i t w, r.exprs[i]? = some (.detached t w) →
      NodeSimStepCI' Cat K r.program Dt P.X A legT (Record.discLeg Cat K r) legs G cands rotT rotD i (.detached t w) :=
  detachedStep_of_valueHyps' A legT legs G cands rotT rotD H hold rfl hPA hval hDH
    (fun i s => forestConsCase_of Cat r.program (Record.discLeg Cat K r) Dt P.X i s (hDH s)
      (hportF_of_oldWords r.program hold)
      (fun Y hY => crossLeft_expand_typed H.pieces s Y hY)
      (fun t j φ j'' l {_} {_} e ps hφ hl hb hsp he =>
        treeMap_expand_words H.pieces hwl H.legs H.back i s t j φ j'' l e ps hφ hl hb hsp he)
      (fun cs j φ j'' l {_} {_} e ps hφ hl hb hsp he =>
        forestMap_expand_words H.pieces hwl H.legs H.back i s cs j φ j'' l e ps hφ hl hb hsp he)
      (fun Yr Yt hY {_} {_} {_} {_} E E' ps ps' he he' => forestFree_value Dt P.X s rfl H.pieces hval Yr Yt hY _ _ _ _ E E' ps ps' he he'))
    hV hA

end SymPlGH.Paper.Section14Record

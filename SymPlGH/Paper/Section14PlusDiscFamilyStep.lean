module

public import SymPlGH.Paper.Section14PlusDiscFamilySymbolic

/-!
# The parts of the nodes written with the nodes of the program, node after node (Lemma 14.36)

The parts of the nodes of the expressions are written one node after the other (`partsFrom`), each from the parts of
the earlier nodes (`nodeParts`). Written symbolically by a step `sstep` that spells `nodeParts` wherever the earlier
parts are spelled (`StepSpells`), the symbolic parts of all nodes spell the parts of all nodes
(`sPartsFrom_rel`), and the symbolic disc of a node spells the disc of the node (`sDiscAt_rel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- No part. -/
def sNone : SNodeParts P := ⟨none, none, none⟩

/-- **The symbolic parts of all nodes of an expression list**, written after those of an earlier prefix. -/
def sPartsFrom (sstep : (ℕ → SNodeParts P) → ℕ → ENode → SNodeParts P) :
    ℕ → List (SNodeParts P) → List ENode → List (SNodeParts P)
  | _, acc, [] => acc
  | i, acc, e :: rest => sPartsFrom sstep (i + 1) (acc ++ [sstep (fun j => acc.getD j sNone) i e]) rest

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
  (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)

/-- **A symbolic step spells the parts of the nodes** that satisfy `Ok`: at every such node, where the earlier
symbolic parts spell the earlier parts, the symbolic parts of the node spell its parts. -/
def StepSpells (Ok : ENode → Prop) (sstep : (ℕ → SNodeParts P) → ℕ → ENode → SNodeParts P) : Prop :=
  ∀ (senv : ℕ → SNodeParts P) (env : ℕ → NodeParts P) (i : ℕ) (e : ENode), Ok e →
    (∀ j, NPRel Cat ws (senv j) (env j)) → NPRel Cat ws (sstep senv i e) (nodeParts Cat ws leg K legs G env i e)

variable {Cat ws leg K legs G}

theorem npRel_getD {sacc : List (SNodeParts P)} {acc : List (NodeParts P)}
    (h : List.Forall₂ (NPRel Cat ws) sacc acc) (j : ℕ) :
    NPRel Cat ws (sacc.getD j sNone) (acc.getD j ⟨none, none, none⟩) := by
  induction h generalizing j with
  | nil => exact ⟨trivial, trivial, trivial⟩
  | cons hab _ ih =>
      cases j with
      | zero => exact hab
      | succ j => exact ih j

/-- **The symbolic parts of all nodes spell the parts of all nodes.** -/
theorem sPartsFrom_rel {Ok : ENode → Prop} {sstep : (ℕ → SNodeParts P) → ℕ → ENode → SNodeParts P}
    (hstep : StepSpells Cat ws leg K legs G Ok sstep) :
    ∀ (i : ℕ) (sacc : List (SNodeParts P)) (acc : List (NodeParts P)) (es : List ENode), (∀ e ∈ es, Ok e) →
      List.Forall₂ (NPRel Cat ws) sacc acc →
      List.Forall₂ (NPRel Cat ws) (sPartsFrom sstep i sacc es) (partsFrom Cat ws leg K legs G i acc es)
  | _, _, _, [], _, h => h
  | i, sacc, acc, e :: rest, hok, h => by
      rw [sPartsFrom, partsFrom]
      refine sPartsFrom_rel hstep (i + 1) _ _ rest (fun e' he' => hok e' (List.mem_cons_of_mem _ he'))
        (sdisc_forall₂_append' h (List.Forall₂.cons ?_ List.Forall₂.nil))
      exact hstep _ _ i e (hok e List.mem_cons_self) (npRel_getD h)

/-- **The symbolic disc of the node `i`** of the expressions of a record. -/
def sDiscAt (sstep : (ℕ → SNodeParts P) → ℕ → ENode → SNodeParts P) (r : Record) (i : ℕ) : Option (SDisc P) :=
  ((sPartsFrom sstep 0 [] r.exprs).getD i sNone).disc

/-- **The symbolic disc of a node spells the disc of the node.** -/
theorem sDiscAt_rel {Ok : ENode → Prop} {sstep : (ℕ → SNodeParts P) → ℕ → ENode → SNodeParts P} (r : Record)
    (hstep : StepSpells Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r) Ok sstep)
    (hok : ∀ e ∈ r.exprs, Ok e) (i : ℕ) :
    SOptRel (DRel Cat r.program) (sDiscAt sstep r i) (Record.discAt Cat leg K r i) :=
  (npRel_getD (sPartsFrom_rel hstep 0 [] [] r.exprs hok List.Forall₂.nil) i).1

end SymPlGH.Paper.Section14Record

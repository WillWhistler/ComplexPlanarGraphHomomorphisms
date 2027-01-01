module

public import SymPlGH.Paper.Section14DiscLinkedBlocks
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamRel

/-!
# Crossings after inserting seams in a disc

The condition on crossings depends only on the individual parts of the composite.
The identities contain no tables and the additional local tensors are coupons with legs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

private theorem colTablesMoved {c : CExpr P.R.signature} {o o' : ℕ} (h : ColTablesAt Cat ws c o) :
    ColTablesAt Cat ws c o' := by
  induction c generalizing o o' with
  | comp f g hf hg => exact colTablesAt_comp (hf h.comp_left) (hg h.comp_right)
  | tensor f g hf hg => exact colTablesAt_tensor (hf h.tensor_left) (hg h.tensor_right)
  | table l s t =>
    intro p l' s' t' hp
    simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.table.injEq] at hp
    obtain ⟨_, rfl, rfl, rfl⟩ := hp
    exact h o l' s' t' (by simp [leavesFrom])
  | _ => exact colTablesAt_leaf (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) _

private theorem colTablesAt_flatten_iff (t : Term Letter (Piece P)) (o : ℕ) :
    ColTablesAt Cat ws (flatten Cat ws t) o ↔
      TermGood (fun a => ColTables Cat ws a.expr) (fun _ => True) t := by
  induction t generalizing o with
  | atom a =>
    rw [termGood_atom, colTables_iff, flatten]
    exact ⟨fun h => colTablesMoved h, fun h => colTablesMoved h⟩
  | ident w =>
    rw [termGood_ident]
    exact iff_of_true (startBlocks_colTablesAt Cat ws (termBlocks_ident Cat ws w) o) trivial
  | comp f g hf hg =>
    rw [termGood_comp, ← hf o, ← hg (o + leafCount (flatten Cat ws f)), flatten]
    exact ⟨fun h => ⟨h.comp_left, h.comp_right⟩, fun h => colTablesAt_comp h.1 h.2⟩
  | tensor f g hf hg =>
    rw [termGood_tensor, ← hf o, ← hg (o + leafCount (flatten Cat ws f)), flatten]
    exact ⟨fun h => ⟨h.tensor_left, h.tensor_right⟩, fun h => colTablesAt_tensor h.1 h.2⟩

/-- Insertion of the local tensors of seams preserves the colour crossing condition. -/
theorem colTables_seam {r : Record} {K : RecordKit} {Δ' Δ}
    (hs : SeamRelP Cat r.program (Record.discLeg Cat K r) Δ' Δ)
    (hc : ColTables Cat r.program (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ))) :
    ColTables Cat r.program (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ')) := by
  apply (colTablesAt_flatten_iff _ 0).mpr
  refine SeamRel.termGood hs ?_ trivial ((colTablesAt_flatten_iff _ 0).mp hc)
  rintro l ⟨w, a, hl, _, i, j, k, u, v, rfl, -⟩
  have hleg : LegForm Cat r.program (Record.discLeg Cat K r i j) :=
    legForm_stdLegS Cat r.program (Record.fwdOut Cat K r) (Record.discStarts Cat K r) i j
  have hb := wrapOcc_colTablesAt Cat r.program hleg k u v 0
  rcases hl with rfl | rfl
  · exact termGood_tensor.mpr ⟨termGood_ident.mpr trivial, termGood_atom.mpr hb⟩
  · exact termGood_tensor.mpr ⟨termGood_atom.mpr hb, termGood_ident.mpr trivial⟩


end SymPlGH.Paper.Section14Composite

module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvKeyed

/-!
# The shaded doubled leaf on records: the tree and face fields of the invariants after the move (Lemma 14.9(b),
proof of Lemma 14.23)

For a record of the run that describes an unmarked open state, at a dart where the shaded doubled leaf applies, the
record after the move (`shadedLeafOpAt`) has its trees in normal form, on its program and with fitting readout leaves,
its items keyed, its stretches keyed by distinct darts and on shaded faces, the darts of its faces distinct with an
entry each, the keys of its trees distinct, its entries starting with their stretches, and every item of a reading an
item of a tree (`shadedLeafOp_runInv_trees`). These are the tree and face fields of `RunInv` after the move.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  {Dt : Type} [Fintype Dt] [DecidableEq Dt] {letters' : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The tree and face fields of the invariants of the run after the shaded doubled leaf** (Lemma 14.9(b), proof of
Lemma 14.23). -/
theorem shadedLeafOp_runInv_trees (ops : KitFormOps K Kt letters bank Gen)
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) {r r' : Record} {d : ℕ} {nm : Naming}
    {e : Dt ≃ Fin r.graph.count} {st : OState Dt} (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters' decs PM st)
    (hI : RunInv K r) (ha : Applies r .shadedLeaf d) (hop : shadedLeafOpAt ops test scale r d = some r') :
    r'.TreesNormal ∧ (∀ t ∈ r'.trees, t.NodesBelow r'.program.length) ∧
      (∀ t ∈ r'.trees, t.ReadoutsFit r'.program) ∧ r'.ItemsKeyed ∧
      ((r'.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r'.stretches, s.1 < r'.graph.count) ∧
      ((r'.faces.flatMap Prod.fst).Nodup ∧ (∀ f ∈ r'.faces, ∀ i ∈ f.1, i < r'.graph.count) ∧
        ∀ f ∈ r'.faces, f.2.1.length = f.1.length) ∧
      (r'.rtrees.flatMap RTree.keys).Nodup ∧ r'.EntriesStart ∧
      (∀ it ∈ r'.allItems, it ∈ r'.rtrees.flatMap RTree.ritems) ∧
      (∀ s ∈ r'.stretches, r'.graph.shaded.getD s.1 false = true) := by
  have hS := slShape_of_denotes hd hu hI ha
  obtain ⟨hRR, hF⟩ := sb_RR_of_denotes (K := K) hd
  exact ⟨shadedLeafOp_treesNormal ops test scale hI.normal hop, shadedLeafOp_treesBelow ops test scale hI hop,
    shadedLeafOp_fit ops test scale hI hop, shadedLeafOp_itemsKeyed ops test scale hd hu hI ha hop,
    shadedLeafOp_stretchesKeyed ops test scale hI hop,
    shadedLeafOp_facesNodup ops test scale hI hop fun hf => slFaceShape_of_denotes hd hu hI ha hf,
    shadedLeafOp_keysNodup ops test scale hI hS (sl_hub_counts hd hu ha) hop,
    shadedLeafOp_entriesStart ops test scale hI hop (fun hf => ⟨hS, slFaceShape_of_denotes hd hu hI ha hf⟩)
      hRR hF ha.1,
    shadedLeafOp_itemsOfTrees ops test scale hd hu hI ha hop, shadedLeafOp_stretchesShaded ops test scale hI hop⟩

end SymPlGH.Paper.Section14Record

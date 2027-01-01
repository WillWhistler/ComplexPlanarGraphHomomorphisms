module

public import SymPlGH.Paper.Section14RecordMoveWLPRunInvEntries

/-!
# The cleared record at an unshaded doubled leaf, and the invariants of the trees, items and faces after the move

The move of Lemma 14.11 on records (`wlpStep`) reads a cleared record at the doubled leaf at `d` (`LeafShape`): the
remaining graph is read from a map and `d` is a dart of the leaf, other than its rotation; the vertices have distinct
root darts and the leaf has a tree rooted at `d`; no stretch is keyed by `d` or by `P_x`, and the stretch on the edge
before `P_z` survives; the faces other than the bigon have surviving darts only; and the faces at the leaf read as
`LeafFaces` says, for the string `U` crossing the first leg of the hub (`Record.leafU`).

After the move the trees refer to the program, fit and have distinct keys; the stretches are
keyed; the faces have distinct darts in range; the items are keyed, are items of the trees and start the entries with
their stretches; the tree leaves do not grow, four darts go, the exponent stays, and the
corner leaves and vertices stay half the darts (`wlpStep_counts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- The string `U` crossing the first leg of the cleared tree of the hub, if any. -/
def Record.leafU (r : Record) (d : ℕ) : Option (ℕ × ℕ × Bool) :=
  match hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) with
  | some (U, _, _) => U
  | none => none

/-- **A cleared record at an unshaded doubled leaf** at `d`, as the move reads it. -/
structure LeafShape (r : Record) (d : ℕ) : Prop where
  trees : LeafTrees r d
  faces : LeafFaces r d (r.leafU d)
  keep : ∀ f ∈ r.faces, d ∉ f.1 → ∀ i ∈ f.1, r.graph.leafKeep d i = true

variable {lk : LeafEmission} {r r' : Record} {d : ℕ} {K : RecordKit} {letters : List ℕ}
  {Kt : SymPlGH.Decision.Even.Open.OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    {ops : KitFormOps K Kt letters bank Gen}

theorem leafU_eq {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) : r.leafU d = U := by
  unfold Record.leafU; rw [hs]

/-- **The stretches after the move are on shaded faces.** -/
theorem wlpStep_stretchesShaded (h : wlpStep ops lk r d = some r') :
    ∀ s ∈ r'.stretches, r'.graph.shaded.getD s.1 false = true := by
  obtain ⟨U, cz, th, -, hg, -, hst, -⟩ := wlpStep_parts h
  intro s hs
  rw [hst] at hs
  simp only [Record.leafStretches, List.mem_map] at hs
  obtain ⟨i, hi, rfl⟩ := hs
  obtain ⟨hi₁, hk, hsh⟩ := DartCode.mem_leafKept.mp hi
  rw [hg]
  exact ((DartCode.restrict_getD r.graph (r.graph.leafKeep d) (r.graph.leafLeft d) r.graph.R hi₁ hk).2.2.2).trans hsh

theorem hubAfter_leaves_ge (ro : Option (ℕ × ℕ × ℕ)) (th : RForest) : th.leaves ≤ (hubAfter ro th).leaves := by
  rcases hubAfter_cases ro th with ⟨key, k, p, -, rfl, e⟩ | ⟨key, k, p, -, e⟩ | ⟨-, t, rfl, e⟩ | ⟨-, e⟩
  · rw [e]; simp [RTree.leaves, RForest.leaves]
  · rw [e]; simp [RTree.leaves, RForest.leaves]
  · rw [e]; simp [RForest.leaves]
  · rw [e]; simp [RTree.leaves]

/-- **The counts after the move**: no more tree leaves, four darts fewer, the same exponent, and the corner leaves
and vertices half the darts when they were before. -/
theorem wlpStep_counts (hI : StageInv K letters r) (h : wlpStep ops lk r d = some r') (hS : LeafShape r d) :
    r'.treeLeaves ≤ r.treeLeaves ∧ r'.graph.count + 4 = r.graph.count ∧ r'.q = r.q ∧
      (2 * (r.treeCorners + r.vertexTrees.length) = r.graph.count →
        2 * (r'.treeCorners + r'.vertexTrees.length) = r'.graph.count) := by
  have hT := hS.trees
  have hc := wlpStep_count hT.fromMap hT.dart hT.leafL h
  obtain ⟨h₁, h₂⟩ :=
    wlpStep_corners_vertices hI h hT.fromMap hT.dart hT.leafL hT.vertexKeys hT.leafTree hT.noStretch hT.keepBefore.1
      hT.keepBefore.2
  refine ⟨wlpStep_treeLeaves_le hI h hT.fromMap hT.dart hT.leafL hT.vertexKeys hT.leafTree hT.noStretch
    hT.keepBefore.1 hT.keepBefore.2, hc, (wlpStep_eq h).2.1, fun e => ?_⟩
  omega

theorem hubAfter_readouts (ro : Option (ℕ × ℕ × ℕ)) (th : RForest) :
    (hubAfter ro th).readouts ≤ 1 + (RTree.equality th).readouts := by
  unfold RTree.readouts
  rw [hubAfter_readoutKeys]
  rcases ro with _ | ⟨key, k, p⟩ <;> simp [RTree.readoutKeys] <;> omega

/-- **The move adds at most one readout leaf**: that of (B2). -/
theorem wlpStep_treeReadouts_le (hI : StageInv K letters r) (h : wlpStep ops lk r d = some r') (hS : LeafShape r d) :
    r'.treeReadouts ≤ r.treeReadouts + 1 := by
  have hT := hS.trees
  obtain ⟨U, cz, th, hs, -⟩ := wlpStep_parts h
  have hp := hT.perm hI h hs
  have e₁ : r.treeReadouts = (r.rtrees.map RTree.readouts).sum := rfl
  have e₂ : r'.treeReadouts = (r'.rtrees.map RTree.readouts).sum := rfl
  rw [e₁, e₂, (hp.map RTree.readouts).sum_eq, wlpStep_rtrees h hs]
  simp only [List.map_cons, List.sum_cons]
  have h₁ := hubAfter_readouts (r.leafReadout lk d) th
  have h₂ : (r.vertexTreeAt (r.graph.leafR₂ d)).readouts = (RTree.equality th).readouts := by
    unfold RTree.readouts; rw [(hubSplit_keys_items hs).2.1]; rfl
  omega

/-- **The leaf count after the move**: four times the readout leaves and the darts stay within a bound when they
were, since the move adds at most one readout leaf and removes four darts. -/
theorem wlpStep_leafCount (hI : StageInv K letters r) (h : wlpStep ops lk r d = some r') (hS : LeafShape r d)
    {B : ℕ} (hB : 4 * r.treeReadouts + r.graph.count ≤ B) : 4 * r'.treeReadouts + r'.graph.count ≤ B := by
  have h₁ := wlpStep_treeReadouts_le hI h hS
  have h₂ := (wlpStep_counts hI h hS).2.1
  omega

end SymPlGH.Paper.Section14Record

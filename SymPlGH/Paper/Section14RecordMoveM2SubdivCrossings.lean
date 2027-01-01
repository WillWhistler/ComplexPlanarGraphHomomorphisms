module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Move
public import SymPlGH.Paper.Section14RecordMoveM2AssemblyCounts

/-!
# The crossings and readouts of the subdivision of the contraction (Lemma 14.8, Lemma 14.23)

The subdivision (`m2Subdiv`) keeps the trees of the record but those of the three vertices of the contraction: the
merged tree before its normal form takes the place of the trees of `x` and `x'` (re-rooted),
and the tree of `z` hangs in the moved interval, unless it is a leg that ends nowhere
(`M2Run.m2Subdiv_trees_perm`). So the crossings of the trees after the subdivision are those of the record with the trees of
`x` and `x'` re-rooted, with the new crossing `K₀` over the node `Y` when the interval has a piece (`M2Run.m2Subdiv_crossings_split`,
`M2Run.m2Subdiv_crossingsKI_split`), and so are the readouts (`M2Run.m2Subdiv_readouts_split`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {st : OState Dt} {d : ℕ}

/-- **The trees of the subdivision and of the contraction differ only in the merged tree.** -/
theorem m2Subdiv_trees_core {rs rc : Record} (hs : m2Subdiv r d = some rs) (hc : m2Core r d = some rc) :
    rs.trees = m2Merge (intervalPieces (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 (r.m2Tx d) (r.m2Tx' d) ::
      rc.trees.tail ∧ rc.trees = (r.m2Nf d).1 :: rc.trees.tail := by
  unfold m2Subdiv at hs
  unfold m2Core at hc
  simp only [Option.some.injEq] at hs hc
  subst hs hc
  exact ⟨rfl, rfl⟩

/-- **The trees of the subdivision**, with the trees of `x` and `x'` and the tree of `z` when it is a leg that ends
nowhere, are the merged tree before its normal form and the trees of the record. -/
theorem M2Run.m2Subdiv_trees_perm (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) {rs : Record} (hs : m2Subdiv r d = some rs) :
    (rs.trees ++ [(r.treeAt (r.m2Ra d)).2, (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).2] ++ r.m2ZDead d).Perm
      (m2Merge (intervalPieces (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 (r.m2Tx d) (r.m2Tx' d) :: r.trees) := by
  classical
  obtain ⟨rc, hc⟩ : ∃ rc, m2Core r d = some rc := ⟨_, rfl⟩
  obtain ⟨e₁, e₂⟩ := m2Subdiv_trees_core hs hc
  have p₁ := R.trees_perm hu hI (M2RotAgree.refl r) hc
  rw [e₂] at p₁
  rw [e₁]
  refine perm_of_counts_m2a fun t => ?_
  have c₁ := p₁.count_eq t
  simp only [List.count_append, List.count_cons, List.count_nil, List.cons_append] at c₁ ⊢
  split_ifs at c₁ ⊢ <;> omega

/-- The crossings and readouts of the dead tree of `z`: none. -/
theorem m2ZDead_flatMap {α : Type} (f : RTree → List α) (hf : f (.equality .nil) = []) (r : Record) (d : ℕ) :
    (r.m2ZDead d).flatMap f = [] := by
  unfold Record.m2ZDead
  split_ifs with h
  · rw [eq_of_isEmptyEquality h]; simp [hf]
  · rfl

/-- **Data of the trees after the subdivision**: for a function of the trees additive over the merged tree (with
`extra` for the new crossing when the interval has a piece) and empty on the empty equality tensor, its values on the
trees after the subdivision, with those on the trees of `x` and `x'`, are `extra`, its values on the re-rooted trees
of `x` and `x'` and those on the trees of the record. -/
theorem M2Run.m2Subdiv_flatMap {α : Type} (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) {rs : Record} (hs : m2Subdiv r d = some rs) (f : RTree → List α)
    (extra : List α) (hf : f (.equality .nil) = [])
    (hM : f (m2Merge (intervalPieces (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 (r.m2Tx d) (r.m2Tx' d)) =
      extra ++ f (r.m2Tx d) ++ f (r.m2Tx' d)) :
    (rs.trees.flatMap f ++ f (r.treeAt (r.m2Ra d)).2 ++ f (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).2).Perm
      (extra ++ f (r.m2Tx d) ++ f (r.m2Tx' d) ++ r.trees.flatMap f) := by
  have p := (R.m2Subdiv_trees_perm hu hI hs).flatMap_right f
  simp only [List.flatMap_append, m2ZDead_flatMap f hf, List.append_nil, List.flatMap_cons, List.flatMap_nil,
    hM] at p
  simpa only [List.append_assoc] using p

/-- **The crossings after the subdivision**: those of the re-rooted record, and the new crossing `K₀` over the node `Y`
when the interval has a piece. -/
theorem M2Run.m2Subdiv_crossings_split (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) {rs : Record} (hs : m2Subdiv r d = some rs) :
    (rs.trees.flatMap RTree.crossingsKN ++ (r.treeAt (r.m2Ra d)).2.crossingsKN ++
        (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).2.crossingsKN).Perm
      ((if intervalPieces (r.m2Fz d) = [] then [] else [(2 * r.keyBound, (r.m2Wy d).2)]) ++
        (r.m2Tx d).crossingsKN ++ (r.m2Tx' d).crossingsKN ++ r.trees.flatMap RTree.crossingsKN) := by
  refine R.m2Subdiv_flatMap hu hI hs _ _ rfl ?_
  unfold m2Merge
  split_ifs <;> simp [m2Raw, RTree.crossingsKN, RForest.crossingsKN]

/-- **The crossings after the subdivision, with their inverse bits**: those of the re-rooted record, and the new
crossing `K₀`, not inverse, when the interval has a piece. -/
theorem M2Run.m2Subdiv_crossingsKI_split (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) {rs : Record} (hs : m2Subdiv r d = some rs) :
    (rs.trees.flatMap RTree.crossingsKI ++ (r.treeAt (r.m2Ra d)).2.crossingsKI ++
        (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).2.crossingsKI).Perm
      ((if intervalPieces (r.m2Fz d) = [] then [] else [(2 * r.keyBound, false)]) ++
        (r.m2Tx d).crossingsKI ++ (r.m2Tx' d).crossingsKI ++ r.trees.flatMap RTree.crossingsKI) := by
  refine R.m2Subdiv_flatMap hu hI hs _ _ rfl ?_
  unfold m2Merge
  split_ifs <;> simp [m2Raw, RTree.crossingsKI, RForest.crossingsKI]

/-- **The readouts after the subdivision** are those of the re-rooted record. -/
theorem M2Run.m2Subdiv_readouts_split (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) {rs : Record} (hs : m2Subdiv r d = some rs) :
    (rs.trees.flatMap RTree.readoutsKND ++ (r.treeAt (r.m2Ra d)).2.readoutsKND ++
        (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).2.readoutsKND).Perm
      ((r.m2Tx d).readoutsKND ++ (r.m2Tx' d).readoutsKND ++ r.trees.flatMap RTree.readoutsKND) := by
  have := R.m2Subdiv_flatMap hu hI hs RTree.readoutsKND [] rfl (by
    unfold m2Merge
    split_ifs <;> simp [m2Raw, RTree.readoutsKND, RForest.readoutsKND])
  simpa using this

end SymPlGH.Paper.Section14Record

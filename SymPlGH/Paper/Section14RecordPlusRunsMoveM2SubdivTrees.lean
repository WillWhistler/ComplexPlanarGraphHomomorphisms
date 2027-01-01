module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivView
public import SymPlGH.Paper.Section14RecordMoveM2SubdivCrossingsRelab

/-!
# The trees of the subdivision of the view (Lemma 14.8)

The subdivision reads the trees, the stretches and the dart code of a record; the view of the rotated record has
those of the record (`M2SameShape`), so the trees of the subdivision of the view are those of the subdivision of the
record, the node of the new crossing aside (`m2Subdiv_trees_shape`). So the crossings and the readouts of the
subdivision of the view are those of the re-rooted record, with the new crossing `K₀` when the interval has a piece
(`m2Subdiv_view_crossings`, `m2Subdiv_view_readouts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- The trees of the subdivision but the merged tree. -/
def Record.m2SubRest (r : Record) (d : ℕ) : List RTree :=
  let g := r.graph
  let z := r.m2z d
  let b := g.R z
  let rc := g.R (g.L z)
  let a := g.R (g.m2ra z)
  let keep := g.m2Keep z
  let rank := rankBelow keep
  let rest := r.vertexTrees.filter fun v => !(r.atVertex v.1 b || v.1 == z || r.atVertex v.1 rc)
  (rest.map fun v => (rank v.1, v.2)).map Prod.snd ++
    (((List.range g.count).filter fun i => keep i && g.shadedAt i).map fun i =>
      (rank i, r.stretchOf i ++ if i = a then r.m2Interval z else [])).flatMap fun s => s.2.map Prod.snd

theorem m2Subdiv_trees_eq {r rs : Record} {d : ℕ} (hs : m2Subdiv r d = some rs) :
    rs.trees = m2Merge (intervalPieces (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 (r.m2Tx d) (r.m2Tx' d) ::
      r.m2SubRest d := by
  unfold m2Subdiv at hs
  simp only [Option.some.injEq] at hs
  subst hs
  rfl

theorem M2SameShape.m2SubRest {r v : Record} (h : M2SameShape r v) (d : ℕ) : v.m2SubRest d = r.m2SubRest d := by
  unfold Record.m2SubRest
  rw [h.graph, h.vertexTrees, h.atVertex, h.m2z d, h.stretchOf, h.m2Interval]

/-- **The trees of the subdivision of a record of the same shape**: those of the subdivision of the record, but for
the node of the new crossing. -/
theorem m2Subdiv_trees_shape {r v rsr rsv : Record} {d : ℕ} (h : M2SameShape r v) (hr : m2Subdiv r d = some rsr)
    (hv : m2Subdiv v d = some rsv) :
    rsr.trees = m2Merge (intervalPieces (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 (r.m2Tx d) (r.m2Tx' d) ::
      r.m2SubRest d ∧
    rsv.trees = m2Merge (intervalPieces (r.m2Fz d)) (2 * r.keyBound) (v.m2Wy d).2 (r.m2Tx d) (r.m2Tx' d) ::
      r.m2SubRest d := by
  refine ⟨m2Subdiv_trees_eq hr, ?_⟩
  rw [m2Subdiv_trees_eq hv, h.m2SubRest, h.m2Fz, h.keyBound, h.m2Tx, h.m2Tx']

theorem M2SameShape.m2Relab_trees {r v : Record} (h : M2SameShape r v) (d : ℕ) :
    (v.m2Relab d).trees = (r.m2Relab d).trees := by
  unfold Record.trees Record.m2Relab
  simp only
  rw [h.vertexTrees, h.treeAt, h.m2Ra d, h.m2Tx d, h.graph, h.m2z d, h.m2Tx' d, h.stretches]

section Run

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r v rs : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **The crossings of the subdivision of the view**: those of the re-rooted record, with the new crossing `K₀` by
the node of the string of the pieces when the interval has a piece. -/
theorem M2Run.m2Subdiv_view_crossings (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) (h : M2SameShape r v) (hv : m2Subdiv v d = some rs) :
    (rs.trees.flatMap RTree.crossingsKN).Perm
      ((if intervalPieces (v.m2Fz d) = [] then [] else [(2 * v.keyBound, (v.m2Wy d).2)]) ++
        (v.m2Relab d).trees.flatMap RTree.crossingsKN) := by
  obtain ⟨rsr, hr⟩ := m2Subdiv_isSome r d
  obtain ⟨e₁, e₂⟩ := m2Subdiv_trees_shape h hr hv
  have p := R.m2Subdiv_crossings hu hI hr
  have hM : ∀ Y, (m2Merge (intervalPieces (r.m2Fz d)) (2 * r.keyBound) Y (r.m2Tx d) (r.m2Tx' d)).crossingsKN =
      (if intervalPieces (r.m2Fz d) = [] then [] else [(2 * r.keyBound, Y)]) ++ (r.m2Tx d).crossingsKN ++
        (r.m2Tx' d).crossingsKN := by
    intro Y
    unfold m2Merge
    split_ifs <;> simp [m2Raw, RTree.crossingsKN, RForest.crossingsKN]
  rw [e₁, List.flatMap_cons, hM] at p
  rw [e₂, List.flatMap_cons, hM, h.m2Fz, h.keyBound, h.m2Relab_trees]
  have q : ((r.m2Tx d).crossingsKN ++ ((r.m2Tx' d).crossingsKN ++ (r.m2SubRest d).flatMap RTree.crossingsKN)).Perm
      ((r.m2Relab d).trees.flatMap RTree.crossingsKN) := by
    have p' := p
    simp only [List.append_assoc] at p'
    exact (List.perm_append_left_iff _).mp p'
  simp only [List.append_assoc] at q ⊢
  exact q.append_left _

/-- **The crossings with their inverse bits of the subdivision of the view.** -/
theorem M2Run.m2Subdiv_view_crossingsKI (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) (h : M2SameShape r v) (hv : m2Subdiv v d = some rs) :
    (rs.trees.flatMap RTree.crossingsKI).Perm
      ((if intervalPieces (v.m2Fz d) = [] then [] else [(2 * v.keyBound, false)]) ++
        (v.m2Relab d).trees.flatMap RTree.crossingsKI) := by
  obtain ⟨rsr, hr⟩ := m2Subdiv_isSome r d
  obtain ⟨e₁, e₂⟩ := m2Subdiv_trees_shape h hr hv
  have p := R.m2Subdiv_crossingsKI hu hI hr
  have hM : ∀ Y, (m2Merge (intervalPieces (r.m2Fz d)) (2 * r.keyBound) Y (r.m2Tx d) (r.m2Tx' d)).crossingsKI =
      (if intervalPieces (r.m2Fz d) = [] then [] else [(2 * r.keyBound, false)]) ++ (r.m2Tx d).crossingsKI ++ (r.m2Tx' d).crossingsKI := by
    intro Y
    unfold m2Merge
    split_ifs <;> simp [m2Raw, RTree.crossingsKI, RForest.crossingsKI]
  rw [e₁, List.flatMap_cons, hM] at p
  rw [e₂, List.flatMap_cons, hM, h.m2Fz, h.keyBound, h.m2Relab_trees]
  have q : ((r.m2Tx d).crossingsKI ++ ((r.m2Tx' d).crossingsKI ++ (r.m2SubRest d).flatMap RTree.crossingsKI)).Perm
      ((r.m2Relab d).trees.flatMap RTree.crossingsKI) := by
    have p' := p
    simp only [List.append_assoc] at p'
    exact (List.perm_append_left_iff _).mp p'
  simp only [List.append_assoc] at q ⊢
  exact q.append_left _

/-- **The readouts of the subdivision of the view** are those of the re-rooted record. -/
theorem M2Run.m2Subdiv_view_readouts (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) (h : M2SameShape r v) (hv : m2Subdiv v d = some rs) :
    (rs.trees.flatMap RTree.readoutsKND).Perm ((v.m2Relab d).trees.flatMap RTree.readoutsKND) := by
  obtain ⟨rsr, hr⟩ := m2Subdiv_isSome r d
  obtain ⟨e₁, e₂⟩ := m2Subdiv_trees_shape h hr hv
  have p := R.m2Subdiv_readouts hu hI hr
  have hM : ∀ Y, (m2Merge (intervalPieces (r.m2Fz d)) (2 * r.keyBound) Y (r.m2Tx d) (r.m2Tx' d)).readoutsKND =
      (r.m2Tx d).readoutsKND ++ (r.m2Tx' d).readoutsKND := by
    intro Y
    unfold m2Merge
    split_ifs <;> simp [m2Raw, RTree.readoutsKND, RForest.readoutsKND]
  rw [e₁, List.flatMap_cons, hM] at p
  rw [e₂, List.flatMap_cons, hM, h.m2Relab_trees]
  exact p

end Run

end SymPlGH.Paper.Section14Record

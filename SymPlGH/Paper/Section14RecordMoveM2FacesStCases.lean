module

public import SymPlGH.Paper.Section14RecordMoveM2FacesUnique
public import SymPlGH.Paper.Section14RecordMoveM2Trees

/-!
# The steps of the normal form after the contraction (Lemma 14.8)

The steps that the items of the faces follow after the contraction (`Record.m2St`) are of four kinds
(`M2Run.m2St_cases`): an interval without a piece removes the two sides of the new crossing; a first neighbour that is
a leg ending nowhere removes the new crossing likewise; otherwise the new crossing is merged with a crossing at the
root of the re-rooted first neighbour, absorbed into a readout leaf there, or kept.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

theorem RTree.norm_of_vertexNormal {t : RTree} (h : t.VertexNormal) (s : WordProgram × ℕ) :
    t.norm s = (t, s, []) := by
  rcases h with h | h
  · exact RTree.norm_of_normal t s h
  · subst h; simp [RTree.norm, RForest.norm, RTree.collapse]

/-- The re-rooted first neighbour is in normal form or a leg that ends nowhere. -/
theorem M2Run.m2Tx_vnormal (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) : (r.m2Tx d).VertexNormal := by
  have hm : r.treeAt (r.m2Ra d) ∈ r.vertexTrees := by
    rw [← R.ra_enum]; exact (R.treeAt_mem hu _).1
  have hvn := hI.normal.1 _ hm
  unfold Record.m2Tx Record.rerootAt
  split
  · exact hvn
  · rename_i hne
    have hk := R.corner_in_ra hu hne
    rcases hvn with hn | hn
    · exact Or.inl (RTree.normal_rerootIn_corner _ _ _ _ hn hk)
    · change _ ∈ (r.treeAt (r.m2Ra d)).2.cornerNames at hk
      rw [hn] at hk; simp [RTree.cornerNames, RForest.cornerNames] at hk

/-- The re-rooted second neighbour is in normal form or a leg that ends nowhere. -/
theorem M2Run.m2Tx'_vnormal (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) : (r.m2Tx' d).VertexNormal := by
  have he : r.graph.R (r.graph.L (r.m2z d)) = (R.e (st.S.right (st.S.left R.x₀))).val := by
    rw [R.hR, R.hL, R.hx]; rfl
  have hm : r.treeAt (r.graph.R (r.graph.L (r.m2z d))) ∈ r.vertexTrees := by
    rw [he]; exact (R.treeAt_mem hu _).1
  have hvn := hI.normal.1 _ hm
  unfold Record.m2Tx' Record.rerootAt
  split
  · exact hvn
  · rename_i hne
    have hk := R.corner_in_rc hu hne
    rcases hvn with hn | hn
    · exact Or.inl (RTree.normal_rerootIn_corner _ _ _ _ hn hk)
    · rw [hn] at hk; simp [RTree.cornerNames, RForest.cornerNames] at hk

/-- **The steps for the items after the contraction.** -/
theorem M2Run.m2St_cases (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) :
    (intervalPieces (r.m2Fz d) = [] ∧ r.m2St d = [.stub (2 * r.keyBound) 0 false]) ∨
    (intervalPieces (r.m2Fz d) ≠ [] ∧ r.m2Tx d = .equality .nil ∧
      r.m2St d = [.stub (2 * r.keyBound) (r.m2Wy d).2 false]) ∨
    (intervalPieces (r.m2Fz d) ≠ [] ∧ (r.m2Tx d).Normal ∧
      (r.m2St d = [] ∨
       (∃ k₂ p₂ inv₂ c₂, r.m2Tx d = .crossing k₂ p₂ inv₂ c₂ ∧ r.m2St d =
          [.merge (2 * r.keyBound + 1) (2 * r.keyBound) k₂ (crossWord (r.m2Wy d).1 (r.m2Wy d).2 false).length
            (crossWord (r.m2Wy d).1 p₂ inv₂).length (mergeNodes (r.m2Wy d).1 (r.m2Wy d).2 false p₂ inv₂).1]) ∨
       (∃ kr k z dd, r.m2Tx d = .readout kr k z dd ∧ r.m2St d =
          [.absorb (2 * r.keyBound + 1) (2 * r.keyBound) kr (crossWord (r.m2Wy d).1 (r.m2Wy d).2 false).length
            ((r.m2Wy d).1.word z).length ((r.m2Wy d).1.length + 2)]))) := by
  have hvx : (r.m2Tx d).VertexNormal := R.m2Tx_vnormal hu hI
  have hvx' : (r.m2Tx' d).VertexNormal := R.m2Tx'_vnormal hu hI
  by_cases hps : intervalPieces (r.m2Fz d) = []
  · left
    refine ⟨hps, ?_⟩
    simp only [Record.m2St, Record.m2Nf, m2Steps, m2Merge, hps, if_true, RTree.norm, RForest.norm,
      RTree.norm_of_vertexNormal hvx, RTree.norm_of_vertexNormal hvx', List.append_nil]
  · right
    have hst : r.m2St d = (RTree.crossOn (2 * r.keyBound) (r.m2Wy d).2 false (r.m2Tx d)
        ((r.m2Wy d).1, 2 * r.keyBound + 1)).2.2 := by
      simp only [Record.m2St, Record.m2Nf, m2Steps, m2Merge, hps, if_false, m2Raw, RTree.norm, RForest.norm,
        RTree.norm_of_vertexNormal hvx, RTree.norm_of_vertexNormal hvx', List.append_nil, List.nil_append]
    rcases hvx with hn | he
    · right
      refine ⟨hps, hn, ?_⟩
      rw [hst]
      revert hn
      cases r.m2Tx d with
      | equality cs =>
        cases cs with
        | nil => intro hn; exact absurd hn.1 (by simp [RForest.length])
        | cons t rest => intro _; left; rfl
      | crossing k₂ p₂ inv₂ c₂ => intro _; right; left; exact ⟨k₂, p₂, inv₂, c₂, rfl, rfl⟩
      | readout kr k z dd => intro _; right; right; exact ⟨kr, k, z, dd, rfl, rfl⟩
      | corner c => intro _; left; rfl
    · left
      refine ⟨hps, he, ?_⟩
      rw [hst, he]
      rfl

end SymPlGH.Paper.Section14Record

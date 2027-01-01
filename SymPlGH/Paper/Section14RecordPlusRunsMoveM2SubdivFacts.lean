module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivShape
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivCore
public import SymPlGH.Paper.Section14RecordMoveM2FacesWRa
public import SymPlGH.Paper.Section14RecordMoveM2FacesDart
public import SymPlGH.Paper.Section14RecordMoveM2DenotesKeys
public import SymPlGH.Paper.Section14RecordMoveM2InvRunKeys

/-!
# The shape of the faces at the contraction, from the run of the contraction (Lemma 14.8)

At a record of the run where the contraction applies, the items of the moved interval keep their keys under the
re-rooting (`M2Run.relab_moved`): their keys are those of the moved interval, apart from the keys of the trees of `x`
and `x'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **The re-rooting keeps the items of the moved interval.** -/
theorem M2Run.relab_moved (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) :
    (intervalItems (r.m2Fz d)).map (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys)) =
      intervalItems (r.m2Fz d) := by
  obtain ⟨-, hza, hzc, -⟩ := R.vertexTrees_three hu
  have hz : r.treeAt (r.m2z d) ∈ r.vertexTrees := by rw [← R.hx]; exact (R.treeAt_mem hu _).1
  have hm : r.treeAt (r.m2Ra d) ∈ r.vertexTrees := by rw [← R.ra_enum]; exact (R.treeAt_mem hu _).1
  have he : r.graph.R (r.graph.L (r.m2z d)) = (R.e (st.S.right (st.S.left R.x₀))).val := by
    rw [R.hR, R.hL, R.hx]; rfl
  have hm' : r.treeAt (r.graph.R (r.graph.L (r.m2z d))) ∈ r.vertexTrees := by
    rw [he]; exact (R.treeAt_mem hu _).1
  conv_rhs => rw [← List.map_id (intervalItems (r.m2Fz d))]
  refine List.map_congr_left fun it hit => ?_
  obtain ⟨hIK, hlt⟩ := R.moved_keys hu it hit
  unfold relabel
  rw [if_neg]
  · rfl
  intro hmem
  rcases List.mem_append.mp hmem with h | h
  · rcases (rerootAt_keys_facts hI (r.m2Ra d)).2 _ h with ⟨-, h2⟩ | ⟨κ', hκ', he'⟩
    · omega
    · have hk : it.key = κ' := by omega
      rw [hk] at hIK
      exact vertex_keys_not_moved hI hz hm (Ne.symm hza) κ' hκ' hIK
  · rcases (rerootAt_keys_facts hI (r.graph.R (r.graph.L (r.m2z d)))).2 _ h with ⟨-, h2⟩ | ⟨κ', hκ', he'⟩
    · omega
    · have hk : it.key = κ' := by omega
      rw [hk] at hIK
      exact vertex_keys_not_moved hI hz hm' (Ne.symm hzc) κ' hκ' hIK

end SymPlGH.Paper.Section14Record

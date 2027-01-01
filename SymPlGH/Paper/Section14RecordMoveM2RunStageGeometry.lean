module

public import SymPlGH.Paper.Section14RecordMoveM2RunDen
public import SymPlGH.Paper.Section14RecordMoveM2DenotesKeys
public import SymPlGH.Paper.Section14RecordMoveM2DenotesRest

/-!
# The graph at the contraction, for the rotated record (Lemma 14.8 on records, proof of Lemma 14.23)

At a record of the run where the contraction applies, the state it describes gives the facts of the graph used by
the contraction with its cups: the face of `ra`, the trees of the vertices of `ra`, `R (L z)` and `z` (three distinct
entries, none of them among the other vertex trees), `R` an involution on the darts, `R z ≠ L z`, and the darts
`z`, `L z` and `ra` among the darts (`M2Run.stage_geometry`). A record that agrees with it but for the program, the
expressions, the forms and the contents (`M2RotAgree`), such as the rotated record of the contraction, has the same
facts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {st : OState Dt} {d : ℕ}

theorem M2RotAgree.m2Rest {r₁ : Record} (hA : M2RotAgree r r₁) (d : ℕ) : r₁.m2Rest d = r.m2Rest d := by
  unfold Record.m2Rest
  rw [hA.vertexTrees, hA.atVertex, hA.graph, hA.m2z]

/-- The tree found at a dart lies at the vertex of that dart, when some vertex tree does. -/
theorem atVertex_treeAt {j : ℕ} (h : ∃ v ∈ r.vertexTrees, r.atVertex v.1 j = true) :
    r.atVertex (r.treeAt j).1 j = true := by
  obtain ⟨v, hv, hj⟩ := h
  have hs : (r.vertexTrees.find? fun v => r.atVertex v.1 j).isSome := by
    rw [List.find?_isSome]; exact ⟨v, hv, hj⟩
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hs
  have := List.find?_some hu
  unfold Record.treeAt
  rw [hu, Option.getD_some]
  exact this

/-- **The graph at the contraction**: the face of `ra`, the trees of the vertices of `ra`, `R (L z)` and `z`, three
distinct entries and none of the other vertex trees, `R` an involution on the darts, `R z ≠ L z`, and `z`, `L z` and
`ra` among the darts. -/
theorem M2Run.geometry (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st) :
    (∃ f ∈ r.faces, r.m2Ra d ∈ f.1) ∧
    (∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.m2Ra d) = true) ∧
    (∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.graph.R (r.graph.L (r.m2z d))) = true) ∧
    r.treeAt (r.m2z d) ∈ r.vertexTrees ∧
    (r.treeAt (r.m2z d) ≠ r.treeAt (r.m2Ra d) ∧
      r.treeAt (r.m2z d) ≠ r.treeAt (r.graph.R (r.graph.L (r.m2z d)))) ∧
    r.treeAt (r.m2Ra d) ≠ r.treeAt (r.graph.R (r.graph.L (r.m2z d))) ∧
    (∀ v ∈ r.m2Rest d, v ≠ r.treeAt (r.m2Ra d) ∧ v ≠ r.treeAt (r.graph.R (r.graph.L (r.m2z d))) ∧
      v ≠ r.treeAt (r.m2z d)) ∧
    r.graph.R (r.m2z d) ≠ r.graph.L (r.m2z d) ∧
    (∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x) ∧
    r.m2z d < r.graph.count ∧ r.graph.L (r.m2z d) < r.graph.count ∧ r.m2Ra d < r.graph.count := by
  obtain ⟨hthree, hza, hzc, hac⟩ := R.vertexTrees_three hu
  have hx : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.m2Ra d) = true := hthree (r.graph.m2ra (r.m2z d)) (by simp)
  have hx' := hthree (r.graph.R (r.graph.L (r.m2z d))) (by simp)
  have hz₀ := hthree (r.m2z d) (by simp)
  have hra : r.m2Ra d = (R.e (st.S.left⁻¹ (st.S.right R.x₀))).val := by
    unfold Record.m2Ra; rw [← R.hx, m2ra_enum r.graph R.e R.hL R.hR]
  have hz : r.m2z d = (R.e R.x₀).val := R.hx.symm
  have hLz : r.graph.L (r.m2z d) = (R.e (st.S.left R.x₀)).val := by
    rw [hz, enum_left r.graph R.e R.hL]
  have hRz : r.graph.R (r.m2z d) = (R.e (st.S.right R.x₀)).val := by
    rw [hz, enum_right r.graph R.e R.hR]
  obtain ⟨hzm, hzroot⟩ := R.treeAt_z hu
  refine ⟨R.ra_face hu, hx, hx', hzm, ⟨hza, hzc⟩, hac, ?_, ?_, ?_, by rw [hz]; exact (R.e _).isLt,
    by rw [hLz]; exact (R.e _).isLt, by rw [hra]; exact (R.e _).isLt⟩
  · intro v hv
    simp only [Record.m2Rest, List.mem_filter, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hv
    obtain ⟨-, ⟨hb, hvz⟩, hvc⟩ := hv
    refine ⟨fun e => ?_, fun e => ?_, fun e => hvz (by rw [e]; exact hzroot)⟩
    · -- the tree of `ra` lies at the vertex of `b = R z`
      obtain ⟨u, hu', hyu, -, hroot, -⟩ := R.treeAt_spec hu (st.S.left⁻¹ (st.S.right R.x₀))
      have hraL : st.S.left.SameCycle (st.S.left⁻¹ (st.S.right R.x₀)) (st.S.right R.x₀) := ⟨1, by simp⟩
      have cyc : IsCycleList st.S.left⁻¹ (u.root :: u.ds) :=
        hu.records.vertCycle (u.root, u.ds) (List.mem_map.mpr ⟨u, hu', rfl⟩)
      have h₁ : st.S.left.SameCycle u.root (st.S.left⁻¹ (st.S.right R.x₀)) :=
        Equiv.Perm.sameCycle_inv.mp (cyc.sameCycle_of_mem List.mem_cons_self hyu)
      have hb' := (R.atVertex_iff hu hu' (st.S.right R.x₀)).mpr (uinv_mem_vert_of_sameCycle hu hu' (h₁.trans hraL))
      rw [hroot, ← hra, ← hRz, ← e] at hb'
      rw [hb'] at hb; exact Bool.noConfusion hb
    · have := atVertex_treeAt hx'
      rw [← e, hvc] at this; exact Bool.noConfusion this
  · rw [hRz, hLz]
    intro e
    have e' := R.e.injective (Fin.ext e)
    have hs : st.S.left.SameCycle R.x₀ (st.S.left R.x₀) := ⟨1, by simp⟩
    exact st.C.mate_at_differentVertex R.x₀ (e' ▸ hs)
  · intro x hx
    obtain ⟨y, rfl⟩ : ∃ y, (R.e y).val = x := ⟨R.e.symm ⟨x, hx⟩, by simp⟩
    rw [← enum_right r.graph R.e R.hR, ← enum_right r.graph R.e R.hR, st.C.pairInvolutive]
    exact ⟨(R.e _).isLt, rfl⟩

/-- **The graph at the contraction, for a record that agrees with the record of the run** but for the program, the
expressions, the forms and the contents. -/
theorem M2Run.geometry_of_agree (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st)
    {r₁ : Record} (hA : M2RotAgree r r₁) :
    (∃ f ∈ r₁.faces, r₁.m2Ra d ∈ f.1) ∧
    (∃ v ∈ r₁.vertexTrees, r₁.atVertex v.1 (r₁.m2Ra d) = true) ∧
    (∃ v ∈ r₁.vertexTrees, r₁.atVertex v.1 (r₁.graph.R (r₁.graph.L (r₁.m2z d))) = true) ∧
    r₁.treeAt (r₁.m2z d) ∈ r₁.vertexTrees ∧
    (r₁.treeAt (r₁.m2z d) ≠ r₁.treeAt (r₁.m2Ra d) ∧
      r₁.treeAt (r₁.m2z d) ≠ r₁.treeAt (r₁.graph.R (r₁.graph.L (r₁.m2z d)))) ∧
    r₁.treeAt (r₁.m2Ra d) ≠ r₁.treeAt (r₁.graph.R (r₁.graph.L (r₁.m2z d))) ∧
    (∀ v ∈ r₁.m2Rest d, v ≠ r₁.treeAt (r₁.m2Ra d) ∧ v ≠ r₁.treeAt (r₁.graph.R (r₁.graph.L (r₁.m2z d))) ∧
      v ≠ r₁.treeAt (r₁.m2z d)) ∧
    r₁.graph.R (r₁.m2z d) ≠ r₁.graph.L (r₁.m2z d) ∧
    (∀ x < r₁.graph.count, r₁.graph.R x < r₁.graph.count ∧ r₁.graph.R (r₁.graph.R x) = x) ∧
    r₁.m2z d < r₁.graph.count ∧ r₁.graph.L (r₁.m2z d) < r₁.graph.count ∧ r₁.m2Ra d < r₁.graph.count := by
  obtain ⟨⟨f, hf, hfa⟩, g₂, g₃, g₄, g₅, g₆, g₇, g₈, g₉, g₁₀, g₁₁, g₁₂⟩ := R.geometry hu
  have hfm : f.1 ∈ r₁.faces.map Prod.fst := by rw [hA.faces_darts]; exact List.mem_map_of_mem hf
  obtain ⟨f₁, hf₁, e₁⟩ := List.mem_map.mp hfm
  rw [hA.m2Rest, hA.m2Ra, hA.treeAt, hA.vertexTrees, hA.atVertex, hA.m2z, hA.graph]
  exact ⟨⟨f₁, hf₁, by rw [e₁]; exact hfa⟩, g₂, g₃, g₄, g₅, g₆, g₇, g₈, g₉, g₁₀, g₁₁, g₁₂⟩

end SymPlGH.Paper.Section14Record

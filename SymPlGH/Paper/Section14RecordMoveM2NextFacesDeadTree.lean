module

public import SymPlGH.Paper.Section14RecordMoveM2NextFacesLegless

/-!
# The tree of the first neighbour when it is a leg that ends nowhere (Lemma 14.8 with Lemma 14.23)

When the tree of `x` re-rooted at `ra` is the empty equality tensor, the tree of `x` in the clean state is the empty
COPY vertex rooted at `ra`, and in the normal form of the lift, its marks made trivial, it is the empty COPY vertex or,
when the marks were put at the corner after its root, a COPY vertex of three empty COPY vertices
(`M2Run.dead_X`).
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

/-- The empty COPY vertex with three empty COPY children. -/
def CTree.threeNil : CTree := .copy (.cons (.copy .nil) (.cons (.copy .nil) (.cons (.copy .nil) .nil)))

/-- **The tree of `x` as a leg that ends nowhere**, in the normal form of the lift with its marks made trivial. -/
theorem M2Run.dead_X (hu : UInv Kt letters decs PM st) (hc : st.Clean) (R : M2Run Kt K letters decs PM r nm d st)
    (htx : r.m2Tx d = .equality .nil) :
    ((st.liftAt R.c).m2X R.x₀).tree.stripMarks = .copy .nil ∨
      ((st.liftAt R.c).m2X R.x₀).tree.stripMarks = CTree.threeNil := by
  have hv₀ : ∀ w, st.C.faceColour (st.S.left w) = !st.C.faceColour w := fun w => st.C.colour_at_next_vertex w
  have hbx := R.black
  unfold OState.black at hbx
  have h₀ : st.C.faceColour R.x₀ = false := by
    have := hv₀ R.x₀; rw [hbx] at this
    revert this; cases st.C.faceColour R.x₀ <;> decide
  have hb₁ : st.C.faceColour (st.S.right R.x₀) = true := by rw [st.C.colourAcrossEdge, h₀]; rfl
  have hya : st.black (st.S.left⁻¹ (st.S.right R.x₀)) = true := by
    unfold OState.black
    have hli : st.S.left (st.S.left⁻¹ (st.S.right R.x₀)) = st.S.right R.x₀ := by simp
    rw [hli]; exact hb₁
  have inv := (OState.openInv_liftAt hu R.pieces R.spot).inv
  have mv := R.spot.m2At hu R.move R.away
  obtain ⟨va, hva, hrva, hXa⟩ := OState.m2X_spec inv mv R.black
  obtain ⟨ua, hua, rfl⟩ := List.mem_map.mp hva
  have hroot : ∀ w : VRec Dt, (if R.c ∈ w.ds then (⟨w.root, w.ds, st.liftTree w R.c⟩ : VRec Dt) else w).root =
      w.root := fun w => by split_ifs <;> rfl
  have hds : ∀ w : VRec Dt, (if R.c ∈ w.ds then (⟨w.root, w.ds, st.liftTree w R.c⟩ : VRec Dt) else w).ds =
      w.ds := fun w => by split_ifs <;> rfl
  have hyua : st.S.left⁻¹ (st.S.right R.x₀) ∈ ua.root :: ua.ds := by
    rw [hroot, hds] at hrva
    have cyc : IsCycleList st.S.left⁻¹ (ua.root :: ua.ds) :=
      hu.records.vertCycle (ua.root, ua.ds) (List.mem_map.mpr ⟨ua, hua, rfl⟩)
    have h₁ : st.S.left.SameCycle ua.root (st.S.right R.x₀) :=
      Equiv.Perm.sameCycle_inv.mp (cyc.sameCycle_of_mem List.mem_cons_self hrva)
    have hraL : st.S.left.SameCycle (st.S.left⁻¹ (st.S.right R.x₀)) (st.S.right R.x₀) := ⟨1, by simp⟩
    exact uinv_mem_vert_of_sameCycle hu hua (h₁.trans hraL.symm)
  obtain ⟨ub, hub, hyub, hMb⟩ := R.rerootAt_merged hu hya
  have e := uinv_vert_unique hu hub hua hyub hyua
  subst e
  have hea : r.m2Ra d = (R.e (st.S.left⁻¹ (st.S.right R.x₀))).val := by
    unfold Record.m2Ra
    rw [← R.hx, m2ra_enum r.graph R.e R.hL R.hR]
  have htx' : r.rerootAt r.keyBound (R.e (st.S.left⁻¹ (st.S.right R.x₀))) = .equality .nil := by
    rw [← hea]; exact htx
  rw [htx'] at hMb
  have hRHS := merged_nil_copy hMb
  by_cases he : ub.root = st.S.left⁻¹ (st.S.right R.x₀)
  · rw [if_pos he] at hRHS
    have hnil : ub.tree = .copy .nil :=
      CTree.eq_nil_of_fades (hc.2 ub hub) (hc.1.1 ub hub) (CTree.fades_of_fades_clean (by rw [hRHS]; trivial))
    have hnd : (ub.root :: ub.ds).Nodup := (hu.records.vertCycle (ub.root, ub.ds) (List.mem_map_of_mem hub)).2.1
    have hnot : st.S.left⁻¹ (st.S.right R.x₀) ∉ ub.ds := by rw [← he]; exact (List.nodup_cons.mp hnd).1
    rw [hXa]
    unfold VRec.reroot
    rw [if_neg (by rw [hds]; exact hnot)]
    by_cases hcu : R.c ∈ ub.ds
    · rw [if_pos hcu]
      show (st.liftTree ub R.c).stripMarks = _ ∨ (st.liftTree ub R.c).stripMarks = _
      unfold OState.liftTree
      split_ifs
      · right
        rw [hnil]
        simp [CTree.stripMarks, CTree.substAt, CForest.substAt, CTree.threeNil, markOne, markTwo]
      · left
        rw [hnil]
        simp [CTree.stripMarks, CTree.substAt, CForest.substAt]
    · rw [if_neg hcu, hnil]
      left
      simp [CTree.stripMarks, CTree.substAt, CForest.substAt]
  · rw [if_neg he] at hRHS
    exfalso
    have hnf : ¬ (CTree.leaf (st.cname ub.root)).Fades := fun h => by simp [CTree.Fades] at h
    exact CTree.not_fades_rerootIn _ _ _ hnf (by rw [hRHS]; trivial)

end SymPlGH.Paper.Section14Record

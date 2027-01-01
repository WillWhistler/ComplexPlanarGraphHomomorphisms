module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Subdiv
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivTrees
public import SymPlGH.Paper.Section14RecordMoveM2AssemblyCounts
public import SymPlGH.Paper.Section14RecordMoveM2FacesHead
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverReroot

/-!
# The re-rooting at the view of the rotated record (Lemma 14.8)

At a record of the run where the contraction applies, the trees of the two neighbours are distinct vertex trees with
distinct roots, the darts `ra` and `R (L z)` are corners of them when they are not their roots, and the keys are
distinct (`M2Run.m2RelabFacts`); the view of the rotated record has the trees and the dart code of the record, so the
same holds there (`M2SameShape.m2RelabFacts`). After the re-rooting the crossings are those before, with keys below
`2B` (`M2RelabFacts.cross_rel`), the readout leaves are those before (`M2RelabFacts.read_rel`), and the faces stay
covered (`faceCover_m2Relab`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

section Run

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **The facts of the re-rooting at a record of the run where the contraction applies.** -/
theorem M2Run.m2RelabFacts (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) : M2RelabFacts r d := by
  have hroots := R.fst_nodup hu
  obtain ⟨-, -, -, hxx⟩ := R.vertexTrees_three hu
  have hm : r.treeAt (r.m2Ra d) ∈ r.vertexTrees := by rw [← R.ra_enum]; exact (R.treeAt_mem hu _).1
  have he : r.graph.R (r.graph.L (r.m2z d)) = (R.e (st.S.right (st.S.left R.x₀))).val := by
    rw [R.hR, R.hL, R.hx]; rfl
  have hm' : r.treeAt (r.graph.R (r.graph.L (r.m2z d))) ∈ r.vertexTrees := by
    rw [he]; exact (R.treeAt_mem hu _).1
  refine ⟨hroots, hm, hm', fun e => hxx (eq_of_fst_eq hroots hm hm' e), fun h => R.corner_in_ra hu h,
    fun h => R.corner_in_rc hu h, hI.keysNodup⟩

end Run

/-- **The facts of the re-rooting go over to a record of the same shape.** -/
theorem M2SameShape.m2RelabFacts {r v : Record} (h : M2SameShape r v) {d : ℕ} (F : M2RelabFacts r d) :
    M2RelabFacts v d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h8⟩ := F
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.vertexTrees]; exact h1
  · rw [h.vertexTrees, h.treeAt, h.m2Ra]; exact h2
  · rw [h.vertexTrees, h.treeAt, h.graph, h.m2z]; exact h3
  · rw [h.treeAt, h.m2Ra, h.graph, h.m2z]; exact h4
  · rw [h.treeAt, h.m2Ra, h.graph]; exact h5
  · rw [h.treeAt, h.graph, h.m2z]; exact h6
  · rw [h.rtrees]; exact h8

section Facts

variable {r : Record} {d : ℕ} (F : M2RelabFacts r d)
include F

/-- **The crossings after the re-rooting**: those before, with the key moved below `2B`. -/
theorem M2RelabFacts.cross_rel {κ p : ℕ} (hc : (κ, p) ∈ Record.crossingItems (r.m2Relab d)) :
    (∃ κ₀, (κ₀, p) ∈ Record.crossingItems r) ∧ κ < 2 * r.keyBound := by
  unfold Record.crossingItems at hc ⊢
  rw [flatMap_crossingsKN] at hc
  obtain ⟨c, hc, e⟩ := List.mem_map.mp hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp (F.trees_cross.mem_iff.mp hc)
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hlt := F.crossKeys c₀ hc₀
  refine ⟨⟨c₀.1, ?_⟩, ?_⟩
  · rw [flatMap_crossingsKN]
    refine List.mem_map.mpr ⟨c₀, hc₀, ?_⟩
    unfold crossFlip; split_ifs <;> rfl
  · unfold crossFlip; split_ifs <;> (try simp only) <;> omega

/-- **The readout leaves after the re-rooting are those before.** -/
theorem M2RelabFacts.read_rel {κ p e : ℕ} :
    (κ, p, e) ∈ Record.readoutItems (r.m2Relab d) ↔ (κ, p, e) ∈ Record.readoutItems r :=
  F.trees_read.mem_iff

/-- **The re-rooting of the contraction keeps the cover of the faces.** -/
theorem faceCover_m2Relab {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} (hc : FaceCover Cat K r) :
    FaceCover Cat K (r.m2Relab d) :=
  faceCover_reroot (m2Relab_rerootItems F) hc

end Facts

end SymPlGH.Paper.Section14Record

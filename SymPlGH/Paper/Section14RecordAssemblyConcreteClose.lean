module

public import SymPlGH.Paper.Section14RecordStepInterface

/-!
# A record of the run without darts is closed

A record of the run (`Holds`) whose remaining graph has no dart is closed (`Record.isClosed_of_holds`): its corner
leaves and vertex trees are together half its darts, so it has no vertex tree; its stretches sit at darts, so it has
none; the open state it describes has no dart, so it has no unshaded inner face (every such face is a nonempty cycle
of darts), and its outer face has no dart and an empty reading. So it has the single face `([], [], root)` at the
content of its first face.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **A record of the run without darts is closed** at the content of its first face. -/
theorem Record.isClosed_of_holds {x : Input D} {r : Record} (h : Holds D K Kt letters decs PM x r)
    (h0 : r.graph.count = 0) : r.IsClosed (r.faces.headD ([], [], 0)).2.2 := by
  obtain ⟨hrun, -, -, -, -, -, -, hcr, -, nm, Dt, _, _, st, hden, hu, -⟩ := h
  have hv : r.vertexTrees = [] := by
    rw [h0] at hcr
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hs : r.stretches = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun s hs => ?_
    have := hrun.stretchesKeyed.2 s hs
    omega
  obtain ⟨e, -, -, -, -, -, -, -, outer, inner, hfaces, hO, ws, hperm, hF⟩ := hden.darts
  have hE : IsEmpty Dt := ⟨fun d => by have := (e d).isLt; omega⟩
  have hnil : ∀ l : List Dt, l = [] := fun l => by
    cases l with
    | nil => rfl
    | cons d _ => exact hE.elim d
  have hw : st.whites = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun w hw => ?_
    exact (hu.records.whiteCycle w.ds (List.mem_map_of_mem hw)).1.1 (hnil _)
  rw [hw] at hperm
  have hws : ws = [] := (List.Perm.nil_eq hperm.symm).symm
  rw [hws] at hF
  have hinner : inner = [] := List.forall₂_nil_right_iff.mp hF
  have hout₁ : outer.1 = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun i hi => ?_
    have := hrun.facesNodup.2.1 outer (by rw [hfaces]; exact List.mem_cons_self ..) i hi
    omega
  have hout₂ : outer.2.1 = [] := by
    rcases hO with ⟨ds₀, -, hfm⟩ | ⟨-, -, -, -, h₂, -⟩
    · have h₁ := hfm.1
      rw [hnil (dartsOf e outer.1)] at h₁
      exact List.forall₂_nil_left_iff.mp h₁
    · exact h₂
  refine ⟨h0, hv, hs, ?_⟩
  rw [hfaces, hinner]
  obtain ⟨o₁, o₂, o₃⟩ := outer
  simp only at hout₁ hout₂
  rw [hout₁, hout₂]
  rfl

end Instance

end SymPlGH.Paper.Section14Record

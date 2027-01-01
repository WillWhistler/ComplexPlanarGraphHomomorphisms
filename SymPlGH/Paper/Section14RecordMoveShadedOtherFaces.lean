module

public import SymPlGH.Paper.Section14RecordNormRuns
public import SymPlGH.Paper.Section14RecordMoveShadedFacesDelim

/-!
# The entries of the faces away from the bigon (Lemma 14.9, proof of Lemma 14.23)

A run of the contour of the tree of an end of a shaded bigon between two corners other than the corner that
receives the graft stays a run of the new tree after the graft, and the normal form makes it into a run of the
contour of the normal form which reads its legs with some sides of removed crossings deleted (`end_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **A run of the tree of an end between corners other than the graft corner, after the graft and the normal
form.** -/
theorem end_run (Kt : OpenKit) (T₀ g : RTree) (kP : ℕ) {c₁ c₂ : Option ℕ} {G : List RItem}
    (hD : Delim c₁ c₂ G T₀.citems) (h₁ : c₁ ≠ some kP) (h₂ : c₂ ≠ some kP) (s : WordProgram × ℕ)
    (hB : Backward s.1) (hb : (RTree.sbSubstCorner kP g T₀).NodesBelow s.1.length)
    (hk : ∀ κ ∈ (RTree.sbSubstCorner kP g T₀).keys, κ < s.2) (hf : (RTree.sbSubstCorner kP g T₀).ReadoutsFit s.1)
    (hnd : (RTree.sbSubstCorner kP g T₀).keys.Nodup) (nm : Naming) :
    ∃ G' G₀, G' ∈ contourRuns ((RTree.sbSubstCorner kP g T₀).norm s).1.citems ∧
      DelR ((RTree.sbSubstCorner kP g T₀).norm s).2.2 G G₀ ∧
      NormStep.applyAll ((RTree.sbSubstCorner kP g T₀).norm s).2.2 G = G' ∧
      readingLegs ((RTree.sbSubstCorner kP g T₀).norm s).2.1.1
        (normNaming ((RTree.sbSubstCorner kP g T₀).norm s).2.2 nm) G' = readingLegs s.1 nm G₀ := by
  have hD' : Delim c₁ c₂ G (RTree.sbSubstCorner kP g T₀).citems := by
    rw [RTree.citems_sbSubstCorner]
    exact hD.subst kP g.citems h₁ h₂
  have hm := hD'.mem_runs
  have hF := RTree.norm_runs Kt _ s hB hb hk hf hnd nm
  obtain ⟨i, hi, hGi⟩ := List.getElem_of_mem hm
  have hlen := hF.length_eq
  have hR := (List.forall₂_iff_get.mp hF).2 i hi (hlen ▸ hi)
  simp only [List.get_eq_getElem, hGi] at hR
  obtain ⟨G₀, h₁', h₂', h₃'⟩ := hR
  exact ⟨_, G₀, List.getElem_mem _, h₁', h₂', h₃'⟩

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivForms
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivPiecesRuns

/-!
# The subdivision keeps the invariant of the expansion (Lemma 14.8)

At a record of the run where the contraction applies, the face of `ra` of the view of the rotated record is cut at
the letter position of the cups between two items (`m2RotView_cutData`). The subdivision of the view keeps the runs of
the diagram, is covered by the catalogue (`m2Subdiv_covered`) and keeps the runs of the stored forms
(`m2Subdiv_formsRun`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section View

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The face of `ra` of the view is cut at the letter position of the cups between two items.** -/
theorem m2RotView_cutData {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {r : Record} {nm : Naming}
    {d : ℕ} (hM : M2Facts Kt K letters decs PM r nm d st) (hC : RunInvCore K (m2RotStage ops r d))
    (hK : K.DetachedLocal) :
    ∃ fa, ∃ hfa : fa < (r.m2RotView ops d).faces.length, (r.m2RotView ops d).m2Ra d ∈ ((r.m2RotView ops d).faces[fa]).1 ∧
      (∀ g (hg : g < (r.m2RotView ops d).faces.length), g ≠ fa →
        (r.m2RotView ops d).m2Ra d ∉ ((r.m2RotView ops d).faces[g]).1) ∧
      ∃ Pre Rest : List RItem, Record.faceReading ((r.m2RotView ops d).faces[fa]) = Pre ++ Rest ∧
        itemLetters (r.m2RotView ops d).program Pre = (r.m2RotView ops d).m2Pos d := by
  obtain ⟨fa, fW, A₀, B₀, F, cutS, cutA⟩ := m2RotView_slotFacts_cut ops hM hC hK
  set v := r.m2RotView ops d with hv
  have hraNot : ∀ g (hg : g < v.faces.length), g ≠ fa → v.m2Ra d ∉ (v.faces[g]).1 :=
    fun g hg hne h => hne (face_idx_unique F.disjoint hg F.hfa h F.raIn)
  refine ⟨fa, F.hfa, F.raIn, hraNot, ?_⟩
  by_cases heq : fa = fW
  · subst heq
    have hraV : v.m2Ra d ∈ A₀ ++ v.graph.R (v.graph.L (v.m2z d)) :: v.m2z d ::
        v.graph.L (v.graph.R (v.m2z d)) :: B₀ := by
      have h : v.m2Ra d ∈ (v.faces[fa]'F.hfa).1.filter (v.graph.m2Keep (v.m2z d)) :=
        List.mem_filter.mpr ⟨F.raIn, F.raKeep⟩
      rw [F.filterW] at h
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_cons.mp h with h | h
        · rw [h]; simp
        · simp [h]
    have hread := flatMap_cut_at F.nodupW hraV (faceItems (v.faces[fa]'F.hfa))
      (v.stretchItems (v.graph.R (v.m2Ra d))).length
    rw [← F.readW] at hread
    exact ⟨_, _, hread, cutS rfl⟩
  · have hread := flatMap_cut_at (F.nodupLen fa F.hfa).1 F.raIn (faceItems (v.faces[fa]'F.hfa))
      (v.stretchItems (v.graph.R (v.m2Ra d))).length
    rw [← faceReading_darts' _ (F.nodupLen fa F.hfa).1 (F.nodupLen fa F.hfa).2] at hread
    exact ⟨_, _, hread, cutA heq⟩

end View

section Plus

variable (Cat) (Kt : OpenKit) (K) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The subdivision keeps the invariant of the expansion** (Lemma 14.8). -/
theorem m2SubdivPlus_holds : M2SubdivPlus Cat Kt K letters decs PM ops := by
  intro Dt _ _ st r nm d facts hF hCat hNew hK hWL hOW hcv r₁ hcore hC₁ hC hCI hCF hCW hP rs hs
  have hIv := m2RotView_runInvCore ops hC
  obtain ⟨fa, hfa, hraIn, hraNot, Pre, Rest, hread, hpos⟩ := m2RotView_cutData ops facts hC hK
  refine ⟨?_, m2Subdiv_covered hs hcore hCat hK hIv hP.covered, ?_⟩
  · by_cases hps : intervalPieces ((r.m2RotView ops d).m2Fz d) = []
    · exact m2RotView_runs_bare ops facts hC hK hCat hNew hCI hP hs hps
    · exact m2RotView_runs_pieces ops facts hC hK hF hCat hNew (hWL _) (hOW _) hcore hC₁ hP.covered hCI hCW hcv hP hs
        hps
  · exact m2Subdiv_formsRun hs hcore hC₁ hIv hP hCI (hWL _) (hOW _) hCat hNew hK hfa hraIn hraNot hread hpos hCW hCF
      (fun q => m2RotView_sharedLeaf ops facts hC hK hs q)
      (m2RotView_cups_noShared ops facts hC hK hF hCat hNew (hWL _) (hOW _) hcore hC₁ hP.covered hCI hCW hcv hP hs hfa
        hraIn)

end Plus

end SymPlGH.Paper.Section14Record

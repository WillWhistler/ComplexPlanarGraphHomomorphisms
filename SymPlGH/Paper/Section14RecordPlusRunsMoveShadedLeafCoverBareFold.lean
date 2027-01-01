module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverOther
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedBareStart

/-!
# The face `W` through the normal forms of the shaded doubled leaf (proof of Lemma 14.23)

When the merged reading before the normal forms is the reading of `W` re-keyed, the face `W` with its old content and
the merged entries is one more face before the normal forms (`Record.slWx`). With the faces other than `W` the record
before the normal forms covers it (`slW₀x_cover`) and keeps the invariants of the steps (`Record.sl_stepInv_gen`);
along the two normal forms it stays covered, and after them it is the merged face of the record after the move with the
old content of `W` in place of the merged content (`Record.slS₁`, `shadedLeafOpAt_wCover`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

namespace Record

variable (r : Record) (d : ℕ)

/-- **The face `W` with the merged entries before the normal forms and its old content.** -/
def slWx : List ℕ × List (List RItem) × ℕ := (r.slDarts d, r.slMents₀ d, (r.slW d).2.2)

/-- The faces before the normal forms with the face `W` last. -/
def slPreX : List (List ℕ × List (List RItem) × ℕ) := r.slPreFaces d ++ [r.slWx d]

theorem slPreX_getD_pre {j : ℕ} (hj : j < (r.slPreFaces d).length) :
    (r.slPreX d).getD j ([], [], 0) = (r.slPreFaces d).getD j ([], [], 0) := by
  unfold slPreX
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj, ← List.getD_eq_getElem?_getD]

theorem slPreX_getD_last : (r.slPreX d).getD (r.slPreFaces d).length ([], [], 0) = r.slWx d := by
  unfold slPreX
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
  simp

theorem slPreX_length : (r.slPreX d).length = (r.slPreFaces d).length + 1 := by simp [slPreX]

variable {r d}

/-- **The record before the normal forms keeps the invariants of the steps**, for faces whose items lie below the
first fresh key. -/
theorem sl_stepInv_gen (hI : RunInv K r) (h : SLShape r d) {ws : WordProgram}
    (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
    (hws : ∃ more, ws = r.slProgram d ++ more) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) (hF : Cat.FlatCat) (hcov : r.Covered Cat K) (hRB : Backward ws)
    {L : List (List ℕ × List (List RItem) × ℕ)} (hitems : ∀ f ∈ L, ∀ its ∈ f.2.1, ∀ it ∈ its, it.key < (r.sbS₀ d).2) :
    Record.StepInv Cat K ({ r with program := ws } : Record) (treesState (r.slPreTrees d) (r.sbS₀ d)) L := by
  have h₀ := slW₀_stepInv (Cat := Cat) hI d h hcnt hws hCat hNew hK hF hcov hRB
  obtain ⟨m₀, hm₀⟩ := slProgram_sLL hI d
  obtain ⟨m₁, hm₁⟩ := hws
  obtain ⟨⟨mp, hmp⟩, -, -, -⟩ := Record.sb_sLL_spec hI d
  have hgrow : Record.ProgGrow r ({ r with program := ws } : Record) :=
    ⟨⟨mp ++ m₀ ++ m₁, by show ws = _; rw [hm₁, hm₀, hmp]; simp⟩, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r ({ r with program := ws } : Record) := ⟨hCat, hNew, hK, hI.growInv, hcov, hgrow⟩
  have hle : r.program.length ≤ (treesState (r.slPreTrees d) (r.sbS₀ d)).ws.length := by
    show r.program.length ≤ (r.sbParts d).sLL.2.length
    rw [hmp, List.length_append]; omega
  exact ⟨h₀.pre, h₀.backward, h₀.keysNd, h₀.crossLt, h₀.readLt, hitems,
    E.absent_withState hF hRB (fun c hc => (h₀.crossLt c hc).2) (fun c hc => (h₀.readLt c hc).2) hle⟩

end Record

section Pre

variable {r : Record} {d : ℕ} {ws : WordProgram} (hI : RunInv K r) (h : SLShape r d)
  (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
include hI h hcnt

/-- **The faces before the normal forms with the face `W` last are covered**, when the merged reading before the
normal forms is the reading of `W` re-keyed and the record before the move with the program `ws` is covered. -/
theorem slW₀x_cover (hFC : FaceCover Cat K ({ r with program := ws } : Record))
    (hread : Record.faceReading (r.slWx d) = (Record.faceReading (r.slW d)).map (r.slRR d))
    (hlt : faceOf r (r.graph.L d) < r.faces.length) :
    FaceCover Cat K (({ r with program := ws } : Record).withState (treesState (r.slPreTrees d) (r.sbS₀ d))
      (r.slPreX d)) := by
  set X := ({ r with program := ws } : Record).withState (treesState (r.slPreTrees d) (r.sbS₀ d)) (r.slPreX d) with hX
  have hW₀ := slW₀_cover (Cat := Cat) (K := K) (ws := ws) hI h hcnt hFC
  have hp : X.program = ws := rfl
  intro j hj
  have hj' : j < (r.slPreFaces d).length + 1 := by
    have : X.faces = r.slPreX d := rfl
    rw [this, Record.slPreX_length] at hj; exact hj
  by_cases hjp : j < (r.slPreFaces d).length
  · have hg : X.faces.getD j ([], [], 0) = (r.slW₀ d ws).faces.getD j ([], [], 0) := Record.slPreX_getD_pre r d hjp
    refine faceCoverAt_ofFace (r := r.slW₀ d ws) (r' := X) rfl hj
      (by show j < (r.slPreFaces d).length; exact hjp) (by rw [hg]) ?_ ?_ ?_ hW₀
    · unfold Record.faceContent; rw [hg]; rfl
    · unfold Record.faceContent; rw [hg]; rfl
    · intro q κ c sd hs _
      exact sideOcc_withState rfl hs
  · obtain rfl : j = (r.slPreFaces d).length := by omega
    have hg : X.faces.getD (r.slPreFaces d).length ([], [], 0) = r.slWx d := Record.slPreX_getD_last r d
    have hcont : Record.faceContent X (r.slPreFaces d).length =
        Record.faceContent ({ r with program := ws } : Record) (faceOf r (r.graph.L d)) := by
      unfold Record.faceContent; rw [hg]; rfl
    have eT : Record.nodeTagged Cat K X = Record.nodeTagged Cat K ({ r with program := ws } : Record) := by
      funext i; unfold Record.nodeTagged Record.exprLegs; rfl
    have eL : X.exprLegs K = ({ r with program := ws } : Record).exprLegs K := by
      funext i; unfold Record.exprLegs; rfl
    refine faceCoverAt_ofFaceMap (r := ({ r with program := ws } : Record)) hp (r.sbRrSlot d) hj hlt ?_
      (by rw [hcont, eT]) (by rw [hcont, eL]) ?_ hFC
    · unfold Record.readingSlots
      rw [hg]
      have hW : ({ r with program := ws } : Record).faces.getD (faceOf r (r.graph.L d)) ([], [], 0) = r.slW d := rfl
      rw [hW, hread, List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun it _ => ?_
      have hIL : Record.itemLen Cat X = Record.itemLen Cat ({ r with program := ws } : Record) := rfl
      rw [hIL, Record.slRR_eq_sbRR, r.sbRR_node d, List.map_map]
      refine List.map_congr_left fun k _ => ?_
      simp only [Function.comp, r.sbRrSlot_item d]
    · intro q κ c sd hs _
      exact ⟨_, _, sd, sideOcc_withState rfl (slW₀_sideOcc hI h hcnt hs), fun p _ => rfl⟩

end Pre

end SymPlGH.Paper.Section14Record

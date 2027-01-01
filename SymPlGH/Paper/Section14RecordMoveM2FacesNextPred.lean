module

public import SymPlGH.Paper.Section14RecordMoveM2FacesGlue
public import SymPlGH.Paper.Section14RecordMoveM2FacesWalk

/-!
# The dart before a dart in a face after the contraction (Lemma 14.8)

In the state after the contraction the face walk returns first to the surviving darts (`M2At.cut_face_firstReturn`).
So in a white face the dart before a surviving dart is the dart before it in the old walk, except before `L b`, where
the walk skipped the removed darts `rc` and `z`: there it is the dart before `rc` (`M2Run.next_pred`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Source.Permutation

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- The face walk keeps the colour of the face. -/
theorem faceColour_facePerm (st : OState Dt) (x : Dt) : st.C.faceColour (facePerm st.S x) = st.C.faceColour x := by
  show st.C.faceColour (st.S.left (st.S.right x)) = _
  rw [st.C.colour_at_next_vertex, st.C.colourAcrossEdge, Bool.not_not]

theorem faceColour_facePerm_inv (st : OState Dt) (x : Dt) :
    st.C.faceColour ((facePerm st.S)⁻¹ x) = st.C.faceColour x := by
  have := faceColour_facePerm st ((facePerm st.S)⁻¹ x)
  rw [show facePerm st.S ((facePerm st.S)⁻¹ x) = x by simp] at this
  exact this.symm

/-- **The dart before a surviving dart of a white face after the contraction.** -/
theorem M2Run.next_pred (R : M2Run Kt K letters decs PM r nm d st)
    (y : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart)
    (hw : st.C.faceColour ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y) = false) :
    (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag ((facePerm R.next.S)⁻¹ y) =
      if (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y = st.S.left (st.S.right R.x₀) then
        (facePerm st.S)⁻¹ (st.S.right (st.S.left R.x₀))
      else (facePerm st.S)⁻¹ ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y) := by
  have ret : FirstReturnOnEmbedding (facePerm st.S) (facePerm R.next.S) (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag :=
    R.move₁.cut_face_firstReturn ((st.liftAt R.c).m2Norm R.x₀).C
  have hinj : Function.Injective (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag := (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag.injective
  have walks := M2At.face_walks st.C R.move
  have hblk : st.C.faceColour (st.S.left R.x₀) = true := R.black
  have hb : st.C.faceColour (st.S.right R.x₀) = true := by
    rw [st.C.colourAcrossEdge]
    have := st.C.colour_at_next_vertex R.x₀
    rw [hblk] at this
    simpa using this.symm
  have hsurv : ∀ x, x ≠ R.x₀ → st.C.faceColour x = false → x ≠ st.S.right (st.S.left R.x₀) → ∃ a, (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag a = x := by
    intro x h₁ hcx h₄
    refine (R.move₁.cut_flag_iff ((st.liftAt R.c).m2Norm R.x₀).C x).2 ⟨h₁, fun e => ?_, fun e => ?_, h₄⟩
    · have e' : x = st.S.left R.x₀ := e
      rw [e', hblk] at hcx; exact absurd hcx (by decide)
    · have e' : x = st.S.right R.x₀ := e
      rw [e', hb] at hcx; exact absurd hcx (by decide)
  have hnot : ∀ x, (x = R.x₀ ∨ x = st.S.right (st.S.left R.x₀)) → ∀ o, (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag o ≠ x := by
    intro x hx o e
    have := (R.move₁.cut_flag_iff ((st.liftAt R.c).m2Norm R.x₀).C x).1 ⟨o, e⟩
    rcases hx with rfl | rfl
    · exact this.1 rfl
    · exact this.2.2.2 rfl
  have hfy := (R.move₁.cut_flag_iff ((st.liftAt R.c).m2Norm R.x₀).C ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)).1 ⟨y, rfl⟩
  split_ifs with hL
  · -- before `L b` the walk passed `rc` and `z`
    set x := (facePerm st.S)⁻¹ (st.S.right (st.S.left R.x₀)) with hx
    have hrcw : st.C.faceColour (st.S.right (st.S.left R.x₀)) = false := by
      have := faceColour_facePerm st (st.S.right (st.S.left R.x₀))
      rw [walks.2.2.1] at this
      have hx0 : st.C.faceColour R.x₀ = false := by
        have h2 := st.C.colour_at_next_vertex R.x₀
        rw [hblk] at h2
        simpa using h2
      rw [← this, hx0]
    have hxx : facePerm st.S x = st.S.right (st.S.left R.x₀) := by rw [hx]; simp
    obtain ⟨a, ha⟩ := hsurv x (fun e => by
        rw [e, walks.2.2.2] at hxx
        exact hfy.2.2.2 (hL.trans hxx))
      (by rw [hx, faceColour_facePerm_inv]; exact hrcw)
      (fun e => by
        have h1 : facePerm st.S (st.S.right (st.S.left R.x₀)) = st.S.right (st.S.left R.x₀) := by
          rw [← e]; exact e ▸ hxx
        rw [walks.2.2.1] at h1
        exact st.C.mate_at_differentVertex (st.S.left R.x₀) (by rw [← h1]; exact ⟨-1, by simp⟩))
    have hstep : facePerm R.next.S a = y :=
      firstReturn_eq_of_steps ret hinj (by rw [ha, hxx]) walks.2.2.1 (by rw [walks.2.2.2, hL])
        (hnot _ (Or.inr rfl)) (hnot _ (Or.inl rfl))
    rw [← hstep]; simpa using ha
  · set x := (facePerm st.S)⁻¹ ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y) with hx
    have hxx : facePerm st.S x = (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y := by rw [hx]; simp
    obtain ⟨a, ha⟩ := hsurv x (fun e => by rw [e, walks.2.2.2] at hxx; exact hL hxx.symm)
      (by rw [hx, faceColour_facePerm_inv]; exact hw)
      (fun e => by rw [e, walks.2.2.1] at hxx; exact hfy.1 hxx.symm)
    have hstep : facePerm R.next.S a = y := firstReturn_eq_of_step ret hinj (by rw [ha, hxx])
    rw [← hstep]; simpa using ha

end SymPlGH.Paper.Section14Record

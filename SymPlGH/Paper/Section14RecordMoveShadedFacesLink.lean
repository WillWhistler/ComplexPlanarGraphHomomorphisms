module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesState

/-!
# The opposite faces of the shaded bigon in the state before it (Lemma 14.9(a), proof of Lemma 14.23)

The two opposite faces `W₁`, `W₂` of the normal form for the black bigon of the lift are white faces of the state,
listed from other darts (`bbW_link`): at every labelling their maps read the maps of the state's white faces at their
readings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D] {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : PlaneMaps Kt.dim ℂ}

theorem pick_mem_of_ne {α : Type} {vs : List α} {p : α → Bool} {d : α} (h : pick vs p d ≠ d) : pick vs p d ∈ vs := by
  unfold pick at h ⊢
  cases e : vs.filter p with
  | nil => rw [e] at h; exact absurd rfl h
  | cons x xs =>
    have : x ∈ vs.filter p := by rw [e]; exact List.mem_cons_self
    simpa using (List.mem_filter.mp this).1

/-- A face record with darts is not the default record. -/
theorem ne_bbWDflt {w : WRec D} (h : w.ds ≠ []) : w ≠ OState.bbWDflt := fun e => h (by rw [e]; rfl)

/-- **The opposite face of a record of the normal form is a white face of the state, listed from another dart.** -/
theorem bbWs_link (st : OState D) (c e₀ : D) {w₀ : WRec D} (hw : w₀ ∈ (st.liftAt c).bbWs e₀) :
    ∃ w ∈ st.whites, ∃ j, w₀.ds = w.ds.rotate j ∧ ∀ ℓ : ℕ → ℕ,
      w₀.R ((itemLegs ((st.liftAt c).deco.reading w₀.ds)).map ℓ) =
        w.R ((itemLegs ((st.liftAt c).deco.reading w.ds)).map ℓ) := by
  obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hw
  refine ⟨w, hw', ?_⟩
  obtain ⟨j, hj⟩ := WRec.rotate_ds_eq (st.liftAt c).deco w (bbTurn (st.liftAt c).S e₀ w.ds)
  exact ⟨j, hj, fun ℓ => WRec.rotate_region (st.liftAt c).deco w _ ℓ⟩

variable {st : OState D} (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds]) {c : D}
  (spot : LiftSpot st ds c)

include hu hp spot in
/-- **The two opposite faces of the black bigon are white faces of the state**, listed from other darts, their maps
reading the maps of the state at every labelling. -/
theorem bbW_link (e₀ : D) {pl : BBPlan D} (dat : BBData ((st.liftAt c).bbNorm e₀) pl) :
    (∃ w ∈ st.whites, ∃ j, pl.w₁ :: pl.L₁ ++ [((st.liftAt c).bbNorm e₀).bbRe₁ pl] = w.ds.rotate j ∧
      ∀ ℓ : ℕ → ℕ, pl.R₁ ((itemLegs (((st.liftAt c).bbNorm e₀).deco.reading
        (pl.w₁ :: pl.L₁ ++ [((st.liftAt c).bbNorm e₀).bbRe₁ pl]))).map ℓ) =
          w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)) ∧
    (∃ w ∈ st.whites, ∃ j, pl.w₂ :: pl.L₂ ++ [((st.liftAt c).bbNorm e₀).bbRe₂ pl] = w.ds.rotate j ∧
      ∀ ℓ : ℕ → ℕ, pl.R₂ ((itemLegs (((st.liftAt c).bbNorm e₀).deco.reading
        (pl.w₂ :: pl.L₂ ++ [((st.liftAt c).bbNorm e₀).bbRe₂ pl]))).map ℓ) =
          w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)) := by
  have hW : ((st.liftAt c).bbNorm e₀).whites =
      (st.liftAt c).bbW₁ e₀ :: (st.liftAt c).bbW₂ e₀ :: (st.liftAt c).bbWRest₂ e₀ := rfl
  rw [dat.whites] at hW
  simp only [List.cons.injEq] at hW
  obtain ⟨h₁, h₂, -⟩ := hW
  have hdeco : ((st.liftAt c).bbNorm e₀).deco = (st.liftAt c).deco := rfl
  have hwhites : (st.liftAt c).whites = st.whites := rfl
  have fin : ∀ {w₀ : WRec D}, w₀ ∈ (st.liftAt c).bbWs e₀ → ∃ w ∈ st.whites, ∃ j, w₀.ds = w.ds.rotate j ∧
      ∀ ℓ : ℕ → ℕ, w₀.R ((itemLegs (((st.liftAt c).bbNorm e₀).deco.reading w₀.ds)).map ℓ) =
        w.R ((itemLegs (st.deco.reading w.ds)).map ℓ) := by
    intro w₀ hw₀
    obtain ⟨w, hw, j, hj, hR⟩ := bbWs_link st c e₀ hw₀
    refine ⟨w, hw, j, hj, fun ℓ => ?_⟩
    rw [hdeco, hR ℓ, spot.inner_reading hu hp hw]
  refine ⟨?_, ?_⟩
  · have hm : (st.liftAt c).bbW₁ e₀ ∈ (st.liftAt c).bbWs e₀ := pick_mem_of_ne (by
      show (st.liftAt c).bbW₁ e₀ ≠ _
      rw [← h₁]; exact ne_bbWDflt (by simp))
    rw [← h₁] at hm
    exact fin hm
  · have hm : (st.liftAt c).bbW₂ e₀ ∈ (st.liftAt c).bbWRest₁ e₀ := pick_mem_of_ne (by
      show (st.liftAt c).bbW₂ e₀ ≠ _
      rw [← h₂]; exact ne_bbWDflt (by simp))
    rw [← h₂] at hm
    exact fin (List.mem_filter.mp hm).1

end SymPlGH.Decision.Even.Open

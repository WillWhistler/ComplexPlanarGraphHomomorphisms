module

public import SymPlGH.Geometry.PlaneTreeRead

/-!
# Renaming the vertices of a plane tree code

Lemma 17.22.

A correct plane tree code stays correct when its vertices are renamed by a map that carries the far ends, the list of vertices and the legs (`planeTreeCorrectOn_rename`). The
walk steps and the cap order name only edges, so only the root changes. This transfers the
one-sorted code of `toOrdinaryCode` to the two-sorted vertex codes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Geometry

/-- A walk state with its vertices renamed. -/
def WalkState.rename (φ : VertexCode → VertexCode) (st : WalkState) : WalkState where
  stack := st.stack.map φ
  entered := st.entered.map φ
  legs := st.legs.map fun p => (p.1, φ p.2)
  downs := st.downs

section Rename

variable (φ : VertexCode → VertexCode) (S : VertexCode → Prop)
  (far₁ far₂ : ℕ → VertexCode → Option VertexCode)
  (hfar : ∀ e v, S v → far₂ e (φ v) = (far₁ e v).map φ)
  (hS : ∀ e v w, S v → far₁ e v = some w → S w)

include hfar hS in
/-- A walk step commutes with renaming. -/
theorem walkStepOn_rename (st : WalkState) (hst : ∀ v ∈ st.stack, S v) (step : WalkStep) :
    walkStepOn far₂ (st.rename φ) step = (walkStepOn far₁ st step).map (WalkState.rename φ) ∧
      ∀ st', walkStepOn far₁ st step = some st' → ∀ v ∈ st'.stack, S v := by
  obtain ⟨tag, e⟩ := step
  obtain ⟨stack, entered, legs, downs⟩ := st
  rcases tag with _ | _ | _ | tag
  · cases stack with
    | nil => simp [walkStepOn, WalkState.rename]
    | cons v rest =>
      have hv : S v := hst v (by simp)
      simp only [walkStepOn, WalkState.rename, List.map_cons]
      rw [hfar e v hv]
      cases h : far₁ e v with
      | none => simp
      | some w =>
        refine ⟨by simp [WalkState.rename], ?_⟩
        intro st' hst'
        simp only [Option.map_some, Option.some.injEq] at hst'
        subst hst'
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact hS e v x hv h
        · exact hv
        · exact hst x (by simp [hx])
  · cases stack with
    | nil => simp [walkStepOn, WalkState.rename]
    | cons a rest =>
      cases rest with
      | nil => simp [walkStepOn, WalkState.rename]
      | cons b rest =>
        refine ⟨by simp [walkStepOn, WalkState.rename], ?_⟩
        intro st' hst'
        simp only [walkStepOn, Option.some.injEq] at hst'
        subst hst'
        intro x hx
        exact hst x (by simp_all)
  · cases stack with
    | nil => simp [walkStepOn, WalkState.rename]
    | cons v rest =>
      have hv : S v := hst v (by simp)
      simp only [walkStepOn, WalkState.rename, List.map_cons]
      rw [hfar e v hv]
      cases h : far₁ e v with
      | none => simp
      | some w =>
        refine ⟨by simp [WalkState.rename], ?_⟩
        intro st' hst'
        simp only [Option.map_some, Option.some.injEq] at hst'
        subst hst'
        exact hst
  · simp [walkStepOn, WalkState.rename]

include hfar hS in
/-- A walk run commutes with renaming. -/
theorem walkRunOn_rename : ∀ (steps : List WalkStep) (st : WalkState), (∀ v ∈ st.stack, S v) →
    walkRunOn far₂ (st.rename φ) steps = (walkRunOn far₁ st steps).map (WalkState.rename φ)
  | [], _, _ => rfl
  | step :: rest, st, hst => by
    obtain ⟨h1, h2⟩ := walkStepOn_rename φ S far₁ far₂ hfar hS st hst step
    simp only [walkRunOn, h1]
    cases h : walkStepOn far₁ st step with
    | none => rfl
    | some st' =>
      simp only [Option.map_some, Option.bind_some]
      exact walkRunOn_rename rest st' (h2 st' h)

end Rename

/-- A cap step commutes with mapping the second components. -/
theorem capStep_map_snd (f : VertexCode → VertexCode) (word : List (ℕ × VertexCode)) (e : ℕ) :
    capStep (word.map fun p => (p.1, f p.2)) e =
      (capStep word e).map (List.map fun p => (p.1, f p.2)) := by
  unfold capStep
  simp only [List.findIdx_map, Function.comp_def, List.getElem?_map, List.length_map]
  cases word[List.findIdx (fun x => decide (x.1 = e)) word + 1]? with
  | none => rfl
  | some x =>
    simp only [Option.map_some]
    split_ifs <;> simp [List.eraseIdx_map]

/-- A cap run commutes with mapping the second components. -/
theorem capRun_map_snd (f : VertexCode → VertexCode) :
    ∀ (word : List (ℕ × VertexCode)) (caps : List ℕ),
      capRun (word.map fun p => (p.1, f p.2)) caps =
        (capRun word caps).map (List.map fun p => (p.1, f p.2))
  | _, [] => rfl
  | word, e :: rest => by
    simp only [capRun, capStep_map_snd]
    cases capStep word e with
    | none => rfl
    | some w => exact capRun_map_snd f w rest

/-- **Renaming vertices keeps a plane tree code correct.** -/
theorem planeTreeCorrectOn_rename (φ : VertexCode → VertexCode)
    (S : VertexCode → Prop) (far₁ far₂ : ℕ → VertexCode → Option VertexCode)
    (hfar : ∀ e v, S v → far₂ e (φ v) = (far₁ e v).map φ)
    (hS : ∀ e v w, S v → far₁ e v = some w → S w)
    (verts₁ verts₂ : List VertexCode) (hverts : verts₂.Perm (verts₁.map φ)) (E : ℕ)
    (legs₁ legs₂ : ℕ → List (ℕ × VertexCode))
    (hlegs : ∀ e < E, (legs₂ e).Perm ((legs₁ e).map fun p => (p.1, φ p.2)))
    (code : PlaneTreeCode) (hroot : S code.1)
    (hc : PlaneTreeCorrectOn far₁ verts₁ E legs₁ code) :
    PlaneTreeCorrectOn far₂ verts₂ E legs₂ (φ code.1, code.2) := by
  have hrun : walkRunOn far₂ (WalkState.init (φ code.1)) code.2.1 =
      (walkRunOn far₁ (WalkState.init code.1) code.2.1).map (WalkState.rename φ) := by
    have := walkRunOn_rename φ S far₁ far₂ hfar hS code.2.1 (WalkState.init code.1)
      (by simp [WalkState.init, hroot])
    simpa [WalkState.rename, WalkState.init] using this
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hc.replays
  have hall : ∀ st₂, walkRunOn far₂ (WalkState.init (φ code.1)) code.2.1 = some st₂ →
      st₂ = st.rename φ := by
    intro st₂ h
    rw [hrun, hst] at h
    exact (Option.some.inj h).symm
  refine ⟨by rw [hrun, hst]; rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> intro st₂ h <;> rw [hall st₂ h]
  · simp [WalkState.rename, hc.returns st hst]
  · exact ((hc.entered st hst).map φ).trans hverts.symm
  · exact hc.downs_nodup st hst
  · refine ((hc.legs st hst).map _).trans ?_
    simp only [WalkState.rename, List.map_flatMap]
    apply perm_flatMap_of_perm
    intro e he
    exact (hlegs e (List.mem_range.mp (List.mem_filter.mp he).1)).symm
  · simp only [WalkState.rename]
    rw [capRun_map_snd, hc.caps st hst]
    rfl

end SymPlGH.Geometry

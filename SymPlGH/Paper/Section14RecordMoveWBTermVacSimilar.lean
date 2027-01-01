module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacDiskCap
public import SymPlGH.Paper.Section14OpenUnmarkedCleanSteps
public import SymPlGH.Paper.Section14RecordMoveWBTermVacCanonNames

/-!
# Another map of the disk, on the canonical cleaned state (proof of Theorem 14.10)

Putting another map on an inner white face (`OState.withDisk`) changes, in the canonical cleaned state, only the
capped map of that face; when the two capped maps agree on the valid assignments of its reading, the two canonical
cleaned states are similar (`vac_canon_withDisk_similar`).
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

/-- **Another map of the disk keeps the canonical cleaned state up to similarity**, when the two capped maps agree on
the valid assignments of the reading of the disk. -/
theorem vac_canon_withDisk_similar {s : OState D} (inv : StateInv Kt letters decs PM s)
    (hu : UInv Kt letters decs PM (s.canon Kt)) {Ld : List D} {R R' : List ℕ → ℂ}
    (hw : (⟨Ld, R⟩ : WRec D) ∈ s.whites)
    (hR : ∀ l, Valid Kt.dim ((itemLegs ((s.canon Kt).deco.reading Ld)).map (s.canon Kt).ltr) l →
      ghostCapMap (fun n => Kt.dim (s.strip.ltr n).1) s.strip.ghostList (itemLegs (s.strip.deco.reading Ld))
        (itemLegs (s.strip.canonBase.deco.reading Ld)) R l =
      ghostCapMap (fun n => Kt.dim (s.strip.ltr n).1) s.strip.ghostList (itemLegs (s.strip.deco.reading Ld))
        (itemLegs (s.strip.canonBase.deco.reading Ld)) R' l) :
    (s.canon Kt).Similar Kt.dim ((s.withDisk Ld R').canon Kt) := by
  refine
    { base := rfl
      verts := List.Perm.refl _
      blacks := List.Perm.refl _
      pieces := rfl
      cname := rfl
      seg := fun _ _ => rfl
      fringes := rfl
      ltr := rfl
      legs := List.Perm.refl _
      corners := List.Perm.refl _
      white := fun L hL => uinv_face_white hu hL
      outer := fun _ _ => rfl
      whites := ⟨((s.withDisk Ld R').canon Kt).whites, List.Perm.refl _, ?_⟩ }
  show List.Forall₂ _ (s.whites.map _) ((s.whites.map fun w => if w.ds = Ld then (⟨Ld, R'⟩ : WRec D) else w).map _)
  rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun w hw' => ?_
  by_cases hd : w.ds = Ld
  · have hwR : w = ⟨Ld, R⟩ := by
      have hne : Ld ≠ [] := (inv.records.whiteCycle Ld (List.mem_map_of_mem hw)).1.ne_nil
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil Ld hne
      exact inv.white_eq_of_mem hw' hw (by rw [hd]; exact hx) hx
    subst hwR
    simp only [Function.comp_apply, ↓reduceIte]
    exact ⟨trivial, fun l hl => hR l hl⟩
  · simp only [Function.comp_apply, hd, ↓reduceIte]
    exact ⟨trivial, fun _ _ => rfl⟩

/-- **The vacuum step read by names forgets the map of the disk**: it reads `Φ` there. So the step on the canonical
cleaned state with another map of the disk is similar to the step on the canonical cleaned state. -/
theorem vac_vacExitN_withDisk_similar {s : OState D} (inv : StateInv Kt letters decs PM s)
    (hu : UInv Kt letters decs PM (s.canon Kt)) {Ld : List D} {R R' : List ℕ → ℂ}
    (hw : (⟨Ld, R⟩ : WRec D) ∈ s.whites) (pre post : List (VRec D)) (v₀ : D) (ds : List D) (T₀ : CTree) (r : D)
    (M : Letter) (a₁ a₂ : ℕ) (Φ : List ℕ → ℕ → ℂ) (vac : Letter → ℕ → ℂ)
    (h₁ : a₁ ∈ itemLegs (((s.canon Kt).vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading Ld)) :
    ((s.canon Kt).vacExitN pre post v₀ ds T₀ r M a₁ a₂ Φ vac).Similar Kt.dim
      (((s.withDisk Ld R').canon Kt).vacExitN pre post v₀ ds T₀ r M a₁ a₂ Φ vac) := by
  refine
    { base := rfl
      verts := List.Perm.refl _
      blacks := List.Perm.refl _
      pieces := rfl
      cname := rfl
      seg := fun _ _ => rfl
      fringes := rfl
      ltr := rfl
      legs := List.Perm.refl _
      corners := List.Perm.refl _
      white := fun L hL => ?_
      outer := fun _ _ => rfl
      whites := ⟨(((s.withDisk Ld R').canon Kt).vacExitN pre post v₀ ds T₀ r M a₁ a₂ Φ vac).whites,
        List.Perm.refl _, ?_⟩ }
  · have e : ((s.canon Kt).vacExitN pre post v₀ ds T₀ r M a₁ a₂ Φ vac).whites.map (·.ds) =
        (s.canon Kt).whites.map (·.ds) := by
      simp only [OState.vacExitN, List.map_map, Function.comp_def]
    rw [e] at hL
    exact uinv_face_white hu hL
  · show List.Forall₂ _ ((s.whites.map _).map _)
      (((s.whites.map fun w => if w.ds = Ld then (⟨Ld, R'⟩ : WRec D) else w).map _).map _)
    rw [List.map_map, List.map_map, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun w hw' => ?_
    by_cases hd : w.ds = Ld
    · have hwR : w = ⟨Ld, R⟩ := by
        have hne : Ld ≠ [] := (inv.records.whiteCycle Ld (List.mem_map_of_mem hw)).1.ne_nil
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil Ld hne
        exact inv.white_eq_of_mem hw' hw (by rw [hd]; exact hx) hx
      subst hwR
      simp only [Function.comp_apply, ↓reduceIte]
      refine ⟨trivial, fun l _ => ?_⟩
      have h₁' : a₁ ∈ itemLegs ((((s.withDisk Ld R').canon Kt).vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading Ld) :=
        h₁
      simp only [vacMapN, h₁, h₁', ↓reduceIte]
      rfl
    · simp only [Function.comp_apply, hd, ↓reduceIte]
      exact ⟨trivial, fun _ _ => rfl⟩

end SymPlGH.Decision.Even.Open

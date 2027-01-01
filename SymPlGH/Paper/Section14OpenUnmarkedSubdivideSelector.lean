module

public import SymPlGH.Paper.Section14OpenUnmarkedSubdivideEuler
public import SymPlGH.Paper.Section14OpenUnmarkedLiftInv

/-!
# The selector data of the subdivided state (proof of Lemma 14.11)

Subdividing the edge of a dart `a` of the outer face of an unmarked state gives a map with the data of the open
selector and no protected vertex (`OState.subdivide_sel`): the outer face is the old outer face with `q₁`, `q₂`
after `a`, one white cycle of the face walk; every dart is connected to it, since the path `a, p₁, q₁, p₂, q₂, b`
joins the ends of the subdivided edge (`Subdivide.connected_inl`); and the map is plane
(`Subdivide.planarEulerMeasure_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked

variable {D : Type} [Fintype D] [DecidableEq D]

namespace Subdivide

variable {S : PermutationSystem D} (C : S.CheckerboardColouring) (a : D)

theorem connected_left (z : D ⊕ Fin 4) : (map C a).Connected z ((map C a).left z) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

theorem connected_right (z : D ⊕ Fin 4) : (map C a).Connected z ((map C a).right z) :=
  Relation.EqvGen.rel _ _ (Or.inr rfl)

/-- Every new dart is connected to `a`. -/
theorem connected_new (i : Fin 4) : (map C a).Connected (.inr i) (.inl a) := by
  have h₀ : (map C a).Connected (.inr 0) (.inl a) := by
    have := connected_right C a (.inr 0); rwa [right_inr0] at this
  have h₁ : (map C a).Connected (.inr 1) (.inr 0) := connected_left C a (.inr 1)
  have h₂ : (map C a).Connected (.inr 2) (.inr 1) := by
    have := connected_right C a (.inr 2); rwa [right_inr2] at this
  have h₃ : (map C a).Connected (.inr 3) (.inr 2) := connected_left C a (.inr 3)
  fin_cases i
  · exact h₀
  · exact h₁.trans _ _ _ h₀
  · exact h₂.trans _ _ _ (h₁.trans _ _ _ h₀)
  · exact h₃.trans _ _ _ (h₂.trans _ _ _ (h₁.trans _ _ _ h₀))

/-- The two ends of the subdivided edge stay connected, through the new path. -/
theorem connected_a_b : (map C a).Connected (.inl a) (.inl (S.right a)) := by
  have := connected_right C a (.inr 3)
  rw [right_inr3] at this
  exact (connected_new C a 3).symm.trans _ _ _ this

/-- **Connectivity transported to the subdivided map.** -/
theorem connected_inl {x y : D} (h : S.Connected x y) : (map C a).Connected (.inl x) (.inl y) := by
  induction h with
  | rel x y step =>
    rcases step with step | step
    · change S.left x = y at step
      subst step
      exact connected_left C a (.inl x)
    · change S.right x = y at step
      subst step
      by_cases h₁ : x = a
      · subst h₁; exact connected_a_b C x
      · by_cases h₂ : x = S.right a
        · subst h₂
          rw [C.pairInvolutive a]
          exact (connected_a_b C a).symm
        · have := connected_right C a (.inl x)
          rwa [right_inl C a h₁ h₂] at this
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ first second => exact first.trans _ _ _ second

end Subdivide

namespace OState

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {st : OState D} (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds]) {a : D}
  (ha : a ∈ ds)

include hu hp ha

theorem subdivide_outerP_iff (z : D ⊕ Fin 4) :
    (st.subdivide a).OuterP z ↔ z ∈ Subdivide.insAfter (.inl a) [.inr 1, .inr 3] (ds.map .inl) := by
  have e : (st.subdivide a).pieces = [.face (Subdivide.insAfter (.inl a) [.inr 1, .inr 3] (ds.map .inl))] := by
    show st.pieces.map (OState.subPiece a) = _
    rw [hp]; rfl
  unfold OState.OuterP OuterListed
  rw [e]
  simp [facePieces]

/-- The outer face of the subdivided state is a cycle of its face walk. -/
theorem subdivide_outer_cycle :
    IsCycleList (facePerm (st.subdivide a).S) (Subdivide.insAfter (.inl a) [.inr 1, .inr 3] (ds.map .inl)) := by
  have hcyc := uinv_outer_cycle hu hp
  have hb : ∀ z ∈ ds, z ≠ st.S.right a := fun z hz e => by
    have h₁ := uinv_outer_white hu hp hz
    rw [e, st.C.colourAcrossEdge, uinv_outer_white hu hp ha] at h₁
    cases h₁
  exact hcyc.insAfter Sum.inl Subdivide.inl_injective ha (by simp) (fun _ => Sum.inl_ne_inr)
    (fun _ => Sum.inl_ne_inr) (fun z hz hza => Subdivide.face_inl st.C a hza (hb z hz))
    (Subdivide.face_a st.C a) (Subdivide.face_inr1 st.C a) (Subdivide.face_inr3 st.C a)

/-- **The selector data of the subdivided state**, with no protected vertex. -/
theorem subdivide_sel :
    OpenSelectorData (st.subdivide a).S (st.subdivide a).C (st.subdivide a).OuterP (fun _ => False) := by
  have hout := subdivide_outer_cycle hu hp ha
  have hiff := subdivide_outerP_iff hu hp ha
  have hwa := uinv_outer_white hu hp ha
  refine ⟨fun d => ?_, fun d hd => ?_, fun d => ?_, fun d e hd he _ => ?_, fun _ => Iff.rfl,
    fun _ h => h.elim, fun _ _ _ h => h.elim, ?_⟩
  · rw [hiff, hiff]
    constructor
    · intro h
      have := hout.inv_apply_mem h
      rwa [show (facePerm (st.subdivide a).S)⁻¹ (facePerm (st.subdivide a).S d) = d from
        (facePerm (st.subdivide a).S).symm_apply_apply d] at this
    · exact fun h => hout.apply_mem h
  · rw [hiff] at hd
    rcases Subdivide.mem_insAfter.mp hd with hd | ⟨-, hd⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hd
      exact uinv_outer_white hu hp hz
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;>
        simpa [OState.subdivide, Subdivide.colouring, Subdivide.colour] using hwa
  · have ha' : (st.subdivide a).OuterP (.inl a) :=
      (hiff _).mpr (Subdivide.mem_insAfter.mpr (.inl (List.mem_map_of_mem ha)))
    rcases d with x | i
    · obtain ⟨e, hc, he⟩ := hu.sel.outerExists x
      have he' : e ∈ ds := by
        obtain ⟨L, hL, heL⟩ := he
        rw [hp] at hL
        simp only [facePieces, List.mem_singleton] at hL
        exact hL ▸ heL
      exact ⟨.inl e, Subdivide.connected_inl st.C a hc,
        (hiff _).mpr (Subdivide.mem_insAfter.mpr (.inl (List.mem_map_of_mem he')))⟩
    · exact ⟨.inl a, Subdivide.connected_new st.C a i, ha'⟩
  · rw [hiff] at hd he
    exact hout.sameCycle_of_mem hd he
  · exact (Subdivide.planarEulerMeasure_map st.C a).trans hu.sel.plane

/-- **The selector data of the subdivided state** with any corner names `c`, `c + 1` at the new vertices: the map, the
colouring and the pieces do not depend on them. -/
theorem subdivide_sel_at (c : ℕ) :
    OpenSelectorData (st.subdivide a c).S (st.subdivide a c).C (st.subdivide a c).OuterP (fun _ => False) :=
  subdivide_sel hu hp ha

end OState

end SymPlGH.Decision.Even.Open

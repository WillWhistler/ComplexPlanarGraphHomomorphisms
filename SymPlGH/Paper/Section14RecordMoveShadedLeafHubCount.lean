module

public import SymPlGH.Paper.Section14RecordMoveShadedEndCount
public import SymPlGH.Paper.Section14RecordMoveShadedLeafHub
public import SymPlGH.Paper.Section14RecordMoveShadedLeafShape

/-!
# The graft corner of the hub (proof of Lemma 14.23)

Away from the final digon the hub has degree at least four, so its graft corner is a corner leaf of its re-rooted tree
exactly once (`sl_hub_counts`): the end of the bigon that is not closed is the hub.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

theorem left_inv_two_ne {p : Equiv.Perm Dt} {a : Dt} (h : p (p a) ≠ a) : p⁻¹ (p⁻¹ a) ≠ a := by
  intro h'
  apply h
  conv_lhs => rw [← h']
  simp

/-- **The graft corner of the hub is a corner leaf of its re-rooted tree, once**: at the end of the bigon that is
not closed (the hub away from the final digon). -/
theorem sl_hub_counts {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {d : ℕ} (ha : Applies r .shadedLeaf d) :
    (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1) := by
  obtain ⟨y, y₁, hy, hyd, two, hcol, -, he₁, -, hcase⟩ := sl_bigon_of_applies hd hu ha
  have hd' := hd
  obtain ⟨-, ⟨-, -, hS, -⟩, -⟩ := hd'
  have hside : r.graph.slSide d = st.C.shore y := by
    unfold DartCode.slSide; rw [hS y, hyd]
  have hdeg : ∀ (hf : r.graph.slFinal d = false), st.S.left (st.S.left (st.S.right y)) ≠ st.S.right y := by
    intro hf; rw [← hyd] at hf; exact sl_deg_of_final hd hf
  rcases hcase with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
  · refine ⟨fun hc => ?_, fun hc => ?_⟩
    · unfold DartCode.slClosedX at hc; rw [hside, hs] at hc; simp at hc
    · unfold DartCode.slClosedY at hc
      rw [hside, hs] at hc
      have hf : r.graph.slFinal d = false := by simpa using hc
      exact sb_cornerQ_of_deg hd hu hcol he₁ (left_inv_two_ne (hdeg hf))
  · have hff : facePerm st.S (facePerm st.S y) = y := by
      have hfy : facePerm st.S y = st.S.right (st.S.left y) := hy.2.2.1
      rw [hfy]
      show st.S.left (st.S.right (st.S.right (st.S.left y))) = y
      rw [st.C.pairInvolutive]
      exact hy.1.second_to_first
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · unfold DartCode.slClosedX at hc
      rw [hside, hs] at hc
      have hf : r.graph.slFinal d = false := by simpa using hc
      refine sb_cornerP_of_deg hd hu two hcol he₁ ?_
      rw [hff]
      exact left_inv_two_ne (hdeg hf)
    · unfold DartCode.slClosedY at hc; rw [hside, hs] at hc; simp at hc

end SymPlGH.Paper.Section14Record

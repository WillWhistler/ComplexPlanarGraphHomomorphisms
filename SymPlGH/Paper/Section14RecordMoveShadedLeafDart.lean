module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafBounds

/-!
# The dart at which the shaded doubled leaf is read (Lemma 14.9(b))

The operation of the shaded doubled leaf reads the move at `slDart d`: in the final digon with the leaf on the shore
`L`, at the other dart `F d` of the bigon. Where the move applies at `d` on a record that describes a state, it applies
at `slDart d`, and in the final digon the leaf of `slDart d` is on the shore `R` (`sl_applies_slDart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
  [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

theorem DartCode.slDart_eq (c : DartCode) (d : ℕ) :
    c.slDart d = if c.slFinal d && !c.slSide d then c.F d else d := rfl

/-- **The shaded doubled leaf read at `slDart d`**: where the move applies at `d`, it applies at `slDart d`, which is
`d` away from the final digon, and in the final digon the leaf of `slDart d` is on the shore `R`. -/
theorem sl_applies_slDart (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {d : ℕ}
    (ha : Applies r .shadedLeaf d) :
    Applies r .shadedLeaf (r.graph.slDart d) ∧ r.graph.slFinal (r.graph.slDart d) = r.graph.slFinal d ∧
      (r.graph.slFinal d = false → r.graph.slDart d = d) ∧
      (r.graph.slFinal (r.graph.slDart d) = true → r.graph.slSide (r.graph.slDart d) = true) := by
  rw [DartCode.slDart_eq]
  by_cases hc : (r.graph.slFinal d && !r.graph.slSide d) = true
  · rw [if_pos hc]
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
    obtain ⟨hfin, hside⟩ := hc
    obtain ⟨y, hy, hcol, hyd⟩ := leafAt_of_applies hd ha
    have hout' := outerP_iff hd
    have hd' := hd
    obtain ⟨-, ⟨hL, hR, hS, hC, -, -, -, outer, inner, hfaces, ⟨ds₀, hp, -⟩, -⟩, -⟩ := hd'
    have hF : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
    have hLz : ∀ z, r.graph.L (e z) = (e (st.S.left z)).val := fun z => (hL z).symm
    have hRz : ∀ z, r.graph.R (e z) = (e (st.S.right z)).val := fun z => (hR z).symm
    have hinj : ∀ a b : Dt, (e a).val = (e b).val → a = b := fun a b h => e.injective (Fin.ext h)
    obtain ⟨hlt, hLL, hLne, hLR, hnot, hsh⟩ := ha
    -- the darts
    set w := st.S.right y with hw
    have hRd : r.graph.R d = (e w).val := by rw [← hyd, hRz]
    have hfin' : r.graph.L (r.graph.L (r.graph.R d)) = r.graph.R d := by
      unfold DartCode.slFinal at hfin; simpa using hfin
    have hFd : r.graph.F d = r.graph.L (r.graph.R d) := rfl
    have hRR : ∀ z, r.graph.R (r.graph.R (e z)) = (e z).val := fun z => by
      rw [hRz, hRz, st.C.pairInvolutive]
    have hLd : r.graph.L d = (e (st.S.left y)).val := by rw [← hyd, hLz]
    -- the final digon is symmetric
    have hRF : r.graph.R (r.graph.F d) = r.graph.L d := by
      rw [hFd, hLR, hLd, hRR]
    have hLF : r.graph.L (r.graph.F d) = r.graph.R d := by rw [hFd, hfin']
    have hshF : r.graph.slSide (r.graph.F d) = true := by
      unfold DartCode.slSide
      unfold DartCode.slSide at hside
      have hfy : SymPlGH.Decision.Even.Open.facePerm st.S y = st.S.right (st.S.left y) := hy.2.2.1
      rw [← hyd, ← hF, ← hS, hfy, st.C.shoreAcrossEdge, st.C.shoreAtVertex, hS, hyd, hside]; rfl
    have hnotF : r.graph.F d ∉ r.outerDarts := by
      intro hm
      rw [← hyd, ← hF, ← hout'] at hm
      have hcyc := uinv_outer_cycle hu hp
      apply (hout' y).not.mpr (by rw [hyd]; exact hnot)
      obtain ⟨L₀, hL₀, hzL⟩ := hm
      refine ⟨L₀, hL₀, ?_⟩
      rw [hp] at hL₀
      simp only [facePieces, List.mem_singleton] at hL₀
      subst hL₀
      have hff : SymPlGH.Decision.Even.Open.facePerm st.S (SymPlGH.Decision.Even.Open.facePerm st.S y) = y := by
        rw [show SymPlGH.Decision.Even.Open.facePerm st.S y = st.S.right (st.S.left y) from hy.2.2.1]
        show st.S.left (st.S.right (st.S.right (st.S.left y))) = y
        rw [st.C.pairInvolutive]
        exact hy.1.second_to_first
      rw [← hff]
      exact hcyc.apply_mem hzL
    refine ⟨⟨?_, ?_, ?_, ?_, hnotF, ?_⟩, ?_, fun h => absurd hfin (by rw [h]; decide), fun _ => hshF⟩
    · rw [← hyd, ← hF]; exact (e _).isLt
    · rw [hLF, hFd]
    · rw [hLF, hFd]
      intro h
      have h₁ : r.graph.R d = r.graph.R (r.graph.L d) := h.trans hLR
      have h₂ := congrArg r.graph.R h₁
      rw [← hyd, hRR, hLz, hRR] at h₂
      exact hLne (by rw [← hyd, hLz]; exact congrArg Fin.val (congrArg e (hinj _ _ h₂.symm)))
    · rw [hRF, hLF, hLL, ← hyd, hRR]
    · unfold DartCode.shadedAt
      unfold DartCode.shadedAt at hsh
      rw [← hyd, ← hF, ← hC, st.C.colourAtFace, hC, hyd]; exact hsh
    · unfold DartCode.slFinal
      rw [hRF, hLL, hfin']; simp
  · rw [if_neg hc]
    refine ⟨ha, rfl, fun _ => rfl, fun hfin => ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_and] at hc
    cases hs : r.graph.slSide d
    · exact absurd hs (hc hfin)
    · rfl

end SymPlGH.Paper.Section14Record

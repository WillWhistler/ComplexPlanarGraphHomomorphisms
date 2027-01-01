module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteStep
public import SymPlGH.Paper.Section14RecordMoveWLPBigonAlign
public import SymPlGH.Paper.Section14RecordMoveWLPRelift
public import SymPlGH.Paper.Section14RecordMoveWLPRouteSpot
public import SymPlGH.Paper.Section14RecordMoveWLPResidual
public import SymPlGH.Paper.Section14RecordMoveWLPBigonReadDenotes

/-!
# The bigon of the unshaded doubled leaf read from the near side of `U`, under the hypotheses of the move for one term
(Lemma 14.11, Lemma 14.20(a))

Under the hypotheses of `WLPTermSpec` the cleaned cleared lift has the doubled leaf in a white face, and away from
the residual configuration a place of the marks away from the tip and the corners of the hub
(`exists_spot_wlp`); the record describes the relifted normal state with its leaf data (`wlp_relift_norm`), and the
bigon reads, from the near side of `U`, that side and the hanging trees of the leaf (`wlp_bigon_reading`), with the
legs of its content (`bigonRead_of_denotes`):
`wlpStepAligned_holds`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The bigon read from the near side of `U`, for a cleared unmarked state**: the state `Y` has the doubled leaf
at `d` in a white face, the hub with the stack of `P_i` first in its root COPY vertex and the vertex `u` with its
record; a record with the cleared shape at the leaf describes it, and `c'` is a place of the marks away from the tip
and the corners of the hub. -/
theorem wlp_aligned_of_cleared {Dt : Type} [Fintype Dt] [DecidableEq Dt] (Y : OState Dt) (r₁ : Record) (nm : Naming)
    (e : Dt ≃ Fin r₁.graph.count) (ds : List Dt) (d : Dt) (huY : UInv Kt letters decs PM Y)
    (hpY : Y.pieces = [.face ds]) (hsegY : ∀ y, ∀ x ∈ Y.seg y, notMark x = true)
    (hmove : LeafAt Y.S Y.OuterP (fun _ => False) d) (hwhite : Y.C.faceColour d = false)
    {dsH : List Dt} {ps : StripStack} {rest : CForest}
    (hH : (⟨Y.S.right (Y.S.left d), Y.S.right d :: Y.S.left⁻¹ (Y.S.right d) :: dsH,
      .copy (.cons (Decision.Even.Open.stackOn ps (.leaf (Y.cname (Y.S.left⁻¹ (Y.S.right d))))) rest)⟩ : VRec Dt) ∈
        Y.verts)
    {Tu : CTree} (hU : (⟨d, [Y.S.left d], Tu⟩ : VRec Dt) ∈ Y.verts)
    (hD : DenotesE Kt K r₁ nm e Y) (hI : StageInv K letters r₁) (hS : LeafShape r₁ (e d).val)
    (hsp : ∃ U cz th, hubSplit (r₁.vertexTreeAt (r₁.graph.leafR₂ (e d).val)) = some (U, cz, th))
    {c' : Dt} (spot' : LiftSpot Y ds c') (hcd : ¬ Y.S.left.SameCycle c' d)
    (hki : Y.S.left c' ≠ Y.S.left⁻¹ (Y.S.right d)) (hr : Y.S.left c' ≠ Y.S.right (Y.S.left d)) :
    (∃ A, Record.faceReading (r₁.faceWith (e d).val) = r₁.bigonPre (e d).val ++ A ∧
      A ++ r₁.bigonPre (e d).val =
        leafNear (r₁.leafU (e d).val) ++ (r₁.leafInterval (e d).val).flatMap (fun t => t.2.ritems)) ∧
      BigonRead K r₁ (e d).val := by
  obtain ⟨c₀, pl₀, hc₀, dat₀, hD₀, -, -, hd, -, -, -, -, -, -, movec, -⟩ :=
    wlp_relift_norm hD huY hpY spot' hsegY hmove hwhite hcd hH hU hki hr
  subst hd
  obtain ⟨U, cz, th, hs⟩ := hsp
  have hU : r₁.leafU (e pl₀.d).val = U := leafU_eq hs
  have hFU : LeafFaces r₁ (e pl₀.d).val U := hU ▸ hS.faces
  have hdout : (e pl₀.d).val ∉ r₁.outerDarts := fun h => movec.2.2.2 ((outerP_iff hD₀ pl₀.d).mpr h)
  exact ⟨wlp_bigon_reading hc₀.inv dat₀ e hD₀ hI hS.trees hs hFU hdout,
    bigonRead_of_denotes hc₀.inv dat₀ e hD₀ hI hS.trees hs hFU hdout⟩

/-- **The bigon read from the near side of `U`**, under the hypotheses of `WLPTermSpec` (Lemma 14.11,
Lemma 14.20(a)). -/
theorem wlpStepAligned_holds : WLPStepAligned K Kt letters decs PM := by
  intro Dt _ _ st r₁ nm e ds c d laws hu hcl hp spot hoi hwl hD hI hFS hS hnr hsp
  obtain ⟨huY, hpY, -, -, hcnY, -, hsegY, ⟨rest, hH⟩, ⟨Tu, hUv⟩⟩ := wlp_cleaned laws hu hp spot hwl
  obtain ⟨hmove, hwhite, hSY⟩ := wlp_cleaned_leaf laws hu hp spot hwl
  have hH' : (⟨((((st.liftAt c).wlpClear d).strip).clean₃ Kt).S.right
        (((((st.liftAt c).wlpClear d).strip).clean₃ Kt).S.left d),
      ((((st.liftAt c).wlpClear d).strip).clean₃ Kt).S.right d ::
        ((((st.liftAt c).wlpClear d).strip).clean₃ Kt).S.left⁻¹
          (((((st.liftAt c).wlpClear d).strip).clean₃ Kt).S.right d) :: ((st.liftAt c).wlpRecH d).1,
      .copy (.cons (Decision.Even.Open.stackOn ((st.liftAt c).wlpPs d)
        (.leaf (((((st.liftAt c).wlpClear d).strip).clean₃ Kt).cname
          (((((st.liftAt c).wlpClear d).strip).clean₃ Kt).S.left⁻¹
            (((((st.liftAt c).wlpClear d).strip).clean₃ Kt).S.right d))))) rest)⟩ : VRec Dt) ∈
        ((((st.liftAt c).wlpClear d).strip).clean₃ Kt).verts := by
    rw [hSY, hcnY]; exact hH
  have hU' : (⟨d, [((((st.liftAt c).wlpClear d).strip).clean₃ Kt).S.left d], Tu⟩ : VRec Dt) ∈
      ((((st.liftAt c).wlpClear d).strip).clean₃ Kt).verts := by rw [hSY]; exact hUv
  rcases exists_spot_wlp huY hpY hmove hwhite with ⟨c', spot', hcd, hki, hr⟩ | hres
  · exact wlp_aligned_of_cleared K Kt letters decs PM _ r₁ nm e ds d huY hpY hsegY hmove hwhite hH' hU' hD hI hS hsp
      spot' hcd hki hr
  · have h₁ : r₁.wlpResidual (e d).val = true := wlpResidual_of_state hD huY hI hpY hres
    rw [hnr] at h₁
    exact absurd h₁ Bool.false_ne_true

end SymPlGH.Paper.Section14Record

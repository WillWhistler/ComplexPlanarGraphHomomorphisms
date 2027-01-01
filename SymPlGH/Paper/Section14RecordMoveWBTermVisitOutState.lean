module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitStateFacts
public import SymPlGH.Decision.Even.Open.StateWBVisit

/-!
# The unshaded bigon on records: the visit of the root corner of `d` (Theorem 14.10, `The diagram`)

In the cleaned plan of the host visit after the vacuum step, neither the corner of the deleted `P` nor the root corner
of `φ d` is visited (they lie on the black face of `right (φ d)`, not on `F₁`), and the root corner of `d` is visited,
entering at the first sides of the stack of the deleted `Q` and leaving at the side that the description of the state
after the visit, which the merge reads, records (`wbVisitPlanOut_corners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

theorem CTree.substMany_copy_exists : ∀ (σ : List (ℕ × CTree)) (cs : CForest), ∃ cs', (CTree.copy cs).substMany σ = .copy cs'
  | [], cs => ⟨cs, rfl⟩
  | p :: σ, cs => CTree.substMany_copy_exists σ (cs.substAt p.1 p.2)

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {vac : Letter → ℕ → ℂ}

/-- **The corners at the bigon in the plan of the visit.** -/
theorem wbVisitPlanOut_corners (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM K.bank vac K.gen)
    {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {ds : List Dt} {c d : Dt} {τ : NFTerm}
    (hu : UInv Kt letters decs PM st) (hcl : st.Clean) (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (hoi : OpenInv Kt letters decs PM (st.liftAt c)) (h : WBAt (st.liftAt c) d)
    (hexp : NFExpansion Kt.dim Kt.q Kt.pass K.bank vac K.gen
        (((st.liftAt c).wbClear Kt d).legWord
          (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)))
        ((st.liftAt c).wbClearR Kt d) [τ]) :
    (wbVisitPlanOut Kt vac st c d τ).csd (facePerm (st.liftAt c).S d) = none ∧
      (wbVisitPlanOut Kt vac st c d τ).csd ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)) = none ∧
      (∃ xy, (wbVisitPlanOut Kt vac st c d τ).csd d = some xy ∧
        xy.1 = stackFirst (wbVacOut Kt vac st c d τ).2.1 ∧
        xy.2 = ((st.liftAt c).wbVisitDesc Kt vac ((st.liftAt c).wbClear Kt d) d ((st.liftAt c).wbRecY d).1
          ((st.liftAt c).wbPsX Kt d) ((st.liftAt c).wbPsY Kt d) ((st.liftAt c).wbPartsY d).2.2 τ
          ((st.liftAt c).wbRecX d).1).1) ∧
      ∃ v ∈ ((wbVacOut Kt vac st c d τ).1.canon Kt).verts, v.root = d := by
  obtain ⟨vf, -, -, -, -, hbS, hcS, -⟩ := wbVisitOut_visitFacts (K := K) laws wl hu hcl hp spot hoi h hexp
  obtain ⟨hoS, -, -, hfS, hblS, hW, hy, hx, ⟨D₅, hw⟩, fr₁, fr₂⟩ :=
    wbVacOut_start (K := K) laws wl hu hcl hp spot hoi h hexp
  set s := (wbVacOut Kt vac st c d τ).1 with hsdef
  have hS : s.S = (st.liftAt c).S := OState.S_of_base hbS
  rw [← hS, ← hcS] at hy hx
  rw [← hS] at hw fr₁ fr₂
  rw [← hfS] at fr₁ fr₂
  rw [← hS]
  obtain ⟨dsc, hpc⟩ := wbClear_pieces Kt (st := st.liftAt c) d (show (st.liftAt c).pieces = [.face ds] from hp)
  have hps : s.pieces = [.face dsc] := (wbVacOut_pieces st c d τ).trans hpc
  have hfr : ∀ e ∈ s.blacks.flatten, (s.fringes e).any fringeHasGhost = false := by
    rw [hblS, hfS]; exact wbClear_fringes_ghostFree hu hp spot hoi h hcl
  obtain ⟨hrd, xy, hxy⟩ := visitNext_csd_dropRoots hoS.inv hoS.supply hW hx hy hfr hps
  have hLmem : ∀ x, x ∈ (wbVisitPlanOut Kt vac st c d τ).L → (facePerm s.S).SameCycle (s.S.right d) x :=
    fun x hx' => vf.hostCycle.sameCycle_of_mem hrd hx'
  have hFne := hW.faces_ne
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases hc : (wbVisitPlanOut Kt vac st c d τ).csd (facePerm s.S d) with
    | none => rfl
    | some _ =>
      exfalso
      have h₁ := hLmem _ ((vf.csd_some _).mp (by rw [hc]; rfl)).1
      have h₂ : (facePerm s.S).SameCycle (s.S.right (facePerm s.S d)) (s.S.left (facePerm s.S d)) := ⟨1, by
        rw [zpow_one]; show s.S.left (s.S.right (s.S.right _)) = _; rw [s.C.pairInvolutive]⟩
      exact hFne (h₁.trans h₂.symm)
  · cases hc : (wbVisitPlanOut Kt vac st c d τ).csd (s.S.left⁻¹ (s.S.left⁻¹ d)) with
    | none => rfl
    | some _ =>
      exfalso
      have h₁ := hLmem _ ((vf.csd_some _).mp (by rw [hc]; rfl)).1
      have e₁ : (s.canon Kt).S.left (s.S.left⁻¹ (s.S.left⁻¹ d)) = s.S.right (facePerm s.S d) := by
        rw [hW.right_phi]; exact WBAt.left_left_inv s _
      rw [e₁] at h₁
      exact hFne h₁
  · -- the visit of the root corner of `d` in the state after the visit
    obtain ⟨s', ys, Tr, Ty, Fx, F₂, D₆, hs', -, hinv', -, hb', hc', -, hx₆, hy₆, hF₁, hF₂, heF₂, -⟩ :=
      hW.visitNext_spec laws hoS hx hy fr₁ fr₂ hw
    set P := s.wbVisitPlan d ((st.liftAt c).wbRecY d).1 (wbVacOut Kt vac st c d τ).2.1
      ((st.liftAt c).wbPartsY d).2.2 with hP
    have hxyP : P.csd d = some xy := by
      have : (P.canon.dropRoots (s.canon Kt)).csd d = if (s.canon Kt).emptyRoot d then none else P.csd d := rfl
      rw [this] at hxy
      split at hxy
      · cases hxy
      · exact hxy
    -- the record of `d` after the visit, as the visit writes it
    have hxP : (⟨d, s.S.left⁻¹ d :: s.S.left⁻¹ (s.S.left⁻¹ d) :: ((st.liftAt c).wbRecX d).1,
        .copy (CForest.ofList (SymPlGH.Decision.Even.Open.stackOn ((st.liftAt c).wbPsX Kt d)
          (.leaf (s.cname (s.S.left⁻¹ (s.S.left⁻¹ d)))) :: ((st.liftAt c).wbPartsX d).2.2))⟩ : VRec Dt) ∈
        P.pre ++ P.post := by
      have hpp := listSplit_spec hy
      rw [hpp] at hx
      rcases List.mem_append.mp hx with h₁ | h₁
      · exact List.mem_append_left _ h₁
      · rcases List.mem_cons.mp h₁ with h₂ | h₂
        · exfalso
          have := congrArg VRec.root h₂
          exact hW.phi_ne this.symm
        · exact List.mem_append_right _ h₂
    subst hs'
    have hmemR : (⟨d, s.S.left⁻¹ d :: s.S.left⁻¹ (s.S.left⁻¹ d) :: ((st.liftAt c).wbRecX d).1,
        (s.hostFrom (s.S.left (s.S.left⁻¹ (s.S.right d)))).visTree (SymPlGH.Decision.Even.Open.stackWord P.ps) P.csd
          ⟨d, s.S.left⁻¹ d :: s.S.left⁻¹ (s.S.left⁻¹ d) :: ((st.liftAt c).wbRecX d).1,
            .copy (CForest.ofList (SymPlGH.Decision.Even.Open.stackOn ((st.liftAt c).wbPsX Kt d)
              (.leaf (s.cname (s.S.left⁻¹ (s.S.left⁻¹ d)))) :: ((st.liftAt c).wbPartsX d).2.2))⟩⟩ : VRec Dt) ∈
        (s.visitNext d ((st.liftAt c).wbRecY d).1 (wbVacOut Kt vac st c d τ).2.1 ((st.liftAt c).wbPartsY d).2.2).verts := by
      have hm : (⟨d, s.S.left⁻¹ d :: s.S.left⁻¹ (s.S.left⁻¹ d) :: ((st.liftAt c).wbRecX d).1,
          .copy (CForest.ofList (SymPlGH.Decision.Even.Open.stackOn ((st.liftAt c).wbPsX Kt d)
            (.leaf (s.cname (s.S.left⁻¹ (s.S.left⁻¹ d)))) :: ((st.liftAt c).wbPartsX d).2.2))⟩ : VRec Dt) ∈
          P.pre ++ ⟨P.vQ, P.dsQ, P.T₀⟩ :: P.post := by
        rcases List.mem_append.mp hxP with h₁ | h₁
        · exact List.mem_append_left _ h₁
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h₁)
      exact List.mem_map_of_mem (f := fun v : VRec Dt => (⟨v.root, v.ds,
        (s.hostFrom (s.S.left (s.S.left⁻¹ (s.S.right d)))).visTree (SymPlGH.Decision.Even.Open.stackWord P.ps) P.csd v⟩ :
          VRec Dt)) hm
    -- the description chosen for the merge
    have hdesc := Classical.epsilon_spec (p := (st.liftAt c).WBVisitDescOK Kt vac ((st.liftAt c).wbClear Kt d) d
      ((st.liftAt c).wbRecY d).1 ((st.liftAt c).wbPsX Kt d) ((st.liftAt c).wbPsY Kt d) ((st.liftAt c).wbPartsY d).2.2 τ
      ((st.liftAt c).wbRecX d).1) ⟨(ys, Tr, Ty, Fx, F₂), by
        unfold OState.WBVisitDescOK
        have e₂ : (OState.wbVisitState Kt vac ((st.liftAt c).wbClear Kt d) d ((st.liftAt c).wbRecY d).1
          ((st.liftAt c).wbPsX Kt d) ((st.liftAt c).wbPsY Kt d) ((st.liftAt c).wbPartsY d).2.2 τ).cname =
            (st.liftAt c).cname := hc'.trans hcS
        rw [e₂, ← hS, ← hcS]
        exact ⟨hx₆, hy₆, hF₁, hF₂, heF₂⟩⟩
    unfold OState.WBVisitDescOK at hdesc
    have hx₇ : _ ∈ (s.visitNext d ((st.liftAt c).wbRecY d).1 (wbVacOut Kt vac st c d τ).2.1
      ((st.liftAt c).wbPartsY d).2.2).verts := hdesc.1
    -- the two records of `d` agree
    have hnd := roots_nodup_of _ hinv'.inv.records.vertNodup
    have heq := List.inj_on_of_nodup_map hnd hmemR hx₇ rfl
    have ht := congrArg VRec.tree heq
    simp only at ht
    unfold OState.visTree at ht
    rw [hxyP] at ht
    simp only [rootVisit, CTree.strip.injEq] at ht
    exact ⟨xy, hxy, ht.2.1, ht.2.2.1⟩
  · exact ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hx, rfl⟩, rfl⟩, rfl⟩

end SymPlGH.Paper.Section14Record

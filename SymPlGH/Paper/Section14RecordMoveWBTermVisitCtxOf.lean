module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitGhostRoots
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitKeysOf
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitDenotes

/-!
# The unshaded bigon on records: the context of the visit from the stages (Theorem 14.10, `The diagram`)

Under the hypotheses of `WBVisitSpec`, with a nonempty stack of the deleted `Q` after the vacuum step, the record `r`,
the canonical cleaned state before the visit, the cleaning after the visit, the cleaned plan of the visit skipping the
empty roots and the data of the visit read from the record form a context of the visit (`visitCtx_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {vac : Letter → ℕ → ℂ}

/-- **The context of the visit**, under the hypotheses of `WBVisitSpec`, when the stack of the deleted `Q` after the
vacuum step is not empty. -/
theorem visitCtx_of (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM K.bank vac K.gen)
    {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {r : Record} {nm : Naming}
    {e : Dt ≃ Fin r.graph.count} {ds : List Dt} {c d : Dt} {τ : NFTerm}
    (hu : UInv Kt letters decs PM st) (hcl : st.Clean) (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (hoi : OpenInv Kt letters decs PM (st.liftAt c)) (h : WBAt (st.liftAt c) d)
    (hexp : NFExpansion Kt.dim Kt.q Kt.pass K.bank vac K.gen
        (((st.liftAt c).wbClear Kt d).legWord
          (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)))
        ((st.liftAt c).wbClearR Kt d) [τ])
    (hD : DenotesE Kt K r nm e ((wbVacOut Kt vac st c d τ).1.strip.clean₃ Kt)) (hs : StageInv K letters r)
    (hshY : StackShape r nm (e (facePerm (st.liftAt c).S d)).val
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))
      (wbVacOut Kt vac st c d τ).2.1)
    (hvsh : VisitShape r (e d).val (e (facePerm (st.liftAt c).S d)).val
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)))
      (wbVacOut Kt vac st c d τ).2.1)
    (hps : stackWord (wbVacOut Kt vac st c d τ).2.1 ≠ []) :
    VisitCtx Kt K letters decs PM r nm e ((wbVacOut Kt vac st c d τ).1.canon Kt)
      ((wbVisitOut Kt vac st c d τ).strip.clean₃ Kt) (wbVisitPlanOut Kt vac st c d τ) (r.wbVisitKeys (e d).val) d ∧
      r.hasQ (e d).val = true := by
  obtain ⟨vf, hsim, huc, hu', hroot, hbS, hcS, hdvis⟩ := wbVisitOut_visitFacts (K := K) laws wl hu hcl hp spot hoi h hexp
  obtain ⟨hoS, -, -, -, -, hW, hy, -, -⟩ := wbVacOut_start (K := K) laws wl hu hcl hp spot hoi h hexp
  obtain ⟨-, -, -, -, cnamec, -⟩ := h.wbClear_spec laws hoi
  set s := (wbVacOut Kt vac st c d τ).1 with hsdef
  have hS : s.S = (st.liftAt c).S := OState.S_of_base hbS
  have hden : DenotesE Kt K r nm e (s.canon Kt) := hD.of_similar hsim
  have hSc : (s.canon Kt).S = s.S := rfl
  have hcc : (s.canon Kt).cname = s.cname := rfl
  have hkb : ((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)) =
      (s.canon Kt).cname (s.S.left⁻¹ (s.S.right d)) := by rw [hcc, hcS, cnamec, hS]
  rw [hkb, ← hS] at hshY hvsh
  have hrnd : (r.vertexTrees.map Prod.fst).Nodup := by
    obtain ⟨vs, hp', hf⟩ := hden.2.1.2.2.2.2.2.1
    have key : ∀ (l : List (VRec Dt)) (m : List (ℕ × RTree)), List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
        (e v.root).val = w.1 ∧ CTree.Matches Kt ((s.canon Kt).C.shore v.root) v.tree (w.2.toCTree r.program nm)) l m →
        m.map Prod.fst = l.map fun v => (e v.root).val := by
      intro l m h
      induction h with
      | nil => rfl
      | cons h _ ih => simp only [List.map_cons, ih, h.1]
    rw [key vs r.vertexTrees hf]
    have h1 : (vs.map VRec.root).Nodup :=
      (hp'.map VRec.root).nodup_iff.mpr (roots_nodup_of _ huc.records.vertNodup)
    have : (vs.map fun v => (e v.root).val) = (vs.map VRec.root).map fun x => (e x).val := by simp
    rw [this]
    exact h1.map fun a b hab => e.injective (Fin.ext hab)
  obtain ⟨hi, -, hwrd, ⟨w, hw, rest, hw1, hw2⟩, hnear, hfar, hhq, hbk⟩ :=
    wbVisitKeys_spec (S := s.S) (fun x => hden.2.1.1 x) (fun x => hden.2.1.2.1 x) hrnd hps hvsh hshY
  have hP : (r.wbVisitKeys (e d).val).PQ < r.program.length := by
    have hb := hs.treesBelow w.2 (List.mem_append_left _ (List.mem_map_of_mem hw))
    rcases hw2 with h2 | ⟨h2, -⟩ <;> rw [h2] at hb
    · exact hb.1.1
    · exact hb.1
  have hng : ∀ v ∈ (s.canon Kt).verts, v.tree.hasGhost = false := by
    intro v hv
    have hv' : v ∈ s.strip.verts.map fun v => (⟨v.root, v.ds, v.tree.gclean⟩ : VRec Dt) := hv
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv'
    exact CTree.hasGhost_gclean _
  have hy' := hy
  rw [← hS, ← hcS] at hy'
  obtain ⟨R, hR, hRk⟩ := OState.wbVisitPlan_canon_T₀ hoS.inv hW hy'
  refine ⟨?_, hhq⟩
  exact
  { den := hden
    vf := vf
    hu := huc
    hu' := hu'
    si := hs
    hi := hi
    hq := rfl
    hW := hwrd
    hP := hP
    hb := by rw [hbk]; exact Record.lt_visitKeyBound r
    T₀ := ⟨R, hR, hRk⟩
    treeQ := ⟨w, hw, rest, hw1, hw2⟩
    namesQ := ⟨hnear, hfar⟩
    ghost := ghostRoot_iff_of_verts hden.2.1.2.2.2.2.2.1 hng hroot
    dvis := hdvis }

end SymPlGH.Paper.Section14Record

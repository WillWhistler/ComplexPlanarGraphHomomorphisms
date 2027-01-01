module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitFaceMatch

/-!
# The unshaded bigon on records: all faces matched after the visit (Theorem 14.10, `The diagram`)

The outer face and the white faces of the record after the visit are matched by those of the state after the visit
(`VisitCtx.visit_faces`), the faces conjunct of the denotation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

section Ctx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

section Rec

variable (hF : r.FormsSound K Kt) (hK : K.DetachedLocal) (PL : PassLaws Kt letters)
  (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
  (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (hrot : ops.rotInv = true)
include hF hK PL M hbl hrot

/-- **The faces of the record after the visit are matched** by those of the state after the visit. -/
theorem visit_faces {e' : Dt ≃ Fin (V.visitRecord r ops).graph.count} (he' : ∀ x, (e' x).val = (e x).val) :
    ∃ outer inner, (V.visitRecord r ops).faces = outer :: inner ∧
      (∃ ds₀, t'.pieces = [.face ds₀] ∧
        FaceMatch K (V.visitRecord r ops) (visitNm r e nm pl V) e' t'.frame.dc.entry t'.ltr outer ds₀ t'.outerMap
          t'.frame.outerReading) ∧
      ∃ ws : List (WRec Dt), ws.Perm t'.whites ∧
        List.Forall₂ (fun f (w : WRec Dt) =>
          FaceMatch K (V.visitRecord r ops) (visitNm r e nm pl V) e' t'.frame.dc.entry t'.ltr f w.ds w.R
            (t'.frame.dc.reading w.ds)) inner ws := by
  obtain ⟨outer₀, inner₀, hfaces, ⟨ds₀, hp, hmo⟩, ws₀, hws₀, hF₀⟩ := c.den.2.1.2.2.2.2.2.2.2
  have hlen : (V.visitRecord r ops).faces.length = r.faces.length := WBVisitKeys.visitRecord_faces_length ops
  obtain ⟨outer', inner', hr'⟩ : ∃ outer' inner', (V.visitRecord r ops).faces = outer' :: inner' := by
    cases h : (V.visitRecord r ops).faces with
    | nil => rw [h, hfaces] at hlen; simp at hlen
    | cons a l => exact ⟨a, l, rfl⟩
  have hlen' : inner'.length = inner₀.length := by
    rw [hr', hfaces] at hlen; simpa using hlen
  have hp' : t'.pieces = [.face ds₀] := by rw [c.vf.pieces, hp]
  have hL₀ : ds₀ ∈ t.whites.map (·.ds) ++ facePieces t.pieces := by rw [hp]; simp [facePieces]
  have hL₀' : ds₀ ∈ t'.whites.map (·.ds) ++ facePieces t'.pieces := by rw [hp']; simp [facePieces]
  refine ⟨outer', inner', hr', ⟨ds₀, hp', ?_⟩, ?_⟩
  · -- the outer face
    have hfa : WBVisitKeys.faceAt r 0 = outer₀ := by unfold WBVisitKeys.faceAt; rw [hfaces]; rfl
    have h0 : 0 < r.faces.length := by rw [hfaces]; simp
    have hold : FaceMatch K r nm e t.deco.entry t.ltr (WBVisitKeys.faceAt r 0) ds₀ t.outerMap t.frame.outerReading := by
      rw [hfa]; exact hmo
    have hro : t.frame.outerReading = (t.deco.reading ds₀).rotate _ := OState.outerReading_face hp
    have hro' : t'.frame.outerReading = (t'.deco.reading ds₀).rotate _ := OState.outerReading_face hp'
    have hndO : (itemLegs t.frame.outerReading).Nodup := by
      rw [hro, itemLegs_rotate]; exact List.nodup_rotate.mpr (uinv_reading_legs_nodup c.hu hL₀)
    have hndN : (itemLegs t'.frame.outerReading).Nodup := by
      rw [hro', itemLegs_rotate]; exact List.nodup_rotate.mpr (uinv_reading_legs_nodup c.hu' hL₀')
    refine c.faceMatch_new hF hK PL M hbl ops hrot he' h0 (by rw [hr']; rfl) hold hndO hndN ⟨_, hro'⟩ ?_
    intro ℓ hv
    rw [c.vf.outer ℓ hv, hp]
    simp [facePieces]
  · -- the white faces
    obtain ⟨ws', hws', hrel⟩ := c.vf.whites
    obtain ⟨m, hm, hmp⟩ := List.perm_comp_forall₂ hws₀ hrel
    refine ⟨m, hmp.trans hws', ?_⟩
    rw [List.forall₂_iff_get] at hF₀ hm ⊢
    refine ⟨by rw [hlen', hF₀.1, hm.1], fun k h₁ h₂ => ?_⟩
    have hk₀ : k < inner₀.length := by omega
    have hkw : k < ws₀.length := by rw [← hF₀.1]; exact hk₀
    have hold := hF₀.2 k hk₀ hkw
    obtain ⟨hds, hR⟩ := hm.2 k hkw h₂
    simp only [List.get_eq_getElem] at hold hds hR ⊢
    have hfa : WBVisitKeys.faceAt r (k + 1) = inner₀[k] := by
      unfold WBVisitKeys.faceAt; rw [hfaces]; simp [hk₀]
    have hfi : k + 1 < r.faces.length := by rw [hfaces]; simp; omega
    have hw₀ : ws₀[k] ∈ t.whites := hws₀.subset (List.getElem_mem hkw)
    have hw' : m[k] ∈ t'.whites := (hmp.trans hws').subset (List.getElem_mem h₂)
    have hold' : FaceMatch K r nm e t.deco.entry t.ltr (WBVisitKeys.faceAt r (k + 1)) m[k].ds ws₀[k].R
        (t.deco.reading m[k].ds) := by
      rw [hfa, ← hds]; exact hold
    have hndO : (itemLegs (t.deco.reading m[k].ds)).Nodup := by
      rw [← hds]; exact uinv_reading_legs_nodup c.hu (List.mem_append_left _ (List.mem_map_of_mem hw₀))
    have hndN : (itemLegs (t'.deco.reading m[k].ds)).Nodup :=
      uinv_reading_legs_nodup c.hu' (List.mem_append_left _ (List.mem_map_of_mem hw'))
    refine c.faceMatch_new hF hK PL M hbl ops hrot he' hfi
      (by rw [hr', List.getElem?_cons_succ, List.getElem?_eq_getElem h₁]) hold' hndO hndN
      ⟨0, by simp; rfl⟩ ?_
    intro ℓ hv
    have := hR ℓ (by rw [hds]; exact hv)
    rw [hds] at this
    exact this

end Rec

end VisitCtx

end Ctx

end SymPlGH.Paper.Section14Record

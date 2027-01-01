module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCoreEntries
public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesInsert
public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesNames
public import SymPlGH.Paper.Section14OpenUnmarkedCleanDrop

/-!
# The unshaded bigon on records: the faces after the visit (Theorem 14.10, `The diagram`)

In the context of the visit, the entries of every dart of a white face of the record after the visit name the
entries of the state after the visit (`VisitCtx.faceEntries_new`), the face listed by the same darts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

section Ctx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

/-- **The entries of a white face of the record after the visit** name the entries of the state after the visit. -/
theorem faceEntries_new {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hold : List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      t.deco.entry ww.1 ww.2 = (readingLegs r.program nm its).map Sum.inl)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1)
    (hwhite : ∀ w ∈ dartsOf e f.1, t.C.faceColour w = false)
    (hcyc : IsCycleList (facePerm t.S) (dartsOf e f.1)) :
    List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      t'.deco.entry ww.1 ww.2 = (readingLegs r.program (visitNm r e nm pl V) its).map Sum.inl)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) (V.faceAfter r f).2.1 := by
  have hlt : ∀ i ∈ f.1, i < r.graph.count := c.si.facesNodup.2.1 f hf
  have hlen : f.2.1.length = f.1.length := c.si.facesNodup.2.2 f hf
  set D := dartsOf e f.1 with hD
  have hDl : D.length = f.1.length := vac_dartsOf_length e f.1 hlt
  rw [List.forall₂_iff_get] at hold ⊢
  obtain ⟨hl₀, hold⟩ := hold
  have hzl : (D.zip (D.rotate (D.length - 1))).length = D.length := by simp
  refine ⟨by simp [WBVisitKeys.faceAfter, hDl, hlen], fun k h₁ h₂ => ?_⟩
  simp only [List.get_eq_getElem]
  have hk : k < D.length := by rw [← hzl]; exact h₁
  have hkf : k < f.1.length := by rw [← hDl]; exact hk
  have hk2 : k < f.2.1.length := by rw [hlen]; exact hkf
  have hzk : (D.zip (D.rotate (D.length - 1)))[k] = (D[k], (D.rotate (D.length - 1))[k]'(by simp; omega)) :=
    by simp
  -- the dart and the one before it, read through the enumeration
  have he₁ : (e D[k]).val = f.1[k] := vac_dartsOf_getElem e f.1 hlt k hk
  have hrot : (D.rotate (D.length - 1)).length = D.length := List.length_rotate _ _
  have he₂ : (e ((D.rotate (D.length - 1))[k]'(by rw [hrot]; exact hk))).val =
      (f.1.rotate (f.1.length - 1))[k]'(by simp; omega) := by
    rw [List.getElem_rotate, List.getElem_rotate]
    have hlt' : ((k + (D.length - 1)) % D.length) < D.length := Nat.mod_lt _ (by omega)
    rw [vac_dartsOf_getElem e f.1 hlt _ hlt']
    congr 1
    rw [hDl]
  have hnew : (V.faceAfter r f).2.1[k]'h₂ = V.entry r f.1[k] ((f.1.rotate (f.1.length - 1))[k]'(by simp; omega))
      (f.2.1[k]'hk2) := by
    simp [WBVisitKeys.faceAfter]
  rw [hzk, hnew, ← he₁, ← he₂]
  have hold' := hold k (by rw [hzl]; exact hk) hk2
  simp only [List.get_eq_getElem] at hold'
  rw [hzk] at hold'
  -- the dart before is white, so the corner at its edge is white
  set w' := (D.rotate (D.length - 1))[k]'(by rw [hrot]; exact hk) with hw'
  have hw'mem : w' ∈ D := (List.rotate_perm _ _).subset (List.getElem_mem _)
  have hwhite' : t.black (t.S.right w') = false := by
    unfold OState.black
    have := t.C.colourAtFace w'
    simp only [Equiv.Perm.mul_apply] at this
    rw [this]; exact hwhite w' hw'mem
  refine c.entry_new hwhite' hold' ?_ (fun it hit => c.item_of_face hf (List.getElem_mem hk2) hit)
  have hstart := c.si.entriesStart f hf (f.1[k], f.2.1[k]) (by
    rw [List.mem_iff_getElem]; exact ⟨k, by simp [hlen]; omega, by simp⟩)
  simp only at hstart
  rw [show r.graph.right.getD f.1[k] 0 = (e (t.S.right D[k])).val by rw [← he₁]; exact (c.den_R _).symm] at hstart
  exact hstart

end VisitCtx

end Ctx

end SymPlGH.Paper.Section14Record

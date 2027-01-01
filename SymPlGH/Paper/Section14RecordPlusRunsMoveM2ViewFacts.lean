module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2ViewAgree

/-!
# The view of the rotated record against the rotated record (Lemma 14.8)

Rotating the list of darts of a face, when the darts moved to the front are removed by the contraction, keeps the data
of the contraction that the closing reads: whether the cups are closed (`m2Dead`), the string of the pieces (`m2Wy`),
the content of the face of `ra` after its cups (`m2CupTop`) and the letter where the closing starts (`m2CloseAt`)
(`rotDarts_m2Data`). So the view of the rotated record has the data of the rotated record (`m2RotView_data`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The data of the closing on a rotated list of darts**, when the darts moved to the front are removed by the
contraction. -/
theorem rotDarts_m2Data (r : Record) (d fi k : ℕ) (hfi : fi < r.faces.length) (hnd : (r.faces[fi]).1.Nodup)
    (hlen : (r.faces[fi]).2.1.length = (r.faces[fi]).1.length) (hk : k ≤ (r.faces[fi]).1.length)
    (hdrop : ∀ i ∈ (r.faces[fi]).1.drop k, r.graph.m2Keep (r.m2z d) i = false) :
    (r.rotDarts fi k).keyBound = r.keyBound ∧ (r.rotDarts fi k).m2Wy d = r.m2Wy d ∧
      (r.rotDarts fi k).m2Dead d = r.m2Dead d ∧ (r.rotDarts fi k).m2CupTop d = r.m2CupTop d ∧
      (r.rotDarts fi k).m2CloseAt d = r.m2CloseAt d := by
  have hkb := keyBound_rotDarts r fi k
  have hfilt : ∀ (keep : ℕ → Bool), (∀ i ∈ (r.faces[fi]).1.drop k, keep i = false) →
      ((r.faces[fi]).1.rotate k).filter keep = (r.faces[fi]).1.filter keep := by
    intro keep hkeep
    have h0 : (List.drop k (r.faces[fi]).1).filter keep = [] :=
      List.filter_eq_nil_iff.mpr (fun i hi => by simp [hkeep i hi])
    rw [List.rotate_eq_drop_append_take hk, List.filter_append, h0]
    conv_rhs => rw [← List.take_append_drop k (r.faces[fi]).1, List.filter_append, h0]
    simp
  have e7 : (r.rotDarts fi k).faces = r.faces.modify fi fun f => (f.1.rotate k, f.2.1.rotate k, f.2.2) := rfl
  have hWy : (r.rotDarts fi k).m2Wy d = r.m2Wy d := rfl
  have hTx : (r.rotDarts fi k).m2Tx d = r.m2Tx d := by unfold Record.m2Tx; rw [hkb]; rfl
  have hTx' : (r.rotDarts fi k).m2Tx' d = r.m2Tx' d := by unfold Record.m2Tx'; rw [hkb]; rfl
  have hNf : (r.rotDarts fi k).m2Nf d = r.m2Nf d := by unfold Record.m2Nf; rw [hkb, hTx, hTx']; rfl
  have hSt : (r.rotDarts fi k).m2St d = r.m2St d := by unfold Record.m2St; rw [hkb, hNf]; rfl
  have hPn : (r.rotDarts fi k).m2Pn d = r.m2Pn d := rfl
  have hDead : (r.rotDarts fi k).m2Dead d = r.m2Dead d := by unfold Record.m2Dead; rw [hTx, hPn]
  -- the face of `ra`
  have hCup : ((r.rotDarts fi k).m2CupFace d).2.2 = (r.m2CupFace d).2.2 ∧
      ((r.rotDarts fi k).m2CupFace d).1.filter (r.graph.m2Keep (r.m2z d)) =
        (r.m2CupFace d).1.filter (r.graph.m2Keep (r.m2z d)) ∧
      ∀ j, faceItems ((r.rotDarts fi k).m2CupFace d) j = faceItems (r.m2CupFace d) j := by
    unfold Record.m2CupFace
    rw [e7]
    rcases find?_modify_cases (fun f : List ℕ × List (List RItem) × ℕ => decide (r.m2Ra d ∈ f.1))
      (fun f => (f.1.rotate k, f.2.1.rotate k, f.2.2)) (fun x => by simp [List.mem_rotate]) r.faces fi with
      h | ⟨x, hx, h | ⟨hi, hxe, h⟩⟩
    · have h1 : (r.faces.modify fi fun f => (f.1.rotate k, f.2.1.rotate k, f.2.2)).find?
          (fun f => decide ((r.rotDarts fi k).m2Ra d ∈ f.1)) = none := h.1
      rw [h1, h.2]; exact ⟨rfl, rfl, fun _ => rfl⟩
    · have h1 : (r.faces.modify fi fun f => (f.1.rotate k, f.2.1.rotate k, f.2.2)).find?
          (fun f => decide ((r.rotDarts fi k).m2Ra d ∈ f.1)) = some x := h
      rw [h1, hx]; exact ⟨rfl, rfl, fun _ => rfl⟩
    · have h1 : (r.faces.modify fi fun f => (f.1.rotate k, f.2.1.rotate k, f.2.2)).find?
          (fun f => decide ((r.rotDarts fi k).m2Ra d ∈ f.1)) = some _ := h
      rw [h1, hx]
      subst hxe
      simp only [Option.getD_some]
      refine ⟨trivial, hfilt _ hdrop, fun j => faceItems_rotate _ hnd hlen k j⟩
  have hE : (r.rotDarts fi k).m2CupE d = r.m2CupE d := by
    funext i
    unfold Record.m2CupE
    simp only [hSt, hkb, hTx, hTx', hCup.2.2]
    rfl
  refine ⟨hkb, hWy, hDead, ?_, ?_⟩
  · unfold Record.m2CupTop; rw [hPn, hCup.1]; rfl
  · unfold Record.m2CloseAt Record.m2Pos
    rw [hNf, hE, hWy]
    show m2CupPos _ (((r.rotDarts fi k).m2CupFace d).1.filter (r.graph.m2Keep (r.m2z d))) _ _ _ + _ = _
    rw [hCup.2.1]
    rfl

end SymPlGH.Paper.Section14Record

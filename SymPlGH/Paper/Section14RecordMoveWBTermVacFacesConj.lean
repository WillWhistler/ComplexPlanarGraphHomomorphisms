module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacDiskLegs

/-!
# The unshaded bigon on records: the faces after the vacuum step, as lists (Theorem 14.10, `The content`)

The faces of the record after the vacuum step are those of `Record.vacTrees`, the disk with its new content and the
face beyond with its new content (`vacFull_faces_mapIdx`). The faces of the state after the step read by names
(`OState.vacExitN`) are the old ones with their maps read by names; so the face conjunct of the denotation holds after
the step when each face, matched before, is matched after (`vac_faces_conj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The face at the place `k` after the vacuum step**: the items after `Record.vacTrees`, and the new content at
the disk `fi` and at the face beyond `fj`. -/
def Record.vacNewFace (r : Record) (i fi fj dV bV k : ℕ) (f : List ℕ × List (List RItem) × ℕ) :
    List ℕ × List (List RItem) × ℕ :=
  (f.1, (r.vacFaceOf i f).2.1, if k = fi then dV else if k = fj then bV else f.2.2)

/-- **The faces after the vacuum step, place by place.** -/
theorem vacFull_faces_mapIdx {r r' : Record} {i fi fj dV bV : ℕ} {M : Letter} (hij : fi ≠ fj)
    (hfaces : r'.faces = (((r.vacTrees i M).faces.modify fi (fun f => (f.1, f.2.1, dV))).modify fj
      (fun f => (f.1, f.2.1, bV)))) :
    r'.faces = r.faces.mapIdx (r.vacNewFace i fi fj dV bV) := by
  rw [hfaces, vacTrees_faces_eq]
  apply List.ext_getElem (by simp)
  intro k h₁ h₂
  simp only [List.getElem_modify, List.getElem_map, List.getElem_mapIdx, Record.vacNewFace]
  by_cases hkj : fj = k
  · subst hkj
    have : ¬ fj = fi := fun h => hij h.symm
    simp [this, hij, vacFaceOf_fst]
  · by_cases hki : fi = k
    · subst hki
      simp [hkj, vacFaceOf_fst]
    · simp only [hkj, hki, Ne.symm hkj, Ne.symm hki, ↓reduceIte]
      exact Prod.ext (vacFaceOf_fst _ _ _) (Prod.ext rfl (vacFaceOf_snd_snd _ _ _))

/-- A pairing of two lists, transformed place by place. -/
theorem vac_forall₂_mapIdx {α β γ δ : Type} {P : α → β → Prop} {Q : γ → δ → Prop} (g : ℕ → α → γ) (h : β → δ)
    (n : ℕ) : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ →
      (∀ k (h₁ : k < l₁.length) (h₂ : k < l₂.length), P l₁[k] l₂[k] → Q (g (n + k) l₁[k]) (h l₂[k])) →
      List.Forall₂ Q (l₁.mapIdx fun k a => g (n + k) a) (l₂.map h)
  | [], [], .nil, _ => by simp
  | a :: l₁, b :: l₂, .cons hab rest, H => by
    rw [List.mapIdx_cons, List.map_cons]
    refine .cons (H 0 (by simp) (by simp) hab) ?_
    have := vac_forall₂_mapIdx (fun k x => g (k + 1) x) h n rest (fun k h₁ h₂ hp => by
      have e := H (k + 1) (by simp; omega) (by simp; omega) (by simpa using hp)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using e)
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

section Conj

variable {K : RecordKit} {r r' : Record} {nm nm' : Naming} {i fi fj dV bV : ℕ}
  {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {pre post : List (VRec Dt)} {v₀ : Dt} {ds₀ : List Dt}
  {T₀ : CTree} {kb : Dt} {M : Letter} {a₁ a₂ : ℕ} {Φ : List ℕ → ℕ → ℂ} {vac : Letter → ℕ → ℂ}

/-- **The face conjunct of the denotation after the vacuum step**, from the matches face by face. -/
theorem vac_faces_conj {e : Dt ≃ Fin r.graph.count} {e' : Dt ≃ Fin r'.graph.count}
    (hfaces : r'.faces = r.faces.mapIdx (r.vacNewFace i fi fj dV bV))
    (hD : ∃ outer inner, r.faces = outer :: inner ∧
      (∃ ds₀', st.pieces = [.face ds₀'] ∧
        FaceMatch K r nm e st.frame.dc.entry st.ltr outer ds₀' st.outerMap st.frame.outerReading) ∧
      ∃ ws : List (WRec Dt), ws.Perm st.whites ∧
        List.Forall₂ (fun f (w : WRec Dt) =>
          FaceMatch K r nm e st.frame.dc.entry st.ltr f w.ds w.R (st.frame.dc.reading w.ds)) inner ws)
    (houter : ∀ ds₀', st.pieces = [.face ds₀'] → (hr : 0 < r.faces.length) →
      FaceMatch K r nm e st.frame.dc.entry st.ltr r.faces[0] ds₀' st.outerMap st.frame.outerReading →
      FaceMatch K r' nm' e' (st.vacExitN pre post v₀ ds₀ T₀ kb M a₁ a₂ Φ vac).frame.dc.entry st.ltr
        (r.vacNewFace i fi fj dV bV 0 r.faces[0]) ds₀' (st.vacExitN pre post v₀ ds₀ T₀ kb M a₁ a₂ Φ vac).outerMap
        (st.vacExitN pre post v₀ ds₀ T₀ kb M a₁ a₂ Φ vac).frame.outerReading)
    (hinner : ∀ k (hk : k < r.faces.length), 0 < k → ∀ w ∈ st.whites,
      FaceMatch K r nm e st.frame.dc.entry st.ltr r.faces[k] w.ds w.R (st.frame.dc.reading w.ds) →
      FaceMatch K r' nm' e' (st.vacExitN pre post v₀ ds₀ T₀ kb M a₁ a₂ Φ vac).frame.dc.entry st.ltr
        (r.vacNewFace i fi fj dV bV k r.faces[k]) w.ds
        (vacMapN M a₁ a₂ Φ vac (itemLegs (st.deco.reading w.ds))
          (itemLegs ((st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading w.ds)) w.R)
        ((st.vacExitN pre post v₀ ds₀ T₀ kb M a₁ a₂ Φ vac).frame.dc.reading w.ds)) :
    ∃ outer inner, r'.faces = outer :: inner ∧
      (∃ ds₀', (st.vacExitN pre post v₀ ds₀ T₀ kb M a₁ a₂ Φ vac).pieces = [.face ds₀'] ∧
        FaceMatch K r' nm' e' (st.vacExitN pre post v₀ ds₀ T₀ kb M a₁ a₂ Φ vac).frame.dc.entry
          (st.vacExitN pre post v₀ ds₀ T₀ kb M a₁ a₂ Φ vac).ltr outer ds₀'
          (st.vacExitN pre post v₀ ds₀ T₀ kb M a₁ a₂ Φ vac).outerMap
          (st.vacExitN pre post v₀ ds₀ T₀ kb M a₁ a₂ Φ vac).frame.outerReading) ∧
      ∃ ws : List (WRec Dt), ws.Perm (st.vacExitN pre post v₀ ds₀ T₀ kb M a₁ a₂ Φ vac).whites ∧
        List.Forall₂ (fun f (w : WRec Dt) =>
          FaceMatch K r' nm' e' (st.vacExitN pre post v₀ ds₀ T₀ kb M a₁ a₂ Φ vac).frame.dc.entry
            (st.vacExitN pre post v₀ ds₀ T₀ kb M a₁ a₂ Φ vac).ltr f w.ds w.R
            ((st.vacExitN pre post v₀ ds₀ T₀ kb M a₁ a₂ Φ vac).frame.dc.reading w.ds)) inner ws := by
  obtain ⟨outer, inner, hro, ⟨ds₀', hp, hmo⟩, ws, hws, hF⟩ := hD
  have hlen : 0 < r.faces.length := by rw [hro]; simp
  have h0 : r.faces[0] = outer := by simp [hro]
  refine ⟨r.vacNewFace i fi fj dV bV 0 outer, inner.mapIdx fun k f => r.vacNewFace i fi fj dV bV (1 + k) f, ?_,
    ⟨ds₀', hp, ?_⟩, ?_⟩
  · rw [hfaces, hro, List.mapIdx_cons]
    congr 1
    apply List.ext_getElem (by simp)
    intro k h₁ h₂
    simp [Nat.add_comm]
  · have := houter ds₀' hp hlen (by rw [h0]; exact hmo)
    rw [h0] at this
    exact this
  · set G : WRec Dt → WRec Dt := fun w => ⟨w.ds, vacMapN M a₁ a₂ Φ vac (itemLegs (st.deco.reading w.ds))
      (itemLegs ((st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading w.ds)) w.R⟩ with hG
    refine ⟨ws.map G, hws.map G, ?_⟩
    refine vac_forall₂_mapIdx (fun k f => r.vacNewFace i fi fj dV bV k f) G 1 hF fun k h₁ h₂ hm => ?_
    have hk : 1 + k < r.faces.length := by rw [hro]; simp; omega
    have hfk : r.faces[1 + k] = inner[k] := by simp [hro, Nat.add_comm 1 k]
    have := hinner (1 + k) hk (by omega) ws[k] (hws.subset (List.getElem_mem h₂)) (by rw [hfk]; exact hm)
    rw [hfk] at this
    exact this

end Conj

end SymPlGH.Paper.Section14Record

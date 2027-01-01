module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacCross

/-!
# The unshaded bigon on records: every face after the vacuum step (Theorem 14.10, `The content`)

Each face of the record lies at one place of the list of faces. The disk (the face of `i`, holding `φ i`), the face
beyond (the face of `kb`) and every other face are matched after the step (`vac_faceMatch_disk`,
`vac_faceMatch_beyond`, `vac_faceMatch_untouched`), the outer face read from the first mark
(`vac_outerReading_eq`); so the face conjunct of the denotation holds after the step (`vac_faces_denote`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The outer reading of a state with one face piece** is its reading from just after the first mark. -/
theorem vac_outerReading_eq {Dt : Type} [Fintype Dt] [DecidableEq Dt] {s : OState Dt} {L : List Dt}
    (hp : s.pieces = [.face L]) :
    s.frame.outerReading = (s.deco.reading L).rotate ((s.deco.reading L).idxOf (Sum.inr markOne) + 1) := by
  show Frame.outerReading ⟨s.deco, s.verts, s.blacks, s.whites, s.pieces, s.outerMap, s.ltr, s.legs, s.corners⟩ = _
  unfold Frame.outerReading
  simp only [hp, Deco.pieceReading, afterMark]

/-- A dart lies in the faces of one place only. -/
theorem vac_face_idx_eq {r : Record} (hnd : (r.faces.flatMap Prod.fst).Nodup) {x a b : ℕ} (ha : a < r.faces.length)
    (hb : b < r.faces.length) (hxa : x ∈ (r.faces[a]).1) (hxb : x ∈ (r.faces[b]).1) : a = b := by
  have hnd' : ((r.faces.map Prod.fst).flatten.map id).Nodup := by
    rw [List.map_id, ← List.flatMap_def]; exact hnd
  exact idx_eq_of_mem_flatten_nodup id (r.faces.map Prod.fst) hnd' a b (by simpa using ha) (by simpa using hb)
    (by simpa using hxa) (by simpa using hxb)

section All

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r r' : Record} {nm : Naming} {i fi fj dV bV : ℕ} {M : Letter}
  {a₁ a₂ : ℕ} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {pre post : List (VRec Dt)} {v₀ : Dt}
  {ds₀ : List Dt} {T₀ : CTree} {kb : Dt} {Φ : List ℕ → ℕ → ℂ} {vac : Letter → ℕ → ℂ}

/-- **The faces after the vacuum step** (the face conjunct of the denotation). -/
theorem vac_faces_denote {e : Dt ≃ Fin r.graph.count} {e' : Dt ≃ Fin r'.graph.count} (he' : ∀ x, (e' x).val = (e x).val)
    (hcount : r'.graph.count = r.graph.count)
    (hu : UInv Kt letters decs PM st) (hD : DenotesE Kt K r nm e st) (hs : StageInv K letters r)
    (hbc : st.S.left kb ≠ st.S.left⁻¹ kb) (hWk : st.S.left (st.S.left kb) ≠ kb)
    (hcr : ∀ x ∈ r.vacCross i, x.2.1 < r.program.length)
    (hlocC : ∀ κ p inv, r.vacCross i = some (κ, p, inv) → ∀ w : Dt, (∃ f ∈ r.faces, (e w).val ∈ f.1) →
      VacLocC r nm κ p (st.S.left (st.S.left kb)) kb (st.deco.fringeLegs (st.S.right kb)) w (r.vacEntryOf (e w).val))
    (hlocN : r.vacCross i = none → ∀ w : Dt, (∃ f ∈ r.faces, (e w).val ∈ f.1) →
      VacLocN r nm (r.stretchItems (r.graph.R (e kb).val)).length kb (st.deco.fringeLegs (st.S.right kb)) w
        (r.vacEntryOf (e w).val))
    (hφ : (e (st.S.left (st.S.left kb))).val = r.graph.vacPhi i)
    (hkbF : ∀ f ∈ r.faces, r.graph.vacBeyond i ∈ f.1 → (e kb).val ∈ f.1 ∧ nextIn f.1 (r.graph.vacBeyond i) = (e kb).val)
    (hkbF' : ∀ f ∈ r.faces, (e kb).val ∈ f.1 → r.graph.vacBeyond i ∈ f.1)
    (hr' : ∀ q < (r.vacTrees i M).program.length, r'.program.word q = (r.vacTrees i M).program.word q)
    (hfaces : r'.faces = r.faces.mapIdx (r.vacNewFace i fi fj dV bV))
    (hfi : fi < r.faces.length) (hfj : fj < r.faces.length)
    (hfiφ : (e (st.S.left (st.S.left kb))).val ∈ (r.faces[fi]).1) (hfjk : (e kb).val ∈ (r.faces[fj]).1)
    (hsep : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces, st.S.left (st.S.left kb) ∈ L → kb ∉ L)
    (hfr₁ : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces, a₁ ∉ itemLegs (st.deco.reading L))
    (hfr₂ : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces, a₂ ∉ itemLegs (st.deco.reading L))
    (hne : a₁ ≠ a₂)
    (hnew : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces,
      (itemLegs ((st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading L)).Nodup)
    (hWout : ∀ L, st.pieces = [.face L] → st.S.left (st.S.left kb) ∉ L)
    (hval : ∀ k (hk : k < r.faces.length), k ≠ fi → k ≠ fj →
      ∀ l, contentMap K r' (r.faces[k]).2.2 l = contentMap K r (r.faces[k]).2.2 l)
    (hON : ∀ w ∈ st.whites, st.S.left (st.S.left kb) ∈ w.ds →
      itemLegs (st.deco.reading w.ds) = readingLegs r.program nm (Record.faceReading (r.faces[fi])))
    (hNd : readingLegs r'.program (vacNm r nm i a₁ a₂)
        (Record.faceReading ((r.faces[fi]).1, (r.vacFaceOf i (r.faces[fi])).2.1, dV)) =
      readingLegs r.program nm (Record.faceReading (r.faces[fi])) ++ [a₁])
    {V : List ℕ → ℕ → ℂ}
    (hΦ : ∀ L a, L.length = (readingLegs r.program nm (Record.faceReading (r.faces[fi]))).length →
      a < K.A.dim (st.ltr a₁).1 → Φ L a = V L a)
    (hCd : ∀ o x, o.length = (readingLegs r.program nm (Record.faceReading (r.faces[fi]))).length →
      x < K.A.dim (st.ltr a₁).1 → contentMap K r' dV (o ++ [x]) = V o x)
    {N₁ N₂ : List ℕ}
    (hNb : readingLegs r.program nm (Record.faceReading (r.faces[fj])) = N₁ ++ N₂)
    (hNb' : readingLegs r'.program (vacNm r nm i a₁ a₂)
        (Record.faceReading ((r.faces[fj]).1, (r.vacFaceOf i (r.faces[fj])).2.1, bV)) = N₁ ++ a₂ :: N₂)
    {β : ℕ → ℂ}
    (hCb : ∀ L₁ L₂ x, L₁.length = N₁.length → L₂.length = N₂.length →
      contentMap K r' bV (L₁ ++ x :: L₂) = contentMap K r (r.faces[fj]).2.2 (L₁ ++ L₂) * β x)
    (hβ : ∀ x, x < K.A.dim (st.ltr a₂).1 → β x = vac M x) :
    ∃ outer inner, r'.faces = outer :: inner ∧
      (∃ ds₀', (st.vacExitN pre post v₀ ds₀ T₀ kb M a₁ a₂ Φ vac).pieces = [.face ds₀'] ∧
        FaceMatch K r' (vacNm r nm i a₁ a₂) e' (st.vacExitN pre post v₀ ds₀ T₀ kb M a₁ a₂ Φ vac).frame.dc.entry
          (st.vacExitN pre post v₀ ds₀ T₀ kb M a₁ a₂ Φ vac).ltr outer ds₀'
          (st.vacExitN pre post v₀ ds₀ T₀ kb M a₁ a₂ Φ vac).outerMap
          (st.vacExitN pre post v₀ ds₀ T₀ kb M a₁ a₂ Φ vac).frame.outerReading) ∧
      ∃ ws : List (WRec Dt), ws.Perm (st.vacExitN pre post v₀ ds₀ T₀ kb M a₁ a₂ Φ vac).whites ∧
        List.Forall₂ (fun f (w : WRec Dt) =>
          FaceMatch K r' (vacNm r nm i a₁ a₂) e' (st.vacExitN pre post v₀ ds₀ T₀ kb M a₁ a₂ Φ vac).frame.dc.entry
            (st.vacExitN pre post v₀ ds₀ T₀ kb M a₁ a₂ Φ vac).ltr f w.ds w.R
            ((st.vacExitN pre post v₀ ds₀ T₀ kb M a₁ a₂ Φ vac).frame.dc.reading w.ds)) inner ws := by
  have hnd := hs.facesNodup.1
  have hlen := hs.facesNodup.2.2
  have hlt := hs.facesNodup.2.1
  have holdI : ∀ f ∈ r.faces, ∀ it ∈ f.2.1.flatten, VacOld r it := fun f hf it hit => by
    obtain ⟨E, hE, hitE⟩ := List.mem_flatten.mp hit
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hE
    obtain ⟨w, -, hEw⟩ := vac_mem_entries (e := e) hnd hf (hlt f hf) (hlen f hf) (List.getElem_mem hj)
    rw [hEw] at hitE
    exact vac_entry_old hs _ it hitE
  have hnodes : ∀ f ∈ r.faces, ∀ it ∈ f.2.1.flatten, it.node < r.program.length :=
    fun f hf it hit => (holdI f hf it hit).2
  -- the matches transfer the enumeration
  have hE' : ∀ {f ds R rd}, FaceMatch K r' (vacNm r nm i a₁ a₂) e
      (st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.entry st.ltr f ds R rd →
      FaceMatch K r' (vacNm r nm i a₁ a₂) e' (st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.entry st.ltr f ds R rd := by
    intro f ds R rd h
    have hdo : dartsOf e' f.1 = dartsOf e f.1 := by
      unfold dartsOf
      refine List.filterMap_congr rfl fun j _ => ?_
      by_cases h₁ : j < r.graph.count
      · have h₂ : j < r'.graph.count := hcount ▸ h₁
        rw [dif_pos h₂, dif_pos h₁]
        congr 1
        apply e'.injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        rw [he', Equiv.apply_symm_apply]
      · have h₂ : ¬ j < r'.graph.count := hcount ▸ h₁
        rw [dif_neg h₂, dif_neg h₁]
    obtain ⟨h₁, h₂⟩ := h
    exact ⟨by rw [hdo]; exact h₁, by rw [hdo]; exact h₂⟩
  -- one face, by its place
  have key : ∀ k (hk : k < r.faces.length) (ds : List Dt) (R : List ℕ → ℂ) (s s' : ℕ),
      ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces →
      FaceMatch K r nm e st.deco.entry st.ltr r.faces[k] ds R ((st.deco.reading ds).rotate s) →
      (st.S.left (st.S.left kb) ∈ ds → s = 0 ∧ s' = 0 ∧ ∃ w ∈ st.whites, w.ds = ds) →
      (st.S.left (st.S.left kb) ∉ ds → kb ∉ ds →
        ((st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading ds).rotate s' =
          ((st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading ds).rotate s) →
      FaceMatch K r' (vacNm r nm i a₁ a₂) e' (st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.entry st.ltr
        (r.vacNewFace i fi fj dV bV k r.faces[k]) ds
        (vacMapN M a₁ a₂ Φ vac (itemLegs ((st.deco.reading ds).rotate s))
          (itemLegs (((st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading ds).rotate s')) R)
        (((st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.reading ds).rotate s') := by
    intro k hk ds R s s' hL hm hdisk hsame
    have hf : r.faces[k] ∈ r.faces := List.getElem_mem hk
    obtain ⟨ds', R', rd', hm', hcyc, hdsf'⟩ := vac_faces_state hu hD _ hf
    have hdsf : ∀ w, w ∈ ds ↔ w ∈ dartsOf e (r.faces[k]).1 := by
      obtain ⟨-, j, t, hds, -⟩ := hm
      intro w; rw [hds, List.mem_rotate]
    have hcycd : IsCycleList (facePerm st.S) ds := by
      rcases List.mem_append.mp hL with h | h
      · exact (hu.records.whiteCycle ds h).1
      · exact (hu.records.outerCycle ds h).1
    have hrot : ∀ (l : List SymPlGH.Decision.Even.Open.Item) (n : ℕ),
        (itemLegs (l.rotate n)).Nodup ↔ (itemLegs l).Nodup :=
      fun l n => ((List.rotate_perm l n).filterMap _).nodup_iff
    by_cases hkfi : k = fi
    · -- the disk
      subst hkfi
      have hW : st.S.left (st.S.left kb) ∈ ds := (hdsf _).mpr ((vac_mem_dartsOf e).mpr hfiφ)
      obtain ⟨hs0, hs0', w, hw, hwds⟩ := hdisk hW
      subst hs0; subst hs0'
      simp only [List.rotate_zero] at hm ⊢
      have hc : (r.vacNewFace i k fj dV bV k r.faces[k]) = ((r.faces[k]).1, (r.vacFaceOf i r.faces[k]).2.1, dV) := by
        simp [Record.vacNewFace]
      rw [hc]
      exact hE' (vac_faceMatch_disk (pre := pre) (post := post) (v₀ := v₀) (ds₀ := ds₀) (T₀ := T₀) (M := M) (Φ := Φ)
        (vac := vac) hbc hWk hnd hlen hlt hnodes hcr hlocC hlocN hφ hkbF hkbF' hf hm hcyc hcycd hW (hsep ds hL)
        (by rw [← hwds]; exact hON w hw (by rw [hwds]; exact hW)) (hnew ds hL) hr' dV hNd hΦ hCd)
    · by_cases hkfj : k = fj
      · -- the face beyond
        subst hkfj
        have hK : kb ∈ ds := (hdsf _).mpr ((vac_mem_dartsOf e).mpr hfjk)
        have hc : (r.vacNewFace i fi k dV bV k r.faces[k]) = ((r.faces[k]).1, (r.vacFaceOf i r.faces[k]).2.1, bV) := by
          simp [Record.vacNewFace, hkfi]
        rw [hc]
        exact hE' (vac_faceMatch_beyond (pre := pre) (post := post) (v₀ := v₀) (ds₀ := ds₀) (T₀ := T₀) (M := M)
          (Φ := Φ) (vac := vac) hbc hWk hnd hlen hlt hnodes hcr hlocC hlocN hφ hkbF hkbF' hf hm hcyc hcycd hK
          (hsep ds hL) (hfr₁ ds hL) hne ((hrot _ _).mpr (hnew ds hL)) hr' bV hNb hNb' hCb hβ)
      · -- an untouched face
        have hW : st.S.left (st.S.left kb) ∉ ds := fun h =>
          hkfi (vac_face_idx_eq hnd hk hfi ((vac_mem_dartsOf e).mp ((hdsf _).mp h)) hfiφ)
        have hK : kb ∉ ds := fun h =>
          hkfj (vac_face_idx_eq hnd hk hfj ((vac_mem_dartsOf e).mp ((hdsf _).mp h)) hfjk)
        have hc : (r.vacNewFace i fi fj dV bV k r.faces[k]) =
            ((r.faces[k]).1, (r.vacFaceOf i r.faces[k]).2.1, (r.faces[k]).2.2) := by
          simp [Record.vacNewFace, hkfi, hkfj]
        rw [hc, hsame hW hK]
        exact hE' (vac_faceMatch_untouched (pre := pre) (post := post) (v₀ := v₀) (ds₀ := ds₀) (T₀ := T₀) (M := M)
          (Φ := Φ) (vac := vac) hbc hWk hnd hlen hlt holdI hcr hlocC hlocN hφ hkbF hkbF' hf hm hcyc hcycd hdsf hW hK
          (hfr₁ ds hL) (hfr₂ ds hL) (uinv_reading_legs_nodup hu hL) hr' (hval k hk hkfi hkfj))
  refine vac_faces_conj (e := e) hfaces hD.2.1.2.2.2.2.2.2.2 ?_ ?_
  · intro ds₀' hp hr hmo
    have hL : ds₀' ∈ st.whites.map (·.ds) ++ facePieces st.pieces := by rw [hp]; simp [facePieces]
    have ho := vac_outerReading_eq hp
    have hpX : (st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).pieces = [.face ds₀'] := hp
    have ho' := vac_outerReading_eq hpX
    show FaceMatch K r' (vacNm r nm i a₁ a₂) e' (st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).deco.entry st.ltr _ ds₀'
      (vacMapN M a₁ a₂ Φ vac (itemLegs st.frame.outerReading)
        (itemLegs (st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).frame.outerReading) st.outerMap)
      (st.vacExit₁ pre post v₀ ds₀ T₀ kb M a₁ a₂).frame.outerReading
    change FaceMatch K r nm e st.deco.entry st.ltr r.faces[0] ds₀' st.outerMap st.frame.outerReading at hmo
    rw [ho] at hmo
    rw [ho, ho']
    refine key 0 hr ds₀' st.outerMap _ _ hL hmo (fun h => absurd h (hWout ds₀' hp)) fun hW hK => ?_
    have hcycd : IsCycleList (facePerm st.S) ds₀' := (hu.records.outerCycle ds₀' (by rw [hp]; simp [facePieces])).1
    rw [(readChangeT st pre post v₀ ds₀ T₀ kb M a₁ a₂ hcycd (fun h => absurd h hW) hbc).1 hW hK]
  · intro k hk hk0 w hw hm
    have hL : w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces := List.mem_append_left _ (List.mem_map_of_mem hw)
    have := key k hk w.ds w.R 0 0 hL (by rw [List.rotate_zero]; exact hm) (fun _ => ⟨rfl, rfl, w, hw, rfl⟩)
      (fun _ _ => rfl)
    simp only [List.rotate_zero] at this
    exact this

end All

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14RecordMoveWBClearDenotesStateEntries
public import SymPlGH.Paper.Section14RecordMoveM2FacesOld

/-!
# The entries of a face after the pass of a deleted corner match (proof of Theorem 14.10, `Clearing`)

A face of the record matched by a face of the state listed as a cycle of the face walk (`FaceMatch`) is matched,
entry by entry, after the pass (`PassAt.next_face_entries`): at every dart of the face the entry of the state after
the pass (`pass_entry`) reads the legs of the items of the record after the pass (`PassAt.entry_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

namespace PassAt

variable {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt} {r₀ : Dt} {ds : List Dt}
  {T : CTree} {k : Dt} {yf ys : List ℕ}
  (P : PassAt Kt K letters decs PM r nm e st r₀ ds T k yf ys)
include P

theorem passA_enum : r.passA (e k).val = (e (st.S.right (st.S.left k))).val := by
  unfold Record.passA
  rw [P.left_eq]
  exact (P.hR _).symm

theorem passB_enum : r.passB (e k).val = (e (st.S.left (st.S.left k))).val := by
  unfold Record.passB
  rw [P.left_eq]
  exact (P.hL _).symm

/-- The stretch of `R k` reads the fringe legs of the edge before `k`. -/
theorem stretch_Rk_legs : readingLegs r.program nm (r.stretchItems (r.graph.R (e k).val)) =
    st.deco.fringeLegs (st.S.right k) := by
  have hfit : ∀ f ∈ r.stretchOf (r.graph.R (e k).val), f.2.ReadoutsFit r.program := fun f hf =>
    P.stage.fit _ (stretchOf_trees _ f hf)
  show readingLegs r.program nm (intervalItems (r.stretchOf (r.graph.R (e k).val))) = _
  rw [readingLegs_intervalItems r.program nm _ hfit]
  have h := P.hFr (st.S.right k)
  rw [← P.right_enum] at h
  exact (fringeLegs_of_matches r.program nm h).symm

/-- **The entries of a face after the pass match the items of the record after the pass**, `b ≠ k`. -/
theorem next_face_entries (hbk : st.S.left (st.S.left k) ≠ k) {dc' : Deco Dt} (hr' : dc'.right = st.S.right)
    (hfr' : dc'.fringes = Function.update (Function.update st.fringes (st.S.right k)
      (st.fringes (st.S.right k) ++ m2Renamed (st.fringes (st.S.left k)) yf)) (st.S.left k) [])
    (hseg' : dc'.seg = Function.update (Function.update st.seg (st.S.left k)
      (st.seg (st.S.left k) ++ (intervalLegs (st.fringes (st.S.left k))).map Sum.inl)) (st.S.left⁻¹ k)
      (ys.reverse.map Sum.inl ++ st.seg (st.S.left⁻¹ k)))
    {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) {dsf : List Dt} {R : List ℕ → ℂ}
    {rd : List SymPlGH.Decision.Even.Open.Item}
    (hm : FaceMatch K r nm e st.deco.entry st.ltr f dsf R rd) (hc : IsCycleList (facePerm st.S) dsf) :
    List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      dc'.entry ww.1 ww.2 = (readingLegs (r.passWs (e k).val) P.nm' its).map Sum.inl)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1)))
      (f.1.map (r.passE (e k).val f)) := by
  have hS := P.stage
  have hnd : f.1.Nodup := face_nodup hS hff
  have hlt : ∀ i ∈ f.1, i < r.graph.count := hS.facesNodup.2.1 f hff
  have hlen : f.2.1.length = f.1.length := hS.facesNodup.2.2 f hff
  have hbk' : r.passB (e k).val ≠ (e k).val := by
    rw [P.passB_enum]; exact fun h => hbk (e.injective (Fin.ext h))
  obtain ⟨j, t, hds, -, -⟩ := hm.2
  have hc_l : IsCycleList (facePerm st.S) (dartsOf e f.1) := by rw [hds] at hc; exact IsCycleList.of_rotate_old hc
  have hDl := dartsOf_length e f.1 hlt
  rw [forall₂_entries_iff hc_l]
  refine ⟨by simp [hDl], fun n hn hn' => ?_⟩
  set w := (dartsOf e f.1)[n]
  have hwe : (e w).val = f.1[n]'(by rw [← hDl]; exact hn) := dartsOf_getElem e f.1 hlt n hn
  have hwf : (e w).val ∈ f.1 := by rw [hwe]; exact List.getElem_mem _
  simp only [List.getElem_map]
  rw [← hwe]
  have hold := faceMatch_entry e hm hc hnd hlt hlen hwf
  have hyf : intervalLegs (m2Renamed (st.fringes (st.S.left k)) yf) = yf := by
    refine intervalLegs_m2Renamed _ _ P.OL_nodup ?_
    have := congrArg List.length P.yf_letters
    simp only [List.length_map] at this
    exact this.symm
  rw [pass_entry st.S st.deco dc' rfl hr' k yf ys hfr' hseg' st.C.pairInvolutive P.ne P.loop hbk hyf w,
    P.entry_legs hbk' hff hwf]
  have ea : (e w).val = r.passA (e k).val ↔ w = st.S.right (st.S.left k) := by
    rw [P.passA_enum]; exact ⟨fun h => e.injective (Fin.ext h), fun h => by rw [h]⟩
  have eb : (e w).val = r.passB (e k).val ↔ w = st.S.left (st.S.left k) := by
    rw [P.passB_enum]; exact ⟨fun h => e.injective (Fin.ext h), fun h => by rw [h]⟩
  have ek : (e w).val = (e k).val ↔ w = k := ⟨fun h => e.injective (Fin.ext h), fun h => by rw [h]⟩
  by_cases ha : w = st.S.right (st.S.left k)
  · rw [if_pos ha, if_pos (ea.mpr ha), hold, ← List.map_drop]
    rfl
  · rw [if_neg ha, if_neg (fun h => ha (ea.mp h))]
    by_cases hb : w = st.S.left (st.S.left k)
    · rw [if_pos hb, if_pos (eb.mpr hb), hold, List.map_append]
      rfl
    · rw [if_neg hb, if_neg (fun h => hb (eb.mp h))]
      by_cases hk : w = k
      · rw [if_pos hk, if_pos (ek.mpr hk)]
        subst hk
        -- the old entry of `k`: the fringe legs of `R k`, then the white corner
        have hT := take_stretch hS hff hwf
        have hsplit : readingLegs r.program nm (faceItems f (e w).val) =
            readingLegs r.program nm ((faceItems f (e w).val).take (r.passNR (e w).val)) ++
              readingLegs r.program nm ((faceItems f (e w).val).drop (r.passNR (e w).val)) := by
          rw [← readingLegs_cat, List.take_append_drop]
        have hA : readingLegs r.program nm ((faceItems f (e w).val).take (r.passNR (e w).val)) =
            st.deco.fringeLegs (st.S.right w) := by rw [hT]; exact P.stretch_Rk_legs
        have hold' := hold
        unfold Deco.entry at hold'
        rw [show st.deco.right = ⇑st.S.right from rfl, right_facePerm_inv, hsplit, hA, List.map_append] at hold'
        have hseg := List.append_cancel_left hold'
        simp only [List.map_append, hA, List.append_assoc]
        rw [hseg]
      · rw [if_neg hk, if_neg (fun h => hk (ek.mp h)), hold]

end PassAt

end SymPlGH.Paper.Section14Record

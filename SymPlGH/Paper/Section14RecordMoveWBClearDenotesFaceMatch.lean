module

public import SymPlGH.Paper.Section14RecordMoveWBClearDenotesReading

/-!
# A face of the record after the pass of a deleted corner matches (proof of Theorem 14.10, `Clearing`)

A face of the record matched by a face of the state listed as a cycle of the face walk is matched, after the pass,
by the same face of the state listed from any dart, read on the decorations after the pass, when its map after the
pass is, at every labelling of the legs, its old map times the cup joining `yf` to `ys` exactly when the face holds
`k` (`PassAt.next_faceMatch`): the entries match (`PassAt.next_face_entries`), the reading is the new reading of the
record rotated (`reading_rotate_of_entries`), and the content of the face of `k` is the cup over the old content at
the letter of the cut (`passRec_cupContent`, `content_step`).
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

/-- The face of the record after the pass corresponding to a face before it. -/
def passFace (_P : PassAt Kt K letters decs PM r nm e st r₀ ds T k yf ys) (f : List ℕ × List (List RItem) × ℕ) :
    List ℕ × List (List RItem) × ℕ :=
  (f.1, f.1.map (r.passE (e k).val f),
    if (e k).val ∈ f.1 then cupChainTop (r.passPn (e k).val) f.2.2 r.exprs.length else f.2.2)

theorem faces_eq : (r.passRec (e k).val).faces = r.faces.map P.passFace := by
  rw [passRec_faces P.spot.fz_ne]; rfl

/-- **A face of the record after the pass matches the face of the state after the pass.** -/
theorem next_faceMatch (hK : K.DetachedLocal) (hbk : st.S.left (st.S.left k) ≠ k) {dc' : Deco Dt}
    (hr' : dc'.right = st.S.right)
    (hfr' : dc'.fringes = Function.update (Function.update st.fringes (st.S.right k)
      (st.fringes (st.S.right k) ++ m2Renamed (st.fringes (st.S.left k)) yf)) (st.S.left k) [])
    (hseg' : dc'.seg = Function.update (Function.update st.seg (st.S.left k)
      (st.seg (st.S.left k) ++ (intervalLegs (st.fringes (st.S.left k))).map Sum.inl)) (st.S.left⁻¹ k)
      (ys.reverse.map Sum.inl ++ st.seg (st.S.left⁻¹ k)))
    {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) {dsf : List Dt} {R : List ℕ → ℂ}
    {rd : List SymPlGH.Decision.Even.Open.Item}
    (hm : FaceMatch K r nm e st.deco.entry st.ltr f dsf R rd) (hc : IsCycleList (facePerm st.S) dsf)
    {dsf' : List Dt} (hds' : ∃ j, dsf' = dsf.rotate j) {rd' : List SymPlGH.Decision.Even.Open.Item}
    (hrd' : ∃ t, rd' = (dc'.reading dsf').rotate t) (hnd' : (itemLegs rd').Nodup) {R' : List ℕ → ℂ}
    (hreg : ∀ ℓ : ℕ → ℕ, R' ((itemLegs rd').map ℓ) =
      R ((itemLegs rd).map ℓ) * (if (e k).val ∈ f.1 then joinVal yf ys ℓ else 1)) :
    FaceMatch K (r.passRec (e k).val) P.nm' e dc'.entry st.ltr (P.passFace f) dsf' R' rd' := by
  have hS := P.stage
  have hs := P.spot
  have hfz := hs.fz_ne
  have hbk' : r.passB (e k).val ≠ (e k).val := by
    rw [P.passB_enum]; exact fun h => hbk (e.injective (Fin.ext h))
  have hent := P.next_face_entries hbk hr' hfr' hseg' hff hm hc
  have hprog : (r.passRec (e k).val).program = r.passWs (e k).val := passRec_program hfz
  obtain ⟨-, j₀, t₀, hds₀, hrd₀, hR₀⟩ := hm
  obtain ⟨j, rfl⟩ := hds'
  obtain ⟨t, rfl⟩ := hrd'
  -- the new reading
  obtain ⟨t₁, ht₁⟩ := reading_rotate_of_entries dc' (r.passWs (e k).val) P.nm' hent (j₀ + j)
  have hrot : dsf.rotate j = (dartsOf e f.1).rotate (j₀ + j) := by rw [hds₀, List.rotate_rotate]
  set N := readingLegs r.program nm (Record.faceReading f) with hN
  set N' := readingLegs (r.passWs (e k).val) P.nm' (Record.faceReading (P.passFace f)) with hN'
  have hfr : Record.faceReading (P.passFace f) = (f.1.map (r.passE (e k).val f)).reverse.flatten := rfl
  have hrd' : (dc'.reading (dsf.rotate j)).rotate t = (N'.map Sum.inl).rotate (t₁ + t) := by
    rw [hrot, ht₁, List.rotate_rotate, hN', hfr]
  have hN'nd : N'.Nodup := by
    have h := hnd'
    rw [hrd', ← List.map_rotate, itemLegs_map_inl] at h
    exact (List.nodup_rotate).mp h
  have hNE := P.faceReading_legs hff
  have hN'E : N' = entLegs (fun i => readingLegs (r.passWs (e k).val) P.nm' (r.passE (e k).val f i)) f.1 := by
    rw [hN', hfr, ← List.map_reverse, ← List.flatMap_def, readingLegs_reverse_flatMap]
  have hreading := P.next_reading hbk' hff
  have hlyf : yf.length = nodesLetters (r.passRec (e k).val).program (r.passPn (e k).val) := by
    rw [hprog, nodesLetters_passPn hS hs, ← P.word_eq]
    have := congrArg List.length P.yf_letters
    simp only [List.length_map] at this
    rw [this, P.word_length]
  have hlen : ys.length = yf.length := by
    rw [P.ys_length]
    have := congrArg List.length P.yf_letters
    simp only [List.length_map] at this
    rw [this, P.word_length]
  refine ⟨by rw [hprog]; exact hent, j₀ + j, t₁ + t, hrot, by rw [hprog]; exact hrd', ?_⟩
  rw [hprog]
  refine content_step (dim := K.A.dim) (ltr := st.ltr) (q := (e k).val ∈ f.1) hrd₀ hR₀ hrd' hN'nd hlen hreg ?_ ?_
  · intro hk
    obtain ⟨Pr, Sf, h₁, h₂, h₃⟩ := hreading.2 hk
    refine ⟨Pr, Sf, hNE.trans h₁, hN'E.trans h₂, fun p u v s hp hu hv => ?_⟩
    have hcf : r.passCupFace (e k).val = f := passCupFace_eq hS hs hff hk
    show contentMap K (r.passRec (e k).val) (if (e k).val ∈ f.1 then _ else _) _ = _
    rw [if_pos hk]
    have := passRec_cupContent hK hS hs p u v s (by rw [hp, h₃]) (by rw [hu, hlyf]) hv
    rw [hcf] at this
    exact this
  · intro hk
    refine ⟨hN'E.trans ((hreading.1 hk).trans hNE.symm), fun l => ?_⟩
    show contentMap K (r.passRec (e k).val) (if (e k).val ∈ f.1 then _ else _) l = _
    rw [if_neg hk]
    obtain ⟨its, hl, -⟩ := hS.contentItems _ hff
    rw [passRec_contentMap_old hK hS hs (lt_of_exprLegs_some hl)]

end PassAt

end SymPlGH.Paper.Section14Record

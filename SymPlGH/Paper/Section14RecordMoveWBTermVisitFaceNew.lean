module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitFaceLabel

/-!
# The unshaded bigon on records: the content of a face after the visit (Theorem 14.10, `The diagram`)

A labelling valid on the new reading of a face is valid on the old reading renamed (`VisitCtx.old_valid`). When the
old content has the old map through labellings and the map after the visit is the old map at the renamed legs times
the joins of the gap cups, the content after the visit has the map after the visit through labellings
(`VisitCtx.face_labelMatch`).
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

/-- **A labelling valid on the new reading of a face is valid on the old reading renamed.** -/
theorem old_valid {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (dim : ℕ → ℕ) (ℓ : ℕ → ℕ)
    (hv : ∀ n ∈ readingLegs r.program (visitNm r e nm pl V) (Record.faceReading (V.faceAfter r f)),
      ℓ n < dim (t.ltr n).1) :
    ∀ n ∈ readingLegs r.program nm (Record.faceReading f),
      ℓ (visitRen pl.ps (hostTagged t.S pl.L pl.fsd pl.csd) n) < dim (t.ltr n).1 := by
  intro n hn
  unfold readingLegs at hn
  obtain ⟨y, hy, hny⟩ := List.mem_flatMap.mp hn
  have hrot := c.visit_reading_rotate hf
  have hy' : y ∈ ((WBVisitKeys.startReading (V.faceCups r f) (Record.faceReading (V.faceAfter r f))).filter
      fun it => !WBVisitKeys.inCups (V.faceCups r f) it).map (V.unrename r) := by
    rw [hrot]; exact List.mem_rotate.mpr hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy'
  obtain ⟨hxN', hxc⟩ := List.mem_filter.mp hx
  have hxN : x ∈ Record.faceReading (V.faceAfter r f) := by
    unfold WBVisitKeys.startReading at hxN'
    split at hxN'
    · exact List.mem_rotate.mp hxN'
    · exact hxN'
  have hxc' : WBVisitKeys.inCups (V.faceCups r f) x = false := by simpa using hxc
  have hl := c.single_legs hf x hxN hxc'
  have hm : visitRen pl.ps (hostTagged t.S pl.L pl.fsd pl.csd) n ∈ x.legs r.program (visitNm r e nm pl V) := by
    rw [hl]; exact List.mem_map_of_mem hny
  have := hv _ (List.mem_flatMap.mpr ⟨x, hxN, hm⟩)
  rwa [c.ren_letters] at this

section Rec

variable (hF : r.FormsSound K Kt) (hK : K.DetachedLocal) (PL : PassLaws Kt letters)
  (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
  (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (hrot : ops.rotInv = true)
include hF hK PL M hbl hrot

/-- **The content of a face after the visit has the map after the visit**, through labellings. -/
theorem face_labelMatch {fi : ℕ} (hfi : fi < r.faces.length) {ds : List Dt}
    (hds : ∀ w, w ∈ ds ↔ w ∈ dartsOf e (WBVisitKeys.faceAt r fi).1) {R R' : List ℕ → ℂ}
    {rd rd' : List SymPlGH.Decision.Even.Open.Item}
    (hold : LabelMatch K.A.dim t.ltr (readingLegs r.program nm (Record.faceReading (WBVisitKeys.faceAt r fi))) rd R
      (contentMap K r (r.contentOf fi)))
    (hrd' : ∀ n, n ∈ itemLegs rd' ↔ n ∈ readingLegs (V.visitRecord r ops).program (visitNm r e nm pl V)
      (Record.faceReading (V.faceAfter r (WBVisitKeys.faceAt r fi))))
    (hR' : ∀ ℓ : ℕ → ℕ, Valid Kt.dim ((itemLegs rd').map t.ltr) ((itemLegs rd').map ℓ) →
      R' ((itemLegs rd').map ℓ) = R ((itemLegs rd).map (ℓ ∘ visitRen pl.ps (hostTagged t.S pl.L pl.fsd pl.csd))) *
        joinsVal (faceGapCups t.S (hostTagged t.S pl.L pl.fsd pl.csd) ds) ℓ) :
    LabelMatch K.A.dim t'.ltr (readingLegs (V.visitRecord r ops).program (visitNm r e nm pl V)
      (Record.faceReading (V.faceAfter r (WBVisitKeys.faceAt r fi)))) rd' R'
      (contentMap K (V.visitRecord r ops) ((V.visitRecord r ops).contentOf fi)) := by
  have hs := c.visitSpot
  have hS := c.si
  have hdim : K.A.dim = Kt.dim := c.den.1
  have hf : WBVisitKeys.faceAt r fi ∈ r.faces := by
    unfold WBVisitKeys.faceAt; rw [List.getD_eq_getElem _ _ hfi]; exact List.getElem_mem hfi
  obtain ⟨g', hfa', -, ⟨more, -, hprog'⟩⟩ := WBVisitKeys.visitRecord_main hS hF hs hK hdim PL M hbl ops hrot
  have hval := WBVisitKeys.visitRecord_values (r := r) (V := V) hK hdim PL ops hrot M hbl (W := (V.visitBase r).itemWord)
    (fun a => Record.itemWord_length _ a) hs.PQ_lt (fun fj hfj => WBVisitKeys.faceFacts hs hS hfj)
    (WBVisitKeys.visitBase_gstate hS hF hK) (fun fj hfj => WBVisitKeys.visitBase_faceAt hs hS hF hfj) fi hfi
  have hNlt : ∀ it ∈ Record.faceReading (V.faceAfter r (WBVisitKeys.faceAt r fi)), it.node < r.program.length :=
    fun it hit => WBVisitKeys.newReading_node_lt hS hs hfi hit
  intro ℓ hv
  rw [c.vf.ltr] at hv
  rw [hprog', readingLegs_append_prog _ _ _ _ hNlt] at hv
  have hvN := (visit_valid_map_iff _ _ _ _).mp hv
  have hv' : Valid Kt.dim ((itemLegs rd').map t.ltr) ((itemLegs rd').map ℓ) := by
    refine (visit_valid_map_iff _ _ _ _).mpr fun n hn => ?_
    have h₁ := (hrd' n).mp hn
    rw [hprog', readingLegs_append_prog _ _ _ _ hNlt] at h₁
    rw [← hdim]; exact hvN n h₁
  rw [hR' ℓ hv']
  have hvO : Valid K.A.dim ((readingLegs r.program nm (Record.faceReading (WBVisitKeys.faceAt r fi))).map t.ltr)
      ((readingLegs r.program nm (Record.faceReading (WBVisitKeys.faceAt r fi))).map
        (ℓ ∘ visitRen pl.ps (hostTagged t.S pl.L pl.fsd pl.csd))) :=
    (visit_valid_map_iff _ _ _ _).mpr (c.old_valid hf K.A.dim ℓ hvN)
  rw [hold _ hvO]
  have hcn := WBVisitKeys.content_names (r := r) (V := V) (s' := V.visitRecord r ops) (more := more)
    (fun a => Record.itemWord_length (V.visitBase r) a) hfi g' (hfa' fi hfi)
    hprog' hNlt hval (WBVisitKeys.visitBase_gstate hS hF hK) (WBVisitKeys.visitBase_faceAt hs hS hF hfi)
    (WBVisitKeys.faceFacts hs hS hfi) (nm := nm) (nm' := visitNm r e nm pl V) (ren := visitRen pl.ps (hostTagged t.S pl.L pl.fsd pl.csd)) (c.single_legs hf) ℓ
  rw [hcn, c.cups_joins hf hds ℓ]
  rw [List.map_map]

end Rec

end VisitCtx

end Ctx

end SymPlGH.Paper.Section14Record

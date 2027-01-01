module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitFaceNew

/-!
# The unshaded bigon on records: a face matched after the visit (Theorem 14.10, `The diagram`)

A face of the record after the visit is matched by the face of the state after the visit with the same darts
(`VisitCtx.faceMatch_new`): its entries name the entries after the visit, its reading is a rotation of the reading
of the state, and its content has the map of the state through labellings.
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

theorem visit_dartsOf_congr {m m' : ℕ} (e₁ : Dt ≃ Fin m) (e₂ : Dt ≃ Fin m') (h : ∀ x, (e₂ x).val = (e₁ x).val)
    (l : List ℕ) : dartsOf e₂ l = dartsOf e₁ l := by
  have hm : m = m' := by
    have h₁ := Fintype.card_congr e₁
    have h₂ := Fintype.card_congr e₂
    simp only [Fintype.card_fin] at h₁ h₂
    omega
  subst hm
  unfold dartsOf
  refine List.filterMap_congr rfl fun i _ => ?_
  by_cases hi : i < m
  · simp only [hi, dite_true, Option.some.injEq]
    apply e₂.injective
    apply Fin.ext
    have h1 := h (e₂.symm ⟨i, hi⟩)
    have h2 := h (e₁.symm ⟨i, hi⟩)
    simp only [Equiv.apply_symm_apply] at h1 h2 ⊢
    omega
  · simp only [dif_neg hi]

theorem visit_forall₂_imp_right {α β : Type} {P Q : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → (∀ a b, b ∈ l₂ → P a b → Q a b) → List.Forall₂ Q l₁ l₂
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons h hr, hq => .cons (hq _ _ List.mem_cons_self h)
      (visit_forall₂_imp_right hr fun a b hb => hq a b (List.mem_cons_of_mem _ hb))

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

/-- **A face of the record after the visit is matched** by the face of the state after the visit with the same
darts, when the map of the state after the visit is the old map at the renamed legs times the joins of the gap
cups. -/
theorem faceMatch_new {e' : Dt ≃ Fin (V.visitRecord r ops).graph.count} (he' : ∀ x, (e' x).val = (e x).val)
    {fi : ℕ} (hfi : fi < r.faces.length) {f' : List ℕ × List (List RItem) × ℕ}
    (hf' : (V.visitRecord r ops).faces[fi]? = some f') {ds : List Dt} {R R' : List ℕ → ℂ}
    {rd rd' : List SymPlGH.Decision.Even.Open.Item}
    (hold : FaceMatch K r nm e t.deco.entry t.ltr (WBVisitKeys.faceAt r fi) ds R rd)
    (hndO : (itemLegs rd).Nodup) (hndN : (itemLegs rd').Nodup)
    (hrd' : ∃ s, rd' = (t'.deco.reading ds).rotate s)
    (hR' : ∀ ℓ : ℕ → ℕ, Valid Kt.dim ((itemLegs rd').map t.ltr) ((itemLegs rd').map ℓ) →
      R' ((itemLegs rd').map ℓ) = R ((itemLegs rd).map (ℓ ∘ visitRen pl.ps (hostTagged t.S pl.L pl.fsd pl.csd))) *
        joinsVal (faceGapCups t.S (hostTagged t.S pl.L pl.fsd pl.csd) ds) ℓ) :
    FaceMatch K (V.visitRecord r ops) (visitNm r e nm pl V) e' t'.deco.entry t'.ltr f' ds R' rd' := by
  have hs := c.visitSpot
  have hS := c.si
  have hf : WBVisitKeys.faceAt r fi ∈ r.faces := by
    unfold WBVisitKeys.faceAt; rw [List.getD_eq_getElem _ _ hfi]; exact List.getElem_mem hfi
  obtain ⟨hE₀, j, t₀, hds, hrd, hC₀⟩ := hold
  obtain ⟨hold', hcyc, hwhite⟩ := c.visit_face_facts hf
  -- the shape of the face after the visit
  have hsh := congrArg (fun l => l[fi]?) (V.visitRecord_shape r ops)
  simp only [List.getElem?_map, hf', List.getElem?_eq_getElem hfi, Option.map_some, Option.some.injEq] at hsh
  have hf₁ : f'.1 = (WBVisitKeys.faceAt r fi).1 := by
    have := congrArg Prod.fst hsh
    simp only [WBVisitKeys.faceAfter] at this
    rw [this]; unfold WBVisitKeys.faceAt; rw [List.getD_eq_getElem _ _ hfi]
  have hf₂ : f'.2.1 = (V.faceAfter r (WBVisitKeys.faceAt r fi)).2.1 := by
    have := congrArg Prod.snd hsh
    simp only at this
    rw [this]; unfold WBVisitKeys.faceAt; rw [List.getD_eq_getElem _ _ hfi]
  have hfi' : fi < (V.visitRecord r ops).faces.length := by
    rw [WBVisitKeys.visitRecord_faces_length]; exact hfi
  have hf₃ : f'.2.2 = (V.visitRecord r ops).contentOf fi := by
    unfold Record.contentOf
    rw [List.getD_eq_getElem _ _ hfi']
    rw [List.getElem?_eq_getElem hfi', Option.some.injEq] at hf'
    rw [hf']
  have hD : dartsOf e' f'.1 = dartsOf e (WBVisitKeys.faceAt r fi).1 := by
    rw [hf₁]; exact visit_dartsOf_congr e e' he' _
  have hread : Record.faceReading f' = Record.faceReading (V.faceAfter r (WBVisitKeys.faceAt r fi)) := by
    unfold Record.faceReading; rw [hf₂]
  have hNlt : ∀ it ∈ Record.faceReading (V.faceAfter r (WBVisitKeys.faceAt r fi)), it.node < r.program.length :=
    fun it hit => WBVisitKeys.newReading_node_lt hS hs hfi hit
  obtain ⟨-, -, -, ⟨more, -, hprog'⟩⟩ := WBVisitKeys.visitRecord_main hS hF hs hK c.den.1 PL M hbl ops hrot
  -- the entries
  have hE' : List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      t'.deco.entry ww.1 ww.2 = (readingLegs (V.visitRecord r ops).program (visitNm r e nm pl V) its).map Sum.inl)
      ((dartsOf e' f'.1).zip ((dartsOf e' f'.1).rotate ((dartsOf e' f'.1).length - 1))) f'.2.1 := by
    rw [hD, hf₂]
    refine visit_forall₂_imp_right (c.faceEntries_new hf hold' hwhite hcyc) fun ww its hits h => ?_
    rw [h, hprog', readingLegs_append_prog _ _ _ _ fun it hit => hNlt it ?_]
    unfold Record.faceReading
    exact List.mem_flatten.mpr ⟨its, List.mem_reverse.mpr hits, hit⟩
  obtain ⟨s, hs'⟩ := hrd'
  refine faceMatch_of_entries t'.deco t'.ltr f' ds R' rd' hE' (j := j) (by rw [hD]; exact hds) (s := s) hs' hndN ?_
  -- the content
  intro ℓ hv
  have hOnd : (readingLegs r.program nm (Record.faceReading (WBVisitKeys.faceAt r fi))).Nodup := by
    have := hndO
    rw [hrd, itemLegs_map_inl_rotate] at this
    exact List.nodup_rotate.mp this
  have hLM := (labelMatch_iff (dim := K.A.dim) (ltr := t.ltr) (R := R) hrd hOnd).mpr hC₀
  have hmem : ∀ n, n ∈ itemLegs rd' ↔ n ∈ readingLegs (V.visitRecord r ops).program (visitNm r e nm pl V)
      (Record.faceReading (V.faceAfter r (WBVisitKeys.faceAt r fi))) := by
    obtain ⟨t₁, ht₁⟩ := reading_rotate_of_entries t'.deco (V.visitRecord r ops).program (visitNm r e nm pl V) hE' j
    intro n
    rw [hs', hds, ← hD, ht₁, List.rotate_rotate, itemLegs_map_inl_rotate, List.mem_rotate]
    unfold Record.faceReading at hread ⊢
    rw [← hread]
  have hds' : ∀ w, w ∈ ds ↔ w ∈ dartsOf e (WBVisitKeys.faceAt r fi).1 := fun w => by rw [hds, List.mem_rotate]
  have := c.face_labelMatch hF hK PL M hbl ops hrot hfi hds' hLM hmem hR'
  rw [hread] at hv
  rw [hf₃, hread]
  exact this ℓ hv

end Rec

end VisitCtx

end Ctx

end SymPlGH.Paper.Section14Record

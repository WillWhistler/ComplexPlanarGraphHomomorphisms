module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCoreContent
public import SymPlGH.Paper.Section14RecordMoveM2FacesCycle
public import SymPlGH.Paper.Section14RecordMoveM2FacesLegs
public import SymPlGH.Paper.Section14RecordMoveM2FacesOld
public import SymPlGH.Paper.Section14RecordMoveM2FacesMoved
public import SymPlGH.Paper.Section14RecordMoveM2InvRunExprs

/-!
# A face of the record after the clearing matches the cleared state (proof of Theorem 14.10, `Clearing`)

A face of the record that matched a white face of the state (`FaceMatch`) matches, after the clearing, the face of
the cleared state with the same darts: the entries are the new entries (`VertexClearedAt.entry_match`), the reading
is read from them, and the content is the old content with the cups of the face placed
(`VertexClearedAt.face_content_new`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The enumeration of the darts of the cleared record**: the darts are those of the record. -/
def clearEnum (r : Record) (x : ℕ) (e : Dt ≃ Fin r.graph.count) : Dt ≃ Fin (r.clearVertex x).graph.count :=
  e.trans (finCongr (congrArg DartCode.count (r.clearVertex_graph x).symm))

@[simp] theorem clearEnum_val (r : Record) (x : ℕ) (e : Dt ≃ Fin r.graph.count) (d : Dt) :
    (clearEnum r x e d).val = (e d).val := rfl

theorem dartsOf_clearEnum (r : Record) (x : ℕ) (e : Dt ≃ Fin r.graph.count) (l : List ℕ) :
    dartsOf (clearEnum r x e) l = dartsOf e l := by
  have hc : (r.clearVertex x).graph.count = r.graph.count := by rw [r.clearVertex_graph x]
  unfold dartsOf
  congr 1
  funext i
  by_cases hi : i < r.graph.count
  · rw [dif_pos (hc ▸ hi), dif_pos hi]
    congr 1
  · rw [dif_neg (by rw [hc]; exact hi), dif_neg hi]

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} : ∀ {A : List α} {B : List β}, List.Forall₂ R A B →
    ∀ a ∈ A, ∃ b, R a b
  | [], [], .nil, _, ha => by simp at ha
  | _ :: _, b :: _, .cons h₁ h₂, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b, h₁⟩
    · exact forall₂_mem_left h₂ a ha

theorem itemLegs_rotate_inl (L : List ℕ) (t : ℕ) : itemLegs ((L.map Sum.inl).rotate t) = L.rotate t := by
  rw [← List.map_rotate, itemLegs_map_inl]

theorem key_lt_freshKey_cv {r : Record} {it : RItem} (hit : it ∈ r.allItems) : it.key < r.freshKey := by
  unfold Record.freshKey
  have : it.key ∈ (r.trees.flatMap RTree.keys) ++ r.allItems.map RItem.key :=
    List.mem_append_right _ (List.mem_map_of_mem hit)
  have := le_foldr_max_cv this
  omega


section Match

variable {Kt : OpenKit} {K : RecordKit} {r : Record} {nm g : Naming}
    {e : Dt ≃ Fin r.graph.count} {S S₃ : OState Dt} {x : Dt} {u : VRec Dt} {dsx : List Dt} {chR : List RTree}
    {gpR : List (Option ℕ)} {ws : WordProgram} {chS : List CTree} {cu : List (Word × List ℕ × List ℕ)}
    {ms : List (List Decision.Even.Open.Item)} {σ : ℕ → ℕ}

theorem zip_map_fst_val {α β γ δ : Type} (F : α → δ) : ∀ (A : List (α × β)) (B : List γ),
    (A.zip B).map (fun p => (F p.1.1, p.2)) = ((A.map Prod.fst).map F).zip B
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: A, b :: B => by simp [zip_map_fst_val F A B]

/-- The slots of a face listed as a cycle of the face walk: the dart before `w` is `φ⁻¹ w`. -/
theorem slot_of_cycle {φ : Equiv.Perm Dt} {D : List Dt} (hc : IsCycleList φ D) :
    ∀ ww ∈ D.zip (D.rotate (D.length - 1)), ww.1 ∈ D ∧ φ ww.2 = ww.1 := by
  have hF : List.Forall₂ (fun a b => a = b) (D.zip (D.rotate (D.length - 1))) (D.zip (D.rotate (D.length - 1))) :=
    List.forall₂_refl _
  obtain ⟨-, hk⟩ := (forall₂_entries_iff hc _ _).mp hF
  intro ww hww
  obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hww
  have hkD : k < D.length := by simp at hk'; omega
  have e₁ := hk k hkD hk'
  rw [← e₁]
  exact ⟨List.getElem_mem _, by simp⟩

/-- **The facts of the slots of a face of the record** matched by a white face of the state: the white corner of
each slot, the walk, the colour; the entries start with the stretches, which read the fringes; the items are of the
program and below the fresh key. -/
theorem slot_facts {letters : List ℕ} (hI : StageInv K letters r)
    (hitm : ∀ it ∈ r.allItems, it ∈ r.rtrees.flatMap RTree.ritems)
    (hR : ∀ d, (e (S.S.right d)).val = r.graph.right.getD (e d) 0)
    (hFr : ∀ d, List.Forall₂ (fun (f : Bool × CTree) (t : Bool × RTree) => f.1 = t.1 ∧
      CTree.Matches Kt f.1 f.2 (t.2.toCTree r.program nm)) (S.fringes d) ((r.stretches.lookup (e d).val).getD []))
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {ds : List Dt}
    (hc : IsCycleList (facePerm S.S) ds) (hwhite : ∀ d ∈ ds, S.C.faceColour d = false) {j : ℕ}
    (hds : ds = (dartsOf e f.1).rotate j) :
    (∀ ww ∈ (dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1)),
      S.black (S.S.right ww.2) = false ∧ S.S.left (S.S.right ww.2) = ww.1 ∧ S.C.faceColour ww.1 = false) ∧
    (∀ p ∈ ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))).zip f.2.1,
      r.stretchItems (r.graph.R (e p.1.1).val) <+: p.2 ∧
      readingLegs r.program nm (r.stretchItems (r.graph.R (e p.1.1).val)) = S.deco.fringeLegs (S.S.right p.1.1) ∧
      ∀ it ∈ p.2, it.node < r.program.length ∧ it.key < r.freshKey) := by
  have hlt : ∀ i ∈ f.1, i < r.graph.count := hI.facesNodup.2.1 f hf
  set D := dartsOf e f.1 with hD
  have hcD : IsCycleList (facePerm S.S) D := by rw [hds] at hc; exact IsCycleList.of_rotate_old hc
  have hDm := dartsOf_map_val e f.1 hlt
  refine ⟨fun ww hww => ?_, fun p hp => ?_⟩
  · obtain ⟨hw, hφ⟩ := slot_of_cycle hcD ww hww
    have hwc : S.C.faceColour ww.1 = false := hwhite _ (by rw [hds]; exact List.mem_rotate.mpr hw)
    have hfw : S.S.left (S.S.right ww.2) = ww.1 := hφ
    refine ⟨?_, hfw, hwc⟩
    show S.C.faceColour (S.S.left (S.S.right ww.2)) = false
    rw [hfw]
    exact hwc
  · have hpZ := (List.of_mem_zip hp)
    have hen : p.2 ∈ f.2.1 := hpZ.2
    refine ⟨?_, ?_, fun it hit => ?_⟩
    · have hmem : ((e p.1.1).val, p.2) ∈ f.1.zip f.2.1 := by
        have hw : p.1.1 ∈ D := (List.of_mem_zip hpZ.1).1
        rw [← hDm]
        have : ((D.zip (D.rotate (D.length - 1))).zip f.2.1).map (fun p => ((e p.1.1).val, p.2)) =
            (D.map fun w => (e w).val).zip f.2.1 := by
          rw [zip_map_fst_val (fun w : Dt => (e w).val), List.map_fst_zip (by simp)]
        rw [← this]
        exact List.mem_map_of_mem hp
      exact hI.entriesStart f hf _ hmem
    · have hfit : ∀ t ∈ (r.stretches.lookup (e (S.S.right p.1.1)).val).getD [], t.2.ReadoutsFit r.program := by
        intro t ht
        apply hI.fit
        simp only [Record.trees, List.mem_append, List.mem_flatMap, List.mem_map]
        refine .inr ?_
        cases hl : r.stretches.lookup (e (S.S.right p.1.1)).val with
        | none => rw [hl] at ht; simp at ht
        | some l =>
          rw [hl] at ht
          obtain ⟨s, hs, hs'⟩ := lookup_some_mem_cv hl
          exact ⟨s, hs, t, by rw [hs']; exact ht, rfl⟩
      have hRe : r.graph.R (e p.1.1).val = (e (S.S.right p.1.1)).val := (hR _).symm
      show readingLegs r.program nm (intervalItems ((r.stretches.lookup (r.graph.R (e p.1.1).val)).getD [])) = _
      rw [hRe, readingLegs_intervalItems r.program nm _ hfit]
      exact (fringeLegs_of_matches r.program nm (hFr (S.S.right p.1.1))).symm
    · have hall : it ∈ r.allItems := List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨p.2, hen, hit⟩⟩
      obtain ⟨T, hT, hiT⟩ := List.mem_flatMap.mp (hitm it hall)
      exact ⟨(RTree.mem_ritems T (hI.treesBelow T hT) it hiT).2, key_lt_freshKey_cv hall⟩


/-- **A face of the record after the clearing matches the face of the cleared state with the same darts.** -/
theorem VertexClearedAt.face_match {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
    (h : VertexClearedAt Kt K r nm g e S S₃ x u dsx chR gpR ws chS cu ms σ)
    (hu : UInv Kt letters decs PM S) (hu₃ : UInv Kt letters decs PM S₃) (hI : StageInv K letters r)
    (hK : K.DetachedLocal) (hpre : r.exprs <+: (r.clearVertex (e x).val).exprs) (hitm : ∀ it ∈ r.allItems, it ∈ r.rtrees.flatMap RTree.ritems)
    (hL : ∀ d, (e (S.S.left d)).val = r.graph.left.getD (e d) 0)
    (hR : ∀ d, (e (S.S.right d)).val = r.graph.right.getD (e d) 0)
    (hFr : ∀ d, List.Forall₂ (fun (f : Bool × CTree) (t : Bool × RTree) => f.1 = t.1 ∧
      CTree.Matches Kt f.1 f.2 (t.2.toCTree r.program nm)) (S.fringes d) ((r.stretches.lookup (e d).val).getD []))
    {f f' : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hf' : f'.1 = f.1 ∧ f'.2.1 = clearEntries r (e x).val (splitCorners (chainToks chR gpR)) f ∧
      nodeValue K (r.clearVertex (e x).val) f'.2.2 = insCups ws
        (clearFaceCups r ws (e x).val (splitCorners (chainToks chR gpR)) f) (nodeValue K (r.clearVertex (e x).val) f.2.2))
    {ds : List Dt} {M M₃ : List ℕ → ℂ} {R₀ R₃ : List Decision.Even.Open.Item}
    (hm : FaceMatch K r nm e S.frame.dc.entry S.ltr f ds M R₀)
    (hc : IsCycleList (facePerm S.S) ds) (hwhite : ∀ d ∈ ds, S.C.faceColour d = false)
    (hR₃ : ∀ (t₃ : ℕ) (L : List ℕ), S₃.frame.dc.reading ds = (L.map Sum.inl).rotate t₃ →
      ∃ t₄, R₃ = (L.map Sum.inl).rotate t₄)
    (hdim : K.A.dim = Kt.dim)
    (hstate : ∀ ℓ : ℕ → ℕ, (∀ n ∈ itemLegs R₃, ℓ n < Kt.dim (S₃.ltr n).1) →
      M₃ ((itemLegs R₃).map ℓ) = M ((itemLegs R₀).map (ℓ ∘ σ)) *
      ((cupsIn cu (itemLegs R₃)).map fun y => joinVal y.2.1 y.2.2 ℓ).prod)
    (hnd₃ : (itemLegs R₃).Nodup) :
    FaceMatch K (r.clearVertex (e x).val) g (clearEnum r (e x).val e) S₃.frame.dc.entry S₃.ltr f' ds M₃ R₃ := by
  obtain ⟨hBw, more, hmore⟩ := clearData_program h.data hI.backward hI.treesBelow hI.fit
  obtain ⟨-, -, -, hprog, -, -⟩ := Record.clearVertex_some h.data
  have hlt : ∀ i ∈ f.1, i < r.graph.count := hI.facesNodup.2.1 f hf
  have hlen : f.2.1.length = f.1.length := hI.facesNodup.2.2 f hf
  obtain ⟨hf1, hf2, hf3⟩ := hf'
  set secs := splitCorners (chainToks chR gpR) with hsecsdef
  set D := dartsOf e f.1 with hD
  obtain ⟨j, t, hds, hR0, hcont⟩ := hm.2
  have hcD : IsCycleList (facePerm S.S) D := by rw [hds] at hc; exact IsCycleList.of_rotate_old hc
  obtain ⟨hsl, hrec⟩ := slot_facts hI hitm hR hFr hf hc hwhite hds
  have hnew : List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      S₃.frame.dc.entry ww.1 ww.2 = (readingLegs ws g its).map Sum.inl) (D.zip (D.rotate (D.length - 1)))
      (clearEntries r (e x).val secs f) := by
    refine face_entries_new e (e x).val secs f hlt hm.1 fun w w' en hold hmem => ?_
    obtain ⟨hw', hfw, hwc⟩ := hsl (w, w') (List.of_mem_zip hmem).1
    obtain ⟨hst, hstr, hit⟩ := hrec _ hmem
    exact h.entry_match hu hI.backward hI.treesBelow hI.fit hL hR (by
        obtain ⟨Ls, hLs, hold', -⟩ := h.sectors hu
        rw [hLs.length_eq, ← List.length_map (f := fun p : List (List Decision.Even.Open.Item) ×
          List (Option ℕ × List ℕ × List ℕ) => p.1.flatten), hold', List.length_map])
      h.secs_items h.graft_legs (splitInr_legs _) w w' hw' hfw (right_mem_blacks hu hwc) en hold hst hstr hit
  obtain ⟨t₅, ht₅⟩ := reading_rotate_of_entries S₃.frame.dc ws g hnew j
  obtain ⟨t₃, hR3⟩ := hR₃ t₅ _ (by rw [hds]; exact ht₅)
  have hc3 := h.face_content_new hu hu₃ hI.backward hI.treesBelow hI.fit hL hR f hlt hlen hcD.nodup hm.1 hsl hrec
    (M := M) (M₃ := M₃) (t := t) (t₃ := t₃) hcont
    (fun ℓ hv => by
      have := hstate ℓ (fun n hn => by
        rw [hR3, itemLegs_rotate_inl, List.mem_rotate] at hn
        rw [h.ltr, ← hdim]; exact hv n hn)
      rw [hR3, hR0, itemLegs_rotate_inl, itemLegs_rotate_inl] at this
      exact this)
    (by rw [hR3, itemLegs_rotate_inl] at hnd₃; exact List.nodup_rotate.mp hnd₃)
  have hcl : (r.clearVertex (e x).val).program = ws := hprog
  refine ⟨?_, j, t₃, ?_, ?_, ?_⟩
  · rw [dartsOf_clearEnum, hf1, hf2, hcl]
    exact hnew
  · rw [dartsOf_clearEnum, hf1, hds]
  · rw [hcl, hR3, show Record.faceReading f' = (clearEntries r (e x).val secs f).reverse.flatten by
      simp only [Record.faceReading, hf2]]
  · intro l hl
    have hfr : Record.faceReading f' = Record.faceReading (f.1, clearEntries r (e x).val secs f, f.2.2) := by
      simp only [Record.faceReading, hf2]
    have hl' : Valid K.A.dim ((readingLegs ws g (Record.faceReading
        (f.1, clearEntries r (e x).val secs f, f.2.2))).map S.ltr) l := by
      rw [← h.ltr, ← hfr, ← hcl]
      exact hl
    rw [hc3 l hl']
    unfold contentMap
    rw [hf3, nodeValue_extend_cv K hK (more := more) (by rw [hprog]; exact hmore) hpre hI.backward
      hI.exprsBelow (by obtain ⟨its, hl₁⟩ := hI.contentItems f hf; exact lt_of_exprLegs_some hl₁.1)]

end Match

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitBackMid
public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesGlobal

/-!
# The unshaded bigon on records: the reading of a face in the visit (Theorem 14.10, `The diagram`)

The new reading of a face, read from its last item when a cup wraps, without the items of the cups and with the two
sides of `κQ` named back, is the old reading rotated by the shift (`VisitCtx.visit_reading_rotate`): read back it is the old
reading up to the starting point (`VisitCtx.back_cyc`), and the items of the old reading have distinct keys and
sides, so the shift finds the starting point.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

theorem filterMap_rotate_cyc {α β : Type} (φ : α → Option β) (l : List α) (k : ℕ) :
    CycEq ((l.rotate k).filterMap φ) (l.filterMap φ) := by
  rw [← List.rotate_mod]
  rcases Nat.eq_zero_or_pos l.length with h | h
  · rw [List.length_eq_zero_iff.mp h]; exact CycEq.refl _
  · rw [List.rotate_eq_drop_append_take (Nat.le_of_lt (Nat.mod_lt _ h)), List.filterMap_append]
    conv_rhs => rw [← List.take_append_drop (k % l.length) l, List.filterMap_append]
    refine ⟨((l.take (k % l.length)).filterMap φ).length, ?_⟩
    rw [List.rotate_append_length_eq]

theorem findIdx_ks_eq {α β : Type} [BEq β] [LawfulBEq β] (g : α → β) {l : List α} (hl : (l.map g).Nodup) {i : ℕ}
    (hi : i < l.length) : l.findIdx (fun it => g it == g l[i]) = i := by
  rw [List.findIdx_eq hi]
  refine ⟨by simp, fun j hji => ?_⟩
  have hne : l[j] ≠ l[i] := by
    intro h
    have := (List.Nodup.of_map g hl).getElem_inj_iff.mp h
    omega
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro h
  have hj : j < l.length := by omega
  have h1 : (l.map g)[j]'(by simpa using hj) = (l.map g)[i]'(by simpa using hi) := by simpa using h
  have := hl.getElem_inj_iff.mp h1
  omega

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

section Ctx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

/-- **Every face of the record is a white face of the state**: its entries name those of the state, and its darts
form a white cycle of the face walk. -/
theorem visit_face_facts {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      t.deco.entry ww.1 ww.2 = (readingLegs r.program nm its).map Sum.inl)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1 ∧
    IsCycleList (facePerm t.S) (dartsOf e f.1) ∧ ∀ w ∈ dartsOf e f.1, t.C.faceColour w = false := by
  obtain ⟨outer, inner, hfaces, ⟨ds₀, hp, hmo⟩, ws, hws, hF⟩ := c.den.2.1.2.2.2.2.2.2.2
  rw [hfaces] at hf
  rcases List.mem_cons.mp hf with rfl | hf
  · obtain ⟨j, -, hds, -⟩ := hmo.2
    have hL : ds₀ ∈ t.whites.map (·.ds) ++ facePieces t.pieces := by rw [hp]; simp [facePieces]
    have hcyc : IsCycleList (facePerm t.S) ds₀ := (c.hu.records.outerCycle ds₀ (by rw [hp]; simp [facePieces])).1
    have hw := uinv_face_white c.hu hL
    rw [hds] at hcyc hw
    exact ⟨hmo.1, hcyc.of_rotate, fun w hw' => hw w (List.mem_rotate.mpr hw')⟩
  · obtain ⟨w, hwm, hm⟩ := vac_forall₂_partner_right hF hf
    obtain ⟨j, -, hds, -⟩ := hm.2
    have hL : w.ds ∈ t.whites.map (·.ds) ++ facePieces t.pieces :=
      List.mem_append_left _ (List.mem_map_of_mem (hws.subset hwm))
    have hcyc : IsCycleList (facePerm t.S) w.ds := (c.hu.records.whiteCycle w.ds (List.mem_map_of_mem (hws.subset hwm))).1
    have hw := uinv_face_white c.hu hL
    rw [hds] at hcyc hw
    exact ⟨hm.1, hcyc.of_rotate, fun x hx => hw x (List.mem_rotate.mpr hx)⟩

/-- **A face after the visit read back is the old face**, up to the starting point. -/
theorem back_cyc {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    CycEq ((Record.faceReading (V.faceAfter r f)).filterMap (V.visitBack r)) (Record.faceReading f) := by
  obtain ⟨hold, hcyc, hwhite⟩ := c.visit_face_facts hf
  have hlt : ∀ i ∈ f.1, i < r.graph.count := c.si.facesNodup.2.1 f hf
  have hlen : f.2.1.length = f.1.length := c.si.facesNodup.2.2 f hf
  have hnd : f.1.Nodup := (List.nodup_flatMap.mp c.si.facesNodup.1).1 f hf
  rw [faceReading_new_eq hlt hnd hlen hcyc V, faceReading_old_eq (e := e) hlt hnd hlen, List.filterMap_flatten,
    List.map_reverse, List.map_map]
  exact CycEq.trans (c.back_mid hf hold hcyc) (c.old_mid hf hold hcyc hwhite).symm

/-- The items of the old reading of a face have distinct keys and sides. -/
theorem reading_ks_nodup {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    ((Record.faceReading f).map RItem.ks).Nodup := by
  have hk := c.si.keyed.1
  have hsub : List.Sublist f.2.1.flatten r.allItems := by
    unfold Record.allItems
    rw [List.flatMap_def]
    exact List.sublist_flatten_of_mem (List.mem_map_of_mem hf)
  have hp : (Record.faceReading f).Perm f.2.1.flatten := (List.reverse_perm _).flatten
  have h1 : ((f.2.1.flatten).map fun i => (i.key, i.side)).Nodup := hk.sublist (hsub.map _)
  exact (hp.map _).nodup_iff.mpr h1

/-- **The reading of a face in the visit**: the new reading, read from its last item when a cup wraps, without the
items of the cups and named back, is the old reading rotated by the shift. -/
theorem visit_reading_rotate {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    ((WBVisitKeys.startReading (V.faceCups r f) (Record.faceReading (V.faceAfter r f))).filter
        (fun it => !WBVisitKeys.inCups (V.faceCups r f) it)).map (V.unrename r) =
      (Record.faceReading f).rotate (V.shift r (V.faceCups r f) (Record.faceReading f)
        (Record.faceReading (V.faceAfter r f))) := by
  obtain ⟨hold, hcyc, hwhite⟩ := c.visit_face_facts hf
  have hlt : ∀ i ∈ f.1, i < r.graph.count := c.si.facesNodup.2.1 f hf
  have hlen : f.2.1.length = f.1.length := c.si.facesNodup.2.2 f hf
  have hnd : f.1.Nodup := (List.nodup_flatMap.mp c.si.facesNodup.1).1 f hf
  set C := V.faceCups r f with hC
  set N := Record.faceReading (V.faceAfter r f) with hN
  set O := Record.faceReading f with hO
  -- the items of the new reading are old, cup sides, or the two named back
  have hclass : ∀ it ∈ WBVisitKeys.startReading C N, it.key < V.b ∨ WBVisitKeys.inCups C it = true ∨
      V.firstKs r = some it.ks ∨ V.lastKs r = some it.ks := by
    intro it hit
    have hitN : it ∈ N := by
      unfold WBVisitKeys.startReading at hit
      split at hit
      · exact List.mem_rotate.mp hit
      · exact hit
    rw [hN, faceReading_new_eq hlt hnd hlen hcyc V] at hitN
    obtain ⟨E, hE, hitE⟩ := List.mem_flatten.mp hitN
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hE)
    exact c.newEntry_class hf hold hcyc hw it hitE
  have hfm := filter_map_unrename r V C (fun it h => c.cup_key_ge h) (fun it h => c.first_not_cup h)
    (fun it h => c.last_not_cup h) _ hclass
  rw [hfm]
  -- read back, the new reading is the old one rotated
  have hcy : CycEq ((WBVisitKeys.startReading C N).filterMap (V.visitBack r)) O := by
    refine CycEq.trans ?_ (c.back_cyc hf)
    unfold WBVisitKeys.startReading
    split
    · exact filterMap_rotate_cyc _ _ _
    · exact CycEq.refl _
  obtain ⟨s, hs⟩ := hcy
  rw [hs]
  -- the shift is the starting point
  unfold WBVisitKeys.shift
  have hhead : ((WBVisitKeys.startReading C N).filter fun it => !WBVisitKeys.inCups C it).head?.map (V.unrename r) =
      (O.rotate s).head? := by
    rw [← hs, ← hfm, List.head?_map]
  cases ha : ((WBVisitKeys.startReading C N).filter fun it => !WBVisitKeys.inCups C it).head? with
  | none =>
    rw [ha] at hhead
    have : O.rotate s = [] := List.head?_eq_none_iff.mp hhead.symm
    rw [this, List.rotate_eq_nil_iff.mp this]
    rfl
  | some a =>
    rw [ha] at hhead
    have hOne : O ≠ [] := by
      intro h; rw [h] at hhead; simp at hhead
    have hn : 0 < O.length := List.length_pos_of_ne_nil hOne
    have hmod : s % O.length < O.length := Nat.mod_lt _ hn
    rw [← List.rotate_mod O s, List.head?_rotate hmod, List.getElem?_eq_getElem hmod] at hhead
    simp only [Option.map_some, Option.some.injEq] at hhead
    simp only
    rw [hhead, findIdx_ks_eq RItem.ks (l := O) (by rw [hO]; exact c.reading_ks_nodup hf) hmod, List.rotate_mod]

end VisitCtx

end Ctx

end SymPlGH.Paper.Section14Record

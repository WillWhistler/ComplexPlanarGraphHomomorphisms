module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitFaceBlocks
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitBaseKeys

/-!
# The unshaded bigon on records: the place of the visit, darts and host (Theorem 14.10, `The diagram`)

In the context of the visit the dart code of the record is read from a map (`VisitCtx.code`), the face `F₁` lists
distinct darts below the count and holds at most half of them (`VisitCtx.host_half`: the pairing changes the colour),
the roots of the vertex trees lie below the count, and the new readings of the faces have items with distinct keys
and sides (`VisitCtx.newReading_ks_nodup_ctx`), so every face reads as `ReadingSpot` says (`VisitCtx.readingSpot'`).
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

theorem L_enum' (x : Dt) : r.graph.L (e x).val = (e (t.S.left x)).val := (c.den_L x).symm

theorem R_enum' (x : Dt) : r.graph.R (e x).val = (e (t.S.right x)).val := (c.den_R x).symm

/-- **The dart code is read from a map.** -/
theorem dartCodeFromMap : r.graph.FromMap := by
  have hx : ∀ i (hi : i < r.graph.count), (e (e.symm ⟨i, hi⟩)).val = i := fun i hi => by simp
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi j hj h => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [← hx i hi, c.L_enum']; exact (e _).isLt
  · rw [← hx i hi, c.R_enum']; exact (e _).isLt
  · rw [← hx i hi, ← hx j hj, c.L_enum', c.L_enum'] at h
    have := t.S.left.injective (e.injective (Fin.ext h))
    rw [← hx i hi, ← hx j hj, this]
  · rw [← hx i hi, c.R_enum', c.R_enum', t.C.pairInvolutive]
  · rw [← hx i hi, c.L_enum', ← c.den_shore, ← c.den_shore, t.C.shoreAtVertex]
  · rw [← hx i hi, c.R_enum', ← c.den_shore, ← c.den_shore, t.C.shoreAcrossEdge]

theorem host_eq : V.host r = pl.L.map fun x => (e x).val :=
  host_eq_map c.den_L c.den_R c.vf.hostCycle c.vf.last c.hq V c.hi

theorem host_lt : ∀ x ∈ V.host r, x < r.graph.count := by
  rw [c.host_eq]
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  exact (e y).isLt

theorem host_nodup : (V.host r).Nodup := by
  rw [c.host_eq]
  exact c.vf.hostCycle.nodup.map (fun a b h => e.injective (Fin.ext h))

/-- **The face `F₁` holds at most half of the darts**: the darts across its edges are white. -/
theorem host_half : 2 * (V.host r).length ≤ r.graph.count := by
  rw [c.host_eq, List.length_map]
  have hnd : (pl.L ++ pl.L.map t.S.right).Nodup := by
    rw [List.nodup_append]
    refine ⟨c.vf.hostCycle.nodup, c.vf.hostCycle.nodup.map (fun a b h => c.right_inj h), fun a ha b hb hab => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    have h1 := c.vf.hostBlack a ha
    have h2 := c.vf.hostBlack y hy
    rw [hab, t.C.colourAcrossEdge, h2] at h1
    cases h1
  have := hnd.length_le_card
  rw [List.length_append, List.length_map, Fintype.card_congr e, Fintype.card_fin] at this
  omega

theorem roots_lt : ∀ v ∈ r.vertexTrees, v.1 < r.graph.count := by
  intro v hv
  obtain ⟨w, -, hw⟩ := c.partner hv
  rw [← hw]; exact (e w.root).isLt

/-- **The new readings of the faces have items with distinct keys and sides.** -/
theorem newReading_ks_nodup_ctx {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    ((Record.faceReading (V.faceAfter r f)).map RItem.ks).Nodup := by
  have hk := WBVisitKeys.visitBase_ks_nodup_of_code (V := V) c.dartCodeFromMap c.hb c.si.facesNodup c.si.entriesStart c.si.keyed
  have hsub : List.Sublist (V.faceAfter r f).2.1.flatten (V.visitBase r).allItems := by
    show List.Sublist _ ((r.faces.map (V.faceAfter r)).flatMap fun f => f.2.1.flatten)
    rw [List.flatMap_def]
    exact List.sublist_flatten_of_mem (List.mem_map_of_mem (List.mem_map_of_mem hf))
  have hp : (Record.faceReading (V.faceAfter r f)).Perm (V.faceAfter r f).2.1.flatten :=
    (List.reverse_perm _).flatten
  exact (hp.map _).nodup_iff.mpr (hk.sublist (hsub.map _))

/-- **The reading of every face in the visit.** -/
theorem readingSpot' {fi : ℕ} (hfi : fi < r.faces.length) : V.ReadingSpot r fi :=
  c.readingSpot (fun _ hf => c.newReading_ks_nodup_ctx hf) hfi

end VisitCtx

end Ctx

end SymPlGH.Paper.Section14Record

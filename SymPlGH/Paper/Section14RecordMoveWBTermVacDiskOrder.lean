module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacDiskNear
public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesGlobal

/-!
# The unshaded bigon on records: the order of the two darts of the disk (Theorem 14.10)

The entries of a face of the record are the entries of its darts (`vac_entries_eq`). The disk `[W, d']` of the state
is a face of the record listed from `W` or from `d'`; when the record reads the disk with the same legs as the state
and the entry of `W` holds a leg, the record lists it from `W`, or the entry of `d'` is empty (`vac_disk_order`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The entries of a face are the entries of its darts.** -/
theorem vac_entries_eq {r : Record} (hnd : (r.faces.flatMap Prod.fst).Nodup) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) (hlen : f.2.1.length = f.1.length) : f.2.1 = f.1.map r.vacEntryOf := by
  apply List.ext_getElem (by simp [hlen])
  intro k h₁ h₂
  have hk : k < f.1.length := by simpa using h₂
  rw [List.getElem_map, vacEntryOf_eq hnd hf (List.getElem_mem hk),
    ((List.nodup_flatMap.mp hnd).1 f hf).idxOf_getElem k hk, List.getD_eq_getElem _ _ h₁]

/-- The darts of two dart numbers below the count. -/
theorem vac_dartsOf_two {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) {x y : ℕ} (hx : x < m) (hy : y < m) :
    dartsOf e [x, y] = [e.symm ⟨x, hx⟩, e.symm ⟨y, hy⟩] := by
  simp [dartsOf, hx, hy]

section Order

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
  [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {t : OState Dt}

/-- **The order of the darts of the disk in the record.** -/
theorem vac_disk_order (hu : UInv Kt letters decs PM t) (hD : DenotesE Kt K r nm e t) (hs : StageInv K letters r)
    {W d' : Dt} (hL : [W, d'] ∈ t.whites.map (·.ds)) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    {R : List ℕ → ℂ} {rd : List SymPlGH.Decision.Even.Open.Item}
    (hm : FaceMatch K r nm e t.deco.entry t.ltr f [W, d'] R rd)
    (hON : itemLegs (t.deco.reading [W, d']) = readingLegs r.program nm (Record.faceReading f))
    (hWne : readingLegs r.program nm (r.vacEntryOf (e W).val) ≠ []) :
    (f.1 = [(e W).val, (e d').val] ∨ (f.1 = [(e d').val, (e W).val] ∧ r.vacEntryOf (e d').val = [])) ∧
      f.2.1 = f.1.map r.vacEntryOf := by
  have hnd := hs.facesNodup.1
  have hlt := hs.facesNodup.2.1 f hf
  have hlen := hs.facesNodup.2.2 f hf
  have hE := vac_entries_eq hnd hf hlen
  refine ⟨?_, hE⟩
  obtain ⟨-, j, -, hds, -⟩ := hm
  have hL2 : (dartsOf e f.1).length = 2 := by
    have := congrArg List.length hds; simp at this; omega
  have hf2 : f.1.length = 2 := by rw [← vac_dartsOf_length e f.1 hlt]; exact hL2
  obtain ⟨x, y, hxy⟩ : ∃ x y, f.1 = [x, y] := by
    rcases hfx : f.1 with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> rw [hfx] at hf2 <;> simp at hf2
    exact ⟨x, y, rfl⟩
  have hx : x < r.graph.count := hlt x (by rw [hxy]; simp)
  have hy : y < r.graph.count := hlt y (by rw [hxy]; simp)
  rw [hxy, vac_dartsOf_two e hx hy] at hds
  have hrot : ∀ j : ℕ, ([e.symm ⟨x, hx⟩, e.symm ⟨y, hy⟩] : List Dt).rotate j = [e.symm ⟨x, hx⟩, e.symm ⟨y, hy⟩] ∨
      ([e.symm ⟨x, hx⟩, e.symm ⟨y, hy⟩] : List Dt).rotate j = [e.symm ⟨y, hy⟩, e.symm ⟨x, hx⟩] := by
    intro j
    rw [← List.rotate_mod, show ([e.symm ⟨x, hx⟩, e.symm ⟨y, hy⟩] : List Dt).length = 2 from rfl]
    rcases Nat.mod_two_eq_zero_or_one j with h | h <;> rw [h]
    · left; rfl
    · right; rfl
  have hcyc : IsCycleList (facePerm t.S) [W, d'] := (hu.records.whiteCycle _ hL).1
  have hWd : W ≠ d' := by
    have := hcyc.2.1; simp at this; exact this
  rcases hrot j with h | h <;> rw [h] at hds <;> simp only [List.cons.injEq, and_true] at hds <;>
    obtain ⟨h₁, h₂⟩ := hds
  · left
    rw [hxy, h₁, h₂]; simp
  · right
    have hex : (e W).val = y := by rw [h₁]; simp
    have hed : (e d').val = x := by rw [h₂]; simp
    refine ⟨by rw [hxy, hex, hed], ?_⟩
    -- the legs commute
    have hφW : (facePerm t.S)⁻¹ W = d' := by
      have h0 := hcyc.2.2 1 (by simp)
      simp only [List.length_cons, List.length_nil] at h0
      have : facePerm t.S d' = W := h0
      rw [← this]; simp
    have hφd : (facePerm t.S)⁻¹ d' = W := by
      have h0 := hcyc.2.2 0 (by simp)
      simp only [List.length_cons, List.length_nil] at h0
      have : facePerm t.S W = d' := h0
      rw [← this]; simp
    have hent := vac_entries_state hu hD hnd hs.facesNodup.2.1
    have hW := hent W ⟨f, hf, by rw [hxy, hex]; simp⟩
    have hd := hent d' ⟨f, hf, by rw [hxy, hed]; simp⟩
    rw [hφW] at hW
    rw [hφd] at hd
    have hread : t.deco.reading [W, d'] = t.deco.entry d' W ++ t.deco.entry W d' := by
      simp [Deco.reading, Deco.chain]
    rw [hread, SymPlGH.Decision.Even.Open.itemLegs_append, hd, hW, itemLegs_map_inl, itemLegs_map_inl] at hON
    have hN : readingLegs r.program nm (Record.faceReading f) =
        readingLegs r.program nm (r.vacEntryOf (e W).val) ++ readingLegs r.program nm (r.vacEntryOf (e d').val) := by
      rw [show Record.faceReading f = f.2.1.reverse.flatten from rfl, hE, hxy, ← hex, ← hed]
      simp [vac_readingLegs_app]
    rw [hN] at hON
    have hndr := uinv_reading_legs_nodup hu (List.mem_append_left _ hL)
    rw [hread, SymPlGH.Decision.Even.Open.itemLegs_append, hd, hW, itemLegs_map_inl, itemLegs_map_inl] at hndr
    refine vac_disk_near_last (fun it hit => ?_) hWne hON hndr
    exact hs.wordsNonempty _ (vac_entry_old hs _ it hit).2

end Order

end SymPlGH.Paper.Section14Record

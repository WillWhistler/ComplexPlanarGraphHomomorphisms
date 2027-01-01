module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassMoved
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapLink

/-!
# The ports of the pieces at the moved sides of a pass (Theorem 14.10, `Clearing`; Lemma 14.40, the cover of the cups)

In the grown record the moved letters of the reading of the face of `a` are the letters of the moved items
(`passMovedS`). An occurrence of an old node in the ports of the pieces stands, as a block, at the moved side of its item
(`passCoverC`); and a side read at moved letters is read at the port of the piece of its item, at the same places
(`passMovedCup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

section Fresh

variable (hS : StageInv K letters r) (hs : PassSpot r k) (hf : r.passFresh k = true)
include hS hs hf

theorem passGrown_lenLe : r.program.length ≤ (r.passGrown k).program.length := by
  rw [passGrown_program, passRec_program hs.fz_ne]
  obtain ⟨⟨m, hm⟩, -⟩ := passWs_facts hS hs; rw [hm]; simp

omit hf in
theorem passGrown_keyed : ((r.passGrown k).allItems.map RItem.vacPair).Nodup := hS.keyed.1

/-- **The moved letters of the reading of the face of `a` are the letters of the moved items.** -/
theorem passMovedS {fW : ℕ} {Pw Qw : List RItem}
    (hrW : Record.faceReading (r.faces.getD fW ([], [], 0)) = Pw ++ r.passMoved k ++ Qw) :
    Record.movedS Cat (r.passGrown k) fW (Record.itemSlots Cat (r.passGrown k) Pw).length
      (Record.itemLen Cat (r.passGrown k) (r.passNode k)) = Record.itemSlots Cat (r.passGrown k) (r.passMoved k) := by
  unfold Record.movedS
  rw [readingSlots_eq_itemSlots, passGrown_faces, hrW, itemSlots_append, itemSlots_append,
    ← passMoved_slots hS hs hf, List.append_assoc, List.drop_left, List.take_left]

/-- **An occurrence of an old node in the ports of the pieces stands at the moved side of its item.** -/
theorem passCoverC (hF : Cat.FlatCat) {fW : ℕ} {Pw Qw : List RItem}
    (hrW : Record.faceReading (r.faces.getD fW ([], [], 0)) = Pw ++ r.passMoved k ++ Qw) {q : ℕ}
    (hq : q < r.program.length) (T : List WPos) :
    Record.PortCoverB Cat K (r.passGrown k) (r.passGrown k).program q
      (Cat.ports (r.passGrown k).program (fwdItems (r.passPn k)))
      (Record.movedS Cat (r.passGrown k) fW (Record.itemSlots Cat (r.passGrown k) Pw).length
        (Record.itemLen Cat (r.passGrown k) (r.passNode k))) T := by
  rw [passMovedS hS hs hf hrW, ports_fwdItems_piecePorts]
  have hq' : q < (r.passGrown k).program.length := lt_of_lt_of_le hq (passGrown_lenLe hS hs hf)
  exact portCoverB_pieces (passPn_length_moved hS hs hf) (passPiece_port hS hs hf hF hq) hq'
    (fun it hit => ⟨fun b hb => (passMoved_data hS hs hit).1 b hb |>.elim fun _ h => h.1,
      fun hn => (passMoved_data hS hs hit).2 hn⟩)
    (itemLen_eq_qLen hq').symm T

/-- **A side read at moved letters is read at the port of the piece of its item**, at the same places. -/
theorem passMovedCup (hF : Cat.FlatCat) {fW : ℕ} (hfW : fW < r.faces.length) {Pw Qw : List RItem}
    (hrW : Record.faceReading (r.faces.getD fW ([], [], 0)) = Pw ++ r.passMoved k ++ Qw)
    {q : ℕ} (hq : q < r.program.length) (hpos : 0 < Record.itemLen Cat (r.passGrown k) q) {κ c : ℕ}
    {sd : ℕ × Bool} (m : ℕ → ℕ) (hso : Record.SideOcc Cat (r.passGrown k) q κ c sd)
    (hm : ∀ p < Record.itemLen Cat (r.passGrown k) q,
      (Record.movedS Cat (r.passGrown k) fW (Record.itemSlots Cat (r.passGrown k) Pw).length
        (Record.itemLen Cat (r.passGrown k) (r.passNode k)))[m p]? =
          some (κ, c, occPos (Record.itemLen Cat (r.passGrown k) q) sd p)) :
    ∃ L₀ w R₀ kd', Cat.ports (r.passGrown k).program (fwdItems (r.passPn k)) = L₀ ++ w :: R₀ ∧
      kd' ∈ portOccs (Cat.plusProgram (r.passGrown k).program) (Cat.flatAddr (r.passGrown k).program q) w ∧
      ∀ p < Record.itemLen Cat (r.passGrown k) q,
        Cat.pLen (r.passGrown k).program L₀ + Cat.occPos (r.passGrown k).program (Cat.flatAddr (r.passGrown k).program q) kd' p = m p := by
  set s0 := r.passGrown k with hs0
  set moved := r.passMoved k with hmoved
  set M := Record.itemSlots Cat s0 moved with hM
  set n := Record.itemLen Cat s0 q with hn
  set u := (Record.itemSlots Cat s0 Pw).length with hu
  set S := Record.readingSlots Cat s0 fW with hS'
  have hmS := passMovedS (Cat := Cat) hS hs hf hrW
  have hlenM : M.length = Record.itemLen Cat s0 (r.passNode k) := passMoved_slots hS hs hf
  have hSm : ∀ p < n, S[u + m p]? = some (κ, c, occPos n sd p) := by
    intro p hp
    have h := hm p hp
    rw [hmS] at h
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp h
    have h' := h
    rw [← hmS] at h'
    unfold Record.movedS at h'
    rw [List.getElem?_take, if_pos (by rw [← hlenM]; exact hlt), List.getElem?_drop] at h'
    exact h'
  obtain ⟨b, hb₀⟩ := itemSlots_keyed_nd (Cat := Cat) s0 _ (faceReading_nodup_of_keyed (passGrown_keyed hS hs)
    (f := fW) hfW) κ c
  have hb : ∀ j kk, S[j]? = some (κ, c, kk) → j = b + kk := fun j kk h => hb₀ j kk (by
    rw [hS', readingSlots_eq_itemSlots] at h; exact h)
  have hbm : ∀ p < n, u + m p = b + occPos n sd p := fun p hp => hb _ _ (hSm p hp)
  have h0 := hm 0 hpos
  rw [hmS] at h0
  obtain ⟨j, hj, kk, hk, hsk⟩ := flatMap_slotG_decomp (Cat := Cat) s0 moved h0
  have hsk' := hsk
  unfold slotG at hsk'
  rw [List.getElem?_map] at hsk'
  obtain ⟨k', hk', ek⟩ := Option.map_eq_some_iff.mp hsk'
  have hkk : k' = kk := by
    have hklt : kk < Record.itemLen Cat s0 (moved[j]).node := by
      have := (List.getElem?_eq_some_iff.mp hk').1; simpa using this
    rw [List.getElem?_range hklt] at hk'
    exact (Option.some.inj hk').symm
  subst hkk
  simp only [Prod.mk.injEq] at ek
  obtain ⟨hkey, hcode, hk0⟩ := ek
  have hoff : ∀ p < n, m p = ((moved.take j).flatMap (slotG Cat s0)).length + occPos n sd p := by
    intro p hp
    have e1 := hbm p hp
    have e0 := hbm 0 hpos
    omega
  have hlen := passPn_length_moved hS hs hf
  have hjp : j < (r.passPn k).length := by rw [hlen]; exact hj
  have hport := passPiece_port hS hs hf hF hq
  have hit : moved[j] ∈ moved := List.getElem_mem hj
  have hCR : (κ, (moved[j]).node) ∈ Record.crossingItems s0 ∨
      ∃ e, (κ, (moved[j]).node, e) ∈ Record.readoutItems s0 := by
    rw [← hkey]
    cases hside : (moved[j]).side with
    | some bb => exact .inl ((passMoved_data hS hs hit).1 bb hside |>.elim fun _ h => by exact h.1)
    | none => exact .inr ((passMoved_data hS hs hit).2 hside)
  obtain ⟨-, p', hp', hsd⟩ := hso
  have hp'e : p' = (moved[j]).node :=
    key_node_unique_trees (r := s0) hS.keysNodup (by
      rcases hp' with h | ⟨e, h⟩
      · exact .inl h
      · exact .inr ⟨e, h⟩) hCR
  subst hp'e
  have hW : Cat.ports s0.program (fwdItems (r.passPn k)) =
      piecePorts Cat s0.program ((r.passPn k).take j) ++ (Cat.flatAddr s0.program ((r.passPn k)[j]), false) ::
        piecePorts Cat s0.program ((r.passPn k).drop (j + 1)) := by
    rw [ports_fwdItems_piecePorts]
    unfold piecePorts
    conv_lhs => rw [← List.take_append_drop j (r.passPn k), List.drop_eq_getElem_cons hjp]
    rw [List.map_append, List.map_cons]
  refine ⟨_, _, _, sd, hW, ?_, fun p hp => ?_⟩
  · rw [(hport j hj).1]
    have h' := hsd
    rw [← hkey, ← hcode] at h'
    exact h'
  · rw [pLen_piecePorts_take hlen hport j (by omega), hoff p hp]
    congr 1
    have hql : q < s0.program.length := lt_of_lt_of_le hq (passGrown_lenLe hS hs hf)
    have hqlen : Cat.qLen s0.program (Cat.flatAddr s0.program q) = n := (itemLen_eq_qLen (Cat := Cat) hql).symm
    unfold PlusCatalogue.occPos occPos
    rw [hqlen]

end Fresh

end SymPlGH.Paper.Section14Record

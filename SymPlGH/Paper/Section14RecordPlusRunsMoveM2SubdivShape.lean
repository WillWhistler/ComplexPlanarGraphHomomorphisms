module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivSlots
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMerge
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivSides

/-!
# The letters of the readings after the subdivision, face by face (Lemma 14.8)

From the shape of the white face around `z` and of the face of `ra` on a record `v` (`M2SlotFacts`: the darts of the
white face read from `R (L z)` on are `A ++ R (L z) :: z :: L b :: B`, the items of `z` and of the stretch of `c` are
the moved interval, every face but the white face keeps all its darts, ...), the letters of the readings of the
subdivision are those of the re-rooted record with the moved letters replaced by the far side of `K₀` in the white
face and inserted, with the near side, in the face of `ra` (`m2Subdiv_slots`), as `Record.CupSub` asks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- The letters of one item. -/
def slotG (r : Record) (it : RItem) : List (ℕ × ℕ × ℕ) :=
  (List.range (Record.itemLen Cat r it.node)).map fun k => (it.key, it.sideCode, k)

theorem slotsOf_eq_flatMap (r : Record) (l : List RItem) : slotsOf Cat r l = l.flatMap (slotG Cat r) := rfl

/-- **The shape of the faces at the contraction**, on a record `v` (see the head of the file). -/
structure M2SlotFacts (v : Record) (d : ℕ) (fa fW : ℕ) (A B : List ℕ) : Prop where
  hfa : fa < v.faces.length
  hfW : fW < v.faces.length
  nodupLen : ∀ g (hg : g < v.faces.length), (v.faces[g]).1.Nodup ∧ (v.faces[g]).2.1.length = (v.faces[g]).1.length
  disjoint : (v.faces.flatMap Prod.fst).Nodup
  raIn : v.m2Ra d ∈ (v.faces[fa]).1
  raKeep : v.graph.m2Keep (v.m2z d) (v.m2Ra d) = true
  filterW : (v.faces[fW]).1.filter (v.graph.m2Keep (v.m2z d)) = A ++ v.graph.L (v.graph.R (v.m2z d)) :: B
  nodupW : (A ++ v.graph.R (v.graph.L (v.m2z d)) :: v.m2z d :: v.graph.L (v.graph.R (v.m2z d)) :: B).Nodup
  readW : Record.faceReading (v.faces[fW]) =
    (A ++ v.graph.R (v.graph.L (v.m2z d)) :: v.m2z d :: v.graph.L (v.graph.R (v.m2z d)) :: B).reverse.flatMap
      (faceItems (v.faces[fW]))
  movedW : faceItems (v.faces[fW]) (v.m2z d) ++
      (faceItems (v.faces[fW]) (v.graph.R (v.graph.L (v.m2z d)))).take (v.stretchItems (v.graph.L (v.m2z d))).length =
    intervalItems (v.m2Fz d)
  relabId : (intervalItems (v.m2Fz d)).map (relabel v.keyBound ((v.m2Tx d).keys ++ (v.m2Tx' d).keys)) =
    intervalItems (v.m2Fz d)
  otherKeep : ∀ g (hg : g < v.faces.length), g ≠ fW → ∀ i ∈ (v.faces[g]).1, v.graph.m2Keep (v.m2z d) i = true
  raPrefix : (v.stretchItems (v.graph.R (v.m2Ra d))).length ≤ (faceItems (v.faces[fa]) (v.m2Ra d)).length

theorem m2Relab_faceReading_map {r : Record} {d g : ℕ} (hg : g < r.faces.length) :
    Record.faceReading ((r.m2Relab d).faces.getD g ([], [], 0)) =
      (Record.faceReading (r.faces[g])).map (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys)) := by
  rw [m2Relab_faces_getD hg]
  unfold Record.faceReading
  simp only
  rw [← List.map_reverse, List.map_flatten]

theorem slotsOf_congr' {r r' : Record} {l : List RItem}
    (h : ∀ it ∈ l, Record.itemLen Cat r' it.node = Record.itemLen Cat r it.node) :
    l.flatMap (slotG Cat r') = l.flatMap (slotG Cat r) :=
  List.flatMap_congr fun it hit => by unfold slotG; rw [h it hit]

theorem slotG_far (r : Record) (K₀ Y : ℕ) :
    slotG Cat r ⟨K₀, some true, Y⟩ = farSlots K₀ (Record.itemLen Cat r Y) := by
  simp [slotG, farSlots, RItem.sideCode, farSide]

theorem slotG_near (r : Record) (K₀ Y : ℕ) :
    slotG Cat r ⟨K₀, some false, Y⟩ = nearSlots K₀ (Record.itemLen Cat r Y) := by
  simp [slotG, nearSlots, RItem.sideCode, nearSide]

theorem mem_faceReading_items {f : List ℕ × List (List RItem) × ℕ} (hnd : f.1.Nodup)
    (hlen : f.2.1.length = f.1.length) {it : RItem} (h : it ∈ Record.faceReading f) :
    ∃ i ∈ f.1, it ∈ faceItems f i := by
  rw [faceReading_eq_darts f hnd hlen] at h
  obtain ⟨l, hl, hit⟩ := List.mem_flatten.mp h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hl)
  exact ⟨i, hi, hit⟩

section Shape

variable {Cat} {v rs : Record} {d fa fW : ℕ} {A B : List ℕ} (hs : m2Subdiv v d = some rs)
  (F : M2SlotFacts v d fa fW A B) (hps : intervalPieces (v.m2Fz d) ≠ [])
include hs F hps

omit hs F in
theorem M2SlotFacts.subE (g : ℕ) (hg : g < v.faces.length) :
    v.m2SubdivE d (v.faces[g]) = m2Entry (v.m2Old d (v.faces[g])) (v.graph.L (v.graph.R (v.m2z d)))
      (v.graph.R (v.graph.L (v.m2z d))) (v.m2Ra d) (v.stretchItems (v.graph.R (v.m2Ra d))).length
      (v.stretchItems (v.graph.L (v.m2z d))).length (intervalItems (v.m2Fz d)) (2 * v.keyBound) (v.m2Wy d).2 := by
  funext i; unfold Record.m2SubdivE; rw [if_neg hps]

omit hs hps in
theorem M2SlotFacts.LbW : v.graph.L (v.graph.R (v.m2z d)) ∈ (v.faces[fW]'F.hfW).1 := by
  have h : v.graph.L (v.graph.R (v.m2z d)) ∈ (v.faces[fW]'F.hfW).1.filter (v.graph.m2Keep (v.m2z d)) := by
    rw [F.filterW]; simp
  exact List.mem_of_mem_filter h

omit hs hps in
/-- **A face but the white face and the face of `ra` reads as before.** -/
theorem M2SlotFacts.other_reading {g : ℕ} (hg : g < v.faces.length) (hga : g ≠ fa) (hgW : g ≠ fW) :
    ((v.faces[g]).1.filter (v.graph.m2Keep (v.m2z d))).reverse.flatMap
      (m2Entry (v.m2Old d (v.faces[g])) (v.graph.L (v.graph.R (v.m2z d))) (v.graph.R (v.graph.L (v.m2z d)))
        (v.m2Ra d) (v.stretchItems (v.graph.R (v.m2Ra d))).length (v.stretchItems (v.graph.L (v.m2z d))).length
        (intervalItems (v.m2Fz d)) (2 * v.keyBound) (v.m2Wy d).2) =
      (v.faces[g]).1.reverse.flatMap (v.m2Old d (v.faces[g])) := by
  rw [List.filter_eq_self.mpr fun i hi => F.otherKeep g hg hgW i hi]
  refine List.flatMap_congr fun i hi => ?_
  have hi' := List.mem_reverse.mp hi
  refine m2Entry_other _ _ _ _ _ _ _ _ _ (fun e => hgW ?_) (fun e => hga ?_)
  · exact face_idx_unique F.disjoint hg F.hfW (e ▸ hi') F.LbW
  · exact face_idx_unique F.disjoint hg F.hfa (e ▸ hi') F.raIn

end Shape

section Main

variable {Cat} {v rs : Record} {d fa fW : ℕ} {A B : List ℕ} (hs : m2Subdiv v d = some rs)
  (F : M2SlotFacts v d fa fW A B) (hps : intervalPieces (v.m2Fz d) ≠ [])
  (hIL : ∀ n < v.program.length, Record.itemLen Cat rs n = Record.itemLen Cat v n)
  (hN : ∀ g (hg : g < v.faces.length), ∀ i, ∀ it ∈ faceItems (v.faces[g]) i, it.node < v.program.length)
  (hNm : ∀ it ∈ intervalItems (v.m2Fz d), it.node < v.program.length)
  (hY : Record.itemLen Cat rs (v.m2Wy d).2 = ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length)
include hs F hps hIL hN hNm hY

omit hs F hps hN hNm hY in

/-- The letters of the items of the old readings and of the moved interval are the same in both records. -/
theorem M2SlotFacts.slots_old {l : List RItem}
    (hl : ∀ it ∈ l, it.node < v.program.length) : l.flatMap (slotG Cat rs) = l.flatMap (slotG Cat v) :=
  slotsOf_congr' Cat fun it hit => hIL _ (hl it hit)

end Main

section Cases

variable {Cat} {v rs : Record} {d fa fW : ℕ} {A B : List ℕ} (hs : m2Subdiv v d = some rs)
  (F : M2SlotFacts v d fa fW A B) (hps : intervalPieces (v.m2Fz d) ≠ [])
  (hIL : ∀ n < v.program.length, Record.itemLen Cat rs n = Record.itemLen Cat v n)
  (hN : ∀ g (hg : g < v.faces.length), ∀ i, ∀ it ∈ faceItems (v.faces[g]) i, it.node < v.program.length)
  (hNm : ∀ it ∈ intervalItems (v.m2Fz d), it.node < v.program.length)
  (hY : Record.itemLen Cat rs (v.m2Wy d).2 = ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length)
include hs F hps hIL hN hNm hY

omit hs F hps hIL hN hNm hY in
theorem readingSlots_eq_flatMap (r : Record) (g : ℕ) :
    Record.readingSlots Cat r g = (Record.faceReading (r.faces.getD g ([], [], 0))).flatMap (slotG Cat r) := rfl

/-- Items of the old readings re-labelled have nodes of the old program. -/
theorem M2SlotFacts.good_old {g : ℕ} (hg : g < v.faces.length) {l : List ℕ} {it : RItem}
    (h : it ∈ l.flatMap fun i => (faceItems (v.faces[g]) i).map
      (relabel v.keyBound ((v.m2Tx d).keys ++ (v.m2Tx' d).keys))) : it.node < v.program.length := by
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp h
  obtain ⟨it₀, h₀, rfl⟩ := List.mem_map.mp hi
  rw [relabel_node]; exact hN g hg i it₀ h₀

theorem M2SlotFacts.good_oldI {g : ℕ} (hg : g < v.faces.length) (i n : ℕ) (b : Bool) {it : RItem}
    (h : it ∈ (if b then ((faceItems (v.faces[g]) i).map
      (relabel v.keyBound ((v.m2Tx d).keys ++ (v.m2Tx' d).keys))).take n
      else ((faceItems (v.faces[g]) i).map (relabel v.keyBound ((v.m2Tx d).keys ++ (v.m2Tx' d).keys))).drop n)) :
    it.node < v.program.length := by
  have : it ∈ (faceItems (v.faces[g]) i).map (relabel v.keyBound ((v.m2Tx d).keys ++ (v.m2Tx' d).keys)) := by
    split at h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop h
  obtain ⟨it₀, h₀, rfl⟩ := List.mem_map.mp this
  rw [relabel_node]; exact hN g hg i it₀ h₀

/-- **The letters of the white face and of the face of `ra` after the subdivision, when they are two faces.** -/
theorem M2SlotFacts.slots_apart (hne : fa ≠ fW) :
    ∃ u Aidx : ℕ,
      Record.readingSlots Cat rs fW = replL u (farSlots (2 * v.keyBound) ((intervalItems (v.m2Fz d)).flatMap
        (slotG Cat v)).length) (Record.readingSlots Cat (v.m2Relab d) fW) ∧
      ((Record.readingSlots Cat (v.m2Relab d) fW).drop u).take ((intervalItems (v.m2Fz d)).flatMap
        (slotG Cat v)).length = (intervalItems (v.m2Fz d)).flatMap (slotG Cat v) ∧
      u + ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length ≤
        (Record.readingSlots Cat (v.m2Relab d) fW).length ∧
      Record.readingSlots Cat rs fa = insL Aidx ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v) ++
        nearSlots (2 * v.keyBound) ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length)
        (Record.readingSlots Cat (v.m2Relab d) fa) ∧
      Aidx ≤ (Record.readingSlots Cat (v.m2Relab d) fa).length ∧
      Aidx = ((((v.faces[fa]'F.hfa).1.drop ((v.faces[fa]'F.hfa).1.idxOf (v.m2Ra d) + 1)).reverse.flatMap
          (v.m2Old d (v.faces[fa]'F.hfa)) ++ ((v.m2Old d (v.faces[fa]'F.hfa)) (v.m2Ra d)).take
          (v.stretchItems (v.graph.R (v.m2Ra d))).length).flatMap (slotG Cat v)).length := by
  set relab := relabel v.keyBound ((v.m2Tx d).keys ++ (v.m2Tx' d).keys) with hrelab
  set moved := intervalItems (v.m2Fz d) with hmoved
  set L := (moved.flatMap (slotG Cat v)).length with hL
  set FW := v.faces[fW]'F.hfW with hFW
  set FA := v.faces[fa]'F.hfa with hFA
  have hgood : ∀ g (hg : g < v.faces.length), ∀ it ∈ Record.faceReading (v.faces[g]), it.node < v.program.length := by
    intro g hg it hit
    obtain ⟨i, -, hi⟩ := mem_faceReading_items (F.nodupLen g hg).1 (F.nodupLen g hg).2 hit
    exact hN g hg i it hi
  have hgoodR : ∀ g (hg : g < v.faces.length), ∀ it ∈ (Record.faceReading (v.faces[g])).map relab,
      it.node < v.program.length := by
    intro g hg it hit
    obtain ⟨it₀, h₀, rfl⟩ := List.mem_map.mp hit
    rw [relabel_node]; exact hgood g hg it₀ h₀
  have hfar : slotG Cat rs ⟨2 * v.keyBound, some true, (v.m2Wy d).2⟩ = farSlots (2 * v.keyBound) L := by
    rw [slotG_far, hY]
  have hnear : slotG Cat rs ⟨2 * v.keyBound, some false, (v.m2Wy d).2⟩ = nearSlots (2 * v.keyBound) L := by
    rw [slotG_near, hY]
  have hmovS : moved.flatMap (slotG Cat rs) = moved.flatMap (slotG Cat v) := M2SlotFacts.slots_old hIL hNm
  -- the white face
  have hraW : v.m2Ra d ∉ A ++ v.graph.L (v.graph.R (v.m2z d)) :: B := by
    intro h
    rw [← F.filterW] at h
    exact hne (face_idx_unique F.disjoint F.hfa F.hfW F.raIn (List.mem_of_mem_filter h))
  have hndW : (A ++ v.graph.L (v.graph.R (v.m2z d)) :: B).Nodup := by
    rw [← F.filterW]; exact (F.nodupLen fW F.hfW).1.filter _
  have hrsW := W_rs_out (F := faceItems FW) (relab := relab) (rc := v.graph.R (v.graph.L (v.m2z d)))
    (na := (v.stretchItems (v.graph.R (v.m2Ra d))).length) (nc := (v.stretchItems (v.graph.L (v.m2z d))).length)
    (moved := moved) (K₀ := 2 * v.keyBound) (Y := (v.m2Wy d).2) hndW hraW
  have hrelW := W_rel (F := faceItems FW) (relab := relab) (A := A) (B := B) (Lb := v.graph.L (v.graph.R (v.m2z d)))
    F.movedW F.relabId
  have hW1 : Record.faceReading (rs.faces.getD fW ([], [], 0)) =
      (A ++ v.graph.L (v.graph.R (v.m2z d)) :: B).reverse.flatMap (subEntry (faceItems FW) relab
        (v.graph.L (v.graph.R (v.m2z d))) (v.graph.R (v.graph.L (v.m2z d))) (v.m2Ra d)
        (v.stretchItems (v.graph.R (v.m2Ra d))).length (v.stretchItems (v.graph.L (v.m2z d))).length moved
        (2 * v.keyBound) (v.m2Wy d).2) := by
    rw [m2Subdiv_faceReading hs F.hfW, M2SlotFacts.subE hps fW F.hfW, F.filterW]; rfl
  have hW2 : Record.faceReading ((v.m2Relab d).faces.getD fW ([], [], 0)) =
      ((A ++ v.graph.R (v.graph.L (v.m2z d)) :: v.m2z d :: v.graph.L (v.graph.R (v.m2z d)) :: B).reverse.flatMap
        (faceItems FW)).map relab := by
    rw [m2Relab_faceReading_map F.hfW, F.readW]
  set U := (B.reverse.flatMap fun i => (faceItems FW i).map relab) ++ (faceItems FW (v.graph.L (v.graph.R (v.m2z d)))).map relab
  set V := ((faceItems FW (v.graph.R (v.graph.L (v.m2z d)))).map relab).drop (v.stretchItems (v.graph.L (v.m2z d))).length ++
    (A.reverse.flatMap fun i => (faceItems FW i).map relab)
  have hRelW : Record.faceReading ((v.m2Relab d).faces.getD fW ([], [], 0)) = U ++ moved ++ V := by
    rw [hW2, hrelW]
  have hgW : ∀ it ∈ U ++ moved ++ V, it.node < v.program.length := by
    rw [← hRelW, m2Relab_faceReading_map F.hfW]; exact hgoodR fW F.hfW
  have hU : U.flatMap (slotG Cat rs) = U.flatMap (slotG Cat v) :=
    M2SlotFacts.slots_old hIL fun it hit => hgW it (by simp [hit])
  have hV : V.flatMap (slotG Cat rs) = V.flatMap (slotG Cat v) :=
    M2SlotFacts.slots_old hIL fun it hit => hgW it (by simp [hit])
  obtain ⟨hrep, htake⟩ := slots_repl (slotG Cat v) (slotG Cat rs) (M := moved) hU hV hfar (by rw [length_farSlots, hL])
  have hSrel : Record.readingSlots Cat (v.m2Relab d) fW = (U ++ moved ++ V).flatMap (slotG Cat v) := by
    rw [readingSlots_eq_flatMap, hRelW]; rfl
  have hSrs : Record.readingSlots Cat rs fW = (U ++ [(⟨2 * v.keyBound, some true, (v.m2Wy d).2⟩ : RItem)] ++ V).flatMap
      (slotG Cat rs) := by
    rw [readingSlots_eq_flatMap, hW1, hrsW]
  -- the face of `ra`
  have hLbA : v.graph.L (v.graph.R (v.m2z d)) ∉ FA.1 := fun h =>
    hne (face_idx_unique F.disjoint F.hfa F.hfW h F.LbW)
  have hkeepA : FA.1.filter (v.graph.m2Keep (v.m2z d)) = FA.1 :=
    List.filter_eq_self.mpr fun i hi => F.otherKeep fa F.hfa hne i hi
  obtain ⟨hrsA, hrelA⟩ := ra_rs (F := faceItems FA) (relab := relab) (rc := v.graph.R (v.graph.L (v.m2z d)))
    (na := (v.stretchItems (v.graph.R (v.m2Ra d))).length) (nc := (v.stretchItems (v.graph.L (v.m2z d))).length)
    (moved := moved) (K₀ := 2 * v.keyBound) (Y := (v.m2Wy d).2) (F.nodupLen fa F.hfa).1 F.raIn hLbA
  have hA1 : Record.faceReading (rs.faces.getD fa ([], [], 0)) =
      FA.1.reverse.flatMap (subEntry (faceItems FA) relab (v.graph.L (v.graph.R (v.m2z d)))
        (v.graph.R (v.graph.L (v.m2z d))) (v.m2Ra d) (v.stretchItems (v.graph.R (v.m2Ra d))).length
        (v.stretchItems (v.graph.L (v.m2z d))).length moved (2 * v.keyBound) (v.m2Wy d).2) := by
    rw [m2Subdiv_faceReading hs F.hfa, M2SlotFacts.subE hps fa F.hfa, hkeepA]; rfl
  have hA2 : Record.faceReading ((v.m2Relab d).faces.getD fa ([], [], 0)) =
      FA.1.reverse.flatMap fun i => (faceItems FA i).map relab :=
    m2Relab_faceReading F.hfa (F.nodupLen fa F.hfa).1 (F.nodupLen fa F.hfa).2
  set Pp := ((FA.1.drop (FA.1.idxOf (v.m2Ra d) + 1)).reverse.flatMap fun i => (faceItems FA i).map relab) ++
    ((faceItems FA (v.m2Ra d)).map relab).take (v.stretchItems (v.graph.R (v.m2Ra d))).length
  set Ss := ((faceItems FA (v.m2Ra d)).map relab).drop (v.stretchItems (v.graph.R (v.m2Ra d))).length ++
    ((FA.1.take (FA.1.idxOf (v.m2Ra d))).reverse.flatMap fun i => (faceItems FA i).map relab)
  have hRelA : Record.faceReading ((v.m2Relab d).faces.getD fa ([], [], 0)) = Pp ++ Ss := by rw [hA2, hrelA]
  have hgA : ∀ it ∈ Pp ++ Ss, it.node < v.program.length := by
    rw [← hRelA, m2Relab_faceReading_map F.hfa]; exact hgoodR fa F.hfa
  have hP : Pp.flatMap (slotG Cat rs) = Pp.flatMap (slotG Cat v) :=
    M2SlotFacts.slots_old hIL fun it hit => hgA it (List.mem_append_left _ hit)
  have hS : Ss.flatMap (slotG Cat rs) = Ss.flatMap (slotG Cat v) :=
    M2SlotFacts.slots_old hIL fun it hit => hgA it (List.mem_append_right _ hit)
  have hins := slots_ins (slotG Cat v) (slotG Cat rs) hP hS hmovS hnear
  refine ⟨(U.flatMap (slotG Cat v)).length, (Pp.flatMap (slotG Cat v)).length, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · rw [hSrs, hrep, hSrel]
  · rw [hSrel]; rw [length_farSlots] at htake; exact htake
  · rw [hSrel]; simp only [List.flatMap_append, List.length_append]; omega
  · rw [readingSlots_eq_flatMap, hA1, hrsA, hins, readingSlots_eq_flatMap, hRelA]; rfl
  · have aux : ∀ X Y : List RItem, (X.flatMap (slotG Cat v)).length ≤ ((X ++ Y).flatMap (slotG Cat v)).length := by
      intro X Y; simp
    rw [readingSlots_eq_flatMap, hRelA]; exact aux Pp Ss

omit hs F hps hIL hN hNm hY in
theorem drop_after_idx {l₁ l₂ : List ℕ} {a : ℕ} (hnd : (l₁ ++ a :: l₂).Nodup) :
    (l₁ ++ a :: l₂).drop ((l₁ ++ a :: l₂).idxOf a + 1) = l₂ := by
  have ha : a ∉ l₁ := fun h => (List.nodup_append.mp hnd).2.2 _ h _ List.mem_cons_self rfl
  have hidx : (l₁ ++ a :: l₂).idxOf a = l₁.length := by
    rw [List.idxOf_append, if_neg ha, List.idxOf_cons_self]; simp
  rw [hidx, show l₁.length + 1 = (l₁ ++ [a]).length by simp, show l₁ ++ a :: l₂ = (l₁ ++ [a]) ++ l₂ by simp,
    List.drop_left]

omit hs F hps hIL hN hNm hY in
theorem mid_slots (g : RItem → List (ℕ × ℕ × ℕ)) (U M V : List RItem) :
    (((U ++ M ++ V).flatMap g).drop (U.flatMap g).length).take (M.flatMap g).length = M.flatMap g := by
  simp only [List.flatMap_append, List.append_assoc, List.drop_left, List.take_left]

/-- **The letters of the white face after the subdivision, when `ra` is on it.** -/
theorem M2SlotFacts.slots_same (heq : fa = fW) :
    ∃ u Aidx : ℕ,
      Record.readingSlots Cat rs fa = insL Aidx ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v) ++
        nearSlots (2 * v.keyBound) ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length)
        (replL u (farSlots (2 * v.keyBound) ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length)
          (Record.readingSlots Cat (v.m2Relab d) fa)) ∧
      ((Record.readingSlots Cat (v.m2Relab d) fW).drop u).take ((intervalItems (v.m2Fz d)).flatMap
        (slotG Cat v)).length = (intervalItems (v.m2Fz d)).flatMap (slotG Cat v) ∧
      u + ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length ≤
        (Record.readingSlots Cat (v.m2Relab d) fW).length ∧
      Aidx ≤ (Record.readingSlots Cat (v.m2Relab d) fa).length ∧
      (Aidx ≤ u ∨ u + ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length ≤ Aidx) ∧
      Aidx = ((((A ++ v.graph.R (v.graph.L (v.m2z d)) :: v.m2z d :: v.graph.L (v.graph.R (v.m2z d)) :: B).drop
          ((A ++ v.graph.R (v.graph.L (v.m2z d)) :: v.m2z d :: v.graph.L (v.graph.R (v.m2z d)) :: B).idxOf
            (v.m2Ra d) + 1)).reverse.flatMap (v.m2Old d (v.faces[fW]'F.hfW)) ++
          ((v.m2Old d (v.faces[fW]'F.hfW)) (v.m2Ra d)).take
          (v.stretchItems (v.graph.R (v.m2Ra d))).length).flatMap (slotG Cat v)).length := by
  subst heq
  set relab := relabel v.keyBound ((v.m2Tx d).keys ++ (v.m2Tx' d).keys) with hrelab
  set moved := intervalItems (v.m2Fz d) with hmoved
  set L := (moved.flatMap (slotG Cat v)).length with hL
  set FW := v.faces[fa]'F.hfW with hFW
  set ra := v.m2Ra d with hraD
  set Lb := v.graph.L (v.graph.R (v.m2z d)) with hLbD
  set rc := v.graph.R (v.graph.L (v.m2z d)) with hrcD
  set z := v.m2z d with hzD
  set na := (v.stretchItems (v.graph.R ra)).length with hnaD
  set nc := (v.stretchItems (v.graph.L z)).length with hncD
  set old : ℕ → List RItem := fun i => (faceItems FW i).map relab with hold
  have hgood : ∀ it ∈ (Record.faceReading FW).map relab, it.node < v.program.length := by
    intro it hit
    obtain ⟨it₀, h₀, rfl⟩ := List.mem_map.mp hit
    obtain ⟨i, -, hi⟩ := mem_faceReading_items (F.nodupLen fa F.hfW).1 (F.nodupLen fa F.hfW).2 h₀
    rw [relabel_node]; exact hN fa F.hfW i it₀ hi
  have hfar : slotG Cat rs ⟨2 * v.keyBound, some true, (v.m2Wy d).2⟩ = farSlots (2 * v.keyBound) L := by
    rw [slotG_far, hY]
  have hnear : slotG Cat rs ⟨2 * v.keyBound, some false, (v.m2Wy d).2⟩ = nearSlots (2 * v.keyBound) L := by
    rw [slotG_near, hY]
  have hmovS : moved.flatMap (slotG Cat rs) = moved.flatMap (slotG Cat v) := M2SlotFacts.slots_old hIL hNm
  have hndW : (A ++ Lb :: B).Nodup := by rw [← F.filterW]; exact (F.nodupLen fa F.hfW).1.filter _
  have hrel : Record.faceReading ((v.m2Relab d).faces.getD fa ([], [], 0)) =
      ((B.reverse.flatMap old) ++ old Lb) ++ moved ++ ((old rc).drop nc ++ (A.reverse.flatMap old)) := by
    rw [m2Relab_faceReading_map F.hfW, F.readW]
    exact W_rel (F := faceItems FW) (relab := relab) F.movedW F.relabId
  have hrs : Record.faceReading (rs.faces.getD fa ([], [], 0)) =
      (A ++ Lb :: B).reverse.flatMap (subEntry (faceItems FW) relab Lb rc ra na nc moved (2 * v.keyBound)
        (v.m2Wy d).2) := by
    rw [m2Subdiv_faceReading hs F.hfW, M2SlotFacts.subE hps fa F.hfW, F.filterW]; rfl
  have hgR : ∀ it ∈ ((B.reverse.flatMap old) ++ old Lb) ++ moved ++ ((old rc).drop nc ++ (A.reverse.flatMap old)),
      it.node < v.program.length := by
    rw [← hrel, m2Relab_faceReading_map F.hfW]; exact hgood
  have hSrel : Record.readingSlots Cat (v.m2Relab d) fa =
      (((B.reverse.flatMap old) ++ old Lb) ++ moved ++ ((old rc).drop nc ++ (A.reverse.flatMap old))).flatMap
        (slotG Cat v) := by
    rw [readingSlots_eq_flatMap, hrel]; rfl
  have hsl : ∀ l : List RItem, (∀ it ∈ l, it ∈ ((B.reverse.flatMap old) ++ old Lb) ++ moved ++
      ((old rc).drop nc ++ (A.reverse.flatMap old))) → l.flatMap (slotG Cat rs) = l.flatMap (slotG Cat v) :=
    fun l hl => M2SlotFacts.slots_old hIL fun it hit => hgR it (hl it hit)
  have hraIn : ra ∈ A ++ Lb :: B := by
    rw [← F.filterW]; exact List.mem_filter.mpr ⟨F.raIn, F.raKeep⟩
  have hDnd := F.nodupW
  have htakeM : ((Record.readingSlots Cat (v.m2Relab d) fa).drop
      ((B.reverse.flatMap old ++ old Lb).flatMap (slotG Cat v)).length).take L = moved.flatMap (slotG Cat v) := by
    rw [hSrel]; exact mid_slots _ _ _ _
  have hlenM : ((B.reverse.flatMap old ++ old Lb).flatMap (slotG Cat v)).length + L ≤
      (Record.readingSlots Cat (v.m2Relab d) fa).length := by
    rw [hSrel]; simp only [List.flatMap_append, List.length_append]; omega
  rcases List.mem_append.mp hraIn with hAm | hBm
  · -- `ra` after `R (L z)`, read before
    obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hAm
    have hrsA := W_rs_A (F := faceItems FW) (relab := relab) (rc := rc) (na := na) (nc := nc) (moved := moved)
      (K₀ := 2 * v.keyBound) (Y := (v.m2Wy d).2) hndW
    set U := (B.reverse.flatMap old) ++ old Lb
    set V₁ := (old rc).drop nc ++ (A₂.reverse.flatMap old) ++ (old ra).take na
    set V₂ := (old ra).drop na ++ (A₁.reverse.flatMap old)
    have hV : (old rc).drop nc ++ ((A₁ ++ ra :: A₂).reverse.flatMap old) = V₁ ++ V₂ := by
      simp only [V₁, V₂, List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.append_assoc]
      rw [← List.append_assoc ((old ra).take na), List.take_append_drop]
    rw [hV] at hSrel hgR hsl
    have key := slots_ins_repl_after (slotG Cat v) (slotG Cat rs) (U := U) (M := moved) (V₁ := V₁) (V₂ := V₂)
      (hsl U fun it h => by simp [h]) (hsl V₁ fun it h => by simp [h]) (hsl V₂ fun it h => by simp [h])
      hmovS hnear hfar (by rw [length_farSlots])
    refine ⟨(U.flatMap (slotG Cat v)).length, (U.flatMap (slotG Cat v)).length + L + (V₁.flatMap (slotG Cat v)).length,
      ?_, ?_, ?_, ?_, Or.inr (by omega), ?_⟩
    · rw [readingSlots_eq_flatMap, hrs, hrsA, hSrel]
      rw [length_farSlots] at key; exact key
    · rw [hSrel]; exact mid_slots _ _ _ _
    · rw [hSrel]; simp only [List.flatMap_append, List.length_append]; omega
    · rw [hSrel]; simp only [List.flatMap_append, List.length_append]; omega
    · have hD : (A₁ ++ ra :: A₂ ++ rc :: z :: Lb :: B) = A₁ ++ ra :: (A₂ ++ rc :: z :: Lb :: B) := by simp
      rw [hD, drop_after_idx (by rw [← hD]; exact hDnd)]
      have e : (old z ++ old rc) = moved ++ (old rc).drop nc := by
        have h1 : faceItems FW z ++ (faceItems FW rc).take nc = moved := F.movedW
        have h2 : moved.map relab = moved := F.relabId
        rw [← h2, ← h1, List.map_append, List.map_take]
        conv_lhs => rw [← List.take_append_drop nc (old rc)]
        simp only [old, List.append_assoc]
      have : ((A₂ ++ rc :: z :: Lb :: B).reverse.flatMap old ++ (old ra).take na) =
          U ++ (old z ++ old rc) ++ ((A₂.reverse.flatMap old) ++ (old ra).take na) := by
        simp only [U, List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.append_assoc]
      show _ = ((((A₂ ++ rc :: z :: Lb :: B).reverse.flatMap old) ++ (old ra).take na).flatMap (slotG Cat v)).length
      rw [this, e]
      simp only [V₁, List.flatMap_append, List.length_append]
      omega
  · rcases List.mem_cons.mp hBm with hLb | hBm'
    · -- `ra = L b`
      have hna' : na ≤ (faceItems FW Lb).length := by rw [← hLb]; exact F.raPrefix
      have hrsL := W_rs_Lb (F := faceItems FW) (relab := relab) (rc := rc) (nc := nc) (moved := moved)
        (K₀ := 2 * v.keyBound) (Y := (v.m2Wy d).2) hndW hLb hna'
      set Pp := (B.reverse.flatMap old) ++ (old Lb).take na
      set S₁ := (old Lb).drop na
      set V := (old rc).drop nc ++ (A.reverse.flatMap old)
      have hU : (B.reverse.flatMap old) ++ old Lb = Pp ++ S₁ := by
        simp only [Pp, S₁, List.append_assoc, List.take_append_drop]
      rw [hU] at hSrel hgR hsl htakeM hlenM
      have key := slots_ins_repl_before (slotG Cat v) (slotG Cat rs) (P := Pp) (S₁ := S₁) (M := moved) (V := V)
        (hsl Pp fun it h => by simp [h]) (hsl S₁ fun it h => by simp [h]) (hsl V fun it h => by simp [h])
        hmovS hnear hfar (by rw [length_farSlots])
      refine ⟨((Pp ++ S₁).flatMap (slotG Cat v)).length, (Pp.flatMap (slotG Cat v)).length, ?_, htakeM, hlenM, ?_,
        Or.inl (by simp only [List.flatMap_append, List.length_append]; omega), ?_⟩
      · rw [readingSlots_eq_flatMap, hrs, hrsL, hSrel]
        simpa only [List.append_assoc] using key
      · rw [hSrel]; simp only [List.flatMap_append, List.length_append]; omega
      · have hD : (A ++ rc :: z :: Lb :: B) = (A ++ [rc, z]) ++ Lb :: B := by simp
        rw [hLb, hD, drop_after_idx (by rw [← hD]; exact hDnd)]
        rfl
    · -- `ra` before `L b`, read after
      obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hBm'
      have hrsB := W_rs_B (F := faceItems FW) (relab := relab) (rc := rc) (na := na) (nc := nc) (moved := moved)
        (K₀ := 2 * v.keyBound) (Y := (v.m2Wy d).2) hndW
      set Pp := ((B₂.reverse.flatMap old) ++ (old ra).take na)
      set S₁ := (old ra).drop na ++ (B₁.reverse.flatMap old) ++ old Lb
      set V := (old rc).drop nc ++ (A.reverse.flatMap old)
      have hU : ((B₁ ++ ra :: B₂).reverse.flatMap old) ++ old Lb = Pp ++ S₁ := by
        simp only [Pp, S₁, List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.append_assoc]
        rw [← List.append_assoc ((old ra).take na), List.take_append_drop]
      rw [hU] at hSrel hgR hsl htakeM hlenM
      have key := slots_ins_repl_before (slotG Cat v) (slotG Cat rs) (P := Pp) (S₁ := S₁) (M := moved) (V := V)
        (hsl Pp fun it h => by simp [h]) (hsl S₁ fun it h => by simp [h]) (hsl V fun it h => by simp [h])
        hmovS hnear hfar (by rw [length_farSlots])
      refine ⟨((Pp ++ S₁).flatMap (slotG Cat v)).length, (Pp.flatMap (slotG Cat v)).length, ?_, htakeM, hlenM, ?_,
        Or.inl (by simp only [List.flatMap_append, List.length_append]; omega), ?_⟩
      · rw [readingSlots_eq_flatMap, hrs, hrsB, hSrel]
        exact key
      · rw [hSrel]; simp only [List.flatMap_append, List.length_append]; omega
      · have hD : (A ++ rc :: z :: Lb :: (B₁ ++ ra :: B₂)) = (A ++ rc :: z :: Lb :: B₁) ++ ra :: B₂ := by simp
        rw [hD, drop_after_idx (by rw [← hD]; exact hDnd)]
        rfl

end Cases

end SymPlGH.Paper.Section14Record

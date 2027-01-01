module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivInst
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivShapeView
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2NormFresh
public import SymPlGH.Paper.Section14RecordMoveM2FacesInterval
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivBare

/-!
# The subdivision of the view is a subdivision by cups and a crossing (Lemma 14.8)

At a record of the run where the contraction applies and the moved interval has a piece, the subdivision of the view
of the rotated record is a subdivision by cups and a crossing of the re-rooted view (`m2RotView_cupSub`): the shape of
the faces of the view (`m2RotView_slotFacts_cut`) gives the letters of the readings, the trees of the view give the
crossings and the readouts, and the key `K₀` is fresh.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {P : PlusData} {Cat : PlusCatalogue P}

theorem mem_dart_of_faceItems {f : List ℕ × List (List RItem) × ℕ} (hlen : f.2.1.length = f.1.length) {i : ℕ}
    {it : RItem} (hit : it ∈ faceItems f i) : i ∈ f.1 := by
  by_contra h
  unfold faceItems at hit
  rw [List.getD_eq_default _ _ (by rw [hlen, List.idxOf_eq_length h])] at hit
  exact List.not_mem_nil hit

theorem faceReading_darts' (f : List ℕ × List (List RItem) × ℕ) (hnd : f.1.Nodup)
    (hlen : f.2.1.length = f.1.length) : Record.faceReading f = f.1.reverse.flatMap (faceItems f) := by
  rw [faceReading_eq_darts f hnd hlen, ← List.map_reverse, ← List.flatMap_def]

section Slots

variable {v rs : Record} {d fa fW : ℕ} {A B : List ℕ} (hs : m2Subdiv v d = some rs)
  (F : M2SlotFacts v d fa fW A B) (hps : intervalPieces (v.m2Fz d) ≠ [])
  (hIL : ∀ n < v.program.length, Record.itemLen Cat rs n = Record.itemLen Cat v n)
  (hN : ∀ g (hg : g < v.faces.length), ∀ i, ∀ it ∈ faceItems (v.faces[g]) i, it.node < v.program.length)
include hs F hps hIL hN

/-- **A face but the white face and the face of `ra` reads the letters of the re-rooted record.** -/
theorem M2SlotFacts.slots_other {g : ℕ} (hg : g < v.faces.length) (hga : g ≠ fa) (hgW : g ≠ fW) :
    Record.readingSlots Cat rs g = Record.readingSlots Cat (v.m2Relab d) g := by
  rw [readingSlots_eq_flatMap, readingSlots_eq_flatMap, m2Subdiv_faceReading hs hg, M2SlotFacts.subE hps g hg,
    F.other_reading hg hga hgW, m2Relab_faceReading hg (F.nodupLen g hg).1 (F.nodupLen g hg).2]
  refine slotsOf_congr' Cat fun it hit => hIL _ ?_
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hit
  obtain ⟨it₀, h₀, rfl⟩ := List.mem_map.mp hi
  rw [relabel_node]; exact hN g hg i it₀ h₀

end Slots

/-- The letters of a prefix of a reading re-labelled are as many as before. -/
theorem length_prefix_m2Old (v : Record) (d : ℕ) (f : List ℕ × List (List RItem) × ℕ) (l : List ℕ) (a n : ℕ) :
    ((l.flatMap (v.m2Old d f) ++ ((v.m2Old d f) a).take n).flatMap (slotG Cat v)).length =
      (slotsOf Cat v (l.flatMap (faceItems f) ++ (faceItems f a).take n)).length := by
  have e : l.flatMap (v.m2Old d f) ++ ((v.m2Old d f) a).take n =
      (l.flatMap (faceItems f) ++ (faceItems f a).take n).map
        (relabel v.keyBound ((v.m2Tx d).keys ++ (v.m2Tx' d).keys)) := by
    rw [List.map_append, List.map_flatMap, List.map_take]; rfl
  rw [e, ← slotsOf_eq_flatMap, length_slotsOf_map_relabel]

section View

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The subdivision of the view is a subdivision by cups and a crossing of the re-rooted view**, when the moved
interval has a piece. -/
theorem m2RotView_cupSub {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {r : Record} {nm : Naming}
    {d : ℕ} (hM : M2Facts Kt K letters decs PM r nm d st) (hC : RunInvCore K (m2RotStage ops r d))
    (hK : K.DetachedLocal) (hCat : Cat.FlatRename) (hl : Cat.WordsListed (r.m2RotView ops d).program)
    (hold : Cat.OldWords (r.m2RotView ops d).program) {r₁ rs : Record}
    (hcore : m2Core (r.m2RotView ops d) d = some r₁) (hC₁ : RunInvCore K r₁)
    (hcov : Record.Covered Cat K (r.m2RotView ops d)) (hCI : (r.m2RotView ops d).ContentItems K)
    (hCW : ∀ f ∈ (r.m2RotView ops d).faces, (nodeValue K (r.m2RotView ops d) f.2.2).tgt =
      (Record.faceReading f).flatMap (r.m2RotView ops d).itemWord)
    (hs : m2Subdiv (r.m2RotView ops d) d = some rs) (hps : intervalPieces ((r.m2RotView ops d).m2Fz d) ≠ []) :
    ∃ fa fW u A tr CF, Record.CupSub Cat K ((r.m2RotView ops d).m2Relab d) rs fa fW u
      ((intervalItems ((r.m2RotView ops d).m2Fz d)).flatMap (slotG Cat (r.m2RotView ops d))).length
      (2 * (r.m2RotView ops d).keyBound) ((r.m2RotView ops d).m2Wy d).2 A tr CF := by
  have hM₀ := hM
  obtain ⟨fa, fW, A₀, B₀, F, cutS, cutA⟩ := m2RotView_slotFacts_cut ops hM hC hK
  have hIv := m2RotView_runInvCore ops hC
  obtain ⟨hD, hu, -, hI, -, -, ⟨R⟩⟩ := hM
  have hS := m2RotView_sameShape ops r d
  set v := r.m2RotView ops d with hv
  have hIL : ∀ n < v.program.length, Record.itemLen Cat rs n = Record.itemLen Cat v n :=
    fun n hn => m2Subdiv_itemLen Cat hs hn
  have hN : ∀ g (hg : g < v.faces.length), ∀ i, ∀ it ∈ faceItems (v.faces[g]) i, it.node < v.program.length :=
    fun g hg i it hit => itemNode_lt_core hIv (mem_allItems (List.getElem_mem hg)
      (mem_dart_of_faceItems (F.nodupLen g hg).2 hit) (F.nodupLen g hg).1 (F.nodupLen g hg).2 hit)
  have hNm : ∀ it ∈ intervalItems (v.m2Fz d), it.node < v.program.length := by
    intro it hit
    rw [← F.movedW] at hit
    rcases List.mem_append.mp hit with h | h
    · exact hN _ F.hfW _ it h
    · exact hN _ F.hfW _ it (List.mem_of_mem_take h)
  have hY := m2Subdiv_itemLen_Y Cat hs hIv.backward hps (m2Pieces_below (d := d) hIv)
  have hraNot : ∀ g (hg : g < v.faces.length), g ≠ fa → v.m2Ra d ∉ (v.faces[g]).1 :=
    fun g hg hne h => hne (face_idx_unique F.disjoint hg F.hfa h F.raIn)
  -- the trees
  have Fv : M2RelabFacts v d := hS.m2RelabFacts (R.m2RelabFacts hu hI.toCore)
  have hperm := R.m2Subdiv_view_crossings hu hI hS hs
  rw [if_neg hps] at hperm
  have hcross : ∀ κ p, (κ, p) ∈ Record.crossingItems rs ↔
      (κ = 2 * v.keyBound ∧ p = (v.m2Wy d).2) ∨ (κ, p) ∈ Record.crossingItems (v.m2Relab d) := by
    intro κ p
    unfold Record.crossingItems
    rw [hperm.mem_iff]
    simp
  have hcrossRel : ∀ κ p, (κ, p) ∈ Record.crossingItems (v.m2Relab d) → κ ≠ 2 * v.keyBound ∧ p < v.program.length := by
    intro κ p h
    obtain ⟨⟨κ₀, h₀⟩, hlt⟩ := Fv.cross_rel h
    exact ⟨by omega, crossNode_lt_core hIv h₀⟩
  have hreads : ∀ κ p e, (κ, p, e) ∈ Record.readoutItems rs ↔ (κ, p, e) ∈ Record.readoutItems (v.m2Relab d) :=
    fun κ p e => (R.m2Subdiv_view_readouts hu hI hS hs).mem_iff
  have hreadRel : ∀ κ p e, (κ, p, e) ∈ Record.readoutItems (v.m2Relab d) →
      κ ≠ 2 * v.keyBound ∧ p < v.program.length := by
    intro κ p e h
    have h' := Fv.read_rel.mp h
    have hk := Fv.readKeys _ h'
    exact ⟨by simp only at hk; omega, readNode_lt_core hIv h'⟩
  have hfreshS : ∀ g < v.faces.length, ∀ t ∈ Record.readingSlots Cat (v.m2Relab d) g, t.1 ≠ 2 * v.keyBound := by
    intro g hg t ht
    rw [readingSlots_eq_flatMap, m2Relab_faceReading_map hg] at ht
    obtain ⟨it, hit, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨it₀, h₀, rfl⟩ := List.mem_map.mp hit
    obtain ⟨i, -, hi⟩ := mem_faceReading_items (F.nodupLen g hg).1 (F.nodupLen g hg).2 h₀
    have hfr := (m2RotView_fresh ops hM₀).1 _ (List.getElem_mem hg) i it₀ hi
    unfold slotG at ht
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp ht
    exact hfr
  by_cases heq : fa = fW
  · subst heq
    obtain ⟨u, Aidx, hA1, hW2, hW3, hA2, hap, hA3⟩ := F.slots_same hs hps hIL hN hNm hY rfl
    have hraV : v.m2Ra d ∈ A₀ ++ v.graph.R (v.graph.L (v.m2z d)) :: v.m2z d ::
        v.graph.L (v.graph.R (v.m2z d)) :: B₀ := by
      have h : v.m2Ra d ∈ (v.faces[fa]'F.hfa).1.filter (v.graph.m2Keep (v.m2z d)) :=
        List.mem_filter.mpr ⟨F.raIn, F.raKeep⟩
      rw [F.filterW] at h
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_cons.mp h with h | h
        · rw [h]; simp
        · simp [h]
    have hread := flatMap_cut_at F.nodupW hraV (faceItems (v.faces[fa]'F.hfa)) (v.stretchItems (v.graph.R (v.m2Ra d))).length
    rw [← F.readW] at hread
    have hAidx := hA3.trans (length_prefix_m2Old v d _ _ _ _)
    obtain ⟨A, tr, CF, H⟩ := m2Subdiv_cupSub_of hs hcore hC₁ hIv hcov hCI hCW hl hold hCat hK hps F.hfa F.hfW F.raIn
      hraNot hread (cutS rfl) u (fun g hg h1 h2 => F.slots_other hs hps hIL hN hg h1 h2) (fun h => absurd rfl h)
      (by rw [hW2, if_pos rfl, ← hAidx]; exact hA1) hW3 (by rw [← hAidx]; exact hA2) (fun _ => by rw [← hAidx]; exact hap)
      hcross hcrossRel hreads hreadRel hfreshS
    exact ⟨fa, fa, u, A, tr, CF, H⟩
  · obtain ⟨u, Aidx, hW1, hW2, hW3, hA1, hA2, hA3⟩ := F.slots_apart hs hps hIL hN hNm hY heq
    have hread := flatMap_cut_at (F.nodupLen fa F.hfa).1 F.raIn (faceItems (v.faces[fa]'F.hfa))
      (v.stretchItems (v.graph.R (v.m2Ra d))).length
    rw [← faceReading_darts' _ (F.nodupLen fa F.hfa).1 (F.nodupLen fa F.hfa).2] at hread
    have hAidx := hA3.trans (length_prefix_m2Old v d _ _ _ _)
    obtain ⟨A, tr, CF, H⟩ := m2Subdiv_cupSub_of hs hcore hC₁ hIv hcov hCI hCW hl hold hCat hK hps F.hfa F.hfW F.raIn
      hraNot hread (cutA heq) u (fun g hg h1 h2 => F.slots_other hs hps hIL hN hg h1 h2) (fun _ => hW1)
      (by rw [hW2, if_neg heq, ← hAidx]; exact hA1) hW3 (by rw [← hAidx]; exact hA2) (fun h => absurd h heq)
      hcross hcrossRel hreads hreadRel hfreshS
    exact ⟨fa, fW, u, A, tr, CF, H⟩

/-- **When the moved interval has no piece, the subdivision of the view is a subdivision with no cups and no
crossing**: the contents are renamed, the readings are those of the re-rooted view. -/
theorem m2RotView_cupSub_bare {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {r : Record} {nm : Naming}
    {d : ℕ} (hM : M2Facts Kt K letters decs PM r nm d st) (hC : RunInvCore K (m2RotStage ops r d))
    (hK : K.DetachedLocal) (hCat : Cat.FlatRename) (hl : Cat.WordsListed (r.m2RotView ops d).program)
    (hold : Cat.OldWords (r.m2RotView ops d).program) {rs : Record}
    (hcov : Record.Covered Cat K (r.m2RotView ops d))
    (hCW : ∀ f ∈ (r.m2RotView ops d).faces, (nodeValue K (r.m2RotView ops d) f.2.2).tgt =
      (Record.faceReading f).flatMap (r.m2RotView ops d).itemWord)
    (hs : m2Subdiv (r.m2RotView ops d) d = some rs) (hps : intervalPieces ((r.m2RotView ops d).m2Fz d) = []) :
    ∃ fa fW u A tr CF, Record.CupSub Cat K ((r.m2RotView ops d).m2Relab d) rs fa fW u
      ((intervalItems ((r.m2RotView ops d).m2Fz d)).flatMap (slotG Cat (r.m2RotView ops d))).length
      (2 * (r.m2RotView ops d).keyBound) ((r.m2RotView ops d).m2Wy d).2 A tr CF := by
  have hM₀ := hM
  obtain ⟨fa, fW, A₀, B₀, F, -, -⟩ := m2RotView_slotFacts_cut ops hM hC hK
  have hIv := m2RotView_runInvCore ops hC
  obtain ⟨hD, hu, -, hI, -, -, ⟨R⟩⟩ := hM
  have hS := m2RotView_sameShape ops r d
  set v := r.m2RotView ops d with hv
  have hmov : intervalItems (v.m2Fz d) = [] := intervalItems_eq_nil hps
  have hpn : v.m2Pn d = [] := by unfold Record.m2Pn; rw [hps]; rfl
  have hIL : ∀ n < v.program.length, Record.itemLen Cat rs n = Record.itemLen Cat v n :=
    fun n hn => m2Subdiv_itemLen Cat hs hn
  have hN : ∀ g (hg : g < v.faces.length), ∀ i, ∀ it ∈ faceItems (v.faces[g]) i, it.node < v.program.length :=
    fun g hg i it hit => itemNode_lt_core hIv (mem_allItems (List.getElem_mem hg)
      (mem_dart_of_faceItems (F.nodupLen g hg).2 hit) (F.nodupLen g hg).1 (F.nodupLen g hg).2 hit)
  have hslots : ∀ g < v.faces.length, Record.readingSlots Cat rs g = Record.readingSlots Cat (v.m2Relab d) g :=
    fun g hg => F.slots_bare hs hps hIL hN hg
  have hR := m2Subdiv_ren (Cat := Cat) hs hCat hIv.backward
  have hlen : (v.m2Relab d).faces.length = v.faces.length := m2Relab_faces_length
  have hrsl : rs.faces.length = v.faces.length := m2Subdiv_faces_length hs
  -- every content is renamed
  have htag : ∀ g < v.faces.length, Record.tagF Cat K rs g = renameP (extRen Cat v rs) (Record.tagF Cat K (v.m2Relab d) g) := by
    intro g hg
    rw [tagF_m2Relab]
    unfold Record.tagF
    have hc : Record.faceContent rs g = Record.faceContent v g := by
      rw [m2Subdiv_faceContent hs hg, faceContent_getElem hg, hpn]
      split_ifs <;> rfl
    rw [hc]
    exact m2Subdiv_tagged_old hs hCat hK hIv hcov (content_lt_core hIv hg)
  have hold' : ∀ g < v.faces.length, ∀ y, RunLetter (Cat.plusProgram rs.program) (Record.tagF Cat K rs g) y ↔
      RunLetter (Cat.plusProgram (v.m2Relab d).program) (Record.tagF Cat K (v.m2Relab d) g) y := fun g hg y => by
    rw [htag g hg]; exact runLetter_progRename hR _ y
  have hjoin : ∀ g < v.faces.length, ∀ a b φ, RunJoins (Cat.plusProgram rs.program) (Record.tagF Cat K rs g) 0 a b φ ↔
      RunJoins (Cat.plusProgram (v.m2Relab d).program) (Record.tagF Cat K (v.m2Relab d) g) 0 a b φ := fun g hg a b φ => by
    rw [htag g hg]; exact runJoins_progRename hR _ 0 a b φ
  have htgt : ∀ g < v.faces.length, runTgt (Cat.plusProgram rs.program) (Record.tagF Cat K rs g) 0 =
      runTgt (Cat.plusProgram (v.m2Relab d).program) (Record.tagF Cat K (v.m2Relab d) g) 0 := fun g hg => by
    rw [htag g hg]; exact runTgt_progRename hR _ 0
  -- the trees
  have Fv : M2RelabFacts v d := hS.m2RelabFacts (R.m2RelabFacts hu hI.toCore)
  have hperm := R.m2Subdiv_view_crossings hu hI hS hs
  rw [if_pos hps, List.nil_append] at hperm
  have hcrossRel : ∀ κ p, (κ, p) ∈ Record.crossingItems (v.m2Relab d) → κ ≠ 2 * v.keyBound ∧ p < v.program.length := by
    intro κ p h
    obtain ⟨⟨κ₀, h₀⟩, hlt⟩ := Fv.cross_rel h
    exact ⟨by omega, crossNode_lt_core hIv h₀⟩
  have hreadRel : ∀ κ p e, (κ, p, e) ∈ Record.readoutItems (v.m2Relab d) →
      κ ≠ 2 * v.keyBound ∧ p < v.program.length := by
    intro κ p e h
    have h' := Fv.read_rel.mp h
    have hk := Fv.readKeys _ h'
    exact ⟨by simp only at hk; omega, readNode_lt_core hIv h'⟩
  have hcr : ∀ κ p, (κ, p) ∈ Record.crossingItems rs ↔ (κ, p) ∈ Record.crossingItems (v.m2Relab d) :=
    fun κ p => hperm.mem_iff
  have hnoY : ((2 * v.keyBound, (v.m2Wy d).2)) ∉ Record.crossingItems rs := fun h =>
    (hcrossRel _ _ ((hcr _ _).mp h)).1 rfl
  obtain ⟨more, hm⟩ := m2Subdiv_program_ext hs
  have hexprs : rs.exprs = v.exprs ++ [] := by
    rw [m2Subdiv_exprs hs, hpn]; simp [cupChain]
  obtain ⟨-, hstarts, haux⟩ := markers_noLegs (Cat := Cat) (K := K) (es := []) hK hIv.backward hIv.exprsBelow hm hexprs
    (fun e he => absurd he List.not_mem_nil)
  have hLz : ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length = 0 := by rw [hmov]; rfl
  refine ⟨fa, fW, 0, 0, Sum.inl, [], ?_⟩
  rw [hLz]
  exact {
    len := by rw [hrsl, hlen]
    hfa := by rw [hlen]; exact F.hfa
    hfW := by rw [hlen]; exact F.hfW
    letterO := fun f hf _ y => hold' f (by rwa [hlen] at hf) y
    joinsO := fun f hf _ a b φ => hjoin f (by rwa [hlen] at hf) a b φ
    tgtO := fun f hf _ => htgt f (by rwa [hlen] at hf)
    letterA := fun y hy => .inl ⟨y, rfl, (hold' fa F.hfa y).mp hy⟩
    joinsA := fun a b φ h => .inr ⟨(hjoin fa F.hfa a b φ).mp h, rfl, rfl⟩
    linkA := fun y => Relation.EqvGen.refl _
    oldJoinA := fun a b φ h => (hjoin fa F.hfa a b φ).mpr h
    tgtA := by
      rw [htgt fa F.hfa]
      simp [insL, List.map_map, Function.comp_def]
    cfLen := rfl
    cfNodup := List.nodup_nil
    slotsO := fun f hf _ _ => hslots f (by rwa [hlen] at hf)
    slotsW := fun _ => by rw [hslots fW F.hfW]; simp [replL, farSlots]
    slotsA := by
      rw [hslots fa F.hfa]
      split_ifs <;> simp [insL, replL, farSlots, nearSlots]
    uL := by simp
    tgtLen := fun f hf => by
      have hf' : f < v.faces.length := by rwa [hlen] at hf
      rw [length_readingSlots_m2Relab v d hf', tagF_m2Relab]
      exact length_runTgt_tagF hIv hcov hl hold hCW hf'
    hA := Nat.zero_le _
    apart := fun _ => .inl (Nat.zero_le _)
    cross := fun κ p => by
      rw [hcr κ p]
      constructor
      · exact .inl
      · rintro (h | ⟨rfl, rfl, h⟩)
        · exact h
        · exact absurd h hnoY
    memY := fun h => absurd h (lt_irrefl 0)
    freshC := fun p h => (hcrossRel _ p h).1 rfl
    reads := fun κ p e => (R.m2Subdiv_view_readouts hu hI hS hs).mem_iff
    freshR := fun p e h => (hreadRel _ p e h).1 rfl
    lenY := fun h => absurd h hnoY
    itemLenC := fun κ p h => m2Subdiv_itemLen Cat hs (hcrossRel κ p h).2
    itemLenR := fun κ p e h => ⟨m2Subdiv_itemLen Cat hs (hreadRel κ p e h).2,
      fun d' o => readoutPairs_ext (Cat := Cat) (r := v.m2Relab d) hIv.backward ⟨more, hm⟩ d' p (hreadRel κ p e h).2 o⟩
    freshS := fun f hf t ht => by
      have hf' : f < v.faces.length := by rwa [hlen] at hf
      rw [readingSlots_eq_flatMap, m2Relab_faceReading_map hf'] at ht
      obtain ⟨it, hit, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨it₀, h₀, rfl⟩ := List.mem_map.mp hit
      obtain ⟨i, -, hi⟩ := mem_faceReading_items (F.nodupLen f hf').1 (F.nodupLen f hf').2 h₀
      have hfr := (m2RotView_fresh ops hM₀).1 _ (List.getElem_mem hf') i it₀ hi
      unfold slotG at ht
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp ht
      exact hfr
    markersEq := ⟨fun m => (m.1, m.2.1, renamePort (extRen Cat v rs) m.2.2), fun _ => ⟨rfl, rfl⟩, fun f hf => by
      rw [htag f (by rwa [hlen] at hf), markers_progRename hR]⟩
    markerTr := fun e he => rfl
    legsEq := fun f _ e _ => ⟨by rw [hstarts]; rfl, by rw [haux]; rfl⟩
    wordR := fun κ p e h => by rw [hm, WordProgram.word_append _ _ (hreadRel κ p e h).2]; rfl }

end View

end SymPlGH.Paper.Section14Record

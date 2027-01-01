module

public import SymPlGH.Even.Direct.CircleCutsElim
public import SymPlGH.Even.Direct.FuseConnJoins
public import SymPlGH.Even.Direct.White.WhitePetalNextWritten
public import SymPlGH.Even.Direct.RegionStepLabels
public import SymPlGH.Even.Direct.Replay.ReplayLabelPassages

/-!
# The closed classes of a fused disk are labelled strands

Lemmas 14.23 and 14.34 (the strands are paths and circles; a strand carries one
letter, its label) and Lemma 14.34.

A class of slots of a disk joined through the disk, with no slot at a boundary port, reads letters of internal ribbons
of the disk only. Two such classes whose first slots read letters of one label are one class: the letters of one label
are joined by passages of the drawing (`LabelComponents`), and a passage at a letter of an internal ribbon passes a
node of the disk (`mem_region_of_passesAt`), so it is a join through the disk of two slots reading its letters
(`diskSlot_passesAt`). So the closed classes of the elimination of the disk are at most the labels, that is the strand
starts of the state (`length_elimClosed_le_strands`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **A ribbon lies twice among the ends of a list of ribbons.** -/
theorem two_le_count_bothEnds {IO : List ℕ} {e : ℕ} (he : e ∈ IO) : 2 ≤ ((bothEnds IO).map Prod.fst).count e := by
  induction IO with
  | nil => exact absurd he List.not_mem_nil
  | cons a IO ih =>
    have hc : (bothEnds (a :: IO)).map Prod.fst = a :: a :: (bothEnds IO).map Prod.fst := by
      simp [bothEnds]
    rw [hc]
    rcases List.mem_cons.mp he with rfl | he
    · simp
    · have := ih he
      simp only [List.count_cons]
      omega

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **A passage lies at two ports of its node.** -/
theorem ports_of_passesAt {st : MacroState} {v : MacroVertex} {a b : ℕ × ℕ}
    (h : PassesAt T listOne tsrc st v a b) : (∃ q ∈ v.2, q.1 = a.1) ∧ ∃ q ∈ v.2, q.1 = b.1 := by
  rcases h with ⟨recipe, -, j, j', hj, hj', -⟩ | ⟨yIn, yOut, k, hsh, rfl, rfl, -⟩
  · have ha := List.mem_of_getElem? hj
    have hb := List.mem_of_getElem? hj'
    obtain ⟨q, hq, hqa⟩ := List.mem_flatMap.mp ha
    obtain ⟨q', hq', hqb⟩ := List.mem_flatMap.mp hb
    exact ⟨⟨q, hq, (mem_portPlaces hqa).1.symm⟩, ⟨q', hq', (mem_portPlaces hqb).1.symm⟩⟩
  · rcases hsh with ⟨s, legIn, legOut, rfl⟩ | ⟨g, rfl, rfl, rfl⟩
    · exact ⟨⟨(yIn, false), by simp [stripNode], rfl⟩, ⟨(yOut, true), by simp [stripNode], rfl⟩⟩
    · exact ⟨⟨(g.yIn, false), by simp [hostPassNode], rfl⟩, ⟨(g.yOut, true), by simp [hostPassNode], rfl⟩⟩

/-- **A node of the drawing at an internal ribbon of a region is a node of the region.** -/
theorem mem_region_of_port {m : Macro} (wf : m.WellFormed) {O Z : List MacroVertex} (hn : m.2.2.Perm (O ++ Z))
    {IO : List ℕ} {Bd : List (ℕ × Bool)} (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd)) {v : MacroVertex}
    (hv : v ∈ m.2.2) {q : ℕ × Bool} (hq : q ∈ v.2) (hqI : q.1 ∈ IO) : v ∈ O := by
  rcases List.mem_append.mp (hn.subset hv) with h | h
  · exact h
  · exfalso
    have two : 2 ≤ (portList O).count q.1 := by
      have hP : (portList O).Perm ((bothEnds IO ++ Bd).map Prod.fst) := by
        unfold portList
        rw [← List.map_flatMap]
        exact ports.map _
      rw [hP.count_eq, List.map_append, List.count_append]
      have := two_le_count_bothEnds hqI
      omega
    exact not_mem_rest_of_twice wf hn two (List.mem_flatMap.mpr ⟨v, h, List.mem_map_of_mem hq⟩)

namespace ReplayTable.FoldedExtraction

variable {T} (X : T.FoldedExtraction)

/-- **The closed classes of the elimination of a disk are at most the strand starts**
(Lemmas 14.23 and 14.34): the first slots of two closed classes reading letters of one label are
joined through the disk. -/
theorem length_elimClosed_le_strands {st : MacroState} (wf : st.1.WellFormed)
    {O Z : List MacroVertex} {IO : List ℕ} {Bd : List (ℕ × Bool)} (hn : st.1.2.2.Perm (O ++ Z))
    (kinds' : ∀ v ∈ O, X.FuseNode (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd)
      (macroWord (st.1.extendWords (X.fuseMoreOf st.1 O IO Bd))) v)
    (recNodes : ∀ v ∈ O, T.RecordNode st.1 v) (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd))
    (hnd : (O.flatMap Prod.snd).Nodup) (bdNd : (Bd.map Prod.fst).Nodup)
    (in_names : ∀ e ∈ IO, e ∈ st.1.2.1.map Prod.fst)
    (oldIO : ∀ e ∈ IO, ∀ a ∈ macroWord st.1 e, a.1 ∈ T.oldLetters) (hLC : LabelComponents T listOne tsrc st)
    (hlab : ∀ e ∈ IO, ∀ j < (macroWord st.1 e).length, (positionLabel st (e, j)).isSome)
    {nodes : List (List (ℕ × Bool) × NFPay K)} (hBd : ∀ q ∈ Bd, q ∈ nodes.flatMap Prod.fst) :
    (elimClosed (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) listOne tsrc
      (macroWord (st.1.extendWords (X.fuseMoreOf st.1 O IO Bd))) (X.fuseStart st.1 O IO Bd) IO nodes []).length ≤
      st.strands.length := by
  classical
  set word := macroWord (st.1.extendWords (X.fuseMoreOf st.1 O IO Bd)) with hword
  set R := Relation.EqvGen (ElimJoin (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) listOne tsrc word
    (X.fuseStart st.1 O IO Bd) IO []) with hR
  have hflat : (X.fuseStart st.1 O IO Bd).flatMap Prod.fst = O.flatMap Prod.snd := by
    simp only [List.flatMap, X.fuseStart_fst]
  unfold elimClosed
  rw [hflat]
  set D := fuseRowSlots word (O.flatMap Prod.snd) with hDdef
  set cur := fuseRowSlots word (nodes.flatMap Prod.fst) with hcur
  have hD : D.Nodup := nodup_fuseRowSlots word hnd
  have hwordIO : ∀ e ∈ IO, word e = macroWord st.1 e := fun e he =>
    macroWord_extendWords st.1 wf _ e (in_names e he)
  -- a slot joined to a closed class reads an internal ribbon
  have inner : ∀ c ∈ closedReps D cur R, ∀ d, R c d → d ∈ D → d.1.1 ∈ IO := by
    intro c hc d hcd hdD
    obtain ⟨-, hcl, -⟩ := mem_closedReps.mp hc
    obtain ⟨hd1, hd2⟩ := mem_fuseRowSlots.mp hdD
    rcases List.mem_append.mp (ports.subset hd1) with h | h
    · exact mem_bothEnds.mp h
    · exact absurd hcd (hcl d (mem_fuseRowSlots.mpr ⟨hBd _ h, hd2⟩))
  -- the label of the letter a slot reads
  have labelOf : ∀ c ∈ D, c.1.1 ∈ IO → ∃ l, positionLabel st (fuseSlotPlace word c) = some l ∧
      fuseSlotPlace word c ∈ drawingPositions st.1 ∧ OldPlace T st (fuseSlotPlace word c) := by
    intro c hcD hIO
    obtain ⟨-, hc2⟩ := mem_fuseRowSlots.mp hcD
    have hlt := fuseSlotPlace_snd_lt hc2
    rw [hwordIO _ hIO] at hlt
    have hz : fuseSlotPlace word c = (c.1.1, (fuseSlotPlace word c).2) := by
      rw [← fuseSlotPlace_fst word c]
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hlab _ hIO _ hlt)
    refine ⟨l, by rw [hz]; exact hl, by rw [hz]; exact mem_drawingPositions (in_names _ hIO) hlt, ?_⟩
    rw [hz]
    exact ⟨(macroWord st.1 c.1.1)[(fuseSlotPlace word c).2], List.getElem?_eq_getElem hlt,
      oldIO _ hIO _ (List.getElem_mem hlt)⟩
  refine length_closedReps_le hD (fun a b h => Relation.EqvGen.symm a b h) st.strands
    (fun c => (positionLabel st (fuseSlotPlace word c)).getD (0, 0)) (fun c hc => ?_) (fun c hc c' hc' e => ?_)
  · obtain ⟨hcD, -, -⟩ := mem_closedReps.mp hc
    obtain ⟨l, hl, -, -⟩ := labelOf c hcD (inner c hc c (Relation.EqvGen.refl _) hcD)
    simp only [hl, Option.getD_some]
    exact positionLabel_mem_strands hl
  · obtain ⟨hcD, -, -⟩ := mem_closedReps.mp hc
    obtain ⟨hcD', -, -⟩ := mem_closedReps.mp hc'
    obtain ⟨l, hl, hzD, hzO⟩ := labelOf c hcD (inner c hc c (Relation.EqvGen.refl _) hcD)
    have hIO' : c'.1.1 ∈ IO := by
      obtain ⟨hd1, hd2⟩ := mem_fuseRowSlots.mp hcD'
      obtain ⟨-, hcl', -⟩ := mem_closedReps.mp hc'
      rcases List.mem_append.mp (ports.subset hd1) with h | h
      · exact mem_bothEnds.mp h
      · exact absurd (Relation.EqvGen.refl c') (hcl' c' (mem_fuseRowSlots.mpr ⟨hBd _ h, hd2⟩))
    obtain ⟨l', hl', hzD', hzO'⟩ := labelOf c' hcD' hIO'
    simp only [hl, hl', Option.getD_some] at e
    subst e
    have hpass := hLC.1 _ hzD _ hzD' hzO hzO' l hl hl'
    -- the places of the slots of the class of `c`
    let P : ℕ × ℕ → Prop := fun w => ∃ d, DiskSlot word O d w ∧ R c d
    have fwd : ∀ a b, Passes T listOne tsrc st a b → P a → P b := by
      rintro a b ⟨-, -, v, hv, hab⟩ ⟨d, ⟨hdD, hda⟩, hcd⟩
      obtain ⟨⟨q, hq, hqa⟩, -⟩ := ports_of_passesAt T hab
      have hdI := inner c hc d hcd hdD
      have hvO : v ∈ O := mem_region_of_port wf hn ports hv hq (by
        rw [hqa, ← hda, fuseSlotPlace_fst]; exact hdI)
      obtain ⟨d₁, d₂, hd₁, hd₂, hj⟩ := X.diskSlot_passesAt wf hn kinds' recNodes hvO hab
      exact ⟨d₂, hd₂, Relation.EqvGen.trans _ _ _ hcd (Relation.EqvGen.trans _ _ _
        (diskSlot_same ports bdNd ⟨hdD, hda⟩ hd₁) (Relation.EqvGen.rel _ _ hj))⟩
    have bwd : ∀ a b, Passes T listOne tsrc st a b → P b → P a := by
      rintro a b ⟨-, -, v, hv, hab⟩ ⟨d, ⟨hdD, hdb⟩, hcd⟩
      obtain ⟨-, ⟨q, hq, hqb⟩⟩ := ports_of_passesAt T hab
      have hdI := inner c hc d hcd hdD
      have hvO : v ∈ O := mem_region_of_port wf hn ports hv hq (by
        rw [hqb, ← hdb, fuseSlotPlace_fst]; exact hdI)
      obtain ⟨d₁, d₂, hd₁, hd₂, hj⟩ := X.diskSlot_passesAt wf hn kinds' recNodes hvO hab
      exact ⟨d₁, hd₁, Relation.EqvGen.trans _ _ _ hcd (Relation.EqvGen.trans _ _ _
        (diskSlot_same ports bdNd ⟨hdD, hdb⟩ hd₂) (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hj)))⟩
    have key := eqvGen_iff_of_step (P := P) (fun a b hab => ⟨fwd a b hab, bwd a b hab⟩) hpass
    obtain ⟨d, hd, hcd⟩ := key.mp ⟨c, ⟨hcD, rfl⟩, Relation.EqvGen.refl _⟩
    exact Relation.EqvGen.trans _ _ _ hcd (diskSlot_same ports bdNd hd ⟨hcD', rfl⟩)

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct

module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeRunsFaces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeMarkLetters
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivKeyed

/-!
# The sides of the two closings (Theorem 14.10, `The diagram`; proof of Lemma 14.23)

* The port of the bend of a closing reads, at an old node, what the side of the crossing it closes reads
  (`closeNode_portOccs_iff`), the side being the one of its passage (`sideDual_near_far`).
* A key that keeps its crossings and orientations keeps the blocks of its sides (`Record.SideAgree.wBlockAt`).
* Each side of a reading with distinct keyed items is read at one interval (`reading_keyed`), and the letters of
  the readings of two faces are distinct (`readings_slots_nodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The port of the bend of a closing** reads, at a node before it, what the side of the crossing reads. -/
theorem closeNode_portOccs_iff (hF : Cat.FlatCat) {ws : WordProgram} (hB : Backward ws) {n : ℕ} {b : Bool}
    {p p₀ q : ℕ} (hc : CloseNode ws n b p p₀) (hq : q < n) (hql : q < ws.length) (hp₀ : p₀ < ws.length)
    (kd : ℕ × Bool) :
    kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p₀, true) ↔
      kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p, !b) := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, hn, hd⟩
  · exact Iff.rfl
  · exact portOccs_dual_node hF hB hp₀ hql (by omega) hd kd

/-- The orientations of the two sides of a crossing are those of its passage. -/
theorem sideDual_near_far {r : Record} {κ : ℕ} {v : Bool} (h : (Record.crossingInvs r).lookup κ = some v) :
    Record.sideDual r κ nearSide = !v ∧ Record.sideDual r κ farSide = v := by
  unfold Record.sideDual
  rw [h]
  exact ⟨rfl, rfl⟩

/-- **A key that keeps its crossings and orientations keeps the blocks of its sides.** -/
theorem Record.SideAgree.wBlockAt {s s' : Record} {κ : ℕ} (h : Record.SideAgree s s' κ) (q c off : ℕ) (rev : Bool) :
    Record.WBlockAt Cat K s' q (.side κ c off rev) ↔ Record.WBlockAt Cat K s q (.side κ c off rev) := by
  simp only [Record.WBlockAt, h.program, h.cross, h.read, h.dual]

/-- **Each side of a reading with distinct keyed items is read at one interval.** -/
theorem reading_keyed (r s : Record) (f : ℕ)
    (hnd : ((Record.faceReading (r.faces.getD f ([], [], 0))).map fun it => (it.key, it.side)).Nodup) :
    ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
      (Record.itemSlots Cat s (Record.faceReading (r.faces.getD f ([], [], 0))))[j]? = some (κ, c, k) → j = b + k :=
  itemSlots_keyed_nd s _ hnd

/-- **The letters of the readings of two faces are distinct**, their keyed items being distinct. -/
theorem readings_slots_nodup (r s : Record) {f g : ℕ}
    (hnd : ((Record.faceReading (r.faces.getD f ([], [], 0)) ++ Record.faceReading (r.faces.getD g ([], [], 0))).map
      fun it => (it.key, it.side)).Nodup) :
    (Record.itemSlots Cat s (Record.faceReading (r.faces.getD f ([], [], 0))) ++
      Record.itemSlots Cat s (Record.faceReading (r.faces.getD g ([], [], 0)))).Nodup := by
  rw [← itemSlots_append Cat]
  exact itemSlots_nodup s hnd

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveAddCrossArcs
public import SymPlGH.Paper.Section14RecordPlusRunsFormSrcEnds
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSlotLayout

/-!
# The ends of the runs through the source of a placed map (Lemma 14.39(d): an addition)

The ends of the runs through the source of the map of a stored form (`Record.FormSrcEnds`) are the ends that the
created runs around the placed map ask for (`AddSrcEnds`), with the letters of the string of the items of its source
(`addSrcEnds_of_formSrcEnds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- The letters of the source of a map with the items `sa` at its source. -/
def srcLetters (Cat : PlusCatalogue P) (ws : WordProgram) (sa : List Item) (k : ℕ) : Letter :=
  (Cat.flatW (itemsWord ws sa)).getD k (0, false)

/-- **The ends of the runs through the source of the map of a stored form, around the placed map.** -/
theorem addSrcEnds_of_formSrcEnds {R : Record} (hE : Record.ExpOK Cat K R) {m : ℕ} {sa ta : List Item}
    (hl : R.exprLegs K m = some (sa, ta)) (H : Record.FormSrcEnds Cat K R m) :
    AddSrcEnds (Cat := Cat) (K := K) R (Cat.plusProgram R.program) (Record.nodeTagged Cat K R m)
      (srcLetters Cat R.program sa) := by
  obtain ⟨H1, H2⟩ := H sa ta hl
  have hm : m < R.exprs.length := Record.exprLegs_lt hl
  obtain ⟨sa', ta', hl', -, -, hon⟩ := hE.typed m hm
  rw [hl] at hl'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hl')
  have hlen : (runSrc (Cat.plusProgram R.program) (Record.nodeTagged Cat K R m) 0).length =
      (Cat.flatW (itemsWord R.program sa)).length := by
    rw [(Record.nodeTagged_lengths hE.listed hE.old hE.typed hE.cov hl 0).1,
      pLen_ports_flatW sa (fun it hit => hon it (List.mem_append_left _ hit))]
  refine ⟨fun k hk e he hle => ?_, fun k hk k' hk' hl₂ => ?_⟩
  · obtain ⟨b, hb⟩ := addSrcAt_getElem? hk
    have ha : (Cat.flatW (itemsWord R.program sa))[k]? = some (srcLetters Cat R.program sa k) := by
      unfold srcLetters
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    obtain ⟨h1, h2⟩ := H1 k _ b _ hb ha e he hle
    refine ⟨h2, ?_⟩
    rw [Bool.eq_iff_iff, h1]
    simp only [Bool.and_eq_true, Bool.not_eq_true']
  · obtain ⟨b, hb⟩ := addSrcAt_getElem? hk
    obtain ⟨b', hb'⟩ := addSrcAt_getElem? hk'
    exact H2 k k' _ _ b b' hb hb' hl₂

end SymPlGH.Paper.Section14Record

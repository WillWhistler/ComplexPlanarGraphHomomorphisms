module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBox

/-!
# The letters of a tree put into a box, taken back (Lemma 14.39(d), Lemma 14.22)

For a tree put into a box (`Record.TreeBox`), every letter of the new record is taken to a letter of the old one
(`tbBack`): a letter of an old face to itself; a letter of the near side of the crossing of an item to the letter of
the item at the same place, a letter of its far side to the letter at the mirrored place; a letter of the box on the
run of a place of its target to the letter of the items of the tree at that place, the same place for the whole run
(`boxRep`, a representative of the run). The letters of the box on no such run are the new runs (`tbNew`). The joins
of the new record go into runs of the old one (`Record.TreeBox.linkBack`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

theorem choose_congr_iff {α : Type} {p q : α → Prop} (hpq : ∀ x, p x ↔ q x) (hp : ∃ x, p x) (hq : ∃ x, q x) :
    Classical.choose hp = Classical.choose hq := by
  have : p = q := funext fun x => propext (hpq x)
  subst this; rfl

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

section Defs

attribute [local instance] Classical.propDecidable

variable (r r' : Record) (t : RTree) (kf : ℕ → ℕ)

/-- The box of the new face. -/
abbrev tbBox : CExpr P.R.signature := Record.nodeTagged Cat K r' (Record.faceContent r' r.faces.length)

/-- The program of the datum of the new record. -/
abbrev tbW : WordProgram := Cat.plusProgram r'.program

/-- **A representative of the run of a letter of the box**, the same for all letters of the run. -/
def boxRep (y : ℕ × ℕ) : ℕ × ℕ :=
  Classical.choose (⟨y, Relation.EqvGen.refl _⟩ : ∃ z, LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y z)

/-- The letter of the items of `t` at the place `j` of the box, read backwards. -/
def tbSlot (j : ℕ) : ℕ × ℕ × ℕ := (treeSlots Cat r t).reverse.getD j (0, 0, 0)

/-- The letter of the old record of a representative of a run of the box. -/
def boxBackZ (z : ℕ × ℕ) : WPos :=
  if h : ∃ j, j < mapTreeLen Cat r.program t ∧
      LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 z ((tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j (0, 0)) then
    .side (tbSlot Cat r t (Classical.choose h)).1 (tbSlot Cat r t (Classical.choose h)).2.1
      (tbSlot Cat r t (Classical.choose h)).2.2
  else .content r.faces.length z

/-- The item of a fresh key. -/
def freshIdx (κ : ℕ) : ℕ := if h : ∃ i, i < t.ritems.length ∧ kf i = κ then Classical.choose h else 0

/-- **The letters of the new record taken back** (see the head of the file). -/
def tbBack : WPos → WPos
  | .content f y => if f < r.faces.length then .content f y else boxBackZ Cat K r r' t (boxRep Cat K r r' y)
  | .side κ c k =>
    if ∃ i, i < t.ritems.length ∧ kf i = κ then
      if c = 0 then .side (tItem t (freshIdx t kf κ)).key (tItem t (freshIdx t kf κ)).sideCode k
      else .side (tItem t (freshIdx t kf κ)).key (tItem t (freshIdx t kf κ)).sideCode
        (Record.itemLen Cat r (tItem t (freshIdx t kf κ)).node - 1 - k)
    else .side κ c k

/-- **The new runs**: the letters of the box on the run of no place of its target. -/
def tbNew : WPos → Prop
  | .content f y => f = r.faces.length ∧ ¬ ∃ j, j < mapTreeLen Cat r.program t ∧
      LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y ((tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j (0, 0))
  | .side _ _ _ => False

end Defs

variable {Cat K} {r r' : Record} {t : RTree} {kf : ℕ → ℕ} {π : TPt → TPt}

theorem boxRep_linked (y : ℕ × ℕ) : LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y (boxRep Cat K r r' y) :=
  Classical.choose_spec (⟨y, Relation.EqvGen.refl _⟩ : ∃ z, LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y z)

theorem boxRep_eq {y y' : ℕ × ℕ} (h : LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y y') :
    boxRep Cat K r r' y = boxRep Cat K r r' y' := by
  unfold boxRep
  exact choose_congr_iff (fun z => ⟨fun h' => h.symm.trans _ _ _ h', fun h' => h.trans _ _ _ h'⟩) _ _

theorem freshIdx_eq (hinj : ∀ i j, i < t.ritems.length → j < t.ritems.length → kf i = kf j → i = j) {i : ℕ}
    (hi : i < t.ritems.length) : freshIdx t kf (kf i) = i := by
  have h : ∃ i', i' < t.ritems.length ∧ kf i' = kf i := ⟨i, hi, rfl⟩
  unfold freshIdx
  rw [dif_pos h]
  exact hinj _ _ (Classical.choose_spec h).1 hi (Classical.choose_spec h).2

namespace Record.TreeBox

variable (H : Record.TreeBox Cat K r r' t kf π)
include H

theorem nodeTagged_eq : Record.nodeTagged Cat K r' = Record.nodeTagged Cat K r := nodeTagged_congr H.prog H.exprs

theorem tbItemLen_eq (q : ℕ) : Record.itemLen Cat r' q = Record.itemLen Cat r q := by
  unfold Record.itemLen; rw [H.prog]

theorem tbReadoutPairs_eq : ∀ (p d off : ℕ), Record.readoutPairs Cat r' p d off = Record.readoutPairs Cat r p d off
  | _, 0, _ => rfl
  | p, d + 1, off => by
    simp only [Record.readoutPairs, nodeAt, H.prog, H.tbItemLen_eq]
    split
    · split
      · next _ _ _ _ z _ => rw [tbReadoutPairs_eq z d]
      · rfl
    · rfl

theorem tbBack_old {f : ℕ} (hf : f < r.faces.length) (y : ℕ × ℕ) :
    tbBack Cat K r r' t kf (.content f y) = .content f y := by
  simp [tbBack, hf]

theorem back_fresh_near {i : ℕ} (hi : i < t.ritems.length) (k : ℕ) :
    tbBack Cat K r r' t kf (.side (kf i) 0 k) = .side (tItem t i).key (tItem t i).sideCode k := by
  have h : ∃ i', i' < t.ritems.length ∧ kf i' = kf i := ⟨i, hi, rfl⟩
  simp only [tbBack, if_pos h, freshIdx_eq H.freshInj hi, ↓reduceIte]

theorem back_fresh_far {i : ℕ} (hi : i < t.ritems.length) (k : ℕ) :
    tbBack Cat K r r' t kf (.side (kf i) 1 k) =
      .side (tItem t i).key (tItem t i).sideCode (Record.itemLen Cat r (tItem t i).node - 1 - k) := by
  have h : ∃ i', i' < t.ritems.length ∧ kf i' = kf i := ⟨i, hi, rfl⟩
  simp only [tbBack, if_pos h, freshIdx_eq H.freshInj hi, show (1 : ℕ) ≠ 0 by omega, if_false]

theorem back_side_old {κ c k : ℕ} (hκ : ¬ ∃ i, i < t.ritems.length ∧ kf i = κ) :
    tbBack Cat K r r' t kf (.side κ c k) = .side κ c k := by
  simp only [tbBack, if_neg hκ]

/-- The index of the item of a letter read in an old face is the item of its key and side code. -/
theorem tIdx_spec {f : ℕ} (hf : f < r.faces.length) {s : ℕ × ℕ × ℕ} (hs : s ∈ Record.readingSlots Cat r f)
    (hk : s.1 ∈ t.keys) : tIdx t s.1 s.2.1 < t.ritems.length ∧ (tItem t (tIdx t s.1 s.2.1)).key = s.1 ∧
      (tItem t (tIdx t s.1 s.2.1)).sideCode = s.2.1 := by
  obtain ⟨i, hi, hk', hc'⟩ := H.readT f hf s hs hk
  have hex : ∃ it ∈ t.ritems, decide (it.key = s.1 ∧ it.sideCode = s.2.1) = true := by
    refine ⟨tItem t i, ?_, by simp [hk', hc']⟩
    unfold tItem; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hlt : tIdx t s.1 s.2.1 < t.ritems.length := List.findIdx_lt_length_of_exists hex
  refine ⟨hlt, ?_⟩
  have := List.findIdx_getElem (w := hlt)
  unfold tItem
  rw [List.getD_eq_getElem _ _ hlt]
  simpa [tIdx] using this

/-- **A letter of an old face read at the near side of a crossing is taken back to itself.** -/
theorem back_nearSlot {f : ℕ} (hf : f < r.faces.length) {s : ℕ × ℕ × ℕ} (hs : s ∈ Record.readingSlots Cat r f) :
    tbBack Cat K r r' t kf (.side (nearSlot t kf s).1 (nearSlot t kf s).2.1 (nearSlot t kf s).2.2) =
      .side s.1 s.2.1 s.2.2 := by
  unfold nearSlot
  by_cases hk : s.1 ∈ t.keys
  · rw [if_pos hk]
    obtain ⟨hlt, h1, h2⟩ := H.tIdx_spec hf hs hk
    simp only
    rw [H.back_fresh_near hlt, h1, h2]
  · rw [if_neg hk]
    refine H.back_side_old ?_
    rintro ⟨i, hi, he⟩
    exact H.readFresh f hf s hs i hi he.symm

/-- **The box pairs a place of its target with its partner in the tree**: the letter of the box at the place `j`
is taken back onto the run of the letter of the items of `t` at the place `j`. -/
theorem back_tgt {j : ℕ} (hj : j < mapTreeLen Cat r.program t) :
    Record.WLinked Cat K r
      (tbBack Cat K r r' t kf (.content r.faces.length ((tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j (0, 0))))
      (.side (tbSlot Cat r t j).1 (tbSlot Cat r t j).2.1 (tbSlot Cat r t j).2.2) := by
  set y := (tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j (0, 0) with hy
  have hex : ∃ j', j' < mapTreeLen Cat r.program t ∧
      LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 (boxRep Cat K r r' y)
        ((tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j' (0, 0)) :=
    ⟨j, hj, (boxRep_linked y).symm⟩
  have hb : tbBack Cat K r r' t kf (.content r.faces.length y) =
      .side (tbSlot Cat r t (Classical.choose hex)).1 (tbSlot Cat r t (Classical.choose hex)).2.1
        (tbSlot Cat r t (Classical.choose hex)).2.2 := by
    simp only [tbBack, lt_irrefl, if_false, boxBackZ]
    rw [dif_pos hex]
  rw [hb]
  obtain ⟨hlt, hl⟩ := Classical.choose_spec hex
  set j' := Classical.choose hex
  have hl' : LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 y ((tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j' (0, 0)) :=
    (boxRep_linked y).trans _ _ _ hl
  have hv : ∀ i, i < mapTreeLen Cat r.program t → (TPt.t i).Valid (tbW Cat r') (tbBox Cat K r r') 0 := by
    intro i hi; show i < _; rw [H.tgt]; exact hi
  have hle : ∀ i, TPt.letter (tbW Cat r') (tbBox Cat K r r') 0 (.t i) =
      (tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD i (0, 0) := fun i => rfl
  rcases H.tangle.exact (hv j hj) (hv j' hlt) (by rw [hle, hle]; exact hl') with he | he
  · injection he with he'
    rw [he']; exact Relation.EqvGen.refl _
  · have hpj := H.pair j hj
    obtain ⟨-, hsp⟩ := mapTreePart_slots (Cat := Cat) H.back t H.slotOK
    cases hp : mapTreePart Cat r.program t j with
    | none =>
      rw [hp] at hpj
      obtain ⟨x, hx⟩ := hpj
      rw [hx] at he; cases he
    | some j'' =>
      rw [hp] at hpj
      have hjj : j' = j'' := by rw [hpj] at he; injection he
      rw [hjj]
      rw [hjj] at hlt
      obtain ⟨-, hJ⟩ := (hsp j hj).1 j'' hp
      exact Relation.EqvGen.symm _ _ (tJoin_wLinked (K := K) H.tmem hJ)

theorem boxSlots_get {j : ℕ} {s : ℕ × ℕ × ℕ} (hs : (boxSlots Cat r t kf)[j]? = some s) :
    ∃ i, i < t.ritems.length ∧ ∃ k, k < Record.itemLen Cat r (tItem t i).node ∧ s = (kf i, 1, k) ∧
      tbSlot Cat r t j = ((tItem t i).key, (tItem t i).sideCode, Record.itemLen Cat r (tItem t i).node - 1 - k) := by
  have hj := (List.getElem?_eq_some_iff.mp hs).1
  obtain ⟨i, hi, k, hk, h1, h2⟩ := boxSlots_treeSlots (Cat := Cat) r t kf hj
  refine ⟨i, hi, k, hk, ?_, h2⟩
  rw [List.getD_eq_getElem?_getD, hs] at h1
  exact h1

/-- **The joins of the new record go into runs of the old one.** -/
theorem joinBack {x y : WPos} (h : Record.WJoin Cat K r' x y) :
    Record.WLinked Cat K r (tbBack Cat K r r' t kf x) (tbBack Cat K r r' t kf y) := by
  match x, y, h with
  | .content f a, .content f' b, ⟨hff, hf, φ, hj⟩ =>
    subst hff
    rw [H.flen] at hf
    by_cases hfm : f < r.faces.length
    · rw [H.tbBack_old hfm, H.tbBack_old hfm]
      refine Relation.EqvGen.rel _ _ ⟨rfl, hfm, φ, ?_⟩
      rw [H.prog, H.nodeTagged_eq, H.content f hfm] at hj
      exact hj
    · have hfe : f = r.faces.length := by omega
      subst hfe
      have hl : LinkedAt (tbW Cat r') (tbBox Cat K r r') 0 a b := Relation.EqvGen.rel _ _ ⟨φ, hj⟩
      simp only [tbBack, lt_irrefl, if_false]
      rw [boxRep_eq hl]
      exact Relation.EqvGen.refl _
  | .content f a, .side κ c k, ⟨hf, j, b, htg, hsl⟩ =>
    rw [H.flen] at hf
    by_cases hfm : f < r.faces.length
    · rw [H.slotsOld f hfm, List.getElem?_map] at hsl
      obtain ⟨s₀, hs₀, he⟩ := Option.map_eq_some_iff.mp hsl
      rw [H.tbBack_old hfm]
      have hmem : s₀ ∈ Record.readingSlots Cat r f := List.mem_of_getElem? hs₀
      have hb := H.back_nearSlot hfm hmem
      rw [he] at hb
      rw [hb]
      refine Relation.EqvGen.rel _ _ ⟨hfm, j, b, ?_, hs₀⟩
      rw [H.prog, H.nodeTagged_eq, H.content f hfm] at htg
      exact htg
    · have hfe : f = r.faces.length := by omega
      subst hfe
      rw [H.slotsBox] at hsl
      obtain ⟨i, hi, k', hk', hs, hslot⟩ := H.boxSlots_get hsl
      simp only [Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      have hjN : j < mapTreeLen Cat r.program t := by
        rw [← H.tgt]; exact (List.getElem?_eq_some_iff.mp htg).1
      have ha : (tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j (0, 0) = a := by
        simp [tgtL, List.getD_eq_getElem?_getD, htg]
      have hb := H.back_tgt hjN
      rw [ha, hslot] at hb
      rw [H.back_fresh_far hi]
      exact hb
  | .side κ c k, .side κ' c' k', ⟨hκ, hor⟩ =>
    subst hκ
    rcases hor with ⟨p, hp, rfl, rfl, hk, rfl⟩ | ⟨p, d, hp, rfl, rfl, hpr⟩
    · rcases (H.crossNew κ p).mp hp with ⟨hp₀, hκt⟩ | ⟨i, hi, rfl, rfl⟩
      · have hnf : ¬ ∃ i, i < t.ritems.length ∧ kf i = κ := by
          rintro ⟨i, hi, rfl⟩; exact H.freshC i p hi hp₀
        rw [H.back_side_old hnf, H.back_side_old hnf]
        rw [H.tbItemLen_eq] at hk ⊢
        exact Relation.EqvGen.rel _ _ ⟨rfl, Or.inl ⟨p, hp₀, rfl, rfl, hk, rfl⟩⟩
      · rw [H.back_fresh_near hi, H.back_fresh_far hi, H.tbItemLen_eq]
        rw [H.tbItemLen_eq] at hk
        rw [show Record.itemLen Cat r (tItem t i).node - 1 - (Record.itemLen Cat r (tItem t i).node - 1 - k) = k by
          omega]
        exact Relation.EqvGen.refl _
    · obtain ⟨hp₀, hκt⟩ := (H.readNew κ p d).mp hp
      have hnf : ¬ ∃ i, i < t.ritems.length ∧ kf i = κ := by
        rintro ⟨i, hi, rfl⟩; exact H.freshR i p d hi hp₀
      rw [H.back_side_old hnf, H.back_side_old hnf]
      rw [H.tbReadoutPairs_eq] at hpr
      exact Relation.EqvGen.rel _ _ ⟨rfl, Or.inr ⟨p, d, hp₀, rfl, rfl, hpr⟩⟩

theorem tbLinkBack {x y : WPos} (h : Record.WLinked Cat K r' x y) :
    Record.WLinked Cat K r (tbBack Cat K r r' t kf x) (tbBack Cat K r r' t kf y) := by
  induction h with
  | rel a b hab => exact H.joinBack hab
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end Record.TreeBox

end SymPlGH.Paper.Section14Record

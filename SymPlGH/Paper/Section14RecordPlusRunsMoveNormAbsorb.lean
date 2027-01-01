module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMerge

/-!
# Absorbing a crossing into a readout leaf renames letters (Lemma 14.39(d))

A crossing `kc` (by a node of `Lc` letters) next to a readout leaf `kr` (by a node of `Lz` letters) is absorbed into
it (`NormStep.absorb`): the new readout leaf `key` reads the near side of `kc`, the string of `kr` and the far side
of `kc`, `Lc + Lz + Lc` letters. In the readings the near side of `kc`, the readout leaf and the far side of `kc`, which
stand next to each other, become the readout leaf `key`. On the letters of the diagram this is the exchange
`absorbW` of the letters of `kc` and `kr` with those of `key` (`absorbT`); the letters of each reading are renamed
by it (`slotsOf_absorb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The renaming of the letters -/

section Map

variable (key kc kr Lc Lz : ℕ)

/-- **The letters after absorbing**: the near side of `kc`, the string of `kr` and the far side of `kc` exchanged
with the string of the readout leaf `key`, every other letter kept. -/
def absorbT (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if t.2.1 = 0 ∧ t.1 = kc ∧ t.2.2 < Lc then (key, 2, t.2.2)
  else if t.2.1 = 2 ∧ t.1 = kr ∧ t.2.2 < Lz then (key, 2, Lc + t.2.2)
  else if t.2.1 = 1 ∧ t.1 = kc ∧ t.2.2 < Lc then (key, 2, Lc + Lz + t.2.2)
  else if t.2.1 = 2 ∧ t.1 = key ∧ t.2.2 < Lc + Lz + Lc then
    (if t.2.2 < Lc then (kc, 0, t.2.2) else if t.2.2 < Lc + Lz then (kr, 2, t.2.2 - Lc)
      else (kc, 1, t.2.2 - Lc - Lz))
  else t

variable {key kc kr Lc Lz}

section Cases

variable (h₁ : key ≠ kc) (h₂ : key ≠ kr)
include h₁ h₂

theorem absorbT_kc0 {j : ℕ} (hj : j < Lc) : absorbT key kc kr Lc Lz (kc, 0, j) = (key, 2, j) := by
  simp [absorbT, hj]
theorem absorbT_kr {j : ℕ} (hj : j < Lz) : absorbT key kc kr Lc Lz (kr, 2, j) = (key, 2, Lc + j) := by
  simp [absorbT, hj]
theorem absorbT_kc1 {j : ℕ} (hj : j < Lc) : absorbT key kc kr Lc Lz (kc, 1, j) = (key, 2, Lc + Lz + j) := by
  simp [absorbT, hj]
theorem absorbT_key₀ {j : ℕ} (hj : j < Lc) : absorbT key kc kr Lc Lz (key, 2, j) = (kc, 0, j) := by
  simp [absorbT, hj, h₂, show j < Lc + Lz + Lc by omega]
theorem absorbT_key₁ {j : ℕ} (hj : j < Lz) : absorbT key kc kr Lc Lz (key, 2, Lc + j) = (kr, 2, j) := by
  simp [absorbT, hj, h₂, show Lc + j < Lc + Lz + Lc by omega]
theorem absorbT_key₂ {j : ℕ} (hj : j < Lc) : absorbT key kc kr Lc Lz (key, 2, Lc + Lz + j) = (kc, 1, j) := by
  unfold absorbT
  have b1 : ¬ ((2 : ℕ) = 0 ∧ key = kc ∧ Lc + Lz + j < Lc) := by omega
  have b2 : ¬ ((2 : ℕ) = 2 ∧ key = kr ∧ Lc + Lz + j < Lz) := fun h => h₂ h.2.1
  have b3 : ¬ ((2 : ℕ) = 1 ∧ key = kc ∧ Lc + Lz + j < Lc) := by omega
  have b4 : (2 : ℕ) = 2 ∧ key = key ∧ Lc + Lz + j < Lc + Lz + Lc := ⟨rfl, rfl, by omega⟩
  dsimp only
  rw [if_neg b1, if_neg b2, if_neg b3, if_pos b4, if_neg (show ¬ (Lc + Lz + j < Lc) by omega),
    if_neg (show ¬ (Lc + Lz + j < Lc + Lz) by omega), show Lc + Lz + j - Lc - Lz = j by omega]

theorem absorbT_inv (t : ℕ × ℕ × ℕ) : absorbT key kc kr Lc Lz (absorbT key kc kr Lc Lz t) = t := by
  obtain ⟨κ, c, j⟩ := t
  by_cases a1 : c = 0 ∧ κ = kc ∧ j < Lc
  · obtain ⟨rfl, rfl, hj⟩ := a1
    rw [absorbT_kc0 h₁ h₂ hj, absorbT_key₀ h₁ h₂ hj]
  by_cases a2 : c = 2 ∧ κ = kr ∧ j < Lz
  · obtain ⟨rfl, rfl, hj⟩ := a2
    rw [absorbT_kr h₁ h₂ hj, absorbT_key₁ h₁ h₂ hj]
  by_cases a3 : c = 1 ∧ κ = kc ∧ j < Lc
  · obtain ⟨rfl, rfl, hj⟩ := a3
    rw [absorbT_kc1 h₁ h₂ hj, absorbT_key₂ h₁ h₂ hj]
  by_cases a4 : c = 2 ∧ κ = key ∧ j < Lc + Lz + Lc
  · obtain ⟨rfl, rfl, hj⟩ := a4
    by_cases b1 : j < Lc
    · rw [absorbT_key₀ h₁ h₂ b1, absorbT_kc0 h₁ h₂ b1]
    by_cases b2 : j < Lc + Lz
    · obtain ⟨i, rfl⟩ : ∃ i, j = Lc + i := ⟨j - Lc, by omega⟩
      rw [absorbT_key₁ h₁ h₂ (by omega), absorbT_kr h₁ h₂ (by omega)]
    · obtain ⟨i, rfl⟩ : ∃ i, j = Lc + Lz + i := ⟨j - Lc - Lz, by omega⟩
      rw [absorbT_key₂ h₁ h₂ (by omega), absorbT_kc1 h₁ h₂ (by omega)]
  have e : absorbT key kc kr Lc Lz (κ, c, j) = (κ, c, j) := by
    unfold absorbT; simp only [a1, a2, a3, a4, ite_false]
  rw [e, e]

end Cases

theorem absorbT_off {κ c j : ℕ} (h₀ : c = 0 ∨ c = 1 → κ ≠ kc) (h₂ : c = 2 → κ ≠ kr) (hk : c = 2 → κ ≠ key) :
    absorbT key kc kr Lc Lz (κ, c, j) = (κ, c, j) := by
  unfold absorbT
  have a1 : ¬ (c = 0 ∧ κ = kc ∧ j < Lc) := fun h => h₀ (.inl h.1) h.2.1
  have a2 : ¬ (c = 2 ∧ κ = kr ∧ j < Lz) := fun h => h₂ h.1 h.2.1
  have a3 : ¬ (c = 1 ∧ κ = kc ∧ j < Lc) := fun h => h₀ (.inr h.1) h.2.1
  have a4 : ¬ (c = 2 ∧ κ = key ∧ j < Lc + Lz + Lc) := fun h => hk h.1 h.2.1
  simp only [a1, a2, a3, a4, ite_false]

/-- The renaming on the letters of the diagram. -/
def absorbW (key kc kr Lc Lz : ℕ) : WPos → WPos
  | .content f x => .content f x
  | .side κ c j => .side (absorbT key kc kr Lc Lz (κ, c, j)).1 (absorbT key kc kr Lc Lz (κ, c, j)).2.1
      (absorbT key kc kr Lc Lz (κ, c, j)).2.2

theorem absorbW_inv (h₁ : key ≠ kc) (h₂ : key ≠ kr) (x : WPos) :
    absorbW key kc kr Lc Lz (absorbW key kc kr Lc Lz x) = x := by
  cases x with
  | content f x => rfl
  | side κ c j => simp only [absorbW, Prod.mk.eta, absorbT_inv h₁ h₂]

theorem absorbW_side_eq {κ c j κ' c' j' : ℕ} (e : absorbT key kc kr Lc Lz (κ, c, j) = (κ', c', j')) :
    absorbW key kc kr Lc Lz (.side κ c j) = .side κ' c' j' := by
  simp [absorbW, e]

end Map

/-! ## The readings -/

section Slots

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- An item that the absorption reads: a side of `kc`, or the readout leaf `kr`. -/
def AbsorbTouch (kc kr : ℕ) (it : RItem) : Prop := (it.key = kc ∧ it.side.isSome) ∨ (it.key = kr ∧ it.side = none)

/-- **The items of an entry are in groups for the absorption**: the entry is cut into segments, each either free of
the items it reads, or the near side of `kc`, the readout leaf `kr` and the far side of `kc`. -/
def AbsorbSegs (kc kr pc z : ℕ) (l : List RItem) : Prop :=
  ∃ segs : List (List RItem), l = segs.flatten ∧ ∀ g ∈ segs, (∀ it ∈ g, ¬ AbsorbTouch kc kr it) ∨
    g = [⟨kc, some false, pc⟩, ⟨kr, none, z⟩, ⟨kc, some true, pc⟩]

variable {r r' : Record} {key kc kr n m pc z P : ℕ}

theorem applyItems_absorb_free {g : List RItem} (hg : ∀ it ∈ g, ¬ AbsorbTouch kc kr it) :
    (NormStep.absorb key kc kr n m P).applyItems g = g := by
  simp only [NormStep.applyItems]
  induction g with
  | nil => rfl
  | cons it g ih =>
    have h := hg it List.mem_cons_self
    unfold AbsorbTouch at h
    have e₁ : ¬ (it.key = kc ∧ it.side = some false) := fun h' => h (.inl ⟨h'.1, by rw [h'.2]; rfl⟩)
    have e₂ : ¬ ((it.key = kc ∧ it.side = some true) ∨ (it.key = kr ∧ it.side = none)) := by
      rintro (h' | h')
      · exact h (.inl ⟨h'.1, by rw [h'.2]; rfl⟩)
      · exact h (.inr h')
    rw [List.filterMap_cons]
    simp only [e₁, e₂, if_false]
    rw [ih fun it' h' => hg it' (List.mem_cons_of_mem _ h')]

/-- **The letters of an entry after absorbing** are its letters renamed. -/
theorem slotsOf_absorb (hprog : r'.program = r.program) (hne₁ : key ≠ kc) (hne₂ : key ≠ kr)
    (hP : Record.itemLen Cat r P = Record.itemLen Cat r pc + Record.itemLen Cat r z + Record.itemLen Cat r pc)
    {l : List RItem} (hl : AbsorbSegs kc kr pc z l) (hkey : ∀ it ∈ l, it.key ≠ key) :
    slotsOf Cat r' ((NormStep.absorb key kc kr n m P).applyItems l) =
      (slotsOf Cat r l).map (absorbT key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z)) := by
  have hlen : ∀ q, Record.itemLen Cat r' q = Record.itemLen Cat r q := fun q => by
    unfold Record.itemLen; rw [hprog]
  have hs' : ∀ m : List RItem, slotsOf Cat r' m = slotsOf Cat r m := fun m => by
    unfold slotsOf; simp only [hlen]
  rw [hs']
  obtain ⟨segs, rfl, hsegs⟩ := hl
  have happ : (NormStep.absorb key kc kr n m P).applyItems segs.flatten =
      (segs.map (NormStep.absorb key kc kr n m P).applyItems).flatten := by
    simp only [NormStep.applyItems]; rw [List.filterMap_flatten]; rfl
  rw [happ, slotsOf_flatten, slotsOf_flatten, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro g hg
  rcases hsegs g hg with hfree | rfl
  · rw [applyItems_absorb_free hfree]
    symm
    have hid : ∀ t ∈ slotsOf Cat r g,
        absorbT key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) t = id t := by
      intro t ht
      unfold slotsOf at ht
      obtain ⟨it, hit, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp ht
      have hk : it.key ≠ key := hkey it (List.mem_flatten.mpr ⟨g, hg, hit⟩)
      have hf := hfree it hit
      unfold AbsorbTouch at hf
      apply absorbT_off
      · intro hc e
        apply hf; left; refine ⟨e, ?_⟩
        rcases hs : it.side with _ | _ | _ <;> simp_all [RItem.sideCode, readSide, nearSide, farSide]
      · intro hc e
        apply hf; right; refine ⟨e, ?_⟩
        rcases hs : it.side with _ | _ | _ <;> simp_all [RItem.sideCode, readSide, nearSide, farSide]
      · intro _; exact hk
    rw [List.map_congr_left hid, List.map_id]
  · have e : (NormStep.absorb key kc kr n m P).applyItems [⟨kc, some false, pc⟩, ⟨kr, none, z⟩, ⟨kc, some true, pc⟩] =
        [⟨key, none, P⟩] := by
      simp [NormStep.applyItems]
    rw [e]
    simp only [slotsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, hP, List.range_add, List.map_append,
      List.map_map, List.append_assoc]
    congr 1
    · apply List.map_congr_left; intro j hj
      simp only [Function.comp, RItem.sideCode, nearSide, readSide]
      rw [absorbT_kc0 hne₁ hne₂ (List.mem_range.mp hj)]
    congr 1
    · apply List.map_congr_left; intro j hj
      simp only [Function.comp, RItem.sideCode, readSide]
      rw [absorbT_kr hne₁ hne₂ (List.mem_range.mp hj)]
    · apply List.map_congr_left; intro j hj
      simp only [Function.comp, RItem.sideCode, farSide, readSide]
      rw [absorbT_kc1 hne₁ hne₂ (List.mem_range.mp hj)]

end Slots

end SymPlGH.Paper.Section14Record

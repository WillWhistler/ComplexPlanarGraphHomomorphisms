module

public import SymPlGH.Evaluation.Odd.Record.Routing

/-!
# Moving some letters of a word to its front

See Section 14.

For a word `B` and a selection `P` of its positions, `B` is the routing image of `W ++ rest`: the selected letters
in their order (`selWord`), then the others (`restWord`). `selRoute` sends a position of `B` to its position in
`W ++ rest`, `selInv` back; both are valid routings and mutually inverse (`routeValid_selRoute`,
`routeValid_selInv`, `selInv_selRoute`, `selRoute_selInv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace VerShared

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerShared R laws}
variable (B : List (Fin V.pieces)) (P : Fin B.length → Bool)

/-- The selected positions, in order. -/
abbrev selIdx : List (Fin B.length) := (List.finRange B.length).filter P

/-- The other positions, in order. -/
abbrev restIdx : List (Fin B.length) := (List.finRange B.length).filter (fun b => !P b)

/-- The selected letters. -/
abbrev selWord : List (Fin V.pieces) := (selIdx B P).map B.get

/-- The other letters. -/
abbrev restWord : List (Fin V.pieces) := (restIdx B P).map B.get

/-- The position in `selWord ++ restWord` of a position of `B`. -/
def selRoute (b : ℕ) : ℕ :=
  if h : b < B.length then
    (if P ⟨b, h⟩ then (selIdx B P).idxOf ⟨b, h⟩ else (selIdx B P).length + (restIdx B P).idxOf ⟨b, h⟩)
  else 0

/-- The position in `B` of a position of `selWord ++ restWord`. -/
def selInv (q : ℕ) : ℕ :=
  if h : q < (selIdx B P).length then ((selIdx B P)[q]).val
  else if h' : q - (selIdx B P).length < (restIdx B P).length then ((restIdx B P)[q - (selIdx B P).length]).val
  else 0

/-- The selected and remaining indices together have the length of the word. -/
theorem selIdx_length_add : (selIdx B P).length + (restIdx B P).length = B.length := by
  have h := List.length_eq_length_filter_add (l := List.finRange B.length) P
  rw [List.length_finRange] at h
  exact h.symm

/-- An index is selected exactly when the predicate holds. -/
theorem mem_selIdx (b : Fin B.length) : b ∈ selIdx B P ↔ P b = true := by
  simp [selIdx]

/-- An index is remaining exactly when the predicate fails. -/
theorem mem_restIdx (b : Fin B.length) : b ∈ restIdx B P ↔ P b = false := by
  simp [restIdx]

/-- The selected indices have no duplicates. -/
theorem selIdx_nodup : (selIdx B P).Nodup := (List.nodup_finRange _).filter _

/-- The remaining indices have no duplicates. -/
theorem restIdx_nodup : (restIdx B P).Nodup := (List.nodup_finRange _).filter _

/-- The selection route sends positions into the split word. -/
theorem selRoute_lt (b : ℕ) (hb : b < B.length) : selRoute B P b < (selWord B P ++ restWord B P).length := by
  simp only [List.length_append, List.length_map, selIdx_length_add]
  have := selIdx_length_add B P
  unfold selRoute
  rw [dite_eq_left hb]
  split_ifs with hP
  · have := List.idxOf_lt_length_iff.2 ((mem_selIdx B P ⟨b, hb⟩).2 hP)
    omega
  · have := List.idxOf_lt_length_iff.2 ((mem_restIdx B P ⟨b, hb⟩).2 (by simpa using hP))
    omega

/-- **The routing of `selWord ++ restWord` onto `B`.** -/
theorem routeValid_selRoute : RouteValid (selWord B P ++ restWord B P) B (selRoute B P) where
  len := by simp only [List.length_append, List.length_map, selIdx_length_add]
  lt p hp := selRoute_lt B P p hp
  inj p hp p' hp' h := by
    unfold selRoute at h
    rw [dite_eq_left hp, dite_eq_left hp'] at h
    have hs : ∀ {x : Fin B.length}, x ∈ selIdx B P → (selIdx B P).idxOf x < (selIdx B P).length :=
      fun hx => List.idxOf_lt_length_iff.2 hx
    split_ifs at h with h1 h2 h2
    · exact congrArg Fin.val ((List.idxOf_inj ((mem_selIdx B P _).2 h1)).1 h)
    · have := hs ((mem_selIdx B P _).2 h1); omega
    · have := hs ((mem_selIdx B P _).2 h2); omega
    · exact congrArg Fin.val ((List.idxOf_inj ((mem_restIdx B P _).2 (by simpa using h1))).1 (Nat.add_left_cancel h))
  letter p hp := by
    unfold selRoute
    rw [dite_eq_left hp]
    split_ifs with hP
    · have hm := (mem_selIdx B P ⟨p, hp⟩).2 hP
      have hl := List.idxOf_lt_length_iff.2 hm
      rw [List.getElem?_append_left (by simpa using hl), List.getElem?_map, List.getElem?_idxOf hm]
      simp
    · have hm := (mem_restIdx B P ⟨p, hp⟩).2 (by simpa using hP)
      rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
        List.getElem?_map, List.getElem?_idxOf hm]
      simp

/-- The inverse selection undoes the selection route. -/
theorem selInv_selRoute (p : ℕ) (hp : p < B.length) : selInv B P (selRoute B P p) = p := by
  unfold selRoute
  rw [dite_eq_left hp]
  split_ifs with hP
  · have hm := (mem_selIdx B P ⟨p, hp⟩).2 hP
    have hl := List.idxOf_lt_length_iff.2 hm
    unfold selInv
    rw [dite_eq_left hl, List.getElem_idxOf]
  · have hm := (mem_restIdx B P ⟨p, hp⟩).2 (by simpa using hP)
    have hl := List.idxOf_lt_length_iff.2 hm
    unfold selInv
    rw [dite_eq_right (by omega), Nat.add_sub_cancel_left, dite_eq_left hl]
    simp only [List.getElem_idxOf]

/-- The inverse selection sends positions of the split word into the word. -/
theorem selInv_lt (q : ℕ) (hq : q < (selWord B P ++ restWord B P).length) : selInv B P q < B.length := by
  unfold selInv
  split_ifs with h1 h2
  · exact Fin.isLt _
  · exact Fin.isLt _
  · simp only [List.length_append, List.length_map] at hq
    omega

/-- The selection route undoes the inverse selection. -/
theorem selRoute_selInv (q : ℕ) (hq : q < (selWord B P ++ restWord B P).length) : selRoute B P (selInv B P q) = q := by
  simp only [List.length_append, List.length_map] at hq
  unfold selInv
  split_ifs with h1 h2
  · have hm : (selIdx B P)[q] ∈ selIdx B P := List.getElem_mem h1
    unfold selRoute
    rw [dite_eq_left (Fin.isLt _), ite_eq_left ((mem_selIdx B P _).1 hm)]
    exact (selIdx_nodup B P).idxOf_getElem q h1
  · have hm : (restIdx B P)[q - (selIdx B P).length] ∈ restIdx B P := List.getElem_mem h2
    unfold selRoute
    rw [dite_eq_left (Fin.isLt _), ite_eq_right (by simp [(mem_restIdx B P _).1 hm]),
      (restIdx_nodup B P).idxOf_getElem _ h2]
    omega
  · omega

/-- **The routing of `B` onto `selWord ++ restWord`**, inverse of `selRoute`. -/
theorem routeValid_selInv : RouteValid B (selWord B P ++ restWord B P) (selInv B P) where
  len := by simp only [List.length_append, List.length_map, selIdx_length_add]
  lt q hq := selInv_lt B P q hq
  inj q hq q' hq' h := by rw [← selRoute_selInv B P q hq, ← selRoute_selInv B P q' hq', h]
  letter q hq := by
    have h := (routeValid_selRoute B P).letter _ (selInv_lt B P q hq)
    rw [selRoute_selInv B P q hq] at h
    exact h.symm

end VerShared

end SymPlGH.Evaluation.Odd.Record

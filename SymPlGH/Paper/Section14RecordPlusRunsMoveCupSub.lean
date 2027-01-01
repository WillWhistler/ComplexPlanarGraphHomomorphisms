module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveTransfer
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceStrands

/-!
# The runs of a subdivision by cups and a crossing (Lemma 14.8, Lemma 14.39(d))

The subdivision of the contraction moves the items of an interval of the reading of a face `fW` to the face `fa` of
`ra`, places the cups of their strings in the content of `fa`, and joins the old places to the cups by a new crossing
`K₀`: its far side is read where the moved items were, its near side after the moved items (`Record.CupSub`). The
letters of the content of `fa` trace to its old letters or to the first letters of the cups (`tr`, `CF`). Taking every
letter of the cups and of the new crossing to the old letter of the target of `fW` where its moved letter was read
(`cupBack`), and every other letter to itself, the joins of either diagram go into runs of the other
(`Record.CupSub.join'`, `Record.CupSub.join`), and every letter lies on the run of its image (`Record.CupSub.bf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## Inserting and replacing in a list -/

/-- The list `l` with `B` inserted at the place `A`. -/
def insL {α : Type} (A : ℕ) (B l : List α) : List α := l.take A ++ B ++ l.drop A

/-- The list `l` with the entries from the place `u` on replaced by `B`. -/
def replL {α : Type} (u : ℕ) (B l : List α) : List α := l.take u ++ B ++ l.drop (u + B.length)

theorem insL_getElem? {α : Type} {A : ℕ} {B l : List α} (hA : A ≤ l.length) (j : ℕ) :
    (insL A B l)[j]? = if j < A then l[j]? else if j < A + B.length then B[j - A]? else l[j - B.length]? := by
  unfold insL
  have ht : (l.take A).length = A := by simp; omega
  split_ifs with h1 h2
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt h1]
  · rw [List.append_assoc, List.getElem?_append_right (by omega), ht,
      List.getElem?_append_left (by omega)]
  · rw [List.append_assoc, List.getElem?_append_right (by omega), ht,
      List.getElem?_append_right (by omega), List.getElem?_drop]
    congr 1; omega

theorem length_insL {α : Type} {A : ℕ} {B l : List α} (hA : A ≤ l.length) :
    (insL A B l).length = l.length + B.length := by
  unfold insL; simp; omega

theorem replL_getElem? {α : Type} {u : ℕ} {B l : List α} (hu : u + B.length ≤ l.length) (j : ℕ) :
    (replL u B l)[j]? = if j < u then l[j]? else if j < u + B.length then B[j - u]? else l[j]? := by
  unfold replL
  have ht : (l.take u).length = u := by simp; omega
  split_ifs with h1 h2
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt h1]
  · rw [List.append_assoc, List.getElem?_append_right (by omega), ht,
      List.getElem?_append_left (by omega)]
  · rw [List.append_assoc, List.getElem?_append_right (by omega), ht,
      List.getElem?_append_right (by omega), List.getElem?_drop]
    congr 1; omega

theorem length_replL {α : Type} {u : ℕ} {B l : List α} (hu : u + B.length ≤ l.length) :
    (replL u B l).length = l.length := by
  unfold replL; simp; omega

/-- The letters of the far side of `K₀`, of `L` letters. -/
def farSlots (K₀ L : ℕ) : List (ℕ × ℕ × ℕ) := (List.range L).map fun k => (K₀, 1, k)

/-- The letters of the near side of `K₀`, of `L` letters. -/
def nearSlots (K₀ L : ℕ) : List (ℕ × ℕ × ℕ) := (List.range L).map fun k => (K₀, 0, k)

theorem farSlots_getElem? (K₀ L k : ℕ) : (farSlots K₀ L)[k]? = if k < L then some (K₀, 1, k) else none := by
  unfold farSlots; split_ifs with h <;> simp [h]

theorem nearSlots_getElem? (K₀ L k : ℕ) : (nearSlots K₀ L)[k]? = if k < L then some (K₀, 0, k) else none := by
  unfold nearSlots; split_ifs with h <;> simp [h]

@[simp] theorem length_farSlots (K₀ L : ℕ) : (farSlots K₀ L).length = L := by simp [farSlots]
@[simp] theorem length_nearSlots (K₀ L : ℕ) : (nearSlots K₀ L).length = L := by simp [nearSlots]

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- The expansion with markers of the content of the face `f`. -/
abbrev Record.tagF (r : Record) (f : ℕ) : CExpr P.R.signature := Record.nodeTagged Cat K r (Record.faceContent r f)

/-- The letters of the target of the content of the face `f`. -/
def Record.tgtF (r : Record) (f : ℕ) : List (ℕ × ℕ) :=
  (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0).map Prod.fst

/-- **A subdivision by cups and a crossing**, from `r` to `r'` (see the head of the file): the moved letters are
those of the reading of `fW` from `u` on, `L` of them; the far side of the crossing `K₀` by `Y` takes their place, and
they are read with the near side after them at the place `A` of the reading of `fa`; the letters of the content of
`fa` trace by `tr` to old letters or to the first letters `CF` of the cups, and its target is the old one with the
first letters of the cups and the same letters reversed at `A`. -/
structure Record.CupSub (r r' : Record) (fa fW u L K₀ Y A : ℕ) (tr : ℕ × ℕ → (ℕ × ℕ) ⊕ (ℕ × ℕ))
    (CF : List (ℕ × ℕ)) : Prop where
  len : r'.faces.length = r.faces.length
  hfa : fa < r.faces.length
  hfW : fW < r.faces.length
  letterO : ∀ f < r.faces.length, f ≠ fa → ∀ y, RunLetter (Cat.plusProgram r'.program) (Record.tagF Cat K r' f) y ↔
    RunLetter (Cat.plusProgram r.program) (Record.tagF Cat K r f) y
  joinsO : ∀ f < r.faces.length, f ≠ fa → ∀ a b φ,
    RunJoins (Cat.plusProgram r'.program) (Record.tagF Cat K r' f) 0 a b φ ↔
      RunJoins (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0 a b φ
  tgtO : ∀ f < r.faces.length, f ≠ fa → runTgt (Cat.plusProgram r'.program) (Record.tagF Cat K r' f) 0 =
    runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0
  letterA : ∀ y, RunLetter (Cat.plusProgram r'.program) (Record.tagF Cat K r' fa) y →
    (∃ z, tr y = .inl z ∧ RunLetter (Cat.plusProgram r.program) (Record.tagF Cat K r fa) z) ∨ (∃ q, tr y = .inr q ∧ q ∈ CF)
  joinsA : ∀ a b φ, RunJoins (Cat.plusProgram r'.program) (Record.tagF Cat K r' fa) 0 a b φ → tr a = tr b ∨
    (RunJoins (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0 a b φ ∧ tr a = .inl a ∧ tr b = .inl b)
  linkA : ∀ y, RunLinked (Cat.plusProgram r'.program) (Record.tagF Cat K r' fa) y (Sum.elim id id (tr y))
  oldJoinA : ∀ a b φ, RunJoins (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0 a b φ →
    RunJoins (Cat.plusProgram r'.program) (Record.tagF Cat K r' fa) 0 a b φ
  tgtA : (runTgt (Cat.plusProgram r'.program) (Record.tagF Cat K r' fa) 0).map (fun vb => tr vb.1) =
    insL A (CF.map .inr ++ CF.reverse.map .inr)
      ((runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0).map fun vb => .inl vb.1)
  cfLen : CF.length = L
  cfNodup : CF.Nodup
  slotsO : ∀ f < r.faces.length, f ≠ fa → f ≠ fW → Record.readingSlots Cat r' f = Record.readingSlots Cat r f
  slotsW : fW ≠ fa → Record.readingSlots Cat r' fW = replL u (farSlots K₀ L) (Record.readingSlots Cat r fW)
  slotsA : Record.readingSlots Cat r' fa = insL A (((Record.readingSlots Cat r fW).drop u).take L ++ nearSlots K₀ L)
    (if fa = fW then replL u (farSlots K₀ L) (Record.readingSlots Cat r fa) else Record.readingSlots Cat r fa)
  uL : u + L ≤ (Record.readingSlots Cat r fW).length
  tgtLen : ∀ f < r.faces.length,
    (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0).length = (Record.readingSlots Cat r f).length
  hA : A ≤ (Record.readingSlots Cat r fa).length
  apart : fa = fW → A ≤ u ∨ u + L ≤ A
  cross : ∀ κ p, (κ, p) ∈ Record.crossingItems r' ↔ (κ, p) ∈ Record.crossingItems r ∨
    (κ = K₀ ∧ p = Y ∧ (K₀, Y) ∈ Record.crossingItems r')
  memY : 0 < L → (K₀, Y) ∈ Record.crossingItems r'
  freshC : ∀ p, (K₀, p) ∉ Record.crossingItems r
  reads : ∀ κ p d, (κ, p, d) ∈ Record.readoutItems r' ↔ (κ, p, d) ∈ Record.readoutItems r
  freshR : ∀ p d, (K₀, p, d) ∉ Record.readoutItems r
  lenY : (K₀, Y) ∈ Record.crossingItems r' → Record.itemLen Cat r' Y = L
  itemLenC : ∀ κ p, (κ, p) ∈ Record.crossingItems r → Record.itemLen Cat r' p = Record.itemLen Cat r p
  itemLenR : ∀ κ p d, (κ, p, d) ∈ Record.readoutItems r → Record.itemLen Cat r' p = Record.itemLen Cat r p ∧
    ∀ d' o, Record.readoutPairs Cat r' p d' o = Record.readoutPairs Cat r p d' o
  freshS : ∀ f < r.faces.length, ∀ t ∈ Record.readingSlots Cat r f, t.1 ≠ K₀
  markersEq : ∃ g : ℕ × ℕ × (ℕ × Bool) → ℕ × ℕ × (ℕ × Bool), (∀ e, (g e).1 = e.1 ∧ (g e).2.1 = e.2.1) ∧
    ∀ f < r.faces.length, markers (Record.tagF Cat K r' f) = (markers (Record.tagF Cat K r f)).map g
  markerTr : ∀ e ∈ markers (Record.tagF Cat K r fa), tr (e.1, 0) = .inl (e.1, 0)
  legsEq : ∀ f < r.faces.length, ∀ e ∈ markers (Record.tagF Cat K r f),
    Record.runStarts Cat K r' (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
      Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 ∧
    Record.markerAux Cat K r' e = Record.markerAux Cat K r e
  wordR : ∀ κ p d, (κ, p, d) ∈ Record.readoutItems r → r'.program.word p = r.program.word p

/-- The image of a traced letter of the content of `fa`. -/
def cupBackT (fa fW u : ℕ) (CF TW : List (ℕ × ℕ)) : (ℕ × ℕ) ⊕ (ℕ × ℕ) → WPos
  | .inl z => .content fa z
  | .inr q => if q ∈ CF then .content fW (TW.getD (u + CF.idxOf q) (0, 0)) else .content fa q

/-- **The images of the letters of a subdivision by cups**: a letter of the content of `fa` goes to the old letter it
traces to, or, for a first letter of the cup `m`, to the old letter of the target of `fW` at the moved letter `m`;
the letter `k` of the far side of `K₀` to the old letter at the moved letter `k`, of its near side to the old letter at
the moved letter `L - 1 - k`; every other letter to itself. -/
def cupBack (fa fW u L K₀ : ℕ) (tr : ℕ × ℕ → (ℕ × ℕ) ⊕ (ℕ × ℕ)) (CF TW : List (ℕ × ℕ)) : WPos → WPos
  | .content f y => if f = fa then cupBackT fa fW u CF TW (tr y) else .content f y
  | .side κ c k =>
      if κ = K₀ ∧ c = 1 ∧ k < L then .content fW (TW.getD (u + k) (0, 0))
      else if κ = K₀ ∧ c = 0 ∧ k < L then .content fW (TW.getD (u + (L - 1 - k)) (0, 0))
      else .side κ c k

section Maps

variable {Cat K} {r r' : Record} {fa fW u L K₀ Y A : ℕ} {tr : ℕ × ℕ → (ℕ × ℕ) ⊕ (ℕ × ℕ)} {CF : List (ℕ × ℕ)}
  (H : Record.CupSub Cat K r r' fa fW u L K₀ Y A tr CF)
include H

theorem Record.CupSub.back_old_side {κ c k : ℕ} (hκ : κ ≠ K₀) :
    cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) (.side κ c k) = .side κ c k := by
  simp [cupBack, hκ]

theorem Record.CupSub.back_far {m : ℕ} (hm : m < L) :
    cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) (.side K₀ 1 m) =
      .content fW ((Record.tgtF Cat K r fW).getD (u + m) (0, 0)) := by
  simp [cupBack, hm]

theorem Record.CupSub.back_near {k : ℕ} (hk : k < L) :
    cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) (.side K₀ 0 k) =
      .content fW ((Record.tgtF Cat K r fW).getD (u + (L - 1 - k)) (0, 0)) := by
  simp [cupBack, hk]

/-- **An old join of a letter of a target and a letter of the reading at its place.** -/
theorem Record.CupSub.oldJoin {f : ℕ} (hf : f < r.faces.length) {j : ℕ} {t : ℕ × ℕ × ℕ}
    (ht : (Record.readingSlots Cat r f)[j]? = some t) :
    ∃ x, (Record.tgtF Cat K r f)[j]? = some x ∧ Record.WJoin Cat K r (.content f x) (.side t.1 t.2.1 t.2.2) := by
  have hj : j < (Record.readingSlots Cat r f).length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at ht; cases ht
  have hj' : j < (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0).length := by rw [H.tgtLen f hf]; exact hj
  set vb := (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0)[j]'hj'
  refine ⟨vb.1, by simp [Record.tgtF, List.getElem?_eq_getElem hj', vb], hf, j, vb.2, ?_, ht⟩
  rw [List.getElem?_eq_getElem hj']

/-- The old letter of the target of `fW` at the moved letter `m` is joined to the moved letter. -/
theorem Record.CupSub.movedJoin {m : ℕ} (hm : m < L) :
    ∃ t, ((Record.readingSlots Cat r fW).drop u).take L = ((Record.readingSlots Cat r fW).drop u).take L ∧
      (((Record.readingSlots Cat r fW).drop u).take L)[m]? = some t ∧
      Record.WJoin Cat K r (.content fW ((Record.tgtF Cat K r fW).getD (u + m) (0, 0))) (.side t.1 t.2.1 t.2.2) := by
  have hl := H.uL
  have hj : u + m < (Record.readingSlots Cat r fW).length := by omega
  set t := (Record.readingSlots Cat r fW)[u + m]'hj
  have ht : (Record.readingSlots Cat r fW)[u + m]? = some t := List.getElem?_eq_getElem hj
  obtain ⟨x, hx, hJ⟩ := H.oldJoin H.hfW ht
  refine ⟨t, rfl, ?_, ?_⟩
  · rw [List.getElem?_take_of_lt hm, List.getElem?_drop, ht]
  · rw [List.getD_eq_getElem?_getD, hx]; exact hJ

theorem Record.CupSub.lenTgtF {f : ℕ} (hf : f < r.faces.length) :
    (Record.tgtF Cat K r f).length = (Record.readingSlots Cat r f).length := by
  unfold Record.tgtF; rw [List.length_map]; exact H.tgtLen f hf

theorem Record.CupSub.back_fa (y : ℕ × ℕ) :
    cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) (.content fa y) =
      cupBackT fa fW u CF (Record.tgtF Cat K r fW) (tr y) := by
  simp [cupBack]

theorem Record.CupSub.back_other {f : ℕ} (hf : f ≠ fa) (y : ℕ × ℕ) :
    cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) (.content f y) = .content f y := by
  simp [cupBack, hf]

/-- The letter at an old place of the reading of `fa`, before the cups, is linked to the old letter of the target
there. -/
theorem Record.CupSub.base_link {i : ℕ} {t : ℕ × ℕ × ℕ}
    (ht : (if fa = fW then replL u (farSlots K₀ L) (Record.readingSlots Cat r fa) else Record.readingSlots Cat r fa)[i]? =
      some t) {z : ℕ × ℕ} (hz : (Record.tgtF Cat K r fa)[i]? = some z) :
    Record.WLinked Cat K r (.content fa z)
      (cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) (.side t.1 t.2.1 t.2.2)) := by
  have hold : ∀ {t' : ℕ × ℕ × ℕ}, (Record.readingSlots Cat r fa)[i]? = some t' →
      Record.WLinked Cat K r (.content fa z)
        (cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) (.side t'.1 t'.2.1 t'.2.2)) := by
    intro t' ht'
    have hk : t'.1 ≠ K₀ := H.freshS fa H.hfa t' (List.mem_of_getElem? ht')
    rw [H.back_old_side hk]
    obtain ⟨x, hx, hJ⟩ := H.oldJoin H.hfa ht'
    rw [hx] at hz; cases hz
    exact Relation.EqvGen.rel _ _ hJ
  split_ifs at ht with hW
  · subst hW
    have hl := H.uL
    rw [replL_getElem? (by simpa using hl)] at ht
    split_ifs at ht with h1 h2
    · exact hold ht
    · rw [length_farSlots] at h2
      rw [farSlots_getElem?, if_pos (by omega)] at ht
      cases ht
      rw [H.back_far (m := i - u) (by omega)]
      have : u + (i - u) = i := by omega
      rw [this, List.getD_eq_getElem?_getD, hz]
      exact Relation.EqvGen.refl _
    · exact hold ht
  · exact hold ht


theorem Record.CupSub.tgt_inl {f : ℕ} {i : ℕ} {z : ℕ × ℕ}
    (hi : ((runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0).map
      fun vb => (Sum.inl vb.1 : (ℕ × ℕ) ⊕ (ℕ × ℕ)))[i]? = some (Sum.inl z)) :
    (Record.tgtF Cat K r f)[i]? = some z := by
  rw [List.getElem?_map] at hi
  unfold Record.tgtF; rw [List.getElem?_map]
  cases h : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0)[i]? with
  | none => rw [h] at hi; cases hi
  | some vb => rw [h] at hi; simp at hi; simp [hi]

/-- **A join of a letter of the target of the content of `fa` with a letter of its reading**, after the cups, goes into
a run of the old diagram. -/
theorem Record.CupSub.join'_fa {j : ℕ} {x : ℕ × ℕ} {bb : Bool} {κ c k : ℕ}
    (hx : (runTgt (Cat.plusProgram r'.program) (Record.tagF Cat K r' fa) 0)[j]? = some (x, bb))
    (hs : (Record.readingSlots Cat r' fa)[j]? = some (κ, c, k)) :
    Record.WLinked Cat K r (cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) (.content fa x))
      (cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) (.side κ c k)) := by
  rw [H.back_fa]
  have htr : (insL A (CF.map Sum.inr ++ CF.reverse.map Sum.inr)
      ((runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0).map fun vb => Sum.inl vb.1))[j]? =
      some (tr x) := by
    rw [← H.tgtA, List.getElem?_map, hx]; rfl
  have hlen₀ : ((runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0).map
      fun vb => (Sum.inl vb.1 : (ℕ × ℕ) ⊕ (ℕ × ℕ))).length = (Record.readingSlots Cat r fa).length := by
    rw [List.length_map]; exact H.tgtLen fa H.hfa
  have hA := H.hA
  have hbase : (if fa = fW then replL u (farSlots K₀ L) (Record.readingSlots Cat r fa)
      else Record.readingSlots Cat r fa).length = (Record.readingSlots Cat r fa).length := by
    split_ifs with h
    · subst h; exact length_replL (by simpa using H.uL)
    · rfl
  have hcf := H.cfLen
  have hmin : min L ((Record.readingSlots Cat r fW).length - u) = L := by have := H.uL; omega
  rw [H.slotsA, insL_getElem? (by rw [hbase]; exact hA)] at hs
  rw [insL_getElem? (by rw [hlen₀]; exact hA)] at htr
  simp only [List.length_append, List.length_map, List.length_reverse, List.length_take, List.length_drop,
    length_nearSlots, hcf, hmin] at hs htr
  by_cases h1 : j < A
  · rw [if_pos h1] at hs htr
    cases hti : ((runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0)[j]?) with
    | none => rw [List.getElem?_map, hti] at htr; cases htr
    | some vb =>
      have hz := H.tgt_inl (i := j) (z := vb.1) (by rw [List.getElem?_map, hti]; rfl)
      rw [List.getElem?_map, hti] at htr
      simp only [Option.map_some, Option.some.injEq] at htr
      rw [← htr]
      exact H.base_link hs hz
  rw [if_neg h1] at hs htr
  by_cases h2 : j < A + (L + L)
  · rw [if_pos h2] at hs htr
    by_cases h3 : j - A < L
    · rw [List.getElem?_append_left (by simpa [hmin] using h3)] at hs
      rw [List.getElem?_append_left (by simpa [hcf] using h3), List.getElem?_map,
        List.getElem?_eq_getElem (by omega)] at htr
      simp only [Option.map_some, Option.some.injEq] at htr
      rw [← htr]
      simp only [cupBackT, List.getElem_mem, if_true, H.cfNodup.idxOf_getElem]
      obtain ⟨t, -, ht, hJ⟩ := H.movedJoin h3
      rw [hs] at ht; cases ht
      rw [H.back_old_side (H.freshS fW H.hfW _ (List.mem_of_mem_drop (List.mem_of_mem_take
        (List.mem_of_getElem? hs))))]
      exact Relation.EqvGen.rel _ _ hJ
    · rw [List.getElem?_append_right (by simp [hmin]; omega)] at hs
      simp only [List.length_take, List.length_drop, hmin, nearSlots_getElem?] at hs
      rw [if_pos (by omega)] at hs
      cases hs
      rw [List.getElem?_append_right (by simp [hcf]; omega), List.getElem?_map, List.length_map,
        hcf, List.getElem?_reverse (by rw [hcf]; omega), List.getElem?_eq_getElem (by rw [hcf]; omega)] at htr
      simp only [Option.map_some, Option.some.injEq] at htr
      rw [← htr, H.back_near (k := j - A - L) (by omega)]
      simp only [cupBackT, List.getElem_mem, if_true, H.cfNodup.idxOf_getElem, hcf]
      exact Relation.EqvGen.refl _
  · rw [if_neg h2] at hs htr
    cases hti : ((runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0)[j - (L + L)]?) with
    | none => rw [List.getElem?_map, hti] at htr; cases htr
    | some vb =>
      have hz := H.tgt_inl (i := j - (L + L)) (z := vb.1) (by rw [List.getElem?_map, hti]; rfl)
      rw [List.getElem?_map, hti] at htr
      simp only [Option.map_some, Option.some.injEq] at htr
      rw [← htr]
      exact H.base_link hs hz


/-- **A join of the new diagram goes into a run of the old one.** -/
theorem Record.CupSub.join' (a b : WPos) (hab : Record.WJoin Cat K r' a b) :
    Record.WLinked Cat K r (cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) a)
      (cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) b) := by
  cases a with
  | content f x =>
    cases b with
    | content g y =>
      obtain ⟨rfl, hf, φ, hj⟩ := hab
      have hf' : f < r.faces.length := by rw [← H.len]; exact hf
      by_cases hfa : f = fa
      · subst hfa
        rw [H.back_fa, H.back_fa]
        rcases H.joinsA x y φ hj with he | ⟨hj', hx, hy⟩
        · rw [he]; exact Relation.EqvGen.refl _
        · rw [hx, hy]
          exact Relation.EqvGen.rel _ _ ⟨rfl, hf', φ, hj'⟩
      · rw [H.back_other hfa, H.back_other hfa]
        exact Relation.EqvGen.rel _ _ ⟨rfl, hf', φ, (H.joinsO f hf' hfa x y φ).mp hj⟩
    | side κ c k =>
      obtain ⟨hf, j, bb, hx, hs⟩ := hab
      have hf' : f < r.faces.length := by rw [← H.len]; exact hf
      by_cases hfa : f = fa
      · subst hfa; exact H.join'_fa hx hs
      · rw [H.back_other hfa]
        rw [H.tgtO f hf' hfa] at hx
        by_cases hW : f = fW
        · subst hW
          rw [H.slotsW hfa, replL_getElem? (by simpa using H.uL)] at hs
          by_cases h1 : j < u
          · rw [if_pos h1] at hs
            rw [H.back_old_side (H.freshS f hf' _ (List.mem_of_getElem? hs))]
            exact Relation.EqvGen.rel _ _ ⟨hf', j, bb, hx, hs⟩
          rw [if_neg h1] at hs
          by_cases h2 : j < u + (farSlots K₀ L).length
          · rw [if_pos h2, farSlots_getElem?] at hs
            rw [length_farSlots] at h2
            rw [if_pos (by omega)] at hs
            cases hs
            rw [H.back_far (m := j - u) (by omega)]
            have : u + (j - u) = j := by omega
            rw [this, List.getD_eq_getElem?_getD]
            unfold Record.tgtF; rw [List.getElem?_map, hx]
            exact Relation.EqvGen.refl _
          · rw [if_neg h2] at hs
            rw [H.back_old_side (H.freshS f hf' _ (List.mem_of_getElem? hs))]
            exact Relation.EqvGen.rel _ _ ⟨hf', j, bb, hx, hs⟩
        · rw [H.slotsO f hf' hfa hW] at hs
          rw [H.back_old_side (H.freshS f hf' _ (List.mem_of_getElem? hs))]
          exact Relation.EqvGen.rel _ _ ⟨hf', j, bb, hx, hs⟩
  | side κ c k =>
    cases b with
    | content g y => exact absurd hab id
    | side κ' c' k' =>
      obtain ⟨rfl, ⟨p, hp, rfl, rfl, hk, rfl⟩ | ⟨p, d, hp, rfl, rfl, hpr⟩⟩ := hab
      · rcases (H.cross κ p).mp hp with hp₀ | ⟨rfl, rfl, hL0⟩
        · have hκ : κ ≠ K₀ := fun e => H.freshC p (e ▸ hp₀)
          rw [H.back_old_side hκ, H.back_old_side hκ, H.itemLenC κ p hp₀]
          rw [H.itemLenC κ p hp₀] at hk
          exact Relation.EqvGen.rel _ _ ⟨rfl, Or.inl ⟨p, hp₀, rfl, rfl, hk, rfl⟩⟩
        · rw [H.lenY hL0] at hk ⊢
          rw [H.back_near (k := k) hk, H.back_far (m := L - 1 - k) (by omega)]
          exact Relation.EqvGen.refl _
      · have hp₀ := (H.reads κ p d).mp hp
        have hκ : κ ≠ K₀ := fun e => H.freshR p d (e ▸ hp₀)
        rw [H.back_old_side hκ, H.back_old_side hκ]
        rw [(H.itemLenR κ p d hp₀).2] at hpr
        exact Relation.EqvGen.rel _ _ ⟨rfl, Or.inr ⟨p, d, hp₀, rfl, rfl, hpr⟩⟩


/-! ## The new runs through the cups and the crossing -/

theorem Record.CupSub.lift {f : ℕ} (hf : f < r'.faces.length) {a b : ℕ × ℕ}
    (h : RunLinked (Cat.plusProgram r'.program) (Record.tagF Cat K r' f) a b) :
    Record.WLinked Cat K r' (.content f a) (.content f b) := by
  induction h with
  | rel x y hxy => obtain ⟨φ, hφ⟩ := hxy; exact Relation.EqvGen.rel _ _ ⟨rfl, hf, φ, hφ⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem Record.CupSub.hfa' : fa < r'.faces.length := by rw [H.len]; exact H.hfa
theorem Record.CupSub.hfW' : fW < r'.faces.length := by rw [H.len]; exact H.hfW

/-- The letter of the new target of `fa` at a place, with its trace. -/
theorem Record.CupSub.tgtAt {j : ℕ} {v : (ℕ × ℕ) ⊕ (ℕ × ℕ)}
    (hj : (insL A (CF.map Sum.inr ++ CF.reverse.map Sum.inr)
      ((runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0).map fun vb => Sum.inl vb.1))[j]? = some v) :
    ∃ y bb, (runTgt (Cat.plusProgram r'.program) (Record.tagF Cat K r' fa) 0)[j]? = some (y, bb) ∧ tr y = v := by
  rw [← H.tgtA, List.getElem?_map] at hj
  cases h : (runTgt (Cat.plusProgram r'.program) (Record.tagF Cat K r' fa) 0)[j]? with
  | none => rw [h] at hj; cases hj
  | some vb => rw [h] at hj; exact ⟨vb.1, vb.2, rfl, Option.some.inj hj⟩

theorem Record.CupSub.lens :
    ((runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0).map
      fun vb => (Sum.inl vb.1 : (ℕ × ℕ) ⊕ (ℕ × ℕ))).length = (Record.readingSlots Cat r fa).length ∧
    (if fa = fW then replL u (farSlots K₀ L) (Record.readingSlots Cat r fa)
      else Record.readingSlots Cat r fa).length = (Record.readingSlots Cat r fa).length ∧
    min L ((Record.readingSlots Cat r fW).length - u) = L := by
  refine ⟨by rw [List.length_map]; exact H.tgtLen fa H.hfa, ?_, by have := H.uL; omega⟩
  split_ifs with h
  · subst h; exact length_replL (by simpa using H.uL)
  · rfl

/-- **The first letter of the cup `m` lies on the run of the moved letter `m`.** -/
theorem Record.CupSub.cup_moved {m : ℕ} (hm : m < L) :
    ∃ t, (((Record.readingSlots Cat r fW).drop u).take L)[m]? = some t ∧
      Record.WLinked Cat K r' (.content fa (CF[m]'(by rw [H.cfLen]; exact hm))) (.side t.1 t.2.1 t.2.2) := by
  obtain ⟨hl₀, hlb, hmin⟩ := H.lens
  have hcf := H.cfLen
  have hA := H.hA
  have hj : (insL A (CF.map Sum.inr ++ CF.reverse.map Sum.inr)
      ((runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0).map fun vb => Sum.inl vb.1))[A + m]? =
      some (Sum.inr (CF[m]'(by rw [hcf]; exact hm))) := by
    rw [insL_getElem? (by rw [hl₀]; exact hA)]
    simp only [List.length_append, List.length_map, List.length_reverse, hcf]
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp [hcf]; omega), List.getElem?_map,
      List.getElem?_eq_getElem (by rw [hcf]; exact hm)]; rfl
  obtain ⟨y, bb, hy, hty⟩ := H.tgtAt hj
  have hl := H.uL
  have hjm : u + m < (Record.readingSlots Cat r fW).length := by omega
  set t := (Record.readingSlots Cat r fW)[u + m]'hjm
  have ht : (((Record.readingSlots Cat r fW).drop u).take L)[m]? = some t := by
    rw [List.getElem?_take_of_lt hm, List.getElem?_drop, List.getElem?_eq_getElem hjm]
  refine ⟨t, ht, ?_⟩
  have hs : (Record.readingSlots Cat r' fa)[A + m]? = some t := by
    rw [H.slotsA, insL_getElem? (by rw [hlb]; exact hA)]
    simp only [List.length_append, List.length_take, List.length_drop, hmin, length_nearSlots]
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp [hmin]; omega), ht]
  have hJ : Record.WJoin Cat K r' (.content fa y) (.side t.1 t.2.1 t.2.2) := ⟨H.hfa', A + m, bb, hy, hs⟩
  have hL := H.lift H.hfa' (H.linkA y)
  rw [hty] at hL
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hL) (Relation.EqvGen.rel _ _ hJ)

/-- **The first letter of the cup `m` lies on the run of the letter `L - 1 - m` of the near side of `K₀`.** -/
theorem Record.CupSub.cup_near {m : ℕ} (hm : m < L) :
    Record.WLinked Cat K r' (.content fa (CF[m]'(by rw [H.cfLen]; exact hm))) (.side K₀ 0 (L - 1 - m)) := by
  obtain ⟨hl₀, hlb, hmin⟩ := H.lens
  have hcf := H.cfLen
  have hA := H.hA
  have hj : (insL A (CF.map Sum.inr ++ CF.reverse.map Sum.inr)
      ((runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0).map fun vb => Sum.inl vb.1))[A + L + (L - 1 - m)]? =
      some (Sum.inr (CF[m]'(by rw [hcf]; exact hm))) := by
    rw [insL_getElem? (by rw [hl₀]; exact hA)]
    simp only [List.length_append, List.length_map, List.length_reverse, hcf]
    rw [if_neg (by omega), if_pos (by omega)]
    have e1 : A + L + (L - 1 - m) - A = (CF.map (Sum.inr : ℕ × ℕ → (ℕ × ℕ) ⊕ (ℕ × ℕ))).length + (L - 1 - m) := by
      simp [hcf]; omega
    rw [e1, List.getElem?_append_right (by simp), Nat.add_sub_cancel_left, List.getElem?_map,
      List.getElem?_reverse (by rw [hcf]; omega)]
    have e2 : CF.length - 1 - (L - 1 - m) = m := by rw [hcf]; omega
    rw [e2, List.getElem?_eq_getElem (by rw [hcf]; exact hm)]; rfl
  obtain ⟨y, bb, hy, hty⟩ := H.tgtAt hj
  have hs : (Record.readingSlots Cat r' fa)[A + L + (L - 1 - m)]? = some (K₀, 0, L - 1 - m) := by
    rw [H.slotsA, insL_getElem? (by rw [hlb]; exact hA)]
    simp only [List.length_append, List.length_take, List.length_drop, hmin, length_nearSlots]
    rw [if_neg (by omega), if_pos (by omega)]
    have e1 : A + L + (L - 1 - m) - A = (((Record.readingSlots Cat r fW).drop u).take L).length + (L - 1 - m) := by
      simp [hmin]; omega
    rw [e1, List.getElem?_append_right (by simp), Nat.add_sub_cancel_left, nearSlots_getElem?, if_pos (by omega)]
  have hJ : Record.WJoin Cat K r' (.content fa y) (.side K₀ 0 (L - 1 - m)) := ⟨H.hfa', _, bb, hy, hs⟩
  have hL := H.lift H.hfa' (H.linkA y)
  rw [hty] at hL
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hL) (Relation.EqvGen.rel _ _ hJ)

/-- **The two sides of `K₀`.** -/
theorem Record.CupSub.near_far {k : ℕ} (hk : k < L) :
    Record.WLinked Cat K r' (.side K₀ 0 k) (.side K₀ 1 (L - 1 - k)) := by
  have hL0 : 0 < L := by omega
  refine Relation.EqvGen.rel _ _ ⟨rfl, Or.inl ⟨Y, (H.cross K₀ Y).mpr (Or.inr ⟨rfl, rfl, H.memY hL0⟩), rfl, rfl, ?_, ?_⟩⟩
  · rw [H.lenY (H.memY hL0)]; exact hk
  · rw [H.lenY (H.memY hL0)]

/-- **The letter `m` of the far side of `K₀` lies on the run of the old letter of the target of `fW` at the moved
letter `m`.** -/
theorem Record.CupSub.far_old {m : ℕ} (hm : m < L) :
    Record.WLinked Cat K r' (.side K₀ 1 m) (.content fW ((Record.tgtF Cat K r fW).getD (u + m) (0, 0))) := by
  have hl := H.uL
  have hjm : u + m < (Record.readingSlots Cat r fW).length := by omega
  have hjt : u + m < (Record.tgtF Cat K r fW).length := by rw [H.lenTgtF H.hfW]; exact hjm
  have hx : (Record.tgtF Cat K r fW)[u + m]? = some ((Record.tgtF Cat K r fW).getD (u + m) (0, 0)) := by
    rw [List.getD_eq_getElem _ _ hjt, List.getElem?_eq_getElem hjt]
  have hrepl : (replL u (farSlots K₀ L) (Record.readingSlots Cat r fW))[u + m]? = some (K₀, 1, m) := by
    rw [replL_getElem? (by simpa using hl), if_neg (by omega), if_pos (by simp; omega), Nat.add_sub_cancel_left,
      farSlots_getElem?, if_pos hm]
  by_cases hW : fW = fa
  · -- the far side is read in the face of the cups
    obtain ⟨hl₀, hlb, hmin⟩ := H.lens
    have hA := H.hA
    have hap := H.apart hW.symm
    have hcf := H.cfLen
    have hrepl' : (replL u (farSlots K₀ L) (Record.readingSlots Cat r fa))[u + m]? = some (K₀, 1, m) := by
      rw [← hW]; exact hrepl
    have hxa : ((runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0).map
        fun vb => (Sum.inl vb.1 : (ℕ × ℕ) ⊕ (ℕ × ℕ)))[u + m]? =
        some (Sum.inl ((Record.tgtF Cat K r fW).getD (u + m) (0, 0))) := by
      have hx' := hx
      rw [hW] at hx' ⊢
      unfold Record.tgtF at hx' ⊢
      rw [List.getElem?_map] at hx' ⊢
      cases h : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0)[u + m]? with
      | none => rw [h] at hx'; cases hx'
      | some vb => rw [h] at hx'; simp at hx'; simp [hx']
    have key : ∃ j' : ℕ, (Record.readingSlots Cat r' fa)[j']? = some (K₀, 1, m) ∧
        (insL A (CF.map Sum.inr ++ CF.reverse.map Sum.inr)
          ((runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0).map fun vb => Sum.inl vb.1))[j']? =
        some (Sum.inl ((Record.tgtF Cat K r fW).getD (u + m) (0, 0))) := by
      rw [H.slotsA]
      rw [if_pos hW.symm] at *
      by_cases hlt : u + m < A
      · refine ⟨u + m, ?_, ?_⟩
        · rw [insL_getElem? (by rw [hlb]; exact hA), if_pos hlt]; exact hrepl'
        · rw [insL_getElem? (by rw [hl₀]; exact hA), if_pos hlt]; exact hxa
      · refine ⟨u + m + (L + L), ?_, ?_⟩
        · rw [insL_getElem? (by rw [hlb]; exact hA)]
          simp only [List.length_append, List.length_take, List.length_drop, hmin, length_nearSlots]
          rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]; exact hrepl'
        · rw [insL_getElem? (by rw [hl₀]; exact hA)]
          simp only [List.length_append, List.length_map, List.length_reverse, hcf]
          rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]; exact hxa
    obtain ⟨j', hs, hj⟩ := key
    obtain ⟨y, bb, hy, hty⟩ := H.tgtAt hj
    have hJ : Record.WJoin Cat K r' (.content fa y) (.side K₀ 1 m) := ⟨H.hfa', j', bb, hy, hs⟩
    have hL := H.lift H.hfa' (H.linkA y)
    rw [hty] at hL
    simp only [Sum.elim_inl, id] at hL
    have e : (WPos.content fW ((Record.tgtF Cat K r fW).getD (u + m) (0, 0))) =
        WPos.content fa ((Record.tgtF Cat K r fW).getD (u + m) (0, 0)) := by rw [hW]
    rw [e]
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hJ)) hL
  · have hs : (Record.readingSlots Cat r' fW)[u + m]? = some (K₀, 1, m) := by rw [H.slotsW hW]; exact hrepl
    have h₁ : u + m < (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fW) 0).length := by
      unfold Record.tgtF at hjt; simpa using hjt
    have hvb : ((runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fW) 0)[u + m]'h₁).1 =
        (Record.tgtF Cat K r fW).getD (u + m) (0, 0) := by
      unfold Record.tgtF; rw [List.getD_eq_getElem _ _ (by simpa using h₁), List.getElem_map]
    have hx' : (runTgt (Cat.plusProgram r'.program) (Record.tagF Cat K r' fW) 0)[u + m]? =
        some ((Record.tgtF Cat K r fW).getD (u + m) (0, 0),
          ((runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fW) 0)[u + m]'h₁).2) := by
      rw [H.tgtO fW H.hfW hW, List.getElem?_eq_getElem h₁, ← hvb]
    exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨H.hfW', u + m, _, hx', hs⟩)


/-- **The far side `m` of `K₀` lies on the run of the moved letter `m`.** -/
theorem Record.CupSub.far_moved {m : ℕ} (hm : m < L) :
    ∃ t, (((Record.readingSlots Cat r fW).drop u).take L)[m]? = some t ∧
      Record.WLinked Cat K r' (.side K₀ 1 m) (.side t.1 t.2.1 t.2.2) := by
  obtain ⟨t, ht, hl⟩ := H.cup_moved hm
  refine ⟨t, ht, ?_⟩
  have h1 := H.near_far (k := L - 1 - m) (by omega)
  have e : L - 1 - (L - 1 - m) = m := by omega
  rw [e] at h1
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h1)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (H.cup_near hm)) hl)

/-- **The moved letter `m` lies on the run of the old letter of the target of `fW` at its place.** -/
theorem Record.CupSub.old_moved {m : ℕ} (hm : m < L) :
    ∃ t, (((Record.readingSlots Cat r fW).drop u).take L)[m]? = some t ∧
      Record.WLinked Cat K r' (.content fW ((Record.tgtF Cat K r fW).getD (u + m) (0, 0))) (.side t.1 t.2.1 t.2.2) := by
  obtain ⟨t, ht, hl⟩ := H.far_moved hm
  exact ⟨t, ht, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (H.far_old hm)) hl⟩

theorem Record.CupSub.moved_slot {m : ℕ} (hm : m < L) {t : ℕ × ℕ × ℕ}
    (ht : (Record.readingSlots Cat r fW)[u + m]? = some t) :
    (((Record.readingSlots Cat r fW).drop u).take L)[m]? = some t := by
  rw [List.getElem?_take_of_lt hm, List.getElem?_drop, ht]

/-- **A join of the old diagram goes into a run of the new one.** -/
theorem Record.CupSub.join (a b : WPos) (hab : Record.WJoin Cat K r a b) : Record.WLinked Cat K r' a b := by
  cases a with
  | content f x =>
    cases b with
    | content g y =>
      obtain ⟨rfl, hf, φ, hj⟩ := hab
      by_cases hfa : f = fa
      · subst hfa; exact Relation.EqvGen.rel _ _ ⟨rfl, H.hfa', φ, H.oldJoinA x y φ hj⟩
      · exact Relation.EqvGen.rel _ _ ⟨rfl, by rw [H.len]; exact hf, φ, (H.joinsO f hf hfa x y φ).mpr hj⟩
    | side κ c k =>
      obtain ⟨hf, i, bb, hx, hs⟩ := hab
      have hf' : f < r'.faces.length := by rw [H.len]; exact hf
      have hl := H.uL
      -- the moved places of `fW`
      have hmov : f = fW → u ≤ i → i < u + L → Record.WLinked Cat K r' (.content f x) (.side κ c k) := by
        intro hW h1 h2
        subst hW
        obtain ⟨t, ht, hlk⟩ := H.old_moved (m := i - u) (by omega)
        have e : u + (i - u) = i := by omega
        rw [e] at hlk
        rw [H.moved_slot (m := i - u) (by omega) (by rw [e]; exact hs)] at ht
        cases ht
        have hx' : (Record.tgtF Cat K r f).getD i (0, 0) = x := by
          unfold Record.tgtF; rw [List.getD_eq_getElem?_getD, List.getElem?_map, hx]; rfl
        rw [hx'] at hlk
        exact hlk
      by_cases hfa : f = fa
      · subst hfa
        obtain ⟨hl₀, hlb, hmin⟩ := H.lens
        have hA := H.hA
        have hcf := H.cfLen
        by_cases hmv : f = fW ∧ u ≤ i ∧ i < u + L
        · exact hmov hmv.1 hmv.2.1 hmv.2.2
        have hbase : (if f = fW then replL u (farSlots K₀ L) (Record.readingSlots Cat r f)
            else Record.readingSlots Cat r f)[i]? = some (κ, c, k) := by
          split_ifs with hW
          · subst hW
            rw [replL_getElem? (by simpa using hl)]
            split_ifs with h1 h2
            · exact hs
            · exfalso; rw [length_farSlots] at h2; exact hmv ⟨rfl, by omega, h2⟩
            · exact hs
          · exact hs
        have hxa : ((runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0).map
            fun vb => (Sum.inl vb.1 : (ℕ × ℕ) ⊕ (ℕ × ℕ)))[i]? = some (Sum.inl x) := by
          rw [List.getElem?_map, hx]; rfl
        have key : ∃ j' : ℕ, (Record.readingSlots Cat r' f)[j']? = some (κ, c, k) ∧
            (insL A (CF.map Sum.inr ++ CF.reverse.map Sum.inr)
              ((runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0).map fun vb => Sum.inl vb.1))[j']? =
            some (Sum.inl x) := by
          rw [H.slotsA]
          by_cases hlt : i < A
          · refine ⟨i, ?_, ?_⟩
            · rw [insL_getElem? (by rw [hlb]; exact hA), if_pos hlt]; exact hbase
            · rw [insL_getElem? (by rw [hl₀]; exact hA), if_pos hlt]; exact hxa
          · refine ⟨i + (L + L), ?_, ?_⟩
            · rw [insL_getElem? (by rw [hlb]; exact hA)]
              simp only [List.length_append, List.length_take, List.length_drop, hmin, length_nearSlots]
              rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]; exact hbase
            · rw [insL_getElem? (by rw [hl₀]; exact hA)]
              simp only [List.length_append, List.length_map, List.length_reverse, hcf]
              rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]; exact hxa
        obtain ⟨j', hs', hj⟩ := key
        obtain ⟨y, bb', hy, hty⟩ := H.tgtAt hj
        have hL := H.lift H.hfa' (H.linkA y)
        rw [hty] at hL
        simp only [Sum.elim_inl, id] at hL
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hL)
          (Relation.EqvGen.rel _ _ ⟨hf', j', bb', hy, hs'⟩)
      · have hx' : (runTgt (Cat.plusProgram r'.program) (Record.tagF Cat K r' f) 0)[i]? = some (x, bb) := by
          rw [H.tgtO f hf hfa]; exact hx
        by_cases hW : f = fW
        · subst hW
          by_cases hmv : u ≤ i ∧ i < u + L
          · exact hmov rfl hmv.1 hmv.2
          have hs' : (Record.readingSlots Cat r' f)[i]? = some (κ, c, k) := by
            rw [H.slotsW hfa, replL_getElem? (by simpa using hl)]
            split_ifs with h1 h2
            · exact hs
            · exfalso; rw [length_farSlots] at h2; exact hmv ⟨by omega, h2⟩
            · exact hs
          exact Relation.EqvGen.rel _ _ ⟨hf', i, bb, hx', hs'⟩
        · exact Relation.EqvGen.rel _ _ ⟨hf', i, bb, hx', by rw [H.slotsO f hf hfa hW]; exact hs⟩
  | side κ c k =>
    cases b with
    | content g y => exact absurd hab id
    | side κ' c' k' =>
      obtain ⟨rfl, ⟨p, hp, rfl, rfl, hk, rfl⟩ | ⟨p, d, hp, rfl, rfl, hpr⟩⟩ := hab
      · have hp' := (H.cross κ p).mpr (Or.inl hp)
        refine Relation.EqvGen.rel _ _ ⟨rfl, Or.inl ⟨p, hp', rfl, rfl, ?_, ?_⟩⟩
        · rw [H.itemLenC κ p hp]; exact hk
        · rw [H.itemLenC κ p hp]
      · refine Relation.EqvGen.rel _ _ ⟨rfl, Or.inr ⟨p, d, (H.reads κ p d).mpr hp, rfl, rfl, ?_⟩⟩
        rw [(H.itemLenR κ p d hp).2]; exact hpr

/-- **Every letter lies on the run of its image.** -/
theorem Record.CupSub.bf (x : WPos) :
    Record.WLinked Cat K r' x (cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) x) := by
  cases x with
  | content f y =>
    by_cases hfa : f = fa
    · subst hfa
      rw [H.back_fa]
      have hL := H.lift H.hfa' (H.linkA y)
      cases hty : tr y with
      | inl z => rw [hty] at hL; exact hL
      | inr q =>
        rw [hty] at hL
        simp only [Sum.elim_inr, id] at hL
        simp only [cupBackT]
        split_ifs with hq
        · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hq
          rw [H.cfNodup.idxOf_getElem]
          have hm' : m < L := by rw [← H.cfLen]; exact hm
          have h1 := H.near_far (k := L - 1 - m) (by omega)
          have e : L - 1 - (L - 1 - m) = m := by omega
          rw [e] at h1
          exact Relation.EqvGen.trans _ _ _ hL (Relation.EqvGen.trans _ _ _ (H.cup_near hm')
            (Relation.EqvGen.trans _ _ _ h1 (H.far_old hm')))
        · exact hL
    · rw [H.back_other hfa]; exact Relation.EqvGen.refl _
  | side κ c k =>
    by_cases h1 : κ = K₀ ∧ c = 1 ∧ k < L
    · obtain ⟨rfl, rfl, hk⟩ := h1
      rw [H.back_far hk]; exact H.far_old hk
    · by_cases h2 : κ = K₀ ∧ c = 0 ∧ k < L
      · obtain ⟨rfl, rfl, hk⟩ := h2
        rw [H.back_near hk]
        exact Relation.EqvGen.trans _ _ _ (H.near_far hk) (H.far_old (by omega))
      · have e : cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) (.side κ c k) = .side κ c k := by
          simp only [cupBack, if_neg h1, if_neg h2]
        rw [e]; exact Relation.EqvGen.refl _

/-- **The runs of the new diagram are those of the old one, through the images.** -/
theorem Record.CupSub.linked (x x' : WPos) :
    Record.WLinked Cat K r' x x' ↔ Record.WLinked Cat K r (cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) x)
      (cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) x') :=
  wLinked_iff_of_maps Cat K _ id H.join' (fun a b h => H.join a b h) H.bf x x'


/-! ## The ends -/

theorem Record.CupSub.mem_markers {f : ℕ} (hf : f < r.faces.length) (e' : ℕ × ℕ × (ℕ × Bool)) :
    e' ∈ markers (Record.tagF Cat K r' f) ↔ ∃ e ∈ markers (Record.tagF Cat K r f), e' = H.markersEq.choose e := by
  obtain ⟨-, hm⟩ := H.markersEq.choose_spec
  rw [hm f hf, List.mem_map]
  exact ⟨fun ⟨e, he, h⟩ => ⟨e, he, h.symm⟩, fun ⟨e, he, h⟩ => ⟨e, he, h.symm⟩⟩

theorem Record.CupSub.g_fst (e : ℕ × ℕ × (ℕ × Bool)) : (H.markersEq.choose e).1 = e.1 :=
  (H.markersEq.choose_spec.1 e).1

theorem Record.CupSub.g_code (e : ℕ × ℕ × (ℕ × Bool)) : (H.markersEq.choose e).2.1 = e.2.1 :=
  (H.markersEq.choose_spec.1 e).2

theorem Record.CupSub.readoutPairs_eq {κ p d : ℕ} (hp : (κ, p, d) ∈ Record.readoutItems r) :
    Record.readoutPairs Cat r' p d 0 = Record.readoutPairs Cat r p d 0 := (H.itemLenR κ p d hp).2 d 0

/-- **The ends of the two diagrams are the same.** -/
theorem Record.CupSub.wend_iff (a : WPos) : Record.WEnd Cat K r' a ↔ Record.WEnd Cat K r a := by
  cases a with
  | content f x =>
    simp only [Record.WEnd]
    rw [H.len]
    constructor
    · rintro ⟨hf, e', he', rfl⟩
      obtain ⟨e, he, rfl⟩ := (H.mem_markers hf e').mp he'
      exact ⟨hf, e, he, by rw [H.g_fst]⟩
    · rintro ⟨hf, e, he, rfl⟩
      exact ⟨hf, _, (H.mem_markers hf _).mpr ⟨e, he, rfl⟩, by rw [H.g_fst]⟩
  | side κ c k =>
    simp only [Record.WEnd]
    constructor
    · rintro ⟨p, d, hp, rfl, hk, hpr⟩
      have hp₀ := (H.reads κ p d).mp hp
      rw [(H.itemLenR κ p d hp₀).1] at hk
      exact ⟨p, d, hp₀, rfl, hk, by rw [← H.readoutPairs_eq hp₀]; exact hpr⟩
    · rintro ⟨p, d, hp, rfl, hk, hpr⟩
      refine ⟨p, d, (H.reads κ p d).mpr hp, rfl, by rw [(H.itemLenR κ p d hp).1]; exact hk, ?_⟩
      rw [H.readoutPairs_eq hp]; exact hpr

/-- **An end is its own image.** -/
theorem Record.CupSub.back_end {a : WPos} (ha : Record.WEnd Cat K r a) :
    cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) a = a := by
  cases a with
  | content f x =>
    obtain ⟨hf, e, he, rfl⟩ := ha
    by_cases hfa : f = fa
    · subst hfa; rw [H.back_fa, H.markerTr e he]; rfl
    · exact H.back_other hfa _
  | side κ c k =>
    obtain ⟨p, d, hp, rfl, -, -⟩ := ha
    exact H.back_old_side (fun e => H.freshR p d (e ▸ hp))

theorem Record.CupSub.markerAux_g {f : ℕ} (hf : f < r.faces.length) {e : ℕ × ℕ × (ℕ × Bool)}
    (he : e ∈ markers (Record.tagF Cat K r f)) :
    Record.markerAux Cat K r' (H.markersEq.choose e) = Record.markerAux Cat K r e := by
  have : Record.markerAux Cat K r' (H.markersEq.choose e) = Record.markerAux Cat K r' e := by
    unfold Record.markerAux; rw [H.g_code]
  rw [this, (H.legsEq f hf e he).2]

theorem Record.CupSub.runStarts_g {f : ℕ} (hf : f < r.faces.length) {e : ℕ × ℕ × (ℕ × Bool)}
    (he : e ∈ markers (Record.tagF Cat K r f)) :
    Record.runStarts Cat K r' (legOfCode (H.markersEq.choose e).2.1).1 (legOfCode (H.markersEq.choose e).2.1).2.1
      (legOfCode (H.markersEq.choose e).2.1).2.2 =
    Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 := by
  rw [H.g_code]; exact (H.legsEq f hf e he).1

theorem Record.CupSub.sideAux_iff (κ k : ℕ) : Record.WSideAux Cat r' κ k ↔ Record.WSideAux Cat r κ k := by
  constructor
  · rintro ⟨p, d, hp, hk, hpr, a, ha, hc⟩
    have hp₀ := (H.reads κ p d).mp hp
    refine ⟨p, d, hp₀, by rw [← (H.itemLenR κ p d hp₀).1]; exact hk, by rw [← H.readoutPairs_eq hp₀]; exact hpr,
      a, by rw [← H.wordR κ p d hp₀]; exact ha, hc⟩
  · rintro ⟨p, d, hp, hk, hpr, a, ha, hc⟩
    refine ⟨p, d, (H.reads κ p d).mpr hp, by rw [(H.itemLenR κ p d hp).1]; exact hk,
      by rw [H.readoutPairs_eq hp]; exact hpr, a, by rw [H.wordR κ p d hp]; exact ha, hc⟩

theorem Record.CupSub.sideStart_iff (κ k : ℕ) : Record.WSideStart Cat r' κ k ↔ Record.WSideStart Cat r κ k := by
  constructor
  · rintro ⟨p, d, hp, hk, hpr, a, ha, hc⟩
    have hp₀ := (H.reads κ p d).mp hp
    refine ⟨p, d, hp₀, by rw [← (H.itemLenR κ p d hp₀).1]; exact hk, by rw [← H.readoutPairs_eq hp₀]; exact hpr,
      a, by rw [← H.wordR κ p d hp₀]; exact ha, hc⟩
  · rintro ⟨p, d, hp, hk, hpr, a, ha, hc⟩
    refine ⟨p, d, (H.reads κ p d).mpr hp, by rw [(H.itemLenR κ p d hp).1]; exact hk,
      by rw [H.readoutPairs_eq hp]; exact hpr, a, by rw [H.wordR κ p d hp]; exact ha, hc⟩

theorem Record.CupSub.aux_iff (a : WPos) : Record.AuxAt Cat K r' a ↔ Record.AuxAt Cat K r a := by
  unfold Record.AuxAt Record.WAuxEnd
  constructor
  · rintro (⟨f, y, rfl, hf, e', he', rfl, hx⟩ | ⟨κ, k, rfl, h⟩)
    · have hf' : f < r.faces.length := by rw [← H.len]; exact hf
      obtain ⟨e, he, rfl⟩ := (H.mem_markers hf' e').mp he'
      refine Or.inl ⟨f, _, rfl, hf', e, he, by rw [H.g_fst], ?_⟩
      rw [← H.markerAux_g hf' he]; exact hx
    · exact Or.inr ⟨κ, k, rfl, (H.sideAux_iff κ k).mp h⟩
  · rintro (⟨f, y, rfl, hf, e, he, rfl, hx⟩ | ⟨κ, k, rfl, h⟩)
    · refine Or.inl ⟨f, _, rfl, by rw [H.len]; exact hf, _, (H.mem_markers hf _).mpr ⟨e, he, rfl⟩,
        by rw [H.g_fst], ?_⟩
      rw [H.markerAux_g hf he]; exact hx
    · exact Or.inr ⟨κ, k, rfl, (H.sideAux_iff κ k).mpr h⟩

theorem Record.CupSub.start_iff (a : WPos) : Record.StartAt Cat K r' a ↔ Record.StartAt Cat K r a := by
  unfold Record.StartAt Record.WStart
  constructor
  · rintro (⟨f, y, rfl, hf, e', he', rfl, hx⟩ | ⟨κ, k, rfl, h⟩)
    · have hf' : f < r.faces.length := by rw [← H.len]; exact hf
      obtain ⟨e, he, rfl⟩ := (H.mem_markers hf' e').mp he'
      refine Or.inl ⟨f, _, rfl, hf', e, he, by rw [H.g_fst], ?_⟩
      rw [← H.runStarts_g hf' he]; exact hx
    · exact Or.inr ⟨κ, k, rfl, (H.sideStart_iff κ k).mp h⟩
  · rintro (⟨f, y, rfl, hf, e, he, rfl, hx⟩ | ⟨κ, k, rfl, h⟩)
    · refine Or.inl ⟨f, _, rfl, by rw [H.len]; exact hf, _, (H.mem_markers hf _).mpr ⟨e, he, rfl⟩,
        by rw [H.g_fst], ?_⟩
      rw [H.runStarts_g hf he]; exact hx
    · exact Or.inr ⟨κ, k, rfl, (H.sideStart_iff κ k).mpr h⟩

/-- **The codes of the markers of the new diagram are distinct**, as those of the old one. -/
theorem Record.CupSub.codes (hr : PlusRunInvW Cat K r) : ∀ f f' e e',
    e ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f)) →
    e' ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f')) → f < r'.faces.length →
    f' < r'.faces.length → e.2.1 = e'.2.1 → f = f' ∧ e = e' := by
  intro f f' e e' he he' hf hf' hc
  rw [H.len] at hf hf'
  obtain ⟨e₀, he₀, rfl⟩ := (H.mem_markers hf e).mp he
  obtain ⟨e₀', he₀', rfl⟩ := (H.mem_markers hf' e').mp he'
  rw [H.g_code, H.g_code] at hc
  obtain ⟨rfl, rfl⟩ := hr.codes f f' e₀ e₀' he₀ he₀' hf hf' hc
  exact ⟨rfl, rfl⟩

/-- **The letters of the new diagram go to letters of the old one.** -/
theorem Record.CupSub.letter (x : WPos) (hx : Record.WLetter Cat K r' x) :
    Record.WLetter Cat K r (cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) x) := by
  have hTW : ∀ m, m < L → Record.WLetter Cat K r (.content fW ((Record.tgtF Cat K r fW).getD (u + m) (0, 0))) := by
    intro m hm
    have hl := H.uL
    have hj : u + m < (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fW) 0).length := by
      rw [H.tgtLen fW H.hfW]; omega
    refine ⟨H.hfW, ?_⟩
    have e : (Record.tgtF Cat K r fW).getD (u + m) (0, 0) =
        ((runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fW) 0)[u + m]'hj).1 := by
      unfold Record.tgtF; rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
    rw [e]
    exact runTgt_letter (ws := Cat.plusProgram r.program) _ 0 _ (List.getElem_mem hj)
  cases x with
  | content f y =>
    obtain ⟨hf, hy⟩ := hx
    have hf' : f < r.faces.length := by rw [← H.len]; exact hf
    by_cases hfa : f = fa
    · subst hfa
      rw [H.back_fa]
      rcases H.letterA y hy with ⟨z, hz, hz'⟩ | ⟨q, hq, hq'⟩
      · rw [hz]; exact ⟨hf', hz'⟩
      · rw [hq]
        simp only [cupBackT, hq', if_true]
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hq'
        rw [H.cfNodup.idxOf_getElem]
        exact hTW m (by rw [← H.cfLen]; exact hm)
    · rw [H.back_other hfa]; exact ⟨hf', (H.letterO f hf' hfa y).mp hy⟩
  | side κ c k =>
    rcases hx with ⟨p, hp, hc, hk⟩ | ⟨p, d, hp, rfl, hk⟩
    · rcases (H.cross κ p).mp hp with hp₀ | ⟨rfl, rfl, hL0⟩
      · have hκ : κ ≠ K₀ := fun e => H.freshC p (e ▸ hp₀)
        rw [H.back_old_side hκ]
        exact Or.inl ⟨p, hp₀, hc, by rw [← H.itemLenC κ p hp₀]; exact hk⟩
      · rw [H.lenY hL0] at hk
        rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
        · rw [H.back_near hk]; exact hTW _ (by omega)
        · rw [H.back_far hk]; exact hTW _ hk
    · have hp₀ := (H.reads κ p d).mp hp
      have hκ : κ ≠ K₀ := fun e => H.freshR p d (e ▸ hp₀)
      rw [H.back_old_side hκ]
      exact Or.inr ⟨p, d, hp₀, rfl, by rw [← (H.itemLenR κ p d hp₀).1]; exact hk⟩


/-! ## The runs of the subdivision -/

/-- **A subdivision by cups and a crossing transfers the runs** (with no new runs), given the occurrence clauses. -/
theorem Record.CupSub.runTransfer (hr : PlusRunInvW Cat K r) {Old : ℕ → Prop}
    (chains : Record.WRibbonsChain Cat K r')
    (oldLeaf : ∀ q, (∃ c o, r'.program.getD q .empty = .letter c o) → Old q)
    (oldLt : ∀ q, Old q → q < r'.program.length → q < r.program.length)
    (oldNode : ∀ q, Old q → r'.program.getD q .empty = r.program.getD q .empty)
    (shared : ∀ q, Old q → (Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q))
    (leafOcc : ∀ q, Old q → ∀ p x, Record.WOcc Cat K r' q p x →
      ∃ y, Record.WOcc Cat K r q p y ∧
        Record.WLinked Cat K r y (cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) x)) :
    Record.RunTransfer Cat K r r' (cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW)) id (fun _ => False) Old where
  newClosed := fun _ _ _ h => h.elim
  newArcs := fun _ _ h => h.elim
  newStarts := fun _ _ h => h.elim
  letter := fun x hx _ => H.letter x hx
  linkBack := fun x y h => (H.linked x y).mp h
  linkEnd := fun x a _ _ _ _ h => (H.linked x a).mpr h
  wend := fun a ha => ⟨(H.wend_iff a).mpr ha, id⟩
  wend' := fun a ha _ => by rw [H.back_end ((H.wend_iff a).mp ha)]; exact (H.wend_iff a).mp ha
  fbEnd := fun a ha => H.back_end ha
  bfEnd := fun a ha _ => H.back_end ((H.wend_iff a).mp ha)
  aux := fun a ha _ => by rw [H.back_end ((H.wend_iff a).mp ha)]; exact H.aux_iff a
  start := fun a ha _ => by rw [H.back_end ((H.wend_iff a).mp ha)]; exact H.start_iff a
  codes := H.codes hr
  chains := chains
  oldLeaf := oldLeaf
  oldLt := oldLt
  oldNode := oldNode
  shared := shared
  leafOcc := leafOcc
  newOcc := fun _ _ _ _ _ h => h

/-- **A subdivision by cups and a crossing keeps the runs of the diagram**, given the occurrence clauses. -/
theorem Record.CupSub.plusRunInvW (hr : PlusRunInvW Cat K r) {Old : ℕ → Prop}
    (chains : Record.WRibbonsChain Cat K r')
    (oldLeaf : ∀ q, (∃ c o, r'.program.getD q .empty = .letter c o) → Old q)
    (oldLt : ∀ q, Old q → q < r'.program.length → q < r.program.length)
    (oldNode : ∀ q, Old q → r'.program.getD q .empty = r.program.getD q .empty)
    (shared : ∀ q, Old q → (Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q))
    (leafOcc : ∀ q, Old q → ∀ p x, Record.WOcc Cat K r' q p x →
      ∃ y, Record.WOcc Cat K r q p y ∧
        Record.WLinked Cat K r y (cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) x)) :
    PlusRunInvW Cat K r' :=
  plusRunInvW_of_runTransfer (H.runTransfer hr chains oldLeaf oldLt oldNode shared leafOcc) hr

end Maps

end SymPlGH.Paper.Section14Record

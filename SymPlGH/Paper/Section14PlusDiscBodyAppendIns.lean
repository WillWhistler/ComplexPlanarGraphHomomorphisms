module

public import SymPlGH.Paper.Section14PlusDiscNodeChildBend
public import SymPlGH.Paper.Section14PlusDiscNodeChildExact

/-!
# Cups placed in a construction (C1) followed by another (Section 14.10, Lemma 14.47)

A cup placed in the front of the discs and legs of a construction `Ba` followed by those of `Bb` goes into `Ba` or into
`Bb` (`Body.GoesLeft`, following `Body.insertCup`): into `Ba` the construction is `Ba` with the cup followed by `Bb`,
the paths into `Bb` moving past the new items of `Ba`; into `Bb` it is `Ba` followed by `Bb` with the cup, the paths into
`Ba` staying. The paths into `Ba` are those that do not pass all its items (`Body.NoPre`). So after cups placed later the
construction is the two constructions with their own histories (`BodyInsE.append`), the places of the front of the
first kept by its history, those of the second following the front of the first.
-/

@[expose] public section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Paper.Section14Record

variable {W A : Type} (K : Kinds W A)

/-- **The cup placed at `n` in the front of `Ba` followed by `Bb` goes into `Ba`**, following `Body.insertCup`. -/
def Body.GoesLeft : Body W A → Body W A → ℕ → Prop
  | .nil, _, _ => False
  | .disc d r, Bb, n => n ≤ (d.front K).length ∨ (¬ n ≤ (d.front K).length ∧ Body.GoesLeft r Bb (n - (d.front K).length))
  | .leg w r, Bb, n => (n < w.length ∨ (n = w.length ∧ (r.append Bb).headLeg)) ∨
      (¬ (n < w.length ∨ (n = w.length ∧ (r.append Bb).headLeg)) ∧ Body.GoesLeft r Bb (n - w.length))

variable {K}

/-- **A path that does not pass all the items of a construction.** -/
def Body.NoPre (b : Body W A) (P : List Step) : Prop := ¬ (tensRs b.items.length <+: P)

theorem tensRs_succ' (k : ℕ) : tensRs (k + 1) = Step.tens_r :: tensRs k := rfl

theorem noPre_disc_cons {d : Disc W A} {r : Body W A} {P : List Step} :
    (Body.disc d r).NoPre (Step.tens_r :: P) ↔ r.NoPre P := by
  simp [Body.NoPre, Body.items, tensRs_succ', List.cons_prefix_cons]

theorem noPre_leg_cons {w : List W} {r : Body W A} {P : List Step} :
    (Body.leg w r).NoPre (Step.tens_r :: P) ↔ r.NoPre P := by
  simp [Body.NoPre, Body.items, tensRs_succ', List.cons_prefix_cons]

theorem noPre_of_head {b : Body W A} (hb : b ≠ .nil) {s : Step} (hs : s ≠ Step.tens_r) (P : List Step) :
    b.NoPre (s :: P) := by
  intro h
  cases b with
  | nil => exact hb rfl
  | disc d r => simp [Body.items, tensRs_succ', List.cons_prefix_cons] at h; exact hs h.1.symm
  | leg w r => simp [Body.items, tensRs_succ', List.cons_prefix_cons] at h; exact hs h.1.symm

theorem noPre_nil_path {b : Body W A} (hb : b ≠ .nil) : b.NoPre [] := by
  intro h
  cases b with
  | nil => exact hb rfl
  | disc d r => simp [Body.items, tensRs_succ'] at h
  | leg w r => simp [Body.items, tensRs_succ'] at h

theorem tensRs_add' : ∀ m n : ℕ, tensRs (m + n) = tensRs m ++ tensRs n
  | 0, n => by simp [tensRs]
  | m + 1, n => by rw [show m + 1 + n = (m + n) + 1 by omega, tensRs_succ', tensRs_succ', tensRs_add' m n]; rfl

theorem tensRs_prefix_tensRs {j k : ℕ} (h : j ≤ k) : tensRs j <+: tensRs k := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [tensRs_add']; exact List.prefix_append _ _

/-- A path that does not pass the items of a construction passes no longer run of items. -/
theorem Body.NoPre.mono {b b' : Body W A} {P : List Step} (h : b.NoPre P)
    (hl : b.items.length ≤ b'.items.length) : b'.NoPre P :=
  fun h' => h ((tensRs_prefix_tensRs hl).trans h')

/-- A path into an item before the end passes no run of items past it. -/
theorem noPre_of_item {b : Body W A} {j : ℕ} {R : List Step} (hj : j < b.items.length) (Q : List Step) :
    b.NoPre (tensRs j ++ Step.tens_l :: R ++ Q) := by
  intro h
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt hj
  rw [hc, show j + c + 1 = j + (c + 1) by omega, tensRs_add', tensRs_succ', List.append_assoc,
    List.prefix_append_right_inj] at h
  simp [List.cons_prefix_cons] at h

theorem Body.insertCup_ne_nil (b : Body W A) (n : ℕ) (X : List W) : b.insertCup K n X ≠ .nil := by
  cases b with
  | nil => simp [Body.insertCup]
  | disc d r => simp only [Body.insertCup]; split_ifs <;> simp
  | leg w r => simp only [Body.insertCup]; split_ifs <;> simp

theorem Body.items_append : ∀ (a b : Body W A), (a.append b).items = a.items ++ b.items
  | .nil, _ => rfl
  | .disc _ r, b => by simp [Body.append, Body.items, Body.items_append r b]
  | .leg _ r, b => by simp [Body.append, Body.items, Body.items_append r b]

/-! ## A cup going into the first construction -/

/-- The condition at a string of legs of a cup going into the first construction, at the last item. -/
theorem goesLeft_leg_nil {w : List W} {Bb : Body W A} {n : ℕ} (h : (Body.leg w .nil).GoesLeft K Bb n) :
    (n < w.length ∨ (n = w.length ∧ Bb.headLeg)) ∧ (n < w.length ∨ (n = w.length ∧ (Body.nil : Body W A).headLeg)) := by
  simp only [Body.GoesLeft, Body.append, and_false, or_false] at h
  refine ⟨h, ?_⟩
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.1, rfl⟩

theorem Body.GoesLeft.insertCup : ∀ (Ba Bb : Body W A) (n : ℕ) (X : List W), Ba.GoesLeft K Bb n →
    (Ba.append Bb).insertCup K n X = (Ba.insertCup K n X).append Bb
  | .nil, _, _, _, h => h.elim
  | .disc d r, Bb, n, X, h => by
      by_cases hc : n ≤ (d.front K).length
      · simp only [Body.append, Body.insertCup, hc, ite_true]
      · have h' := (h.resolve_left hc).2
        simp only [Body.append, Body.insertCup, hc, ite_false, Body.GoesLeft.insertCup r Bb _ X h']
  | .leg w r, Bb, n, X, h => by
      by_cases hr : r = .nil
      · subst hr
        obtain ⟨hc, hc'⟩ := goesLeft_leg_nil h
        simp only [Body.append, Body.insertCup, hc, hc', ite_true]
      · have hhl := Body.headLeg_append r Bb hr
        simp only [Body.GoesLeft, hhl] at h
        by_cases hc : n < w.length ∨ (n = w.length ∧ r.headLeg)
        · simp only [Body.append, Body.insertCup, hhl, hc, ite_true]
        · have h' := (h.resolve_left hc).2
          simp only [Body.append, Body.insertCup, hhl, hc, ite_false, Body.GoesLeft.insertCup r Bb _ X h']

theorem Body.GoesLeft.insNew : ∀ (Ba Bb : Body W A) (n : ℕ) (X : List W), Ba.GoesLeft K Bb n →
    (Ba.append Bb).insNew K n X = Ba.insNew K n X
  | .nil, _, _, _, h => h.elim
  | .disc d r, Bb, n, X, h => by
      by_cases hc : n ≤ (d.front K).length
      · simp only [Body.append, Body.insNew, hc, ite_true]
      · have h' := (h.resolve_left hc).2
        simp only [Body.append, Body.insNew, hc, ite_false, Body.GoesLeft.insNew r Bb _ X h']
  | .leg w r, Bb, n, X, h => by
      by_cases hr : r = .nil
      · subst hr
        obtain ⟨hc, hc'⟩ := goesLeft_leg_nil h
        simp only [Body.append, Body.insNew, hc, hc', ite_true]
      · have hhl := Body.headLeg_append r Bb hr
        simp only [Body.GoesLeft, hhl] at h
        by_cases hc : n < w.length ∨ (n = w.length ∧ r.headLeg)
        · simp only [Body.append, Body.insNew, hhl, hc, ite_true]
        · have h' := (h.resolve_left hc).2
          simp only [Body.append, Body.insNew, hhl, hc, ite_false, Body.GoesLeft.insNew r Bb _ X h']

/-- **The paths into the first construction**, where the cup goes into it, move as in the first construction alone. -/
theorem Body.GoesLeft.ins : ∀ (Ba Bb : Body W A) (n : ℕ) (X : List W), Ba.GoesLeft K Bb n →
    ∀ P, Ba.NoPre P → Body.insT K (Ba.append Bb) n X P = Body.insT K Ba n X P ∧
      Body.insId K (Ba.append Bb) n X P = Body.insId K Ba n X P ∧
      Body.insCut K (Ba.append Bb) n X P = Body.insCut K Ba n X P
  | .nil, _, _, _, h, _, _ => h.elim
  | .disc d r, Bb, n, X, h, P, hP => by
      by_cases hc : n ≤ (d.front K).length
      · simp only [Body.append, Body.insT, Body.insId, Body.insCut, hc, ite_true]
        all_goals (refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial)
      · have h' := (h.resolve_left hc).2
        rcases P with _ | ⟨s, P'⟩
        · simp only [Body.append, Body.insT, Body.insId, Body.insCut, hc, ite_false]; all_goals (refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial)
        · cases s with
          | tens_r =>
              obtain ⟨e1, e2, e3⟩ := Body.GoesLeft.ins r Bb _ X h' P' (noPre_disc_cons.mp hP)
              simp only [Body.append, Body.insT, Body.insId, Body.insCut, hc, ite_false, e1, e2, e3]
              all_goals (refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial)
          | _ => simp only [Body.append, Body.insT, Body.insId, Body.insCut, hc, ite_false]; all_goals (refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial)
  | .leg w r, Bb, n, X, h, P, hP => by
      by_cases hr : r = .nil
      · subst hr
        obtain ⟨hc, hc'⟩ := goesLeft_leg_nil h
        simp only [Body.append, Body.insT, Body.insId, Body.insCut, hc, hc', ite_true]
        all_goals (refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial)
      · have hhl := Body.headLeg_append r Bb hr
        simp only [Body.GoesLeft, hhl] at h
        by_cases hc : n < w.length ∨ (n = w.length ∧ r.headLeg)
        · simp only [Body.append, Body.insT, Body.insId, Body.insCut, hhl, hc, ite_true]
          all_goals (refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial)
        · have h' := (h.resolve_left hc).2
          rcases P with _ | ⟨s, P'⟩
          · simp only [Body.append, Body.insT, Body.insId, Body.insCut, hhl, hc, ite_false]; all_goals (refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial)
          · cases s with
            | tens_r =>
                obtain ⟨e1, e2, e3⟩ := Body.GoesLeft.ins r Bb _ X h' P' (noPre_leg_cons.mp hP)
                simp only [Body.append, Body.insT, Body.insId, Body.insCut, hhl, hc, ite_false, e1, e2, e3]
                all_goals (refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial)
            | _ => simp only [Body.append, Body.insT, Body.insId, Body.insCut, hhl, hc, ite_false]; all_goals (refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial)

/-- **The paths into the second construction**, where the cup goes into the first, move past its new items. -/
theorem Body.GoesLeft.insB : ∀ (Ba Bb : Body W A) (n : ℕ) (X : List W), Ba.GoesLeft K Bb n →
    ∀ Q, Body.insT K (Ba.append Bb) n X (tensRs Ba.items.length ++ Q) =
        tensRs (Ba.insertCup K n X).items.length ++ Q ∧
      Body.insId K (Ba.append Bb) n X (tensRs Ba.items.length ++ Q) = none ∧
      Body.insCut K (Ba.append Bb) n X (tensRs Ba.items.length ++ Q) = none
  | .nil, _, _, _, h, _ => h.elim
  | .disc d r, Bb, n, X, h, Q => by
      by_cases hc : n ≤ (d.front K).length
      · simp only [Body.append, Body.insT, Body.insId, Body.insCut, Body.insertCup, hc, ite_true, Body.items,
          List.length_cons, tensRs_succ', List.cons_append]
        all_goals (refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial)
      · have h' := (h.resolve_left hc).2
        obtain ⟨e1, e2, e3⟩ := Body.GoesLeft.insB r Bb _ X h' Q
        simp only [Body.append, Body.insT, Body.insId, Body.insCut, Body.insertCup, hc, ite_false, Body.items,
          List.length_cons, tensRs_succ', List.cons_append, e1, e2, e3, Option.map_none]
        all_goals (refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial)
  | .leg w r, Bb, n, X, h, Q => by
      by_cases hr : r = .nil
      · subst hr
        obtain ⟨hc, hc'⟩ := goesLeft_leg_nil h
        simp only [Body.append, Body.insT, Body.insId, Body.insCut, Body.insertCup, hc, hc', ite_true, Body.items,
          List.length_cons, List.length_nil, tensRs_succ', List.cons_append]
        all_goals (refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial)
      · have hhl := Body.headLeg_append r Bb hr
        simp only [Body.GoesLeft, hhl] at h
        by_cases hc : n < w.length ∨ (n = w.length ∧ r.headLeg)
        · simp only [Body.append, Body.insT, Body.insId, Body.insCut, Body.insertCup, hhl, hc, ite_true, Body.items,
            List.length_cons, tensRs_succ', List.cons_append]
          all_goals (refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial)
        · have h' := (h.resolve_left hc).2
          obtain ⟨e1, e2, e3⟩ := Body.GoesLeft.insB r Bb _ X h' Q
          simp only [Body.append, Body.insT, Body.insId, Body.insCut, Body.insertCup, hhl, hc, ite_false, Body.items,
            List.length_cons, tensRs_succ', List.cons_append, e1, e2, e3, Option.map_none]
          all_goals (refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial)

theorem Body.GoesLeft.placeable : ∀ (Ba Bb : Body W A) (n : ℕ), Ba.GoesLeft K Bb n →
    (Ba.append Bb).Placeable K n → Ba.Placeable K n ∧ n ≤ (Ba.front K).length
  | .nil, _, _, h, _ => h.elim
  | .disc d r, Bb, n, h, hp => by
      by_cases hc : n ≤ (d.front K).length
      · simp only [Body.append, Body.Placeable] at hp
        rcases hp with hp | hp
        · exact ⟨Or.inl hp, by simp [Body.front]; omega⟩
        · omega
      · have h' := (h.resolve_left hc).2
        simp only [Body.append, Body.Placeable] at hp
        rcases hp with hp | hp
        · exact absurd hp.1 hc
        · obtain ⟨h1, h2⟩ := Body.GoesLeft.placeable r Bb _ h' hp.2
          exact ⟨Or.inr ⟨hp.1, h1⟩, by simp [Body.front]; omega⟩
  | .leg w r, Bb, n, h, hp => by
      by_cases hr : r = .nil
      · subst hr
        obtain ⟨hc, hc'⟩ := goesLeft_leg_nil h
        refine ⟨?_, ?_⟩
        · simp only [Body.Placeable]; rcases hc' with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)
        · simp [Body.front]; omega
      · have hhl := Body.headLeg_append r Bb hr
        simp only [Body.GoesLeft, hhl] at h
        simp only [Body.append, Body.Placeable, hhl] at hp
        by_cases hc : n < w.length ∨ (n = w.length ∧ r.headLeg)
        · refine ⟨?_, ?_⟩
          · simp only [Body.Placeable]; rcases hc with h1 | h1
            · exact Or.inl h1
            · exact Or.inr (Or.inl h1)
          · simp [Body.front]; omega
        · have h' := (h.resolve_left hc).2
          have hp' : (r.append Bb).Placeable K (n - w.length) := by
            rcases hp with h1 | h1 | h1
            · exact absurd (Or.inl h1) hc
            · exact absurd (Or.inr h1) hc
            · exact h1.2
          obtain ⟨h1, h2⟩ := Body.GoesLeft.placeable r Bb _ h' hp'
          refine ⟨?_, by simp [Body.front]; omega⟩
          simp only [Body.Placeable]
          exact Or.inr (Or.inr ⟨hc, h1⟩)

/-! ## A cup going into the second construction -/

theorem notGoesLeft_disc {d : Disc W A} {r Bb : Body W A} {n : ℕ} (h : ¬ (Body.disc d r).GoesLeft K Bb n) :
    ¬ n ≤ (d.front K).length ∧ ¬ r.GoesLeft K Bb (n - (d.front K).length) :=
  ⟨fun hc => h (Or.inl hc), fun h' => h (Or.inr ⟨fun hc => h (Or.inl hc), h'⟩)⟩

theorem notGoesLeft_leg {w : List W} {r Bb : Body W A} {n : ℕ} (h : ¬ (Body.leg w r).GoesLeft K Bb n) :
    ¬ (n < w.length ∨ (n = w.length ∧ (r.append Bb).headLeg)) ∧ ¬ r.GoesLeft K Bb (n - w.length) :=
  ⟨fun hc => h (Or.inl hc), fun h' => h (Or.inr ⟨fun hc => h (Or.inl hc), h'⟩)⟩

theorem Body.notGoesLeft.le : ∀ (Ba Bb : Body W A) (n : ℕ), ¬ Ba.GoesLeft K Bb n → (Ba.front K).length ≤ n
  | .nil, _, _, _ => by simp [Body.front]
  | .disc d r, Bb, n, h => by
      obtain ⟨hc, h'⟩ := notGoesLeft_disc h
      have := Body.notGoesLeft.le r Bb _ h'
      simp [Body.front]; omega
  | .leg w r, Bb, n, h => by
      obtain ⟨hc, h'⟩ := notGoesLeft_leg h
      have := Body.notGoesLeft.le r Bb _ h'
      simp [Body.front]; omega

theorem Body.notGoesLeft.insertCup : ∀ (Ba Bb : Body W A) (n : ℕ) (X : List W), ¬ Ba.GoesLeft K Bb n →
    (Ba.append Bb).insertCup K n X = Ba.append (Bb.insertCup K (n - (Ba.front K).length) X)
  | .nil, _, n, _, _ => by simp [Body.append, Body.front]
  | .disc d r, Bb, n, X, h => by
      obtain ⟨hc, h'⟩ := notGoesLeft_disc h
      have e := Body.notGoesLeft.insertCup r Bb _ X h'
      have hs : n - (d.front K).length - (r.front K).length = n - ((d.front K).length + (r.front K).length) := by
        omega
      simp only [Body.append, Body.insertCup, hc, ite_false, e, Body.front, List.length_append, hs]
  | .leg w r, Bb, n, X, h => by
      obtain ⟨hc, h'⟩ := notGoesLeft_leg h
      have e := Body.notGoesLeft.insertCup r Bb _ X h'
      have hs : n - w.length - (r.front K).length = n - (w.length + (r.front K).length) := by omega
      simp only [Body.append, Body.insertCup, hc, ite_false, e, Body.front, List.length_append, hs]

theorem Body.notGoesLeft.insNew : ∀ (Ba Bb : Body W A) (n : ℕ) (X : List W), ¬ Ba.GoesLeft K Bb n →
    (Ba.append Bb).insNew K n X = tensRs Ba.items.length ++ Bb.insNew K (n - (Ba.front K).length) X
  | .nil, _, n, _, _ => by simp [Body.append, Body.front, Body.items, tensRs]
  | .disc d r, Bb, n, X, h => by
      obtain ⟨hc, h'⟩ := notGoesLeft_disc h
      have e := Body.notGoesLeft.insNew r Bb _ X h'
      have hs : n - (d.front K).length - (r.front K).length = n - ((d.front K).length + (r.front K).length) := by
        omega
      simp only [Body.append, Body.insNew, hc, ite_false, e, Body.front, List.length_append, hs, Body.items,
        List.length_cons, tensRs_succ', List.cons_append]
  | .leg w r, Bb, n, X, h => by
      obtain ⟨hc, h'⟩ := notGoesLeft_leg h
      have e := Body.notGoesLeft.insNew r Bb _ X h'
      have hs : n - w.length - (r.front K).length = n - (w.length + (r.front K).length) := by omega
      simp only [Body.append, Body.insNew, hc, ite_false, e, Body.front, List.length_append, hs, Body.items,
        List.length_cons, tensRs_succ', List.cons_append]

/-- **The paths into the first construction**, where the cup goes into the second, stay. -/
theorem Body.notGoesLeft.ins : ∀ (Ba Bb : Body W A) (n : ℕ) (X : List W), ¬ Ba.GoesLeft K Bb n →
    ∀ P, Ba.NoPre P → Body.insT K (Ba.append Bb) n X P = P ∧ Body.insId K (Ba.append Bb) n X P = none ∧
      Body.insCut K (Ba.append Bb) n X P = none
  | .nil, _, _, _, _, P, hP => absurd (List.nil_prefix (l := P)) (by simpa [Body.NoPre, Body.items, tensRs] using hP)
  | .disc d r, Bb, n, X, h, P, hP => by
      obtain ⟨hc, h'⟩ := notGoesLeft_disc h
      rcases P with _ | ⟨s, P'⟩
      · simp only [Body.append, Body.insT, Body.insId, Body.insCut, hc, ite_false]
        all_goals (refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial)
      · cases s with
        | tens_r =>
            obtain ⟨e1, e2, e3⟩ := Body.notGoesLeft.ins r Bb _ X h' P' (noPre_disc_cons.mp hP)
            simp only [Body.append, Body.insT, Body.insId, Body.insCut, hc, ite_false, e1, e2, e3, Option.map_none]
            all_goals (refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial)
        | _ =>
            simp only [Body.append, Body.insT, Body.insId, Body.insCut, hc, ite_false]
            all_goals (refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial)
  | .leg w r, Bb, n, X, h, P, hP => by
      obtain ⟨hc, h'⟩ := notGoesLeft_leg h
      rcases P with _ | ⟨s, P'⟩
      · simp only [Body.append, Body.insT, Body.insId, Body.insCut, hc, ite_false]
        all_goals (refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial)
      · cases s with
        | tens_r =>
            obtain ⟨e1, e2, e3⟩ := Body.notGoesLeft.ins r Bb _ X h' P' (noPre_leg_cons.mp hP)
            simp only [Body.append, Body.insT, Body.insId, Body.insCut, hc, ite_false, e1, e2, e3, Option.map_none]
            all_goals (refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial)
        | _ =>
            simp only [Body.append, Body.insT, Body.insId, Body.insCut, hc, ite_false]
            all_goals (refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial)

/-- **The paths into the second construction**, where the cup goes into it, move as in the second alone, under the
items of the first. -/
theorem Body.notGoesLeft.insB : ∀ (Ba Bb : Body W A) (n : ℕ) (X : List W), ¬ Ba.GoesLeft K Bb n →
    ∀ Q, Body.insT K (Ba.append Bb) n X (tensRs Ba.items.length ++ Q) =
        tensRs Ba.items.length ++ Body.insT K Bb (n - (Ba.front K).length) X Q ∧
      Body.insId K (Ba.append Bb) n X (tensRs Ba.items.length ++ Q) =
        (Body.insId K Bb (n - (Ba.front K).length) X Q).map (preSplit (tensRs Ba.items.length)) ∧
      Body.insCut K (Ba.append Bb) n X (tensRs Ba.items.length ++ Q) =
        Body.insCut K Bb (n - (Ba.front K).length) X Q
  | .nil, _, n, _, _, Q => by
      simp only [Body.append, Body.front, Body.items, List.length_nil, tensRs, List.nil_append, Nat.sub_zero]
      refine ⟨?_, ?_, ?_⟩
      · first | rfl | trivial
      · cases Body.insId K _ n _ Q <;> simp [preSplit]
      · first | rfl | trivial
  | .disc d r, Bb, n, X, h, Q => by
      obtain ⟨hc, h'⟩ := notGoesLeft_disc h
      obtain ⟨e1, e2, e3⟩ := Body.notGoesLeft.insB r Bb _ X h' Q
      have hs : n - (d.front K).length - (r.front K).length = n - ((d.front K).length + (r.front K).length) := by
        omega
      simp only [Body.append, Body.insT, Body.insId, Body.insCut, hc, ite_false, Body.items, List.length_cons,
        tensRs_succ', List.cons_append, e1, e2, e3, hs, Body.front, List.length_append, map_preSplit_map]
      all_goals (refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial)
  | .leg w r, Bb, n, X, h, Q => by
      obtain ⟨hc, h'⟩ := notGoesLeft_leg h
      obtain ⟨e1, e2, e3⟩ := Body.notGoesLeft.insB r Bb _ X h' Q
      have hs : n - w.length - (r.front K).length = n - (w.length + (r.front K).length) := by omega
      simp only [Body.append, Body.insT, Body.insId, Body.insCut, hc, ite_false, Body.items, List.length_cons,
        tensRs_succ', List.cons_append, e1, e2, e3, hs, Body.front, List.length_append, map_preSplit_map]
      all_goals (refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial)

theorem Body.notGoesLeft.placeable : ∀ (Ba Bb : Body W A) (n : ℕ), ¬ Ba.GoesLeft K Bb n →
    (Ba.append Bb).Placeable K n → Bb.Placeable K (n - (Ba.front K).length)
  | .nil, _, _, _, hp => by simpa [Body.append, Body.front] using hp
  | .disc d r, Bb, n, h, hp => by
      obtain ⟨hc, h'⟩ := notGoesLeft_disc h
      simp only [Body.append, Body.Placeable] at hp
      rcases hp with hp | hp
      · exact absurd hp.1 hc
      · have := Body.notGoesLeft.placeable r Bb _ h' hp.2
        have hs : n - (d.front K).length - (r.front K).length = n - ((d.front K).length + (r.front K).length) := by
          omega
        simpa [Body.front, hs] using this
  | .leg w r, Bb, n, h, hp => by
      obtain ⟨hc, h'⟩ := notGoesLeft_leg h
      simp only [Body.append, Body.Placeable] at hp
      have hp' : (r.append Bb).Placeable K (n - w.length) := by
        rcases hp with h1 | h1 | h1
        · exact absurd (Or.inl h1) hc
        · exact absurd (Or.inr h1) hc
        · exact h1.2
      have := Body.notGoesLeft.placeable r Bb _ h' hp'
      have hs : n - w.length - (r.front K).length = n - (w.length + (r.front K).length) := by omega
      simpa [Body.front, hs] using this

/-! ## The paths into a construction after a cup -/

/-- **After a cup placed in a construction**: the new cup stands in an item, the items do not decrease, and a path that
does not pass all the items moves to such paths. -/
theorem Body.noPre_ins : ∀ (b : Body W A) (n : ℕ) (X : List W),
    (∃ j R, j < (b.insertCup K n X).items.length ∧ b.insNew K n X = tensRs j ++ Step.tens_l :: R) ∧
    b.items.length ≤ (b.insertCup K n X).items.length ∧
    ∀ P, b.NoPre P → (b.insertCup K n X).NoPre (Body.insT K b n X P) ∧
      ∀ s, Body.insId K b n X P = some s → (b.insertCup K n X).NoPre s.1 ∧ (b.insertCup K n X).NoPre s.2.1
  | .nil, n, X => by
      refine ⟨⟨0, [], by simp [Body.insertCup, Body.items], by simp [Body.insNew, tensRs]⟩, by simp [Body.items],
        fun P hP => absurd (List.nil_prefix (l := P)) (by simpa [Body.NoPre, Body.items, tensRs] using hP)⟩
  | .disc d r, n, X => by
      have hne : ∀ (d' : Disc W A) (r' : Body W A), (Body.disc d' r') ≠ .nil := fun _ _ h => by cases h
      by_cases hc : n ≤ (d.front K).length
      · refine ⟨⟨0, Disc.insNew K d n X, by simp [Body.insertCup, hc, Body.items], by
          simp [Body.insNew, hc, tensRs]⟩, by simp [Body.insertCup, hc, Body.items], fun P hP => ?_⟩
        rcases P with _ | ⟨s, P'⟩
        · simp only [Body.insT, Body.insId, Body.insertCup, hc, ite_true]
          exact ⟨noPre_nil_path (hne _ _), fun s hs => by cases hs⟩
        · cases s with
          | tens_l =>
              simp only [Body.insT, Body.insId, Body.insertCup, hc, ite_true]
              refine ⟨noPre_of_head (hne _ _) (by decide) _, fun s hs => ?_⟩
              obtain ⟨s0, -, rfl⟩ := Option.map_eq_some_iff.mp hs
              exact ⟨noPre_of_head (hne _ _) (by decide) _, noPre_of_head (hne _ _) (by decide) _⟩
          | tens_r =>
              simp only [Body.insT, Body.insId, Body.insertCup, hc, ite_true]
              exact ⟨by simpa [Body.NoPre, Body.items] using hP, fun s hs => by cases hs⟩
          | compL =>
              simp only [Body.insT, Body.insId, Body.insertCup, hc, ite_true]
              exact ⟨noPre_of_head (hne _ _) (by decide) _, fun s hs => by cases hs⟩
          | compR =>
              simp only [Body.insT, Body.insId, Body.insertCup, hc, ite_true]
              exact ⟨noPre_of_head (hne _ _) (by decide) _, fun s hs => by cases hs⟩
      · obtain ⟨⟨j, R, hj, hR⟩, hl, hP'⟩ := Body.noPre_ins r (n - (d.front K).length) X
        refine ⟨⟨j + 1, R, by simp [Body.insertCup, hc, Body.items]; omega, by
          simp [Body.insNew, hc, hR, tensRs_succ']⟩, by simp [Body.insertCup, hc, Body.items]; omega, fun P hP => ?_⟩
        rcases P with _ | ⟨s, P'⟩
        · simp only [Body.insT, Body.insId, Body.insertCup, hc, ite_false]
          exact ⟨noPre_nil_path (hne _ _), fun s hs => by cases hs⟩
        · cases s with
          | tens_r =>
              obtain ⟨h1, h2⟩ := hP' P' (noPre_disc_cons.mp hP)
              simp only [Body.insT, Body.insId, Body.insertCup, hc, ite_false]
              refine ⟨noPre_disc_cons.mpr h1, fun s hs => ?_⟩
              obtain ⟨s0, hs0, rfl⟩ := Option.map_eq_some_iff.mp hs
              exact ⟨noPre_disc_cons.mpr (h2 s0 hs0).1, noPre_disc_cons.mpr (h2 s0 hs0).2⟩
          | _ =>
              simp only [Body.insT, Body.insId, Body.insertCup, hc, ite_false]
              exact ⟨noPre_of_head (hne _ _) (by decide) _, fun s hs => by cases hs⟩
  | .leg w r, n, X => by
      have hne : ∀ (w' : List W) (r' : Body W A), (Body.leg w' r') ≠ .nil := fun _ _ h => by cases h
      by_cases hc : n < w.length ∨ (n = w.length ∧ r.headLeg)
      · refine ⟨⟨1, [], by simp [Body.insertCup, hc, Body.items], by simp [Body.insNew, hc, tensRs]⟩,
          by simp [Body.insertCup, hc, Body.items], fun P hP => ?_⟩
        rcases P with _ | ⟨s, P'⟩
        · simp only [Body.insT, Body.insId, Body.insertCup, hc, ite_true]
          exact ⟨noPre_nil_path (hne _ _), fun s hs => by cases hs⟩
        · cases s with
          | tens_r =>
              simp only [Body.insT, Body.insId, Body.insertCup, hc, ite_true]
              refine ⟨noPre_leg_cons.mpr (noPre_disc_cons.mpr (noPre_leg_cons.mpr (noPre_leg_cons.mp hP))),
                fun s hs => by cases hs⟩
          | tens_l =>
              rcases P' with _ | ⟨t, P''⟩
              · simp only [Body.insT, Body.insId, Body.insertCup, hc, ite_true]
                refine ⟨noPre_of_head (hne _ _) (by decide) _, fun s hs => ?_⟩
                cases hs
                exact ⟨noPre_of_head (hne _ _) (by decide) _,
                  noPre_leg_cons.mpr (noPre_disc_cons.mpr (noPre_of_head (hne _ _) (by decide) _))⟩
              · simp only [Body.insT, Body.insId, Body.insertCup, hc, ite_true]
                exact ⟨noPre_of_head (hne _ _) (by decide) _, fun s hs => by cases hs⟩
          | compL =>
              simp only [Body.insT, Body.insId, Body.insertCup, hc, ite_true]
              exact ⟨noPre_of_head (hne _ _) (by decide) _, fun s hs => by cases hs⟩
          | compR =>
              simp only [Body.insT, Body.insId, Body.insertCup, hc, ite_true]
              exact ⟨noPre_of_head (hne _ _) (by decide) _, fun s hs => by cases hs⟩
      · obtain ⟨⟨j, R, hj, hR⟩, hl, hP'⟩ := Body.noPre_ins r (n - w.length) X
        refine ⟨⟨j + 1, R, by simp [Body.insertCup, hc, Body.items]; omega, by
          simp [Body.insNew, hc, hR, tensRs_succ']⟩, by simp [Body.insertCup, hc, Body.items]; omega, fun P hP => ?_⟩
        rcases P with _ | ⟨s, P'⟩
        · simp only [Body.insT, Body.insId, Body.insertCup, hc, ite_false]
          exact ⟨noPre_nil_path (hne _ _), fun s hs => by cases hs⟩
        · cases s with
          | tens_r =>
              obtain ⟨h1, h2⟩ := hP' P' (noPre_leg_cons.mp hP)
              simp only [Body.insT, Body.insId, Body.insertCup, hc, ite_false]
              refine ⟨noPre_leg_cons.mpr h1, fun s hs => ?_⟩
              obtain ⟨s0, hs0, rfl⟩ := Option.map_eq_some_iff.mp hs
              exact ⟨noPre_leg_cons.mpr (h2 s0 hs0).1, noPre_leg_cons.mpr (h2 s0 hs0).2⟩
          | _ =>
              simp only [Body.insT, Body.insId, Body.insertCup, hc, ite_false]
              exact ⟨noPre_of_head (hne _ _) (by decide) _, fun s hs => by cases hs⟩

/-! ## The entries after a cup -/

section Entries

variable {π : Type} {isDisc : π → Bool} {splitAt : ℕ → π → Option (π × π)} {cutAt : ℕ → ℕ → π → Option (π × π)}

local notation "𝓔" => List (List Step × List W × (List Step × ℕ × π))

theorem bodyInsEnt_noPre (b : Body W A) (n : ℕ) (X : List W) (e : List Step × List W × (List Step × ℕ × π))
    (hP : b.NoPre (e.1 ++ e.2.2.1)) :
    ∀ e' ∈ bodyInsEnt K isDisc splitAt cutAt b n X e, (b.insertCup K n X).NoPre (e'.1 ++ e'.2.2.1) := by
  obtain ⟨-, hl, hins⟩ := Body.noPre_ins (K := K) b n X
  obtain ⟨h1, h2⟩ := hins _ hP
  intro e' he'
  unfold bodyInsEnt at he'
  simp only at he'
  split_ifs at he'
  · rcases hc : (Body.insCut K b n X (e.1 ++ e.2.2.1)).bind (fun k => cutAt k X.length e.2.2.2.2) with _ | pr
    · rw [hc] at he'; simp only [List.mem_singleton] at he'; subst he'; simpa using h1
    · rw [hc] at he'; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl <;> simpa using hP.mono hl
  · rcases hs : Body.insId K b n X (e.1 ++ e.2.2.1) with _ | sp
    · rw [hs] at he'; simp only [List.mem_singleton] at he'; subst he'; simpa using h1
    · rw [hs] at he'
      simp only at he'
      rcases hp : splitAt sp.2.2 e.2.2.2.2 with _ | pr
      · rw [hp] at he'; simp only [List.mem_singleton] at he'; subst he'; simpa using h1
      · rw [hp] at he'; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he'
        rcases he' with rfl | rfl
        · simpa using (h2 sp hs).1
        · simpa using (h2 sp hs).2

variable (isDisc splitAt cutAt) in
theorem bodyInsEnt_of_ins {b b' : Body W A} {n : ℕ} {X : List W} {P : List Step}
    (e1 : Body.insT K b' n X P = Body.insT K b n X P) (e2 : Body.insId K b' n X P = Body.insId K b n X P)
    (e3 : Body.insCut K b' n X P = Body.insCut K b n X P) (w : List W) (κ : List Step × ℕ × π)
    (hκ : P = [] ++ P) :
    bodyInsEnt K isDisc splitAt cutAt b' n X (P, w, ([], κ.2)) = bodyInsEnt K isDisc splitAt cutAt b n X (P, w, ([], κ.2)) := by
  unfold bodyInsEnt; simp only [List.append_nil, e1, e2, e3]

theorem bodyInsEnt_fixed {b : Body W A} {n : ℕ} {X : List W} (e : List Step × List W × (List Step × ℕ × π))
    {P' : List Step} (e1 : Body.insT K b n X (e.1 ++ e.2.2.1) = P') (e2 : Body.insId K b n X (e.1 ++ e.2.2.1) = none)
    (e3 : Body.insCut K b n X (e.1 ++ e.2.2.1) = none) :
    bodyInsEnt K isDisc splitAt cutAt b n X e = [(P', e.2.1, ([], e.2.2.2))] := by
  unfold bodyInsEnt; simp only [e1, e2, e3, Option.bind_none]; split_ifs <;> rfl

theorem bodyInsEnt_left_eq {Ba Bb : Body W A} {n : ℕ} {X : List W} (h : Ba.GoesLeft K Bb n)
    (e : List Step × List W × (List Step × ℕ × π)) (hP : Ba.NoPre (e.1 ++ e.2.2.1)) :
    bodyInsEnt K isDisc splitAt cutAt (Ba.append Bb) n X e = bodyInsEnt K isDisc splitAt cutAt Ba n X e := by
  obtain ⟨e1, e2, e3⟩ := Body.GoesLeft.ins Ba Bb n X h _ hP
  unfold bodyInsEnt; simp only [e1, e2, e3]

theorem bodyInsEnt_rightB {Ba Bb : Body W A} {n : ℕ} {X : List W} (h : ¬ Ba.GoesLeft K Bb n)
    (e : List Step × List W × (List Step × ℕ × π)) {Q : List Step}
    (hQ : e.1 ++ e.2.2.1 = tensRs Ba.items.length ++ Q) :
    bodyInsEnt K isDisc splitAt cutAt (Ba.append Bb) n X e =
      prefG (tensRs Ba.items.length)
        (bodyInsEnt K isDisc splitAt cutAt Bb (n - (Ba.front K).length) X (Q, e.2.1, ([], e.2.2.2))) := by
  obtain ⟨e1, e2, e3⟩ := Body.notGoesLeft.insB Ba Bb n X h Q
  unfold bodyInsEnt
  simp only [hQ, e1, e2, e3, List.append_nil]
  split_ifs
  · rcases (Body.insCut K Bb (n - (Ba.front K).length) X Q).bind (fun k => cutAt k X.length e.2.2.2.2) with _ | pr <;>
      simp [prefG]
  · rcases hs : Body.insId K Bb (n - (Ba.front K).length) X Q with _ | sp
    · simp [prefG]
    · rcases hp : splitAt sp.2.2 e.2.2.2.2 with _ | pr <;> simp [preSplit, hp, prefG]

/-- **A history of a construction followed by another** is a history of each with its own entries: the places of the
first kept by its history, those of the second following the front of the first by the map of its history; the
entries of the first under no path and not passing its items, those of the second under its items. -/
theorem BodyInsE.append {ba bb : Body W A} (hne : ba ≠ .nil) {E Ea0 Eb0 : 𝓔}
    (hua : ∀ e ∈ Ea0, ba.NoPre (e.1 ++ e.2.2.1) ∧ UnderE [] e E)
    (hub : ∀ e ∈ Eb0, UnderE (tensRs ba.items.length) e E) :
    ∀ {B : Body W A} {EB : 𝓔} {τ : ℕ → ℕ}, BodyInsE K isDisc splitAt cutAt (ba.append bb) E B EB τ →
      ∃ (Ba Bb : Body W A) (τa τb : ℕ → ℕ) (Ea Eb : 𝓔), B = Ba.append Bb ∧ Ba ≠ .nil ∧
        BodyInsE K isDisc splitAt cutAt ba Ea0 Ba Ea τa ∧ BodyInsE K isDisc splitAt cutAt bb Eb0 Bb Eb τb ∧
        (∀ j, τ j = tensorσ (ba.front K).length (Ba.front K).length τa τb j) ∧
        (∀ e ∈ Ea, Ba.NoPre (e.1 ++ e.2.2.1) ∧ UnderE [] e EB) ∧
        (∀ e ∈ Eb, UnderE (tensRs Ba.items.length) e EB)
  | _, _, _, .refl _ _ => ⟨ba, bb, id, id, Ea0, Eb0, rfl, hne, .refl _ _, .refl _ _,
      fun j => by simp only [tensorσ, id]; split_ifs <;> omega, hua, hub⟩
  | _, _, _, .cup n X k hprev hp hn hX => by
    obtain ⟨Ba, Bb, τa, τb, Ea, Eb, rfl, hneA, hA, hB, hτ, hEa, hEb⟩ := BodyInsE.append hne hua hub hprev
    have hfrA : (Body.front K (Ba.append Bb)).length = (Ba.front K).length + (Bb.front K).length := by
      rw [Body.front_append, List.length_append]
    by_cases hL : Ba.GoesLeft K Bb n
    · obtain ⟨hpA, hnA⟩ := Body.GoesLeft.placeable Ba Bb n hL hp
      obtain ⟨⟨jn, Rn, hjn, hRn⟩, -, -⟩ := Body.noPre_ins (K := K) Ba n X
      have hlenA := len_body_front_insertCup Ba n X hpA hnA
      refine ⟨Ba.insertCup K n X, Bb, insShift n (2 * X.length) ∘ τa, τb,
        bodyInsEL K isDisc splitAt cutAt Ba n X k Ea, Eb, Body.GoesLeft.insertCup Ba Bb n X hL,
        Body.insertCup_ne_nil Ba n X, .cup n X k hA hpA hnA hX, hB, fun j => ?_, fun e he => ?_, fun e he => ?_⟩
      · have := hτ j
        simp only [Function.comp_apply, tensorσ] at this ⊢
        rw [this, hlenA]
        split_ifs <;> simp only [insShift] <;> split_ifs <;> omega
      · simp only [bodyInsEL, List.mem_cons, List.mem_flatMap] at he
        rcases he with rfl | ⟨e1, he1, he⟩
        · refine ⟨?_, ?_⟩
          · simpa [hRn, List.append_assoc] using noPre_of_item (R := Rn) hjn k.1
          · refine ⟨((Ba.append Bb).insNew K n X, X, k), List.mem_cons_self, ?_, rfl, rfl⟩
            simp [Body.GoesLeft.insNew Ba Bb n X hL]
        · obtain ⟨hN1, e0, he0, h1, h2, h3⟩ := hEa e1 he1
          refine ⟨bodyInsEnt_noPre Ba n X e1 hN1 e he, underE_of_mem ?_⟩
          have hE : bodyInsEnt K isDisc splitAt cutAt (Ba.append Bb) n X e0 =
              bodyInsEnt K isDisc splitAt cutAt Ba n X e1 := by
            rw [← bodyInsEnt_normE, normE_of_underE h1 h2 h3, List.nil_append,
              bodyInsEnt_left_eq hL _ (by simpa [normE] using hN1), bodyInsEnt_normE]
          simp only [bodyInsEL, List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨e0, he0, by rw [hE]; exact he⟩
      · obtain ⟨e0, he0, h1, h2, h3⟩ := hEb e he
        obtain ⟨f1, f2, f3⟩ := Body.GoesLeft.insB Ba Bb n X hL (e.1 ++ e.2.2.1)
        have hE : bodyInsEnt K isDisc splitAt cutAt (Ba.append Bb) n X e0 =
            [(tensRs (Ba.insertCup K n X).items.length ++ (e.1 ++ e.2.2.1), e0.2.1, ([], e0.2.2.2))] :=
          bodyInsEnt_fixed e0 (by rw [h1, f1]) (by rw [h1, f2]) (by rw [h1, f3])
        refine ⟨(tensRs (Ba.insertCup K n X).items.length ++ (e.1 ++ e.2.2.1), e0.2.1, ([], e0.2.2.2)), ?_,
          by simp, h2, h3⟩
        simp only [bodyInsEL, List.mem_cons, List.mem_flatMap]
        exact Or.inr ⟨e0, he0, by rw [hE]; exact List.mem_singleton_self _⟩
    · have hge := Body.notGoesLeft.le Ba Bb n hL
      have hpB := Body.notGoesLeft.placeable Ba Bb n hL hp
      have hnB : n - (Ba.front K).length ≤ (Bb.front K).length := by omega
      refine ⟨Ba, Bb.insertCup K (n - (Ba.front K).length) X, τa,
        insShift (n - (Ba.front K).length) (2 * X.length) ∘ τb, Ea,
        bodyInsEL K isDisc splitAt cutAt Bb (n - (Ba.front K).length) X k Eb,
        Body.notGoesLeft.insertCup Ba Bb n X hL, hneA, hA, .cup _ X k hB hpB hnB hX, fun j => ?_,
        fun e he => ?_, fun e he => ?_⟩
      · have := hτ j
        simp only [Function.comp_apply, tensorσ] at this ⊢
        rw [this]
        split_ifs with hj
        · have hs := (hA.toAt.slot hj).1
          simp only [insShift]; split_ifs <;> omega
        · simp only [insShift]; split_ifs <;> omega
      · obtain ⟨hN1, e0, he0, h1, h2, h3⟩ := hEa e he
        obtain ⟨f1, f2, f3⟩ := Body.notGoesLeft.ins Ba Bb n X hL (e.1 ++ e.2.2.1) hN1
        have hE : bodyInsEnt K isDisc splitAt cutAt (Ba.append Bb) n X e0 =
            [(e.1 ++ e.2.2.1, e0.2.1, ([], e0.2.2.2))] :=
          bodyInsEnt_fixed e0 (by rw [h1, List.nil_append, f1]) (by rw [h1, List.nil_append, f2])
            (by rw [h1, List.nil_append, f3])
        refine ⟨hN1, (e.1 ++ e.2.2.1, e0.2.1, ([], e0.2.2.2)), ?_, by simp, h2, h3⟩
        simp only [bodyInsEL, List.mem_cons, List.mem_flatMap]
        exact Or.inr ⟨e0, he0, by rw [hE]; exact List.mem_singleton_self _⟩
      · simp only [bodyInsEL, List.mem_cons, List.mem_flatMap] at he
        rcases he with rfl | ⟨e1, he1, he⟩
        · refine ⟨((Ba.append Bb).insNew K n X, X, k), List.mem_cons_self, ?_, rfl, rfl⟩
          simp [Body.notGoesLeft.insNew Ba Bb n X hL]
        · obtain ⟨e0, he0, h1, h2, h3⟩ := hEb e1 he1
          have hE : bodyInsEnt K isDisc splitAt cutAt (Ba.append Bb) n X e0 =
              prefG (tensRs Ba.items.length)
                (bodyInsEnt K isDisc splitAt cutAt Bb (n - (Ba.front K).length) X e1) := by
            rw [bodyInsEnt_rightB hL e0 h1, ← bodyInsEnt_normE Bb _ X e1]
            simp only [normE, h2, h3]
          apply underE_pref
          simp only [bodyInsEL, List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨e0, he0, by rw [hE]; exact List.mem_map.mpr ⟨e, he, rfl⟩⟩

end Entries

end SymPlGH.Paper.Section14Composite

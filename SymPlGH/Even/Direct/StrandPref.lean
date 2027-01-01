module

public import SymPlGH.Even.Direct.StrandKey
public import SymPlGH.Even.Direct.Cut.CutStartsList

/-!
# The preferred start of a strand and the directions of the ports, decided

Lemma 14.34 (every strand of the expansion has a chosen start,
at an end or at a cut of a circle, with a variable). The preference of the starts
(`Expr.StartPref`: an end inside a coupon of an output letter, then the current argument of a transport, then the
earlier end) is decided from the coupons of the recipe, the tables shifting their letters by one and the places of the
letters (`Expr.prefB`, `Expr.prefB_iff`). The direction of a place of the target of an owner is the direction of the
letter of its port at its place in the replay of the starts (`portPos`, `portDir_flatMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {r : SymPlGH.Record.Direct.Expr}

/-! ## The preference of the starts -/

/-- **Whether an end is inside a coupon of an output letter.** -/
def outEndB (r : SymPlGH.Record.Direct.Expr) (e : (ℕ × ℕ) × Bool) : Bool :=
  (recipeTriples r).any (fun c => c.2.2 == e.1.1) && !e.2

/-- The boolean output end test decides output ends. -/
theorem outEndB_iff {e : (ℕ × ℕ) × Bool} : outEndB r e = true ↔ OutEnd r e := by
  unfold outEndB OutEnd
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ⟨⟨c, hc, h⟩, he⟩
    exact ⟨c, hc, h.symm, he⟩
  · rintro ⟨c, hc, h, he⟩
    exact ⟨⟨c, hc, h.symm⟩, he⟩

variable (ws) in
/-- **Whether an end is the current argument of a transport**, the tables shifting their letters by one read off
`sh`. -/
def argEndB (sh : ℕ → Bool) (r : SymPlGH.Record.Direct.Expr) (e : (ℕ × ℕ) × Bool) : Bool :=
  e.2 && (recipeTriples r).any fun c => sh c.1 && c.2.1 == e.1.1 && e.1.2 + 1 == (ws.word c.2.1).length

/-- The boolean argument end test decides argument ends. -/
theorem argEndB_iff {sh : ℕ → Bool}
    (hsh : ∀ l, sh l = true ↔ listOne l = true ∧ ∀ n m j, tsrc l n m j = if j = 0 then none else some (j - 1))
    {e : (ℕ × ℕ) × Bool} : argEndB ws sh r e = true ↔ ArgEnd ws listOne tsrc r e := by
  unfold argEndB ArgEnd
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, hsh]
  constructor
  · rintro ⟨he, c, hc, ⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨c, hc, h1, h2, h3.symm, h4, he⟩
  · rintro ⟨c, hc, h1, h2, h3, h4, he⟩
    exact ⟨he, c, hc, ⟨⟨h1, h2⟩, h3.symm⟩, h4⟩

variable (ws) in
/-- **Whether an end is before another**, from the places of the letters. -/
def endBeforeB (r : SymPlGH.Record.Direct.Expr) (e e' : (ℕ × ℕ) × Bool) : Bool :=
  decide ((positions ws r).idxOf e.1 < (positions ws r).idxOf e'.1) || (e.1 == e'.1 && !e.2 && e'.2)

/-- The boolean order test decides the order of ends. -/
theorem endBeforeB_iff {e e' : (ℕ × ℕ) × Bool} : endBeforeB ws r e e' = true ↔ EndBefore ws r e e' := by
  unfold endBeforeB EndBefore
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true]
  constructor
  · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2, h3⟩
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨h1, h2⟩, h3⟩

/-- **A preference by a property, then by an order**, decided. -/
def prefByB {α : Type} (A : α → Bool) (P : α → α → Bool) (e e' : α) : Bool :=
  (A e && !A e') || ((A e == A e') && P e e')

/-- The boolean preference decides the preference when its tests do. -/
theorem prefByB_iff {α : Type} {A : α → Bool} {A' : α → Prop} {P : α → α → Bool} {P' : α → α → Prop}
    (hA : ∀ e, A e = true ↔ A' e) (hP : ∀ e e', P e e' = true ↔ P' e e') (e e' : α) :
    prefByB A P e e' = true ↔ PrefBy A' P' e e' := by
  unfold prefByB PrefBy
  rw [← hA e, ← hA e', ← hP e e']
  cases A e <;> cases A e' <;> cases P e e' <;> simp

variable (ws) in
/-- **The preference of the starts**, decided. -/
def prefB (sh : ℕ → Bool) (r : SymPlGH.Record.Direct.Expr) : (ℕ × ℕ) × Bool → (ℕ × ℕ) × Bool → Bool :=
  prefByB (outEndB r) (prefByB (argEndB ws sh r) (endBeforeB ws r))

/-- The boolean preferred start test decides the preferred start. -/
theorem prefB_iff {sh : ℕ → Bool}
    (hsh : ∀ l, sh l = true ↔ listOne l = true ∧ ∀ n m j, tsrc l n m j = if j = 0 then none else some (j - 1))
    (e e' : (ℕ × ℕ) × Bool) : prefB ws sh r e e' = true ↔ StartPref ws listOne tsrc r e e' :=
  prefByB_iff (fun _ => outEndB_iff) (fun a b => prefByB_iff (fun _ => argEndB_iff hsh) (fun _ _ => endBeforeB_iff) a b)
    e e'

open Classical in
/-- The boolean preferred start test is the decision of the preferred start. -/
theorem prefB_eq_decide {sh : ℕ → Bool}
    (hsh : ∀ l, sh l = true ↔ listOne l = true ∧ ∀ n m j, tsrc l n m j = if j = 0 then none else some (j - 1))
    (e e' : (ℕ × ℕ) × Bool) :
    prefB ws sh r e e' = decide (StartPref ws listOne tsrc r e e') := by
  classical
  by_cases h : StartPref ws listOne tsrc r e e'
  · rw [decide_eq_true h]
    exact (prefB_iff hsh e e').mpr h
  · rw [decide_eq_false h]
    cases hb : prefB ws sh r e e'
    · rfl
    · exact absurd ((prefB_iff hsh e e').mp hb) h

end Expr

/-! ## The direction of a place of the target -/

/-- **The port of a node and the place in it of a place of its target**, the ports read with their lengths. -/
def portPos (len : ℕ × Bool → ℕ) : List (ℕ × Bool) → ℕ → (ℕ × Bool) × ℕ
  | [], _ => ((0, false), 0)
  | q :: qs, k => if k < len q then (q, k) else portPos len qs (k - len q)

/-- Reading a flat map at an index is reading the port at its position. -/
theorem getD_flatMap_portPos {α : Type} (L : ℕ × Bool → List α) (len : ℕ × Bool → ℕ) (d : α) :
    ∀ (qs : List (ℕ × Bool)), (∀ q ∈ qs, (L q).length = len q) → ∀ k, k < (qs.map len).sum →
      (qs.flatMap L).getD k d = (L (portPos len qs k).1).getD (portPos len qs k).2 d
  | [], _, k, hk => by simp at hk
  | q :: qs, hL, k, hk => by
      rw [List.flatMap_cons, portPos]
      have hq := hL q List.mem_cons_self
      by_cases h : k < len q
      · rw [ite_eq_left h, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hq]; exact h),
          ← List.getD_eq_getElem?_getD]
      · rw [ite_eq_right h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hq]; omega), hq,
          ← List.getD_eq_getElem?_getD]
        rw [List.map_cons, List.sum_cons] at hk
        exact getD_flatMap_portPos L len d qs (fun q' hq' => hL q' (List.mem_cons_of_mem _ hq')) (k - len q)
          (by omega)

/-- The port position of an index in range is a port with an index in range. -/
theorem portPos_lt (len : ℕ × Bool → ℕ) : ∀ (qs : List (ℕ × Bool)) (k : ℕ), k < (qs.map len).sum →
    (portPos len qs k).1 ∈ qs ∧ (portPos len qs k).2 < len (portPos len qs k).1
  | [], k, hk => by simp at hk
  | q :: qs, k, hk => by
      rw [portPos]
      by_cases h : k < len q
      · rw [ite_eq_left h]
        exact ⟨List.mem_cons_self, h⟩
      · rw [ite_eq_right h]
        rw [List.map_cons, List.sum_cons] at hk
        obtain ⟨h1, h2⟩ := portPos_lt len qs (k - len q) (by omega)
        exact ⟨List.mem_cons_of_mem _ h1, h2⟩

/-- **The direction of a label of a port is the direction of its place.** -/
theorem portLabels_dir (p : MacroState) (q : ℕ × Bool) (hlen : (portLabels p q).length = CutGraph.portLen p q) {i : ℕ}
    (hi : i < CutGraph.portLen p q) :
    ((portLabels p q).getD i (none, false, false)).2.2 = CutGraph.portDir p q i := by
  have hW : (replayRecord (startsLabelled p.strands) p.wiring q.1).length = CutGraph.portLen p q := by
    rw [← hlen]
    unfold portLabels
    split_ifs <;> simp [dualLabels]
  unfold portLabels CutGraph.portDir CutGraph.replayWord
  have hiW : i < (replayRecord (startsLabelled p.strands) p.wiring q.1).length := by rw [hW]; exact hi
  split_ifs with hq
  · unfold dualLabels
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse, List.getElem_map, List.getElem_map,
      List.getD_eq_getElem _ _ (by omega)]
    simp only [LabelSeg.dual, Bool.not_not]
    congr 3
    simp only [List.length_map, hW]
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getD_eq_getElem _ _ hiW]

end SymPlGH.Record.Direct

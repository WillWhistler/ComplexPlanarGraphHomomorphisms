module

public import SymPlGH.Paper.Section14RecordMoveWLPFringes
public import SymPlGH.Paper.Section14RecordMoveWLPItems
public import SymPlGH.Paper.Section14RecordMoveWLPRunInvItems

/-!
# The legs of the items after the move at an unshaded doubled leaf (Lemma 14.11)

After the move the legs of an old item are its old legs renamed (`RItem.legs_leafNaming`); the items of a stretch read
the fringe legs of the edge (`stretch_readingLegs`); the far side of the crossing by `U` reads the second sides of the
stack (`far_readingLegs`); and the side of `U` that the move drops leaves the other entries alone (`dropSide_of_free`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The legs of an old item after the move**: its old legs, renamed. -/
theorem RItem.legs_leafNaming (ws more : WordProgram) (nm : Naming) (key : ℕ) (n : List ℕ) (σ : ℕ → ℕ)
    (it : RItem) (hp : it.node < ws.length) (hk : it.key ≠ key) :
    it.legs (ws ++ more) (leafNaming nm key n σ) = (it.legs ws nm).map σ := by
  simp only [RItem.legs, names, WordProgram.word_append ws more hp, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp [leafNaming, hk]

/-- The legs of old items after the move: their old legs, renamed. -/
theorem readingLegs_leafNaming (ws more : WordProgram) (nm : Naming) (key : ℕ) (n : List ℕ) (σ : ℕ → ℕ) :
    ∀ (its : List RItem), (∀ it ∈ its, it.node < ws.length ∧ it.key ≠ key) →
      readingLegs (ws ++ more) (leafNaming nm key n σ) its = (readingLegs ws nm its).map σ
  | [], _ => rfl
  | it :: its, h => by
    rw [show it :: its = [it] ++ its from rfl, readingLegs_app, readingLegs_app,
      readingLegs_leafNaming ws more nm key n σ its fun x hx => h x (List.mem_cons_of_mem _ hx), List.map_append]
    congr 1
    simp only [readingLegs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact RItem.legs_leafNaming ws more nm key n σ it (h it List.mem_cons_self).1 (h it List.mem_cons_self).2

/-- **The new readout leaf reads the legs of the decoder.** -/
theorem readout_readingLegs (ws : WordProgram) (nm : Naming) (key : ℕ) (n : List ℕ) (σ : ℕ → ℕ) (p : ℕ)
    (hp : (ws.word p).length = n.length) :
    readingLegs ws (leafNaming nm key n σ) [⟨key, none, p⟩] = n := by
  simp only [readingLegs, List.flatMap_cons, List.flatMap_nil, List.append_nil, RItem.legs, RItem.sideCode, names,
    leafNaming, if_true, Nat.zero_add, hp]
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

/-- **The items of a list of hanging trees read the legs of the fringe trees** they match. -/
theorem stretch_readingLegs {Kt : OpenKit} {ws : WordProgram} {nm : Naming} :
    ∀ {fs : List (Bool × CTree)} {ts : List (Bool × RTree)}, List.Forall₂ (FringeRel Kt ws nm) fs ts →
      (∀ t ∈ ts, t.2.ReadoutsFit ws) →
      readingLegs ws nm (ts.flatMap fun t => t.2.ritems) = fs.flatMap fun f => f.2.legs
  | [], [], _, _ => rfl
  | f :: fs, t :: ts, List.Forall₂.cons h hs, hfit => by
    rw [List.flatMap_cons, List.flatMap_cons, readingLegs_app,
      stretch_readingLegs hs fun t' ht' => hfit t' (List.mem_cons_of_mem _ ht'),
      RTree.readingLegs_ritems ws nm t.2 (hfit t List.mem_cons_self), h.2.1.legs]

/-- **The far side of the crossing by `U` reads the second sides of the stack.** -/
theorem far_readingLegs {ws : WordProgram} {nm : Naming} {ps : StripStack} {U : Option (ℕ × ℕ × Bool)}
    (h : StackIsCrossing ws nm ps U) : readingLegs ws nm (leafFar U) = stackSecond ps := by
  cases U with
  | none => exact h.2.2.symm
  | some u =>
    obtain ⟨k, p, inv⟩ := u
    rw [h.2.2]
    simp [leafFar, readingLegs, RItem.legs, RItem.sideCode, farSide, length_crossWord]

/-- **The near side of the crossing by `U` reads the first sides of the stack.** -/
theorem near_readingLegs {ws : WordProgram} {nm : Naming} {ps : StripStack} {U : Option (ℕ × ℕ × Bool)}
    (h : StackIsCrossing ws nm ps U) : readingLegs ws nm (leafNear U) = stackFirst ps := by
  cases U with
  | none => exact h.2.1.symm
  | some u =>
    obtain ⟨k, p, inv⟩ := u
    rw [h.2.1]
    simp [leafNear, readingLegs, RItem.legs, RItem.sideCode, nearSide, length_crossWord]

/-- **A list without the far side of `U` keeps its items** when the far side is dropped. -/
theorem dropSide_of_free {U : Option (ℕ × ℕ × Bool)} {l : List RItem}
    (h : ∀ it ∈ l, ∀ k p inv, U = some (k, p, inv) → (it.key, it.side) ≠ (k, some true)) :
    dropSide U true l = l := by
  cases U with
  | none => rfl
  | some u =>
    obtain ⟨k, p, inv⟩ := u
    refine List.filter_eq_self.mpr fun it hit => ?_
    have := h it hit k p inv rfl
    simp only [isSide, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases hk : it.key = k
    · exact .inr fun hs => this (by rw [hk, hs])
    · exact .inl hk

/-- The far side of `U` is dropped. -/
theorem dropSide_far (U : Option (ℕ × ℕ × Bool)) : dropSide U true (leafFar U) = [] := by
  cases U with
  | none => rfl
  | some u => obtain ⟨k, p, inv⟩ := u; simp [dropSide, leafFar, isSide]

theorem dropSide_app (U : Option (ℕ × ℕ × Bool)) (b : Bool) (l₁ l₂ : List RItem) :
    dropSide U b (l₁ ++ l₂) = dropSide U b l₁ ++ dropSide U b l₂ := by
  cases U with
  | none => rfl
  | some u => obtain ⟨k, p, inv⟩ := u; simp [dropSide, List.filter_append]

end SymPlGH.Paper.Section14Record

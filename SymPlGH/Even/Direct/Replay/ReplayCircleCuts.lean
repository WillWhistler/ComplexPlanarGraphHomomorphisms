module

public import SymPlGH.Even.Direct.TerminalEnds
public import SymPlGH.Even.Direct.Replay.ReplayRespell

/-!
# The cuts of the circles inside the owners

Lemma 14.34 (a strand ends at a leg of a bounded coupon that is not a
continuation or at a current argument), Lemma 14.34.

The strands of an owner recipe are the classes of its letters under the joins (`Expr.Linked`). A strand ends at an end
of a letter without a partner through a join (`Expr.joinPartner`): a leg of a coupon of the datum, a fresh output of a
table of list `1`, an input of such a table that no output continues, or a place of the source or the target. A letter
lies on a circle inside the recipe when every end of every letter of its strand has a partner (`Expr.InnerLetter`). A
circle inside an owner is cut at its first read: the first letter off the rails of a cap word of the recipe on it, in
the order of the cap words and of their letters (`Expr.capLetters`, `Expr.circleCutsOf`).

* `Expr.mem_circleCutsOf`: a cut is a read cap letter on a circle inside the recipe, first on its strand.
* `Expr.eq_of_circleCuts_linked`: two cuts on one strand are equal.
* `Expr.exists_circleCut`: every circle inside the recipe through a read cap letter has a cut.
* `circleCuts`, `CircleCutAt`: the cuts of a state, owner by owner in node order, each a letter of its word
  (`lt_of_mem_circleCuts`); at a state whose owners read disjoint addresses, a letter of an owner is a cut of the state
  exactly when it is a cut of its recipe (`circleCutAt_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

/-- The addresses of the cap words of a recipe, in the order of its addresses. -/
def capAddrs : SymPlGH.Record.Direct.Expr → List ℕ
  | .coupon _ _ _ => []
  | .identity _ => []
  | .cup _ => []
  | .cap w => [w]
  | .comp f g => capAddrs f ++ capAddrs g
  | .tensor f g => capAddrs f ++ capAddrs g

/-- The cap words of a recipe are words of the recipe. -/
theorem capAddrs_sub : ∀ (r : SymPlGH.Record.Direct.Expr), ∀ w ∈ capAddrs r, w ∈ r.addresses
  | .coupon _ _ _, _, h => by simp [capAddrs] at h
  | .identity _, _, h => by simp [capAddrs] at h
  | .cup _, _, h => by simp [capAddrs] at h
  | .cap w, _, h => by
      rw [List.mem_singleton.mp h]
      simp [addresses]
  | .comp f g, w, h => by
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (capAddrs_sub f w h)
      · exact List.mem_append_right _ (capAddrs_sub g w h)
  | .tensor f g, w, h => by
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (capAddrs_sub f w h)
      · exact List.mem_append_right _ (capAddrs_sub g w h)

/-- **The read cap letters of a recipe** (Lemmas 14.36 and 14.37: no reader reads a rail letter): the letters off the
rails of its cap words, in the order of the cap words and of their letters. -/
def capLetters (r : SymPlGH.Record.Direct.Expr) : List (ℕ × ℕ) :=
  ((capAddrs r).flatMap (posWord ws)).filter fun x => !rail (letterOf ws x)

/-- A read cap letter is a letter of a cap word, off the rails. -/
theorem mem_capLetters {r : SymPlGH.Record.Direct.Expr} {x : ℕ × ℕ} :
    x ∈ capLetters ws rail r ↔ x.1 ∈ capAddrs r ∧ x.2 < (ws.word x.1).length ∧ rail (letterOf ws x) = false := by
  unfold capLetters
  rw [List.mem_filter, List.mem_flatMap]
  constructor
  · rintro ⟨⟨w, hw, hx⟩, hr⟩
    obtain ⟨rfl, hlt⟩ := (mem_posWord ws).mp hx
    exact ⟨hw, hlt, by simpa using hr⟩
  · rintro ⟨hw, hlt, hr⟩
    exact ⟨⟨x.1, hw, (mem_posWord ws).mpr ⟨rfl, hlt⟩⟩, by simp [hr]⟩

/-- **A letter on a circle inside a recipe** (for Lemma 14.24): every end of every letter of its
strand has a partner through
a join, so its strand meets no leg of a coupon that is not a continuation and no place of the source or the target. -/
def InnerLetter (r : SymPlGH.Record.Direct.Expr) (x : ℕ × ℕ) : Prop :=
  ∀ y, Linked ws listOne tsrc r x y → ∀ b : Bool, joinPartner ws listOne tsrc r (y, b) ≠ none

/-- **The letters of a strand lie on a circle inside the recipe together.** -/
theorem InnerLetter.of_linked {r : SymPlGH.Record.Direct.Expr} {x y : ℕ × ℕ} (h : InnerLetter ws listOne tsrc r x)
    (hxy : Linked ws listOne tsrc r x y) : InnerLetter ws listOne tsrc r y :=
  fun z hz => h z (Relation.EqvGen.trans _ _ _ hxy hz)

open Classical in
/-- **The cuts of the circles inside a recipe** (for Lemma 14.24): the read cap letters on circles inside the
recipe before which no read cap letter of their strand lies. -/
def circleCutsOf (r : SymPlGH.Record.Direct.Expr) : List (ℕ × ℕ) :=
  (capLetters ws rail r).filter fun x => decide (InnerLetter ws listOne tsrc r x ∧
    ∀ y ∈ capLetters ws rail r, Linked ws listOne tsrc r x y →
      (capLetters ws rail r).idxOf x ≤ (capLetters ws rail r).idxOf y)

open Classical in
/-- **A cut is a read cap letter on a circle inside the recipe, first on its strand.** -/
theorem mem_circleCutsOf {r : SymPlGH.Record.Direct.Expr} {x : ℕ × ℕ} :
    x ∈ circleCutsOf ws listOne tsrc rail r ↔ x ∈ capLetters ws rail r ∧ InnerLetter ws listOne tsrc r x ∧
      ∀ y ∈ capLetters ws rail r, Linked ws listOne tsrc r x y →
        (capLetters ws rail r).idxOf x ≤ (capLetters ws rail r).idxOf y := by
  unfold circleCutsOf
  rw [List.mem_filter, decide_eq_true_iff]

/-- **Two cuts on one strand are equal.** -/
theorem eq_of_circleCuts_linked {r : SymPlGH.Record.Direct.Expr} {x y : ℕ × ℕ}
    (hx : x ∈ circleCutsOf ws listOne tsrc rail r) (hy : y ∈ circleCutsOf ws listOne tsrc rail r)
    (hxy : Linked ws listOne tsrc r x y) : x = y := by
  obtain ⟨mx, -, fx⟩ := (mem_circleCutsOf ws listOne tsrc rail).mp hx
  obtain ⟨my, -, fy⟩ := (mem_circleCutsOf ws listOne tsrc rail).mp hy
  have h1 := fx y my hxy
  have h2 := fy x mx (Relation.EqvGen.symm _ _ hxy)
  exact (List.idxOf_inj mx).mp (le_antisymm h1 h2)

/-- **Every circle inside a recipe through a read cap letter has a cut**: the read cap letter of its strand first in
the order of the cap words. -/
theorem exists_circleCut {r : SymPlGH.Record.Direct.Expr} {x : ℕ × ℕ} (hx : x ∈ capLetters ws rail r)
    (inner : InnerLetter ws listOne tsrc r x) :
    ∃ y ∈ circleCutsOf ws listOne tsrc rail r, Linked ws listOne tsrc r x y := by
  classical
  have hex : ∃ n, ∃ y ∈ capLetters ws rail r, Linked ws listOne tsrc r x y ∧ (capLetters ws rail r).idxOf y = n :=
    ⟨_, x, hx, Relation.EqvGen.refl _, rfl⟩
  obtain ⟨y, hy, hxy, hn⟩ := Nat.find_spec hex
  refine ⟨y, (mem_circleCutsOf ws listOne tsrc rail).mpr ⟨hy, inner.of_linked ws listOne tsrc hxy, ?_⟩, hxy⟩
  intro z hz hyz
  rw [hn]
  exact Nat.find_min' hex ⟨z, hz, Relation.EqvGen.trans _ _ _ hxy hyz, rfl⟩

/-- A cut is a letter of a cap word of the recipe. -/
theorem address_of_mem_circleCutsOf {r : SymPlGH.Record.Direct.Expr} {x : ℕ × ℕ}
    (hx : x ∈ circleCutsOf ws listOne tsrc rail r) : x.1 ∈ r.addresses :=
  capAddrs_sub r _ ((mem_capLetters ws rail).mp ((mem_circleCutsOf ws listOne tsrc rail).mp hx).1).1

end Expr

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

/-- The cuts of the circles inside an owner; none at a coupon. -/
def nodeCircleCuts (ws : WordProgram) (v : MacroVertex) : List (ℕ × ℕ) :=
  match v.1 with
  | .inl _ => []
  | .inr r => Expr.circleCutsOf ws listOne tsrc rail r

/-- **The cuts of the circles inside the owners of a state** (for Lemma 9.14), owner by owner in node order. -/
def circleCuts (p : MacroState) : List (ℕ × ℕ) := p.1.2.2.flatMap (nodeCircleCuts listOne tsrc rail p.1.1)

/-- **A cut of a circle inside an owner of a state.** -/
def CircleCutAt (p : MacroState) (x : ℕ × ℕ) : Prop := x ∈ circleCuts listOne tsrc rail p

/-- A cut of an owner is a letter of one of its words. -/
theorem address_of_mem_nodeCircleCuts {ws : WordProgram} {v : MacroVertex} {x : ℕ × ℕ}
    (hx : x ∈ nodeCircleCuts listOne tsrc rail ws v) : ∃ r, v.1 = .inr r ∧ x.1 ∈ r.addresses := by
  unfold nodeCircleCuts at hx
  split at hx
  · simp at hx
  · rename_i r hr
    exact ⟨r, hr, Expr.address_of_mem_circleCutsOf ws listOne tsrc rail hx⟩

/-- **Every cut of a state is a letter of its word.** -/
theorem lt_of_mem_circleCuts {p : MacroState} {x : ℕ × ℕ} (hx : x ∈ circleCuts listOne tsrc rail p) :
    x.2 < (p.1.1.word x.1).length := by
  obtain ⟨v, -, hx⟩ := List.mem_flatMap.mp hx
  unfold nodeCircleCuts at hx
  split at hx
  · simp at hx
  · exact ((Expr.mem_capLetters _ _).mp ((Expr.mem_circleCutsOf _ _ _ _).mp hx).1).2.1

/-- An address of an owner is an owner address. -/
theorem mem_ownerAddresses {vs : List MacroVertex} {v : MacroVertex} (hv : v ∈ vs) {r : SymPlGH.Record.Direct.Expr}
    (hr : v.1 = .inr r) {a : ℕ} (ha : a ∈ r.addresses) : a ∈ ownerAddresses vs :=
  List.mem_flatMap.mpr ⟨v, hv, by simp only [hr]; exact ha⟩

/-- Two owners of a list of nodes whose recipes read disjoint addresses and share an address have one recipe. -/
theorem eq_of_ownerAddresses_nodup : ∀ {vs : List MacroVertex}, (ownerAddresses vs).Nodup →
    ∀ {v v' : MacroVertex} {r r' : SymPlGH.Record.Direct.Expr} {a : ℕ}, v ∈ vs → v' ∈ vs → v.1 = .inr r →
      v'.1 = .inr r' → a ∈ r.addresses → a ∈ r'.addresses → r = r'
  | [], _, _, _, _, _, _, hv, _, _, _, _, _ => absurd hv List.not_mem_nil
  | u :: vs, hnd, v, v', r, r', a, hv, hv', hr, hr', ha, ha' => by
      rw [ownerAddresses, List.flatMap_cons] at hnd
      obtain ⟨-, hrest, hdisj⟩ := List.nodup_append.mp hnd
      rcases List.mem_cons.mp hv with h0 | h1
      · subst h0
        rcases List.mem_cons.mp hv' with h0' | h1'
        · subst h0'
          rw [hr] at hr'
          exact Sum.inr.inj hr'
        · exact absurd rfl (hdisj a (by simp only [hr]; exact ha) a (mem_ownerAddresses h1' hr' ha'))
      · rcases List.mem_cons.mp hv' with h0' | h1'
        · subst h0'
          exact absurd rfl (hdisj a (by simp only [hr']; exact ha') a (mem_ownerAddresses h1 hr ha))
        · exact eq_of_ownerAddresses_nodup hrest h1 h1' hr hr' ha ha'

/-- **At a state whose owners read disjoint addresses, a letter of an owner is a cut of the state exactly when it is a
cut of the recipe of the owner** (the respelled state, `respellState_addresses_nodup`). -/
theorem circleCutAt_iff {p : MacroState} (hnd : (ownerAddresses p.1.2.2).Nodup) {v : MacroVertex} (hv : v ∈ p.1.2.2)
    {r : SymPlGH.Record.Direct.Expr} (hr : v.1 = .inr r) {x : ℕ × ℕ} (hx : x.1 ∈ r.addresses) :
    CircleCutAt listOne tsrc rail p x ↔ x ∈ Expr.circleCutsOf p.1.1 listOne tsrc rail r := by
  constructor
  · intro h
    obtain ⟨v', hv', hx'⟩ := List.mem_flatMap.mp h
    obtain ⟨r', hr', ha'⟩ := address_of_mem_nodeCircleCuts listOne tsrc rail hx'
    obtain rfl := eq_of_ownerAddresses_nodup hnd hv hv' hr hr' hx ha'
    unfold nodeCircleCuts at hx'
    simpa only [hr'] using hx'
  · intro h
    exact List.mem_flatMap.mpr ⟨v, hv, by unfold nodeCircleCuts; simp only [hr]; exact h⟩

end SymPlGH.Record.Direct

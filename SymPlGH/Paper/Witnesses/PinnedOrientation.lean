module

public import SymPlGH.Paper.Witnesses.SupportSplit
public import SymPlGH.Paper.Witnesses.PinnedInputs

/-!
# Pinned inputs with shores as bipartite multigraphs

Section 48 and Theorem 4.1 in sorted mode. A pinned plane input
whose shore `s` is proper (the ends of every edge occurrence lie on different
shores) is a bipartite multigraph on the left vertices `{v // s v}` and the
right vertices `{v // ¬ s v}`: every edge has one left end and one right end
(`leftEnd`, `rightEnd`). Pins at left vertices name left colours and pins at
right vertices right colours (`pinsLeft`, `pinsRight`). If every pin names a
colour of the shore of its vertex, the value of a block on the input with
shores is the two-shore sum of `pinned_sorted_formula_of_transport`
(`shorePinnedValue_eq_sideSum`); a pin naming a colour of the other shore
gives value zero (`shorePinnedValue_eq_zero_of_pin`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators

variable {l r : ℕ}

/-! ### The colours of one shore -/

@[simp] theorem isLeftColour_castAdd (x : Fin l) : isLeftColour (Fin.castAdd r x) = true := by
  simp [isLeftColour]

@[simp] theorem isLeftColour_natAdd (y : Fin r) : isLeftColour (Fin.natAdd l y) = false := by
  simp [isLeftColour]

/-- The left colours of the bipartite double are the colours of `Fin l`. -/
def leftColourEquiv : {c : Fin (l + r) // isLeftColour c = true} ≃ Fin l where
  toFun c := Sum.getLeft (finSumFinEquiv.symm c.1) c.2
  invFun x := ⟨Fin.castAdd r x, isLeftColour_castAdd x⟩
  left_inv := by
    rintro ⟨c, hc⟩
    apply Subtype.ext
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective c
    cases y with
    | inl x => simp
    | inr y => simp [isLeftColour] at hc
  right_inv x := by simp

/-- The right colours of the bipartite double are the colours of `Fin r`. -/
def rightColourEquiv : {c : Fin (l + r) // isLeftColour c = false} ≃ Fin r where
  toFun c := Sum.getRight (finSumFinEquiv.symm c.1) (Sum.isLeft_eq_false.mp c.2)
  invFun y := ⟨Fin.natAdd l y, isLeftColour_natAdd y⟩
  left_inv := by
    rintro ⟨c, hc⟩
    apply Subtype.ext
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective c
    cases y with
    | inl x => simp [isLeftColour] at hc
    | inr y => simp
  right_inv y := by simp

/-! ### The two shores of the vertices -/

variable {n m : ℕ} (G : PlanarHom.MultiGraph (Fin n) (Fin m)) (s : Fin n → Bool)

theorem dst_of_src_true (hs : IsProperShore G s) {e : Fin m} (h : s (G.src e) = true) :
    s (G.dst e) = false := by
  have := hs e
  cases h₂ : s (G.dst e) <;> simp_all

theorem dst_of_src_false (hs : IsProperShore G s) {e : Fin m} (h : ¬ s (G.src e) = true) :
    s (G.dst e) = true := by
  have := hs e
  cases h₁ : s (G.src e) <;> cases h₂ : s (G.dst e) <;> simp_all

/-- The left end of an edge occurrence for a proper shore. -/
def leftEnd (hs : IsProperShore G s) (e : Fin m) : {v // s v = true} :=
  if h : s (G.src e) = true then ⟨G.src e, h⟩ else ⟨G.dst e, dst_of_src_false G s hs h⟩

/-- The right end of an edge occurrence for a proper shore. -/
def rightEnd (hs : IsProperShore G s) (e : Fin m) : {v // s v = false} :=
  if h : s (G.src e) = true then ⟨G.dst e, dst_of_src_true G s hs h⟩
  else ⟨G.src e, by simpa using h⟩

/-- The pins at left vertices naming left colours. -/
def pinsLeft (pins : List (Fin n × Fin (l + r))) : List ({v // s v = true} × Fin l) :=
  pins.filterMap fun p => if h : s p.1 = true then
    ((finSumFinEquiv.symm p.2).getLeft?).map fun x => (⟨p.1, h⟩, x) else none

/-- The pins at right vertices naming right colours. -/
def pinsRight (pins : List (Fin n × Fin (l + r))) : List ({v // s v = false} × Fin r) :=
  pins.filterMap fun p => if h : s p.1 = false then
    ((finSumFinEquiv.symm p.2).getRight?).map fun y => (⟨p.1, h⟩, y) else none

/-- A colouring of both shores as a colouring of the vertices by colours of
the bipartite double. -/
def glue (σL : {v // s v = true} → Fin l) (σR : {v // s v = false} → Fin r) (v : Fin n) :
    Fin (l + r) :=
  if h : s v = true then Fin.castAdd r (σL ⟨v, h⟩) else Fin.natAdd l (σR ⟨v, by simpa using h⟩)

theorem glue_left (σL : {v // s v = true} → Fin l) (σR : {v // s v = false} → Fin r)
    (a : {v // s v = true}) : glue s σL σR a.1 = Fin.castAdd r (σL a) := by
  unfold glue
  rw [dite_eq_left a.2]

theorem glue_right (σL : {v // s v = true} → Fin l) (σR : {v // s v = false} → Fin r)
    (b : {v // s v = false}) : glue s σL σR b.1 = Fin.natAdd l (σR b) := by
  unfold glue
  rw [dite_eq_right (by simp [b.2])]

theorem isLeftColour_glue (σL : {v // s v = true} → Fin l) (σR : {v // s v = false} → Fin r)
    (v : Fin n) : isLeftColour (glue s σL σR v) = s v := by
  by_cases h : s v = true
  · rw [glue_left s σL σR ⟨v, h⟩, h, isLeftColour_castAdd]
  · have h' : s v = false := by simpa using h
    rw [glue_right s σL σR ⟨v, h'⟩, h', isLeftColour_natAdd]

/-- Colourings of the two shores are the colourings of the vertices that put
left colours on left vertices and right colours on right vertices. -/
def glueEquiv : (({v // s v = true} → Fin l) × ({v // s v = false} → Fin r)) ≃
    {σ : Fin n → Fin (l + r) // ∀ v, isLeftColour (σ v) = s v} where
  toFun p := ⟨glue s p.1 p.2, isLeftColour_glue s p.1 p.2⟩
  invFun σ := (fun a => leftColourEquiv ⟨σ.1 a.1, (σ.2 a.1).trans a.2⟩,
    fun b => rightColourEquiv ⟨σ.1 b.1, (σ.2 b.1).trans b.2⟩)
  left_inv p := by
    obtain ⟨σL, σR⟩ := p
    refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · change leftColourEquiv ⟨glue s σL σR a.1, _⟩ = σL a
      have e : (⟨glue s σL σR a.1, (isLeftColour_glue s σL σR a.1).trans a.2⟩ :
          {c : Fin (l + r) // isLeftColour c = true}) = leftColourEquiv.symm (σL a) :=
        Subtype.ext (glue_left s σL σR a)
      rw [e]
      exact leftColourEquiv.apply_symm_apply _
    · change rightColourEquiv ⟨glue s σL σR b.1, _⟩ = σR b
      have e : (⟨glue s σL σR b.1, (isLeftColour_glue s σL σR b.1).trans b.2⟩ :
          {c : Fin (l + r) // isLeftColour c = false}) = rightColourEquiv.symm (σR b) :=
        Subtype.ext (glue_right s σL σR b)
      rw [e]
      exact rightColourEquiv.apply_symm_apply _
  right_inv σ := by
    apply Subtype.ext
    funext v
    by_cases h : s v = true
    · refine (glue_left s _ _ ⟨v, h⟩).trans ?_
      exact congrArg Subtype.val (leftColourEquiv.symm_apply_apply ⟨σ.1 v, (σ.2 v).trans h⟩)
    · have h' : s v = false := by simpa using h
      refine (glue_right s _ _ ⟨v, h'⟩).trans ?_
      exact congrArg Subtype.val (rightColourEquiv.symm_apply_apply ⟨σ.1 v, (σ.2 v).trans h'⟩)

/-- The entry of the bipartite double at the two ends of an edge occurrence
is the entry of the block at its left and right ends. -/
theorem symmetricBlock_glue {K : Type} [Zero K] (B : Fin l → Fin r → K) (hs : IsProperShore G s)
    (σL : {v // s v = true} → Fin l) (σR : {v // s v = false} → Fin r) (e : Fin m) :
    SymPlGH.TwoSorted.symmetricBlock B (glue s σL σR (G.src e)) (glue s σL σR (G.dst e)) =
      B (σL (leftEnd G s hs e)) (σR (rightEnd G s hs e)) := by
  unfold leftEnd rightEnd
  by_cases h : s (G.src e) = true
  · rw [dite_eq_left h, dite_eq_left h, glue_left s σL σR ⟨G.src e, h⟩,
      glue_right s σL σR ⟨G.dst e, dst_of_src_true G s hs h⟩]
    exact SymPlGH.TwoSorted.symmetricBlock_left_right B _ _
  · rw [dite_eq_right h, dite_eq_right h, glue_left s σL σR ⟨G.dst e, dst_of_src_false G s hs h⟩,
      glue_right s σL σR ⟨G.src e, by simpa using h⟩, SymPlGH.TwoSorted.symmetricBlock_symmetric]
    exact SymPlGH.TwoSorted.symmetricBlock_left_right B _ _

/-- With every pin naming a colour of the shore of its vertex, a glued
colouring agrees with the pins exactly when its two shores agree with the
pins of their shores. -/
theorem agree_glue_iff (pins : List (Fin n × Fin (l + r)))
    (compatible : ∀ p ∈ pins, isLeftColour p.2 = s p.1)
    (σL : {v // s v = true} → Fin l) (σR : {v // s v = false} → Fin r) :
    (∀ p ∈ pins, glue s σL σR p.1 = p.2) ↔
      (∀ p ∈ pinsLeft s pins, σL p.1 = p.2) ∧ (∀ p ∈ pinsRight s pins, σR p.1 = p.2) := by
  constructor
  · intro h
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨p₀, hp₀, hmap⟩ := List.mem_filterMap.mp hp
      by_cases h₀ : s p₀.1 = true
      · rw [dite_eq_left h₀] at hmap
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hmap
        have e := h p₀ hp₀
        rw [glue_left s σL σR ⟨p₀.1, h₀⟩] at e
        obtain ⟨y, hy⟩ := finSumFinEquiv.surjective p₀.2
        rw [← hy, Equiv.symm_apply_apply] at hx
        cases y with
        | inl x' =>
          simp only [Sum.getLeft?_inl, Option.some.injEq] at hx
          subst hx
          exact Fin.castAdd_injective l r (e.trans (by rw [← hy]; simp))
        | inr y' => simp at hx
      · rw [dite_eq_right h₀] at hmap
        cases hmap
    · obtain ⟨p₀, hp₀, hmap⟩ := List.mem_filterMap.mp hp
      by_cases h₀ : s p₀.1 = false
      · rw [dite_eq_left h₀] at hmap
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hmap
        have e := h p₀ hp₀
        rw [glue_right s σL σR ⟨p₀.1, h₀⟩] at e
        obtain ⟨z, hz⟩ := finSumFinEquiv.surjective p₀.2
        rw [← hz, Equiv.symm_apply_apply] at hy
        cases z with
        | inl x' => simp at hy
        | inr y' =>
          simp only [Sum.getRight?_inr, Option.some.injEq] at hy
          subst hy
          exact Fin.natAdd_injective r l (e.trans (by rw [← hz]; simp))
      · rw [dite_eq_right h₀] at hmap
        cases hmap
  · rintro ⟨hL, hR⟩ p hp
    obtain ⟨y, hy⟩ := finSumFinEquiv.surjective p.2
    cases y with
    | inl x =>
      have h₀ : s p.1 = true := by
        rw [← compatible p hp, ← hy]
        exact isLeftColour_castAdd x
      have hmem : ((⟨p.1, h₀⟩ : {v // s v = true}), x) ∈ pinsLeft s pins := by
        refine List.mem_filterMap.mpr ⟨p, hp, ?_⟩
        rw [dite_eq_left h₀, ← hy, Equiv.symm_apply_apply]
        rfl
      rw [glue_left s σL σR ⟨p.1, h₀⟩, hL _ hmem, ← hy]
      simp
    | inr y =>
      have h₀ : s p.1 = false := by
        rw [← compatible p hp, ← hy]
        exact isLeftColour_natAdd y
      have hmem : ((⟨p.1, h₀⟩ : {v // s v = false}), y) ∈ pinsRight s pins := by
        refine List.mem_filterMap.mpr ⟨p, hp, ?_⟩
        rw [dite_eq_left h₀, ← hy, Equiv.symm_apply_apply]
        rfl
      rw [glue_right s σL σR ⟨p.1, h₀⟩, hR _ hmem, ← hy]
      simp

/-! ### The value of a block on a pinned input with shores -/

/-- **A pinned input with a proper shore as a bipartite multigraph.** If the
shore of a pinned input is proper and every pin names a colour of the shore
of its vertex, the value of a block `B` on it is the sum over the colourings
of the two shores agreeing with the pins of the product over the edge
occurrences of the entry of `B` at the left and the right end. -/
theorem shorePinnedValue_eq_sideSum {K : Type} [Field K] (B : Fin l → Fin r → K)
    (input : PinnedShoreInput l r) (hs : IsProperShore
        (codeGraph input.input.graph input.input.valid) input.shore)
    (compatible : ∀ p ∈ input.input.pins, isLeftColour p.2 = input.shore p.1) :
    shorePinnedValue B input =
      ∑ σL : {v // input.shore v = true} → Fin l, ∑ σR : {v // input.shore v = false} → Fin r,
        if (∀ p ∈ pinsLeft input.shore input.input.pins, σL p.1 = p.2) ∧
            (∀ p ∈ pinsRight input.shore input.input.pins, σR p.1 = p.2) then
          ∏ e, B (σL (leftEnd (codeGraph input.input.graph input.input.valid) input.shore hs e))
            (σR (rightEnd (codeGraph input.input.graph input.input.valid) input.shore hs e))
        else 0 := by
  classical
  have step₁ : shorePinnedValue B input =
      ∑ σ : {σ : Fin input.input.graph.vertices → Fin (l + r) //
          ∀ v, isLeftColour (σ v) = input.shore v},
        if ∀ p ∈ input.input.pins, σ.1 p.1 = p.2 then
          ∏ e, SymPlGH.TwoSorted.symmetricBlock B
              (σ.1 ((codeGraph input.input.graph input.input.valid).src e))
            (σ.1 ((codeGraph input.input.graph input.input.valid).dst e)) else 0 := by
    unfold shorePinnedValue
    refine Eq.trans ?_ (Finset.sum_subtype (Finset.univ.filter
        fun σ : Fin input.input.graph.vertices → Fin (l + r) =>
          ∀ v, isLeftColour (σ v) = input.shore v) (fun σ => by simp)
      (fun σ => if ∀ p ∈ input.input.pins, σ p.1 = p.2 then
        ∏ e, SymPlGH.TwoSorted.symmetricBlock B
            (σ ((codeGraph input.input.graph input.input.valid).src e))
          (σ ((codeGraph input.input.graph input.input.valid).dst e)) else 0))
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> first | rfl | (exfalso; tauto)
  rw [step₁, ← Fintype.sum_equiv (glueEquiv input.shore) _ _ fun p => rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σL _ => Finset.sum_congr rfl fun σR _ => ?_
  exact if_congr (agree_glue_iff input.shore input.input.pins compatible σL σR)
    (Finset.prod_congr rfl fun e _ =>
      symmetricBlock_glue (codeGraph input.input.graph input.input.valid) input.shore B hs σL σR e)
          rfl

/-- A pin naming a colour of the other shore of its vertex gives value zero. -/
theorem shorePinnedValue_eq_zero_of_pin {K : Type} [Field K] (B : Fin l → Fin r → K)
    (input : PinnedShoreInput l r) {p : Fin input.input.graph.vertices × Fin (l + r)}
    (hp : p ∈ input.input.pins) (hne : isLeftColour p.2 ≠ input.shore p.1) :
    shorePinnedValue B input = 0 := by
  classical
  unfold shorePinnedValue
  refine Finset.sum_eq_zero fun σ _ => ?_
  split_ifs with h
  · exact absurd (by rw [← h.1 p hp]; exact h.2 p.1) hne
  · rfl

end SymPlGH.Paper.Witnesses

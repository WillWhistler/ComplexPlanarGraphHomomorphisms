module

public import SymPlGH.Paper.Witnesses.RankOneProgram

/-!
# Pinned one-face evaluation of a rank-one block

Section 48, the case of a Hadamard factor of order one, for a sorted sheet. The public matrix
of a block `B(a, b) = c · α_a · β_b` is its bipartite double on `l + r`
colours. On a connected input a colouring with nonzero weight puts the left
and the right colours on the two sides of a proper two-colouring of the graph,
so the graph is bipartite and there are two orientations (one if the graph has
no vertex). For a fixed orientation the value is the closed form of rank one:
`c ^ |E|` times, at every vertex, the sum of `α_a ^ {deg}` (left side) or
`β_b ^ {deg}` (right side) over the colours compatible with its pins.

* `pinnedValue_sorted_orientation`: one orientation.
* `pinnedValue_sorted_rankOne`, `pinnedValue_sorted_rankOne_of_not_bipartite`:
  the value as the sum over the two orientations, and zero for a graph with
  no proper two-colouring.
* `pinnedSheetEvaluation_sorted_of_rankOne`: pinned one-face evaluation of
  the sorted sheet of a rank-one block.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open scoped BigOperators

/-! ### A sum restricted at every vertex -/

section Restricted

variable {V E C K : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype C] [DecidableEq C]
  [CommSemiring K]

open scoped Classical in
omit [DecidableEq C] in
/-- **Rank one on restricted colourings.** If every colouring that takes at
every vertex `w` a colour allowed at `w` has the edge weights
`M(σ_i, σ_j) = c · u(σ_i) · u(σ_j)`, the sum over those colourings is
`c ^ |E|` times the product over the vertices of the sums of
`u_x ^ {deg w}` over the allowed colours. -/
theorem sum_restricted_rankOne (G : MultiGraph V E) (allowed : V → C → Prop)
    (M : C → C → K) (c : K) (u : C → K)
    (hM : ∀ σ : V → C, (∀ w, allowed w (σ w)) →
      ∀ e, M (σ (G.src e)) (σ (G.dst e)) = c * u (σ (G.src e)) * u (σ (G.dst e))) :
    (∑ σ : V → C, if ∀ w, allowed w (σ w) then ∏ e, M (σ (G.src e)) (σ (G.dst e)) else 0) =
      c ^ Fintype.card E * ∏ w, ∑ x ∈ Finset.univ.filter (allowed w), u x ^ G.degree w := by
  have hterm (σ : V → C) :
      (if ∀ w, allowed w (σ w) then ∏ e, M (σ (G.src e)) (σ (G.dst e)) else 0) =
        c ^ Fintype.card E * ∏ w, (if allowed w (σ w) then (1 : K) else 0) * u
            (σ w) ^ G.degree w := by
    by_cases h : ∀ w, allowed w (σ w)
    · rw [ite_eq_left h, Finset.prod_mul_distrib, MultiGraph.prod_pow_degree G (fun w => u (σ w))]
      have hone : (∏ w, if allowed w (σ w) then (1 : K) else 0) = 1 :=
        Finset.prod_eq_one fun w _ => ite_eq_left (h w)
      rw [hone, one_mul]
      have hc : c ^ Fintype.card E = ∏ _e : E, c := by
        rw [Finset.prod_const, Finset.card_univ]
      rw [hc, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [hM σ h e, mul_assoc]
    · rw [ite_eq_right h]
      obtain ⟨w, hw⟩ := not_forall.mp h
      have hz : (∏ w, (if allowed w (σ w) then (1 : K) else 0) * u (σ w) ^ G.degree w) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ w) (by rw [ite_eq_right hw, zero_mul])
      rw [hz, mul_zero]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  congr 1
  have hlocal : (∏ w, ∑ x ∈ Finset.univ.filter (allowed w), u x ^ G.degree w) =
      ∏ w, ∑ x, (if allowed w x then (1 : K) else 0) * u x ^ G.degree w := by
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [hlocal, Fintype.prod_sum]

end Restricted

/-! ### The bipartite double of a rank-one block -/

variable {l r : ℕ}

/-- The vector of the bipartite double: `α` on the left colours and `β` on
the right colours. -/
def doubleVector {K : Type} (α : Fin l → K) (β : Fin r → K) (i : Fin (l + r)) : K :=
  Sum.elim α β (finSumFinEquiv.symm i)

theorem symmetricBlock_rankOne {K : Type} [CommRing K] (c : K) (α : Fin l → K) (β : Fin r → K)
    (i j : Fin (l + r)) :
    SymPlGH.TwoSorted.symmetricBlock (fun a b => c * α a * β b) i j =
      if isLeftColour i = isLeftColour j then 0
      else c * doubleVector α β i * doubleVector α β j := by
  unfold SymPlGH.TwoSorted.symmetricBlock isLeftColour doubleVector
  generalize finSumFinEquiv.symm i = si
  generalize finSumFinEquiv.symm j = sj
  cases si <;> cases sj <;> simp; ring

/-- The presentation of the bipartite double of a block. -/
abbrev doublePresentation (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K) :
    Presentation (l + r) :=
  (SymPlGH.TwoSorted.unmarkedPresentation F B).symmetricBlockPresentation

open scoped Classical in
/-- The local factor at a vertex `w` of degree `d` on the side `s` (`true`
for the left shore): the sum of `u_x ^ d` over the colours of that side
compatible with the pins at `w`. -/
def sideLocalFactor {K : Type} [CommSemiring K] (input : PinnedFaceInput (l + r))
    (u : Fin (l + r) → K) (w : Fin input.graph.vertices) (d : ℕ) (s : Bool) : K :=
  ∑ x ∈ Finset.univ.filter (fun x => input.Allowed w x ∧ isLeftColour x = s), u x ^ d

/-- The closed form for one orientation `δ` (`true` on the left shore). -/
def sideProduct {K : Type} [CommSemiring K] (input : PinnedFaceInput (l + r)) (c : K)
    (u : Fin (l + r) → K) (δ : Fin input.graph.vertices → Bool) : K :=
  c ^ input.graph.edges.length *
    ∏ w, sideLocalFactor input u w (input.multigraph.degree w) (δ w)

/-- An orientation is proper when every edge joins its two sides. -/
def ProperSides (input : PinnedFaceInput (l + r)) (δ : Fin input.graph.vertices → Bool) :
    Prop :=
  ∀ e, δ (input.multigraph.src e) ≠ δ (input.multigraph.dst e)

open scoped Classical in
/-- **One orientation.** For a proper orientation `δ`, the colourings
agreeing with the pins that put the left colours exactly on `δ` contribute
the closed form `sideProduct δ`. -/
theorem pinnedValue_sorted_orientation (F : ExactFieldPresentation) (c : F.K)
    (α : Fin l → F.K) (β : Fin r → F.K) (input : PinnedFaceInput (l + r))
    (δ : Fin input.graph.vertices → Bool) (hδ : ProperSides input δ) :
    (∑ σ : Fin input.graph.vertices → Fin (l + r),
      if (∀ p ∈ input.pins, σ p.1 = p.2) ∧ ∀ w, isLeftColour (σ w) = δ w then
        ∏ e : Fin input.graph.edges.length,
          SymPlGH.TwoSorted.symmetricBlock (fun a b => c * α a * β b)
            (σ (input.multigraph.src e)) (σ (input.multigraph.dst e))
      else 0) = sideProduct input c (doubleVector α β) δ := by
  have hcond (σ : Fin input.graph.vertices → Fin (l + r)) :
      ((∀ p ∈ input.pins, σ p.1 = p.2) ∧ ∀ w, isLeftColour (σ w) = δ w) ↔
        ∀ w, input.Allowed w (σ w) ∧ isLeftColour (σ w) = δ w := by
    constructor
    · rintro ⟨hp, hs⟩ w
      exact ⟨fun p hpm hw => by rw [← hp p hpm, hw], hs w⟩
    · intro h
      exact ⟨fun p hp => ((h p.1).1 p hp rfl).symm, fun w => (h w).2⟩
  have h := sum_restricted_rankOne input.multigraph
    (fun w x => input.Allowed w x ∧ isLeftColour x = δ w)
    (SymPlGH.TwoSorted.symmetricBlock (fun a b => c * α a * β b)) c (doubleVector α β)
    (fun σ hσ e => by
      rw [symmetricBlock_rankOne, ite_eq_right]
      rw [(hσ _).2, (hσ _).2]
      exact hδ e)
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) (h.trans ?_)
  · by_cases h1 : (∀ p ∈ input.pins, σ p.1 = p.2) ∧ ∀ w, isLeftColour (σ w) = δ w
    · rw [ite_eq_left h1, ite_eq_left ((hcond σ).mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 ((hcond σ).mpr h2))]
  · rw [Fintype.card_fin]
    unfold sideProduct sideLocalFactor
    congr 1
    refine Finset.prod_congr rfl fun w _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp

/-! ### Proper orientations of a connected input -/

/-- On a connected input two proper orientations agree or are opposite. -/
theorem properSides_unique (input : PinnedFaceInput (l + r))
    {δ δ' : Fin input.graph.vertices → Bool}
    (hδ : ProperSides input δ) (hδ' : ProperSides input δ') (w₀ : Fin input.graph.vertices) :
    δ = δ' ∨ δ = fun w => !δ' w := by
  have key : ∀ u v, Relation.EqvGen
      ((codeGraph input.graph input.valid).selectedPair Finset.univ) u v →
      (δ u = δ' u ↔ δ v = δ' v) := by
    intro u v h
    induction h with
    | rel a b hab =>
      obtain ⟨e, _, hs, hd⟩ := hab
      subst hs hd
      have h1 := hδ e
      have h2 := hδ' e
      change δ (codeGraph input.graph input.valid |>.src e) ≠ δ
          (codeGraph input.graph input.valid |>.dst e)
        at h1
      change δ' (codeGraph input.graph input.valid |>.src e) ≠
        δ' (codeGraph input.graph input.valid |>.dst e) at h2
      revert h1 h2
      cases δ (codeGraph input.graph input.valid |>.src e) <;>
        cases δ (codeGraph input.graph input.valid |>.dst e) <;>
        cases δ' (codeGraph input.graph input.valid |>.src e) <;>
        cases δ' (codeGraph input.graph input.valid |>.dst e) <;> simp
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  by_cases h₀ : δ w₀ = δ' w₀
  · left
    funext w
    exact (key w₀ w (input.connected w₀ w)).mp h₀
  · right
    funext w
    have hw : ¬ δ w = δ' w := fun hw => h₀ ((key w₀ w (input.connected w₀ w)).mpr hw)
    cases hd : δ w <;> cases hd' : δ' w <;> simp_all

/-- The sides of a colouring. -/
def colouringSides (input : PinnedFaceInput (l + r))
    (σ : Fin input.graph.vertices → Fin (l + r)) : Fin input.graph.vertices → Bool :=
  fun w => isLeftColour (σ w)

theorem edgeTerm_eq_zero_of_not_proper (F : ExactFieldPresentation) (c : F.K)
    (α : Fin l → F.K) (β : Fin r → F.K) (input : PinnedFaceInput (l + r))
    (σ : Fin input.graph.vertices → Fin (l + r))
        (h : ¬ ProperSides input (colouringSides input σ)) :
    (∏ e : Fin input.graph.edges.length,
      SymPlGH.TwoSorted.symmetricBlock (fun a b => c * α a * β b)
        (σ (input.multigraph.src e)) (σ (input.multigraph.dst e))) = 0 := by
  obtain ⟨e, he⟩ := not_forall.mp h
  apply Finset.prod_eq_zero (Finset.mem_univ e)
  rw [symmetricBlock_rankOne]
  exact ite_eq_left (not_not.mp he)

open scoped Classical in
/-- **Two orientations.** On a connected input with a proper orientation
`δ`, the pinned value of the double of a rank-one block is the sum of the
closed forms of `δ` and of the opposite orientation; with no vertex there is
one orientation. -/
theorem pinnedValue_sorted_rankOne (F : ExactFieldPresentation) (c : F.K)
    (α : Fin l → F.K) (β : Fin r → F.K) (input : PinnedFaceInput (l + r))
    (δ : Fin input.graph.vertices → Bool) (hδ : ProperSides input δ) :
    pinnedValue (doublePresentation F fun a b => c * α a * β b) input =
      sideProduct input c (doubleVector α β) δ +
        if input.graph.vertices = 0 then 0
        else sideProduct input c (doubleVector α β) (fun w => !δ w) := by
  have hδn : ProperSides input (fun w => !δ w) := fun e h => hδ e (by simpa using h)
  have h₁ := pinnedValue_sorted_orientation F c α β input δ hδ
  have h₂ := pinnedValue_sorted_orientation F c α β input _ hδn
  unfold pinnedValue
  change (∑ σ : Fin input.graph.vertices → Fin (l + r),
    if ∀ p ∈ input.pins, σ p.1 = p.2 then
      ∏ e : Fin input.graph.edges.length,
        SymPlGH.TwoSorted.symmetricBlock (fun a b => c * α a * β b)
          (σ (input.multigraph.src e)) (σ (input.multigraph.dst e))
    else 0) = _
  by_cases hn : input.graph.vertices = 0
  · rw [ite_eq_left hn, add_zero, ← h₁]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hs : ∀ w, isLeftColour (σ w) = δ w := fun w => absurd w.isLt (by omega)
    by_cases hP : ∀ p ∈ input.pins, σ p.1 = p.2
    · rw [ite_eq_left hP, ite_eq_left ⟨hP, hs⟩]
    · rw [ite_eq_right hP, ite_eq_right (fun h => hP h.1)]
  · rw [ite_eq_right hn, ← h₁, ← h₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have w₀ : Fin input.graph.vertices := ⟨0, Nat.pos_of_ne_zero hn⟩
    by_cases hp : ProperSides input (colouringSides input σ)
    · rcases properSides_unique input hp hδ w₀ with he | he
      · have hs : ∀ w, isLeftColour (σ w) = δ w := fun w => congrFun he w
        have hs' : ¬ ∀ w, isLeftColour (σ w) = !δ w := fun h =>
          by simpa [hs w₀] using h w₀
        by_cases hP : ∀ p ∈ input.pins, σ p.1 = p.2
        · rw [ite_eq_left hP, ite_eq_left ⟨hP, hs⟩, ite_eq_right (fun h => hs' h.2), add_zero]
        · rw [ite_eq_right hP, ite_eq_right (fun h => hP h.1), ite_eq_right (fun h => hP h.1),
              add_zero]
      · have hs : ∀ w, isLeftColour (σ w) = !δ w := fun w => congrFun he w
        have hs' : ¬ ∀ w, isLeftColour (σ w) = δ w := fun h =>
          by simpa [hs w₀] using h w₀
        by_cases hP : ∀ p ∈ input.pins, σ p.1 = p.2
        · rw [ite_eq_left hP, ite_eq_right (fun h => hs' h.2), ite_eq_left ⟨hP, hs⟩, zero_add]
        · rw [ite_eq_right hP, ite_eq_right (fun h => hP h.1), ite_eq_right (fun h => hP h.1),
              add_zero]
    · rw [edgeTerm_eq_zero_of_not_proper F c α β input σ hp]
      simp

/-- With no proper orientation the pinned value is zero. -/
theorem pinnedValue_sorted_rankOne_of_not_bipartite (F : ExactFieldPresentation) (c : F.K)
    (α : Fin l → F.K) (β : Fin r → F.K) (input : PinnedFaceInput (l + r))
    (h : ∀ δ, ¬ ProperSides input δ) :
    pinnedValue (doublePresentation F fun a b => c * α a * β b) input = 0 := by
  classical
  unfold pinnedValue
  apply Finset.sum_eq_zero
  intro σ _
  have hz := edgeTerm_eq_zero_of_not_proper F c α β input σ (h _)
  split_ifs
  · exact hz
  · rfl

end SymPlGH.Paper.Witnesses

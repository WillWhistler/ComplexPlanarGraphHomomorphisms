module

public import SymPlGH.Paper.Witnesses.PinnedSidesGraph
public import SymPlGH.Paper.Witnesses.PinnedShoresOfDouble
public import SymPlGH.Paper.Witnesses.PinnedAssemblyOrdinary

/-!
# Formula (5) with pins on a pinned input with shores, sorted mode

For a pinned input with a proper shore whose pins name colours of the shores of
their vertices, the pins of the two shores (`pinsLeft`, `pinsRight`) are
consistent when the pins are (`pinsConsistent_pinsLeft`), and the pin of a
left vertex is the left colour of the pin of the input
(`pinOfList_pinsLeft`). The formula of `pinned_sorted_formula_of_character` on
the bipartite multigraph of the shore is then read back on the input itself
(`sorted_complex_closedForm`): the vertex factors are those of
`pinVertexFactor` with the local factor of the shore of each vertex, and the
pinned Ising sums are those of the input.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Structure.SortedLift SymPlGH.Assembly SymPlGH.Paper.Formula
open scoped BigOperators

variable {l r n : ℕ}

/-! ### The pins of the two shores -/

section Pins

variable (s : Fin n → Bool) (pins : List (Fin n × Fin (l + r)))

theorem mem_pinsLeft_iff (a : {v // s v = true}) (x : Fin l) :
    (a, x) ∈ pinsLeft s pins ↔ (a.1, Fin.castAdd r x) ∈ pins := by
  unfold pinsLeft
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, hmap⟩
    by_cases h : s p.1 = true
    · rw [dite_eq_left h] at hmap
      obtain ⟨x', hx', he⟩ := Option.map_eq_some_iff.mp hmap
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨y, hy⟩ := finSumFinEquiv.surjective p.2
      rw [← hy, Equiv.symm_apply_apply] at hx'
      cases y with
      | inl z =>
        simp only [Sum.getLeft?_inl, Option.some.injEq] at hx'
        subst hx'
        have : p = (p.1, Fin.castAdd r z) := Prod.ext rfl (by rw [← hy]; simp)
        rw [this] at hp
        exact hp
      | inr z => simp at hx'
    · rw [dite_eq_right h] at hmap
      cases hmap
  · intro h
    refine ⟨(a.1, Fin.castAdd r x), h, ?_⟩
    simp only [dite_eq_left a.2]
    simp

theorem mem_pinsRight_iff (b : {v // s v = false}) (y : Fin r) :
    (b, y) ∈ pinsRight s pins ↔ (b.1, Fin.natAdd l y) ∈ pins := by
  unfold pinsRight
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, hmap⟩
    by_cases h : s p.1 = false
    · rw [dite_eq_left h] at hmap
      obtain ⟨y', hy', he⟩ := Option.map_eq_some_iff.mp hmap
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨z, hz⟩ := finSumFinEquiv.surjective p.2
      rw [← hz, Equiv.symm_apply_apply] at hy'
      cases z with
      | inl w => simp at hy'
      | inr w =>
        simp only [Sum.getRight?_inr, Option.some.injEq] at hy'
        subst hy'
        have : p = (p.1, Fin.natAdd l w) := Prod.ext rfl (by rw [← hz]; simp)
        rw [this] at hp
        exact hp
    · rw [dite_eq_right h] at hmap
      cases hmap
  · intro h
    refine ⟨(b.1, Fin.natAdd l y), h, ?_⟩
    simp only [dite_eq_left b.2]
    simp

theorem pinsConsistent_pinsLeft (c : PinsConsistent pins) : PinsConsistent (pinsLeft s pins) := by
  rintro ⟨a, x⟩ hp ⟨a', x'⟩ hp' (he : a = a')
  subst he
  have h := c _ ((mem_pinsLeft_iff s pins a x).mp hp) _ ((mem_pinsLeft_iff s pins a x').mp hp') rfl
  exact Fin.castAdd_injective l r h

theorem pinsConsistent_pinsRight (c : PinsConsistent pins) : PinsConsistent (pinsRight s pins) := by
  rintro ⟨b, y⟩ hp ⟨b', y'⟩ hp' (he : b = b')
  subst he
  have h := c _ ((mem_pinsRight_iff s pins b y).mp hp) _
      ((mem_pinsRight_iff s pins b y').mp hp') rfl
  exact Fin.natAdd_injective r l h

/-- For consistent pins, the pin at a vertex is `x` exactly when the list
contains a pin of `x` at the vertex. -/
theorem pinOfList_eq_some_iff {V X : Type} [DecidableEq V] {ps : List (V × X)}
    (c : PinsConsistent ps)
    (v : V) (x : X) : pinOfList ps v = some x ↔ (v, x) ∈ ps := by
  constructor
  · intro h
    obtain ⟨p, hp, h₁, h₂⟩ := pinOfList_mem h
    rw [← h₁, ← h₂]
    exact hp
  · intro h
    cases hv : pinOfList ps v with
    | none => exact absurd rfl ((pinOfList_eq_none_iff ps v).mp hv _ h)
    | some x' =>
      obtain ⟨p, hp, h₁, h₂⟩ := pinOfList_mem hv
      rw [← h₂]
      exact congrArg some (c p hp (v, x) h h₁)

theorem pinOfList_pinsLeft (c : PinsConsistent pins) (compat : ∀ p ∈ pins, isLeftColour p.2 = s p.1)
    (a : {v // s v = true}) :
    pinOfList pins a.1 = (pinOfList (pinsLeft s pins) a).map (Fin.castAdd r) := by
  cases h : pinOfList (pinsLeft s pins) a with
  | some x =>
    rw [Option.map_some, pinOfList_eq_some_iff c]
    exact (mem_pinsLeft_iff s pins a x).mp ((pinOfList_eq_some_iff
        (pinsConsistent_pinsLeft s pins c) a x).mp h)
  | none =>
    rw [Option.map_none, pinOfList_eq_none_iff]
    intro p hp hpa
    obtain ⟨y, hy⟩ := finSumFinEquiv.surjective p.2
    cases y with
    | inl x =>
      have hmem : (a, x) ∈ pinsLeft s pins := (mem_pinsLeft_iff s pins a x).mpr (by
        rw [← hpa]; convert hp using 1; exact Prod.ext rfl (by rw [← hy]; simp))
      exact absurd ((pinOfList_eq_some_iff (pinsConsistent_pinsLeft s pins c) a x).mpr hmem) (by
        rw [h]; simp)
    | inr y =>
      have := compat p hp
      rw [← hy, hpa, a.2] at this
      simp [isLeftColour] at this

theorem pinOfList_pinsRight (c : PinsConsistent pins)
    (compat : ∀ p ∈ pins, isLeftColour p.2 = s p.1)
    (b : {v // s v = false}) :
    pinOfList pins b.1 = (pinOfList (pinsRight s pins) b).map (Fin.natAdd l) := by
  cases h : pinOfList (pinsRight s pins) b with
  | some y =>
    rw [Option.map_some, pinOfList_eq_some_iff c]
    exact (mem_pinsRight_iff s pins b y).mp ((pinOfList_eq_some_iff
        (pinsConsistent_pinsRight s pins c) b y).mp h)
  | none =>
    rw [Option.map_none, pinOfList_eq_none_iff]
    intro p hp hpb
    obtain ⟨z, hz⟩ := finSumFinEquiv.surjective p.2
    cases z with
    | inl x =>
      have := compat p hp
      rw [← hz, hpb, b.2] at this
      simp [isLeftColour] at this
    | inr y =>
      have hmem : (b, y) ∈ pinsRight s pins := (mem_pinsRight_iff s pins b y).mpr (by
        rw [← hpb]; convert hp using 1; exact Prod.ext rfl (by rw [← hz]; simp))
      exact absurd ((pinOfList_eq_some_iff (pinsConsistent_pinsRight s pins c) b y).mpr hmem) (by
        rw [h]; simp)

end Pins

/-! ### Data of the double read from the two shores -/

/-- A function on the colours of the double from one function per shore. -/
def doubleRec {T : Type} (f : Fin l → T) (g : Fin r → T) (c : Fin (l + r)) : T :=
  Sum.elim f g (finSumFinEquiv.symm c)

@[simp] theorem doubleRec_castAdd {T : Type} (f : Fin l → T) (g : Fin r → T) (x : Fin l) :
    doubleRec f g (Fin.castAdd r x) = f x := by
  simp [doubleRec]

@[simp] theorem doubleRec_natAdd {T : Type} (f : Fin l → T) (g : Fin r → T) (y : Fin r) :
    doubleRec f g (Fin.natAdd l y) = g y := by
  simp [doubleRec]


/-! ### The value with shores in the complex numbers -/

theorem map_symmetricBlock {K K' : Type} [Field K] [Field K'] (φ : K →+* K') (B : Fin l → Fin r → K)
    (i j : Fin (l + r)) :
    φ (SymPlGH.TwoSorted.symmetricBlock B i j) =
      SymPlGH.TwoSorted.symmetricBlock (fun x y => φ (B x y)) i j := by
  unfold SymPlGH.TwoSorted.symmetricBlock
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

theorem map_shorePinnedValue {K K' : Type} [Field K] [Field K'] (φ : K →+* K')
    (B : Fin l → Fin r → K)
    (si : PinnedShoreInput l r) :
    φ (shorePinnedValue B si) = shorePinnedValue (fun x y => φ (B x y)) si := by
  unfold shorePinnedValue
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs
  · rw [map_prod]
    exact Finset.prod_congr rfl fun e _ => map_symmetricBlock φ B _ _
  · exact map_zero φ

/-! ### Reading the formula of the bipartite multigraph on the input -/

section Reading

variable (si : PinnedShoreInput l r) (hs : IsProperShore
    (codeGraph si.input.graph si.input.valid) si.shore)
  (compat : ∀ p ∈ si.input.pins, isLeftColour p.2 = si.shore p.1)
  (consistent : PinsConsistent si.input.pins)

include compat consistent

/-- The vertex factors of the bipartite multigraph are the vertex factors of
the input. -/
theorem sides_vertexProduct (RL RR : ℕ → ℂ) (φL θL : Fin l → ℂ) (φR θR : Fin r → ℂ) :
    (∏ v, Sum.elim
        (fun a => sidePinFactor RL φL θL (pinOfList (pinsLeft si.shore si.input.pins) a))
        (fun b => sidePinFactor RR φR θR (pinOfList (pinsRight si.shore si.input.pins) b)) v
        ((sideGraph (leftEnd (codeGraph si.input.graph si.input.valid) si.shore hs)
          (rightEnd (codeGraph si.input.graph si.input.valid) si.shore hs)).degree v)) =
      ∏ w : Fin si.input.graph.vertices, pinVertexFactor
        (doubleRec (fun x => φL x / θL x) (fun y => φR y / θR y))
        (fun d => if si.shore w then RL d else RR d)
        ((si.input.graph.toGraph si.input.valid).degree w)
            (pinColourList si.input.pinPairs w.val) := by
  refine Fintype.prod_equiv (sidesEquiv si.input.graph si.shore) _ _ fun v => ?_
  rcases v with a | b
  · rw [sideGraph_degree_inl si.input.graph si.input.valid si.shore hs a, sidesEquiv_inl,
      pinVertexFactor_eq si.input consistent,
      pinOfList_pinsLeft si.shore si.input.pins consistent compat a]
    simp only [Sum.elim_inl, a.2, ite_true]
    cases pinOfList (pinsLeft si.shore si.input.pins) a with
    | none => rfl
    | some x => simp only [Option.map_some, sidePinFactor, doubleRec_castAdd]
  · rw [sideGraph_degree_inr si.input.graph si.input.valid si.shore hs b, sidesEquiv_inr,
      pinVertexFactor_eq si.input consistent,
      pinOfList_pinsRight si.shore si.input.pins consistent compat b]
    simp only [Sum.elim_inr, b.2, Bool.false_eq_true, ite_false]
    cases pinOfList (pinsRight si.shore si.input.pins) b with
    | none => rfl
    | some y => simp only [Option.map_some, sidePinFactor, doubleRec_natAdd]

/-- The pinned Ising sum of the bipartite multigraph is the pinned Ising sum of
the input. -/
theorem sides_pinnedIsing {K : Type} [Field K] (κ : K) {Ax : Type} (bL bR : ℕ → Ax → Bool) (ν : Ax)
    (wL : Fin l → Bool) (wR : Fin r → Bool) :
    pinnedSiteIsingSum (sideGraph (leftEnd (codeGraph si.input.graph si.input.valid) si.shore hs)
        (rightEnd (codeGraph si.input.graph si.input.valid) si.shore hs)) κ
        (fun v => Sum.elim (fun _ => bL) (fun _ => bR) v
          ((sideGraph (leftEnd (codeGraph si.input.graph si.input.valid) si.shore hs)
            (rightEnd (codeGraph si.input.graph si.input.valid) si.shore hs)).degree v) ν)
        (fun v => Sum.elim (fun a => (pinOfList (pinsLeft si.shore si.input.pins) a).map wL)
          (fun b => (pinOfList (pinsRight si.shore si.input.pins) b).map wR) v) =
      pinnedSiteIsingSum (si.input.graph.toGraph si.input.valid) κ
        (fun v => (if si.shore v then bL else bR)
            ((si.input.graph.toGraph si.input.valid).degree v) ν)
        (fun v => (pinOfList si.input.pins v).map (doubleRec wL wR)) := by
  unfold pinnedSiteIsingSum
  rw [← unaryIsingSum_sideGraph si.input.graph si.input.valid si.shore hs]
  congr 1
  funext v c
  rcases v with a | b
  · dsimp only
    rw [sidesEquiv_inl, sideGraph_degree_inl si.input.graph si.input.valid si.shore hs a,
      pinOfList_pinsLeft si.shore si.input.pins consistent compat a, Option.map_map]
    simp only [a.2, ite_true, Sum.elim_inl, Function.comp_def, doubleRec_castAdd]
  · dsimp only
    rw [sidesEquiv_inr, sideGraph_degree_inr si.input.graph si.input.valid si.shore hs b,
      pinOfList_pinsRight si.shore si.input.pins consistent compat b, Option.map_map]
    simp only [b.2, Bool.false_eq_true, ite_false, Sum.elim_inr, Function.comp_def,
        doubleRec_natAdd]

end Reading

/-! ### The closed form -/

section ClosedForm

variable {U : Type} [CommGroup U] {π : U →* ℚˣ} {γ : U →* ℂˣ}

/-- **The formula of Theorem 4.1 with pins on a pinned input with shores, sorted mode.** For
a proper shore and consistent pins naming colours of the shores of their
vertices, the value of the original block with shores is the edge scalar per
edge, the vertex factors (`pinVertexFactor` with the local factor of the shore
of the vertex), the value of the zero sheet over the colourings of the two
shores agreeing with the recoloured pins, and one pinned Ising sum per bit on
the input. -/
theorem sorted_complex_closedForm (F : ExactFieldPresentation) (A : Fin l → Fin r → F.K)
    (I : SortedLift.Input l r) (k : ℕ) (hk : LiftPower (EdgeProblem.sorted I.F I.B).entry k)
    (G : GridPresentation (I.lift k).entry)
    (inj : Function.Injective π) (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ))
    (hco : ∀ x y, IsPurified π (I.rows.A x y) ∧
      transport π γ (I.rows.A x y) = F.complexEmbedding (A x y))
    (pL : Fin l → {i // G.leftWord i = fun _ => false})
    (hpL : ∀ x, G.leftCore (pL x).1 =
      G.leftCore (Function.surjInv (I.rows.E_surjective k (I.copiesL k)) x))
    (pR : Fin r → {j // G.rightWord j = fun _ => false})
    (hpR : ∀ y, G.rightCore (pR y).1 =
      G.rightCore (Function.surjInv (I.cols.E_surjective k (I.copiesR k)) y))
    (bL bR : ℕ → G.Axis → Bool)
    (hbL : ∀ a s d, classMoment G.leftCore G.leftWord G.leftPhase a s d =
      classMoment G.leftCore G.leftWord G.leftPhase a (fun _ => false) d * wordSign (bL d) s)
    (hbR : ∀ a s d, classMoment G.rightCore G.rightWord G.rightPhase a s d =
      classMoment G.rightCore G.rightWord G.rightPhase a (fun _ => false) d * wordSign (bR d) s)
    (si : PinnedShoreInput l r) (hs : IsProperShore
        (codeGraph si.input.graph si.input.valid) si.shore)
    (compat : ∀ p ∈ si.input.pins, isLeftColour p.2 = si.shore p.1)
    (consistent : PinsConsistent si.input.pins) :
    F.complexEmbedding (shorePinnedValue A si) =
      (transport π γ G.scale / G.scale) ^ si.input.graph.edges.length *
        (∏ w : Fin si.input.graph.vertices, pinVertexFactor
          (doubleRec
            (fun x => G.leftPhase (Function.surjInv (I.rows.E_surjective k (I.copiesL k)) x) *
              (transport π γ (I.rows.w x))⁻¹ / G.leftPhase (pL x).1)
            (fun y => G.rightPhase (Function.surjInv (I.cols.E_surjective k (I.copiesR k)) y) *
              (transport π γ (I.cols.w y))⁻¹ / G.rightPhase (pR y).1))
          (fun d => if si.shore w then shoreFactor π γ I.rows k d else shoreFactor π γ I.cols k d)
          ((si.input.graph.toGraph si.input.valid).degree w)
              (pinColourList si.input.pinPairs w.val)) *
        (∑ σL : {v // si.shore v = true} → {i // G.leftWord i = fun _ => false},
          ∑ σR : {v // si.shore v = false} → {j // G.rightWord j = fun _ => false},
          if (∀ a x, pinOfList (pinsLeft si.shore si.input.pins) a = some x → σL a = pL x) ∧
              (∀ b y, pinOfList (pinsRight si.shore si.input.pins) b = some y → σR b = pR y) then
            ∏ e, (I.lift k).entry (σL (leftEnd (codeGraph si.input.graph si.input.valid) si.shore hs
                e)).1
              (σR (rightEnd (codeGraph si.input.graph si.input.valid) si.shore hs e)).1 else 0) *
        ∏ ν, pinnedSiteIsingSum (si.input.graph.toGraph si.input.valid) (transport π γ (G.axis ν))
          (fun v => (if si.shore v then bL else bR)
              ((si.input.graph.toGraph si.input.valid).degree v) ν)
          (fun v => (pinOfList si.input.pins v).map (doubleRec
            (fun x => G.leftWord (Function.surjInv (I.rows.E_surjective k (I.copiesL k)) x) ν)
            (fun y => G.rightWord (Function.surjInv (I.cols.E_surjective k (I.copiesR k)) y)
                ν))) := by
  rw [map_shorePinnedValue, shorePinnedValue_eq_sideSum _ si hs compat]
  have hf := pinned_sorted_formula_of_character I k hk G inj pos
      (fun x y => F.complexEmbedding (A x y))
    hco pL hpL pR hpR (leftEnd (codeGraph si.input.graph si.input.valid) si.shore hs)
    (rightEnd (codeGraph si.input.graph si.input.valid) si.shore hs)
    (pinsLeft si.shore si.input.pins) (pinsRight si.shore si.input.pins)
    (pinsConsistent_pinsLeft si.shore si.input.pins consistent)
    (pinsConsistent_pinsRight si.shore si.input.pins consistent) bL bR hbL hbR
  convert hf using 1
  · exact Finset.sum_congr rfl fun σL _ => Finset.sum_congr rfl fun σR _ => ite_eq_of_iff Iff.rfl
        rfl rfl
  symm
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) rfl) ?_
  · rw [Fintype.card_fin]
  · exact sides_vertexProduct si hs compat consistent (shoreFactor π γ I.rows k)
        (shoreFactor π γ I.cols k)
      (fun x => G.leftPhase (Function.surjInv (I.rows.E_surjective k (I.copiesL k)) x) *
        (transport π γ (I.rows.w x))⁻¹) (fun x => G.leftPhase (pL x).1)
      (fun y => G.rightPhase (Function.surjInv (I.cols.E_surjective k (I.copiesR k)) y) *
        (transport π γ (I.cols.w y))⁻¹) (fun y => G.rightPhase (pR y).1)
  · exact Finset.prod_congr rfl fun ν _ => sides_pinnedIsing si hs compat consistent
      (transport π γ (G.axis ν)) bL bR ν
      (fun x => G.leftWord (Function.surjInv (I.rows.E_surjective k (I.copiesL k)) x) ν)
      (fun y => G.rightWord (Function.surjInv (I.cols.E_surjective k (I.copiesR k)) y) ν)

end ClosedForm

end SymPlGH.Paper.Witnesses

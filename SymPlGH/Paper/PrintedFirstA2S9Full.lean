module

public import SymPlGH.Paper.PrintedFirstA2S9

/-!
# Lemma 9.7 in full: the diamond of a gadget is a gadget

`lemma_9_7_printed_full` states Lemma 9.7 with clause (i) in full in the nonbipartite kind: when
`T` is the value of a plane gadget of the edge (all edges carrying the edge matrix, scalar `1`),
the physical diamond of `T` is again the value of a plane gadget of the edge, with no scalar.

* `physDiamond_exact`: the physical diamond of the value of a plane gadget is the value of the
  four-cycle with arms of `1, h-1, h-1, 1` edges and the gadget on its chord.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly SymPlGH.TwoSorted
open SymPlGH.Hardness.Sorted.PumpOne PlanarHom.TwoTerminal PlanarHom.MultiGraph
open scoped BigOperators Classical ComplexConjugate Matrix

/-- **The diamond of a gadget is a gadget** (Lemma 9.7(i), nonbipartite kind): the physical
diamond of the value of a plane gadget of the edge is the value of a plane gadget of the edge. -/
theorem physDiamond_exact {q : ℕ} {P : GHStatement.Presentation q} (L : Hardness.Ordinary.OrdLift P)
    {V E : Type} [Fintype V] [Fintype E] (G : TwoTerminal V E) (plane : PlanarEdgeGadget G)
    (W : E → Matrix (Fin q) (Fin q) P.field.K) (hW : ∀ e, W e = Hardness.Ordinary.edge P) :
    ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (G' : TwoTerminal V' E'),
      PlanarEdgeGadget G' ∧ ∃ W' : E' → Matrix (Fin q) (Fin q) P.field.K,
        (∀ e, W' e = Hardness.Ordinary.edge P) ∧
          Hardness.Ordinary.physDiamond P L (coloredSignature G W (fun _ => 1)) =
            coloredSignature G' W' (fun _ => 1) := by
  refine ⟨Bool ⊕ V, OppositeDiamondEdges L.period E, inferInstance, inferInstance,
    expandedOppositeDiamond L.period G, expandedOppositeDiamond_planarEdgeGadget L.period G plane,
    Sum.elim (fun _ => Hardness.Ordinary.edge P) W, ?_, ?_⟩
  · rintro (e | e)
    · rfl
    · exact hW e
  · ext i j
    simp only [Hardness.Ordinary.physDiamond]
    rw [Hardness.Ordinary.coloredSignature_expandedOppositeDiamond]

/-- **Lemma 9.7** (the diamond), in full. As `lemma_9_7_printed`, with the nonbipartite kind of
(i) in full: if `T` is the value of a plane gadget of the edge, its physical diamond is the value
of a plane gadget of the edge; for an actual binary (a unit multiple of such a value) the diamond
is actual; and its entries are the printed sums. -/
theorem lemma_9_7_printed_full :
    (∀ {K : Type} [Field K] {l r : ℕ} {B : Matrix (Fin l) (Fin r) K} {ι : K →+* ℂ}
        (L : PeriodicLift fun x y => ι (B x y)) {h : ℕ}, L.IsPeriod h →
      ∀ {X : (Fin 2 → Fin l ⊕ Fin r) → K}, X ∈ sortedMarkedTensors B ![1, 1] →
        box B 1 1 (h - 1) (h - 1) 1 X ∈ sortedMarkedTensors B ![0, 0] ∧
        ∀ x x' : Fin l, ι (box B 1 1 (h - 1) (h - 1) 1 X ![.inl x, .inl x']) =
          ∑ y, ∑ y', ι (X ![.inr y, .inr y']) * (L.scale ^ (2 * h) *
            (L.core (L.rowClass x) (L.colClass y) * star (L.core (L.rowClass x') (L.colClass y)) *
              star (L.core (L.rowClass x) (L.colClass y')) *
              L.core (L.rowClass x') (L.colClass y')))) ∧
    (∀ {K : Type} [Field K] {l r : ℕ} {B : Matrix (Fin l) (Fin r) K} {ι : K →+* ℂ}
        (L : PeriodicLift fun x y => ι (B x y)) {h : ℕ}, L.IsPeriod h →
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E),
        Nonempty (OrderedBoundaryDrawing G) → ∀ (sort : V → Fin 2),
        (∀ i, h ∣ G.degree (.inl i)) →
        let X := typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf
          (Sum.elim ![1, 1] sort)
        box B 1 1 (h - 1) (h - 1) 1 X ∈ sortedMarkedTensors B ![0, 0] ∧
        ∃ Y : Matrix (Fin L.order) (Fin L.order) ℂ,
          (∀ y y', ι (X ![.inr y, .inr y']) = Y (L.colClass y) (L.colClass y')) ∧
          ∀ x x', ι (box B 1 1 (h - 1) (h - 1) 1 X ![.inl x, .inl x']) =
            (L.colSize : ℂ) ^ 2 * L.scale ^ (2 * h) *
              coreDiamond L.core Y (L.rowClass x) (L.rowClass x')) ∧
    (∀ {q : ℕ} {P : GHStatement.Presentation q} (L : Hardness.Ordinary.OrdLift P)
        {T : Matrix (Fin q) (Fin q) P.field.K},
      (∀ {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.TwoTerminal V E),
        PlanarEdgeGadget G → ∀ W : E → Matrix (Fin q) (Fin q) P.field.K,
        (∀ e, W e = Hardness.Ordinary.edge P) → T = coloredSignature G W (fun _ => 1) →
        ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E')
          (G' : PlanarHom.TwoTerminal V' E'), PlanarEdgeGadget G' ∧
          ∃ W' : E' → Matrix (Fin q) (Fin q) P.field.K, (∀ e, W' e = Hardness.Ordinary.edge P) ∧
            Hardness.Ordinary.physDiamond P L T = coloredSignature G' W' (fun _ => 1)) ∧
      (Hardness.Ordinary.Actual P T →
        Hardness.Ordinary.Actual P (Hardness.Ordinary.physDiamond P L T)) ∧
      (Hardness.Ordinary.Actual P T →
        ∀ x y, P.field.complexEmbedding (Hardness.Ordinary.physDiamond P L T x y) =
          ∑ a, ∑ b, P.field.complexEmbedding (T a b) * (L.scale ^ (2 * L.period) *
            (Hardness.Ordinary.diamW L.core (L.rowClass x) (L.rowClass y) (L.rowClass a) *
              conj (Hardness.Ordinary.diamW L.core (L.rowClass x) (L.rowClass y)
                (L.rowClass b)))))) ∧
    (∀ {q : ℕ} {P : GHStatement.Presentation q} (L : Hardness.Ordinary.OrdLift P)
        {T : Matrix (Fin q) (Fin q) P.field.K},
      T ∈ Hardness.Ordinary.Lib P L 0 0 → ∀ i j : Fin L.order,
        P.field.complexEmbedding
            (Hardness.Ordinary.res P L (Hardness.Ordinary.physDiamond P L T) i j) =
          (L.rowSize : ℂ) ^ 2 * L.scale ^ (2 * L.period) *
            ∑ c, ∑ d, P.field.complexEmbedding (Hardness.Ordinary.res P L T c d) *
              (Hardness.Ordinary.diamW L.core i j c *
                conj (Hardness.Ordinary.diamW L.core i j d))) ∧
    (∀ {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) {X : Matrix n n ℝ},
      (∀ a b, 0 ≤ X a b) → (Hardness.Ordinary.realDiam H X).PosSemidef) ∧
    (∀ {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) {X : Matrix n n ℝ},
      X.PosSemidef → ∀ i j, 0 ≤ Hardness.Ordinary.realDiam H X i j) ∧
    (∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ},
      Hardness.Ordinary.Unimodular H → ∀ (X : Matrix n n ℝ) (i : n),
        Hardness.Ordinary.realDiam H X i i = ∑ c, ∑ d, X c d) ∧
    (∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ},
      Hardness.Ordinary.RowOrth H → Hardness.Ordinary.Unimodular H →
        ∀ (X : Matrix n n ℝ) (i : n),
          ∑ j, Hardness.Ordinary.realDiam H X i j = Fintype.card n * ∑ c, X c c) ∧
    (∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ},
      Hardness.Ordinary.Unimodular H → Hardness.Ordinary.RowOrth H →
        Hardness.Ordinary.ColOrth H → ∀ {X : Matrix n n ℝ}, X.PosSemidef →
        (∀ a b, 0 ≤ X a b) → X ≠ 0 → (∀ a b, X a a ≠ 0 → X b b ≠ 0 → X a a = X b b) →
      (∀ i, ∃ j, Hardness.Ordinary.realDiam H X i j ≠ 0) ∧
      ((∀ i j, Hardness.Ordinary.realDiam H X i j = 0 ∨
          Hardness.Ordinary.realDiam H X i j = ∑ c, ∑ d, X c d) →
        ∃ c : ℝ, 0 < c ∧ ∃ (cls : n → Finset n) (k : ℕ),
          (∀ a b, X a b = if X a a ≠ 0 ∧ b ∈ cls a then c else 0) ∧
          ∀ a, X a a ≠ 0 → a ∈ cls a ∧ (cls a).card = k ∧
            ∀ b ∈ cls a, X b b ≠ 0 ∧ cls b = cls a) ∧
      (∀ lam : ℝ, Hardness.Ordinary.realDiam H X * Hardness.Ordinary.realDiam H X =
          lam • Hardness.Ordinary.realDiam H X →
        (∀ i j, Hardness.Ordinary.realDiam H X i j = 0 ∨
          Hardness.Ordinary.realDiam H X i j = ∑ c, ∑ d, X c d) ∧
          ∃ s : ℝ, X * X = s • X))
    := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := lemma_9_7_printed_core
  refine ⟨c1, c2, fun L => ⟨fun G plane W hW hT => ?_, fun hT => (c3 L hT).1, fun hT => (c3 L hT).2⟩,
    c4, c5, c6, c7, c8, c9⟩
  subst hT
  exact physDiamond_exact L G plane W hW

/-- **Lemma 9.7 (the diamond).** The printed statement: `lemma_9_7_printed_full`. -/
alias lemma_9_7_printed := lemma_9_7_printed_full

end SymPlGH.Paper

end

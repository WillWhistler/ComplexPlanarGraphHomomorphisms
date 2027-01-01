module

public import SymPlGH.Even.Direct.Route.RoutePrefixMoves
public import SymPlGH.Even.Direct.RecipeAnchorsShape

/-!
# No owner of the respelled states of the route reads COPY

Section 14 (an owner recipe has empty source and its ports as target, and
every owner occurrence reads its own copies of the words of its recipe), Section 14 (bare adjacent
COPY nodes are summed at the retirement, a bare node standing alone), Section 14 (the
owners are written from old coupons, vacua of the banks, transports and adjoint products), Lemma 14.37 (the island
owners read island labels and decoders).

COPY is read by no writer of an owner (`ReplayTable.ownerFree_copy`), and the anchor of the route keeps the owners of a
state away from every such label (`RouteAnchor.avoid`). A respelled owner reads the labels of the owner it respells
(`Expr.RespellRel.exists_triple`), so the owners of a respelled state avoid the labels the owners of the state avoid
(`NodesAvoid.respell`), and no coupon of an owner of the respelled state is labelled COPY (`routeNoCopy_respell`,
`routeNoCopy_terminal`). Along the replay of the route the anchor holds at every final state (`routeAnchor_final`), so
no owner of a respelled final state reads COPY (`routeNoCopy_final`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open scoped NumberField BigOperators

/-! ## Owners avoiding a label -/

/-- **No coupon of an owner avoiding a label carries it.** -/
theorem NodesAvoid.triple_ne {l₀ : ℕ} {vs : List MacroVertex} (h : NodesAvoid l₀ vs) :
    ∀ v ∈ vs, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, c.1 ≠ l₀ := by
  intro v hv r hr c hc e
  exact h v hv r hr (by rw [← recipeTriples_fst, ← e]; exact List.mem_map_of_mem hc)

/-- **The respelled owners avoid the labels the owners avoid** (Lemma 14.34): a respelled owner reads the labels of the
coupons of the owner it respells. -/
theorem NodesAvoid.respell {l₀ : ℕ} {p : MacroState} (h : NodesAvoid l₀ p.1.2.2)
    (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length) : NodesAvoid l₀ (respellState p).1.2.2 := by
  intro v' hv' r' hr' hl
  obtain ⟨v, hv, -, ⟨l, hl', hvv⟩ | ⟨recipe, r'', hr, hr'', hrel, -⟩⟩ :=
    exists_rel_of_mem_right (respellState_nodes p hwf) v' hv'
  · rw [hvv, hl'] at hr'
    exact absurd hr' Sum.inl_ne_inr
  · rw [hr''] at hr'
    obtain rfl := Sum.inr.inj hr'
    rw [← recipeTriples_fst] at hl
    obtain ⟨c', hc', e⟩ := List.mem_map.mp hl
    obtain ⟨c, hc, h1, -⟩ := Expr.RespellRel.exists_triple recipe r'' hrel c' hc'
    exact h v hv recipe hr (by rw [← recipeTriples_fst]; exact List.mem_map.mpr ⟨c, hc, h1.trans e⟩)

/-! ## The route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {kG d : ℕ}

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- **No owner of a respelled state of the route reads COPY** (Lemma 14.37):
at a state with the anchor of the route whose owner recipes read words of its program, no coupon of an owner of the
respelled state is labelled COPY, COPY being read by no writer of an owner. -/
theorem routeNoCopy_respell {p : MacroState} (hA : RouteAnchor X p)
    (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      c.1 ≠ (routeTable X (routeTyping X)).L.copy :=
  ((hA.avoid _ (routeTable X (routeTyping X)).ownerFree_copy).respell hwf).triple_ne

/-- **No owner of the respelled terminal state of the route reads COPY** (Lemma 14.34), at a terminal state with the
anchor of the route. -/
theorem routeNoCopy_terminal {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hA : RouteAnchor X p) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      c.1 ≠ (routeTable X (routeTyping X)).L.copy :=
  routeNoCopy_respell X hA hT.wellFormed.recipes

end Route

end SymPlGH.Record.Direct

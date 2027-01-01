module

public import SymPlGH.Decision.Branch.AllEven
public import SymPlGH.Evaluation.Parity.OpenQuery
public import SymPlGH.Evaluation.Parity.OpenLeafClass
public import SymPlGH.Evaluation.Parity.EvenValue
public import SymPlGH.FiniteType.DegreeTensors
public import SymPlGH.Problem.Ordered.OrderedBoundaryAdjacentEdge

/-!
# The reverse FRT implication of (Section 16)

Lemma 45.1 and Theorem 16.8: for the reverse implication of finite type, take connected
ordinary gadgets with two distinct marks of degree `L`. Either an inner odd
degree gives zero or the graph is Eulerian. The same construction gives its
open class tensor since the marked sectors are on the white exterior. Pull
back at both marks, where `β_x^L = 1`. Sorted finite type therefore gives
finitely many physical rays at this test, which suffices by Theorem 7.1.

* An inner vertex of odd degree gives a zero ordinary table
  (`classTwoMark_eq_zero_of_odd`), related to any sorted tensor by the constant
  `0`.
* Otherwise one or two edges between the two marks, drawn along the boundary
  (`OrderedBoundaryDrawing.addAdjacentEdge`), make every degree even and
  multiply the class tensor by a power of the core entry at the marks, a root
  of unity (`classTwoMark_withMarkEdge`). The open face comparison
  (`exists_openFaceQuery`) and the leaf rule (`exists_rowTensor_of_blockQuery`)
  give a sorted tensor at two row-shore marks equal to the class tensor up to a
  nonzero constant and roots of unity (`exists_rowTensor_of_euler`).
* `openRowComparison_allEven` is the open comparison and
  `allEvenSortedReverse` the reverse implication, with no remaining
  hypothesis.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Branch

open SymPlGH.Assembly SymPlGH.Hardness.Ordinary SymPlGH.Evaluation.Parity SymPlGH.FiniteType
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.ProjectingSpider SymPlGH
open scoped Matrix BigOperators

variable {q : ℕ} {P : Presentation q} (L : OrdLift P)

/-- An edge between the two marks multiplies the class tensor by the core
entry at the marks. -/
theorem classTwoMark_withMarkEdge {V E : Type} [Fintype V] [Fintype E]
    (Gr : PlanarHom.MultiGraph (Fin 2 ⊕ V) E) (pin : Fin 2 → Fin L.order) :
    classTwoMark L (Gr.withEdge (.inl 0) (.inl 1)) pin = L.core (pin 0) (pin 1) * classTwoMark L Gr pin := by
  unfold classTwoMark
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have deg (v : V) : (Gr.withEdge (.inl 0) (.inl 1)).degree (.inr v) = Gr.degree (.inr v) := by
    rw [degree_withEdge]
    simp
  simp only [deg, Fintype.prod_sum_type, Finset.univ_unique, Finset.prod_singleton]
  simp only [PlanarHom.MultiGraph.withEdge, Sum.elim_inl, Sum.elim_inr]
  ring

/-- Adding an edge keeps a graph connected. -/
theorem graphConnected_withEdge {V E : Type} [Fintype V] (Gr : PlanarHom.MultiGraph V E)
    (conn : GraphConnected Gr) (u v : V) : GraphConnected (Gr.withEdge u v) := fun a b =>
  Relation.EqvGen.mono (fun _ _ ⟨e, h1, h2⟩ => ⟨Sum.inl e, h1, h2⟩) a b (conn a b)

/-- **The Eulerian case** (for Theorem 16.8): the class tensor of a connected two-mark
graph with an ordered boundary drawing, even degrees and an edge between the
marks is a sorted tensor at two row-shore marks up to a nonzero constant and
roots of unity. -/
theorem exists_rowTensor_of_euler (hdiag : ∀ a, L.core a a = 1) (h2 : 2 ≤ L.order)
    (G : Matrix (Fin L.order) (Fin L.order) ℂ) (μ : ℂ) (F : ExactFieldPresentation)
    (B : Fin q → Fin L.order → F.K) (hμ : μ ≠ 0) (hGu : Gᴴ * G = 1) (hcol : ∀ r, ∑ c, G c r = 1)
    (tri : TriangleLaw L.core G)
    (hB : ∀ x α, F.complexEmbedding (B x α) = μ * L.rowPhase x ^ 2 * G (L.rowClass x) α)
    (sheet : PeriodicLift fun x y => F.complexEmbedding (B x y))
    {V E : Type} [Fintype V] [Fintype E] (Γ : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)
    (D : OrderedBoundaryDrawing Γ) (conn : GraphConnected Γ) (even : ∀ u, Even (Γ.degree u)) (e₀ : E)
    (hsrc : Γ.src e₀ = .inl 0) (hdst : Γ.dst e₀ = .inl 1) :
    ∃ f ∈ rowTensors (Matrix.of B) 2, ∃ κ : ℂ, κ ≠ 0 ∧ ∃ A : (Fin 2 → Fin q) → ℂ,
      (∀ x, A x ^ L.period = 1) ∧
      ∀ x, F.complexEmbedding (f fun i => Sum.inl (x i)) = κ * A x * classTwoMark L Γ (L.rowClass ∘ x) := by
  obtain ⟨X, -⟩ := exists_reverseSpiderData L hdiag h2 G μ F B hμ hGu hcol tri hB sheet
  obtain ⟨query, ports, paid, κ₁, hκ₁, ordered, hpaid, hpp, hval⟩ :=
    exists_openFaceQuery L X Γ D conn even e₀ hsrc hdst
  obtain ⟨f, hf, κ₃, hκ₃, A, hA, hf₃⟩ := exists_rowTensor_of_blockQuery L query ports F B μ hμ G
    (rowSum_of_unitary G hGu hcol) hB X.P.scale X.P.scale_ne_zero paid ordered hpaid hpp
  refine ⟨f, hf, κ₃ / κ₁, div_ne_zero hκ₃ hκ₁, A, hA, fun x => ?_⟩
  rw [hf₃, hval]
  field_simp

/-- From the class tensor of the graph with `k` added mark edges to the
comparison of the ordinary table. -/
theorem comparison_of_markEdges (hdiag : ∀ a, L.core a a = 1) (h2 : 2 ≤ L.order)
    (G : Matrix (Fin L.order) (Fin L.order) ℂ) (μ : ℂ) (F : ExactFieldPresentation)
    (B : Fin q → Fin L.order → F.K) (hμ : μ ≠ 0) (hGu : Gᴴ * G = 1) (hcol : ∀ r, ∑ c, G c r = 1)
    (tri : TriangleLaw L.core G)
    (hB : ∀ x α, F.complexEmbedding (B x α) = μ * L.rowPhase x ^ 2 * G (L.rowClass x) α)
    (sheet : PeriodicLift fun x y => F.complexEmbedding (B x y))
    {V E : Type} [Fintype V] [Fintype E] (Gr : PlanarHom.MultiGraph (Fin 2 ⊕ V) E) (h : ℕ)
    (hdeg : ∀ i, Gr.degree (.inl i) = h)
    {E' : Type} [Fintype E'] (Γ : PlanarHom.MultiGraph (Fin 2 ⊕ V) E') (k : ℕ)
    (D : OrderedBoundaryDrawing Γ) (conn : GraphConnected Γ) (even : ∀ u, Even (Γ.degree u)) (e₀ : E')
    (hsrc : Γ.src e₀ = .inl 0) (hdst : Γ.dst e₀ = .inl 1)
    (rel : ∀ pin, classTwoMark L Γ pin = L.core (pin 0) (pin 1) ^ k * classTwoMark L Gr pin) :
    ∃ f ∈ rowTensors (Matrix.of B) 2, ∃ (κ₁ κ₂ : ℂ) (N : ℕ) (A A' : Fin q × Fin q → ℂ),
      0 < N ∧ κ₁ ≠ 0 ∧ (∀ p, A p ^ N = 1) ∧ (∀ p, A' p ^ N = 1) ∧
      ∀ p : Fin q × Fin q,
        A' p * (κ₁ * P.field.complexEmbedding
          (boundaryGraphValue Gr (fun _ => Matrix.of P.interaction.table) (fun _ => 1) ![p.1, p.2])) =
        κ₂ * A p * F.complexEmbedding (f ![Sum.inl p.1, Sum.inl p.2]) := by
  obtain ⟨f, hf, κ, hκ, A₃, hA₃, hf₃⟩ :=
    exists_rowTensor_of_euler L hdiag h2 G μ F B hμ hGu hcol tri hB sheet Γ D conn even e₀ hsrc hdst
  have hβ (x : Fin q) : L.rowPhase x ^ L.period = 1 := L.toPeriodicLift.rowPhase_pow_period x
  have hβ0 (x : Fin q) : L.rowPhase x ≠ 0 := fun z => by
    have := hβ x
    rw [z, zero_pow L.toPeriodicLift.period_pos.ne'] at this
    exact zero_ne_one this
  refine ⟨f, hf, κ, L.scale ^ Fintype.card E, L.period, fun _ => 1,
    fun p => A₃ ![p.1, p.2] * L.core (L.rowClass p.1) (L.rowClass p.2) ^ k *
      ((L.rowPhase p.1 * L.rowPhase p.2) ^ h)⁻¹,
    L.toPeriodicLift.period_pos, hκ, fun _ => one_pow _, fun p => ?_, fun p => ?_⟩
  · rw [mul_pow, mul_pow, hA₃, ← pow_mul, mul_comm k, pow_mul, L.toPeriodicLift.core_pow_period, one_pow,
      inv_pow, ← pow_mul, mul_comm h, pow_mul, mul_pow, hβ, hβ]
    simp
  · have arg : (![Sum.inl p.1, Sum.inl p.2] : Fin 2 → Fin q ⊕ Fin L.order) =
        fun i => Sum.inl (![p.1, p.2] i) := by
      funext i
      fin_cases i <;> rfl
    rw [arg, hf₃, rel, ordinary_eq_classTwoMark L]
    have cls : (L.rowClass ∘ ![p.1, p.2]) 0 = L.rowClass p.1 ∧ (L.rowClass ∘ ![p.1, p.2]) 1 = L.rowClass p.2 :=
      ⟨rfl, rfl⟩
    rw [cls.1, cls.2]
    simp only [hdeg, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hne : (L.rowPhase p.1 * L.rowPhase p.2) ^ h ≠ 0 := pow_ne_zero _ (mul_ne_zero (hβ0 _) (hβ0 _))
    field_simp
    ring

/-- **The open comparison of Lemma 45.1** at every all-even ordinary lift and every
sorted sheet `B(x, α) = μ β_x² G(i(x), α)`. -/
theorem openRowComparison_allEven (hdiag : ∀ a, L.core a a = 1) (h2 : 2 ≤ L.order)
    (hodd : OddMomentsVanish L) (G : Matrix (Fin L.order) (Fin L.order) ℂ) (μ : ℂ)
    (F : ExactFieldPresentation) (B : Fin q → Fin L.order → F.K) (hμ : μ ≠ 0) (hGu : Gᴴ * G = 1)
    (hcol : ∀ r, ∑ c, G c r = 1) (tri : TriangleLaw L.core G)
    (hB : ∀ x α, F.complexEmbedding (B x α) = μ * L.rowPhase x ^ 2 * G (L.rowClass x) α)
    (sheet : PeriodicLift fun x y => F.complexEmbedding (B x y)) :
    OpenRowComparison P F B := by
  intro V E _ _ Gr h hD hconn hdeg
  obtain ⟨D⟩ := hD
  by_cases odd : ∃ v, Odd (Gr.degree (.inr v))
  · obtain ⟨v, hv⟩ := odd
    refine ⟨typedBoundaryGraphValue Gr (fun _ => doubleTable (Matrix.of B)) shoreOf
      (Sum.elim (fun _ => 0) (fun _ => 0)), ⟨V, E, inferInstance, inferInstance, Gr, ⟨D⟩, fun _ => 0, rfl⟩,
      1, 0, 1, fun _ => 1, fun _ => 1, one_pos, one_ne_zero, fun _ => one_pow _, fun _ => one_pow _,
      fun p => ?_⟩
    rw [ordinary_eq_classTwoMark L, classTwoMark_eq_zero_of_odd L hodd Gr hv]
    simp
  have inner (v : V) : Even (Gr.degree (.inr v)) := Nat.not_odd_iff_even.mp fun h => odd ⟨v, h⟩
  rcases Nat.even_or_odd h with he | ho
  · -- two edges between the marks
    let Γ := (Gr.withEdge (.inl 0) (.inl 1)).withEdge (.inl 0) (.inl 1)
    have D₂ : OrderedBoundaryDrawing Γ := (D.addAdjacentEdge 0).addAdjacentEdge 0
    have even : ∀ u, Even (Γ.degree u) := by
      rintro (i | v)
      · rw [degree_withEdge, degree_withEdge, hdeg]
        fin_cases i <;> simpa [add_assoc] using he.add even_two
      · rw [degree_withEdge, degree_withEdge]
        simpa using inner v
    refine comparison_of_markEdges L hdiag h2 G μ F B hμ hGu hcol tri hB sheet Gr h hdeg Γ 2 D₂
      (graphConnected_withEdge _ (graphConnected_withEdge _ hconn _ _) _ _) even (Sum.inr ()) rfl rfl
      fun pin => ?_
    rw [classTwoMark_withMarkEdge, classTwoMark_withMarkEdge]
    ring
  · -- one edge between the marks
    let Γ := Gr.withEdge (.inl 0) (.inl 1)
    have D₁ : OrderedBoundaryDrawing Γ := D.addAdjacentEdge 0
    have even : ∀ u, Even (Γ.degree u) := by
      rintro (i | v)
      · rw [degree_withEdge, hdeg]
        fin_cases i <;> simpa [Nat.even_add_one] using ho
      · rw [degree_withEdge]
        simpa using inner v
    refine comparison_of_markEdges L hdiag h2 G μ F B hμ hGu hcol tri hB sheet Gr h hdeg Γ 1 D₁
      (graphConnected_withEdge _ hconn _ _) even (Sum.inr ()) rfl rfl fun pin => ?_
    rw [classTwoMark_withMarkEdge, pow_one]

/-- **The reverse FRT implication of Theorem 16.8**: sorted FRT gives ordinary FRT in
the all-even case. -/
theorem allEvenSortedReverse : AllEvenSortedReverse := by
  intro q P L hdiag h2 hodd G μ F B hμ hGu hcol tri hB hsheet sfrt
  obtain ⟨sheet⟩ := hsheet
  exact ordinaryFRT_of_openRowComparison P ⟨L⟩ (ordinary_sheet_pos P L) F B sfrt
    (openRowComparison_allEven L hdiag h2 hodd G μ F B hμ hGu hcol tri hB sheet)

end SymPlGH.Decision.Branch

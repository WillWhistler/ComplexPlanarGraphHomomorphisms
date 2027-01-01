module

public import SymPlGH.Evaluation.Parity.SortedFRT
public import SymPlGH.Evaluation.Parity.Moments
public import SymPlGH.FiniteType.SheetCriterion

/-!
# Ordinary two-mark tables on classes, and the reverse comparison

See Theorem 16.8: for the reverse implication take connected
ordinary gadgets with two distinct marks of degree `L`; either an inner odd
degree gives zero or the graph is Eulerian.

* `ordinary_eq_classTwoMark`: the physical two-mark table of an ordinary lift
  is `c^{|E|} β_x^{d_0} β_y^{d_1}` times the class tensor `classTwoMark`, with
  the moment `W(deg v)` at every inner vertex (Lemma 6.1, pullback at the marks).
* `classTwoMark_eq_zero_of_odd`: an inner vertex of odd degree gives zero when
  the odd moments vanish.
* `rowTensor_hasTorsionRatios`: sorted FRT gives torsion ratios of every sorted
  tensor at two row-shore marks (parallel powers, Lemma 2.1).
* `OpenRowComparison` and `ordinaryFRT_of_openRowComparison`: an ordinary
  two-mark table of a connected graph with cofacial marks of equal degree that
  equals a sorted two-row-mark tensor up to a nonzero constant and roots of
  unity, for every such graph, transfers sorted FRT to ordinary FRT by the
  boundary criterion of Lemma 2.1.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarHom SymPlGH PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly
open SymPlGH.Hardness.Ordinary SymPlGH.FiniteType
open scoped BigOperators Classical Matrix

section Regroup

variable {V : Type} [Fintype V] [DecidableEq V] {C n : Type} [Fintype C] [Fintype n] [DecidableEq n]

/-- Summing colours inside classes: a function of the class map times a
product of vertex factors sums to class moments. -/
theorem sum_regroup_classes (cls : C → n) (g : V → C → ℂ) (F : (V → n) → ℂ) :
    (∑ col : V → C, (∏ v, g v (col v)) * F (cls ∘ col)) =
      ∑ a : V → n, (∏ v, ∑ x, if cls x = a v then g v x else 0) * F a := by
  have expand (a : V → n) : (∏ v, ∑ x, if cls x = a v then g v x else 0) =
      ∑ col : V → C, ∏ v, (if cls (col v) = a v then g v (col v) else 0) :=
    Fintype.prod_sum (fun v x => if cls x = a v then g v x else 0)
  simp only [expand, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [Finset.sum_eq_single (cls ∘ col)]
  · congr 1
    exact Finset.prod_congr rfl fun v _ => by simp
  · intro a _ ha
    obtain ⟨v, hv⟩ := Function.ne_iff.mp ha
    have hv' : cls (col v) ≠ a v := fun h => hv (by simpa using h.symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right_iff.mpr fun h => absurd h hv'), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Regroup

variable {q : ℕ} {P : Presentation q} (L : OrdLift P)

/-- The class tensor of a two-mark graph: the moment `W(deg v)` at every
inner vertex and the core on every edge (Lemma 6.1). -/
def classTwoMark {V E : Type} [Fintype V] [Fintype E] (Gr : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)
    (pin : Fin 2 → Fin L.order) : ℂ :=
  ∑ a : V → Fin L.order, (∏ v, liftMoment L (a v) (Gr.degree (.inr v))) *
    ∏ e, L.core (Sum.elim pin a (Gr.src e)) (Sum.elim pin a (Gr.dst e))

/-- **The ordinary two-mark table on classes** (for Theorem 16.8): the physical table is
the class tensor pulled back along the class map, times `c^{|E|}` and the
phases of the marks to their degrees. -/
theorem ordinary_eq_classTwoMark {V E : Type} [Fintype V] [Fintype E]
    (Gr : PlanarHom.MultiGraph (Fin 2 ⊕ V) E) (pins : Fin 2 → Fin q) :
    P.field.complexEmbedding
        (boundaryGraphValue Gr (fun _ => Matrix.of P.interaction.table) (fun _ => 1) pins) =
      L.scale ^ Fintype.card E * (∏ i, L.rowPhase (pins i) ^ Gr.degree (.inl i)) *
        classTwoMark L Gr (L.rowClass ∘ pins) := by
  unfold boundaryGraphValue classTwoMark
  simp only [Finset.prod_const_one, one_mul, map_sum, map_prod, Matrix.of_apply]
  have edge (col : V → Fin q) (e : E) :
      P.field.complexEmbedding (P.interaction.table (Sum.elim pins col (Gr.src e))
        (Sum.elim pins col (Gr.dst e))) =
      L.scale * (L.rowPhase (Sum.elim pins col (Gr.src e)) * L.rowPhase (Sum.elim pins col (Gr.dst e))) *
        L.core (L.rowClass (Sum.elim pins col (Gr.src e))) (L.rowClass (Sum.elim pins col (Gr.dst e))) := by
    rw [ordinary_entry L]
    unfold physicalEdge
    ring
  have term (col : V → Fin q) :
      (∏ e, P.field.complexEmbedding (P.interaction.table (Sum.elim pins col (Gr.src e))
        (Sum.elim pins col (Gr.dst e)))) =
      L.scale ^ Fintype.card E * (∏ i, L.rowPhase (pins i) ^ Gr.degree (.inl i)) *
        ((∏ v, L.rowPhase (col v) ^ Gr.degree (.inr v)) *
          ∏ e, L.core (Sum.elim (L.rowClass ∘ pins) (L.rowClass ∘ col) (Gr.src e))
            (Sum.elim (L.rowClass ∘ pins) (L.rowClass ∘ col) (Gr.dst e))) := by
    have hβ := MultiGraph.prod_pow_degree Gr (fun u => L.rowPhase (Sum.elim pins col u))
    rw [Fintype.prod_sum_type] at hβ
    have cls (u : Fin 2 ⊕ V) : L.rowClass (Sum.elim pins col u) =
        Sum.elim (L.rowClass ∘ pins) (L.rowClass ∘ col) u := by
      rcases u with i | v <;> rfl
    rw [Finset.prod_congr rfl fun e _ => edge col e, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, ← hβ]
    simp only [Sum.elim_inl, Sum.elim_inr, cls]
    ring
  simp only [term, ← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  have := sum_regroup_classes L.rowClass (fun v x => L.rowPhase x ^ Gr.degree (.inr v))
    (fun a => ∏ e, L.core (Sum.elim (L.rowClass ∘ pins) a (Gr.src e))
      (Sum.elim (L.rowClass ∘ pins) a (Gr.dst e)))
  exact this

/-- **An inner vertex of odd degree gives zero** (Lemma 16.1) when the odd
moments vanish. -/
theorem classTwoMark_eq_zero_of_odd (hodd : OddMomentsVanish L) {V E : Type} [Fintype V] [Fintype E]
    (Gr : PlanarHom.MultiGraph (Fin 2 ⊕ V) E) {v : V} (hv : Odd (Gr.degree (.inr v)))
    (pin : Fin 2 → Fin L.order) : classTwoMark L Gr pin = 0 := by
  unfold classTwoMark
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ v) (hodd (a v) _ hv), zero_mul]

end SymPlGH.Evaluation.Parity

namespace SymPlGH.Evaluation.Parity

open PlanarHom SymPlGH PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly
open SymPlGH.Hardness.Ordinary SymPlGH.FiniteType
open scoped BigOperators Classical Matrix

/-- **Torsion ratios of sorted tensors at two row-shore marks** under sorted
FRT (parallel powers, Lemma 2.1). -/
theorem rowTensor_hasTorsionRatios {L R K : Type} [Fintype L] [Fintype R] [Field K]
    (B : Matrix L R K) (frt : SortedFRT B) {f : (Fin 2 → L ⊕ R) → K} (hf : f ∈ rowTensors B 2) :
    HasTorsionRatios fun p : L × L => f ![Sum.inl p.1, Sum.inl p.2] := by
  have flat : HasTorsionRatios f :=
    hasTorsionRatios_of_finite_powerRays f
      (((sortedFRT_iff_distinct B).mp frt 2 (fun _ => 0)).subset
        (Set.image_mono (Set.range_subset_iff.mpr fun j => rowTensors_pow B hf j)))
  intro i j hi hj
  exact flat _ _ hi hj

/-- **The open comparison of Section 16 at row-shore marks**: every ordinary
two-mark table of a connected graph with two distinct cofacial marks of equal
degree is, up to a nonzero constant on the ordinary side and roots of unity
at the marks, a sorted tensor at two row-shore marks. Tables with an inner
odd degree are zero and are related with the constant `0` on the sorted
side. -/
def OpenRowComparison {q : ℕ} (P : Presentation q) (F : ExactFieldPresentation) {r : ℕ}
    (B : Fin q → Fin r → F.K) : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (Gr : PlanarHom.MultiGraph (Fin 2 ⊕ V) E) (h : ℕ),
    Nonempty (OrderedBoundaryDrawing Gr) → GraphConnected Gr → (∀ i, Gr.degree (.inl i) = h) →
      ∃ f ∈ rowTensors (Matrix.of B) 2, ∃ (κ₁ κ₂ : ℂ) (N : ℕ) (A A' : Fin q × Fin q → ℂ),
        0 < N ∧ κ₁ ≠ 0 ∧ (∀ p, A p ^ N = 1) ∧ (∀ p, A' p ^ N = 1) ∧
        ∀ p : Fin q × Fin q,
          A' p * (κ₁ * P.field.complexEmbedding
            (boundaryGraphValue Gr (fun _ => Matrix.of P.interaction.table) (fun _ => 1) ![p.1, p.2])) =
          κ₂ * A p * F.complexEmbedding (f ![Sum.inl p.1, Sum.inl p.2])

/-- **Sorted FRT gives ordinary FRT under the open comparison** (for Theorem 16.8). -/
theorem ordinaryFRT_of_openRowComparison {q : ℕ} (P : Presentation q)
    (hsheet : (EdgeProblem.ordinary P).IsSheet) (hq : 0 < q) (F : ExactFieldPresentation) {r : ℕ}
    (B : Fin q → Fin r → F.K) (sfrt : (EdgeProblem.sorted F B).FRT)
    (cb : OpenRowComparison P F B) : (EdgeProblem.ordinary P).FRT := by
  rw [EdgeProblem.ordinary_frt_iff_exactFlat P hsheet hq]
  rintro t ⟨V, E, _, _, Gr, hD, hconn, hdeg, rfl⟩
  obtain ⟨f, hf, κ₁, κ₂, N, A, A', hN, hκ, hA, hA', heq⟩ := cb V E Gr _ hD hconn hdeg
  have flat := rowTensor_hasTorsionRatios (Matrix.of B) sfrt hf
  have flatC := hasTorsionRatios_map_comp F.complexEmbedding flat id
  refine hasTorsionRatios_of_map P.field.complexEmbedding
    (hasTorsionRatios_of_scaled (N := N) (A := A) (A' := A') (κ₁ := κ₁) (κ₂ := κ₂) hN hA hA' hκ
      (fun p => ?_) flatC)
  simpa using heq p

end SymPlGH.Evaluation.Parity

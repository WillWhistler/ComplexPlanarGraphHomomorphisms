module

public import SymPlGH.Paper.GadgetsConjugate
public import SymPlGH.Problem.CopyVertexGraph
public import SymPlGH.Problem.BoundaryRibbonInsertion
public import SymPlGH.Problem.PinnedEdgeInsertion
public import PlanarHom.TwoTerminalFamilyInsertDegree
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Data.PNat.Prime
public import Mathlib.Data.ZMod.Units
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# A plane gadget for four legs of a colour wire

Let `𝒲` be a weighted Hadamard matrix of order `n` and period `ℓ` whose matrix `C` is symmetric,
and suppose that the constant `1` is a weight of the side `s` at the degree class `1`. The
following gadget with four terminals of the side `s` is plane, with its terminals in their
order on the outer face. An inner vertex of the other side, the *centre*, is joined to four
inner vertices of the side `s`, the *hubs*, by `1`, `ℓ - 1`, `1` and `ℓ - 1` edges in this
order; each hub carries the weight `1` and is joined to its terminal by `ℓ` equality paths.
Every terminal has the degree `ℓ`, of the class `0`; the centre has the degree `2ℓ`, the
middle vertices of the paths the degree `ℓ`, and the hubs degrees of the classes `1` and `-1`.

Its value at colours `x` of the terminals is

  `n ^ (4ℓ) ∑_c C(x₀, c) conj C(x₁, c) C(x₂, c) conj C(x₃, c)`

(`value_fourLegGadget`): the paths tie each hub to the colour of its terminal, and the centre
sums the product.

The gadget is built by inserting, into the four spokes of the star with four terminals
(`SymPlGH.copyVertexGraph`), the two-terminal plane gadget made of `ℓ` parallel equality
paths followed by a bundle of `1` or `ℓ - 1` edges.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

namespace FourLegGadget

open PlanarCounting.Statement SymPlGH.FiniteType
open scoped BigOperators

/-! ### The graph -/

/-- `ℓ` parallel equality paths between the two terminals. -/
abbrev pathsGad (ℓ : ℕ) : Gad := (equalityPathGad ℓ).rep (ℓ - 1)

/-- The arm: `ℓ` parallel equality paths from the terminal to the hub, then `k` parallel
edges from the hub to the centre. -/
abbrev armGad (ℓ k : ℕ) : Gad := (pathsGad ℓ).series (Gad.edges k)

/-- The numbers of edges from the centre to the four hubs, in their order. -/
def armDegree (ℓ : ℕ) (i : Fin 4) : ℕ := ![1, ℓ - 1, 1, ℓ - 1] i

/-- The four arms. -/
abbrev arms (ℓ : ℕ) (i : Fin 4) :
    PlanarHom.TwoTerminal (armGad ℓ (armDegree ℓ i)).I (armGad ℓ (armDegree ℓ i)).E :=
  (armGad ℓ (armDegree ℓ i)).G

/-- The star with its spokes replaced by the arms. -/
abbrev insertedGraph (ℓ : ℕ) :
    PlanarHom.MultiGraph ((Fin 4 ⊕ Unit) ⊕ (Σ i, (armGad ℓ (armDegree ℓ i)).I))
      (Σ i, (armGad ℓ (armDegree ℓ i)).E) :=
  (SymPlGH.copyVertexGraph 4).insertFamily (arms ℓ)

/-- The inner vertices: the centre, and the inner vertices of the four arms. -/
abbrev Inner (ℓ : ℕ) : Type := Unit ⊕ (Σ i, (armGad ℓ (armDegree ℓ i)).I)

/-- The library form of the gadget, with the terminals first. -/
abbrev libGraph (ℓ : ℕ) :
    PlanarHom.MultiGraph (Fin 4 ⊕ Inner ℓ) (Σ i, (armGad ℓ (armDegree ℓ i)).E) :=
  (insertedGraph ℓ).reindex (Equiv.sumAssoc _ _ _) (Equiv.refl _)

/-- **The four-leg gadget** as a multigraph with four ordered terminals. -/
def graph (ℓ : ℕ) : MultiGraph (Fin 4 ⊕ Inner ℓ) (Σ i, (armGad ℓ (armDegree ℓ i)).E) :=
  ofLibGraph (libGraph ℓ)

/-- **The four-leg gadget is plane**, with its four terminals in their order on the outer
face. -/
theorem graph_drawing (ℓ : ℕ) : Nonempty (TerminalDrawing (graph ℓ)) := by
  let D := SymPlGH.copyVertexOrderedDrawing 4
  have nonneg : ∀ v, 0 ≤ (D.drawing.point v).2 := by
    rintro (t | u)
    · exact (D.boundaryAxis t).ge
    · exact (D.privateVertices u).le
  obtain ⟨out, same, inner, curves⟩ :=
    D.drawing.exists_insertFamilyDrawing_upperHalfPlane nonneg D.privateCurves
      (K := arms ℓ)
      (fun i => Classical.choice (armGad ℓ (armDegree ℓ i)).plane.exists_stripDrawing)
  let R := out.transport ((insertedGraph ℓ).reindexEquiv (Equiv.sumAssoc _ _ _) (Equiv.refl _))
  have point : ∀ w, R.point w = out.point ((Equiv.sumAssoc _ _ _).symm w) := fun _ => rfl
  have all : ∀ w, 0 ≤ (R.point w).2 := by
    intro w
    rw [point]
    rcases (Equiv.sumAssoc _ _ _).symm w with v | v
    · rw [same]
      exact nonneg v
    · exact (inner v).le
  have axis : ∀ t : Fin 4, (R.point (.inl t)).2 = 0 := by
    intro t
    rw [point]
    change (out.point (.inl (.inl t))).2 = 0
    rw [same]
    exact D.boundaryAxis t
  have order : StrictMono fun t : Fin 4 => (R.point (.inl t)).1 := by
    intro a b h
    change (out.point (.inl (.inl a))).1 < (out.point (.inl (.inl b))).1
    rw [same, same]
    exact D.boundaryOrder h
  exact ⟨TerminalDrawing.ofOrdered
    (SymPlGH.OrderedBoundaryDrawing.ofNonnegative R all (fun f t ht => curves _ t ht) axis order)⟩

/-! ### Degrees -/

section Degrees

open PlanarHom PlanarHom.TwoTerminal

variable {I J E F : Type} [Fintype E] [Fintype F] [DecidableEq I] [DecidableEq J]

theorem degree_eq_ends {V E' : Type*} [Fintype E'] [DecidableEq V] (G : PlanarHom.MultiGraph V E')
    (v : V) :
    G.degree v = ∑ e, ((if G.src e = v then 1 else 0) + (if G.dst e = v then 1 else 0)) := by
  unfold PlanarHom.MultiGraph.degree
  rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]
  convert rfl

theorem degree_series_junction (G : TwoTerminal I E) (H : TwoTerminal J F) :
    (series G H).degree (.inr (.inl (PUnit.unit : PUnit.{1}))) =
      G.degree (.inl true) + H.degree (.inl false) := by
  classical
  have l : ∀ u : Bool ⊕ I, (seriesLeft (J := J) u = .inr (.inl (PUnit.unit : PUnit.{1}))) ↔ u = .inl true := by
    rintro ((_ | _) | _) <;> simp [seriesLeft]
  have r : ∀ u : Bool ⊕ J, (seriesRight (I := I) u = .inr (.inl (PUnit.unit : PUnit.{1}))) ↔ u = .inl false := by
    rintro ((_ | _) | _) <;> simp [seriesRight]
  rw [degree_eq_ends, degree_eq_ends, degree_eq_ends]
  simp only [series, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_ <;> congr 1
  · exact if_congr (l _) rfl rfl
  · exact if_congr (l _) rfl rfl
  · exact if_congr (r _) rfl rfl
  · exact if_congr (r _) rfl rfl

theorem degree_series_left (G : TwoTerminal I E) (H : TwoTerminal J F) (x : I) :
    (series G H).degree (.inr (.inr (.inl x)) : Bool ⊕ (PUnit.{1} ⊕ (I ⊕ J))) =
      G.degree (.inr x) := by
  have l : ∀ u : Bool ⊕ I, (seriesLeft (J := J) u = (.inr (.inr (.inl x)) : Bool ⊕ (PUnit.{1} ⊕ (I ⊕ J)))) ↔ u = .inr x := by
    rintro ((_ | _) | _) <;> simp [seriesLeft]
  have r : ∀ u : Bool ⊕ J, seriesRight (I := I) u ≠ (.inr (.inr (.inl x)) : Bool ⊕ (PUnit.{1} ⊕ (I ⊕ J))) := by
    rintro ((_ | _) | _) <;> simp [seriesRight]
  rw [degree_eq_ends, degree_eq_ends, Fintype.sum_sum_type]
  have z : ∀ f : F, ((if (series G H).src (.inr f) =
      (.inr (.inr (.inl x)) : Bool ⊕ (PUnit.{1} ⊕ (I ⊕ J))) then 1 else 0) +
      (if (series G H).dst (.inr f) =
        (.inr (.inr (.inl x)) : Bool ⊕ (PUnit.{1} ⊕ (I ⊕ J))) then 1 else 0)) = 0 := fun f => by
    rw [ite_eq_right (show (series G H).src (.inr f) ≠ _ from r (H.src f)),
      ite_eq_right (show (series G H).dst (.inr f) ≠ _ from r (H.dst f))]
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset F)) (fun f _ => z f), add_zero]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  · exact if_congr (l (G.src e)) rfl rfl
  · exact if_congr (l (G.dst e)) rfl rfl

theorem degree_parallel_left (G : TwoTerminal I E) (H : TwoTerminal J F) (x : I) :
    (parallel G H).degree (.inr (.inl x)) = G.degree (.inr x) := by
  classical
  have l : ∀ u : Bool ⊕ I, (parallelLeft (J := J) u = .inr (.inl x)) ↔ u = .inr x := by
    rintro (_ | _) <;> simp [parallelLeft]
  have r : ∀ u : Bool ⊕ J, parallelRight (I := I) u ≠ .inr (.inl x) := by
    rintro (_ | _) <;> simp [parallelRight]
  rw [degree_eq_ends, degree_eq_ends]
  simp only [parallel, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, l, r, ite_false,
    add_zero, Finset.sum_const_zero]

theorem degree_parallel_right (G : TwoTerminal I E) (H : TwoTerminal J F) (y : J) :
    (parallel G H).degree (.inr (.inr y)) = H.degree (.inr y) := by
  classical
  have l : ∀ u : Bool ⊕ I, parallelLeft (J := J) u ≠ .inr (.inr y) := by
    rintro (_ | _) <;> simp [parallelLeft]
  have r : ∀ u : Bool ⊕ J, (parallelRight (I := I) u = .inr (.inr y)) ↔ u = .inr y := by
    rintro (_ | _) <;> simp [parallelRight]
  rw [degree_eq_ends, degree_eq_ends]
  simp only [parallel, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, r, l, ite_false,
    add_zero, zero_add, Finset.sum_const_zero]

end Degrees

/-- Every inner vertex of `k + 1` parallel copies of a gadget has the degree `d` if every
inner vertex of the gadget has. -/
theorem degree_rep_inner (A : Gad) (d : ℕ) (h : ∀ x, A.G.degree (.inr x) = d) :
    ∀ k (x : (A.rep k).I), (A.rep k).G.degree (.inr x) = d
  | 0, x => h x
  | k + 1, x => by
    classical
    change ((A.rep k).I ⊕ A.I) at x
    rcases x with x | x
    · exact (degree_parallel_left (A.rep k).G A.G x).trans (degree_rep_inner A d h k x)
    · exact (degree_parallel_right (A.rep k).G A.G x).trans (h x)

theorem deg_equalityPath_false (ℓ : ℕ) : (equalityPathGad ℓ).deg false = 1 := by
  rw [Gad.deg_series_false, Gad.deg_edges]

theorem deg_equalityPath_true (ℓ : ℕ) : (equalityPathGad ℓ).deg true = ℓ - 1 := by
  rw [Gad.deg_series_true, Gad.deg_edges]

/-- The middle vertex of an equality path has the degree `ℓ`. -/
theorem degree_equalityPath_inner {ℓ : ℕ} (hℓ : 0 < ℓ) (x : (equalityPathGad ℓ).I) :
    (equalityPathGad ℓ).G.degree (.inr x) = ℓ := by
  classical
  rcases x with u | e | e
  · cases u
    change (PlanarHom.TwoTerminal.series _ _).degree _ = ℓ
    rw [degree_series_junction]
    change (Gad.edges 1).deg true + (Gad.edges (ℓ - 1)).deg false = ℓ
    rw [Gad.deg_edges, Gad.deg_edges]
    omega
  · exact e.elim
  · exact e.elim

theorem deg_paths (ℓ : ℕ) (b : Bool) (hℓ : 0 < ℓ) :
    (pathsGad ℓ).deg b = ℓ * (equalityPathGad ℓ).deg b := by
  rw [Gad.deg_rep, Nat.sub_add_cancel hℓ]

theorem degree_paths_inner {ℓ : ℕ} (hℓ : 0 < ℓ) (x : (pathsGad ℓ).I) :
    (pathsGad ℓ).G.degree (.inr x) = ℓ :=
  degree_rep_inner _ ℓ (degree_equalityPath_inner hℓ) _ x

/-- The degree of each terminal of an arm, and of its hub. -/
theorem deg_arm_false {ℓ : ℕ} (hℓ : 0 < ℓ) (k : ℕ) : (armGad ℓ k).deg false = ℓ := by
  rw [Gad.deg_series_false, deg_paths ℓ false hℓ, deg_equalityPath_false, mul_one]

theorem deg_arm_true (ℓ k : ℕ) : (armGad ℓ k).deg true = k := by
  rw [Gad.deg_series_true, Gad.deg_edges]

theorem degree_arm_hub {ℓ : ℕ} (hℓ : 0 < ℓ) (k : ℕ) :
    (armGad ℓ k).G.degree (.inr (.inl PUnit.unit)) = ℓ * (ℓ - 1) + k := by
  classical
  change (PlanarHom.TwoTerminal.series _ _).degree _ = _
  rw [degree_series_junction]
  change (pathsGad ℓ).deg true + (Gad.edges k).deg false = _
  rw [deg_paths ℓ true hℓ, deg_equalityPath_true, Gad.deg_edges]

theorem degree_arm_middle {ℓ : ℕ} (hℓ : 0 < ℓ) (k : ℕ) (x : (pathsGad ℓ).I) :
    (armGad ℓ k).G.degree (.inr (.inr (.inl x))) = ℓ := by
  classical
  change (PlanarHom.TwoTerminal.series _ _).degree _ = _
  rw [degree_series_left]
  exact degree_paths_inner hℓ x

theorem degree_reindex_sumAssoc {A B C E : Type} [Fintype E] (G : PlanarHom.MultiGraph ((A ⊕ B) ⊕ C) E)
    (w : A ⊕ (B ⊕ C)) :
    (G.reindex (Equiv.sumAssoc _ _ _) (Equiv.refl _)).degree w =
      G.degree ((Equiv.sumAssoc _ _ _).symm w) := by
  classical
  simp only [degree_eq_sum, PlanarHom.MultiGraph.reindex, Equiv.refl_symm, Equiv.refl_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [← Equiv.eq_symm_apply]
  convert rfl

theorem vertexDegree_graph (ℓ : ℕ) (w : Fin 4 ⊕ Inner ℓ) :
    vertexDegree (graph ℓ) w = (insertedGraph ℓ).degree ((Equiv.sumAssoc _ _ _).symm w) := by
  rw [graph, vertexDegree_ofLibGraph]
  exact degree_reindex_sumAssoc _ w

/-- **Every terminal has the degree `ℓ`**, of the class `0`. -/
theorem vertexDegree_terminal {ℓ : ℕ} (hℓ : 0 < ℓ) (t : Fin 4) :
    vertexDegree (graph ℓ) (.inl t) = ℓ := by
  classical
  rw [vertexDegree_graph]
  change (insertedGraph ℓ).degree (.inl (.inl t)) = ℓ
  rw [PlanarHom.MultiGraph.insertFamily_degree_old]
  rw [Finset.sum_eq_single t]
  · simp only [SymPlGH.copyVertexGraph, ite_true, reduceCtorEq, ite_false, add_zero]
    exact deg_arm_false hℓ _
  · intro i _ hi
    simp [SymPlGH.copyVertexGraph, hi]
  · simp

theorem sum_armDegree {ℓ : ℕ} (hℓ : 0 < ℓ) : ∑ i, armDegree ℓ i = 2 * ℓ := by
  simp only [Fin.sum_univ_four, armDegree]
  simp
  omega

/-- The centre has the degree `2ℓ`. -/
theorem vertexDegree_centre {ℓ : ℕ} (hℓ : 0 < ℓ) :
    vertexDegree (graph ℓ) (.inr (.inl ())) = 2 * ℓ := by
  classical
  rw [vertexDegree_graph]
  change (insertedGraph ℓ).degree (.inl (.inr ())) = 2 * ℓ
  rw [PlanarHom.MultiGraph.insertFamily_degree_old, ← sum_armDegree hℓ]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [SymPlGH.copyVertexGraph, reduceCtorEq, ite_false, ite_true, zero_add]
  exact deg_arm_true ℓ _

theorem vertexDegree_hub {ℓ : ℕ} (hℓ : 0 < ℓ) (i : Fin 4) :
    vertexDegree (graph ℓ) (.inr (.inr ⟨i, .inl PUnit.unit⟩)) = ℓ * (ℓ - 1) + armDegree ℓ i := by
  rw [vertexDegree_graph]
  change (insertedGraph ℓ).degree (.inr ⟨i, .inl PUnit.unit⟩) = _
  rw [PlanarHom.MultiGraph.insertFamily_degree_private]
  exact degree_arm_hub hℓ _

theorem vertexDegree_middle {ℓ : ℕ} (hℓ : 0 < ℓ) (i : Fin 4) (x : (pathsGad ℓ).I) :
    vertexDegree (graph ℓ) (.inr (.inr ⟨i, .inr (.inl x)⟩)) = ℓ := by
  rw [vertexDegree_graph]
  change (insertedGraph ℓ).degree (.inr ⟨i, .inr (.inl x)⟩) = _
  rw [PlanarHom.MultiGraph.insertFamily_degree_private]
  exact degree_arm_middle hℓ _ x

/-! ### Values -/

section Values

variable {C K : Type} [Fintype C] [CommRing K]

theorem boundaryGraphValue_reindex_sumAssoc {k : ℕ} {U S E : Type} [Fintype U] [Fintype S]
    [Fintype E] [DecidableEq U] [DecidableEq S] (G : PlanarHom.MultiGraph ((Fin k ⊕ U) ⊕ S) E) (M : Matrix C C K)
    (α : Fin k → C) :
    SymPlGH.boundaryGraphValue (G.reindex (Equiv.sumAssoc _ _ _) (Equiv.refl _))
        (fun _ => M) (fun _ => 1) α =
      SymPlGH.pinnedPlaneGraphValue G (fun _ => M) (fun i => .inl (.inl i)) α := by
  classical
  let eqv : ((Fin k ⊕ U) ⊕ S → C) ≃ (Fin k → C) × (U ⊕ S → C) :=
    (Equiv.arrowCongr (Equiv.sumAssoc _ _ _) (Equiv.refl C)).trans
      (Equiv.sumArrowEquivProdArrow _ _ C)
  have back : ∀ (colour : (Fin k ⊕ U) ⊕ S → C) (x : (Fin k ⊕ U) ⊕ S),
      Sum.elim (eqv colour).1 (eqv colour).2 (Equiv.sumAssoc _ _ _ x) = colour x := by
    intro colour x
    rcases x with (i | u) | v <;> rfl
  have step : SymPlGH.pinnedPlaneGraphValue G (fun _ => M) (fun i => .inl (.inl i)) α =
      ∑ p : (Fin k → C) × (U ⊕ S → C), if p.1 = α then
        ∏ e, M (Sum.elim p.1 p.2 (Equiv.sumAssoc _ _ _ (G.src e)))
          (Sum.elim p.1 p.2 (Equiv.sumAssoc _ _ _ (G.dst e))) else 0 := by
    unfold SymPlGH.pinnedPlaneGraphValue
    refine Fintype.sum_equiv eqv _ _ fun colour => ?_
    simp only [back]
    congr 1
    simp only [funext_iff]
    rfl
  rw [step, Fintype.sum_prod_type, Finset.sum_eq_single α]
  · simp only [ite_true]
    unfold SymPlGH.boundaryGraphValue
    simp only [Finset.prod_const_one, one_mul, PlanarHom.MultiGraph.reindex, Equiv.refl_symm,
      Equiv.refl_apply]
    convert rfl
  · intro a _ ha
    simp [ha]
  · simp

/-- The value of the star with four spokes, with a matrix on each spoke. -/
theorem pinned_star (L : Fin 4 → Matrix C C K) (α : Fin 4 → C) :
    SymPlGH.pinnedPlaneGraphValue (SymPlGH.copyVertexGraph 4) L Sum.inl α =
      ∑ c, ∏ i, L i (α i) c := by
  classical
  let eqv : (Fin 4 ⊕ Unit → C) ≃ (Fin 4 → C) × (Unit → C) := Equiv.sumArrowEquivProdArrow _ _ C
  have step : SymPlGH.pinnedPlaneGraphValue (SymPlGH.copyVertexGraph 4) L Sum.inl α =
      ∑ p : (Fin 4 → C) × (Unit → C), if p.1 = α then ∏ i, L i (p.1 i) (p.2 ()) else 0 := by
    unfold SymPlGH.pinnedPlaneGraphValue
    refine Fintype.sum_equiv eqv _ _ fun colour => ?_
    by_cases h : ∀ i : Fin 4, colour (Sum.inl i) = α i
    · rw [ite_eq_left h, ite_eq_left (show (eqv colour).1 = α from funext h)]
      rfl
    · rw [ite_eq_right h, ite_eq_right (show ¬ (eqv colour).1 = α from fun e => h (congrFun e))]
  rw [step, Fintype.sum_prod_type, Finset.sum_eq_single α]
  · simp only [ite_true]
    exact Fintype.sum_equiv (Equiv.funUnique Unit C) _ _ fun _ => rfl
  · intro a _ ha
    simp [ha]
  · simp

/-- The value of an equality path. -/
theorem sig_equalityPath (ℓ : ℕ) (M : Matrix C C K) (t h : C) :
    (equalityPathGad ℓ).sig M t h = ∑ m, M t m * M m h ^ (ℓ - 1) := by
  rw [Gad.sig_series]
  simp only [Gad.sig_edges, pow_one]

theorem sig_arm {ℓ : ℕ} (hℓ : 0 < ℓ) (k : ℕ) (M : Matrix C C K) (t c : C) :
    (armGad ℓ k).sig M t c = ∑ h, (∑ m, M t m * M m h ^ (ℓ - 1)) ^ ℓ * M h c ^ k := by
  rw [Gad.sig_series]
  simp only [Gad.sig_rep, Gad.sig_edges, sig_equalityPath, Nat.sub_add_cancel hℓ]

end Values

/-! ### The weighted gadget -/

section Weighted

variable {n ℓ : ℕ} (W : WeightedHadamard n ℓ)

/-- The sides: the terminals and the hubs on the side `s`, the centre and the middle vertices
of the equality paths on the other side. -/
def side (s : Fin 2) : Fin 4 ⊕ Inner ℓ → Fin 2
  | .inl _ => s
  | .inr (.inl _) => s + 1
  | .inr (.inr ⟨_, .inl _⟩) => s
  | .inr (.inr ⟨_, .inr _⟩) => s + 1

theorem natCast_period_mul (a : ℕ) : ((ℓ * a : ℕ) : ZMod ℓ) = 0 := by
  rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]

theorem weight_mem_inner (s : Fin 2) (one : (fun _ => (1 : ℂ)) ∈ W.weights s 1) (v : Inner ℓ) :
    (fun _ => (1 : ℂ)) ∈ W.weights (side s (.inr v)) (vertexDegree (graph ℓ) (.inr v)) := by
  have hℓ := W.period_pos
  rcases v with u | ⟨i, (u | x | e)⟩
  · cases u
    rw [vertexDegree_centre hℓ, mul_comm, natCast_period_mul]
    exact W.one_mem _
  · cases u
    rw [vertexDegree_hub hℓ, Nat.cast_add, natCast_period_mul, zero_add]
    have neg : (fun _ => (1 : ℂ)) ∈ W.weights s (-1) := by
      simpa using W.star_mem s 1 _ one
    fin_cases i
    · simpa [armDegree, side] using one
    · have : ((ℓ - 1 : ℕ) : ZMod ℓ) = -1 := by
        rw [Nat.cast_sub hℓ, ZMod.natCast_self, Nat.cast_one, zero_sub]
      simpa [armDegree, side, this] using neg
    · simpa [armDegree, side] using one
    · have : ((ℓ - 1 : ℕ) : ZMod ℓ) = -1 := by
        rw [Nat.cast_sub hℓ, ZMod.natCast_self, Nat.cast_one, zero_sub]
      simpa [armDegree, side, this] using neg
  · rw [vertexDegree_middle hℓ, ZMod.natCast_self]
    exact W.one_mem _
  · exact e.elim

/-- **The four-leg gadget** of a weighted Hadamard matrix in which the constant `1` is a weight
of the side `s` at the degree class `1`: four terminals of the side `s`, the weight `1` at every
inner vertex. -/
def gadget (s : Fin 2) (one : (fun _ => (1 : ℂ)) ∈ W.weights s 1) : WeightedGadget W 4 where
  V := Inner ℓ
  E := Σ i, (armGad ℓ (armDegree ℓ i)).E
  graph := graph ℓ
  drawing := graph_drawing ℓ
  side := side s
  weight _ _ := 1
  weight_mem := weight_mem_inner W s one

/-- **The legs of the four-leg gadget have the class `0`**: every terminal has the degree `ℓ`. -/
theorem gadget_terminal_degree (s : Fin 2) (one : (fun _ => (1 : ℂ)) ∈ W.weights s 1)
    (t : Fin 4) : vertexDegree (gadget W s one).graph (.inl t) = ℓ :=
  vertexDegree_terminal W.period_pos t

theorem rep_alternates (A : Gad) (h : ∀ f, (A.G.src f).isLeft ≠ (A.G.dst f).isLeft) :
    ∀ k f, ((A.rep k).G.src f).isLeft ≠ ((A.rep k).G.dst f).isLeft
  | 0, f => h f
  | k + 1, f => by
    change (A.rep k).E ⊕ A.E at f
    have pl : ∀ u : Bool ⊕ (A.rep k).I,
        (PlanarHom.TwoTerminal.parallelLeft (J := A.I) u).isLeft = u.isLeft := by
      rintro (_ | _) <;> rfl
    have pr : ∀ u : Bool ⊕ A.I,
        (PlanarHom.TwoTerminal.parallelRight (I := (A.rep k).I) u).isLeft = u.isLeft := by
      rintro (_ | _) <;> rfl
    rcases f with f | f
    · change (PlanarHom.TwoTerminal.parallelLeft _).isLeft ≠
        (PlanarHom.TwoTerminal.parallelLeft _).isLeft
      rw [pl, pl]
      exact rep_alternates A h k f
    · change (PlanarHom.TwoTerminal.parallelRight _).isLeft ≠
        (PlanarHom.TwoTerminal.parallelRight _).isLeft
      rw [pr, pr]
      exact h f

theorem equalityPath_alternates (ℓ : ℕ) (f : (equalityPathGad ℓ).E) :
    ((equalityPathGad ℓ).G.src f).isLeft ≠ ((equalityPathGad ℓ).G.dst f).isLeft := by
  rcases f with f | f
  · change true ≠ false
    decide
  · change false ≠ true
    decide

theorem side_vertex (s : Fin 2) (i : Fin 4) (u : Bool ⊕ (pathsGad ℓ).I) :
    side s ((Equiv.sumAssoc _ _ _) ((SymPlGH.copyVertexGraph 4).insertFamilyVertex
      (W := fun i => (armGad ℓ (armDegree ℓ i)).I) i
      (PlanarHom.TwoTerminal.seriesLeft (J := Empty) u))) = if u.isLeft then s else s + 1 := by
  rcases u with (_ | _) | _ <;> rfl

/-- **The four-leg gadget is bipartite for its sides**: every edge joins the side `s` to the
other side. -/
theorem gadget_sides (s : Fin 2) (one : (fun _ => (1 : ℂ)) ∈ W.weights s 1)
    (e : (gadget W s one).E) :
    (gadget W s one).side ((gadget W s one).graph.src e) ≠
      (gadget W s one).side ((gadget W s one).graph.dst e) := by
  have hs : s ≠ s + 1 := by fin_cases s <;> decide
  obtain ⟨i, f | f⟩ := e
  · change side (ℓ := ℓ) s ((Equiv.sumAssoc _ _ _) ((SymPlGH.copyVertexGraph 4).insertFamilyVertex
        (W := fun i => (armGad ℓ (armDegree ℓ i)).I) i
        (PlanarHom.TwoTerminal.seriesLeft (J := Empty) ((pathsGad ℓ).G.src f)))) ≠
      side (ℓ := ℓ) s ((Equiv.sumAssoc _ _ _) ((SymPlGH.copyVertexGraph 4).insertFamilyVertex
        (W := fun i => (armGad ℓ (armDegree ℓ i)).I) i
        (PlanarHom.TwoTerminal.seriesLeft (J := Empty) ((pathsGad ℓ).G.dst f))))
    rw [side_vertex, side_vertex]
    have alt := rep_alternates _ (equalityPath_alternates ℓ) (ℓ - 1) f
    revert alt
    cases ((pathsGad ℓ).G.src f).isLeft <;> cases ((pathsGad ℓ).G.dst f).isLeft <;> simp [hs, hs.symm]
  · change side (ℓ := ℓ) s ((Equiv.sumAssoc _ _ _) ((SymPlGH.copyVertexGraph 4).insertFamilyVertex
        (W := fun i => (armGad ℓ (armDegree ℓ i)).I) i (Sum.inr (Sum.inl PUnit.unit)))) ≠
      side (ℓ := ℓ) s ((Equiv.sumAssoc _ _ _) ((SymPlGH.copyVertexGraph 4).insertFamilyVertex
        (W := fun i => (armGad ℓ (armDegree ℓ i)).I) i (Sum.inl true)))
    exact hs

theorem read_of_symm (hsym : ∀ a b, W.core a b = W.core b a) (s s' : Fin 2) (a b : Fin n) :
    W.read s s' a b = W.core a b := by
  unfold WeightedHadamard.read
  split_ifs
  · exact hsym b a
  · rfl

theorem core_pow_pred (a b : Fin n) : W.core a b ^ (ℓ - 1) = star (W.core a b) := by
  have h := W.read_pow_pred 0 0 a b
  simpa [WeightedHadamard.read] using h

/-- **The value of the four-leg gadget**, for a symmetric matrix `C`:
`n ^ (4ℓ) ∑_c C(x₀, c) conj C(x₁, c) C(x₂, c) conj C(x₃, c)`. -/
theorem value_gadget (s : Fin 2) (one : (fun _ => (1 : ℂ)) ∈ W.weights s 1)
    (hsym : ∀ a b, W.core a b = W.core b a) (α : Fin 4 → Fin n) :
    (gadget W s one).value α = (n : ℂ) ^ (4 * ℓ) *
      ∑ c, W.core (α 0) c * star (W.core (α 1) c) * W.core (α 2) c * star (W.core (α 3) c) := by
  classical
  have hℓ := W.period_pos
  have h1 : (gadget W s one).value α = gadgetValue W.core (graph ℓ) α := by
    unfold WeightedGadget.value gadgetValue
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [gadget, Finset.prod_const_one, one_mul, read_of_symm W hsym]
    rfl
  rw [h1, graph, gadgetValue_ofLibGraph, boundaryGraphValue_reindex_sumAssoc]
  rw [show (fun i : Fin 4 => (Sum.inl (Sum.inl i) : (Fin 4 ⊕ Unit) ⊕ _)) =
    Sum.inl ∘ Sum.inl from rfl]
  have key := SymPlGH.pinnedPlaneGraphValue_insertFamily (SymPlGH.copyVertexGraph 4) (arms ℓ)
    (fun _ _ => W.core) Sum.inl α
  rw [show SymPlGH.pinnedPlaneGraphValue (insertedGraph ℓ) (fun _ => W.core) (Sum.inl ∘ Sum.inl) α =
      SymPlGH.pinnedPlaneGraphValue (SymPlGH.copyVertexGraph 4)
        (fun e => PlanarHom.TwoTerminal.coloredSignature (arms ℓ e) (fun _ => W.core) (fun _ => 1))
        Sum.inl α from by convert key, pinned_star]
  have path : ∀ t h : Fin n, (∑ m, W.core t m * W.core m h ^ (ℓ - 1)) =
      if t = h then (n : ℂ) else 0 := by
    intro t h
    rw [← W.core_orthogonal t h]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [core_pow_pred, hsym m h]
  have arm : ∀ (k : ℕ) (t c : Fin n),
      PlanarHom.TwoTerminal.coloredSignature (armGad ℓ k).G (fun _ => W.core) (fun _ => 1) t c =
        (n : ℂ) ^ ℓ * W.core t c ^ k := by
    intro k t c
    rw [PlanarHom.TwoTerminal.coloredSignature_const]
    change (armGad ℓ k).sig W.core t c = _
    rw [sig_arm hℓ]
    simp only [path, ite_pow, zero_pow hℓ.ne', ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp
  simp only [Fin.prod_univ_four, arms, arm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have d0 : armDegree ℓ 0 = 1 := rfl
  have d1 : armDegree ℓ 1 = ℓ - 1 := rfl
  have d2 : armDegree ℓ 2 = 1 := rfl
  have d3 : armDegree ℓ 3 = ℓ - 1 := rfl
  rw [d0, d1, d2, d3, pow_one, pow_one, core_pow_pred, core_pow_pred]
  ring

end Weighted

end FourLegGadget

/-! ### The expectation onto the circulant matrices -/

namespace Circulant

open ComplexConjugate
open scoped BigOperators

variable {N : ℕ} [NeZero N]

/-- The standard additive character `x ↦ e^{2πi x/N}` of `ℤ/N`. -/
abbrev ψ : AddChar (ZMod N) ℂ := ZMod.stdAddChar

/-- The projection of rank one onto the character `x ↦ ψ(kx)`: the matrix
`(a, b) ↦ ψ(ka) conj ψ(kb) / N`. -/
def charProj (k : ZMod N) : Matrix (ZMod N) (ZMod N) ℂ :=
  fun a b => (N : ℂ)⁻¹ * (ψ (k * a) * conj (ψ (k * b)))

/-- **The expectation** `Y ↦ ∑_χ P_χ Y P_χ` of the matrices on `ℤ/N`. -/
def expectation (Y : Matrix (ZMod N) (ZMod N) ℂ) : Matrix (ZMod N) (ZMod N) ℂ :=
  ∑ k, charProj k * Y * charProj k

/-- A matrix on `ℤ/N` is circulant if it is invariant under the joint translation of rows
and columns. -/
def IsCirculant (Y : Matrix (ZMod N) (ZMod N) ℂ) : Prop := ∀ a b g, Y (a + g) (b + g) = Y a b

theorem psi_mul_conj (k a x y b : ZMod N) :
    ψ (k * a) * conj (ψ (k * x)) * (ψ (k * y) * conj (ψ (k * b))) = ψ (k * (a - x + y - b)) := by
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem sum_psi (D : ZMod N) : ∑ k : ZMod N, ψ (k * D) = if D = 0 then (N : ℂ) else 0 := by
  rw [AddChar.sum_mulShift D (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  split_ifs <;> simp

/-- **The entries of the expectation**: `E(Y)(a, b) = ∑_y ∑_x (1/N) [a - b + y - x = 0] Y(x, y)`,
the tensor `(1/N) [a - b + y - x = 0]` contracted with `Y`. -/
theorem expectation_apply_tensor (Y : Matrix (ZMod N) (ZMod N) ℂ) (a b : ZMod N) :
    expectation Y a b =
      ∑ y, ∑ x, (N : ℂ)⁻¹ * (if a - b + y - x = 0 then 1 else 0) * Y x y := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold expectation
  simp only [Matrix.sum_apply, Matrix.mul_apply, charProj, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have term : ∀ k : ZMod N, (N : ℂ)⁻¹ * (ψ (k * a) * conj (ψ (k * x))) * Y x y *
      ((N : ℂ)⁻¹ * (ψ (k * y) * conj (ψ (k * b)))) =
      (N : ℂ)⁻¹ * (N : ℂ)⁻¹ * Y x y * ψ (k * (a - x + y - b)) := by
    intro k
    rw [← psi_mul_conj]
    ring
  simp only [term, ← Finset.mul_sum, sum_psi]
  have iff : (a - x + y - b = 0) ↔ (a - b + y - x = 0) := by
    constructor <;> intro h <;> linear_combination h
  by_cases h : a - b + y - x = 0
  · rw [ite_eq_left (iff.mpr h), ite_eq_left h]
    field_simp
  · rw [ite_eq_right (fun h' => h (iff.mp h')), ite_eq_right h]
    ring

/-- **The expectation averages over the joint translations**:
`E(Y)(a, b) = (1/N) ∑_g Y(a + g, b + g)`. -/
theorem expectation_apply (Y : Matrix (ZMod N) (ZMod N) ℂ) (a b : ZMod N) :
    expectation Y a b = (N : ℂ)⁻¹ * ∑ g, Y (a + g) (b + g) := by
  rw [expectation_apply_tensor, Finset.mul_sum]
  have inner : ∀ y : ZMod N, ∑ x, (N : ℂ)⁻¹ * (if a - b + y - x = 0 then 1 else 0) * Y x y =
      (N : ℂ)⁻¹ * Y (y + a - b) y := by
    intro y
    rw [Finset.sum_eq_single (y + a - b)]
    · rw [ite_eq_left (by ring)]
      ring
    · intro x _ hx
      rw [ite_eq_right (fun h => hx (by linear_combination -h)), mul_zero, zero_mul]
    · simp
  rw [Finset.sum_congr rfl fun y _ => inner y]
  exact Fintype.sum_equiv (Equiv.subRight b) _ _ fun y => by
    rw [Equiv.subRight_apply, show a + (y - b) = y + a - b by ring, show b + (y - b) = y by ring]

/-- The expectation of every matrix is circulant. -/
theorem isCirculant_expectation (Y : Matrix (ZMod N) (ZMod N) ℂ) : IsCirculant (expectation Y) := by
  intro a b h
  rw [expectation_apply, expectation_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.addLeft h) _ _ fun g => by
    rw [Equiv.coe_addLeft, add_assoc, add_assoc]

/-- The expectation fixes every circulant matrix. -/
theorem expectation_of_isCirculant {Y : Matrix (ZMod N) (ZMod N) ℂ} (hY : IsCirculant Y) :
    expectation Y = Y := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext a b
  rw [expectation_apply]
  rw [Finset.sum_congr rfl fun g _ => hY a b g]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp

/-- The expectation is idempotent. -/
theorem expectation_expectation (Y : Matrix (ZMod N) (ZMod N) ℂ) :
    expectation (expectation Y) = expectation Y :=
  expectation_of_isCirculant (isCirculant_expectation Y)

/-- **The expectation is self-adjoint** for the inner product `⟨Y, Z⟩ = ∑ conj Y(a, b) Z(a, b)`
of matrices. With the two statements before it, it is the orthogonal projection onto the
circulant matrices. -/
theorem expectation_selfAdjoint (Y Z : Matrix (ZMod N) (ZMod N) ℂ) :
    ∑ a, ∑ b, conj (expectation Y a b) * Z a b = ∑ a, ∑ b, conj (Y a b) * expectation Z a b := by
  simp only [expectation_apply, map_mul, map_sum, map_inv₀, Complex.conj_natCast, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun g => ?_
  refine Fintype.sum_equiv (Equiv.addRight g) _ _ fun a => ?_
  refine Fintype.sum_equiv (Equiv.addRight g) _ _ fun b => ?_
  simp only [Equiv.coe_addRight, Equiv.neg_apply, add_neg_cancel_right]
  ring

end Circulant

/-! ### Fourier matrices -/

namespace FourLegGadget

open ComplexConjugate SymPlGH.Paper.Circulant
open scoped BigOperators

variable {m ℓ : ℕ} (W : WeightedHadamard (m + 1) ℓ)

/-- The colours `Fin N` read as residues modulo `N = m + 1`. -/
abbrev res (m : ℕ) : Fin (m + 1) ≃+* ZMod (m + 1) := ZMod.finEquiv (m + 1)

/-- The matrix of `W` is the Fourier matrix `F_N`, `N = m + 1`: `C(a, b) = e^{2πi ab/N}`. -/
def IsFourier : Prop := ∀ a b : Fin (m + 1), W.core a b = ψ (res m a * res m b)

/-- **The four-leg gadget of a Fourier matrix**: its value at colours `x` of the terminals is
`N ^ (4ℓ + 1)` times the indicator of `x₀ - x₁ + x₂ - x₃ ≡ 0 (mod N)`. -/
theorem value_gadget_fourier (hW : IsFourier W) (s : Fin 2)
    (one : (fun _ => (1 : ℂ)) ∈ W.weights s 1) (α : Fin 4 → Fin (m + 1)) :
    (gadget W s one).value α = ((m + 1 : ℕ) : ℂ) ^ (4 * ℓ) * ((m + 1 : ℕ) : ℂ) *
      if res m (α 0) - res m (α 1) + res m (α 2) - res m (α 3) = 0 then 1 else 0 := by
  have hsym : ∀ a b, W.core a b = W.core b a := fun a b => by rw [hW, hW, mul_comm]
  rw [value_gadget W s one hsym, mul_assoc]
  congr 1
  have term : ∀ c : Fin (m + 1), W.core (α 0) c * star (W.core (α 1) c) * W.core (α 2) c *
      star (W.core (α 3) c) =
      ψ (res m c * (res m (α 0) - res m (α 1) + res m (α 2) - res m (α 3))) := by
    intro c
    rw [hW, hW, hW, hW, ← psi_mul_conj]
    simp only [Complex.star_def, mul_comm (res m (α _)) (res m c)]
    ring
  rw [Finset.sum_congr rfl fun c _ => term c]
  rw [Fintype.sum_equiv (res m).toEquiv (fun c => ψ (res m c * _)) (fun x => ψ (x * _))
    (fun _ => rfl), sum_psi]
  split_ifs <;> simp

/-- **The four-leg gadget realises the expectation onto the circulant matrices** of a Fourier
matrix: `E(Y)(y₁, y₂)` is `N ^ (-(4ℓ + 2))` times the contraction of the gadget value at
`(y₁, y₂, x₂, x₁)` with `Y(x₁, x₂)`. -/
theorem expectation_eq_gadget (hW : IsFourier W) (s : Fin 2)
    (one : (fun _ => (1 : ℂ)) ∈ W.weights s 1) (Y : Matrix (ZMod (m + 1)) (ZMod (m + 1)) ℂ)
    (y₁ y₂ : ZMod (m + 1)) :
    expectation Y y₁ y₂ = (((m + 1 : ℕ) : ℂ) ^ (4 * ℓ + 2))⁻¹ *
      ∑ x₂, ∑ x₁, (gadget W s one).value
        ![(res m).symm y₁, (res m).symm y₂, (res m).symm x₂, (res m).symm x₁] * Y x₁ x₂ := by
  have hN : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [expectation_apply_tensor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [value_gadget_fourier W hW s one]
  have e0 : (![(res m).symm y₁, (res m).symm y₂, (res m).symm x₂, (res m).symm x₁] : Fin 4 → _) 0 =
    (res m).symm y₁ := rfl
  have e1 : (![(res m).symm y₁, (res m).symm y₂, (res m).symm x₂, (res m).symm x₁] : Fin 4 → _) 1 =
    (res m).symm y₂ := rfl
  have e2 : (![(res m).symm y₁, (res m).symm y₂, (res m).symm x₂, (res m).symm x₁] : Fin 4 → _) 2 =
    (res m).symm x₂ := rfl
  have e3 : (![(res m).symm y₁, (res m).symm y₂, (res m).symm x₂, (res m).symm x₁] : Fin 4 → _) 3 =
    (res m).symm x₁ := rfl
  rw [e0, e1, e2, e3, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  field_simp
  ring

end FourLegGadget

end SymPlGH.Paper

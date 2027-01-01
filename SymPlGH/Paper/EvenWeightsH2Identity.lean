module

public import SymPlGH.Paper.EvenWeightsH2
public import SymPlGH.Paper.FourierCirculantGadget

/-!
# The identity is a realisable expectation on the colour wire of the even `H₂`

Two nested four-cycles: one between the terminals `1` and `2`, one around it between the
terminals `0` and `3`, each four-cycle having its two terminals opposite and two inner columns.
Every vertex has degree two, of the class `0`, and the gadget is plane with its terminals in
order on the outer face. For `H₂` a four-cycle has the value `4 [x = x']`, so the gadget has the
value `16 [x₀ = x₃] [x₁ = x₂]`, and its map on matrices, divided by `16`, is the identity
(`identity_isRealisableExpectation`). With `realisableExpectation_eq_id` this says that the
least expectation on the colour wire is the identity map.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.EvenWeights

open PlanarCounting.Statement SymPlGH.Paper SymPlGH.FiniteType unitInterval
open scoped BigOperators

/-! ### Two nested arcs -/

/-- Two edges between the four terminals: `0 → 3` and `1 → 2`. -/
def nestHost : PlanarHom.MultiGraph (Fin 4 ⊕ Empty) (Fin 2) where
  src e := .inl (if e = 0 then 0 else 1)
  dst e := .inl (if e = 0 then 3 else 2)

def nestPoint : Fin 4 ⊕ Empty → PlanarHom.MultiGraph.Plane
  | .inl i => ((i.val : ℝ), 0)
  | .inr e => e.elim

def outerArc : C(I, PlanarHom.MultiGraph.Plane) where
  toFun t := (3 * (t : ℝ), 3 * (t : ℝ) * (1 - (t : ℝ)))
  continuous_toFun := by fun_prop

def innerArc : C(I, PlanarHom.MultiGraph.Plane) where
  toFun t := (1 + (t : ℝ), (t : ℝ) * (1 - (t : ℝ)))
  continuous_toFun := by fun_prop

def nestCurve (e : Fin 2) : C(I, PlanarHom.MultiGraph.Plane) := if e = 0 then outerArc else innerArc

theorem nestCurve_height_pos (e : Fin 2) (t : I) (ht : PlanarHom.MultiGraph.Inside t) :
    0 < (nestCurve e t).2 := by
  have h1 := ht.1
  have h2 : 0 < 1 - (t : ℝ) := by linarith [ht.2]
  fin_cases e
  · change 0 < 3 * (t : ℝ) * (1 - (t : ℝ)); positivity
  · change 0 < (t : ℝ) * (1 - (t : ℝ)); positivity

def nestDrawing : PlanarHom.MultiGraph.PlaneDrawing nestHost where
  point := nestPoint
  point_injective := by
    rintro (i | e) (j | f) eq
    · have h : (i.val : ℝ) = (j.val : ℝ) := congrArg Prod.fst eq
      exact congrArg Sum.inl (Fin.ext (by exact_mod_cast h))
    · exact f.elim
    · exact e.elim
    · exact e.elim
  curve := nestCurve
  curve_zero e := by
    fin_cases e <;> simp [nestCurve, outerArc, innerArc, nestHost, nestPoint]
  curve_one e := by
    fin_cases e
    · simp [nestCurve, outerArc, nestHost, nestPoint]
    · simp [nestCurve, innerArc, nestHost, nestPoint]; norm_num
  interior_injective e f s t hs ht eq := by
    have hx := congrArg Prod.fst eq
    have hy := congrArg Prod.snd eq
    fin_cases e <;> fin_cases f
    · change 3 * (s : ℝ) = 3 * (t : ℝ) at hx
      exact ⟨rfl, Subtype.ext (by linarith)⟩
    · change 3 * (s : ℝ) = 1 + (t : ℝ) at hx
      change 3 * (s : ℝ) * (1 - (s : ℝ)) = (t : ℝ) * (1 - (t : ℝ)) at hy
      exfalso
      have : (t : ℝ) = 3 * s - 1 := by linarith
      rw [this] at hy
      nlinarith [sq_nonneg (2 * (s : ℝ) - 1)]
    · change 1 + (s : ℝ) = 3 * (t : ℝ) at hx
      change (s : ℝ) * (1 - (s : ℝ)) = 3 * (t : ℝ) * (1 - (t : ℝ)) at hy
      exfalso
      have : (s : ℝ) = 3 * t - 1 := by linarith
      rw [this] at hy
      nlinarith [sq_nonneg (2 * (t : ℝ) - 1)]
    · change 1 + (s : ℝ) = 1 + (t : ℝ) at hx
      exact ⟨rfl, Subtype.ext (by linarith)⟩
  interior_avoids e t ht v eq := by
    have h := nestCurve_height_pos e t ht
    rcases v with i | v
    · have : (nestCurve e t).2 = 0 := congrArg Prod.snd eq
      linarith
    · exact v.elim

/-- The nested arcs, drawn above the axis with the terminals in order. -/
def nestOrdered : SymPlGH.OrderedBoundaryDrawing nestHost where
  drawing := nestDrawing
  boundaryAxis _ := rfl
  boundaryOrder := by
    intro i j lt
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast (show i.val < j.val from lt)
  privateVertices v := v.elim
  privateCurves e t ht := nestCurve_height_pos e t ht

/-! ### The nested four-cycles -/

/-- A four-cycle with its two terminals opposite: two paths of length two in parallel. -/
abbrev cycGad : Gad := ((Gad.edges 1).series (Gad.edges 1)).parallel ((Gad.edges 1).series (Gad.edges 1))

abbrev nestInserted := nestHost.insertFamily (fun _ : Fin 2 => cycGad.G)

/-- **The nested four-cycles** as a gadget with four ordered terminals. -/
def nestGraph : MultiGraph (Fin 4 ⊕ (Empty ⊕ Σ _ : Fin 2, cycGad.I)) (Σ _ : Fin 2, cycGad.E) :=
  ofLibGraph (nestInserted.reindex (Equiv.sumAssoc _ _ _) (Equiv.refl _))

theorem nestGraph_drawing : Nonempty (TerminalDrawing nestGraph) := by
  let D := nestOrdered
  have nonneg : ∀ v, 0 ≤ (D.drawing.point v).2 := by
    rintro (t | u)
    · exact (D.boundaryAxis t).ge
    · exact u.elim
  obtain ⟨out, same, inner, curves⟩ :=
    D.drawing.exists_insertFamilyDrawing_upperHalfPlane nonneg D.privateCurves
      (K := fun _ : Fin 2 => cycGad.G)
      (fun _ => Classical.choice cycGad.plane.exists_stripDrawing)
  let R := out.transport (nestInserted.reindexEquiv (Equiv.sumAssoc _ _ _) (Equiv.refl _))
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

/-! ### Degrees and sides -/

theorem cyc_inner_degree (x : cycGad.I) : cycGad.G.degree (.inr x) = 2 := by
  classical
  have mid : ∀ y : ((Gad.edges 1).series (Gad.edges 1)).I,
      ((Gad.edges 1).series (Gad.edges 1)).G.degree (.inr y) = 2 := by
    rintro (u | e | e)
    · cases u
      change (PlanarHom.TwoTerminal.series _ _).degree _ = 2
      rw [FourLegGadget.degree_series_junction]
      change (Gad.edges 1).deg true + (Gad.edges 1).deg false = 2
      rw [Gad.deg_edges, Gad.deg_edges]
    · exact e.elim
    · exact e.elim
  rcases x with y | y
  · exact (FourLegGadget.degree_parallel_left _ _ y).trans (mid y)
  · exact (FourLegGadget.degree_parallel_right _ _ y).trans (mid y)

theorem cyc_deg (b : Bool) : cycGad.deg b = 2 := by
  rw [Gad.deg_parallel]
  cases b
  · rw [Gad.deg_series_false, Gad.deg_edges]
  · rw [Gad.deg_series_true, Gad.deg_edges]

theorem nest_vertexDegree (w : Fin 4 ⊕ (Empty ⊕ Σ _ : Fin 2, cycGad.I)) :
    vertexDegree nestGraph w = 2 := by
  classical
  rw [nestGraph, vertexDegree_ofLibGraph, FourLegGadget.degree_reindex_sumAssoc]
  rcases w with t | e | ⟨i, x⟩
  · change nestInserted.degree (.inl (.inl t)) = 2
    rw [PlanarHom.MultiGraph.insertFamily_degree_old]
    have d0 : cycGad.G.degree (.inl false) = 2 := cyc_deg false
    have d1 : cycGad.G.degree (.inl true) = 2 := cyc_deg true
    fin_cases t <;> simp [nestHost, Fin.sum_univ_two, d0, d1]
  · exact e.elim
  · change nestInserted.degree (.inr ⟨i, x⟩) = 2
    rw [PlanarHom.MultiGraph.insertFamily_degree_private]
    exact cyc_inner_degree x

/-- The sides: the terminals on the side `s`, the inner vertices (the columns of the four-cycles)
on the other side. -/
def nestSide (s : Fin 2) : Fin 4 ⊕ (Empty ⊕ Σ _ : Fin 2, cycGad.I) → Fin 2
  | .inl _ => s
  | .inr _ => s + 1

variable {W : WeightedHadamard 2 2} (hW : IsEvenH2 W)

/-- **The nested four-cycles** as a gadget of the even `H₂`, with the weight `1` at the inner
vertices (of degree two) and terminals on the side `s`. -/
def nestGadget (W : WeightedHadamard 2 2) (s : Fin 2) : WeightedGadget W 4 where
  V := Empty ⊕ Σ _ : Fin 2, cycGad.I
  E := Σ _ : Fin 2, cycGad.E
  graph := nestGraph
  drawing := nestGraph_drawing
  side := nestSide s
  weight _ _ := 1
  weight_mem v := by
    rw [nest_vertexDegree, show ((2 : ℕ) : ZMod 2) = 0 from rfl]
    exact W.one_mem _

theorem nest_sides (s : Fin 2) (e : (nestGadget W s).E) :
    (nestGadget W s).side ((nestGadget W s).graph.src e) ≠
      (nestGadget W s).side ((nestGadget W s).graph.dst e) := by
  have hs : s ≠ s + 1 := by fin_cases s <;> decide
  obtain ⟨i, (f | f) | (f | f)⟩ := e <;> fin_cases i <;>
    first | exact hs | exact hs.symm

/-! ### The value -/

theorem h2_sum (a b : Fin 2) : ∑ m, h2 a m * h2 m b = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [h2, Fin.sum_univ_two]
  norm_num

include hW in
theorem nest_value (s : Fin 2) (α : Fin 4 → Fin 2) :
    (nestGadget W s).value α =
      16 * (if α 0 = α 3 then 1 else 0) * (if α 1 = α 2 then 1 else 0) := by
  classical
  have hsym : ∀ a b, W.core a b = W.core b a := fun a b => by
    rw [hW.core, hW.core]; simp only [h2, and_comm]
  have h1 : (nestGadget W s).value α = gadgetValue W.core nestGraph α := by
    unfold WeightedGadget.value gadgetValue
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [nestGadget, Finset.prod_const_one, one_mul, FourLegGadget.read_of_symm W hsym]
    rfl
  rw [h1, nestGraph, gadgetValue_ofLibGraph, FourLegGadget.boundaryGraphValue_reindex_sumAssoc]
  have key := SymPlGH.pinnedPlaneGraphValue_insertFamily nestHost (fun _ : Fin 2 => cycGad.G)
    (fun _ _ => W.core) Sum.inl α
  rw [show SymPlGH.pinnedPlaneGraphValue nestInserted (fun _ => W.core)
      (fun i => Sum.inl (Sum.inl i)) α =
      SymPlGH.pinnedPlaneGraphValue nestHost
        (fun e => PlanarHom.TwoTerminal.coloredSignature cycGad.G (fun _ => W.core) (fun _ => 1))
        Sum.inl α from by convert key; rfl]
  have cyc : ∀ a b : Fin 2, PlanarHom.TwoTerminal.coloredSignature cycGad.G (fun _ => W.core)
      (fun _ => 1) a b = 4 * if a = b then 1 else 0 := by
    intro a b
    rw [PlanarHom.TwoTerminal.coloredSignature_const]
    change cycGad.sig W.core a b = _
    rw [Gad.sig_parallel, Gad.sig_series]
    simp only [Gad.sig_edges, pow_one, hW.core, h2_sum]
    split_ifs <;> norm_num
  -- the host has no inner vertex
  unfold SymPlGH.pinnedPlaneGraphValue
  rw [Finset.sum_eq_single (Sum.elim α Empty.elim)]
  · rw [ite_eq_left (show ∀ i : Fin 4, Sum.elim α Empty.elim (Sum.inl i) = α i from fun i => rfl),
      Fin.prod_univ_two]
    simp only [nestHost, cyc]
    simp
    ring_nf
  · intro colour _ hne
    rw [ite_eq_right]
    intro h
    exact hne (funext fun u => by rcases u with i | e; exact h i; exact e.elim)
  · simp

include hW in
/-- **The identity is a realisable expectation** on the colour wire of the even `H₂`: the nested
four-cycles, divided by `16`. -/
theorem identity_isRealisableExpectation (s : Fin 2) :
    IsRealisableExpectation (nestGadget W s) s (1 / 16) := by
  have id : ∀ Y, legMap (nestGadget W s) (1 / 16) Y = Y := by
    intro Y
    ext y₁ y₂
    simp only [legMap, nest_value hW, Fin.sum_univ_two]
    fin_cases y₁ <;> fin_cases y₂ <;> simp
  refine ⟨nest_sides s, fun _ => rfl, fun t => ?_, id 1, id _, fun Y => by rw [id, id]⟩
  rw [show vertexDegree (nestGadget W s).graph (.inl t) = 2 from nest_vertexDegree _]
  exact even_two

include hW in
/-- **The least expectation on the colour wire of the even `H₂` is the identity map**: the
identity is realisable, and every realisable expectation is the identity. -/
theorem realisableExpectation_iff (s : Fin 2) :
    (∃ (Ψ : WeightedGadget W 4) (lam : ℂ), IsRealisableExpectation Ψ s lam) ∧
      ∀ (Ψ : WeightedGadget W 4) (lam : ℂ), IsRealisableExpectation Ψ s lam →
        ∀ Y, legMap Ψ lam Y = Y :=
  ⟨⟨nestGadget W s, 1 / 16, identity_isRealisableExpectation hW s⟩,
    fun Ψ lam h Y => realisableExpectation_eq_id hW Ψ s lam h Y⟩

end SymPlGH.Paper.EvenWeights

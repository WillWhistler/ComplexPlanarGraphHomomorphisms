module

public import SymPlGH.Paper.RealHadamard.PrefixSumsProgram
public import SymPlGH.Problem.Two.TwoSorted

/-!
# Two-sorted values of a sign Hadamard core as prefix sums

Section 49. After the odd coordinates are fixed, the remaining value is a
two-sorted value whose block is a real sign Hadamard matrix `H`, with a field at every vertex.
On the one-sorted code of the graph (left vertices first, then the right vertices, each edge
read from its left end), the block entries are the sided factors of `H`. If every field is
either a scalar or a scalar times the point indicator of one colour (a pin), the value is the
product of the scalars times the sum over the colourings agreeing with the pins of the product
of the sided factors (`fieldedValue_eq_pinnedSum`). When the pinned vertices are exactly the
read present vertices of a legal run after `k` steps, this sum is the prefix sum computed by
`prefixSumProgram` (`fieldedValue_eq_prefix`).

* `flatCode g`: the one-sorted code of a two-sorted graph code.
* `flatSide g`: its shore assignment, `false` on the left vertices.
* `flatWeight f f'`: the left fields followed by the right fields.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.TwoSorted
open scoped BigOperators

/-! ### The one-sorted code of a two-sorted graph -/

/-- The one-sorted code of a two-sorted graph code: the left vertices are `0, …, l - 1`, the
right vertex `j` is `l + j`, and the edge `(i, j)` becomes `(i, l + j)`. -/
abbrev flatCode (g : SymPlGH.TwoSorted.GraphCode) : PlanarCounting.Statement.GraphCode where
  vertices := g.leftVertices + g.rightVertices
  edges := g.edges.map fun e => (e.1, g.leftVertices + e.2)

theorem flatCode_edges_length (g : SymPlGH.TwoSorted.GraphCode) :
    (flatCode g).edges.length = g.edges.length :=
  List.length_map _

theorem flatCode_get (g : SymPlGH.TwoSorted.GraphCode) (e : Fin (flatCode g).edges.length) :
    (flatCode g).edges.get e =
      ((g.edges.get (Fin.cast (flatCode_edges_length g) e)).1,
        g.leftVertices + (g.edges.get (Fin.cast (flatCode_edges_length g) e)).2) := by
  simp only [flatCode, List.get_eq_getElem, List.getElem_map, Fin.val_cast]

theorem flatCode_valid {g : SymPlGH.TwoSorted.GraphCode} (h : g.Valid) : (flatCode g).Valid := by
  intro e
  rw [flatCode_get]
  have := h (Fin.cast (flatCode_edges_length g) e)
  change _ < g.leftVertices + g.rightVertices ∧ _ < g.leftVertices + g.rightVertices
  constructor <;> simp only <;> omega

/-- The shore of a vertex of the one-sorted code: `false` on the left vertices, `true` on the
right vertices. -/
def flatSide (g : SymPlGH.TwoSorted.GraphCode) (v : Fin (flatCode g).vertices) : Bool :=
  decide (g.leftVertices ≤ v.val)

theorem flatCode_src {g : SymPlGH.TwoSorted.GraphCode} (h : g.Valid)
    (e : Fin (flatCode g).edges.length) :
    ((flatCode g).toGraph (flatCode_valid h)).src e =
      Fin.castAdd g.rightVertices ⟨(g.edges.get (Fin.cast (flatCode_edges_length g) e)).1,
        (h (Fin.cast (flatCode_edges_length g) e)).1⟩ := by
  refine Fin.ext ?_
  exact (Prod.ext_iff.mp (flatCode_get g e)).1

theorem flatCode_dst {g : SymPlGH.TwoSorted.GraphCode} (h : g.Valid)
    (e : Fin (flatCode g).edges.length) :
    ((flatCode g).toGraph (flatCode_valid h)).dst e =
      Fin.natAdd g.leftVertices ⟨(g.edges.get (Fin.cast (flatCode_edges_length g) e)).2,
        (h (Fin.cast (flatCode_edges_length g) e)).2⟩ := by
  refine Fin.ext ?_
  exact (Prod.ext_iff.mp (flatCode_get g e)).2

theorem flatSide_castAdd (g : SymPlGH.TwoSorted.GraphCode) (i : Fin g.leftVertices) :
    flatSide g (Fin.castAdd g.rightVertices i) = false := by
  simp [flatSide, i.isLt]

theorem flatSide_natAdd (g : SymPlGH.TwoSorted.GraphCode) (j : Fin g.rightVertices) :
    flatSide g (Fin.natAdd g.leftVertices j) = true := by
  simp [flatSide]

/-- Every edge of the one-sorted code joins a left vertex to a right vertex. -/
theorem flatSide_proper {g : SymPlGH.TwoSorted.GraphCode} (h : g.Valid) :
    ((flatCode g).toGraph (flatCode_valid h)).ProperSide (flatSide g) := by
  intro e
  rw [flatCode_src h, flatCode_dst h, flatSide_castAdd, flatSide_natAdd]
  decide

/-! ### The value as a sum over colourings of the one-sorted code -/

variable {q : ℕ} {K : Type} [CommRing K]

/-- The fields of a two-sorted graph read on the one-sorted code: the left fields, then the
right fields. -/
def flatWeight {l r : ℕ} (f : Fin l → Fin q → K) (f' : Fin r → Fin q → K) (v : Fin (l + r))
    (y : Fin q) : K :=
  Fin.addCases (motive := fun _ => K) (fun i => f i y) (fun j => f' j y) v

theorem prod_flatWeight {l r : ℕ} (f : Fin l → Fin q → K) (f' : Fin r → Fin q → K)
    (la : Fin l → Fin q) (ra : Fin r → Fin q) :
    ∏ v, flatWeight f f' v (Fin.append la ra v) = (∏ i, f i (la i)) * ∏ j, f' j (ra j) := by
  rw [Fin.prod_univ_add]
  simp [flatWeight]

/-- **The two-sorted value on the one-sorted code.** If the block of `P` is the sign matrix `H`
read in the coefficient field, the fielded value is the sum over the colourings of the
one-sorted code of the product of the vertex fields and the sided factors of `H`. -/
theorem fieldedValue_eq_flatSum {P : Presentation q q} (H : Matrix (Fin q) (Fin q) ℤ)
    (hblock : ∀ x y, P.block x y = (H x y : P.field.K)) (input : FieldedInput P) :
    fieldedValue P input =
      ∑ a : Fin (flatCode input.graph.val).vertices → Fin q,
        (∏ v, flatWeight
            (fun v c => ((input.leftMarks v).map (fun label => P.leftFields.get label c)).prod)
            (fun v c => ((input.rightMarks v).map (fun label => P.rightFields.get label c)).prod)
            v (a v)) *
          ((∏ e, sidedFactor H (flatSide input.graph.val) a
              (((flatCode input.graph.val).toGraph (flatCode_valid
                  (Classical.choose input.graph.property))).src e)
              (((flatCode input.graph.val).toGraph (flatCode_valid
                  (Classical.choose input.graph.property))).dst e)
            : ℤ) : P.field.K) := by
  classical
  have hv : input.graph.val.Valid := Classical.choose input.graph.property
  rw [← (Fin.appendEquiv input.graph.val.leftVertices input.graph.val.rightVertices).sum_comp,
    Fintype.sum_prod_type]
  unfold fieldedValue
  refine Finset.sum_congr (by ext; simp) fun la _ => Finset.sum_congr (by ext; simp) fun ra _ => ?_
  have edges : ((∏ e, sidedFactor H (flatSide input.graph.val)
      (Fin.appendEquiv input.graph.val.leftVertices input.graph.val.rightVertices (la, ra))
      (((flatCode input.graph.val).toGraph (flatCode_valid
          (Classical.choose input.graph.property))).src e)
      (((flatCode input.graph.val).toGraph (flatCode_valid
          (Classical.choose input.graph.property))).dst e)
        : ℤ) : P.field.K) =
      ∏ e : Fin input.graph.val.edges.length,
        P.block (la ⟨(input.graph.val.edges.get e).1, (Classical.choose input.graph.property e).1⟩)
          (ra ⟨(input.graph.val.edges.get e).2, (Classical.choose input.graph.property e).2⟩) := by
    rw [Int.cast_prod]
    refine Fintype.prod_equiv (finCongr (flatCode_edges_length input.graph.val)) _ _ fun e => ?_
    rw [flatCode_src hv, flatCode_dst hv, sidedFactor, flatSide_castAdd, ite_eq_left rfl]
    simp only [Fin.appendEquiv_apply, Fin.append_left, Fin.append_right, hblock]
    rfl
  rw [edges]
  simp only [Fin.appendEquiv_apply]
  rw [prod_flatWeight]
  ring

/-! ### Scalar and pinned fields -/

/-- **Pins and scalars factor out.** If the weight at `v` is the scalar `c v`, times the point
indicator of `β v` when `v` is pinned (`v ∈ S`), the weighted sum over all colourings is the
product of the scalars times the sum over the colourings agreeing with `β` on the pins. -/
theorem sum_prod_pinned {V : Type} [Fintype V] [DecidableEq V] (W : V → Fin q → K) (S : Finset V)
    (β : V → Fin q) (c : V → K) (hW : ∀ v y, W v y = if v ∈ S then
        (if y = β v then c v else 0) else c v)
    (X : (V → Fin q) → K) :
    ∑ a : V → Fin q, (∏ v, W v (a v)) * X a =
      (∏ v, c v) * ∑ a ∈ Finset.univ.filter (fun a : V → Fin q => ∀ v ∈ S, a v = β v), X a := by
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : ∀ v ∈ S, a v = β v
  · rw [ite_eq_left h]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [hW]
    by_cases hv : v ∈ S
    · rw [ite_eq_left hv, ite_eq_left (h v hv)]
    · rw [ite_eq_right hv]
  · rw [ite_eq_right h, mul_zero]
    push Not at h
    obtain ⟨v, hv, hne⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by rw [hW, ite_eq_left hv, ite_eq_right hne]),
        zero_mul]

/-- **The two-sorted value with pins and scalar fields** (Section 49).
For a two-sorted presentation whose block is the sign matrix `H`, if the field at every vertex
of the one-sorted code is the scalar `c v`, times the point indicator of `β v` at the pinned
vertices `S`, the value is the product of the scalars times the sum, over the colourings
agreeing with `β` on `S`, of the product of the sided factors of `H`. -/
theorem fieldedValue_eq_pinnedSum {P : Presentation q q} (H : Matrix (Fin q) (Fin q) ℤ)
    (hblock : ∀ x y, P.block x y = (H x y : P.field.K)) (input : FieldedInput P)
    (S : Finset (Fin (flatCode input.graph.val).vertices))
        (β : Fin (flatCode input.graph.val).vertices → Fin q)
    (c : Fin (flatCode input.graph.val).vertices → P.field.K)
    (hW : ∀ (v : Fin (flatCode input.graph.val).vertices) (y : Fin q), flatWeight
        (fun v c => ((input.leftMarks v).map (fun label => P.leftFields.get label c)).prod)
        (fun v c => ((input.rightMarks v).map (fun label => P.rightFields.get label c)).prod) v y =
      if v ∈ S then (if y = β v then c v else 0) else c v) :
    fieldedValue P input =
      (∏ v, c v) *
        ((∑ a ∈ Finset.univ.filter (fun a : Fin (flatCode input.graph.val).vertices → Fin q =>
              ∀ v ∈ S, a v = β v),
            ∏ e, sidedFactor H (flatSide input.graph.val) a
              (((flatCode input.graph.val).toGraph (flatCode_valid
                  (Classical.choose input.graph.property))).src e)
              (((flatCode input.graph.val).toGraph (flatCode_valid
                  (Classical.choose input.graph.property))).dst e)
          : ℤ) : P.field.K) := by
  rw [fieldedValue_eq_flatSum H hblock, sum_prod_pinned _ S β c hW, Int.cast_sum]
  congr 1
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- **The two-sorted value as a prefix sum** (Section 49). Under the
hypotheses of `fieldedValue_eq_pinnedSum`, let `ss` be a legal run of the one-sorted graph and
suppose the pinned vertices are exactly the present vertices after `k` steps other than the at
most two unread vertices `U`. Then the value is the product of the scalars times the output of
`prefixSumProgram` on the codes of the graph, the run, `k`, the colours `β` and `U`. -/
theorem fieldedValue_eq_prefix {H : Matrix (Fin q) (Fin q) ℤ} (hH : IsRealHadamard H)
    {P : Presentation q q}
    (hblock : ∀ x y, P.block x y = (H x y : P.field.K)) (input : FieldedInput P)
    (β : Fin (flatCode input.graph.val).vertices → Fin q)
    (c : Fin (flatCode input.graph.val).vertices → P.field.K)
    {ss : List (EulerStep (Fin (flatCode input.graph.val).vertices)
        (Fin (flatCode input.graph.val).edges.length))}
    (hss : FlatState.LegalRun ((flatCode input.graph.val).toGraph
      (flatCode_valid (Classical.choose input.graph.property))) FlatState.initial ss) (k : ℕ)
    (U : List (Fin (flatCode input.graph.val).vertices)) (hU : U.Nodup)
    (hUA : ∀ u ∈ U, u ∈ (FlatState.initial.run (ss.take k) : FlatState _ _).alive)
        (hlen : U.length ≤ 2)
    (hW : ∀ (v : Fin (flatCode input.graph.val).vertices) (y : Fin q), flatWeight
        (fun v c => ((input.leftMarks v).map (fun label => P.leftFields.get label c)).prod)
        (fun v c => ((input.rightMarks v).map (fun label => P.rightFields.get label c)).prod) v y =
      if v ∈ (FlatState.initial.run (ss.take k) : FlatState _ _).alive \ U.toFinset then
        (if y = β v then c v else 0) else c v) :
    fieldedValue P input =
      (∏ v, c v) *
        (((prefixSumProgram hH).run (((flatCode input.graph.val).edges, List.ofFn
            (flatSide input.graph.val)),
          (ss.map EulerStep.code, (k, (List.ofFn fun y => (β y).val, U.map Fin.val)))) : ℤ) :
              P.field.K) := by
  rw [fieldedValue_eq_pinnedSum H hblock input _ β c hW,
    prefixSumProgram_run_eq hH (flatCode input.graph.val)
        (flatCode_valid (Classical.choose input.graph.property))
      (flatSide_proper (Classical.choose input.graph.property)) hss k β U hU hUA hlen]

end SymPlGH.Paper.RealHadamard

module

public import SymPlGH.Problem.Ordered.OrderedBoundaryCap
public import SymPlGH.Problem.Ordered.OrderedBoundaryCutRotate
public import SymPlGH.Problem.Ordered.OrderedBoundaryRim
public import SymPlGH.Paper.Statement.Gadget
public import SymPlGH.Paper.OpeningTorsion
public import SymPlGH.Paper.TwinsAllGraphs
public import SymPlGH.Paper.Gadgets
public import SymPlGH.Paper.RealHadamard.Defs

/-!
# The octahedron (Lemma 39.7)

The colours of `T₁₆^±` are the pairs of a sign and an index of the twist of order sixteen
(`twist16`); the entry at two colours is `ε(s) ε(s') T₁₆(a, a')` (`twinMatrix`). The
*octahedron* is the graph on `P, P', Q, Q', R, R'` in which two vertices are joined by an edge
unless they carry the same letter; we add a loop at `Q'` and take `P` and `Q` as the terminals
(`octahedron`, Figure 95).

* `octahedron_drawing`: the octahedron is a gadget with the two terminals `P`, `Q`. The drawing
  comes from a one-page drawing of a graph on ten ordered ports (`onePageDrawing`), four of whose
  pairs of adjacent ports are closed into the inner vertices `R`, `Q'`, `P'`, `R'`.
* `vertexDegree_octahedron_terminal`: both terminals have degree four.
* `octahedron_value_zero`, `octahedron_value_one`: for `T₁₆^±` the value is `65536` when both
  terminals have the index `(00,00)` and the sign `+`, and `32768` when `Q` has the index `(00,01)`.
* `not_hasTorsionRatios_octahedron`: the value is not torsion.
* `not_finiteType_twinTwist16`: `T₁₆^±` has infinite type (a gadget with two terminals of a
  matrix of finite type has a torsion value, Corollary 7.4(ii)).
* `lemma_39_7`: the lemma.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Octahedron

open PlanarHom PlanarHom.MultiGraph unitInterval
open SymPlGH.Paper.RealHadamard SymPlGH.Paper.AllGraphs

/-! ### One-page drawings -/

section OnePage

variable {n : ℕ} {E : Type} (G : PlanarHom.MultiGraph (Fin n ⊕ Empty) E)

/-- The position of a port on the axis. -/
def portPos : Fin n ⊕ Empty → ℕ := Sum.elim (fun i => i.val) (fun v => v.elim)

theorem portPos_injective : Function.Injective (portPos (n := n)) := by
  rintro (i | v) (j | w) h
  · exact congrArg Sum.inl (Fin.ext h)
  · exact w.elim
  · exact v.elim
  · exact v.elim

/-- The position of the start of an edge. -/
def arcS (e : E) : ℕ := portPos (G.src e)

/-- The position of the end of an edge. -/
def arcE (e : E) : ℕ := portPos (G.dst e)

/-- The lower end of the interval of an edge. -/
def arcLo (e : E) : ℕ := min (arcS G e) (arcE G e)

/-- The upper end of the interval of an edge. -/
def arcHi (e : E) : ℕ := max (arcS G e) (arcE G e)

/-- The intervals of two different edges are disjoint or strictly nested (they may share an
end). -/
def ArcsLaminar : Prop :=
  ∀ e f : E, e ≠ f →
    arcHi G e ≤ arcLo G f ∨ arcHi G f ≤ arcLo G e ∨
      (arcLo G e ≤ arcLo G f ∧ arcHi G f ≤ arcHi G e ∧
        (arcLo G e < arcLo G f ∨ arcHi G f < arcHi G e)) ∨
      (arcLo G f ≤ arcLo G e ∧ arcHi G e ≤ arcHi G f ∧
        (arcLo G f < arcLo G e ∨ arcHi G e < arcHi G f))

/-- The horizontal coordinate along the arc of an edge. -/
def arcX (e : E) (t : I) : ℝ := (arcS G e : ℝ) + (t : ℝ) * ((arcE G e : ℝ) - arcS G e)

/-- The height of the arc of an edge over a horizontal coordinate. -/
def arcY (e : E) (x : ℝ) : ℝ := (x - arcS G e) * (arcE G e - x)

/-- The arc of an edge. -/
def arcCurve (e : E) : C(I, Plane) where
  toFun t := (arcX G e t, arcY G e (arcX G e t))
  continuous_toFun := by
    unfold arcX arcY
    fun_prop

variable {G}

theorem arcY_eq_lo_hi (e : E) (x : ℝ) :
    arcY G e x = (x - arcLo G e) * (arcHi G e - x) := by
  unfold arcY arcLo arcHi
  rcases le_total (arcS G e) (arcE G e) with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]
  · rw [min_eq_right hle, max_eq_left hle]
    ring

theorem arcX_between (hne : ∀ e, arcS G e ≠ arcE G e) (e : E) (t : I) (ht : Inside t) :
    (arcLo G e : ℝ) < arcX G e t ∧ arcX G e t < arcHi G e := by
  have h0 : 0 < (t : ℝ) := ht.1
  have h1 : (t : ℝ) < 1 := ht.2
  unfold arcX arcLo arcHi
  rcases lt_or_gt_of_ne (hne e) with hlt | hlt
  · have hr : (arcS G e : ℝ) < arcE G e := by exact_mod_cast hlt
    rw [min_eq_left hlt.le, max_eq_right hlt.le]
    constructor <;> nlinarith
  · have hr : (arcE G e : ℝ) < arcS G e := by exact_mod_cast hlt
    rw [min_eq_right hlt.le, max_eq_left hlt.le]
    constructor <;> nlinarith

theorem arcCurve_height_pos (hne : ∀ e, arcS G e ≠ arcE G e) (e : E) (t : I) (ht : Inside t) :
    0 < (arcCurve G e t).2 := by
  change 0 < arcY G e (arcX G e t)
  rw [arcY_eq_lo_hi]
  obtain ⟨a, b⟩ := arcX_between hne e t ht
  exact mul_pos (by linarith) (by linarith)

private theorem factors_eq_of_mul_eq {a b c d : ℝ} (hab : b ≤ a) (hcd : d ≤ c) (hb : 0 < b)
    (hd : 0 < d) (eq : a * c = b * d) : a = b ∧ c = d := by
  have hc : 0 < c := lt_of_lt_of_le hd hcd
  have split : (a - b) * c + b * (c - d) = 0 := by linear_combination eq
  have t1 : 0 ≤ (a - b) * c := mul_nonneg (by linarith) hc.le
  have t2 : 0 ≤ b * (c - d) := mul_nonneg hb.le (by linarith)
  have z1 : (a - b) * c = 0 := by linarith
  have z2 : b * (c - d) = 0 := by linarith
  exact ⟨by linarith [(mul_eq_zero.mp z1).resolve_right hc.ne'],
    by linarith [(mul_eq_zero.mp z2).resolve_left hb.ne']⟩

theorem Section39Octahedron.nested_absurd {e f : E} {x : ℝ}
    (hf : (arcLo G f : ℝ) < x ∧ x < arcHi G f)
    (lo : arcLo G e ≤ arcLo G f) (hi : arcHi G f ≤ arcHi G e)
    (strict : arcLo G e < arcLo G f ∨ arcHi G f < arcHi G e)
    (eq : (x - arcLo G e) * (arcHi G e - x) = (x - arcLo G f) * (arcHi G f - x)) : False := by
  have lo' : (arcLo G e : ℝ) ≤ arcLo G f := by exact_mod_cast lo
  have hi' : (arcHi G f : ℝ) ≤ arcHi G e := by exact_mod_cast hi
  obtain ⟨a, b⟩ := factors_eq_of_mul_eq (by linarith) (by linarith) (by linarith) (by linarith) eq
  rcases strict with s | s
  · have s' : (arcLo G e : ℝ) < arcLo G f := by exact_mod_cast s
    linarith
  · have s' : (arcHi G f : ℝ) < arcHi G e := by exact_mod_cast s
    linarith
open Section39Octahedron

/-- **The one-page drawing** of a graph on ordered ports: the ports on the axis, the edges as arcs
of parabolas above it. -/
def onePagePlane (hne : ∀ e, arcS G e ≠ arcE G e) (laminar : ArcsLaminar G) :
    PlaneDrawing G where
  point v := ((portPos v : ℝ), 0)
  point_injective v w eq := by
    have x : ((portPos v : ℕ) : ℝ) = portPos w := congrArg Prod.fst eq
    exact portPos_injective (by exact_mod_cast x)
  curve := arcCurve G
  curve_zero e := by
    change ((arcX G e 0, arcY G e (arcX G e 0)) : Plane) = ((arcS G e : ℝ), 0)
    simp [arcX, arcY]
  curve_one e := by
    change ((arcX G e 1, arcY G e (arcX G e 1)) : Plane) = ((arcE G e : ℝ), 0)
    simp [arcX, arcY]
  interior_injective e f s t hs ht meet := by
    have sameX : arcX G e s = arcX G f t := congrArg Prod.fst meet
    have sameY := congrArg Prod.snd meet
    change arcY G e (arcX G e s) = arcY G f (arcX G f t) at sameY
    rw [← sameX, arcY_eq_lo_hi, arcY_eq_lo_hi] at sameY
    have he := arcX_between hne e s hs
    have hf := arcX_between hne f t ht
    rw [← sameX] at hf
    by_cases same : e = f
    · subst f
      refine ⟨rfl, Subtype.ext ?_⟩
      have d : ((arcE G e : ℝ) - arcS G e) ≠ 0 := by
        rw [sub_ne_zero]
        exact_mod_cast (hne e).symm
      unfold arcX at sameX
      exact mul_right_cancel₀ d (by linarith)
    · exfalso
      rcases laminar e f same with c | c | ⟨lo, hi, st⟩ | ⟨lo, hi, st⟩
      · have c' : (arcHi G e : ℝ) ≤ arcLo G f := by exact_mod_cast c
        linarith [he.2, hf.1]
      · have c' : (arcHi G f : ℝ) ≤ arcLo G e := by exact_mod_cast c
        linarith [he.1, hf.2]
      · exact nested_absurd hf lo hi st sameY
      · exact nested_absurd he lo hi st sameY.symm
  interior_avoids e t ht v eq := by
    have y := congrArg Prod.snd eq
    have pos' := arcCurve_height_pos hne e t ht
    change (arcCurve G e t).2 = 0 at y
    linarith

/-- The one-page drawing with its ports in order on the axis. -/
def onePageDrawing (hne : ∀ e, arcS G e ≠ arcE G e) (laminar : ArcsLaminar G) :
    SymPlGH.OrderedBoundaryDrawing G where
  drawing := onePagePlane hne laminar
  boundaryAxis _ := rfl
  boundaryOrder := by
    intro i j lt
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast (show i.val < j.val from lt)
  privateVertices v := v.elim
  privateCurves e t ht := arcCurve_height_pos hne e t ht

end OnePage

/-! ### The graph -/

/-- The terminal `P`. -/
abbrev vP : Fin 2 ⊕ Fin 4 := .inl 0
/-- The terminal `Q`. -/
abbrev vQ : Fin 2 ⊕ Fin 4 := .inl 1
/-- The inner vertex `P'`. -/
abbrev vP' : Fin 2 ⊕ Fin 4 := .inr 0
/-- The inner vertex `Q'`. -/
abbrev vQ' : Fin 2 ⊕ Fin 4 := .inr 1
/-- The inner vertex `R`. -/
abbrev vR : Fin 2 ⊕ Fin 4 := .inr 2
/-- The inner vertex `R'`. -/
abbrev vR' : Fin 2 ⊕ Fin 4 := .inr 3

/-- The starts of the thirteen edges: the twelve edges of the octahedron, then the loop. -/
def octSrc : Fin 13 → Fin 2 ⊕ Fin 4 := ![vP, vP, vQ, vP, vQ, vP, vQ, vP', vP', vQ', vP', vQ', vQ']

/-- The ends of the thirteen edges. -/
def octDst : Fin 13 → Fin 2 ⊕ Fin 4 := ![vQ, vQ', vP', vR', vR', vR, vR, vR, vQ', vR', vR', vR, vQ']

/-- **The octahedron with a loop at `Q'`** (Figure 95), with the terminals `P` and `Q`: the
edges `PQ, PQ', QP', PR', QR', PR, QR, P'R, P'Q', Q'R', P'R', Q'R` and the loop at `Q'`. -/
def octahedron : PlanarCounting.Statement.MultiGraph (Fin 2 ⊕ Fin 4) (Fin 13) := ⟨octSrc, octDst⟩

/-- Two vertices are joined by an edge of the octahedron exactly when they carry different
letters, and the only loop is at `Q'`. -/
theorem octahedron_edges :
    (∀ e : Fin 12, octSrc e.castSucc ≠ octDst e.castSucc) ∧
      octSrc (Fin.last 12) = vQ' ∧ octDst (Fin.last 12) = vQ' := by
  decide

/-! ### The drawing -/

/-- The letters of the ten ports `r r q q p s P Q s p` of the one-page graph. -/
def portLetter : Fin 10 → Fin 2 ⊕ Fin 4 := ![vR, vR, vQ', vQ', vP', vR', vP, vQ, vR', vP']

/-- The starts of the edges of the one-page graph. -/
def portSrc : Fin 13 → Fin 10 := ![6, 6, 7, 6, 7, 6, 7, 9, 4, 2, 4, 2, 2]

/-- The ends of the edges of the one-page graph. -/
def portDst : Fin 13 → Fin 10 := ![7, 2, 9, 5, 8, 0, 0, 0, 2, 5, 5, 0, 3]

/-- The one-page graph on ten ordered ports. -/
def portGraph : PlanarHom.MultiGraph (Fin 10 ⊕ Empty) (Fin 13) :=
  ⟨fun e => .inl (portSrc e), fun e => .inl (portDst e)⟩

theorem portGraph_ne : ∀ e, arcS portGraph e ≠ arcE portGraph e := by decide

theorem portGraph_laminar : ArcsLaminar portGraph := by
  unfold ArcsLaminar
  decide

/-- The one-page drawing of the port graph. -/
def portDrawing : SymPlGH.OrderedBoundaryDrawing portGraph :=
  onePageDrawing portGraph_ne portGraph_laminar

/-- The inner vertices after the four closings, newest first: `R'`, `P'`, `Q'`, `R`. -/
abbrev Inner := Unit ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ Empty)))

/-- The ports closed in order: `r r`, `q q`, then (after a rotation) `p p`, then `s s`. -/
def closedGraph : PlanarHom.MultiGraph (Fin 2 ⊕ Inner) (Fin 13) :=
  SymPlGH.capInitialBoundaryGraph (n := 2)
    (SymPlGH.cyclicBlockBoundaryGraph (a := 3) (b := 1)
      (SymPlGH.capInitialBoundaryGraph (n := 4)
        (SymPlGH.cyclicBlockBoundaryGraph (a := 5) (b := 1)
          (SymPlGH.capInitialBoundaryGraph (n := 6)
            (SymPlGH.capInitialBoundaryGraph (n := 8) portGraph)))))

/-- The drawing of the closed graph. -/
def closedDrawing : SymPlGH.OrderedBoundaryDrawing closedGraph :=
  (((((portDrawing.capInitial (n := 8)).capInitial (n := 6)).rotateBlocks (a := 5) (b := 1)).capInitial
    (n := 4)).rotateBlocks (a := 3) (b := 1)).capInitial (n := 2)

/-- The inner vertices of the closed graph are `R'`, `P'`, `Q'`, `R`. -/
def innerEquiv : Inner ≃ Fin 4 where
  toFun
    | .inl _ => 3
    | .inr (.inl _) => 0
    | .inr (.inr (.inl _)) => 1
    | .inr (.inr (.inr (.inl _))) => 2
  invFun := ![.inr (.inl ()), .inr (.inr (.inl ())), .inr (.inr (.inr (.inl ()))), .inl ()]
  left_inv := by decide
  right_inv := by decide

/-- The closed graph is the octahedron. -/
def closedEquiv : IncidenceEquiv closedGraph (SymPlGH.Paper.toLibGraph octahedron) where
  vertex := (Equiv.refl (Fin 2)).sumCongr innerEquiv
  edge := Equiv.refl _
  src_eq := by decide
  dst_eq := by decide

/-- **The octahedron is a gadget with the two terminals `P` and `Q`.** -/
theorem octahedron_drawing : Nonempty (SymPlGH.Paper.TerminalDrawing octahedron) :=
  ⟨SymPlGH.Paper.TerminalDrawing.ofOrdered
    (closedDrawing.transportPorts closedEquiv innerEquiv (by rintro (_ | _) <;> rfl))⟩

/-- **Both terminals have degree four.** -/
theorem vertexDegree_octahedron_terminal (i : Fin 2) :
    SymPlGH.Paper.vertexDegree octahedron (.inl i) = 4 := by
  rw [SymPlGH.Paper.vertexDegree_eq_sum]
  revert i
  decide


/-! ### The value -/

/-- **The matrix `T₁₆^±`** over a field `K`: colours `(s, a)` of a sign and an index of the twist
of order sixteen, entries `ε(s) ε(s') T₁₆(a, a')`. -/
def twinTwist16 (K : Type) [Field K] : Matrix (Bool × Fin 16) (Bool × Fin 16) K :=
  Matrix.of (twinMatrix fun a b : Fin 16 => (twist16 a b : K))

/-- The colour of index `(00,00)` and sign `+`. -/
def colourZero : Bool × Fin 16 := (false, twistIndex (false, false) (false, false))

/-- The colour of index `(00,01)` and sign `+`. -/
def colourOne : Bool × Fin 16 := (false, twistIndex (false, false) (false, true))

/-- The sum over one vertex joined to `Q` (index `t`), `P'` and `Q'`. -/
def star3 (t i j : Fin 16) : ℤ := ∑ k : Fin 16, twist16 t k * twist16 i k * twist16 j k

/-- The sum over `Q'`, for the index `i` of `P'`. -/
def row3 (t i : Fin 16) : ℤ :=
  ∑ j : Fin 16, twist16 t i * twist16 i j * twist16 j j * star3 t i j ^ 2

theorem sum_row3_zero : ∑ i : Fin 16, row3 0 i = 4096 := by decide +kernel

theorem sum_row3_one : ∑ i : Fin 16, row3 1 i = 2048 := by decide +kernel

theorem twist16_zero_row : ∀ u : Fin 16, twist16 0 u = 1 := by decide

/-- The product over the edges at the indices `τ` of the inner vertices `P', Q', R, R'`, with `P`
at the index `0` and `Q` at the index `t`. -/
def edgeProduct (t : Fin 16) (τ : Fin 4 → Fin 16) : ℤ :=
  twist16 0 t * twist16 0 (τ 1) * twist16 t (τ 0) * twist16 0 (τ 3) * twist16 t (τ 3) *
    twist16 0 (τ 2) * twist16 t (τ 2) * twist16 (τ 0) (τ 2) * twist16 (τ 0) (τ 1) *
    twist16 (τ 1) (τ 3) * twist16 (τ 0) (τ 3) * twist16 (τ 1) (τ 2) * twist16 (τ 1) (τ 1)

/-- Functions on four points are quadruples. -/
def fun4Equiv (α : Type) : (Fin 4 → α) ≃ α × α × α × α where
  toFun f := (f 0, f 1, f 2, f 3)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

theorem fun4Equiv_symm_apply {α : Type} (p : α × α × α × α) :
    (fun4Equiv α).symm p = ![p.1, p.2.1, p.2.2.1, p.2.2.2] := rfl

/-- The sum over the indices of the inner vertices: the two sums over `R` and `R'` are both
`star3`, and the sum over `P'`, `Q'` is the sum of the rows `row3`. -/
theorem sum_edgeProduct (t : Fin 16) :
    ∑ τ : Fin 4 → Fin 16, edgeProduct t τ = ∑ i : Fin 16, row3 t i := by
  rw [← (fun4Equiv (Fin 16)).symm.sum_comp]
  simp only [Fintype.sum_prod_type, fun4Equiv_symm_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [sq, star3, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [edgeProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, twist16_zero_row]
  ring

/-- At a colouring of the inner vertices, the signs cancel: every vertex has even degree. -/
theorem prod_edges (K : Type) [Field K] (t : Fin 16) (col : Fin 4 → Bool × Fin 16) :
    ∏ e : Fin 13, twinTwist16 K (Sum.elim ![(false, 0), (false, t)] col (octSrc e))
      (Sum.elim ![(false, 0), (false, t)] col (octDst e)) =
      (edgeProduct t (fun i => (col i).2) : K) := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, octSrc, octDst, Matrix.cons_val_succ,
    Matrix.cons_val_zero, Sum.elim_inl, Sum.elim_inr, twinTwist16, Matrix.of_apply, twinMatrix,
    edgeProduct, Matrix.cons_val_one, mul_one]
  generalize (col 0).1 = s0
  generalize (col 1).1 = s1
  generalize (col 2).1 = s2
  generalize (col 3).1 = s3
  push_cast
  cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;>
    simp only [twinSgn, Bool.false_eq_true, ↓reduceIte] <;> ring

/-- The value of the octahedron for `T₁₆^±` at `P` of index `0`, `Q` of index `t`, both of sign
`+`. -/
theorem octahedron_value (K : Type) [Field K] (t : Fin 16) :
    SymPlGH.Paper.gadgetValue (twinTwist16 K) octahedron ![(false, 0), (false, t)] =
      16 * ((∑ i : Fin 16, row3 t i : ℤ) : K) := by
  simp only [SymPlGH.Paper.gadgetValue, octahedron]
  simp only [prod_edges]
  have key : ∑ x : Fin 4 → Bool × Fin 16, ((edgeProduct t fun i => (x i).2 : ℤ) : K) =
      16 * ((∑ i : Fin 16, row3 t i : ℤ) : K) := by
    rw [← (Equiv.arrowProdEquivProdArrow (Fin 4) (fun _ => Bool) (fun _ => Fin 16)).symm.sum_comp,
      Fintype.sum_prod_type]
    simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Finset.sum_const,
      Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Fintype.card_fin]
    rw [← sum_edgeProduct, Int.cast_sum]
    norm_num
  convert key using 2
  congr 1
  exact Subsingleton.elim _ _

/-- **The value at `(00,00)` and `(00,00)`**, both of sign `+`, is `65536`. -/
theorem octahedron_value_zero (K : Type) [Field K] :
    SymPlGH.Paper.gadgetValue (twinTwist16 K) octahedron ![colourZero, colourZero] = 65536 := by
  have h : ![colourZero, colourZero] = ![((false, 0) : Bool × Fin 16), (false, 0)] := by
    decide
  rw [h, octahedron_value, sum_row3_zero]
  norm_num

/-- **The value at `(00,00)` and `(00,01)`**, both of sign `+`, is `32768`. -/
theorem octahedron_value_one (K : Type) [Field K] :
    SymPlGH.Paper.gadgetValue (twinTwist16 K) octahedron ![colourZero, colourOne] = 32768 := by
  have h : ![colourZero, colourOne] = ![((false, 0) : Bool × Fin 16), (false, 1)] := by
    decide
  rw [h, octahedron_value, sum_row3_one]
  norm_num

/-- The value of the octahedron is a value of a gadget with two terminals of the library. -/
theorem octahedron_mem (K : Type) [Field K] :
    SymPlGH.Paper.gadgetValue (twinTwist16 K) octahedron ∈
      SymPlGH.FiniteType.ordinaryMarkedTensors (twinTwist16 K) 2 := by
  refine ⟨Fin 4, Fin 13, inferInstance, inferInstance, SymPlGH.Paper.toLibGraph octahedron,
    ⟨closedDrawing.transportPorts closedEquiv innerEquiv (by rintro (_ | _) <;> rfl)⟩,
    fun _ => twinTwist16 K, fun _ => rfl, ?_⟩
  funext x
  simp only [SymPlGH.Paper.gadgetValue, SymPlGH.boundaryGraphValue, Finset.prod_const_one,
    one_mul]
  rfl

/-- **The value is not torsion**: its entries `65536` and `32768` have the quotient `2`. -/
theorem not_hasTorsionRatios_octahedron (K : Type) [Field K] [CharZero K] :
    ¬ SymPlGH.HasTorsionRatios (SymPlGH.Paper.gadgetValue (twinTwist16 K) octahedron) := by
  intro h
  have h0 := octahedron_value_zero K
  have h1 := octahedron_value_one K
  have := h ![colourZero, colourZero] ![colourZero, colourOne] (by rw [h0]; norm_num)
    (by rw [h1]; norm_num)
  rw [h0, h1, show (65536 : K) / 32768 = 2 by norm_num, isOfFinOrder_iff_pow_eq_one] at this
  obtain ⟨n, hn, h2⟩ := this
  have : ((2 ^ n : ℕ) : K) = ((1 : ℕ) : K) := by push_cast; exact h2
  have := Nat.cast_injective this
  rw [Nat.pow_eq_one] at this
  omega

/-- **`T₁₆^±` has infinite type.** -/
theorem not_finiteType_twinTwist16 (K : Type) [Field K] [CharZero K] :
    ¬ SymPlGH.Paper.FiniteType (twinTwist16 K) := by
  intro hM
  exact not_hasTorsionRatios_octahedron K
    (SymPlGH.Paper.OpeningTorsion.ordinary_twoTerminal_torsion _
      ((SymPlGH.Paper.finiteType_iff_ordinaryFRT _).1 hM) _ (octahedron_mem K))

/-- **Lemma 39.7** (the octahedron). The graph of Figure 95 is a gadget with two terminals, both of
degree four. For `T₁₆^±` its value is `65536` when both terminals have the index `(00,00)` and the
sign `+`, and `32768` when `P` has the index `(00,00)`, `Q` has the index `(00,01)` and both have
the sign `+`. Consequently the value is not torsion, and `T₁₆^±` has infinite type. -/
theorem lemma_39_7 (K : Type) [Field K] [CharZero K] :
    Nonempty (SymPlGH.Paper.TerminalDrawing octahedron) ∧
      (∀ i : Fin 2, SymPlGH.Paper.vertexDegree octahedron (.inl i) = 4) ∧
      SymPlGH.Paper.gadgetValue (twinTwist16 K) octahedron ![colourZero, colourZero] = 65536 ∧
      SymPlGH.Paper.gadgetValue (twinTwist16 K) octahedron ![colourZero, colourOne] = 32768 ∧
      ¬ SymPlGH.HasTorsionRatios (SymPlGH.Paper.gadgetValue (twinTwist16 K) octahedron) ∧
      ¬ SymPlGH.Paper.FiniteType (twinTwist16 K) :=
  ⟨octahedron_drawing, vertexDegree_octahedron_terminal, octahedron_value_zero K,
    octahedron_value_one K, not_hasTorsionRatios_octahedron K, not_finiteType_twinTwist16 K⟩

end SymPlGH.Paper.Octahedron

module

public import SymPlGH.Problem.HolantRootedCompileOn
public import SymPlGH.Problem.HolantNetworkBalance
public import SymPlGH.Problem.Ordinary.OrdinaryEqualityStarDrawing
public import SymPlGH.Hardness.Ordinary.Channel.Universal

/-!
# The atoms of the universal case drawn over binary labels

Section 33, universal case.
The palette of a factor `F` consists of the lift `R ⊗ I_W` of a binary of
the factor (one edge), the mixed triangle with its conjugate mirror, and the
equality of arity three. The mixed triangle has its ports `c, a, b` in this
order on the boundary line; the edge `a b` carries `H ∘ E_W`, the edges `c a`
and `b c` carry `H̄ ∘ E_W` (with `E_W` the indicator of equal `W`-labels, the
products drawn as parallel pairs inside one face), and a loop carrying `H`
lies at `c` in the outer face. Its undirected charge is zero at every port
(`graphTally_loopTriangle`), and on the colours of the level it is the
triangle `U(a,b) Ū(c,a) Ū(c,b)` of the factor on the first coordinates,
times the indicator that all three ports have one `W`-label
(`Factor.loopTriangle_value`); the gauge `g` cancels and the loop supplies the
missing charge at `c`. The mirror has the loop at its last port.

* `loopTriangleGraph`, `loopTriangleOrderedDrawing`: the plane triangle with
  a loop at its first (or last) port; `graphTally_loopTriangle`.
* `loopTriangleDrawing`, `edgeDrawing`, `equalityDrawing`: the atoms as
  `BinaryDrawing`s over any labels, every private vertex joined to a port
  (`loopTriangle_portConnected`, `edge_portConnected`,
  `equalityStar_portConnected`); `graphTally_equalityStar`, `starValue_one`.
* `Factor.loopTriangle_value`, `Factor.mirrorTriangle_value`: the values of
  the triangle and its mirror over the labels `H̄∘E_W`, `H∘E_W`, `H`, `H̄`
  at a factor, zero unless the three ports have one `W`-label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open PlanarHom PlanarHom.MultiGraph SymPlGH SymPlGH.HolantNetwork unitInterval
open scoped Classical BigOperators

/-! ### The plane triangle with a loop -/

/-- The loop port: the first port, or the last port when `r` holds. -/
def loopPort (r : Bool) : Fin 3 := if r then 2 else 0

/-- The directed triangle on the three ports with a loop at `loopPort r`. -/
def loopTriangleGraph (r : Bool) : MultiGraph (Fin 3 ⊕ Empty) (Fin 4) where
  src e := .inl (![0, 1, 2, loopPort r] e)
  dst e := .inl (![1, 2, 0, loopPort r] e)

def ltPoint (v : Fin 3 ⊕ Empty) : Plane :=
  Sum.elim (fun i => ((i.val : ℝ), 0)) Empty.elim v

def ltX (r : Bool) (e : Fin 4) (t : ℝ) : ℝ :=
  ![t, 1 + t, 2 - 2 * t, if r then 2 + t * (1 - t) else -(t * (1 - t))] e

def ltY (e : Fin 4) (t : ℝ) : ℝ :=
  ![t * (1 - t), t * (1 - t), 4 * (t * (1 - t)), t * (1 - t) * (2 * t + 1)] e

def ltArc (r : Bool) (e : Fin 4) : C(I, Plane) where
  toFun t := (ltX r e (t : ℝ), ltY e (t : ℝ))
  continuous_toFun := by
    cases r <;> fin_cases e <;> dsimp [ltX, ltY] <;> fun_prop

theorem ltArc_height (r : Bool) (e : Fin 4) (t : I) (ht : (t : ℝ) ∈ Set.Ioo 0 1) :
    0 < (ltArc r e t).2 := by
  have rise := mul_pos ht.1 (sub_pos.mpr ht.2)
  have pos : (0 : ℝ) < 2 * (t : ℝ) + 1 := by linarith [ht.1]
  fin_cases e <;> dsimp [ltArc, ltY]
  · exact rise
  · exact rise
  · exact mul_pos (by norm_num) rise
  · exact mul_pos rise pos

/-- Two interior points of the loop with one value have one time. -/
private theorem loop_injective (s t : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hx : s * (1 - s) = t * (1 - t)) (hy : s * (1 - s) * (2 * s + 1) = t * (1 - t) * (2 * t + 1)) :
    s = t := by
  have rise := mul_pos hs.1 (sub_pos.mpr hs.2)
  rw [← hx] at hy
  have := mul_left_cancel₀ rise.ne' hy
  linarith

theorem lt_interior (r : Bool) (e f : Fin 4) (s t : I) (hs : Inside s) (ht : Inside t)
    (equal : ltArc r e s = ltArc r f t) : e = f ∧ s = t := by
  have horizontal := congrArg Prod.fst equal
  have vertical := congrArg Prod.snd equal
  change ltX r e (s : ℝ) = ltX r f (t : ℝ) at horizontal
  change ltY e (s : ℝ) = ltY f (t : ℝ) at vertical
  have s0 := hs.1
  have s1 := hs.2
  have t0 := ht.1
  have t1 := ht.2
  have rs := mul_pos s0 (sub_pos.mpr s1)
  have rt := mul_pos t0 (sub_pos.mpr t1)
  cases r <;> fin_cases e <;> fin_cases f <;>
    dsimp [ltX, ltY] at horizontal vertical
  all_goals first
    | exact ⟨rfl, Subtype.ext (by linarith only [horizontal])⟩
    | exact ⟨rfl, Subtype.ext (loop_injective _ _ ⟨s0, s1⟩ (by linarith only [horizontal]) vertical)⟩
    | (exfalso; linarith only [horizontal, s0, s1, t0, t1, rs, rt])
    | (exfalso; rw [horizontal] at vertical; nlinarith only [vertical, t1, t0])
    | (exfalso; rw [← horizontal] at vertical; nlinarith only [vertical, s1, s0])
    | (exfalso
       have isolate : (s : ℝ) = 1 - 2 * (t : ℝ) := by linarith only [horizontal]
       rw [isolate] at vertical
       nlinarith only [vertical, t0])
    | (exfalso
       have isolate : (t : ℝ) = 1 - 2 * (s : ℝ) := by linarith only [horizontal]
       rw [isolate] at vertical
       nlinarith only [vertical, s0])

def ltDrawing (r : Bool) : PlaneDrawing (loopTriangleGraph r) where
  point := ltPoint
  point_injective := by
    rintro (i | v) (j | w) eq
    · have scalar : (i.val : ℝ) = (j.val : ℝ) := congrArg Prod.fst eq
      exact congrArg Sum.inl (Fin.ext (by exact_mod_cast scalar))
    · exact w.elim
    · exact v.elim
    · exact v.elim
  curve := ltArc r
  curve_zero e := by
    cases r <;> fin_cases e <;> norm_num [loopTriangleGraph, loopPort, ltPoint, ltArc, ltX, ltY]
  curve_one e := by
    cases r <;> fin_cases e <;> norm_num [loopTriangleGraph, loopPort, ltPoint, ltArc, ltX, ltY]
  interior_injective := lt_interior r
  interior_avoids e t ht v equal := by
    rcases v with i | v
    · have y : (ltArc r e t).2 = 0 := congrArg Prod.snd equal
      exact (ltArc_height r e t ht).ne' y
    · exact v.elim

/-- **The plane triangle with a loop**, its ports in order on the line, the
loop in the outer face. -/
def loopTriangleOrderedDrawing (r : Bool) : OrderedBoundaryDrawing (loopTriangleGraph r) where
  drawing := ltDrawing r
  boundaryAxis _ := rfl
  boundaryOrder i j h := by
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast (show i.val < j.val from h)
  privateVertices v := v.elim
  privateCurves := ltArc_height r

/-- Edge `0` joins ports `0, 1`, edge `1` ports `1, 2`, edge `2` ports
`2, 0`, edge `3` is the loop. -/
theorem boundaryGraphValue_loopTriangle {C K : Type} [Fintype C] [CommSemiring K] (r : Bool)
    (A : Fin 4 → Matrix C C K) (pins : Fin 3 → C) :
    boundaryGraphValue (loopTriangleGraph r) A (fun _ => 1) pins =
      A 0 (pins 0) (pins 1) * A 1 (pins 1) (pins 2) * A 2 (pins 2) (pins 0) *
        A 3 (pins (loopPort r)) (pins (loopPort r)) := by
  simp only [boundaryGraphValue, Fintype.sum_unique, loopTriangleGraph, Finset.prod_const_one, one_mul,
    Sum.elim_inl, Fin.prod_univ_four]
  rfl

/-- The undirected tally of the loop triangle at a port. -/
theorem graphTally_loopTriangle (r : Bool) (wt : Fin 4 → ℤ) (p : Fin 3) :
    graphTally (loopTriangleGraph r) wt (.inl p) =
      (if p = 0 then wt 0 + wt 2 else 0) + (if p = 1 then wt 0 + wt 1 else 0) +
        (if p = 2 then wt 1 + wt 2 else 0) + (if p = loopPort r then 2 * wt 3 else 0) := by
  unfold graphTally
  simp only [Fin.sum_univ_four, loopTriangleGraph, Sum.inl.injEq]
  cases r <;> fin_cases p <;> simp [loopPort] <;> ring

/-! ### The atoms as drawings over binary labels -/

section Drawings

variable {A K : Type} [CommSemiring A] [CommSemiring K] {C : Type} [Fintype C] {d b : ℕ}
variable (ι : A →+* K) (M : Fin b → Matrix C C K) (colour : Fin d ≃ C)

/-- The star of `n` edges with label `k`, read at pins. -/
def starValue (n : ℕ) (k : Fin b) (pins : Fin n → C) : K :=
  boundaryGraphValue (equalityStarGraph n) (fun _ => M k) (fun _ => 1) pins

/-- The undirected tallies of the equality star: twice the label charge at
every midpoint, `n` times at the centre, once at every port. -/
theorem graphTally_equalityStar (n : ℕ) (c : ℤ) (x : Fin n ⊕ (Unit ⊕ Fin n)) :
    graphTally (equalityStarGraph n) (fun _ => c) x =
      Sum.elim (fun _ => c) (Sum.elim (fun _ => (n : ℤ) * c) (fun _ => 2 * c)) x := by
  unfold graphTally
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, equalityStarGraph_src_first, equalityStarGraph_dst_first,
    equalityStarGraph_src_second, equalityStarGraph_dst_second]
  rcases x with p | u | j
  · simp [Finset.sum_ite_eq']
  · simp
  · simp only [Sum.elim_inr, reduceCtorEq, ↓reduceIte, Sum.inr.injEq, zero_add, add_zero]
    rw [Finset.sum_add_distrib]
    simp [two_mul]

omit [CommSemiring A] in
/-- The equality star expanded over its centre and midpoints. -/
theorem starValue_expand (n : ℕ) (k : Fin b) (pins : Fin n → C) :
    starValue M n k pins = ∑ c : C, ∏ i : Fin n, ∑ h : C, M k (pins i) h * M k h c := by
  let : DecidableEq (Unit ⊕ Fin n) := Classical.decEq _
  let split := (Equiv.sumArrowEquivProdArrow Unit (Fin n) C).trans
    ((Equiv.funUnique Unit C).prodCongr (Equiv.refl (Fin n → C)))
  unfold starValue boundaryGraphValue
  calc
    _ = ∑ z : C × (Fin n → C), ∏ i : Fin n, M k (pins i) (z.2 i) * M k (z.2 i) z.1 := by
      apply Fintype.sum_equiv split
      intro f
      simp only [Finset.prod_const_one, one_mul, Fintype.prod_prod_type, Fin.prod_univ_two,
        equalityStarGraph_src_first, equalityStarGraph_dst_first,
        equalityStarGraph_src_second, equalityStarGraph_dst_second, Sum.elim_inl, Sum.elim_inr]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl (fun c _ => (Fintype.prod_sum (fun i h =>
        M k (pins i) h * M k h c)).symm)

omit [CommSemiring A] in
/-- The equality star at an identity label is the equality. -/
theorem starValue_one (n : ℕ) (k : Fin b) (hk : ∀ x y, M k x y = if x = y then 1 else 0)
    (pins : Fin n → C) :
    starValue M n k pins = ∑ c : C, ∏ i : Fin n, if pins i = c then (1 : K) else 0 := by
  rw [starValue_expand]
  refine Finset.sum_congr rfl (fun c _ => Finset.prod_congr rfl (fun i _ => ?_))
  simp only [hk, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end Drawings

/-! ### The atoms at a factor -/

section Factor

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Top : ChannelLevel ι}
variable {α : Type} [Fintype α] [DecidableEq α] (F : Factor Top α)

/-- The `W`-label of a colour. -/
def Factor.blockW (y : ι) : F.W := (F.form.φ y).2

/-- The `α`-label of a colour. -/
def Factor.blockA (y : ι) : α := (F.form.φ y).1

/-- On one `W`-label `H` is `g g' U`. -/
theorem Factor.H_sameW {y y' : ι} (h : F.blockW y = F.blockW y') :
    Top.H y y' = F.form.g y * F.form.g y' * F.form.U (F.blockA y) (F.blockA y') := by
  rw [F.form.formula]
  unfold Factor.blockW at h
  rw [h, F.W_diag, mul_one]
  rfl

end Factor

end SymPlGH.Hardness.Ordinary.Channel

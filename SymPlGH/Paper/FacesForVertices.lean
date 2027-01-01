module

public import SymPlGH.Problem.Reverse.ReverseFaceFanValue
public import SymPlGH.Paper.Example.TwinSum

/-!
# Faces for vertices: the closed formula

Let `H` be a symmetric complex Hadamard matrix of order `m` with unit diagonal
and a *torsion dual* `Λ`: the star–triangle relation
`H(c,a) H(c,b) conj H(a,b) = m^{-1/2} ∑_α conj Λ(c,α) Λ(a,α) Λ(b,α)`, row sums
`√m`, and a unit `κ` with every `Λ(a,α)/κ` a `p`-th root of unity. Let `D` be the
twinned matrix `D(x,y) = θ_x θ_y H(a_x, a_y)` on `q` colours, with every `θ_x²` an
`N`-th root of unity, and let `B(x,α) = θ_x² Λ(a_x,α)/κ` be its bipartite matrix.

For an Eulerian multigraph `G` whose edge occurrences are split into closed
walks (its *shaded faces*), the *face instance* `G•` is the bipartite multigraph
with the vertices of `G` on the left and, on the right,
* one vertex for each piece of the fan cutting of each shaded face with
  `k ≥ 2` corners (`2k - 3` pieces: `k - 2` triangles and `k - 1` doubled
  spokes), joined to the corners of the piece, a conjugate arm being `p - 1`
  parallel edges;
* `t_v` pendant leaves at each vertex `v`, the least number making the degree
  of `v` in `G•` congruent to `deg_G v / 2` modulo `N`.

**Theorem** (`partitionFunction_twinned_eq`, Section 16, the reverse
construction):
`Z_D(G) = m^{-(s+t)/2} κ^{f+t} Z_B(G•)`, where `f` is the number of shaded faces
with at least two corners, `s` the number of pieces and `t` the number of
leaves. Planarity enters only through the existence of the shaded faces.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.FacesForVertices

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.ProjectingSpider
open scoped BigOperators

/-! ## Torsion duals -/

/-- `√m` as a complex number. -/
abbrev sqrtOrder (m : ℕ) : ℂ := (Real.sqrt (m : ℝ) : ℂ)

theorem star_sqrtOrder (m : ℕ) : star (sqrtOrder m) = sqrtOrder m := Complex.conj_ofReal _

/-- A torsion dual of a symmetric complex Hadamard matrix `H` of order `m` with
unit diagonal: a matrix `Λ` with the star–triangle relation and row sums `√m`,
and a unit `κ` such that every `Λ(a,α)/κ` is a `p`-th root of unity. -/
structure TorsionDual {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) where
  Λ : Matrix (Fin m) (Fin m) ℂ
  κ : ℂ
  p : ℕ
  order_pos : 0 < m
  p_pos : 0 < p
  symm : ∀ a b, H a b = H b a
  diag : ∀ a, H a a = 1
  entry_unit : ∀ a b, H a b * star (H a b) = 1
  starTriangle : ∀ c a b, H c a * H c b * star (H a b) =
    (sqrtOrder m)⁻¹ * ∑ r, star (Λ c r) * Λ a r * Λ b r
  rowSum : ∀ a, ∑ α, Λ a α = sqrtOrder m
  κ_unit : star κ * κ = 1
  torsion : ∀ a α, (Λ a α / κ) ^ p = 1

namespace TorsionDual

variable {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (T : TorsionDual H)

theorem sqrtOrder_ne_zero (T : TorsionDual H) : sqrtOrder m ≠ 0 := by
  have : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast T.order_pos)
  exact Complex.ofReal_ne_zero.mpr this.ne'

theorem κ_ne_zero : T.κ ≠ 0 := by
  intro h
  have := T.κ_unit
  rw [h, mul_zero] at this
  exact zero_ne_one this

theorem star_κ : star T.κ = T.κ⁻¹ := eq_inv_of_mul_eq_one_left T.κ_unit

/-- A `p`-th root of unity in `ℂ` has conjugate `z^(p-1)`. -/
theorem star_eq_pow_of_pow_eq_one {p : ℕ} (hp : 0 < p) {z : ℂ} (h : z ^ p = 1) :
    star z = z ^ (p - 1) := by
  have hn : ‖z‖ = 1 := by
    have : ‖z‖ ^ p = 1 := by rw [← norm_pow, h, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hp.ne').mp this
  have hz : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne'] at h
    exact zero_ne_one h
  have h1 : z * star z = 1 := by
    have := RCLike.mul_conj z
    rw [hn] at this
    simpa using this
  have h2 : z * z ^ (p - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hp]
    exact h
  exact mul_left_cancel₀ hz (h1.trans h2.symm)

theorem Λ_eq (a α : Fin m) : T.Λ a α = T.κ * (T.Λ a α / T.κ) := by
  field_simp [T.κ_ne_zero]

/-- `conj Λ(a,α) = κ⁻¹ (Λ(a,α)/κ)^(p-1)`: a conjugate arm is `p - 1` parallel arms. -/
theorem star_Λ (a α : Fin m) : star (T.Λ a α) = T.κ⁻¹ * (T.Λ a α / T.κ) ^ (T.p - 1) := by
  calc star (T.Λ a α) = star (T.κ * (T.Λ a α / T.κ)) := congrArg star (T.Λ_eq a α)
    _ = _ := by
      rw [star_mul, T.star_κ, star_eq_pow_of_pow_eq_one T.p_pos (T.torsion a α), mul_comm]

/-! ### The pieces of a fan -/

variable {A : Type} (pin : A → Fin m)

/-- A triangle piece: `m^{-1/2}` times its star value is
`conj H(c,a) conj H(c,b) H(a,b)`. -/
theorem triangle_piece (c a b : A) :
    (sqrtOrder m)⁻¹ * (⟨false, ![c, a, b]⟩ : ReverseFaceStar A).signedValue T.Λ pin =
      star (H (pin c) (pin a)) * star (H (pin c) (pin b)) * H (pin a) (pin b) := by
  have h := congrArg star (T.starTriangle (pin c) (pin a) (pin b))
  simp only [star_mul', star_star, star_sum, star_inv₀, star_sqrtOrder] at h
  rw [h, ReverseFaceStar.signedValue]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [Fin.prod_univ_three, ReverseFaceStar.conjugated]

/-- A doubled spoke: `m^{-1/2}` times its star value is `H(c,a)²`. -/
theorem spoke_piece (c a : A) :
    (sqrtOrder m)⁻¹ * (⟨true, ![c, a, a]⟩ : ReverseFaceStar A).signedValue T.Λ pin =
      H (pin c) (pin a) ^ 2 := by
  have h := T.starTriangle (pin c) (pin a) (pin a)
  rw [T.diag, star_one, mul_one] at h
  have hs : (⟨true, ![c, a, a]⟩ : ReverseFaceStar A).signedValue T.Λ pin =
      ∑ r, star (T.Λ (pin c) r) * T.Λ (pin a) r * T.Λ (pin a) r := by
    rw [ReverseFaceStar.signedValue]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Fin.prod_univ_three, ReverseFaceStar.conjugated]
  rw [hs, ← h, pow_two]

/-- **The cutting of a shaded face**, read through the dual: the product of the
edges round a closed walk is the product over the pieces of its fan of
`m^{-1/2}` times their star values. -/
theorem closingWalkWeight_eq_fan (c : A) (tail : List A) :
    closingWalkWeight H pin c tail c =
      ((reverseFaceFan c tail).map fun s => (sqrtOrder m)⁻¹ * s.signedValue T.Λ pin).prod := by
  induction tail with
  | nil => simp [closingWalkWeight, reverseFaceFan, T.diag]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [reverseFaceFan, closingWalkWeight, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one]
      rw [T.spoke_piece pin c a, T.symm (pin a) (pin c), pow_two]
    | cons b rest =>
      simp only [reverseFaceFan, List.map_cons, List.prod_cons]
      rw [T.triangle_piece pin c a b, T.spoke_piece pin c a, ← ih]
      simp only [closingWalkWeight]
      have u1 := T.entry_unit (pin c) (pin a)
      have u2 := T.entry_unit (pin c) (pin b)
      linear_combination
        (-(H (pin c) (pin a) * H (pin a) (pin b) * closingWalkWeight H pin b rest c)) * u1 +
        (-(H (pin c) (pin a) * H (pin a) (pin b) * closingWalkWeight H pin b rest c *
          (H (pin c) (pin a) * star (H (pin c) (pin a))))) * u2

/-- The scalar of a piece: `κ` for a doubled spoke, `κ⁻¹` for a triangle. -/
def pieceScalar (s : ReverseFaceStar A) : ℂ := if s.flipped then T.κ else T.κ⁻¹

/-- The star value of a piece is its scalar times the value of the star of `Λ/κ`
in which a conjugate arm is `p - 1` parallel arms. -/
theorem signedValue_eq (s : ReverseFaceStar A) :
    s.signedValue T.Λ pin = T.pieceScalar s *
      ∑ r, ∏ j, (T.Λ (pin (s.corner j)) r / T.κ) ^ s.copies T.p j := by
  rcases s with ⟨fl, cr⟩
  rw [ReverseFaceStar.signedValue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h0 : (1 : Fin 3) ≠ 0 := by decide
  have h0' : (2 : Fin 3) ≠ 0 := by decide
  cases fl <;>
    simp only [Fin.prod_univ_three, ReverseFaceStar.conjugated, ReverseFaceStar.copies, h0, h0',
      ite_true, ite_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, pieceScalar,
      T.star_Λ, pow_one] <;>
    rw [T.Λ_eq (pin (cr 0)) r, T.Λ_eq (pin (cr 1)) r, T.Λ_eq (pin (cr 2)) r] <;>
    simp only [mul_div_cancel_left₀ _ T.κ_ne_zero] <;>
    field_simp [T.κ_ne_zero]

/-- The scalars of the pieces of one face multiply to `κ`, or to `1` for a loop. -/
theorem prod_pieceScalar (c : A) (tail : List A) :
    ((reverseFaceFan c tail).map T.pieceScalar).prod = if tail = [] then 1 else T.κ := by
  induction tail with
  | nil => simp [reverseFaceFan]
  | cons a rest ih =>
    cases rest with
    | nil => simp [reverseFaceFan, pieceScalar]
    | cons b rest =>
      simp only [reverseFaceFan, List.map_cons, List.prod_cons] at ih ⊢
      rw [ih]
      simp only [pieceScalar, reduceCtorEq, ite_false, Bool.false_eq_true, ite_true]
      field_simp [T.κ_ne_zero]

end TorsionDual

/-- The number of pieces of the fan of a face: `2k - 3` for `k = |tail| + 1 ≥ 2`
corners. -/
theorem length_reverseFaceFan {A : Type} (c : A) (tail : List A) :
    (reverseFaceFan c tail).length = 2 * tail.length - 1 := by
  induction tail with
  | nil => simp [reverseFaceFan]
  | cons a rest ih =>
    cases rest with
    | nil => simp [reverseFaceFan]
    | cons b rest =>
      simp only [reverseFaceFan, List.length_cons] at ih ⊢
      omega

/-! ## Closed walks and shadings -/

section Shading

variable {V E : Type}

/-- The `j`-th corner of the closed walk `c, tail, c`. -/
def walkCorner (c : V) (tail : List V) (j : ℕ) : V := ((c :: tail) ++ [c]).getD j c

/-- The product of the edges of a closed walk, step by step. -/
theorem closingWalkWeight_eq_prod {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (pin : V → Fin m)
    (tail : List V) (a close d : V) :
    closingWalkWeight H pin a tail close =
      ∏ j : Fin (tail.length + 1), H (pin (((a :: tail) ++ [close]).getD j d))
        (pin (((a :: tail) ++ [close]).getD ((j : ℕ) + 1) d)) := by
  induction tail generalizing a with
  | nil => simp [closingWalkWeight]
  | cons b t ih =>
    rw [closingWalkWeight, ih b]
    conv_rhs => rw [show (b :: t).length + 1 = (t.length + 1) + 1 from rfl, Fin.prod_univ_succ]
    congr 1

/-- A shading of a multigraph: its edge occurrences split into closed walks, the
shaded faces. Each face has a root and the list of its further corners; its
`j`-th edge occurrence joins its corners `j` and `j + 1`. -/
structure Shading (G : MultiGraph V E) where
  F : Type
  [fintypeF : Fintype F]
  [decEqF : DecidableEq F]
  root : F → V
  tail : F → List V
  step : E ≃ Σ f : F, Fin ((tail f).length + 1)
  joins : ∀ e, Joins G e (walkCorner (root (step e).1) (tail (step e).1) (step e).2)
    (walkCorner (root (step e).1) (tail (step e).1) ((step e).2 + 1))

attribute [instance] Shading.fintypeF Shading.decEqF

/-- A bipartite multigraph: every edge occurrence joins a left vertex to a right
vertex. -/
structure BipartiteMultiGraph (L R E : Type) where
  left : E → L
  right : E → R

/-- The bipartite partition function `Z_B = ∑_{σ, ρ} ∏_e B(σ(left e), ρ(right e))`. -/
def bipartiteValue {L R E : Type} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    [Fintype E] {q m : ℕ} (G : BipartiteMultiGraph L R E) (B : Matrix (Fin q) (Fin m) ℂ) : ℂ :=
  ∑ σ : L → Fin q, ∑ ρ : R → Fin m, ∏ e, B (σ (G.left e)) (ρ (G.right e))

variable [Fintype V] [DecidableEq V] [Fintype E] {G : MultiGraph V E} (S : Shading G)

namespace Shading

/-- The fan cutting of a face. -/
def fan (f : S.F) : List (ReverseFaceStar V) := reverseFaceFan (S.root f) (S.tail f)

/-- The pieces of all shaded faces. -/
abbrev Piece := Σ f : S.F, Fin (S.fan f).length

/-- The piece with index `x`. -/
def piece (x : S.Piece) : ReverseFaceStar V := (S.fan x.1)[(x.2 : ℕ)]

/-- The arms of the face instance: for each piece and corner, one edge, or
`p - 1` parallel edges for a conjugate arm. -/
abbrev Arm (p : ℕ) := Σ x : S.Piece, Σ j : Fin 3, Fin ((S.piece x).copies p j)

/-- The number of arm edges at `v`. -/
def armDegree (p : ℕ) (v : V) : ℕ :=
  ∑ x : S.Piece, ∑ j : Fin 3, if (S.piece x).corner j = v then (S.piece x).copies p j else 0

/-- The number `t_v` of leaves at `v`: the least number making the degree of `v` in
the face instance congruent to `deg_G v / 2` modulo `N`. -/
def leafCount (p N : ℕ) (v : V) : ℕ := (degree G v / 2 + (N - 1) * S.armDegree p v) % N

/-- The leaves of the face instance. -/
abbrev Leaf (p N : ℕ) := Σ v : V, Fin (S.leafCount p N v)

/-- **The face instance** `G•`: the vertices of `G` on the left; on the right one
vertex for each piece, joined to its corners by its arms, and the leaves. -/
def faceInstance (p N : ℕ) :
    BipartiteMultiGraph V (S.Piece ⊕ S.Leaf p N) (S.Arm p ⊕ S.Leaf p N) where
  left := Sum.elim (fun a => (S.piece a.1).corner a.2.1) (fun l => l.1)
  right := Sum.elim (fun a => .inl a.1) (fun l => .inr l)

/-- `f`: the number of shaded faces with at least two corners. -/
def faceCount : ℕ := (Finset.univ.filter fun f => S.tail f ≠ []).card

/-- `s`: the number of pieces, `∑ (2k - 3)` over the faces with `k ≥ 2` corners. -/
def pieceCount : ℕ := Fintype.card S.Piece

/-- `t`: the number of leaves. -/
def leafTotal (p N : ℕ) : ℕ := Fintype.card (S.Leaf p N)

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem pieceCount_eq : S.pieceCount = ∑ f, (2 * (S.tail f).length - 1) := by
  simp [pieceCount, fan, length_reverseFaceFan]

end Shading

end Shading

/-! ## The twinned matrix and its bipartite matrix -/

/-- The twinned matrix `D(x,y) = θ_x θ_y H(a_x, a_y)`. -/
def twinned {m q : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (cls : Fin q → Fin m) (θ : Fin q → ℂ) :
    Matrix (Fin q) (Fin q) ℂ := fun x y => θ x * θ y * H (cls x) (cls y)

/-- The bipartite matrix `B(x,α) = θ_x² Λ(a_x,α)/κ` of the twinned matrix. -/
def dualBipartite {m q : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (T : TorsionDual H)
    (cls : Fin q → Fin m) (θ : Fin q → ℂ) : Matrix (Fin q) (Fin m) ℂ :=
  fun x α => θ x ^ 2 * T.Λ (cls x) α / T.κ

/-! ## The identity -/

section Identity

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- Collecting powers along a map. -/
theorem prod_pow_comp {Z : Type} [Fintype Z] (g : Z → V) (c : Z → ℕ) (u : V → ℂ) :
    ∏ z, u (g z) ^ c z = ∏ v, u v ^ (∑ z, if g z = v then c z else 0) := by
  rw [← Finset.prod_fiberwise Finset.univ g (fun z => u (g z) ^ c z)]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2] :
      ∀ z ∈ Finset.univ.filter (fun z => g z = v), u (g z) ^ c z = u v ^ c z),
    Finset.prod_pow_eq_pow_sum, Finset.sum_filter]

variable {m q : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (T : TorsionDual H)
  (cls : Fin q → Fin m) (θ : Fin q → ℂ)

/-- The value of a piece in the dual, for a colouring of the corners. -/
def pieceValue (pin : V → Fin m) (s : ReverseFaceStar V) : ℂ :=
  ∑ r, ∏ j, (T.Λ (pin (s.corner j)) r / T.κ) ^ s.copies T.p j

/-- The original side: `Z_D(G)` at a colouring `σ`, cut into pieces. -/
theorem prod_twinned_eq {G : MultiGraph V E} (S : Shading G) (σ : V → Fin q) :
    ∏ e, twinned H cls θ (σ (G.src e)) (σ (G.dst e)) =
      (∏ v, θ (σ v) ^ degree G v) * ((sqrtOrder m)⁻¹ ^ S.pieceCount * T.κ ^ S.faceCount *
        ∏ x : S.Piece, pieceValue T (cls ∘ σ) (S.piece x)) := by
  set pin := cls ∘ σ with hpin
  -- the phases
  have hθ : ∏ e, twinned H cls θ (σ (G.src e)) (σ (G.dst e)) =
      (∏ v, θ (σ v) ^ degree G v) * ∏ e, H (pin (G.src e)) (pin (G.dst e)) := by
    simp only [twinned, Finset.prod_mul_distrib]
    rw [prod_comp_endpoint G.src (fun v => θ (σ v)), prod_comp_endpoint G.dst (fun v => θ (σ v)),
      ← Finset.prod_mul_distrib]
    simp only [degree, pow_add, hpin, Function.comp]
  rw [hθ]
  congr 1
  -- the edges, face by face
  have hfaces : ∏ e, H (pin (G.src e)) (pin (G.dst e)) =
      ∏ f, closingWalkWeight H pin (S.root f) (S.tail f) (S.root f) := by
    rw [Fintype.prod_equiv S.step (fun e => H (pin (G.src e)) (pin (G.dst e)))
      (fun y => H (pin (G.src (S.step.symm y))) (pin (G.dst (S.step.symm y))))
      (fun e => by simp), Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun f _ => ?_
    rw [closingWalkWeight_eq_prod H pin (S.tail f) (S.root f) (S.root f) (S.root f)]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj := S.joins (S.step.symm ⟨f, j⟩)
    rw [Equiv.apply_symm_apply] at hj
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; rfl
    · rw [h1, h2, T.symm]; rfl
  rw [hfaces]
  -- each face through its fan
  have hfan : ∀ f, closingWalkWeight H pin (S.root f) (S.tail f) (S.root f) =
      ∏ j : Fin (S.fan f).length, ((sqrtOrder m)⁻¹ * T.pieceScalar (S.fan f)[(j : ℕ)] *
        pieceValue T pin (S.fan f)[(j : ℕ)]) := by
    intro f
    simp only [Shading.fan]
    rw [T.closingWalkWeight_eq_fan pin, ← Fin.prod_univ_fun_getElem]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [T.signedValue_eq pin, pieceValue, mul_assoc]
  simp only [hfan, Finset.prod_mul_distrib]
  rw [← Fintype.prod_sigma' (fun f (j : Fin (S.fan f).length) =>
      pieceValue T pin (S.fan f)[(j : ℕ)])]
  have hscal : ∏ f, ∏ j : Fin (S.fan f).length, T.pieceScalar (S.fan f)[(j : ℕ)] =
      T.κ ^ S.faceCount := by
    have : ∀ f, ∏ j : Fin (S.fan f).length, T.pieceScalar (S.fan f)[(j : ℕ)] =
        if S.tail f = [] then 1 else T.κ := fun f => by
      rw [Fin.prod_univ_fun_getElem]
      exact T.prod_pieceScalar (S.root f) (S.tail f)
    simp only [this]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    rfl
  have hcard : ∏ f, ∏ _j : Fin (S.fan f).length, (sqrtOrder m)⁻¹ =
      (sqrtOrder m)⁻¹ ^ S.pieceCount := by
    rw [← Fintype.prod_sigma' (fun f (_ : Fin (S.fan f).length) => (sqrtOrder m)⁻¹),
      Finset.prod_const, Finset.card_univ]
    rfl
  rw [hscal, hcard]
  rfl

/-- The bipartite side: `Z_B(G•)` at a colouring `σ` of the left vertices. -/
theorem sum_faceInstance_eq {G : MultiGraph V E} (S : Shading G) (N : ℕ) (σ : V → Fin q) :
    ∑ ρ : S.Piece ⊕ S.Leaf T.p N → Fin m, ∏ e, dualBipartite T cls θ
        (σ ((S.faceInstance T.p N).left e)) (ρ ((S.faceInstance T.p N).right e)) =
      (∏ v, (θ (σ v) ^ 2) ^ (S.armDegree T.p v + S.leafCount T.p N v)) *
        ((sqrtOrder m / T.κ) ^ S.leafTotal T.p N *
          ∏ x : S.Piece, pieceValue T (cls ∘ σ) (S.piece x)) := by
  rw [Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _
    (fun ρ => ∏ e, dualBipartite T cls θ (σ ((S.faceInstance T.p N).left e))
      (Sum.elim ρ.1 ρ.2 ((S.faceInstance T.p N).right e))) (fun ρ => by
        refine Finset.prod_congr rfl fun e _ => ?_
        congr 2
        rcases (S.faceInstance T.p N).right e with x | l <;> rfl),
    Fintype.sum_prod_type]
  simp only [Fintype.prod_sum_type, Shading.faceInstance, Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.sum_mul_sum]
  -- the arms
  have harms : ∑ ρ : S.Piece → Fin m, ∏ a : S.Arm T.p,
      dualBipartite T cls θ (σ ((S.piece a.1).corner a.2.1)) (ρ a.1) =
      (∏ v, (θ (σ v) ^ 2) ^ S.armDegree T.p v) *
        ∏ x : S.Piece, pieceValue T (cls ∘ σ) (S.piece x) := by
    have hx : ∀ ρ : S.Piece → Fin m, ∏ a : S.Arm T.p,
        dualBipartite T cls θ (σ ((S.piece a.1).corner a.2.1)) (ρ a.1) =
        ∏ x : S.Piece, ((∏ j : Fin 3, (θ (σ ((S.piece x).corner j)) ^ 2) ^
          (S.piece x).copies T.p j) *
          ∏ j : Fin 3, (T.Λ (cls (σ ((S.piece x).corner j))) (ρ x) / T.κ) ^
            (S.piece x).copies T.p j) := by
      intro ρ
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [Fintype.prod_sigma, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← mul_pow]
      congr 1
      simp only [dualBipartite]
      ring
    simp only [hx, Finset.prod_mul_distrib]
    rw [← Finset.mul_sum]
    congr 1
    · rw [← Fintype.prod_sigma' (fun x (j : Fin 3) =>
          (θ (σ ((S.piece x).corner j)) ^ 2) ^ (S.piece x).copies T.p j)]
      rw [prod_pow_comp (fun z : Σ _ : S.Piece, Fin 3 => (S.piece z.1).corner z.2)
        (fun z => (S.piece z.1).copies T.p z.2) (fun v => θ (σ v) ^ 2)]
      refine Finset.prod_congr rfl fun v _ => ?_
      congr 1
      rw [Shading.armDegree, Fintype.sum_sigma]
    · simp only [pieceValue]
      exact (Fintype.prod_sum (fun (x : S.Piece) (r : Fin m) => ∏ j : Fin 3,
        (T.Λ (cls (σ ((S.piece x).corner j))) r / T.κ) ^ (S.piece x).copies T.p j)).symm
  -- the leaves
  have hleaves : ∑ ρ : S.Leaf T.p N → Fin m, ∏ l : S.Leaf T.p N,
      dualBipartite T cls θ (σ l.1) (ρ l) =
      (∏ v, (θ (σ v) ^ 2) ^ S.leafCount T.p N v) * (sqrtOrder m / T.κ) ^ S.leafTotal T.p N := by
    rw [show (∑ ρ : S.Leaf T.p N → Fin m, ∏ l, dualBipartite T cls θ (σ l.1) (ρ l)) =
        ∏ l : S.Leaf T.p N, ∑ α, dualBipartite T cls θ (σ l.1) α from (Fintype.prod_sum _).symm]
    have hrow : ∀ l : S.Leaf T.p N, ∑ α, dualBipartite T cls θ (σ l.1) α =
        θ (σ l.1) ^ 2 * (sqrtOrder m / T.κ) := by
      intro l
      simp only [dualBipartite, mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div, T.rowSum]
    simp only [hrow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    congr 1
    rw [Fintype.prod_sigma]
    simp
  rw [harms, hleaves]
  simp only [pow_add, Finset.prod_mul_distrib]
  ring

/-- **Faces for vertices** (Section 16, the reverse construction). For a
symmetric complex Hadamard matrix `H` with a torsion dual, phases `θ` whose squares
are `N`-th roots of unity, and an Eulerian multigraph `G` with a shading, the
twinned matrix `D(x,y) = θ_x θ_y H(a_x,a_y)` and its bipartite matrix
`B(x,α) = θ_x² Λ(a_x,α)/κ` satisfy
`Z_D(G) = m^{-(s+t)/2} κ^{f+t} Z_B(G•)`,
with `G•` the face instance, `f` the number of shaded faces with at least two
corners, `s` the number of pieces and `t` the number of leaves. -/
theorem partitionFunction_twinned_eq {N : ℕ} (hN : 0 < N) (hθ : ∀ x, (θ x ^ 2) ^ N = 1)
    {G : MultiGraph V E} (heven : ∀ v, Even (degree G v)) (S : Shading G) :
    partitionFunction G (twinned H cls θ) =
      (sqrtOrder m)⁻¹ ^ (S.pieceCount + S.leafTotal T.p N) *
        T.κ ^ (S.faceCount + S.leafTotal T.p N) *
          bipartiteValue (S.faceInstance T.p N) (dualBipartite T cls θ) := by
  unfold partitionFunction bipartiteValue
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [prod_twinned_eq T cls θ S σ, sum_faceInstance_eq T cls θ S N σ]
  -- the leaves restore the phases
  have hdeg : ∀ v, (θ (σ v) ^ 2) ^ (S.armDegree T.p v + S.leafCount T.p N v) =
      θ (σ v) ^ degree G v := by
    intro v
    set a := S.armDegree T.p v
    set d := degree G v
    have hmod : (a + S.leafCount T.p N v) % N = (d / 2) % N := by
      unfold Shading.leafCount
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : a + (d / 2 + (N - 1) * a) = d / 2 + N * a := by
        rcases N with _ | N
        · omega
        · simp only [Nat.add_sub_cancel]; ring
      rw [this, Nat.add_mul_mod_self_left]
    rw [pow_eq_pow_mod _ (hθ (σ v)), hmod, ← pow_eq_pow_mod _ (hθ (σ v)), ← pow_mul,
      Nat.two_mul_div_two_of_even (heven v)]
  simp only [hdeg]
  have key : ((sqrtOrder m)⁻¹ ^ S.leafTotal T.p N * T.κ ^ S.leafTotal T.p N) *
      (sqrtOrder m / T.κ) ^ S.leafTotal T.p N = 1 := by
    have h1 := T.sqrtOrder_ne_zero
    have h2 := T.κ_ne_zero
    rw [← mul_pow, ← mul_pow,
      show (sqrtOrder m)⁻¹ * T.κ * (sqrtOrder m / T.κ) = 1 by field_simp, one_pow]
  trans (((sqrtOrder m)⁻¹ ^ S.leafTotal T.p N * T.κ ^ S.leafTotal T.p N) *
      (sqrtOrder m / T.κ) ^ S.leafTotal T.p N) * ((∏ v, θ (σ v) ^ degree G v) *
        ((sqrtOrder m)⁻¹ ^ S.pieceCount * T.κ ^ S.faceCount *
          ∏ x : S.Piece, pieceValue T (cls ∘ σ) (S.piece x)))
  · rw [key, one_mul]
  · rw [pow_add, pow_add]
    ring

end Identity

end SymPlGH.Paper.FacesForVertices

module

public import PlanarHom.RotationFaceCycleDuality
public import SymPlGH.Paper.RealHadamard.ZModTwo

@[expose] public section

attribute [local simp] Function.swap

/-!
# The planar parity lemma on a rotation system

Let `K` be a multigraph with a rotation system `R` and a proper shore assignment,
whose vertices carry labels in `𝔽₂²` such that at every vertex of nonzero label
the neighbouring labels sum to zero. For coordinate functionals `f, g` the edge
function `φ_{fg}(e) = f(label of the left end) · g(label of the right end)` is a
mod-two cycle. Assume each such cycle has a face potential: a function `S` on
darts, constant along faces, whose values on the two darts of an edge differ by
the cycle's value there. On the sphere this holds for every cycle.

Then the number of edges between left vertices labelled `11` and right vertices
labelled `11` is even. Indeed, around each vertex the potential changes across
an edge by the value of the cycle, and the identity
`∑ (s(σa) t(σa) - s(a) t(a)) = 0` over the darts at a vertex (`σ` the rotation)
evaluates `∑_a (φ₂₂ S₁₁ + φ₂₁ S₁₂)(a)` vertex by vertex: a left vertex labelled
`11` contributes its number of neighbours labelled `11`, every other vertex
contributes zero. Summed over the darts of each edge instead, the same sum is
twice the edge count, hence zero modulo two (Lemma 15.2).
-/

namespace SymPlGH.Paper.RealHadamard

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization

variable {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq (Dart F)]
variable (K : MultiGraph W F)

/-- The sum of the labels of the neighbours of `v`, one term per endpoint
incidence. -/
def nbrSum (L : W → ZMod 2 × ZMod 2) (v : W) : ZMod 2 × ZMod 2 :=
  (∑ e, if K.src e = v then L (K.dst e) else 0) + ∑ e, if K.dst e = v then L (K.src e) else 0

/-- The left end of an edge: its endpoint on the shore `false`. -/
def lft (side : W → Bool) (e : F) : W := if side (K.src e) = false then K.src e else K.dst e

/-- The right end of an edge. -/
def rgt (side : W → Bool) (e : F) : W := if side (K.src e) = false then K.dst e else K.src e

/-- The edge function `e ↦ f(label of the left end) · g(label of the right end)`. -/
def phi (side : W → Bool) (L : W → ZMod 2 × ZMod 2) (f g : ZMod 2 × ZMod 2 →+ ZMod 2)
    (e : F) : ZMod 2 :=
  f (L (lft K side e)) * g (L (rgt K side e))

variable {K}
variable {side : W → Bool} (hside : ∀ e, side (K.src e) ≠ side (K.dst e))
variable {L : W → ZMod 2 × ZMod 2}

omit [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq (Dart F)] in
theorem lft_rgt_of_src_false {e : F} (h : side (K.src e) = false) :
    lft K side e = K.src e ∧ rgt K side e = K.dst e := by
  simp [lft, rgt, h]

omit [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq (Dart F)] in
theorem lft_rgt_of_src_true {e : F} (h : side (K.src e) = true) :
    lft K side e = K.dst e ∧ rgt K side e = K.src e := by
  simp [lft, rgt, h]

theorem bool_ne_cases {a b : Bool} (h : a ≠ b) : (a = false ∧ b = true) ∨
    (a = true ∧ b = false) := by
  cases a <;> cases b <;> simp_all

omit [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq (Dart F)] in
include hside in
/-- At a dart hosted on the left shore, the left end of its edge is the host. -/
theorem dart_left {a : Dart F} (h : side (K.dartPair a).1 = false) :
    lft K side a.1 = (K.dartPair a).1 ∧ rgt K side a.1 = (K.dartPair a).2 := by
  obtain ⟨e, b⟩ := a
  rcases bool_ne_cases (hside e) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases b <;>
    simp_all [dartPair, lft, rgt]

omit [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq (Dart F)] in
include hside in
/-- At a dart hosted on the right shore, the right end of its edge is the host. -/
theorem dart_right {a : Dart F} (h : side (K.dartPair a).1 = true) :
    rgt K side a.1 = (K.dartPair a).1 ∧ lft K side a.1 = (K.dartPair a).2 := by
  obtain ⟨e, b⟩ := a
  rcases bool_ne_cases (hside e) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases b <;>
    simp_all [dartPair, lft, rgt]

omit [Fintype W] [DecidableEq (Dart F)] in
include hside in
/-- Each `φ_{fg}` is a mod-two cycle. -/
theorem phi_boundary (hL : ∀ v, L v ≠ 0 → nbrSum K L v = 0) (f g : ZMod 2 × ZMod 2 →+ ZMod 2) :
    (K.coboundaryMatrix (ZMod 2)).transpose.mulVec (phi K side L f g) = 0 := by
  classical
  funext v
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, coboundaryMatrix, Pi.zero_apply]
  refine (Finset.sum_congr rfl (g := fun e => (if K.src e = v then phi K side L f g e else 0) +
      if K.dst e = v then phi K side L f g e else 0) fun e _ => ?_).trans ?_
  · have hne := hside e
    split_ifs with h1 h2 h2
    · exact absurd (congrArg side (h1.trans h2.symm)) hne
    · simp
    · simp
    · simp
  rw [Finset.sum_add_distrib]
  by_cases hv : L v = 0
  · have h0 : ∀ e, (if K.src e = v then phi K side L f g e else 0) = 0 ∧
        (if K.dst e = v then phi K side L f g e else 0) = 0 := by
      intro e
      constructor
      · split_ifs with h
        · rcases bool_ne_cases (hside e) with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [phi, (lft_rgt_of_src_false h1).1, h, hv, map_zero, zero_mul]
          · rw [phi, (lft_rgt_of_src_true h1).2, h, hv, map_zero, mul_zero]
        · rfl
      · split_ifs with h
        · rcases bool_ne_cases (hside e) with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [phi, (lft_rgt_of_src_false h1).2, h, hv, map_zero, mul_zero]
          · rw [phi, (lft_rgt_of_src_true h1).1, h, hv, map_zero, zero_mul]
        · rfl
    rw [Finset.sum_eq_zero fun e _ => (h0 e).1, Finset.sum_eq_zero fun e _ => (h0 e).2, add_zero]
  · have hs := hL v hv
    unfold nbrSum at hs
    cases hsv : side v
    · -- left vertex: every edge at `v` has `v` as its left end
      have e1 : ∀ e, (if K.src e = v then phi K side L f g e else 0) =
          f (L v) * g (if K.src e = v then L (K.dst e) else 0) := by
        intro e
        split_ifs with h
        · rw [phi, (lft_rgt_of_src_false (e := e) (by rw [h]; exact hsv)).1,
            (lft_rgt_of_src_false (e := e) (by rw [h]; exact hsv)).2, h]
        · rw [map_zero, mul_zero]
      have e2 : ∀ e, (if K.dst e = v then phi K side L f g e else 0) =
          f (L v) * g (if K.dst e = v then L (K.src e) else 0) := by
        intro e
        split_ifs with h
        · have h1 : side (K.src e) = true := by
            have := hside e; rw [h, hsv] at this; cases hh : side (K.src e) <;> simp_all
          rw [phi, (lft_rgt_of_src_true h1).1, (lft_rgt_of_src_true h1).2, h]
        · rw [map_zero, mul_zero]
      rw [Finset.sum_congr rfl fun e _ => e1 e, Finset.sum_congr rfl fun e _ => e2 e,
        ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← map_sum, ← map_sum, ← map_add, hs,
        map_zero, mul_zero]
    · -- right vertex: every edge at `v` has `v` as its right end
      have e1 : ∀ e, (if K.src e = v then phi K side L f g e else 0) =
          f (if K.src e = v then L (K.dst e) else 0) * g (L v) := by
        intro e
        split_ifs with h
        · rw [phi, (lft_rgt_of_src_true (e := e) (by rw [h]; exact hsv)).1,
            (lft_rgt_of_src_true (e := e) (by rw [h]; exact hsv)).2, h]
        · rw [map_zero, zero_mul]
      have e2 : ∀ e, (if K.dst e = v then phi K side L f g e else 0) =
          f (if K.dst e = v then L (K.src e) else 0) * g (L v) := by
        intro e
        split_ifs with h
        · have h1 : side (K.src e) = false := by
            have := hside e; rw [h, hsv] at this; cases hh : side (K.src e) <;> simp_all
          rw [phi, (lft_rgt_of_src_false h1).1, (lft_rgt_of_src_false h1).2, h]
        · rw [map_zero, zero_mul]
      rw [Finset.sum_congr rfl fun e _ => e1 e, Finset.sum_congr rfl fun e _ => e2 e,
        ← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, ← map_sum, ← map_sum, ← map_add, hs,
        map_zero, zero_mul]

variable (R : PlanarityLRRealization.RotationRows K)

omit [Fintype W] in
/-- The rotation permutes the darts at each vertex. -/
theorem sum_host_rotation (v : W) (g : Dart F → ZMod 2) :
    ∑ a ∈ Finset.univ.filter (fun a => (K.dartPair a).1 = v), g (R.rotation a) =
      ∑ a ∈ Finset.univ.filter (fun a => (K.dartPair a).1 = v), g a := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have h := Equiv.sum_comp R.rotation (fun a => if (K.dartPair a).1 = v then g a else 0)
  simp only [RotationRows.rotation_host] at h
  exact h

omit [Fintype W] in
/-- The discrete Leibniz rule over the darts at a vertex. -/
theorem sum_host_leibniz (v : W) (s t : Dart F → ZMod 2) :
    ∑ a ∈ Finset.univ.filter (fun a => (K.dartPair a).1 = v), s (R.rotation a) * t (R.rotation a) =
      ∑ a ∈ Finset.univ.filter (fun a => (K.dartPair a).1 = v), s a * t a :=
  sum_host_rotation R v fun a => s a * t a

/-- A face potential of the edge function `x`: constant along faces, with values
on the two darts of each edge differing by `x`. -/
structure FacePotential (x : F → ZMod 2) where
  pot : Dart F → ZMod 2
  face : ∀ a, pot (R.facePerm a) = pot a
  cross : ∀ e, pot (e, true) - pot (e, false) = x e

variable {R}

omit [Fintype W] [DecidableEq W] [Fintype F] in
/-- Across an edge, read in the rotation at its host, a face potential changes
by the value of the cycle. -/
theorem FacePotential.rotation {x : F → ZMod 2} (S : FacePotential R x) (a : Dart F) :
    S.pot (R.rotation a) = S.pot a + x a.1 := by
  have h1 : R.rotation a = R.facePerm (reversePerm F a) := by
    obtain ⟨e, b⟩ := a
    cases b <;> rfl
  rw [h1, S.face]
  obtain ⟨e, b⟩ := a
  have hc := S.cross e
  cases b
  · show S.pot (e, true) = S.pot (e, false) + x e
    linear_combination hc
  · show S.pot (e, false) = S.pot (e, true) + x e
    have t : (2 : ZMod 2) * x e = 0 := by rw [zmod_two_two, zero_mul]
    linear_combination -hc - t

omit [Fintype W] [DecidableEq W] in
/-- Summed over all darts, a potential weighted by an edge function gives the
edge sum of the product. -/
theorem FacePotential.sum_darts {x : F → ZMod 2} (S : FacePotential R x) (y : F → ZMod 2) :
    ∑ a : Dart F, y a.1 * S.pot a = ∑ e, y e * x e := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool, ← mul_add]
  congr 1
  have hc := S.cross e
  have : (2 : ZMod 2) * S.pot (e, false) = 0 := by rw [zmod_two_two, zero_mul]
  linear_combination hc + this

/-- The first coordinate functional of `𝔽₂²`. -/
abbrev c₁ : ZMod 2 × ZMod 2 →+ ZMod 2 := AddMonoidHom.fst _ _
/-- The second coordinate functional of `𝔽₂²`. -/
abbrev c₂ : ZMod 2 × ZMod 2 →+ ZMod 2 := AddMonoidHom.snd _ _

omit [Fintype W] in
/-- The Leibniz rule for two functions changing by `a` and `b` along the
rotation at `v`: `∑ (b s + a t) = ∑ a b` over the darts at `v`. -/
theorem sum_host_shift (v : W) (s t a b : Dart F → ZMod 2)
    (hs : ∀ x ∈ Finset.univ.filter (fun a => (K.dartPair a).1 = v), s (R.rotation x) = s x + a x)
    (ht : ∀ x ∈ Finset.univ.filter (fun a => (K.dartPair a).1 = v), t (R.rotation x) = t x + b x) :
    ∑ x ∈ Finset.univ.filter (fun a => (K.dartPair a).1 = v), (b x * s x + a x * t x) =
      ∑ x ∈ Finset.univ.filter (fun a => (K.dartPair a).1 = v), a x * b x := by
  have l := sum_host_leibniz R v s t
  rw [Finset.sum_congr rfl fun x hx => by rw [hs x hx, ht x hx]] at l
  have hexp : ∀ x, (s x + a x) * (t x + b x) = s x * t x + (b x * s x + a x * t x) + a x * b x :=
    fun x => by ring
  rw [Finset.sum_congr rfl fun x _ => hexp x, Finset.sum_add_distrib, Finset.sum_add_distrib] at l
  have t2 : (2 : ZMod 2) *
      ∑ x ∈ Finset.univ.filter (fun a => (K.dartPair a).1 = v), a x * b x = 0 := by
    rw [zmod_two_two, zero_mul]
  linear_combination l - t2

omit [Fintype W] in
/-- A function constant along the rotation at `v`, weighted by the change `b` of
another function, sums to zero over the darts at `v`. -/
theorem sum_host_const (v : W) (s t b : Dart F → ZMod 2)
    (hs : ∀ x ∈ Finset.univ.filter (fun a => (K.dartPair a).1 = v), s (R.rotation x) = s x)
    (ht : ∀ x ∈ Finset.univ.filter (fun a => (K.dartPair a).1 = v), t (R.rotation x) = t x + b x) :
    ∑ x ∈ Finset.univ.filter (fun a => (K.dartPair a).1 = v), b x * s x = 0 := by
  have h := sum_host_shift v s t (fun _ => 0) b (fun x hx => by rw [hs x hx, add_zero]) ht
  simpa using h

omit [Fintype W] in
include hside in
/-- At a left vertex, `∑ (φ₂₂ S₁₁ + φ₂₁ S₁₂)` over its darts is the number of its
neighbours labelled `11` if it is labelled `11`, and zero otherwise. -/
theorem sum_host_left (v : W) (hsv : side v = false)
    (S₁ : FacePotential R (phi K side L c₁ c₁)) (S₂ : FacePotential R (phi K side L c₁ c₂))
    (S₃ : FacePotential R (phi K side L c₂ c₁)) (S₄ : FacePotential R (phi K side L c₂ c₂)) :
    ∑ a ∈ Finset.univ.filter (fun a => (K.dartPair a).1 = v),
        (phi K side L c₂ c₂ a.1 * S₁.pot a + phi K side L c₂ c₁ a.1 * S₂.pot a) =
      ∑ a ∈ Finset.univ.filter (fun a => (K.dartPair a).1 = v),
        phi K side L c₁ c₁ a.1 * phi K side L c₂ c₂ a.1 := by
  set D := Finset.univ.filter (fun a : Dart F => (K.dartPair a).1 = v) with hD
  have hmem : ∀ a ∈ D, (K.dartPair a).1 = v := fun a ha => (Finset.mem_filter.mp ha).2
  have hl : ∀ a ∈ D, ∀ f g : ZMod 2 × ZMod 2 →+ ZMod 2,
      phi K side L f g a.1 = f (L v) * g (L (K.dartPair a).2) := by
    intro a ha f g
    have h := dart_left hside (a := a) (by rw [hmem a ha]; exact hsv)
    rw [phi, h.1, h.2, hmem a ha]
  -- `y a` is the label of the far end of `a`
  set y : Dart F → ZMod 2 × ZMod 2 := fun a => L (K.dartPair a).2 with hy
  have hrot : ∀ (f g : ZMod 2 × ZMod 2 →+ ZMod 2) (S : FacePotential R (phi K side L f g)),
      ∀ a ∈ D, S.pot (R.rotation a) = S.pot a + f (L v) * g (y a) := by
    intro f g S a ha
    rw [S.rotation, hl a ha]
  have lhsEq : ∑ a ∈ D, (phi K side L c₂ c₂ a.1 * S₁.pot a + phi K side L c₂ c₁ a.1 * S₂.pot a) =
      ∑ a ∈ D, ((L v).2 * (y a).2 * S₁.pot a + (L v).2 * (y a).1 * S₂.pot a) :=
    Finset.sum_congr rfl fun a ha => by rw [hl a ha c₂ c₂, hl a ha c₂ c₁]; rfl
  have rhsEq : ∑ a ∈ D, phi K side L c₁ c₁ a.1 * phi K side L c₂ c₂ a.1 =
      ∑ a ∈ D, (L v).1 * (y a).1 * ((L v).2 * (y a).2) :=
    Finset.sum_congr rfl fun a ha => by rw [hl a ha c₁ c₁, hl a ha c₂ c₂]; rfl
  rw [lhsEq, rhsEq]
  rcases zmod_two_cases (L v).1 with h1 | h1
  · -- `S₁₁` and `S₁₂` are constant around `v`
    have e1 := sum_host_const v S₁.pot S₄.pot (fun a => (L v).2 * (y a).2)
      (fun a ha => by rw [hrot c₁ c₁ S₁ a ha]; simp [c₁, h1])
      (fun a ha => by rw [hrot c₂ c₂ S₄ a ha]; rfl)
    have e2 := sum_host_const v S₂.pot S₃.pot (fun a => (L v).2 * (y a).1)
      (fun a ha => by rw [hrot c₁ c₂ S₂ a ha]; simp [c₁, c₂, h1])
      (fun a ha => by rw [hrot c₂ c₁ S₃ a ha]; rfl)
    rw [← hD] at e1 e2
    rw [Finset.sum_add_distrib, e1, e2, h1]
    simp
  · -- the Leibniz rule for `S₁₁` and `S₁₂`
    have e := sum_host_shift v S₁.pot S₂.pot (fun a => (y a).1) (fun a => (y a).2)
      (fun a ha => by rw [hrot c₁ c₁ S₁ a ha]; simp [c₁, h1])
      (fun a ha => by rw [hrot c₁ c₂ S₂ a ha]; simp [c₁, c₂, h1])
    rw [← hD] at e
    have lhs : ∑ a ∈ D, ((L v).2 * (y a).2 * S₁.pot a + (L v).2 * (y a).1 * S₂.pot a) =
        (L v).2 * ∑ a ∈ D, ((y a).2 * S₁.pot a + (y a).1 * S₂.pot a) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have rhs : ∑ a ∈ D, (L v).1 * (y a).1 * ((L v).2 * (y a).2) =
        (L v).2 * ∑ a ∈ D, (y a).1 * (y a).2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [h1]; ring
    rw [lhs, rhs, e]

omit [Fintype W] in
include hside in
/-- At a right vertex, `∑ (φ₂₂ S₁₁ + φ₂₁ S₁₂)` over its darts is zero. -/
theorem sum_host_right (v : W) (hsv : side v = true)
    (S₁ : FacePotential R (phi K side L c₁ c₁)) (S₂ : FacePotential R (phi K side L c₁ c₂))
    (S₃ : FacePotential R (phi K side L c₂ c₁)) (S₄ : FacePotential R (phi K side L c₂ c₂)) :
    ∑ a ∈ Finset.univ.filter (fun a => (K.dartPair a).1 = v),
        (phi K side L c₂ c₂ a.1 * S₁.pot a + phi K side L c₂ c₁ a.1 * S₂.pot a) = 0 := by
  set D := Finset.univ.filter (fun a : Dart F => (K.dartPair a).1 = v) with hD
  have hmem : ∀ a ∈ D, (K.dartPair a).1 = v := fun a ha => (Finset.mem_filter.mp ha).2
  have hr : ∀ a ∈ D, ∀ f g : ZMod 2 × ZMod 2 →+ ZMod 2,
      phi K side L f g a.1 = f (L (K.dartPair a).2) * g (L v) := by
    intro a ha f g
    have h := dart_right hside (a := a) (by rw [hmem a ha]; exact hsv)
    rw [phi, h.1, h.2, hmem a ha]
  set x : Dart F → ZMod 2 × ZMod 2 := fun a => L (K.dartPair a).2 with hx
  have hrot : ∀ (f g : ZMod 2 × ZMod 2 →+ ZMod 2) (S : FacePotential R (phi K side L f g)),
      ∀ a ∈ D, S.pot (R.rotation a) = S.pot a + f (x a) * g (L v) := by
    intro f g S a ha
    rw [S.rotation, hr a ha]
  -- `U = y₂ S₁₁ + y₁ S₁₂` is constant around `v`
  set U : Dart F → ZMod 2 := fun a => (L v).2 * S₁.pot a + (L v).1 * S₂.pot a with hU
  have hUrot : ∀ a ∈ D, U (R.rotation a) = U a := by
    intro a ha
    simp only [hU, hrot c₁ c₁ S₁ a ha, hrot c₁ c₂ S₂ a ha, c₁, c₂, AddMonoidHom.coe_fst,
      AddMonoidHom.coe_snd]
    have : (2 : ZMod 2) * ((L v).1 * (L v).2 * (x a).1) = 0 := by rw [zmod_two_two, zero_mul]
    linear_combination this
  have hgoal : ∑ a ∈ D, (phi K side L c₂ c₂ a.1 * S₁.pot a + phi K side L c₂ c₁ a.1 * S₂.pot a) =
      ∑ a ∈ D, (x a).2 * U a := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hr a ha c₂ c₂, hr a ha c₂ c₁]
    simp only [hU, hx, c₁, c₂, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd]
    ring
  rw [hgoal]
  rcases zmod_two_cases (L v).1 with h1 | h1
  · rcases zmod_two_cases (L v).2 with h2 | h2
    · refine Finset.sum_eq_zero fun a _ => ?_
      simp [hU, h1, h2]
    · exact sum_host_const v U S₄.pot (fun a => (x a).2) hUrot
        (fun a ha => by rw [hrot c₂ c₂ S₄ a ha]; simp [c₂, h2])
  · exact sum_host_const v U S₃.pot (fun a => (x a).2) hUrot
      (fun a ha => by rw [hrot c₂ c₁ S₃ a ha]; simp [c₁, c₂, h1])

include hside in
/-- **The parity lemma on a rotation system with face potentials.** The number
of edges whose left end and right end are both labelled `11` is even, as a sum
in `𝔽₂`. -/
theorem sum_phi_eq_zero
    (S₁ : FacePotential R (phi K side L c₁ c₁)) (S₂ : FacePotential R (phi K side L c₁ c₂))
    (S₃ : FacePotential R (phi K side L c₂ c₁)) (S₄ : FacePotential R (phi K side L c₂ c₂)) :
    ∑ e, phi K side L c₁ c₁ e * phi K side L c₂ c₂ e = 0 := by
  classical
  -- summed over the darts of each edge
  have htot : ∑ a : Dart F, (phi K side L c₂ c₂ a.1 * S₁.pot a + phi K side L c₂ c₁ a.1 * S₂.pot a)
      =
      0 := by
    rw [Finset.sum_add_distrib, S₁.sum_darts, S₂.sum_darts, ← Finset.sum_add_distrib]
    have : ∀ e, phi K side L c₂ c₂ e * phi K side L c₁ c₁ e +
        phi K side L c₂ c₁ e * phi K side L c₁ c₂ e =
        2 * (phi K side L c₁ c₁ e * phi K side L c₂ c₂ e) := by
      intro e; simp only [phi]; ring
    rw [Finset.sum_congr rfl fun e _ => this e, zmod_two_two]
    simp
  -- summed vertex by vertex
  have hver : ∑ a : Dart F, (phi K side L c₂ c₂ a.1 * S₁.pot a + phi K side L c₂ c₁ a.1 * S₂.pot a)
      =
      ∑ a : Dart F, (if side (K.dartPair a).1 = false then
        phi K side L c₁ c₁ a.1 * phi K side L c₂ c₂ a.1 else 0) := by
    rw [← Finset.sum_fiberwise Finset.univ (fun a => (K.dartPair a).1),
      ← Finset.sum_fiberwise Finset.univ (fun a => (K.dartPair a).1)]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hcond : ∀ a ∈ Finset.univ.filter (fun a : Dart F => (K.dartPair a).1 = v),
        side (K.dartPair a).1 = side v := fun a ha => by rw [(Finset.mem_filter.mp ha).2]
    cases hsv : side v
    · rw [sum_host_left hside v hsv S₁ S₂ S₃ S₄]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hcond a ha, hsv]
      simp
    · rw [sum_host_right hside v hsv S₁ S₂ S₃ S₄]
      refine (Finset.sum_eq_zero fun a ha => ?_).symm
      rw [hcond a ha, hsv]
      simp
  -- each edge has exactly one dart hosted on the left
  have hleft : ∑ a : Dart F, (if side (K.dartPair a).1 = false then
        phi K side L c₁ c₁ a.1 * phi K side L c₂ c₂ a.1 else 0) =
      ∑ e, phi K side L c₁ c₁ e * phi K side L c₂ c₂ e := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_bool]
    simp only [dartPair, ite_true, Bool.false_eq_true, ite_false]
    rcases bool_ne_cases (hside e) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  rw [← hleft, ← hver, htot]

end SymPlGH.Paper.RealHadamard

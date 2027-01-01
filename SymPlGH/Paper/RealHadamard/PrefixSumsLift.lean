module

public import SymPlGH.Paper.Witnesses.PinnedFormula

/-!
# The evaluation formula with partially read colours

Section 49 (with Theorems 4.1 and 5.1). Read the original
colours in stages: grid word, core coordinates, then the index in the proportional class. While
the class indices are unread, a vertex may carry any restriction on its core label and on any
of its word bits. Such restrictions on separate coordinates factor: the core restriction passes
to the zero sheet, and the restriction of bit `j` passes to the Ising sum of bit `j` as an
indicator weight (`read_dependent_formula`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Paper.Formula SymPlGH.Paper.Witnesses
open scoped BigOperators

/-- A colour agrees with what has been read: its core label satisfies `A`, and every word bit
`j` with a read value `b` equals `b`. -/
def ReadAgrees {X Cr Ax : Type} (label : X → Cr) (word : X → Ax → Bool) (A : Cr → Prop)
    (bits : Ax → Option Bool) (x : X) : Prop :=
  A (label x) ∧ ∀ j b, bits j = some b → word x j = b

/-- The weight of one bit given what has been read of it: the indicator of the read value, or
one if unread. -/
def readWeight (o : Option Bool) (c : Bool) : ℂ :=
  match o with
  | some b => if c = b then 1 else 0
  | none => 1

theorem prod_readWeight {Ax : Type} [Fintype Ax] (bits : Ax → Option Bool) (s : Ax → Bool) :
    (∏ j, readWeight (bits j) (s j)) =
      if ∀ j b, bits j = some b → s j = b then 1 else 0 := by
  classical
  split_ifs with h
  · refine Finset.prod_eq_one fun j _ => ?_
    cases hb : bits j with
    | none => rfl
    | some b => simp [readWeight, h j b hb]
  · push Not at h
    obtain ⟨j, b, hb, hs⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [readWeight, hb, hs])

open Classical in
/-- The class moment of the colours agreeing with what has been read. -/
theorem classMoment_read {X Cr Ax : Type} [Fintype X] [DecidableEq Cr] (label : X → Cr)
    (word : X → Ax → Bool) (φ : X → ℂ) (A : Cr → Prop) (bits : Ax → Option Bool)
    [Fintype {x // ReadAgrees label word A bits x}] (a : Cr) (s : Ax → Bool) (d : ℕ) :
    classMoment (fun x : {x // ReadAgrees label word A bits x} => label x.1) (fun x => word x.1)
        (fun x => φ x.1) a s d =
      (if A a ∧ ∀ j b, bits j = some b → s j = b then classMoment label word φ a s d else 0) := by
  classical
  unfold classMoment
  rw [Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_subtype (Finset.univ.filter (ReadAgrees label word A bits)) (by simp)
      (fun x => if label x = a ∧ word x = s then φ x ^ d else 0)]
  rw [Finset.sum_filter]
  split_ifs with h
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : label x = a ∧ word x = s
    · have : ReadAgrees label word A bits x := by
        refine ⟨hx.1 ▸ h.1, fun j b hb => ?_⟩
        rw [hx.2]
        exact h.2 j b hb
      simp [this, hx]
    · simp [hx]
  · refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : label x = a ∧ word x = s
    · have : ¬ ReadAgrees label word A bits x := by
        rintro ⟨hA, hb⟩
        refine h ⟨hx.1 ▸ hA, fun j b hj => ?_⟩
        rw [← hx.2]
        exact hb j b hj
      simp [this]
    · simp [hx]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

open Classical in
/-- **The evaluation formula with partially read colours.** As `dependent_formula_unary`, over
the colourings agreeing at every vertex `v` with a read restriction: core label in `A v` and
word bits as in `bits v`, the class index unread. The value is the scalar `Λ/μ` per edge, the
local factor per vertex, the value of the zero sheet over the colourings whose core labels lie
in `A v`, and one Ising sum per bit `j` whose unary weight at `v` carries the indicator of the
bit read at `v`. -/
theorem read_dependent_formula (G : MultiGraph V E) {Cr Ax : Type} [Fintype Cr] [DecidableEq Cr]
    [Fintype Ax] [DecidableEq Ax] {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    (labX : ∀ v, X v → Cr) (wordX : ∀ v, X v → Ax → Bool) (φ : ∀ v, X v → ℂ)
    (labY : ∀ v, Y v → Cr) (wordY : ∀ v, Y v → Ax → Bool) (θ : ∀ v, Y v → ℂ)
    (Λ μ : ℂ) (hμ : μ ≠ 0) (H : Cr → Cr → ℂ) (κ : Ax → ℂ)
    (R : V → ℕ → ℂ) (u : V → ℕ → Ax → Bool → ℂ)
    (compare : ∀ v a s d, classMoment (labX v) (wordX v) (φ v) a s d =
      R v d * classMoment (labY v) (wordY v) (θ v) a (fun _ => false) d * ∏ j, u v d j (s j))
    (A : V → Cr → Prop) (bits : V → Ax → Option Bool) :
    (∑ σ : (∀ v, {x : X v // ReadAgrees (labX v) (wordX v) (A v) (bits v) x}), ∏ ε,
        Λ * φ _ (σ (G.src ε)).1 * φ _ (σ (G.dst ε)).1 *
        H (labX _ (σ (G.src ε)).1) (labX _ (σ (G.dst ε)).1) *
        wordFactor κ (wordX _ (σ (G.src ε)).1) (wordX _ (σ (G.dst ε)).1)) =
      (Λ / μ) ^ Fintype.card E * (∏ v, R v (G.degree v)) *
        (∑ σ : (∀ v, {y : {y : Y v // ReadAgrees (labY v) (wordY v) (A v) (fun _ => none) y} //
            wordY v y.1 = fun _ => false}), ∏ ε,
          μ * θ _ (σ (G.src ε)).1.1 * θ _ (σ (G.dst ε)).1.1 *
            H (labY _ (σ (G.src ε)).1.1) (labY _ (σ (G.dst ε)).1.1)) *
        ∏ j, unaryIsingSum G (κ j)
          (fun v c => u v (G.degree v) j (decide (c = 1)) * readWeight (bits v j)
              (decide (c = 1))) := by
  classical
  refine dependent_formula_unary G (X := fun v => {x : X v // ReadAgrees (labX v) (wordX v) (A v)
      (bits v) x}) (Y := fun v => {y : Y v // ReadAgrees (labY v) (wordY v) (A v)
      (fun _ => none) y})
    (fun v x => labX v x.1) (fun v x => wordX v x.1) (fun v x => φ v x.1)
    (fun v y => labY v y.1) (fun v y => wordY v y.1) (fun v y => θ v y.1)
    Λ μ hμ H κ R (fun v d j c => u v d j c * readWeight (bits v j) c) ?_
  intro v a s d
  have hnone : ∀ (j : Ax) (b : Bool), (none : Option Bool) = some b → false = b :=
    fun j b h => absurd h (by simp)
  rw [classMoment_read, classMoment_read, Finset.prod_mul_distrib, prod_readWeight]
  by_cases hA : A v a
  · by_cases hs : ∀ j b, bits v j = some b → s j = b
    · rw [ite_eq_left ⟨hA, hs⟩, ite_eq_left ⟨hA, hnone⟩, ite_eq_left hs, mul_one]
      exact compare v a s d
    · rw [ite_eq_right (fun h => hs h.2), ite_eq_left ⟨hA, hnone⟩, ite_eq_right hs, mul_zero,
        mul_zero]
  · rw [ite_eq_right (fun h => hA h.1), ite_eq_right (fun h => hA h.1), mul_zero, zero_mul]

end SymPlGH.Paper.RealHadamard

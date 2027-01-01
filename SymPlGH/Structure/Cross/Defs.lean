module

public import SymPlGH.Structure.Grid.Ising

/-!
# The rectangular grid of Cross and the symmetric grid of Grid

See Theorems 22.8, 23.3 and 24.2.

`CrossGrid D` is the conclusion of Cross at a rectangular complex matrix
`D`, in independent class coordinates `(a,s)` on rows and `(b,u)` on columns:

  `D x y = λ θ_x θ'_y A(a_x, b_y) ∏_ν κ_ν^{s_ν(x) ⊕ u_ν(y)}`,

with `A` a root-of-unity complex Hadamard matrix, root-of-unity phases,
`κ_ν ∉ {0, 1, -1}`, and every class `(a,s)` of one size on its shore.
`CrossGrid.MomentLaw` is the two moment laws of Characters.

`SymmetricGrid D` is the conclusion of the grid theorem (Theorems 22.8 and 23.3) at a
symmetric matrix: one labelling, one phase, symmetric core and the moment law.

Both forget to the fixed-presentation data of `Structure.Grid.Ising`, whose
Ising identity then holds unconditionally.
-/

@[expose] public section

namespace SymPlGH.Structure

open SymPlGH.Structure.Grid SymPlGH.GHStatement PlanarCounting.Statement
open scoped BigOperators

/-- A root of unity, in the convention of `Assembly.PeriodicLift`. -/
def IsTorsion (z : ℂ) : Prop := ∃ n, 0 < n ∧ z ^ n = 1

/-- A root of unity is nonzero. -/
theorem IsTorsion.ne_zero {z : ℂ} (h : IsTorsion z) : z ≠ 0 := by
  obtain ⟨n, hn, hz⟩ := h
  rintro rfl
  rw [zero_pow hn.ne'] at hz
  exact zero_ne_one hz

/-- The product of two roots of unity is a root of unity. -/
theorem IsTorsion.mul {z w : ℂ} (hz : IsTorsion z) (hw : IsTorsion w) : IsTorsion (z * w) := by
  obtain ⟨n, hn, hzn⟩ := hz
  obtain ⟨m, hm, hwm⟩ := hw
  refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
  rw [mul_pow, pow_mul, hzn, one_pow, mul_comm n m, pow_mul, hwm, one_pow, one_mul]

/-- The inverse of a root of unity is a root of unity. -/
theorem IsTorsion.inv {z : ℂ} (hz : IsTorsion z) : IsTorsion z⁻¹ := by
  obtain ⟨n, hn, hzn⟩ := hz
  exact ⟨n, hn, by rw [inv_pow, hzn, inv_one]⟩

/-- A root of unity times its complex conjugate is one. -/
theorem IsTorsion.mul_conj {z : ℂ} (hz : IsTorsion z) : z * (starRingEnd ℂ) z = 1 := by
  obtain ⟨n, hn, hzn⟩ := hz
  rw [Complex.mul_conj', Complex.norm_eq_one_of_pow_eq_one hzn hn.ne']
  norm_num

/-- **The rectangular grid.** The rectangular grid of a sorted edge with its class sizes. -/
structure CrossGrid {l r : ℕ} (D : Fin l → Fin r → ℂ) where
  classes : ℕ
  bits : ℕ
  leftLabel : Fin l → Fin classes
  rightLabel : Fin r → Fin classes
  leftWord : Fin l → Fin bits → Fin 2
  rightWord : Fin r → Fin bits → Fin 2
  leftSize : ℕ
  rightSize : ℕ
  leftSize_pos : 0 < leftSize
  rightSize_pos : 0 < rightSize
  left_card : ∀ a s, Fintype.card {x // leftLabel x = a ∧ leftWord x = s} = leftSize
  right_card : ∀ b u, Fintype.card {y // rightLabel y = b ∧ rightWord y = u} = rightSize
  scale : ℂ
  scale_ne_zero : scale ≠ 0
  leftPhase : Fin l → ℂ
  rightPhase : Fin r → ℂ
  leftPhase_torsion : ∀ x, IsTorsion (leftPhase x)
  rightPhase_torsion : ∀ y, IsTorsion (rightPhase y)
  core : Matrix (Fin classes) (Fin classes) ℂ
  core_torsion : ∀ a b, IsTorsion (core a b)
  hadamard : core * core.conjTranspose = (classes : ℂ) • (1 : Matrix (Fin classes) (Fin classes) ℂ)
  coupling : Fin bits → ℂ
  coupling_ne_zero : ∀ ν, coupling ν ≠ 0
  coupling_ne_one : ∀ ν, coupling ν ≠ 1
  coupling_ne_neg_one : ∀ ν, coupling ν ≠ -1
  entry : ∀ x y, D x y = scale * leftPhase x * rightPhase y * core (leftLabel x) (rightLabel y) *
    gridFactor coupling (leftWord x) (rightWord y)

namespace CrossGrid

variable {l r : ℕ} {D : Fin l → Fin r → ℂ}

/-- The fixed-presentation data of the grid. -/
def toSortedGridForm (G : CrossGrid D) : SortedGridForm D where
  classes := G.classes
  bits := G.bits
  leftLabel := G.leftLabel
  rightLabel := G.rightLabel
  leftWord := G.leftWord
  rightWord := G.rightWord
  scale := G.scale
  leftPhase := G.leftPhase
  rightPhase := G.rightPhase
  core := G.core
  coupling := G.coupling
  entry := G.entry

/-- **The character law** on both shores: at every degree one sign character for
each shore, independent of the core label, with zero allowed. -/
def MomentLaw (G : CrossGrid D) (left right : ℕ → Fin G.bits → Bool) : Prop :=
  G.toSortedGridForm.MomentLaw left right

end CrossGrid

/-- **The grid form and the moment law** (Theorems 22.8 and 23.3). The symmetric grid of an ordinary edge: one
labelling and one phase on both arguments, a symmetric root-of-unity
Hadamard core, and the moment law. -/
structure SymmetricGrid {q : ℕ} (D : Fin q → Fin q → ℂ) where
  classes : ℕ
  bits : ℕ
  label : Fin q → Fin classes
  word : Fin q → Fin bits → Fin 2
  size : ℕ
  size_pos : 0 < size
  card : ∀ a s, Fintype.card {x // label x = a ∧ word x = s} = size
  scale : ℂ
  scale_ne_zero : scale ≠ 0
  phase : Fin q → ℂ
  phase_torsion : ∀ x, IsTorsion (phase x)
  core : Matrix (Fin classes) (Fin classes) ℂ
  core_torsion : ∀ a b, IsTorsion (core a b)
  core_symmetric : core.transpose = core
  hadamard : core * core.conjTranspose = (classes : ℂ) • (1 : Matrix (Fin classes) (Fin classes) ℂ)
  coupling : Fin bits → ℂ
  coupling_ne_zero : ∀ ν, coupling ν ≠ 0
  coupling_ne_one : ∀ ν, coupling ν ≠ 1
  coupling_ne_neg_one : ∀ ν, coupling ν ≠ -1
  entry : ∀ x y, D x y = scale * phase x * phase y * core (label x) (label y) *
    gridFactor coupling (word x) (word y)
  character : ℕ → Fin bits → Bool
  moment_law : ∀ l a s,
    (∑ x ∈ Finset.univ.filter (fun x => label x = a ∧ word x = s), phase x ^ l) =
      (∑ x ∈ Finset.univ.filter (fun x => label x = a ∧ word x = 0), phase x ^ l) *
        signCharacter (character l) s

namespace SymmetricGrid

variable {q : ℕ} {D : Fin q → Fin q → ℂ}

/-- The fixed-presentation data of the grid. -/
def toGridForm (G : SymmetricGrid D) : GridForm D where
  classes := G.classes
  bits := G.bits
  label := G.label
  word := G.word
  scale := G.scale
  phase := G.phase
  core := G.core
  coupling := G.coupling
  entry := G.entry

/-- The grid form of a symmetric grid satisfies the moment law of its character. -/
theorem momentLaw (G : SymmetricGrid D) : G.toGridForm.MomentLaw G.character := by
  intro l a s
  exact G.moment_law l a s

end SymmetricGrid

end SymPlGH.Structure

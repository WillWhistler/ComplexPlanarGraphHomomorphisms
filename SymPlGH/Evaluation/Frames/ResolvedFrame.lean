module

public import SymPlGH.Evaluation.Frames.Resolution
public import SymPlGH.Evaluation.Odd.Structure.OpenedReader
public import Mathlib.RingTheory.Algebraic.Defs

/-!
# Resolved frames: the regular part of a frame with its slot action, letters and points

See Lemma 13.19 (the regular part `K = OA` of the frame is a special dagger Frobenius algebra, and a
nonzero special dagger Frobenius algebra may serve as a code; the passages `c_Y` of `K` through the letters with
their laws; the images `γ_i(e_x)` of the points of a code) and Lemma 13.27 (the slot permutations act by unitary
algebra automorphisms `α_g`, and `π_g = m(I ⊗ α_g)` resolves `E = K ⊗ K`: `π_g π_h^* = [g = h] I`,
`∑_g π_g^* π_g = I`, and the cables intertwine `α_g`), Lemma 15.17 (the letters),
Theorem 14.1 and Section 14 (the mates) and Section 15 (algebraic entries).

The record datum (`ComplexRecordData`) reads its reference, its passages and its readers on these data alone. They are
stated here on orthonormal coordinates `Fin k` of `K`, with no code family; nothing asks `K` to be commutative.

* `ResolvedFrame Γ k`: the product, the unit and the action `α` of a finite group `Γ` (the slot permutations), with the
  laws of a special dagger Frobenius algebra, of a unitary action by unital algebra automorphisms, and of the
  resolution `π_g = m(I ⊗ α_g)` (`framePi`); its unit is nonzero when `K` is (`ResolvedFrame.unit_ne_zero`).
* `ResolvedFrame.comap`: the frame for a group isomorphic to `Γ`; `typedSlotPerm`: the slot permutations of slots
  numbered by finite types (Lemma 13.19: one slot of the sort `s` for each point of its code) as permutations of
  `Fin`.
* `ResolvedLetters Fr letters dim`: the passages `c_a : K ⊗ Y_a → Y_a ⊗ K` through letters `Y_a` of dimensions
  `dim a`, unitary, with the product and unit laws of Lemma 13.19 and rule 2 at every passage;
  `ResolvedLetters.Mates`: for a duality of the letters, the passage through the dual letter is the mate of the passage
  through the letter.
* `SortPoints Fr s`: the images `h_(i,x) = γ_i(e_x)` of the points `x` of a code of the sort `s` at its slots `i`, read
  as right multiplications of `K`: self-adjoint, orthogonal for one point at two slots, summing to the identity over
  the slots, moved by the slot permutations.
* `ResolvedReader Pt Y`: the projections `ρ_x` of a reader of a letter `Y` by the code of `Pt`.
* `ResolvedFrame.Algebraic`, `ResolvedLetters.Algebraic`, `SortPoints.Algebraic`: algebraic entries.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

/-- **`π_g = m (I ⊗ α_g)`** (Lemma 13.27), for the product `m` and the action `α` of a frame. -/
def framePi {k : ℕ} {Γ : Type} (mul : Matrix (Fin k) (Fin k × Fin k) ℂ) (α : Γ → Matrix (Fin k) (Fin k) ℂ)
    (g : Γ) : Matrix (Fin k) (Fin k × Fin k) ℂ :=
  Matrix.of fun i ab => ∑ t, mul i (ab.1, t) * α g t ab.2

/-- **A resolved frame** (for Lemma 15.17): the regular part `K` of a frame in orthonormal coordinates `Fin k`, with its
product `mul` and unit `unit`, a special dagger Frobenius algebra, and a finite group `Γ` (the slot permutations)
acting by unitary unital algebra automorphisms `α`, whose maps `π_g = m (I ⊗ α_g)` (`framePi`) resolve `E = K ⊗ K`:
`π_g π_h^* = [g = h] I` and `∑_g π_g^* π_g = I`. -/
structure ResolvedFrame (Γ : Type) [Group Γ] [Fintype Γ] [DecidableEq Γ] (k : ℕ) where
  /-- The product of `K`. -/
  mul : Matrix (Fin k) (Fin k × Fin k) ℂ
  /-- The unit of `K`. -/
  unit : Fin k → ℂ
  /-- The action of `Γ` on `K` (Lemma 13.27: `α_g` moves the factor `i` to `g_s(i)`). -/
  α : Γ → Matrix (Fin k) (Fin k) ℂ
  mul_assoc : ∀ i a b c, ∑ t, mul i (t, c) * mul t (a, b) = ∑ t, mul i (a, t) * mul t (b, c)
  unit_mul : ∀ i b, ∑ a, unit a * mul i (a, b) = if i = b then 1 else 0
  mul_unit : ∀ i a, ∑ b, unit b * mul i (a, b) = if i = a then 1 else 0
  special : mul * mulᴴ = 1
  frobenius : ∀ i j a b, ∑ t, mul i (a, t) * mulᴴ (t, j) b = ∑ t, mulᴴ (i, j) t * mul t (a, b)
  α_one : α 1 = 1
  α_mul : ∀ g h, α (g * h) = α g * α h
  α_unitary : ∀ g, α g * (α g)ᴴ = 1
  α_mul_hom : ∀ g i a b, ∑ t, α g i t * mul t (a, b) = ∑ s, ∑ s', mul i (s, s') * α g s a * α g s' b
  α_unit : ∀ g, α g *ᵥ unit = unit
  pi_orth : ∀ g h, framePi mul α g * (framePi mul α h)ᴴ = if g = h then 1 else 0
  pi_complete : ∑ g, (framePi mul α g)ᴴ * framePi mul α g = 1

namespace ResolvedFrame

variable {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ] {k : ℕ} (Fr : ResolvedFrame Γ k)

/-- **The unit of a nonzero resolved frame is nonzero** (Lemma 13.19: the regular part of a frame with as many slots of
each sort as points is nonzero). -/
theorem unit_ne_zero (hk : 0 < k) : Fr.unit ≠ 0 := by
  intro h
  have u := Fr.unit_mul ⟨0, hk⟩ ⟨0, hk⟩
  simp [h] at u

/-- **The frame for a group isomorphic to `Γ`**: the action read through the isomorphism. -/
def comap {Γ' : Type} [Group Γ'] [Fintype Γ'] [DecidableEq Γ'] (φ : Γ' ≃* Γ) : ResolvedFrame Γ' k where
  mul := Fr.mul
  unit := Fr.unit
  α g := Fr.α (φ g)
  mul_assoc := Fr.mul_assoc
  unit_mul := Fr.unit_mul
  mul_unit := Fr.mul_unit
  special := Fr.special
  frobenius := Fr.frobenius
  α_one := by
    rw [map_one]
    exact Fr.α_one
  α_mul g h := by
    rw [map_mul]
    exact Fr.α_mul _ _
  α_unitary g := Fr.α_unitary _
  α_mul_hom g := Fr.α_mul_hom _
  α_unit g := Fr.α_unit _
  pi_orth g h := (Fr.pi_orth (φ g) (φ h)).trans (if_congr φ.injective.eq_iff rfl rfl)
  pi_complete := (Fintype.sum_equiv φ.toEquiv _ _ fun _ => rfl).trans Fr.pi_complete

/-- **The entries of a resolved frame are algebraic** (Section 15): the product, the unit and the action. -/
structure Algebraic : Prop where
  mul : ∀ i p, IsAlgebraic ℚ (Fr.mul i p)
  unit : ∀ i, IsAlgebraic ℚ (Fr.unit i)
  α : ∀ g i j, IsAlgebraic ℚ (Fr.α g i j)

end ResolvedFrame

/-- **The slot permutations of slots numbered by finite types** (Lemma 13.19: one slot of the sort `s` for each point
of its code), read through numberings `e s` of the types. -/
def typedSlotPerm {σ : Type} [Fintype σ] [DecidableEq σ] (Q : σ → Type) [∀ s, Fintype (Q s)]
    (e : ∀ s, Q s ≃ Fin (Fintype.card (Q s))) :
    SlotPerm (fun s => Fintype.card (Q s)) ≃* ((s : σ) → Equiv.Perm (Q s)) :=
  MulEquiv.piCongrRight fun s => (e s).symm.permCongrHom

/-- The typed slot permutation acts on a point of sort `s` through the enumeration `e s` and the
    permutation `g s`. -/
theorem typedSlotPerm_apply {σ : Type} [Fintype σ] [DecidableEq σ] (Q : σ → Type) [∀ s, Fintype (Q s)]
    (e : ∀ s, Q s ≃ Fin (Fintype.card (Q s))) (g : SlotPerm (fun s => Fintype.card (Q s))) (s : σ) (x : Q s) :
    typedSlotPerm Q e g s x = (e s).symm (g s (e s x)) := rfl

/-- **The passages of a resolved frame through letters** (for Lemma 15.17): for letters `Y_a` of dimensions
`dim a`, the passages `c_a : K ⊗ Y_a → Y_a ⊗ K` at `((y', v), (u, y))`: unitary, with the product law and the unit
law of Lemma 13.19, intertwining the slot action (Lemma 13.27, rule 2 at a passage). -/
structure ResolvedLetters {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ] {k : ℕ} (Fr : ResolvedFrame Γ k)
    (letters : ℕ) (dim : Fin letters → ℕ) where
  /-- The passage of `K` through each letter, at `((y', v), (u, y))`. -/
  pass : (a : Fin letters) → Matrix (Fin (dim a) × Fin k) (Fin k × Fin (dim a)) ℂ
  unitary_left : ∀ a, (pass a)ᴴ * pass a = 1
  unitary_right : ∀ a, pass a * (pass a)ᴴ = 1
  pass_mul : ∀ a y' v x y y'', ∑ t, pass a (y', v) (t, y) * Fr.mul t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, pass a (y₁, s) (y'', y) * pass a (y', t) (x, y₁) * Fr.mul v (t, s)
  pass_unit : ∀ a y' v y, ∑ u, Fr.unit u * pass a (y', v) (u, y) = if y' = y then Fr.unit v else 0
  pass_slotAction : ∀ a g y' v u y, ∑ t, pass a (y', v) (t, y) * Fr.α g t u =
    ∑ t, Fr.α g v t * pass a (y', t) (u, y)

namespace ResolvedLetters

variable {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ] {k : ℕ} {Fr : ResolvedFrame Γ k} {letters : ℕ}
  {dim : Fin letters → ℕ} (Lt : ResolvedLetters Fr letters dim)

/-- **The duals are the mates** (Theorem 14.1): for a duality `dual` of the letters, the passage through the dual letter
is the conjugate of the passage through the letter with input and output exchanged, read through the identification
of the two letters. -/
def Mates (dual : Fin letters → Fin letters) (hdim : ∀ a, dim (dual a) = dim a) : Prop :=
  ∀ a y₂ v t y, Lt.pass (dual a) (y₂, v) (t, y) =
    starRingEnd ℂ (Lt.pass a (finCongr (hdim a) y₂, t) (v, finCongr (hdim a) y))

/-- **The passages have algebraic entries** (Section 15). -/
def Algebraic : Prop := ∀ a p q, IsAlgebraic ℚ (Lt.pass a p q)

end ResolvedLetters

/-- **The points of a code of the sort `s` in a resolved frame** (Lemma 13.19): for each slot
`i` of `s` and point `x` of the code, the image `h_(i,x) = γ_i(e_x)` in `K`, read through the right multiplication
`R(h_(i,x))`: self-adjoint, orthogonal for one point at two slots, summing to the identity over the slots of `s`, and
carried by the slot permutations to the image at the moved slot (Lemma 13.27: `α_g γ_i = γ_(g_s(i))`). -/
structure SortPoints {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
    (Fr : ResolvedFrame (SlotPerm slots) k) (s : σ) where
  /-- The points of the code. -/
  X : Type
  [fintype : Fintype X]
  [decEq : DecidableEq X]
  /-- The image of the point `x` at the slot `i`. -/
  h : Fin (slots s) → X → Fin k → ℂ
  herm : ∀ i x, (rightMulM Fr.mul (h i x))ᴴ = rightMulM Fr.mul (h i x)
  mul : ∀ i j x, rightMulM Fr.mul (h i x) * rightMulM Fr.mul (h j x) =
    if i = j then rightMulM Fr.mul (h i x) else 0
  sum : ∀ x, ∑ i, rightMulM Fr.mul (h i x) = 1
  moves : ∀ (g : SlotPerm slots) i x,
    Fr.α g * rightMulM Fr.mul (h i x) = rightMulM Fr.mul (h (g s i) x) * Fr.α g

attribute [instance] SortPoints.fintype SortPoints.decEq

/-- **The images of the points have algebraic entries** (Section 15). -/
def SortPoints.Algebraic {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
    {Fr : ResolvedFrame (SlotPerm slots) k} {s : σ} (Pt : SortPoints Fr s) : Prop :=
  ∀ i x t, IsAlgebraic ℚ (Pt.h i x t)

/-- **A reader of a letter by a code with points `Pt`** (Lemma 13.19: a reader which is a natural
dagger action of a code): the projections `ρ_x` of the action of the points on the letter `Y`, self-adjoint,
orthogonal, summing to the identity. -/
structure ResolvedReader {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
    {Fr : ResolvedFrame (SlotPerm slots) k} {s : σ} (Pt : SortPoints Fr s) (Y : Type) [Fintype Y]
    [DecidableEq Y] where
  /-- The projection `ρ_x`, the action of the point `x`. -/
  proj : Pt.X → Matrix Y Y ℂ
  herm : ∀ x, (proj x).IsHermitian
  orth : ∀ x x', proj x * proj x' = if x = x' then proj x else 0
  sum : ∑ x, proj x = 1

end SymPlGH.Evaluation.Frames

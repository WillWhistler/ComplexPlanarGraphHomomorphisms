module

public import SymPlGH.Paper.Section13CompletionActions
public import SymPlGH.Paper.Section13Renumberings

/-!
# Completions are conjugations (Lemma 14.44)

The algebra of numberings `𝒩` has orthonormal coordinates `K`, its product `m = A.mul` and unit
`e = A.unit` (a `RegAlgebra`), associative, with the Frobenius law; the renumberings `g` of a group `G` act on
it by the unitary automorphisms `α g = ren_g`, fixing the unit (Lemma 13.27). A numbering is adjoined
to a string `Y` through a passage `P_{𝒩Y} = PY.c : 𝒩 ⊗ Y → Y ⊗ 𝒩` (a `RefPassage`, unitary, carrying the unit
across and respecting the product, Lemma 13.19(a)). For a map `f : Y → Y'` between strings

`compl_f = P_{𝒩Y'}⁻¹ (f ⊗ 1) P_{𝒩Y}` (`compl`),

the map `f` with the numbering carried from its left to its right and back. The completion of `f` on the edge
`𝒩 ⊗ 𝒩 ⊗ Y` is `completion A PY PV f`. On an edge the projections `Q_g = π_g^* π_g`, `π_g = m (1 ⊗ α_g)`,
resolve the identity; the *component of `g`* of `compl_f` is `ϱ ↦ f̂(Q_g (1_𝒩 ⊗ ϱ))` (`component`).

`completions` (**Lemma 14.44**): `compl_f` commutes with the right actions of `𝒩`; the completion is the only map
commuting with both actions with `f̂(1 ⊗ 1 ⊗ y) = 1 ⊗ f(y)`, and it is `f̂(η ⊗ η' ⊗ y) = η · compl_f(η' ⊗ y)`;
`compl_{gf} = compl_g compl_f` and `compl_{f^*} = compl_f^*`; the component of `g` satisfies
`compl^{(g)}_f(η ϱ) = ren_g(η) compl^{(g)}_f(ϱ)`; `compl_f = ∑_g compl^{(g)}_f`; and the adjoint of the component
of `g` of `compl_f` is the component of `g⁻¹` of `compl_{f^*}`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsCompletions

open Matrix SymPlGH.Evaluation.Odd.Record SymPlGH.Paper SymPlGH.Paper.Renumberings
open scoped Kronecker ComplexConjugate

variable {K G Y V W : Type} [Fintype K] [DecidableEq K] [Group G] [Fintype G] [DecidableEq G]
  [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- **The map `f` with the numbering carried from its left to its right and back**:
`compl_f = P_{𝒩Y'}⁻¹ (f ⊗ 1) P_{𝒩Y}`. -/
def compl (PY : RefPassage K Y ℂ) (PV : RefPassage K V ℂ) (f : Matrix V Y ℂ) : Matrix (K × V) (K × Y) ℂ :=
  conjugate PY PV f

/-- The unit of `𝒩` inserted on the left: `η ↦ 1_𝒩 ⊗ η`. -/
def unitLeft (A : RegAlgebra K ℂ) : Matrix (K × K) K ℂ := Matrix.of fun p c => if p.2 = c then A.unit p.1 else 0

/-- **The projection `Q_g = π_g^* π_g`** of an edge onto the component of `g`. -/
def Qg (A : RegAlgebra K ℂ) (α : G → Matrix K K ℂ) (g : G) : Matrix (K × K) (K × K) ℂ :=
  (pi A.mul α g)ᴴ * pi A.mul α g

/-- **The component of `g`** of `compl_f`: `ϱ ↦ f̂ (Q_g (1_𝒩 ⊗ ϱ))`. -/
def component (A : RegAlgebra K ℂ) (α : G → Matrix K K ℂ) (PY : RefPassage K Y ℂ) (PV : RefPassage K V ℂ)
    (f : Matrix V Y ℂ) (g : G) : Matrix (K × V) (K × Y) ℂ :=
  completion A PY PV f * ((Qg A α g ⊗ₖ (1 : Matrix Y Y ℂ)) * (unitLeft A ⊗ₖ (1 : Matrix Y Y ℂ)))

section Laws

variable (A : RegAlgebra K ℂ) (α : G → Matrix K K ℂ)

/-- `π_g (1 ⊗ η) = α_g(η)`. -/
theorem pi_mul_unitLeft (g : G) : pi A.mul α g * unitLeft A = α g := by
  ext i c
  simp only [Matrix.mul_apply, pi, unitLeft, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ t, ∑ a, A.mul i (a, t) * α g t c * A.unit a = if i = t then α g t c else 0 := fun t => by
    rw [show (if i = t then α g t c else 0) = (if i = t then 1 else 0) * α g t c by split_ifs <;> simp,
      ← A.unit_mul i t, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- `π_g^* = (1 ⊗ α_g^*) m^*`. -/
theorem pi_conjTranspose (g : G) :
    (pi A.mul α g)ᴴ = ((1 : Matrix K K ℂ) ⊗ₖ (α g)ᴴ) * (A.mul)ᴴ := by
  rw [pi_eq_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one]

/-- `Q_g (1 ⊗ η) = π_g^* α_g(η)`. -/
theorem Qg_mul_unitLeft (g : G) : Qg A α g * unitLeft A = (pi A.mul α g)ᴴ * α g := by
  rw [Qg, Matrix.mul_assoc, pi_mul_unitLeft]

/-- The component of `g`, through `π_g^* α_g`. -/
theorem component_eq (PY : RefPassage K Y ℂ) (PV : RefPassage K V ℂ) (f : Matrix V Y ℂ) (g : G) :
    component A α PY PV f g = completion A PY PV f * (((pi A.mul α g)ᴴ * α g) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [component, ← mul_kronecker_mul, Matrix.one_mul, Qg_mul_unitLeft]

/-- Reading at the unit is multiplying by `1 ⊗ ·`. -/
theorem atUnit_eq_mul (X : Matrix (K × V) ((K × K) × Y) ℂ) :
    atUnit A X = X * (unitLeft A ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  ext p ⟨c, y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [atUnit, Matrix.of_apply, kroneckerMap_apply, unitLeft, Matrix.one_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single c (fun b _ hb => Finset.sum_eq_zero fun y' _ => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single y (fun y' _ hy => by simp [hy]) (by simp)]
  simp [mul_comm]

/-- **The automorphism law in matrix form**: `α_g m = m (α_g ⊗ α_g)`. -/
theorem alpha_mul_m
    (α_hom : ∀ g i a b, ∑ t, α g i t * A.mul t (a, b) = ∑ s, ∑ s', A.mul i (s, s') * α g s a * α g s' b)
    (g : G) : α g * A.mul = A.mul * (α g ⊗ₖ α g) := by
  ext i ⟨a, b⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, α_hom, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by
    rw [kroneckerMap_apply]; ring

/-- **The left multiplication passes the automorphism**: `α_g L_η = L_{α_g η} α_g`. -/
theorem alpha_mul_leftMul
    (α_hom : ∀ g i a b, ∑ t, α g i t * A.mul t (a, b) = ∑ s, ∑ s', A.mul i (s, s') * α g s a * α g s' b)
    (g : G) (η : K → ℂ) : α g * leftMulR A η = leftMulR A (α g *ᵥ η) * α g := by
  ext i b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [leftMulR, Matrix.of_apply, mulVec, dotProduct]
  calc ∑ t, α g i t * ∑ a, A.mul t (a, b) * η a
      = ∑ a, (∑ t, α g i t * A.mul t (a, b)) * η a := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, (∑ s, ∑ s', A.mul i (s, s') * α g s a * α g s' b) * η a := by simp only [α_hom]
    _ = ∑ s, ∑ s', ∑ a, A.mul i (s, s') * α g s a * α g s' b * η a := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s', ∑ s, ∑ a, A.mul i (s, s') * α g s a * α g s' b * η a := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The Frobenius law: `m^*` is a map of left modules**, `m^* L_ζ = (L_ζ ⊗ 1) m^*`. -/
theorem mstar_mul_leftMul
    (frob : ∀ i j a b, ∑ t, A.mul i (a, t) * star (A.mul b (t, j)) = ∑ t, star (A.mul t (i, j)) * A.mul t (a, b))
    (ζ : K → ℂ) : (A.mul)ᴴ * leftMulR A ζ = (leftMulR A ζ ⊗ₖ (1 : Matrix K K ℂ)) * (A.mul)ᴴ := by
  ext ⟨a, t⟩ j'
  simp only [Matrix.mul_apply, leftMulR, Matrix.of_apply, conjTranspose_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h := frob a t s j'
  calc ∑ x, A.mul a (s, x) * ζ s * star (A.mul j' (x, t))
      = (∑ x, A.mul a (s, x) * star (A.mul j' (x, t))) * ζ s := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (∑ x, star (A.mul x (a, t)) * A.mul x (s, j')) * ζ s := by rw [h]
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- `π_g^*` is a map of left modules. -/
theorem piStar_mul_leftMul
    (frob : ∀ i j a b, ∑ t, A.mul i (a, t) * star (A.mul b (t, j)) = ∑ t, star (A.mul t (i, j)) * A.mul t (a, b))
    (g : G) (ζ : K → ℂ) :
    (pi A.mul α g)ᴴ * leftMulR A ζ = (leftMulR A ζ ⊗ₖ (1 : Matrix K K ℂ)) * (pi A.mul α g)ᴴ := by
  rw [pi_conjTranspose, Matrix.mul_assoc, mstar_mul_leftMul A frob, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

/-- **`Q_g (1 ⊗ η η') = (ren_g(η) ⊗ 1) Q_g (1 ⊗ η')`**, through `π_g^* α_g`. -/
theorem piStarAlpha_leftMul
    (α_hom : ∀ g i a b, ∑ t, α g i t * A.mul t (a, b) = ∑ s, ∑ s', A.mul i (s, s') * α g s a * α g s' b)
    (frob : ∀ i j a b, ∑ t, A.mul i (a, t) * star (A.mul b (t, j)) = ∑ t, star (A.mul t (i, j)) * A.mul t (a, b))
    (g : G) (η : K → ℂ) :
    (pi A.mul α g)ᴴ * α g * leftMulR A η =
      (leftMulR A (α g *ᵥ η) ⊗ₖ (1 : Matrix K K ℂ)) * ((pi A.mul α g)ᴴ * α g) := by
  rw [Matrix.mul_assoc, alpha_mul_leftMul A α α_hom, ← Matrix.mul_assoc, piStar_mul_leftMul A α frob,
    Matrix.mul_assoc]

/-- **The automorphism law, conjugated**: `α_g^* m (1 ⊗ α_g) = m (α_g^* ⊗ 1)`. -/
theorem alphaStar_m_alpha
    (α_unitary : ∀ g, α g * (α g)ᴴ = 1)
    (α_hom : ∀ g i a b, ∑ t, α g i t * A.mul t (a, b) = ∑ s, ∑ s', A.mul i (s, s') * α g s a * α g s' b)
    (g : G) : (α g)ᴴ * A.mul * ((1 : Matrix K K ℂ) ⊗ₖ α g) = A.mul * ((α g)ᴴ ⊗ₖ (1 : Matrix K K ℂ)) := by
  have left : (α g)ᴴ * α g = 1 := mul_eq_one_comm.mp (α_unitary g)
  have e : (1 : Matrix K K ℂ) ⊗ₖ α g = (α g ⊗ₖ α g) * ((α g)ᴴ ⊗ₖ (1 : Matrix K K ℂ)) := by
    rw [← mul_kronecker_mul, α_unitary g, Matrix.mul_one]
  rw [e, ← Matrix.mul_assoc, Matrix.mul_assoc _ A.mul, ← alpha_mul_m A α α_hom, ← Matrix.mul_assoc,
    left, Matrix.one_mul]

/-- Four finite sums in another order. -/
theorem sum4_perm {M : Type} [AddCommMonoid M] (f : K → K → K → K → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d := by
  calc _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_comm

/-- **The adjoint of a completion with a map on its first two factors.** -/
theorem leftExtend_adjoint (T : Matrix K K ℂ) (X : Matrix (K × V) (K × Y) ℂ) :
    ((A.mul * (T ⊗ₖ (1 : Matrix K K ℂ))) ⊗ₖ (1 : Matrix Y Y ℂ)) * (leftExtend A X)ᴴ =
      leftExtend A Xᴴ * (((T ⊗ₖ (1 : Matrix K K ℂ)) * (A.mul)ᴴ) ⊗ₖ (1 : Matrix V V ℂ)) := by
  ext ⟨c, y⟩ ⟨i, v⟩
  have mt : ∀ a b, (A.mul * (T ⊗ₖ (1 : Matrix K K ℂ))) c (a, b) = ∑ a', A.mul c (a', b) * T a' a := by
    intro a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single b (fun b' _ hb => by simp [kroneckerMap_apply, Matrix.one_apply, hb]) (by simp)]
    simp [kroneckerMap_apply]
  have tm : ∀ a b, ((T ⊗ₖ (1 : Matrix K K ℂ)) * (A.mul)ᴴ) (a, b) i = ∑ a'', T a a'' * star (A.mul i (a'', b)) := by
    intro a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a'' _ => ?_
    rw [Finset.sum_eq_single b (fun b' _ hb => by simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hb])
      (by simp)]
    simp [kroneckerMap_apply, conjTranspose_apply]
  have lhs : (((A.mul * (T ⊗ₖ (1 : Matrix K K ℂ))) ⊗ₖ (1 : Matrix Y Y ℂ)) * (leftExtend A X)ᴴ) (c, y) (i, v) =
      ∑ a, ∑ b, ∑ a', ∑ t, A.mul c (a', b) * T a' a * star (A.mul i (a, t)) * star (X (t, v) (b, y)) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single y (fun y' _ hy => by simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hy])
      (by simp)]
    simp only [kroneckerMap_apply, Matrix.one_apply, ite_true, mul_one, mt, conjTranspose_apply, leftExtend,
      Matrix.of_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have rhs : (leftExtend A Xᴴ * (((T ⊗ₖ (1 : Matrix K K ℂ)) * (A.mul)ᴴ) ⊗ₖ (1 : Matrix V V ℂ))) (c, y) (i, v) =
      ∑ a', ∑ t, ∑ b, ∑ a, A.mul c (a', b) * T a' a * star (A.mul i (a, t)) * star (X (t, v) (b, y)) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single v (fun v' _ hv => by simp [kroneckerMap_apply, Matrix.one_apply, hv]) (by simp)]
    simp only [kroneckerMap_apply, Matrix.one_apply, ite_true, mul_one, tm, conjTranspose_apply, leftExtend,
      Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [lhs, rhs, sum4_perm]

end Laws

section Lemma

variable (A : RegAlgebra K ℂ) (α : G → Matrix K K ℂ)

/-- **The adjoint of `compl_f`** for unitary passages: `compl_{f^*} = compl_f^*`. -/
theorem compl_adjoint {PY : RefPassage K Y ℂ} {PV : RefPassage K V ℂ} (uY : PY.cinv = PY.cᴴ)
    (uV : PV.cinv = PV.cᴴ) (f : Matrix V Y ℂ) : compl PV PY fᴴ = (compl PY PV f)ᴴ := by
  simp only [compl, conjugate, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, uY, uV,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **Lemma 14.44 (completions are conjugations).** Let a numbering be adjoined to strings `Y`, `Y'`, `Y''`
by passages `PY`, `PV`, `PW` (unitary, carrying the unit of `𝒩` across and respecting its product), and let
`f : Y → Y'`, `h : Y' → Y''`. Then `compl_f` commutes with the right actions of `𝒩`; the completion of `f` is
`f̂(η ⊗ η' ⊗ y) = η · compl_f(η' ⊗ y)`, and it is the only map that commutes with both actions and sends
`1 ⊗ 1 ⊗ y` to `1 ⊗ f(y)`; `compl_{hf} = compl_h compl_f` and `compl_{f^*} = compl_f^*`. For every renumbering
`g` the component of `g` satisfies `compl^{(g)}_f(η ϱ) = ren_g(η) compl^{(g)}_f(ϱ)`; `compl_f = ∑_g compl^{(g)}_f`;
and the adjoint of the component of `g` of `compl_f` is the component of `g⁻¹` of `compl_{f^*}`. -/
theorem completions_core (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (frob : ∀ i j a b, ∑ t, A.mul i (a, t) * star (A.mul b (t, j)) = ∑ t, star (A.mul t (i, j)) * A.mul t (a, b))
    (α_one : α 1 = 1) (α_mul : ∀ g h, α (g * h) = α g * α h) (α_unitary : ∀ g, α g * (α g)ᴴ = 1)
    (α_hom : ∀ g i a b, ∑ t, α g i t * A.mul t (a, b) = ∑ s, ∑ s', A.mul i (s, s') * α g s a * α g s' b)
    (pi_complete : ∑ g, (pi A.mul α g)ᴴ * pi A.mul α g = 1)
    (PY : RefPassage K Y ℂ) (PV : RefPassage K V ℂ) (PW : RefPassage K W ℂ)
    (hPY : PassageProductLaw A PY) (hPV : PassageProductLaw A PV)
    (hUY : PY.PassUnit A) (hUV : PV.PassUnit A) (uY : PY.cinv = PY.cᴴ) (uV : PV.cinv = PV.cᴴ)
    (f : Matrix V Y ℂ) (h : Matrix W V ℂ) :
    RightLin A PY PV (compl PY PV f) ∧
    completion A PY PV f = leftExtend A (compl PY PV f) ∧
    (∀ X : Matrix (K × V) ((K × K) × Y) ℂ,
        (∀ x : K → ℂ, X * edgeLeftAct A x = (leftMulR A x ⊗ₖ (1 : Matrix V V ℂ)) * X) →
        (∀ z : K → ℂ, X * edgeRightAct A PY z = numberedRightAct A PV z * X) →
        X * edgeUnits A = unitCols A * f → X = leftExtend A (compl PY PV f)) ∧
    compl PY PW (h * f) = compl PV PW h * compl PY PV f ∧
    compl PV PY fᴴ = (compl PY PV f)ᴴ ∧
    (∀ (g : G) (η : K → ℂ), component A α PY PV f g * (leftMulR A η ⊗ₖ (1 : Matrix Y Y ℂ)) =
        (leftMulR A (α g *ᵥ η) ⊗ₖ (1 : Matrix V V ℂ)) * component A α PY PV f g) ∧
    ∑ g, component A α PY PV f g = compl PY PV f ∧
    (∀ g : G, (component A α PY PV f g)ᴴ = component A α PV PY fᴴ g⁻¹) := by
  have acts := completion_actions A hA hmu PY PV hPY hPV hUY hUV f
  refine ⟨rightLin_conjugate A PY PV f, rfl, fun X hl hr hu => acts.2.2.2.1 X hl hr hu,
    conjugate_mul PY PV PW h f, compl_adjoint uY uV f, fun g η => ?_, ?_, fun g => ?_⟩
  · rw [component_eq, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
      piStarAlpha_leftMul A α α_hom frob, ← Matrix.mul_one (1 : Matrix Y Y ℂ), mul_kronecker_mul,
      Matrix.mul_one, ← Matrix.mul_assoc, completion_eq_leftExtend]
    have e := leftExtend_mul_edgeLeftAct A hA (conjugate PY PV f) (α g *ᵥ η)
    rw [edgeLeftAct] at e
    rw [e, Matrix.mul_assoc]
  · have hsum : ∑ g, Qg A α g = 1 := pi_complete
    simp only [component]
    rw [← Matrix.mul_sum, ← Matrix.sum_mul, ← sum_kronecker', hsum, one_kronecker_one, Matrix.one_mul,
      ← atUnit_eq_mul, completion_eq_leftExtend, atUnit_leftExtend]
    rfl
  · have ainv : α g⁻¹ = (α g)ᴴ := alpha_inv α_one α_mul α_unitary g
    have z1 : ((pi A.mul α g)ᴴ * α g)ᴴ = A.mul * ((α g)ᴴ ⊗ₖ (1 : Matrix K K ℂ)) := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, pi_eq_mul, ← Matrix.mul_assoc,
        alphaStar_m_alpha A α α_unitary α_hom]
    have z2 : (pi A.mul α g⁻¹)ᴴ * α g⁻¹ = ((α g)ᴴ ⊗ₖ (1 : Matrix K K ℂ)) * (A.mul)ᴴ := by
      have h1 := alphaStar_m_alpha A α α_unitary α_hom g⁻¹
      rw [ainv, conjTranspose_conjTranspose] at h1
      have h2 := congrArg conjTranspose h1
      simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose]
        at h2
      rw [pi_conjTranspose, ainv, conjTranspose_conjTranspose, ← h2, Matrix.mul_assoc]
    rw [component_eq, component_eq, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, z1, z2,
      completion_eq_leftExtend, completion_eq_leftExtend]
    have ca : conjugate PV PY fᴴ = (conjugate PY PV f)ᴴ := compl_adjoint uY uV f
    rw [ca]
    exact leftExtend_adjoint A (α g)ᴴ (conjugate PY PV f)

end Lemma


section Resolution

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- **The algebra of numberings of a family of label wires**, in the orthonormal coordinates of a slot
resolution. -/
def resAlgebra : RegAlgebra (Fin k) ℂ where
  mul := F.compMulOf sort R.ι
  unit := R.ιᴴ *ᵥ F.frameUnit sort
  unit_mul := R.compMulOf_unit_mul

/-- **Lemma 14.44 for the algebra of numberings of a family of label wires**, with its renumberings. -/
theorem completions_of_resolution (PY : RefPassage (Fin k) Y ℂ) (PV : RefPassage (Fin k) V ℂ)
    (PW : RefPassage (Fin k) W ℂ) (hPY : PassageProductLaw (resAlgebra R) PY)
    (hPV : PassageProductLaw (resAlgebra R) PV) (hUY : PY.PassUnit (resAlgebra R))
    (hUV : PV.PassUnit (resAlgebra R)) (uY : PY.cinv = PY.cᴴ) (uV : PV.cinv = PV.cᴴ)
    (f : Matrix V Y ℂ) (h : Matrix W V ℂ) :
    RightLin (resAlgebra R) PY PV (compl PY PV f) ∧
    completion (resAlgebra R) PY PV f = leftExtend (resAlgebra R) (compl PY PV f) ∧
    (∀ X : Matrix (Fin k × V) ((Fin k × Fin k) × Y) ℂ,
        (∀ x : Fin k → ℂ, X * edgeLeftAct (resAlgebra R) x =
          (leftMulR (resAlgebra R) x ⊗ₖ (1 : Matrix V V ℂ)) * X) →
        (∀ z : Fin k → ℂ, X * edgeRightAct (resAlgebra R) PY z = numberedRightAct (resAlgebra R) PV z * X) →
        X * edgeUnits (resAlgebra R) = unitCols (resAlgebra R) * f →
        X = leftExtend (resAlgebra R) (compl PY PV f)) ∧
    compl PY PW (h * f) = compl PV PW h * compl PY PV f ∧
    compl PV PY fᴴ = (compl PY PV f)ᴴ ∧
    (∀ (g : SlotPerm (F.slotCount sort)) (η : Fin k → ℂ),
        component (resAlgebra R) R.α PY PV f g * (leftMulR (resAlgebra R) η ⊗ₖ (1 : Matrix Y Y ℂ)) =
          (leftMulR (resAlgebra R) (R.α g *ᵥ η) ⊗ₖ (1 : Matrix V V ℂ)) *
            component (resAlgebra R) R.α PY PV f g) ∧
    ∑ g, component (resAlgebra R) R.α PY PV f g = compl PY PV f ∧
    (∀ g : SlotPerm (F.slotCount sort),
        (component (resAlgebra R) R.α PY PV f g)ᴴ = component (resAlgebra R) R.α PV PY fᴴ g⁻¹) := by
  have complete : ∑ g, (pi (resAlgebra R).mul R.α g)ᴴ * pi (resAlgebra R).mul R.α g = 1 := by
    simpa only [resAlgebra, ← compPi_eq R] using R.pi_complete
  exact completions_core (resAlgebra R) R.α (fun i a b c => R.compMulOf_assoc i a b c)
    (fun i a => R.compMulOf_mul_unit i a)
    (fun i j a b => by simpa only [conjTranspose_apply, resAlgebra] using R.compMulOf_frobenius i j a b)
    R.α_one R.α_mul R.α_unitary (fun g i a b => resolution_hom R g i a b) complete PY PV PW hPY hPV hUY hUV
    uY uV f h

end Resolution

end SymPlGH.Paper.StepsCompletions

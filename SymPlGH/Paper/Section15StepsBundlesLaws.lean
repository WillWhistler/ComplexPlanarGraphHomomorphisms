module

public import SymPlGH.Paper.Section15StepsBundlesObjectShore
public import SymPlGH.Paper.Section15StepsListFrobenius
public import SymPlGH.Paper.Section15StepsStringPassagesProofFrobOne

/-!
# Section 15.11, Lemma 15.56 (v): the two laws of the further lists used in the balancing

The balancing identity of the proof of Lemma 15.56, (v), uses two laws of the list algebra `ℛ` of the further lists
(product `m`), in coordinates:

* the Frobenius law `m^* m = (m ⊗ 1)(1 ⊗ m^*)` for lists of any length (`frameMul_frobeniusLaw_all`): for no number
  the algebra is `ℂ`, for one number it is the algebra of functions on the classes, from two numbers on it is the
  special dagger Frobenius list algebra;
* the product law for the passage `Φ_N` of `ℛ` through `N` read leftwards (`LeftProductLaw`): the inverse passage
  `Φ_N^*` respects the product, `Φ_N^* (1 ⊗ m) = (m ⊗ 1)(Φ_N^* Φ_N^*)`. It holds for the passage of the lists through a
  carrier (`leftProductLaw_framePassage`), is kept by compression to a subspace that the passage keeps
  (`leftProductLaw_compress`) and by successive passages (`leftProductLaw_successive`), and so holds for the passage
  of `ℛ` through `X ⊗ M`, for an object `X` of grade zero (`objPassage_leftProductLaw`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The Frobenius law for lists of any length -/

/-- **The Frobenius law of the list algebra for lists of any length** (Lemma 15.56, (v)):
`∑_b m(x′, (x, b)) conj m(y, (b, y′)) = ∑_c conj m(c, (x′, y′)) m(c, (x, y))`. -/
theorem frameMul_frobeniusLaw_all (F : CodeFamily Bool) :
    ∀ {P : ℕ} (t : Fin P → Bool) (x' y' x y : F.Tup t),
      ∑ b, F.frameMul t x' (x, b) * star (F.frameMul t y (b, y')) =
        ∑ c, star (F.frameMul t c (x', y')) * F.frameMul t c (x, y)
  | 0, t, x', y', x, y => by
    simp only [CodeFamily.frameMul_zero, star_one, mul_one]
  | 1, t, x', y', x, y => frobeniusLaw_one t x' y' x y
  | _ + 2, t, x', y', x, y => list_frobenius_apply F t x' y' x y

/-! ### The product law read leftwards -/

section Laws

variable {N R : Type} [Fintype N] [DecidableEq N] [Fintype R] [DecidableEq R]

/-- **The product law of a passage read leftwards**: `Φ^* (1 ⊗ m) = (m ⊗ 1)(Φ^* Φ^*)` for the passage
`Φ : N ⊗ ℛ → ℛ ⊗ N` of `ℛ` through `N`, in coordinates. -/
def LeftProductLaw (Φ : Matrix (N × R) (R × N) ℂ) (m : Matrix R (R × R) ℂ) : Prop :=
  ∀ (ra : R) (n n₂ : N) (y z : R), ∑ x, star (Φ (n₂, x) (ra, n)) * m x (y, z) =
    ∑ a, ∑ b, ∑ n₄, m ra (a, b) * star (Φ (n₂, y) (a, n₄)) * star (Φ (n₄, z) (b, n))

theorem leftProductLaw_lhs_apply (Φ : Matrix (N × R) (R × N) ℂ) (m : Matrix R (R × R) ℂ) (ra : R) (n n₂ : N)
    (y z : R) :
    (Φᴴ * ((1 : Matrix N N ℂ) ⊗ₖ m)) (ra, n) (n₂, (y, z)) = ∑ x, star (Φ (n₂, x) (ra, n)) * m x (y, z) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem leftProductLaw_rhs_apply (Φ : Matrix (N × R) (R × N) ℂ) (m : Matrix R (R × R) ℂ) (ra : R) (n n₂ : N)
    (y z : R) :
    ((m ⊗ₖ (1 : Matrix N N ℂ)) * successiveCarrierPassage Φᴴ Φᴴ) (ra, n) (n₂, (y, z)) =
      ∑ a, ∑ b, ∑ n₄, m ra (a, b) * star (Φ (n₂, y) (a, n₄)) * star (Φ (n₄, z) (b, n)) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    SymPlGH.CopyPartition.successiveCarrierPassage_apply, conjTranspose_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The product law read leftwards is the commutation of the product with the inverse passages. -/
theorem leftProductLaw_iff (Φ : Matrix (N × R) (R × N) ℂ) (m : Matrix R (R × R) ℂ) :
    LeftProductLaw Φ m ↔ CommutesPass (successiveCarrierPassage Φᴴ Φᴴ) Φᴴ m := by
  unfold CommutesPass
  constructor
  · intro h
    ext ⟨ra, n⟩ ⟨n₂, y, z⟩
    rw [leftProductLaw_lhs_apply, leftProductLaw_rhs_apply]
    exact h ra n n₂ y z
  · intro h ra n n₂ y z
    have e := congrFun (congrFun h (ra, n)) (n₂, (y, z))
    rwa [leftProductLaw_lhs_apply, leftProductLaw_rhs_apply] at e

/-- Six sums in the order `4 5 6 3 1 2`. -/
theorem sum_perm6_laws {A B C D E G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [Fintype G] (f : A → B → C → D → E → G → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ d, ∑ e, ∑ g, ∑ c, ∑ a, ∑ b, f a b c d e g := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g =
      ∑ p : A × B × C × D × E × G, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ d, ∑ e, ∑ g, ∑ c, ∑ a, ∑ b, f a b c d e g =
      ∑ p : D × E × G × C × A × B, f p.2.2.2.2.1 p.2.2.2.2.2 p.2.2.2.1 p.1 p.2.1 p.2.2.1 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, p.2.2.1, p.1, p.2.1)
      invFun := fun p => (p.2.2.2.2.1, p.2.2.2.2.2, p.2.2.2.1, p.1, p.2.1, p.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- **Successive passages keep the product law**: if `ℛ` passes `X` and `Y` by passages with the product law, the
passage through `X ⊗ Y` (first `Y`, then `X`) has it. -/
theorem leftProductLaw_successive {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (A : Matrix (X × R) (R × X) ℂ) (B : Matrix (Y × R) (R × Y) ℂ) (m : Matrix R (R × R) ℂ)
    (hA : LeftProductLaw A m) (hB : LeftProductLaw B m) : LeftProductLaw (successiveCarrierPassage A B) m := by
  intro ra n n₂ y z
  obtain ⟨x₁, y₁⟩ := n
  obtain ⟨x₂, y₂⟩ := n₂
  simp only [SymPlGH.CopyPartition.successiveCarrierPassage_apply, star_sum, star_mul', Fintype.sum_prod_type]
  calc ∑ x, (∑ h, star (A (x₂, h) (ra, x₁)) * star (B (y₂, x) (h, y₁))) * m x (y, z)
      = ∑ h, star (A (x₂, h) (ra, x₁)) * ∑ x, star (B (y₂, x) (h, y₁)) * m x (y, z) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ h, star (A (x₂, h) (ra, x₁)) *
          ∑ a, ∑ b, ∑ m₄, m h (a, b) * star (B (y₂, y) (a, m₄)) * star (B (m₄, z) (b, y₁)) := by
        exact Finset.sum_congr rfl fun h _ => by rw [hB]
    _ = ∑ a, ∑ b, ∑ m₄, (∑ h, star (A (x₂, h) (ra, x₁)) * m h (a, b)) *
          (star (B (y₂, y) (a, m₄)) * star (B (m₄, z) (b, y₁))) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, ∑ b, ∑ m₄, ∑ a', ∑ b', ∑ x₄, m ra (a', b') * star (A (x₂, a) (a', x₄)) *
          star (A (x₄, b) (b', x₁)) * (star (B (y₂, y) (a, m₄)) * star (B (m₄, z) (b, y₁))) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m₄ _ => ?_
        rw [hA]
        simp only [Finset.sum_mul]
    _ = ∑ a', ∑ b', ∑ x₄, ∑ m₄, ∑ a, ∑ b, m ra (a', b') * star (A (x₂, a) (a', x₄)) *
          star (A (x₄, b) (b', x₁)) * (star (B (y₂, y) (a, m₄)) * star (B (m₄, z) (b, y₁))) :=
        sum_perm6_laws _
    _ = _ := by
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun x₄ _ =>
          Finset.sum_congr rfl fun m₄ _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Compression keeps the product law**: if the inverse passage `ρ` of `ℛ` through `Y` respects the product and
commutes with the projection onto a subspace `ι`, so does its compression `(1 ⊗ ι^*) ρ (ι ⊗ 1)`. -/
theorem leftProductLaw_compress {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (ρ : Matrix (R × Y) (Y × R) ℂ) (m : Matrix R (R × R) ℂ) (I : Matrix Y Z ℂ) (hI : Iᴴ * I = 1)
    (hQ : ((1 : Matrix R R ℂ) ⊗ₖ (I * Iᴴ)) * ρ = ρ * ((I * Iᴴ) ⊗ₖ (1 : Matrix R R ℂ)))
    (h : LeftProductLaw ρᴴ m) :
    LeftProductLaw (((1 : Matrix R R ℂ) ⊗ₖ Iᴴ) * ρ * (I ⊗ₖ (1 : Matrix R R ℂ)))ᴴ m := by
  rw [leftProductLaw_iff, conjTranspose_conjTranspose] at h ⊢
  unfold CommutesPass at h ⊢
  have hk : ((1 : Matrix R R ℂ) ⊗ₖ (I * Iᴴ)) * (ρ * (I ⊗ₖ (1 : Matrix R R ℂ))) = ρ * (I ⊗ₖ (1 : Matrix R R ℂ)) := by
    rw [← Matrix.mul_assoc, hQ, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_assoc, hI, Matrix.mul_one,
      Matrix.one_mul]
  rw [← successive_compress ρ ρ I hk]
  have e1 : (I ⊗ₖ (1 : Matrix R R ℂ)) * ((1 : Matrix Z Z ℂ) ⊗ₖ m) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ m) * (I ⊗ₖ (1 : Matrix (R × R) (R × R) ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have e2 : ((1 : Matrix R R ℂ) ⊗ₖ Iᴴ) * (m ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (m ⊗ₖ (1 : Matrix Z Z ℂ)) * ((1 : Matrix (R × R) (R × R) ℂ) ⊗ₖ Iᴴ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  calc ((1 : Matrix R R ℂ) ⊗ₖ Iᴴ) * ρ * (I ⊗ₖ (1 : Matrix R R ℂ)) * ((1 : Matrix Z Z ℂ) ⊗ₖ m)
      = ((1 : Matrix R R ℂ) ⊗ₖ Iᴴ) * (ρ * ((1 : Matrix Y Y ℂ) ⊗ₖ m)) *
          (I ⊗ₖ (1 : Matrix (R × R) (R × R) ℂ)) := by
        rw [Matrix.mul_assoc, e1]; simp only [Matrix.mul_assoc]
    _ = (((1 : Matrix R R ℂ) ⊗ₖ Iᴴ) * (m ⊗ₖ (1 : Matrix Y Y ℂ))) * successiveCarrierPassage ρ ρ *
          (I ⊗ₖ (1 : Matrix (R × R) (R × R) ℂ)) := by
        rw [h]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [e2]; simp only [Matrix.mul_assoc]

end Laws

section Generic

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {K : ℕ} (w : Fin K → σ)
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The passage of the lists through a carrier has the product law** read leftwards. -/
theorem leftProductLaw_framePassage (P : F.Carrier Y) : LeftProductLaw (F.framePassage P w) (F.frameMul w) :=
  (leftProductLaw_iff _ _).2 (rhoPass_mul F w P)

end Generic

/-! ### The passage of the further lists through `X ⊗ M` -/

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  {N Pt : ℕ} {s : Fin N → Bool} (t : Fin Pt → Bool) {pc : (shoreFamily M).Tup s → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) s (shoreFineWires M d) pc (padded T)}
  {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) (CodeFamily.appendSort t s) (shoreFineWires M d)
    ((shoreFamily M).appendedConst t s pc) (padded T)}

/-- **The passage of the further lists through an object of grade zero has the product law** read leftwards. -/
theorem objRho_leftProductLaw (hpc : IsPlace M s pc)
    (hFP : ∀ (T : List Bool) (b : Bool), PassBeside (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)))
      (finePassOf (FP' T) b) (finePassOf (FP T) b) (listRhoPass (shoreFamily M) t (fineCarrier M d b)))
    (X : GradeZeroRange M d s pc FP) (hk' : (GradeZeroRange.longer M d t X FP').KeepsAll) :
    LeftProductLaw (objRhoOf M d X.word X.incl t)ᴴ ((shoreFamily M).frameMul t) :=
  leftProductLaw_compress _ _ X.incl X.iso (objRho_comm M d t hpc hFP X hk')
    (by rw [listRhoPass, conjTranspose_conjTranspose]
        exact leftProductLaw_framePassage (shoreFamily M) t (wordCarrier M d X.word))

/-- **The leftward product law for the passage of the further lists through `X ⊗ M`** (Lemma 15.56, (v)): for
`Φ_N = (objRho)^* · Φ_M`, the passage through an object `X` of grade zero after the passage through the wire `M` of
a carrier,
`∑_x conj Φ_N((n₂, x), (r, n)) m(x, (y, z)) = ∑_{a, b, n₄} m(r, (a, b)) conj Φ_N((n₂, y), (a, n₄)) conj Φ_N((n₄, z), (b, n))`. -/
theorem objPassage_leftProductLaw (hpc : IsPlace M s pc)
    (hFP : ∀ (T : List Bool) (b : Bool), PassBeside (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)))
      (finePassOf (FP' T) b) (finePassOf (FP T) b) (listRhoPass (shoreFamily M) t (fineCarrier M d b)))
    (X : GradeZeroRange M d s pc FP) (hk' : (GradeZeroRange.longer M d t X FP').KeepsAll)
    {Mm : Type} [Fintype Mm] [DecidableEq Mm] (PM : (shoreFamily M).Carrier Mm) :
    ∀ (ra : (shoreFamily M).Tup t) (n n₂ : X.Xo × Mm) (y z : (shoreFamily M).Tup t),
      ∑ x, star (successiveCarrierPassage (objRhoOf M d X.word X.incl t)ᴴ ((shoreFamily M).framePassage PM t)
          (n₂, x) (ra, n)) * (shoreFamily M).frameMul t x (y, z) =
        ∑ a, ∑ b, ∑ n₄, (shoreFamily M).frameMul t ra (a, b) *
          star (successiveCarrierPassage (objRhoOf M d X.word X.incl t)ᴴ ((shoreFamily M).framePassage PM t)
            (n₂, y) (a, n₄)) *
          star (successiveCarrierPassage (objRhoOf M d X.word X.incl t)ᴴ ((shoreFamily M).framePassage PM t)
            (n₄, z) (b, n)) :=
  leftProductLaw_successive _ _ _ (objRho_leftProductLaw M d t hpc hFP X hk')
    (leftProductLaw_framePassage (shoreFamily M) t PM)

end SymPlGH.Paper.Section15Steps

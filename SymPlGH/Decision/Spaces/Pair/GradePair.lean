module

public import SymPlGH.Decision.Spaces.Words.PairGram
public import SymPlGH.Decision.Spaces.Words.PairReduce
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Order.ConditionallyCompleteLattice.Group
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.WithTopology

/-!
# The pair data of one graded self-dual letter

See Lemma 43.6 and Section 43: the pair criterion in detector form over the **entire pointed regular
frame**. Here `P=F(A)` and `Z_P` is the range of
`1_K ⊗ P_zero` in `F(AA)`, using the free product comparisons; the aggregate `P_zero` projects onto
opposite grades (Section 17). Let `P` be resolved by orthogonal grade projections `p_a`, `a`
in a finite abelian group `Γ` of size `s`, with a product `m : P P → P` such that `√s m_{c,e}` is a
coisometry onto `P_{c+e}`. Let `Z` be a range of the projection `Π = ∑_a p_a p_{-a}` onto the pairs of
total grade zero, given by an isometry `ι : Z → P P` with `ι^* ι = Π`. Then

`J = √s (ι^* 1_P)(Π 1_P)(1_P m^*) : P P → Z P`

is an isometry (`gradePairIsometry_isIsometry`, from the Gram identity `pair_gram`), and with the
identity as reordering of `P P` and a unitary half-braiding `Z P → P Z` these are the data of the
pair criterion for the single letter `P` (`pairData_of_grades`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Spaces.Words

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)
variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {P Z : C}

/-- The isometry `J = √s (ι^* 1_P)(Π 1_P)(1_P m^*)` of the pair isometry into `Z P`. -/
def gradePairIsometry (p : Γ → (P ⟶ P)) (m : P ⊗ P ⟶ P) (ι : Z ⟶ P ⊗ P) : P ⊗ P ⟶ Z ⊗ P :=
  ((Real.sqrt (Fintype.card Γ) : ℝ) : ℂ) • (pairMap d p m ≫ d.adjoint ι ▷ P)

/-- **The pair isometry: `J` is an isometry into `Z P`.** -/
theorem gradePairIsometry_isIsometry (p : Γ → (P ⟶ P)) (m : P ⊗ P ⟶ P)
    (idem : ∀ a, p a ≫ p a = p a) (selfAdj : ∀ a, d.adjoint (p a) = p a)
    (orth : ∀ a b, a ≠ b → p a ≫ p b = 0) (total : ∑ a, p a = 𝟙 P)
    (coiso : ∀ c e, d.adjoint m ≫ (p c ⊗ₘ p e) ≫ m = ((Fintype.card Γ : ℂ)⁻¹) • p (c + e))
    (ι : Z ⟶ P ⊗ P) (iso : ι ≫ d.adjoint ι = 𝟙 Z) (range : d.adjoint ι ≫ ι = gradeZeroPairs p) :
    IsIsometry d (gradePairIsometry d p m ι) := by
  have hPi : gradeZeroPairs p ≫ gradeZeroPairs p = gradeZeroPairs p := by
    rw [← range, Category.assoc, ← Category.assoc ι, iso, Category.id_comp]
  have hJ : pairMap d p m ≫ gradeZeroPairs p ▷ P = pairMap d p m := by
    unfold pairMap
    rw [Category.assoc, Category.assoc, ← MonoidalCategory.comp_whiskerRight, hPi]
  have gram := pair_gram d p m idem selfAdj orth total coiso
  have hs : (0 : ℝ) ≤ (Fintype.card Γ : ℝ) := Nat.cast_nonneg _
  have hstar : (starRingEnd ℂ) ((Real.sqrt (Fintype.card Γ) : ℝ) : ℂ) =
      ((Real.sqrt (Fintype.card Γ) : ℝ) : ℂ) := Complex.conj_ofReal _
  have hsq : ((Real.sqrt (Fintype.card Γ) : ℝ) : ℂ) * ((Real.sqrt (Fintype.card Γ) : ℝ) : ℂ) =
      (Fintype.card Γ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs]; simp
  have hne : (Fintype.card Γ : ℂ) ≠ 0 := by
    have : 0 < Fintype.card Γ := Fintype.card_pos
    exact_mod_cast this.ne'
  unfold IsIsometry gradePairIsometry
  rw [LinearMap.map_smulₛₗ, hstar, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_adjoint, Linear.smul_comp,
    Linear.comp_smul, smul_smul, hsq]
  calc (Fintype.card Γ : ℂ) • ((pairMap d p m ≫ d.adjoint ι ▷ P) ≫ ι ▷ P ≫ d.adjoint (pairMap d p m))
      = (Fintype.card Γ : ℂ) • ((pairMap d p m ≫ gradeZeroPairs p ▷ P) ≫ d.adjoint (pairMap d p m)) := by
        rw [← range, MonoidalCategory.comp_whiskerRight]
        simp only [Category.assoc]
    _ = 𝟙 _ := by
        rw [hJ, gram, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- **The data of the pair criterion for one graded self-dual letter** (Lemma 43.6 with the pair isometry): the
pair isometry into the range of the grade-zero pairs, the identity as reordering, and a unitary
half-braiding of the range with the letter. -/
theorem pairData_of_grades (p : Γ → (P ⟶ P)) (m : P ⊗ P ⟶ P)
    (idem : ∀ a, p a ≫ p a = p a) (selfAdj : ∀ a, d.adjoint (p a) = p a)
    (orth : ∀ a b, a ≠ b → p a ≫ p b = 0) (total : ∑ a, p a = 𝟙 P)
    (coiso : ∀ c e, d.adjoint m ≫ (p c ⊗ₘ p e) ≫ m = ((Fintype.card Γ : ℂ)⁻¹) • p (c + e))
    (ι : Z ⟶ P ⊗ P) (iso : ι ≫ d.adjoint ι = 𝟙 Z) (range : d.adjoint ι ≫ ι = gradeZeroPairs p)
    (h : Z ⊗ P ⟶ P ⊗ Z) (hh : IsUnitary d h) :
    PairData (Ltr := Unit) d (fun _ => P) (fun _ => Z) where
  J _ := ⟨gradePairIsometry d p m ι,
    gradePairIsometry_isIsometry d p m idem selfAdj orth total coiso ι iso range⟩
  swap _ _ := ⟨𝟙 _, by
    constructor <;> rw [d.adjoint_id, Category.id_comp]⟩
  half _ _ := ⟨h, hh⟩

end SymPlGH.Decision.Spaces.Words

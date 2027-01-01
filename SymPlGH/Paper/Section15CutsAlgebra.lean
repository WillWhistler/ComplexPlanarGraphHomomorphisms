module

public import SymPlGH.Paper.Section15CutsFiniteTest
public import SymPlGH.Paper.Section15StepsComponents

/-!
# Section 15.12, clause (CU): the algebra `𝒞` of the cuts is a commutative algebra closed under adjoints

The list algebra `𝒩 = F.Tup sort` with the frame product is an algebra of numberings in the sense of
Section 13.7 whose support projection is the identity (`listNumAlg`), and its product is a dagger Frobenius
product (`listNumAlg_frobenius`). So `𝒩` has the involution `a ↦ a^*` with `L(a^*) = L(a)^*`, its centre is
closed under it, and the centre is spanned by the units of the simple summands.

* `actsAlike_add`, `actsAlike_smul`, `actsAlike_unit`, `actsAlike_frameProd`, `actsAlike_numStar`: the
  agreement of the two actions on a bimodule wire is kept by sums, multiples, the unit, products of central
  elements, and the involution.
* `printedCuts_algebra`: **the set `𝒞` is a commutative algebra closed under adjoints** (clause (CU)): it
  contains the unit and is closed under sums, multiples, products and the involution, and any two of its
  elements commute.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Paper.StepsNumberedAlgebra
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The list algebra as an algebra of numberings -/

section ListAlgebra

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {N : ℕ} (sort : Fin N → σ)

/-- **The list algebra as an algebra of numberings** (Section 13.7), with the identity as its support
projection. -/
def listNumAlg : NumAlg (F.Tup sort) where
  m := F.frameMul sort
  u := F.frameUnit sort
  O := 1
  O_idem := Matrix.mul_one 1
  O_adj := Matrix.conjTranspose_one
  assoc i a b c := F.frameMul_assoc sort i a b c
  unit_left k b := by
    simp only [CodeFamily.frameUnit, mul_one, Matrix.one_apply]
    exact F.frame_unit_mul sort k b
  unit_right k b := by
    simp only [CodeFamily.frameUnit, mul_one, Matrix.one_apply]
    exact F.frame_mul_unit sort k b
  out := Matrix.one_mul _
  left := by rw [Matrix.one_kronecker_one, Matrix.mul_one]
  right := by rw [Matrix.one_kronecker_one, Matrix.mul_one]

theorem listNumAlg_inNum (w : F.Tup sort → ℂ) : (listNumAlg F sort).InNum w := by
  change (1 : Matrix _ _ ℂ) *ᵥ w = w
  exact Matrix.one_mulVec w

theorem listNumAlg_mul (w w' : F.Tup sort → ℂ) : (listNumAlg F sort).mul w w' = F.frameProd sort w w' := rfl

theorem listNumAlg_numOne : numOne (listNumAlg F sort) = F.frameUnit sort := by
  change (1 : Matrix _ _ ℂ) *ᵥ F.frameUnit sort = F.frameUnit sort
  exact Matrix.one_mulVec _

/-- **The product of the list algebra is a dagger Frobenius product.** -/
theorem listNumAlg_frobenius : IsFrobenius (listNumAlg F sort) := by
  ext ⟨p, q⟩ ⟨r, s⟩
  change ((F.frameMul sort)ᴴ * F.frameMul sort) (p, q) (r, s) =
    (multiplyFirstPair (F.frameMul sort) * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ F.frameMul sort)ᴴ)
      (p, q) (r, s)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, multiplyFirstPair, submatrix_apply, id,
    kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, apply_ite star, star_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  exact (frameMul_frobenius F sort p q r s).symm

/-- A central element of the list algebra is a central element of the algebra of numberings. -/
theorem listCentral_iff (z : F.Tup sort → ℂ) :
    (∀ η, F.frameProd sort z η = F.frameProd sort η z) ↔ (listNumAlg F sort).IsCentralNum z :=
  ⟨fun h => ⟨listNumAlg_inNum F sort z, fun w _ => h w⟩, fun h η => h.2 η (listNumAlg_inNum F sort η)⟩

end ListAlgebra

/-! ### Agreement of the two actions under the operations of the algebra -/

section Agree

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool} {X : Type} [Fintype X] [DecidableEq X]
  (B : BimoduleWire (F.frameMul sort) (F.frameUnit sort) X)

theorem actsAlike_add {z z' : F.Tup sort → ℂ} (h : ActsAlike B z) (h' : ActsAlike B z') :
    ActsAlike B (z + z') := by
  unfold ActsAlike at *
  rw [B.l_add, B.r_add, h, h']

theorem actsAlike_smul (c : ℂ) {z : F.Tup sort → ℂ} (h : ActsAlike B z) : ActsAlike B (c • z) := by
  unfold ActsAlike at *
  rw [B.l_smul, B.r_smul, h]

theorem actsAlike_unit : ActsAlike B (F.frameUnit sort) := by
  unfold ActsAlike
  rw [B.l_unit, B.r_unit]

/-- **Agreement passes to products**: for central `z`, if the two actions of `z` and of `z'` agree, so do
those of `z z'`. -/
theorem actsAlike_frameProd {z z' : F.Tup sort → ℂ} (hz : ∀ η, F.frameProd sort z η = F.frameProd sort η z)
    (h : ActsAlike B z) (h' : ActsAlike B z') : ActsAlike B (F.frameProd sort z z') := by
  unfold ActsAlike at *
  have e1 : B.l (F.frameProd sort z z') = B.l z * B.l z' := B.l_mul z z'
  have e2 : B.r (F.frameProd sort z' z) = B.r z * B.r z' := B.r_mul z' z
  rw [e1, hz z', e2, h, h']

/-- **Agreement passes to the involution**: `l(z^*) = l(z)^* = r(z)^* = r(z^*)`. -/
theorem actsAlike_numStar {z : F.Tup sort → ℂ} (h : ActsAlike B z) :
    ActsAlike B (numStar (listNumAlg F sort) z) := by
  have hL := leftMulM_numStar (listNumAlg F sort) (listNumAlg_frobenius F sort) z
  unfold ActsAlike at *
  rw [← B.l_adj z _ hL, ← B.r_adj z _ hL, h]

end Agree

/-! ### The algebra `𝒞` -/

section Cuts

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin N → Bool)
  {ι : Type} (pcOf : ι → CodeFamily.Tup (shoreFamily M) sort → ℂ)
  (FP : ∀ (c : ι) (T : List Bool), FinePasses (shoreKindCharts M) sort (shoreFineWires M d) (pcOf c) (padded T))

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

theorem listCentral_iff_num (z : G → ℂ) :
    ListCentral M sort z ↔ (listNumAlg (shoreFamily M) sort).IsCentralNum z :=
  listCentral_iff (shoreFamily M) sort z

/-- **The set `𝒞` is a commutative algebra closed under adjoints** (clause (CU)): it contains the unit of `𝒩`;
it is closed under sums, multiples and products; it is closed under the involution `z ↦ z^*` of `𝒩`, whose
left multiplication is the adjoint of that of `z`; and any two of its elements commute. -/
theorem printedCuts_algebra :
    PrintedCuts M d sort pcOf FP (CodeFamily.frameUnit (shoreFamily M) sort) ∧
    (∀ z z' : G → ℂ, PrintedCuts M d sort pcOf FP z → PrintedCuts M d sort pcOf FP z' →
      PrintedCuts M d sort pcOf FP (z + z')) ∧
    (∀ (c : ℂ) (z : G → ℂ), PrintedCuts M d sort pcOf FP z → PrintedCuts M d sort pcOf FP (c • z)) ∧
    (∀ z z' : G → ℂ, PrintedCuts M d sort pcOf FP z → PrintedCuts M d sort pcOf FP z' →
      PrintedCuts M d sort pcOf FP (CodeFamily.frameProd (shoreFamily M) sort z z')) ∧
    (∀ z : G → ℂ, PrintedCuts M d sort pcOf FP z →
      PrintedCuts M d sort pcOf FP (numStar (listNumAlg (shoreFamily M) sort) z) ∧
        leftMulM (CodeFamily.frameMul (shoreFamily M) sort) (numStar (listNumAlg (shoreFamily M) sort) z) =
          (leftMulM (CodeFamily.frameMul (shoreFamily M) sort) z)ᴴ) ∧
    (∀ z z' : G → ℂ, PrintedCuts M d sort pcOf FP z → PrintedCuts M d sort pcOf FP z' →
      CodeFamily.frameProd (shoreFamily M) sort z z' = CodeFamily.frameProd (shoreFamily M) sort z' z) := by
  set A := listNumAlg (shoreFamily M) sort
  refine ⟨⟨?_, fun c X Y => actsAlike_unit _⟩, fun z z' h h' => ⟨?_, fun c X Y => actsAlike_add _ (h.2 c X Y)
    (h'.2 c X Y)⟩, fun a z h => ⟨?_, fun c X Y => actsAlike_smul _ a (h.2 c X Y)⟩,
    fun z z' h h' => ⟨?_, fun c X Y => actsAlike_frameProd _ h.1 (h.2 c X Y) (h'.2 c X Y)⟩,
    fun z h => ⟨⟨?_, fun c X Y => actsAlike_numStar _ (h.2 c X Y)⟩,
      (leftMulM_numStar A (listNumAlg_frobenius _ sort) z).symm⟩, fun z z' h _ => h.1 z'⟩
  · rw [listCentral_iff_num, ← listNumAlg_numOne]
    exact central_numOne A
  · rw [listCentral_iff_num]
    exact central_add A ((listCentral_iff_num M sort z).1 h.1) ((listCentral_iff_num M sort z').1 h'.1)
  · rw [listCentral_iff_num]
    exact central_smul A a ((listCentral_iff_num M sort z).1 h.1)
  · have e1 := (listCentral_iff_num M sort z).1 h.1
    have e2 := (listCentral_iff_num M sort z').1 h'.1
    rw [listCentral_iff_num, ← listNumAlg_mul]
    exact central_mul A e1 e2
  · have e1 := (listCentral_iff_num M sort z).1 h.1
    rw [listCentral_iff_num]
    exact central_numStar A (listNumAlg_frobenius _ sort) e1

end Cuts

end SymPlGH.Paper.Section15Steps

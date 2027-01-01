module

public import SymPlGH.Core.Checkerboard.CheckerboardHostFringeInterchange
public import SymPlGH.Core.OrderedCablePassage
public import SymPlGH.Core.StaticHostActionMatrices
public import SymPlGH.Problem.Native.NativeHostCornerMoves
public import SymPlGH.Problem.Native.NativeMarkedSourcePacket

/-!
# The source-one matrix product and the two physical COPY laws

In the ordered row-column chart, multiplying two host factors first
crosses the two middle legs, then applies the coordinate product
on each own shore. The source cube and these two COPY squares give
naturality for the literal ordinary matrix product.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

def middleIndex : ((I × I) × (I × I)) ≃ I × ((I × I) × I) :=
  ⟨fun p => (p.1.1,((p.1.2,p.2.1),p.2.2)),
    fun p => ((p.1,p.2.1.1),(p.2.1.2,p.2.2)),fun _ => rfl,fun _ => rfl⟩

local notation "CopyProduct" => (coordinateCopy (C := I))ᴴ
local notation "ProductMatrix" => (staticHostCompositionMatrix (D := I) (K := ℂ))

/-- Coordinate description of the actual ordered product in the
row-column chart. -/
def sourceOneChartProduct (H : Matrix I I ℂ) : Matrix (I × I) ((I × I) × (I × I)) ℂ :=
  (CopyProduct ⊗ₖ CopyProduct) *
    (((1 : Matrix I I ℂ) ⊗ₖ (checkerboardSourceCrossing H ⊗ₖ (1 : Matrix I I ℂ))).submatrix
      middleIndex middleIndex)

omit [Fintype X] [DecidableEq X] in
private theorem sourceOneChartProduct_apply (H : Matrix I I ℂ) (a d x y z w : I) :
    sourceOneChartProduct H (a,d) ((x,y),(z,w)) =
      if a = x ∧ d = w then checkerboardSourceCrossing H (a,d) (y,z) else 0 := by
  rw [sourceOneChartProduct,Matrix.mul_apply]
  rw [Finset.sum_eq_single ((a,a),(d,d))]
  · simp only [Matrix.kronecker_apply,Matrix.conjTranspose_apply,coordinateCopy,ite_true,star_one,
      Matrix.submatrix_apply,middleIndex,Equiv.coe_fn_mk,Matrix.one_apply,one_mul]
    by_cases row : a = x <;> by_cases col : d = w <;> simp [row,col]
  · rintro ⟨p,q⟩ _ different
    simp only [Matrix.kronecker_apply,Matrix.conjTranspose_apply,coordinateCopy]
    by_cases first : p = (a,a)
    · have second : q ≠ (d,d) := fun eq => different (Prod.ext first eq)
      simp [first,second]
    · simp [first]
  · simp

omit [Fintype X] [DecidableEq X] in
/-- The original reverse chart is the row-column chart after
the same source crossing. -/
theorem source_one_host_reverse_chart {H : Matrix I I ℂ} (hadamard : H.IsHadamard) [Nonempty I] :
    checkerboardHostRL H = checkerboardHostLR H * checkerboardSourceCrossing H := by
  have live : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [checkerboardHostLR_eq_mul_sourceAdjoint hadamard live,Matrix.mul_assoc,
    (checkerboardSourceCrossing_unitary hadamard).1,Matrix.mul_one]

omit [Fintype X] [DecidableEq X] in
private theorem hostLR_mul_basis {H : Matrix I I ℂ} (hadamard : H.IsHadamard)
    [Nonempty I] (x y z w : I) :
    (checkerboardRowProjection x * checkerboardColumnProjection H y) *
      (checkerboardRowProjection z * checkerboardColumnProjection H w) =
      checkerboardSourceCrossing H (x,w) (y,z) •
        (checkerboardRowProjection x * checkerboardColumnProjection H w) := by
  let P : I → Matrix I I ℂ := checkerboardRowProjection (K := ℂ)
  let Q := checkerboardColumnProjection H
  let S := checkerboardSourceCrossing H
  have live : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have middle : Q y * P z = ∑ c : I × I, S c (y,z) • (P c.1 * Q c.2) := by
    ext a b
    have cell := congrArg (fun M : Matrix (I × I) (I × I) ℂ => M (a,b) (y,z))
      (source_one_host_reverse_chart hadamard)
    exact cell.trans (by
      simp only [Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  change (P x * Q y) * (P z * Q w) = _
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (Q y) (P z),middle,Matrix.sum_mul,Matrix.mul_sum]
  have term (p : I × I) : P x * ((S p (y,z) • (P p.1 * Q p.2)) * Q w) =
      if p = (x,w) then S p (y,z) • (P x * Q w) else 0 := by
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc (P p.1),← Matrix.mul_assoc (P x)]
    rcases p with ⟨a,b⟩
    by_cases here : a = x
    · subst a
      by_cases there : b = w
      · subst b
        simp [P,Q,rowProjection_product,columnProjection_product hadamard live]
      · simp [P,Q,rowProjection_product,columnProjection_product hadamard live,there]
    · simp [P,Q,rowProjection_product,columnProjection_product hadamard live,here,Ne.symm here]
  simp only [term,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

omit [Fintype X] [DecidableEq X] in
/-- Ordinary multiplication has this exact chart matrix at
both inputs, with the original middle crossing. -/
theorem sourceOneChartProduct_exact {H : Matrix I I ℂ} [Nonempty I] (hadamard : H.IsHadamard) :
    ProductMatrix * (checkerboardHostLR H ⊗ₖ checkerboardHostLR H) =
      checkerboardHostLR H * sourceOneChartProduct H := by
  ext ⟨a,b⟩ ⟨⟨x,y⟩,z,w⟩
  let T := checkerboardHostLR H
  have entries : (ProductMatrix * (T ⊗ₖ T)) (a,b) ((x,y),(z,w)) =
      (((checkerboardRowProjection x * checkerboardColumnProjection H y) *
        (checkerboardRowProjection z * checkerboardColumnProjection H w)) : Matrix I I ℂ) a b := by
    simp [Matrix.mul_apply,Fintype.sum_prod_type,staticHostCompositionMatrix,
      ite_and,ite_mul,T,checkerboardHostLR]
  rw [entries]
  have read := congrArg (fun M : Matrix I I ℂ => M a b) (hostLR_mul_basis hadamard x y z w)
  rw [read]
  symm
  simp [Matrix.mul_apply,Fintype.sum_prod_type,sourceOneChartProduct_apply,
    ite_and,checkerboardHostLR,Matrix.smul_apply,smul_eq_mul,mul_comm]

omit [Fintype I] [DecidableEq I] [DecidableEq X] in
private theorem four_cable_reindex (A B C D : Matrix (X × I) (I × X) ℂ) :
    reindexMatrixPassage middleIndex (successiveCablePassage A
      (successiveCablePassage (successiveCablePassage B C) D)) =
      successiveCablePassage (successiveCablePassage A B) (successiveCablePassage C D) := by
  ext ⟨u,⟨a,b⟩,c,d⟩ ⟨⟨⟨a',b'⟩,c',d'⟩,v⟩
  change (passageBlock A a a' * ((passageBlock B b b' * passageBlock C c c') * passageBlock D d d')) u v =
    ((passageBlock A a a' * passageBlock B b b') * (passageBlock C c c' * passageBlock D d d')) u v
  simp only [Matrix.mul_assoc]

/-- The source cube and the two coordinate products establish
the chart square on the same old carrier. -/
theorem sourceOneChartProduct_natural (H : Matrix I I ℂ)
    (L R : Matrix (X × I) (I × X) ℂ)
    (cube : NativeSourceCube (checkerboardSourceCrossing H) (checkerboardSourceCrossing H) L R)
    (left : MatrixPassNatural (successiveCablePassage L L) L CopyProduct)
    (right : MatrixPassNatural (successiveCablePassage R R) R CopyProduct) :
    MatrixPassNatural (successiveCablePassage (successiveCablePassage L R) (successiveCablePassage L R))
      (successiveCablePassage L R) (sourceOneChartProduct H) := by
  have exchange : MatrixPassNatural (successiveCablePassage R L) (successiveCablePassage L R)
      (checkerboardSourceCrossing H) := cube
  have openMiddle := ((MatrixPassNatural.one L).kronecker
    (exchange.kronecker (MatrixPassNatural.one R))).reindex middleIndex middleIndex
  rw [four_cable_reindex,four_cable_reindex] at openMiddle
  exact (left.kronecker right).mul openMiddle

private theorem MatrixPassNatural_cancelRightChart
    {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {F : Matrix (X × A) (A × X) ℂ} {G : Matrix (X × A) (A × X) ℂ}
    {H : Matrix (X × B) (B × X) ℂ} {N inv : Matrix A A ℂ} {T : Matrix B A ℂ}
    (chart : MatrixPassNatural F G N) (wrapped : MatrixPassNatural F H (T*N))
    (oneSide : N*inv=1) : MatrixPassNatural G H T := by
  unfold MatrixPassNatural at chart wrapped ⊢
  have reindex : (T * N) ⊗ₖ (1 : Matrix X X ℂ) =
      (T ⊗ₖ (1 : Matrix X X ℂ)) * (N ⊗ₖ (1 : Matrix X X ℂ)) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.mul_one]
  have moved : (H * (T ⊗ₖ (1 : Matrix X X ℂ))) * (N ⊗ₖ (1 : Matrix X X ℂ)) =
      (((1 : Matrix X X ℂ) ⊗ₖ T) * G) * (N ⊗ₖ (1 : Matrix X X ℂ)) := by
    calc
      _ = H * ((T*N) ⊗ₖ (1 : Matrix X X ℂ)) := by rw [reindex,Matrix.mul_assoc]
      _ = ((1 : Matrix X X ℂ) ⊗ₖ (T*N)) * F := wrapped
      _ = _ := by
        rw [Matrix.mul_assoc,chart,← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  have cancel : (N ⊗ₖ (1 : Matrix X X ℂ)) * (inv ⊗ₖ (1 : Matrix X X ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul,oneSide,Matrix.mul_one,Matrix.one_kronecker_one]
  have done := congrArg (fun m => m * (inv ⊗ₖ (1 : Matrix X X ℂ))) moved
  simpa only [Matrix.mul_assoc (_ * _),cancel,Matrix.mul_one] using done

/-- Transport the product square to the same actual source-one
host passage and ordinary matrix coordinates. -/
theorem sourceOneHostProduct_natural {H : Matrix I I ℂ} [Nonempty I] (hadamard : H.IsHadamard)
    (L R : Matrix (X × I) (I × X) ℂ)
    (cube : NativeSourceCube (checkerboardSourceCrossing H) (checkerboardSourceCrossing H) L R)
    (left : MatrixPassNatural (successiveCablePassage L L) L CopyProduct)
    (right : MatrixPassNatural (successiveCablePassage R R) R CopyProduct)
    (Γ : Matrix (X × (I × I)) ((I × I) × X) ℂ)
    (host : MatrixPassNatural (successiveCablePassage L R) Γ (checkerboardHostLR H))
    (inv : Matrix (I × I) (I × I) ℂ) (rightInverse : checkerboardHostLR H * inv = 1) :
    MatrixPassNatural (successiveCablePassage Γ Γ) Γ ProductMatrix := by
  have wrapped := host.mul (sourceOneChartProduct_natural H L R cube left right)
  rw [← sourceOneChartProduct_exact hadamard] at wrapped
  exact MatrixPassNatural_cancelRightChart (host.kronecker host) wrapped (by
    rw [← Matrix.mul_kronecker_mul,rightInverse,Matrix.one_kronecker_one])

end SymPlGH.TwoSorted

module

public import SymPlGH.Core.Checkerboard.CheckerboardEncoderMate
public import SymPlGH.Core.CarrierPassageTensorBlocks

/-!
# Wrapping an encoder by a carrier and its genuine mate

The two outer coordinates of each column are the coordinates
of one block of the carrier passage. Passing through the
wrapper multiplies that block on the two sides. The middle
coordinate sees the complete encoder on the intermediate colour.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical Kronecker

variable {C X Y : Type*} [Fintype C] [DecidableEq C] [Fintype X] [Fintype Y]

/-- The carrier cup and its passage enclose the original encoder. -/
def checkerboardConjugatedEncoder (pass : Matrix (X × C) (C × X) ℂ) (E : Matrix Y C ℂ) :
    Matrix (X × (Y × X)) C ℂ :=
  Matrix.of fun (i,j,k) y => ∑ z, passageBlock pass z y i k * E j z

/-- Read the carrier, the original packet and the genuine mate in order. -/
def checkerboardConjugatedPassage (pass : Matrix (X × C) (C × X) ℂ)
    (middle : Matrix (Y × C) (C × Y) ℂ) :
    Matrix ((X × (Y × X)) × C) (C × (X × (Y × X))) ℂ :=
  successiveCarrierPassage pass (successiveCarrierPassage middle (checkerboardMatePassage pass))

private def wrappedColumn (B : Matrix X X ℂ) (v : Y → ℂ) : X × (Y × X) → ℂ :=
  fun (i,j,k) => B i k * v j

private theorem wrappedColumn_move (A B D : Matrix X X ℂ) (M : Matrix Y Y ℂ) (v : Y → ℂ)
    (i : X) (j : Y) (k : X) :
    ((A ⊗ₖ (M ⊗ₖ Dᵀ)) *ᵥ wrappedColumn B v) (i,j,k) =
      (A * B * D) i k * (M *ᵥ v) j := by
  let term (a b : X) (c : Y) := A i a * B a b * D b k * (M j c * v c)
  calc
    _ = ∑ a, ∑ c, ∑ b, term a b c := by
      simp only [Matrix.mulVec_apply,dotProduct,Matrix.row,Fintype.sum_prod_type,Matrix.kronecker_apply,
        Matrix.transpose_apply,wrappedColumn,term]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ b, ∑ a, ∑ c, term a b c := by
      calc
        _ = ∑ a, ∑ b, ∑ c, term a b c :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    _ = _ := by
      simp only [Matrix.mul_apply,Matrix.mulVec_apply,dotProduct,Matrix.row]
      rw [Finset.sum_mul]
      simp only [Finset.sum_mul,Finset.mul_sum,term]
      exact Finset.sum_congr rfl (fun b _ => Finset.sum_comm)

omit [DecidableEq C] [Fintype X] [Fintype Y] in
private theorem checkerboardConjugatedEncoder_col (P : Matrix (X × C) (C × X) ℂ)
    (E : Matrix Y C ℂ) (y : C) :
    (checkerboardConjugatedEncoder P E).col y = ∑ z, wrappedColumn (passageBlock P z y) (E.col z) := by
  funext ⟨i,j,k⟩
  simp only [checkerboardConjugatedEncoder,Matrix.col_apply,Matrix.of_apply,Finset.sum_apply,wrappedColumn]

omit [Fintype C] [DecidableEq C] [Fintype X] in
private theorem mateBlock_transpose (P : Matrix (X × C) (C × X) ℂ) (a b : C) :
    passageBlock (checkerboardMatePassage P) a b = (passageBlock P b a)ᵀ := rfl

omit [DecidableEq C] [Fintype X] in
private theorem kronecker_sum_right {T : Type*} (A : Matrix X X ℂ) (f : C → Matrix T T ℂ) :
    A ⊗ₖ (∑ c, f c) = ∑ c, A ⊗ₖ f c := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [Matrix.kronecker_apply,Matrix.sum_apply,Finset.mul_sum]

omit [DecidableEq C] in
/-- The outer two factors act on the two indices of the old passage block. -/
theorem checkerboardConjugatedEncoder_passage
    (P : Matrix (X × C) (C × X) ℂ) (Q : Matrix (Y × C) (C × Y) ℂ)
    (R : Matrix (X × C) (C × X) ℂ) (E : Matrix Y C ℂ) (a x y : C) (i : X) (j : Y) (k : X) :
    (passageBlock (checkerboardConjugatedPassage P Q) a x *ᵥ
      (checkerboardConjugatedEncoder R E).col y) (i,j,k) =
      ∑ b, ∑ c, ∑ z,
        (passageBlock P b x * passageBlock R z y * passageBlock P c a) i k *
          (passageBlock Q c b *ᵥ E.col z) j := by
  simp only [checkerboardConjugatedPassage,passageBlock_successiveCarrierPassage,
    kronecker_sum_right,Matrix.sum_mulVec,Finset.sum_apply,checkerboardConjugatedEncoder_col,Matrix.mulVec_sum,
    mateBlock_transpose,wrappedColumn_move]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

/-- Column orthogonality in the enclosing carrier, followed by
the matching of the middle encoder and row orthogonality on the
mate, gives the own strand's matching. -/
theorem checkerboardConjugatedEncoder_ownMatching [DecidableEq X]
    (P : Matrix (X × C) (C × X) ℂ) (Q : Matrix (Y × C) (C × Y) ℂ)
    (E : Matrix Y C ℂ) (blocks : CheckerboardBlockProjections P)
    (matched : ∀ a y, passageBlock Q a y *ᵥ E.col y = if a = y then E.col y else 0)
    (a y : C) :
    passageBlock (checkerboardConjugatedPassage P Q) a y *ᵥ (checkerboardConjugatedEncoder P E).col y =
      if a = y then (checkerboardConjugatedEncoder P E).col y else 0 := by
  funext ⟨i,j,k⟩
  rw [checkerboardConjugatedEncoder_passage]
  have column (b c : C) :
      (∑ z, (passageBlock P b y * passageBlock P z y * passageBlock P c a) i k *
        (passageBlock Q c b *ᵥ E.col z) j) =
        (passageBlock P b y * passageBlock P c a) i k * (passageBlock Q c b *ᵥ E.col b) j := by
    rw [Finset.sum_eq_single b]
    · rw [blocks.columnProduct,ite_eq_left rfl]
    · intro z _ off
      rw [blocks.columnProduct,ite_eq_right (Ne.symm off),Matrix.zero_mul,Matrix.zero_apply,zero_mul]
    · simp
  calc
    _ = ∑ b, ∑ c, (passageBlock P b y * passageBlock P c a) i k *
        (passageBlock Q c b *ᵥ E.col b) j := by
      simp only [column]
    _ = ∑ b, (passageBlock P b y * passageBlock P b a) i k * E j b := by
      apply Finset.sum_congr rfl
      intro b _
      simp only [matched,ite_apply,Matrix.col_apply,Pi.zero_apply,mul_ite,mul_zero,
        Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    _ = _ := by
      by_cases eq : a = y
      · subst a
        simp only [blocks.rowProduct,ite_true,checkerboardConjugatedEncoder,Matrix.col_apply,Matrix.of_apply]
      · simp only [blocks.rowProduct,ite_eq_right (Ne.symm eq),ite_eq_right eq,Matrix.zero_apply,
          zero_mul,Finset.sum_const_zero,Pi.zero_apply]

end SymPlGH.CopyPartition

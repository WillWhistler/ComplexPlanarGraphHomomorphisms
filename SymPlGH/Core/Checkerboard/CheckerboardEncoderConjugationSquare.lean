module

public import SymPlGH.Core.Checkerboard.CheckerboardEncoderSourceConjugation

/-!
# The opposite square for a wrapped checkerboard encoder

Use the source cube on the two blocks encountered before the
middle encoder. Its opposite square identifies the label on
the mate. The outer passage projections then resolve the
identity in that column.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical Kronecker

variable {C X Y : Type*} [Fintype C] [DecidableEq C] [Fintype X] [Fintype Y]

private theorem encoderSquare_entry (S : Matrix (C × C) (C × C) ℂ)
    (Q : Matrix (Y × C) (C × Y) ℂ) (E : Matrix Y C ℂ) (j : Y) (a y x : C) :
    (Q * ((1 : Matrix C C ℂ) ⊗ₖ E) * S) (j,a) (y,x) =
      ∑ p : C × C, S p (y,x) * (passageBlock Q a p.1 *ᵥ E.col p.2) j := by
  have intermediate (b z : C) :
      (Q * ((1 : Matrix C C ℂ) ⊗ₖ E)) (j,a) (b,z) =
        (passageBlock Q a b *ᵥ E.col z) j := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single b]
    · simp only [Matrix.kronecker_apply,Matrix.one_apply_eq,one_mul,Matrix.mulVec_apply,
        dotProduct,Matrix.row,Matrix.col_apply,passageBlock]
    · intro c _ other
      simp [other]
    · simp
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun p _ => by rw [intermediate,mul_comm]

omit [DecidableEq C] in
/-- The source cube holds exactly when its two contractions
agree at each pair of input and output colour labels. -/
theorem checkerboardSourceCube_iff_blocks [DecidableEq X]
    (L R : Matrix (X × C) (C × X) ℂ)
    (S T : Matrix (C × C) (C × C) ℂ) :
    successiveCablePassage L R * (S ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ T) * successiveCablePassage R L ↔
    ∀ b z y x : C, (∑ p : C×C, S p (y,x) • (passageBlock L b p.1 * passageBlock R z p.2)) =
      ∑ p : C×C, T (b,z) p • (passageBlock R p.1 y * passageBlock L p.2 x) := by
  have before (i k : X) (b z y x : C) :
      (successiveCablePassage L R * (S ⊗ₖ (1 : Matrix X X ℂ))) (i,(b,z)) ((y,x),k) =
        (∑ p : C×C, S p (y,x) • (passageBlock L b p.1 * passageBlock R z p.2)) i k := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    change (∑ p : C × C, ∑ u : X, (passageBlock L b p.1 * passageBlock R z p.2) i u *
      (S p (y,x) * (1 : Matrix X X ℂ) u k)) = _
    simp only [Matrix.one_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  have after (i k : X) (b z y x : C) :
      (((1 : Matrix X X ℂ) ⊗ₖ T) * successiveCablePassage R L) (i,(b,z)) ((y,x),k) =
        (∑ p : C×C, T (b,z) p • (passageBlock R p.1 y * passageBlock L p.2 x)) i k := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
    change (∑ p : C × C, ∑ u : X, ((1 : Matrix X X ℂ) i u * T (b,z) p) *
      (passageBlock R p.1 y * passageBlock L p.2 x) u k) = _
    simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  constructor
  · intro cube b z y x
    ext i k
    rw [← before, ← after, cube]
  · intro blocks
    ext ⟨i,b,z⟩ ⟨⟨y,x⟩,k⟩
    rw [before, after, blocks]

/-- Conjugating a complete encoder by the packet of a source
cube transports it from the cube's target source to its input source. -/
theorem CheckerboardCompleteEncoder.conjugated [DecidableEq X]
    {H₀ H₁ : Matrix C C ℂ} (L R : Matrix (X × C) (C × X) ℂ)
    (rBlocks : CheckerboardBlockProjections R) (lBlocks : CheckerboardBlockProjections L)
    (cube : successiveCablePassage L R * (checkerboardSourceCrossing H₀ ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ checkerboardSourceCrossing H₁) * successiveCablePassage R L)
    {own opposite : Matrix (Y × C) (C × Y) ℂ} {E : Matrix Y C ℂ}
    (complete : CheckerboardCompleteEncoder H₁ own opposite E) :
    CheckerboardCompleteEncoder H₀ (checkerboardConjugatedPassage R own)
      (checkerboardConjugatedPassage L opposite) (checkerboardConjugatedEncoder R E) := by
  constructor
  · exact checkerboardConjugatedEncoder_ownMatching R own E rBlocks complete.own_matching
  · ext ⟨⟨i,j,k⟩,a⟩ ⟨y,x⟩
    let S := checkerboardSourceCrossing H₀
    let T := checkerboardSourceCrossing H₁
    let out (p : C × C × C) (A : Matrix X X ℂ) :=
      (A * passageBlock L p.2.1 a) i k * (passageBlock opposite p.2.1 p.1 *ᵥ E.col p.2.2) j
    let before (p : C × C × C) (s : C×C) :=
      passageBlock L p.1 s.1 * passageBlock R p.2.2 s.2
    let after (s : C×C) := passageBlock R s.1 y * passageBlock L s.2 x
    have linear (p : C × C × C) (c : (C×C) → ℂ) (A : (C×C) → Matrix X X ℂ) :
        out p (∑ s, c s • A s) = ∑ s, c s * out p (A s) := by
      simp only [out,Matrix.smul_mul,Matrix.sum_apply,Matrix.smul_apply,
        smul_eq_mul,Finset.sum_mul,mul_assoc]
    have fold (s : C×C) :
        (∑ p : C × C × C, T (p.1,p.2.2) s * out p (after s)) =
          ∑ v, (after s * passageBlock L v a) i k *
            (opposite * ((1 : Matrix C C ℂ) ⊗ₖ E) * T) (j,v) s := by
      rcases s with ⟨b,z⟩
      simp only [Fintype.sum_prod_type,out,encoderSquare_entry,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    have collapse (s : C×C) :
        (∑ v, (after s * passageBlock L v a) i k * (E ⊗ₖ (1 : Matrix C C ℂ)) (j,v) s) =
          (after s * passageBlock L s.2 a) i k * E j s.1 := by
      rcases s with ⟨b,z⟩
      simp only [Matrix.kronecker_apply,Matrix.one_apply,mul_ite,mul_one,mul_zero,
        Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    calc
      _ = ∑ s : C×C, ∑ p : C × C × C, S s (y,x) * out p (before p s) := by
        rw [encoderSquare_entry]
        simp only [checkerboardConjugatedEncoder_passage,Finset.mul_sum,out,before,Fintype.sum_prod_type,S]
      _ = ∑ p : C × C × C, out p (∑ s : C×C, S s (y,x) • before p s) := by
        simp only [linear]
        exact Finset.sum_comm
      _ = ∑ p : C × C × C, out p (∑ s : C×C, T (p.1,p.2.2) s • after s) := by
        exact Finset.sum_congr rfl fun p _ =>
          congrArg (out p) ((checkerboardSourceCube_iff_blocks L R S T).mp cube p.1 p.2.2 y x)
      _ = ∑ s : C×C, ∑ p : C × C × C, T (p.1,p.2.2) s * out p (after s) := by
        simp only [linear]
        exact Finset.sum_comm
      _ = ∑ s : C×C, (after s * passageBlock L s.2 a) i k * E j s.1 := by
        apply Finset.sum_congr rfl
        intro s _
        rw [fold]
        change (∑ v, (after s * passageBlock L v a) i k *
          (opposite * ((1 : Matrix C C ℂ) ⊗ₖ E) * checkerboardSourceCrossing H₁) (j,v) s) = _
        rw [complete.oppositeSquare,collapse]
      _ = _ := by
        by_cases same : x = a
        · subst a
          have resolve (b : C) : (∑ z, (passageBlock R b y * passageBlock L z x) i k) =
              passageBlock R b y i k := by
            rw [← Matrix.sum_apply,← Matrix.mul_sum,lBlocks.columnSum,Matrix.mul_one]
          have idem (z : C) : passageBlock L z x * passageBlock L z x = passageBlock L z x :=
            (lBlocks.rowProduct z x x).trans (ite_eq_left rfl)
          simp only [after,Matrix.mul_assoc,idem,Fintype.sum_prod_type,
            ← Finset.sum_mul,resolve,Matrix.kronecker_apply,Matrix.one_apply_eq,
            checkerboardConjugatedEncoder,Matrix.of_apply,mul_one]
        · simp only [after,Matrix.mul_assoc,lBlocks.rowProduct,ite_eq_right same,
            Matrix.zero_apply,zero_mul,Finset.sum_const_zero,Matrix.kronecker_apply,Matrix.one_apply,
            ite_eq_right (Ne.symm same),mul_zero]

end SymPlGH.CopyPartition

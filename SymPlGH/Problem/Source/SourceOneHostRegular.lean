module

public import SymPlGH.Problem.Source.SourceOneHostProductSquare
public import SymPlGH.Problem.Native.NativeArchivedBlackBigon

/-!
# Read the unit and the two regular inputs in the original host chart

The unnormalized row-column chart has inverse equal to its adjoint
times the colour count. Its uniform input is the literal matrix
unit. The two coordinate inclusions are the actual row and column
projectors and use the corresponding original shore passage.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

local notation "q" => (Fintype.card I : ℂ)
local notation "UnitColumn" => (Matrix.of (fun (_ : I × I) (_ : Unit) => (1 : ℂ)))

omit [Fintype X] [DecidableEq X] in
private theorem hostLR_entry (H : Matrix I I ℂ) (a b x y : I) :
    checkerboardHostLR H (a,b) (x,y) =
      if a = x then q⁻¹ * (H a y * star (H b y)) else 0 := by
  change ((checkerboardRowProjection x * checkerboardColumnProjection H y) : Matrix I I ℂ) a b = _
  by_cases here : a = x
  · subst x
    simp [Matrix.mul_apply,checkerboardRowProjection_apply,checkerboardColumnProjection_apply,ite_mul]
  · simp [Matrix.mul_apply,checkerboardRowProjection_apply,here]

omit [Fintype X] [DecidableEq X] in
private theorem source_one_host_row_inner {H : Matrix I I ℂ} (hadamard : H.IsHadamard) (a b : I) :
    (∑ y, H a y * star (H b y)) = q * (1 : Matrix I I ℂ) a b := by
  classical
  have cell := congrArg (fun M : Matrix I I ℂ => M a b) hadamard.mul_conjTranspose
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul] using cell

omit [Fintype X] [DecidableEq X] in
/-- The actual chart needs only one nonzero rational scale for
its inverse. -/
theorem sourceOneHostChart_rightInverse {H : Matrix I I ℂ} [Nonempty I] (hadamard : H.IsHadamard) :
    checkerboardHostLR H * (q • (checkerboardHostLR H)ᴴ) = 1 := by
  have nonzero : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Matrix.mul_smul]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.conjTranspose_apply,hostLR_entry]
  rw [Finset.sum_eq_single a]
  · by_cases same : a = c
    · subst c
      simp only [ite_true]
      have term (y : I) :
          (q⁻¹ * (H a y * star (H b y))) * star (q⁻¹ * (H a y * star (H d y))) =
            (q⁻¹*q⁻¹) * (H d y * star (H b y)) := by
        simp only [star_mul,star_star,star_inv₀,star_natCast]
        calc
          _ = (H a y * star (H a y)) * ((q⁻¹*q⁻¹) * (H d y * star (H b y))) := by ring
          _ = _ := by rw [Unitary.mul_star_self_of_mem (hadamard.apply_mem a y),one_mul]
      simp only [term,← Finset.mul_sum,source_one_host_row_inner hadamard]
      have scale (t : ℂ) : q * ((q⁻¹*q⁻¹) * (q*t)) = t := by
        calc
          _ = (q*q⁻¹)*(q*q⁻¹)*t := by ring
          _ = _ := by rw [mul_inv_cancel₀ nonzero,one_mul,one_mul]
      rw [scale]
      by_cases same : b = d
      · subst d
        simp
      · simp [same,Ne.symm same]
    · simp [same,Ne.symm same]
  · intro x _ away
    simp [Ne.symm away]
  · simp

omit [Fintype X] [DecidableEq X] in
private theorem source_one_host_chart_unit {H : Matrix I I ℂ} (hadamard : H.IsHadamard) [Nonempty I] :
    checkerboardHostLR H * UnitColumn = codeCarrierCup := by
  have nonzero : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext ⟨a,b⟩ ⟨⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,hostLR_entry,Matrix.of_apply,mul_one]
  rw [Finset.sum_eq_single a]
  · simp only [ite_true]
    rw [← Finset.mul_sum,source_one_host_row_inner hadamard,← mul_assoc,inv_mul_cancel₀ nonzero,one_mul]
    rfl
  · intro x _ away
    simp [Ne.symm away]
  · simp

/-- The host's unit passes because both original shore passages
resolve the identity on their own uniform inputs. -/
theorem sourceOneHostUnit_natural {H : Matrix I I ℂ} [Nonempty I] (hadamard : H.IsHadamard)
    {L R : Matrix (X × I) (I × X) ℂ}
    (left : CheckerboardBlockProjections L) (right : CheckerboardBlockProjections R)
    (Γ : Matrix (X × (I × I)) ((I × I) × X) ℂ)
    (host : MatrixPassNatural (successiveCablePassage L R) Γ (checkerboardHostLR H)) :
    MatrixPassNatural unitCarrierPassage Γ codeCarrierCup := by
  have uniform : MatrixPassNatural unitCarrierPassage (successiveCablePassage L R) UnitColumn := by
    rw [matrixPassNatural_unitPoint_iff]
    rintro ⟨a,b⟩
    simp only [Matrix.of_apply,one_smul,Fintype.sum_prod_type,passageBlock_successiveCablePassage,
      ← Matrix.mul_sum,right.rowSum,Matrix.mul_one,left.rowSum]
  have natural := host.mul uniform
  rw [source_one_host_chart_unit hadamard] at natural
  exact natural

/-- The coordinate product is natural for a shore passage with
orthogonal projector rows. -/
theorem shoreCopyProduct_natural {P : Matrix (X × I) (I × X) ℂ} (blocks : CheckerboardBlockProjections P) :
    MatrixPassNatural (successiveCablePassage P P) P (coordinateCopy (C := I))ᴴ := by
  rw [matrixPassNatural_iff_block]
  rintro a ⟨x,y⟩
  have entry (i j k : I) : (coordinateCopy (C := I))ᴴ i (j,k) = if (j,k) = (i,i) then 1 else 0 := by
    by_cases equal : (j,k) = (i,i) <;> simp [coordinateCopy,equal]
  have left : (∑ b, (coordinateCopy (C := I))ᴴ b (x,y) • passageBlock P a b) =
      if x = y then passageBlock P a x else 0 := by
    simp only [entry,Prod.mk.injEq,ite_and,ite_smul,one_smul,zero_smul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    by_cases same : x = y
    · subst y
      simp
    · simp [same,Ne.symm same]
  rw [left,Finset.sum_eq_single (a,a)]
  · simp only [entry,ite_true,one_smul,
      passageBlock_successiveCablePassage]
    exact (blocks.rowProduct a x y).symm
  · rintro ⟨u,v⟩ _ different
    rw [entry,ite_eq_right different,zero_smul]
  · simp

private def sourceOneRegularInput (side : Bool) : Matrix (I × I) I ℂ :=
  Matrix.of fun p i => if (if side then p.2 else p.1) = i then 1 else 0

omit [Fintype X] [DecidableEq X] in
private theorem sourceOneRegularInput_read {H : Matrix I I ℂ} [Nonempty I] (hadamard : H.IsHadamard)
    (side : Bool) : checkerboardHostLR H * sourceOneRegularInput side = checkerboardRegularHost H side := by
  have live : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext ⟨a,b⟩ i
  change (∑ p : I × I, checkerboardHostLR H (a,b) p * sourceOneRegularInput side p i) =
    checkerboardRegularHost H side (a,b) i
  cases side with
  | false =>
    simp only [Fintype.sum_prod_type,sourceOneRegularInput,checkerboardRegularHost,
      Bool.false_eq_true,ite_false,Matrix.of_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_irrel,
      hostLR_entry,checkerboardRowProjection_apply]
    by_cases same : a = i
    · subst i
      simp only [true_and]
      rw [← Finset.mul_sum,source_one_host_row_inner hadamard,← mul_assoc,inv_mul_cancel₀ live,one_mul]
      by_cases same : a = b
      · subst b
        simp
      · simp [same,Ne.symm same]
    · simp [same]
  | true =>
    simp [Fintype.sum_prod_type,sourceOneRegularInput,checkerboardRegularHost,
      hostLR_entry,mul_ite,checkerboardColumnProjection_apply]

/-- Each regular input reaches the original host through the
same literal chart; the other shore contributes its unit flip. -/
theorem sourceOneHostRegular_natural {H : Matrix I I ℂ} [Nonempty I] (hadamard : H.IsHadamard)
    {L R : Matrix (X × I) (I × X) ℂ} (left : CheckerboardBlockProjections L)
    (right : CheckerboardBlockProjections R)
    (Γ : Matrix (X × (I × I)) ((I × I) × X) ℂ)
    (host : MatrixPassNatural (successiveCablePassage L R) Γ (checkerboardHostLR H)) (side : Bool) :
    MatrixPassNatural (if side then R else L) Γ (checkerboardRegularHost H side) := by
  have inserted : MatrixPassNatural (if side then R else L) (successiveCablePassage L R)
      (sourceOneRegularInput side) := by
    rw [matrixPassNatural_iff_block]
    rintro ⟨a,b⟩ i
    cases side with
    | false =>
      have collect (x : I) : (∑ y, if x = i then passageBlock L a x * passageBlock R b y else 0) =
          if x = i then passageBlock L a x else 0 := by
        by_cases atI : x = i
        · simp [atI,← Matrix.mul_sum,right.rowSum]
        · simp [atI]
      simp [sourceOneRegularInput,Fintype.sum_prod_type,passageBlock_successiveCablePassage,ite_smul,collect]
    | true =>
      simp [sourceOneRegularInput,Fintype.sum_prod_type,passageBlock_successiveCablePassage,
        ite_smul,← Matrix.sum_mul,left.rowSum]
  exact (sourceOneRegularInput_read hadamard side) ▸ (host.mul inserted)

end SymPlGH.TwoSorted

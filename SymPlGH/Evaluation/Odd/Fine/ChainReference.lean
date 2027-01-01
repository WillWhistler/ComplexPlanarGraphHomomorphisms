module

public import SymPlGH.Evaluation.Frames.FrameChain
public import SymPlGH.Evaluation.Frames.CodeFamilySorts
public import SymPlGH.Evaluation.Odd.Fine.RestrictReferencePassage
public import SymPlGH.Evaluation.Odd.Fine.RegularCutAlgebra

/-!
# The old reference inside the extended reference (Section 13, Lemma 15.17)

Section 13 (the regular part of the frame, a special dagger Frobenius algebra), Lemma 13.19
(for frames the passage relation follows by cabling and restricting if the passages respect the generating
operations), Lemma 15.17 (the lifted codes and the old codes form one even family, with one regular restriction
at the exterior).

**Column maps.** For special dagger Frobenius algebras `(m, η)` and `(m', η')` and a matrix `K` that
is multiplicative on columns and sends `η` to `η'`, `T ↦ L'_(K (T η))` is a unital algebra
homomorphism of the regular algebras (`colAlgHom`), a star homomorphism when `K (L_aᴴ η) = (L'_(Ka))ᴴ η'`
(`colStarAlgHom`), and injective when `Kᴴ K` is a nonzero multiple of the identity
(`colStarAlgHom_injective`).

**The chain.** Let `F` be a family of codes on the sorts `σ'`, `e : σ → σ'` injective, `R` a slot
resolution of the codes of the sorts `e s` on slots of sorts `old`, and `R'` a slot resolution of `F`
on `old` (read through `e`) with `M` new slots of sorts `new` placed first. The column map
`chainMat R' R = R'.ιᴴ H R.ι`, `H` the elements constant in the new slots (`headChain`), gives the unital
star homomorphism `chainStarAlgHom R' R : R.refAlg →⋆ₐ[ℂ] R'.refAlg`:

* products: the compressed products are compressions of the frame products (`compMulOf_col`), the
  regular projection of the old slots is that of the family (`regularProjectionOn_restrictSorts`), it
  is absorbed by `Q' H` (`regular_headChain`), `H` keeps products (`frameProd_headChain`) and `Q'` is
  central for the frame product (`frameProd_regular`);
* adjoints: the adjoint left multiplication by an element constant in the new slots, at the unit, is
  constant in the new slots (`frameLeft_adj_unit_headChain`);
* passages (`compPass_chainMat`): for every carrier `P`, `compPass' (K ⊗ 1) = (1 ⊗ K) compPass`, from
  `framePassage_headChain` and the commutation of both regular projections with the cables;
* faithfulness (`chainMat_iso`, `chainStarAlgHom_injective`): `Kᴴ K = c · 1` with
  `c = ∏_j (|X (new j)| − m_j)` (`regular_headChain_count`), and `c ≠ 0` when no sort has more slots
  than labels in the extended frame (in particular when `R'` is the full frame of `F`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

section Col

variable {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ} {m' : Matrix X' (X' × X') ℂ} {η' : Matrix X' Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1) (laws' : SpecialDaggerFrobeniusMatrix m' η' 1)
  (K : Matrix X' X ℂ)
  (hmul : ∀ a b : Matrix X Unit ℂ, K * (frobeniusLeftAction m a * b) = frobeniusLeftAction m' (K * a) * (K * b))
  (hunit : K * η = η')

/-- The Frobenius left action is additive. -/
alias frobeniusLeftAction_add := SymPlGH.Evaluation.Odd.Fine.leftAction_add

/-- The Frobenius left action is homogeneous. -/
theorem frobeniusLeftAction_smul (c : ℂ) (a : Matrix X' Unit ℂ) :
    frobeniusLeftAction m' (c • a) = c • frobeniusLeftAction m' a := by
  simp [frobeniusLeftAction, insertLeftUnit, Matrix.mul_smul, smul_kronecker, Matrix.submatrix_smul]

include hmul hunit in
/-- **The regular algebras from a column map.** -/
def colAlgHom : regularAlg m laws →ₐ[ℂ] regularAlg m' laws' where
  toFun T := ⟨frobeniusLeftAction m' (K * ((T : Matrix X X ℂ) * η)),
    frobeniusLeftAction_intertwines _ _ laws'.assoc⟩
  map_one' := by
    apply Subtype.ext
    change frobeniusLeftAction m' (K * (1 * η)) = 1
    rw [Matrix.one_mul, hunit]
    exact laws'.leftUnit
  map_mul' T S := by
    apply Subtype.ext
    change frobeniusLeftAction m' (K * ((T : Matrix X X ℂ) * (S : Matrix X X ℂ) * η)) =
      frobeniusLeftAction m' (K * ((T : Matrix X X ℂ) * η)) * frobeniusLeftAction m' (K * ((S : Matrix X X ℂ) * η))
    have hT := IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one _) T.2
    have e1 : (T : Matrix X X ℂ) * (S : Matrix X X ℂ) * η =
        frobeniusLeftAction m ((T : Matrix X X ℂ) * η) * ((S : Matrix X X ℂ) * η) := by
      rw [Matrix.mul_assoc]
      nth_rewrite 1 [hT]
      rfl
    rw [e1, hmul, leftAction_leftAction laws']
  map_zero' := by
    apply Subtype.ext
    change frobeniusLeftAction m' (K * (0 * η)) = 0
    rw [Matrix.zero_mul, Matrix.mul_zero]
    simp [frobeniusLeftAction, insertLeftUnit]
  map_add' T S := by
    apply Subtype.ext
    change frobeniusLeftAction m' (K * (((T : Matrix X X ℂ) + (S : Matrix X X ℂ)) * η)) =
      frobeniusLeftAction m' (K * ((T : Matrix X X ℂ) * η)) + frobeniusLeftAction m' (K * ((S : Matrix X X ℂ) * η))
    rw [Matrix.add_mul, Matrix.mul_add, frobeniusLeftAction_add]
  commutes' c := by
    apply Subtype.ext
    change frobeniusLeftAction m' (K * (algebraMap ℂ (Matrix X X ℂ) c * η)) = algebraMap ℂ (Matrix X' X' ℂ) c
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, hunit, frobeniusLeftAction_smul]
    rw [show frobeniusLeftAction m' η' = 1 from laws'.leftUnit]

variable (hstar : ∀ a : Matrix X Unit ℂ,
  K * ((frobeniusLeftAction m a)ᴴ * η) = (frobeniusLeftAction m' (K * a))ᴴ * η')

include hstar in
/-- The column algebra homomorphism commutes with the star. -/
theorem colAlgHom_star (T : regularAlg m laws) :
    colAlgHom laws laws' K hmul hunit (star T) = star (colAlgHom laws laws' K hmul hunit T) := by
  apply Subtype.ext
  have hT := IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one _) T.2
  have hS := IntertwinesRightProduct.eq_leftAction laws'.leftUnit (Matrix.mul_one _)
    (star (colAlgHom laws laws' K hmul hunit T)).2
  rw [hS]
  change frobeniusLeftAction m' (K * ((T : Matrix X X ℂ)ᴴ * η)) =
    frobeniusLeftAction m' ((frobeniusLeftAction m' (K * ((T : Matrix X X ℂ) * η)))ᴴ * η')
  congr 1
  rw [← hstar, ← hT]

include hstar in
/-- **The regular algebras from a column map, as a star homomorphism.** -/
def colStarAlgHom : regularAlg m laws →⋆ₐ[ℂ] regularAlg m' laws' :=
  { colAlgHom laws laws' K hmul hunit with map_star' := colAlgHom_star laws laws' K hmul hunit hstar }

end Col

section Chain

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'}
  {e : σ → σ'} {n : ℕ} {old : Fin (n + 2) → σ} {M : ℕ} {new : Fin M → σ'} {k k' : ℕ}
  (R' : F.SlotResolution (extSort (e ∘ old) M new) k') (R : (F.restrictSorts e).SlotResolution old k)

/-- The coordinates of the old reference, as coordinates of the frame of the family. -/
def oldι : Matrix (F.Tup (e ∘ old)) (Fin k) ℂ := R.ι

/-- The inclusion of the old reference is an isometry. -/
theorem oldι_iso : (oldι R)ᴴ * oldι R = 1 := R.iso

/-- **The inclusion of the old reference on compressed columns**: `R'.ιᴴ H R.ι`. -/
def chainMat : Matrix (Fin k') (Fin k) ℂ :=
  R'.ιᴴ * F.headChain (e ∘ old) M new * oldι R

/-- The frame left action of the restricted family is that of the original. -/
theorem frameLeft_restrictSorts {N : ℕ} (w : Fin N → σ) (v : F.Tup (e ∘ w) → ℂ) :
    (F.restrictSorts e).frameLeft w v = F.frameLeft (e ∘ w) v := by
  unfold frameLeft
  rw [frameMul_restrictSorts]
  rfl

/-- The compressed multiplication of the restricted family is the compressed multiplication of the
    original family through the old inclusion. -/
theorem compMulOf_oldι : (F.restrictSorts e).compMulOf old R.ι = F.compMulOf (e ∘ old) (oldι R) :=
  F.compMulOf_restrictSorts e old (oldι R)

variable (he : Function.Injective e)

include he in
/-- The range of the old inclusion is the regular projection on the old sorts. -/
theorem oldι_range : oldι R * (oldι R)ᴴ = F.regularProjectionOn (e ∘ old) :=
  R.range.trans (F.regularProjectionOn_restrictSorts he old)

include he in
/-- `Q' H Q = Q' H`, in coordinates. -/
theorem regular_chain :
    R'.ι * R'.ιᴴ * F.headChain (e ∘ old) M new * (oldι R * (oldι R)ᴴ) =
      R'.ι * R'.ιᴴ * F.headChain (e ∘ old) M new := by
  rw [oldι_range R he, R'.range]
  exact (F.regular_headChain (e ∘ old) M new).symm

/-- The adjoint resolution isometry absorbs its range projection. -/
theorem adj_regular' : R'.ιᴴ * (R'.ι * R'.ιᴴ) = R'.ιᴴ := by
  rw [← Matrix.mul_assoc, R'.iso, Matrix.one_mul]

/-- The resolution isometry applied to the chain matrix column is the head chain, cut by the range
    of the resolution, applied to the old inclusion of the column. -/
theorem ι_chainMat (c : Matrix (Fin k) Unit ℂ) :
    R'.ι *ᵥ colVec (chainMat R' R * c) = (R'.ι * R'.ιᴴ * F.headChain (e ∘ old) M new) *ᵥ (oldι R *ᵥ colVec c) := by
  rw [colVec_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, chainMat]
  simp only [Matrix.mul_assoc]

include he in
/-- `ι'ᴴ H Q = ι'ᴴ H`. -/
theorem chainMat_regular :
    R'.ιᴴ * F.headChain (e ∘ old) M new * (oldι R * (oldι R)ᴴ) = R'.ιᴴ * F.headChain (e ∘ old) M new := by
  calc R'.ιᴴ * F.headChain (e ∘ old) M new * (oldι R * (oldι R)ᴴ)
      = R'.ιᴴ * (R'.ι * R'.ιᴴ * F.headChain (e ∘ old) M new * (oldι R * (oldι R)ᴴ)) := by
        nth_rewrite 1 [← adj_regular' R']; simp only [Matrix.mul_assoc]
    _ = _ := by rw [regular_chain R' R he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, R'.iso, Matrix.one_mul]

include he in
/-- **The column map is multiplicative.** -/
theorem chainMat_mul (a b : Matrix (Fin k) Unit ℂ) :
    chainMat R' R * (frobeniusLeftAction ((F.restrictSorts e).compMulOf old R.ι) a * b) =
      frobeniusLeftAction (F.compMulOf (extSort (e ∘ old) M new) R'.ι) (chainMat R' R * a) * (chainMat R' R * b) := by
  apply Matrix.ext
  intro t u
  cases u
  change colVec (chainMat R' R * (frobeniusLeftAction ((F.restrictSorts e).compMulOf old R.ι) a * b)) t =
    colVec (frobeniusLeftAction (F.compMulOf (extSort (e ∘ old) M new) R'.ι) (chainMat R' R * a) *
      (chainMat R' R * b)) t
  rw [compMulOf_col R'.ι, ι_chainMat, ι_chainMat, colVec_mul, compMulOf_oldι, compMulOf_col (oldι R)]
  simp only [← Matrix.mulVec_mulVec (M := R'.ι * R'.ιᴴ) (N := F.headChain (e ∘ old) M new)]
  rw [F.frameProd_regular R', F.frameProd_headChain (e ∘ old) M new]
  have key : ∀ P : F.Tup (e ∘ old) → ℂ, chainMat R' R *ᵥ ((oldι R)ᴴ *ᵥ P) =
      R'.ιᴴ *ᵥ ((R'.ι * R'.ιᴴ) *ᵥ (F.headChain (e ∘ old) M new *ᵥ P)) := by
    intro P
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, adj_regular', chainMat,
      Matrix.mul_assoc _ (oldι R) (oldι R)ᴴ, chainMat_regular R' R he]
  rw [key]

/-- The unit column of a resolution is the compressed frame unit. -/
theorem unitCol_eq (S : F.SlotResolution (extSort (e ∘ old) M new) k') :
    S.unitCol = Matrix.of fun i (_ : Unit) => (S.ιᴴ *ᵥ F.frameUnit (extSort (e ∘ old) M new)) i := rfl

include he in
/-- **The column map sends the unit to the unit.** -/
theorem chainMat_unit : chainMat R' R * R.unitCol = R'.unitCol := by
  apply Matrix.ext
  intro t u
  cases u
  change colVec (chainMat R' R * R.unitCol) t = (R'.ιᴴ *ᵥ F.frameUnit (extSort (e ∘ old) M new)) t
  rw [colVec_mul]
  change (chainMat R' R *ᵥ ((oldι R)ᴴ *ᵥ F.frameUnit (e ∘ old))) t = _
  rw [chainMat, Matrix.mulVec_mulVec,
    show R'.ιᴴ * F.headChain (e ∘ old) M new * oldι R * (oldι R)ᴴ =
      R'.ιᴴ * F.headChain (e ∘ old) M new * (oldι R * (oldι R)ᴴ) by simp only [Matrix.mul_assoc],
    chainMat_regular R' R he, ← Matrix.mulVec_mulVec, F.headChain_frameUnit]

/-- The range projection of the old inclusion is idempotent. -/
theorem oldι_regular_idem : oldι R * (oldι R)ᴴ * (oldι R * (oldι R)ᴴ) = oldι R * (oldι R)ᴴ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (oldι R)ᴴ, oldι_iso, Matrix.one_mul]

include he in
/-- **The column map preserves adjoints at the unit.** -/
theorem chainMat_star (a : Matrix (Fin k) Unit ℂ) :
    chainMat R' R * ((frobeniusLeftAction ((F.restrictSorts e).compMulOf old R.ι) a)ᴴ * R.unitCol) =
      (frobeniusLeftAction (F.compMulOf (extSort (e ∘ old) M new) R'.ι) (chainMat R' R * a))ᴴ * R'.unitCol := by
  rw [compMulOf_oldι]
  have hLa : frobeniusLeftAction (F.compMulOf (e ∘ old) (oldι R)) a =
      (oldι R)ᴴ * F.frameLeft (e ∘ old) (oldι R *ᵥ colVec a) * oldι R := leftAction_compMulOf _ a
  have hcomm : (F.frameLeft (e ∘ old) (oldι R *ᵥ colVec a))ᴴ * (oldι R * (oldι R)ᴴ) =
      oldι R * (oldι R)ᴴ * (F.frameLeft (e ∘ old) (oldι R *ᵥ colVec a))ᴴ := by
    have := regular_comm_adj R (R.ι *ᵥ colVec a)
    rw [frameLeft_restrictSorts] at this
    exact this
  have hL' : frobeniusLeftAction (F.compMulOf (extSort (e ∘ old) M new) R'.ι) (chainMat R' R * a) =
      R'.ιᴴ * F.frameLeft (extSort (e ∘ old) M new) (F.headChain (e ∘ old) M new *ᵥ (oldι R *ᵥ colVec a)) * R'.ι := by
    rw [leftAction_compMulOf, ι_chainMat, ← Matrix.mulVec_mulVec (M := R'.ι * R'.ιᴴ) (N := F.headChain (e ∘ old) M new),
      frameLeft_regular_left R', ← Matrix.mul_assoc R'.ιᴴ, adj_regular']
  have hcomm' := regular_comm_adj R'
    (F.headChain (e ∘ old) M new *ᵥ (oldι R *ᵥ colVec a))
  have hA : chainMat R' R * ((oldι R)ᴴ * F.frameLeft (e ∘ old) (oldι R *ᵥ colVec a) * oldι R)ᴴ * (oldι R)ᴴ =
      R'.ιᴴ * F.headChain (e ∘ old) M new * (F.frameLeft (e ∘ old) (oldι R *ᵥ colVec a))ᴴ := by
    calc chainMat R' R * ((oldι R)ᴴ * F.frameLeft (e ∘ old) (oldι R *ᵥ colVec a) * oldι R)ᴴ * (oldι R)ᴴ
        = (R'.ιᴴ * F.headChain (e ∘ old) M new * (oldι R * (oldι R)ᴴ)) *
            ((F.frameLeft (e ∘ old) (oldι R *ᵥ colVec a))ᴴ * (oldι R * (oldι R)ᴴ)) := by
          simp only [chainMat, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (R'.ιᴴ * F.headChain (e ∘ old) M new * (oldι R * (oldι R)ᴴ * (oldι R * (oldι R)ᴴ))) *
            (F.frameLeft (e ∘ old) (oldι R *ᵥ colVec a))ᴴ := by
          rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [oldι_regular_idem, chainMat_regular R' R he]
  have hB : (R'.ιᴴ * F.frameLeft (extSort (e ∘ old) M new)
        (F.headChain (e ∘ old) M new *ᵥ (oldι R *ᵥ colVec a)) * R'.ι)ᴴ * R'.ιᴴ =
      R'.ιᴴ * (F.frameLeft (extSort (e ∘ old) M new) (F.headChain (e ∘ old) M new *ᵥ (oldι R *ᵥ colVec a)))ᴴ := by
    calc (R'.ιᴴ * F.frameLeft (extSort (e ∘ old) M new)
          (F.headChain (e ∘ old) M new *ᵥ (oldι R *ᵥ colVec a)) * R'.ι)ᴴ * R'.ιᴴ
        = R'.ιᴴ * ((F.frameLeft (extSort (e ∘ old) M new)
            (F.headChain (e ∘ old) M new *ᵥ (oldι R *ᵥ colVec a)))ᴴ * (R'.ι * R'.ιᴴ)) := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = _ := by rw [hcomm', ← Matrix.mul_assoc, adj_regular']
  apply Matrix.ext
  intro t u
  cases u
  change colVec (chainMat R' R * ((frobeniusLeftAction (F.compMulOf (e ∘ old) (oldι R)) a)ᴴ * R.unitCol)) t =
    colVec ((frobeniusLeftAction (F.compMulOf (extSort (e ∘ old) M new) R'.ι) (chainMat R' R * a))ᴴ * R'.unitCol) t
  rw [colVec_mul, colVec_mul, colVec_mul, hLa, hL']
  change (chainMat R' R *ᵥ (((oldι R)ᴴ * F.frameLeft (e ∘ old) (oldι R *ᵥ colVec a) * oldι R)ᴴ *ᵥ
      ((oldι R)ᴴ *ᵥ F.frameUnit (e ∘ old)))) t =
    ((R'.ιᴴ * F.frameLeft (extSort (e ∘ old) M new)
        (F.headChain (e ∘ old) M new *ᵥ (oldι R *ᵥ colVec a)) * R'.ι)ᴴ *ᵥ
      (R'.ιᴴ *ᵥ F.frameUnit (extSort (e ∘ old) M new))) t
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hA, hB]
  simp only [← Matrix.mulVec_mulVec]
  rw [F.frameLeft_adj_unit_headChain]

section Passage

variable {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

private theorem kron_one_mul' {U V W : Type} [Fintype V] (X : Matrix U V ℂ) (Z : Matrix V W ℂ) :
    (X ⊗ₖ (1 : Matrix Y Y ℂ)) * (Z ⊗ₖ (1 : Matrix Y Y ℂ)) = (X * Z) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

private theorem one_kron_mul' {U V W : Type} [Fintype V] (X : Matrix U V ℂ) (Z : Matrix V W ℂ) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ X) * ((1 : Matrix Y Y ℂ) ⊗ₖ Z) = (1 : Matrix Y Y ℂ) ⊗ₖ (X * Z) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

/-- **The compressed passages are compatible with the inclusion of the references** (Lemma 13.19):
`compPass' (K ⊗ 1) = (1 ⊗ K) compPass`, where the compressed passage of the old reference is that of
the carrier restricted to the codes of the old sorts. -/
theorem compPass_chainMat :
    F.compPass P (extSort (e ∘ old) M new) R'.ι * (chainMat R' R ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ chainMat R' R) * (F.restrictSorts e).compPass (Carrier.restrictSorts F e P) old R.ι := by
  have hc' := R'.comm P
  have hc : F.framePassage P (e ∘ old) * ((oldι R * (oldι R)ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (oldι R * (oldι R)ᴴ)) * F.framePassage P (e ∘ old) :=
    R.comm (Carrier.restrictSorts F e P)
  have hH := F.framePassage_headChain (e ∘ old) P M new
  have hQι : oldι R * (oldι R)ᴴ * oldι R = oldι R := by rw [Matrix.mul_assoc, oldι_iso, Matrix.mul_one]
  change ((1 : Matrix Y Y ℂ) ⊗ₖ R'.ιᴴ) * F.framePassage P (extSort (e ∘ old) M new) * (R'.ι ⊗ₖ (1 : Matrix Y Y ℂ)) *
      ((R'.ιᴴ * F.headChain (e ∘ old) M new * oldι R) ⊗ₖ (1 : Matrix Y Y ℂ)) =
    ((1 : Matrix Y Y ℂ) ⊗ₖ (R'.ιᴴ * F.headChain (e ∘ old) M new * oldι R)) *
      (((1 : Matrix Y Y ℂ) ⊗ₖ (oldι R)ᴴ) * F.framePassage P (e ∘ old) * (oldι R ⊗ₖ (1 : Matrix Y Y ℂ)))
  calc ((1 : Matrix Y Y ℂ) ⊗ₖ R'.ιᴴ) * F.framePassage P (extSort (e ∘ old) M new) * (R'.ι ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((R'.ιᴴ * F.headChain (e ∘ old) M new * oldι R) ⊗ₖ (1 : Matrix Y Y ℂ))
      = ((1 : Matrix Y Y ℂ) ⊗ₖ R'.ιᴴ) *
          (F.framePassage P (extSort (e ∘ old) M new) * ((R'.ι * R'.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) *
          ((F.headChain (e ∘ old) M new ⊗ₖ (1 : Matrix Y Y ℂ)) * (oldι R ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        simp only [Matrix.mul_assoc, kron_one_mul']
    _ = (((1 : Matrix Y Y ℂ) ⊗ₖ R'.ιᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ (R'.ι * R'.ιᴴ))) *
          (F.framePassage P (extSort (e ∘ old) M new) * (F.headChain (e ∘ old) M new ⊗ₖ (1 : Matrix Y Y ℂ))) *
          (oldι R ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [hc']; simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ (R'.ιᴴ * F.headChain (e ∘ old) M new)) * F.framePassage P (e ∘ old) *
          (oldι R ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [hH, one_kron_mul', adj_regular', ← Matrix.mul_assoc, one_kron_mul']
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ (R'.ιᴴ * F.headChain (e ∘ old) M new)) * F.framePassage P (e ∘ old) *
          ((oldι R * (oldι R)ᴴ * oldι R) ⊗ₖ (1 : Matrix Y Y ℂ)) := by rw [hQι]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ (R'.ιᴴ * F.headChain (e ∘ old) M new)) *
          (F.framePassage P (e ∘ old) * ((oldι R * (oldι R)ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) *
          (oldι R ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [← kron_one_mul']; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hc]
        simp only [← Matrix.mul_assoc, one_kron_mul']

end Passage

include he in
/-- **`Kᴴ K = c · 1`**, `c` the count of free labels of the new slots. -/
theorem chainMat_iso : (chainMat R' R)ᴴ * chainMat R' R = F.chainCount (e ∘ old) M new • 1 := by
  have hc := F.regular_headChain_count (e ∘ old) M new
  rw [← oldι_range R he, ← R'.range] at hc
  have hι : oldι R = oldι R * (oldι R)ᴴ * oldι R := by rw [Matrix.mul_assoc, oldι_iso, Matrix.mul_one]
  have hι' : (oldι R)ᴴ = (oldι R)ᴴ * (oldι R * (oldι R)ᴴ) := by
    rw [← Matrix.mul_assoc, oldι_iso, Matrix.one_mul]
  have e2 : ∀ X : Matrix (F.Tup (e ∘ old)) (F.Tup (e ∘ old)) ℂ,
      (oldι R)ᴴ * (oldι R * (oldι R)ᴴ * X * (oldι R * (oldι R)ᴴ)) * oldι R = (oldι R)ᴴ * X * oldι R := by
    intro X
    rw [show (oldι R)ᴴ * (oldι R * (oldι R)ᴴ * X * (oldι R * (oldι R)ᴴ)) * oldι R =
        ((oldι R)ᴴ * oldι R) * (oldι R)ᴴ * X * oldι R * ((oldι R)ᴴ * oldι R) by simp only [Matrix.mul_assoc],
      oldι_iso, Matrix.one_mul, Matrix.mul_one]
  calc (chainMat R' R)ᴴ * chainMat R' R
      = (oldι R)ᴴ * ((F.headChain (e ∘ old) M new)ᴴ * (R'.ι * R'.ιᴴ) * F.headChain (e ∘ old) M new) * oldι R := by
        simp only [chainMat, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = (oldι R)ᴴ * (oldι R * (oldι R)ᴴ * ((F.headChain (e ∘ old) M new)ᴴ * (R'.ι * R'.ιᴴ) *
          F.headChain (e ∘ old) M new) * (oldι R * (oldι R)ᴴ)) * oldι R := (e2 _).symm
    _ = (oldι R)ᴴ * (oldι R * (oldι R)ᴴ * (F.headChain (e ∘ old) M new)ᴴ * (R'.ι * R'.ιᴴ) *
          F.headChain (e ∘ old) M new * (oldι R * (oldι R)ᴴ)) * oldι R := by simp only [Matrix.mul_assoc]
    _ = F.chainCount (e ∘ old) M new • 1 := by
        rw [hc, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, oldι_iso, Matrix.one_mul, oldι_iso]

end Chain

end SymPlGH.Evaluation.Odd.Fine

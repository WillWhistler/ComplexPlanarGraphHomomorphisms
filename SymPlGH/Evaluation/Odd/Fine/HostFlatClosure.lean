module

public import SymPlGH.Evaluation.Odd.Fine.HostFlatCopy
public import SymPlGH.Evaluation.Odd.Structure.BlockCutClosure
public import SymPlGH.Core.FrobeniusUnitRegularTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# The closure by the cup of a standard host is the standard trace (Lemma 15.17)

Lemma 15.17.

For a special dagger Frobenius matrix algebra `(m, η)` whose unit has squared norm the dimension, the cup
`c = mᴴ η` is symmetric and `c cᴴ` reshapes to the identity, so closing any matrix `T` on the first leg by the cup is
its trace (`cup_closure_trace`: `cᴴ (T ⊗ 1) c = Tr T`).

For a standard host of the balanced word category the closure of an endomorphism `f` by the cup of the host
(`frobeniusClosure`), an endomorphism of the unit, is read on the reference: paired with the unit of the reference
and cut by `x ∈ K`, it is the trace of `f` cut by the left action of `x` (`hostFlat_closure_trace`:
`⟨1, cl(f) x⟩ = Tr (f l(x))`). For a central projection `p` of the reference this is the sum of the traces of `f`
over all middle copies `H_(p β)`.

At one copy `p` the count follows (`copy_count`): if the closure of `Z` is `r` on the component and `Z` is neutral at
`p`, its trace cut by `l(p)` is the trace of its copy `l(p) r(p) Z`; when that copy is `∑ u_i u_iᴴ` for the unit
vectors of the literal units at the copy, `r ⟨1, p 1⟩ = |ι|`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section Cup

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Entries of `T ⊗ₖ 1` applied to a cup. -/
theorem cup_kron_one_apply (c : Matrix (X × X) Unit ℂ) (T : Matrix X X ℂ) (i j : X) :
    ((T ⊗ₖ (1 : Matrix X X ℂ)) * c) (i, j) () = ∑ k, T i k * c (k, j) () := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single j]
  · simp [kroneckerMap_apply]
  · intro l _ h; simp [kroneckerMap_apply, Ne.symm h]
  · simp

/-- The closure of `T` against a cup reshaped to `D` is `trace (T D Dᴴ)`. -/
theorem cup_reshape_trace (c : Matrix (X × X) Unit ℂ) (D T : Matrix X X ℂ)
    (reshape : ∀ i j, c (i, j) () = D i j) :
    (cᴴ * ((T ⊗ₖ (1 : Matrix X X ℂ)) * c)) () () = (T * (D * Dᴴ)).trace := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc ∑ j, star (c (i, j) ()) * ∑ k, ∑ l, (T ⊗ₖ (1 : Matrix X X ℂ)) (i, j) (k, l) * c (k, l) ()
      = ∑ j, star (D i j) * (∑ k, T i k * D k j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have read := cup_kron_one_apply c T i j
        simp only [Matrix.mul_apply, Fintype.sum_prod_type] at read
        rw [reshape, read]
        simp only [reshape]
    _ = ∑ j, ∑ k, T i k * (D k j * star (D i j)) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]

/-- **Closing a matrix by the cup of a standard special dagger Frobenius algebra is its trace.** -/
theorem cup_closure_trace {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
    (laws : SpecialDaggerFrobeniusMatrix m η 1) (unitNorm : (ηᴴ * η) () () = Fintype.card X)
    (T : Matrix X X ℂ) :
    ((mᴴ * η)ᴴ * ((T ⊗ₖ (1 : Matrix X X ℂ)) * (mᴴ * η))) () () = T.trace := by
  set D := frobeniusCupMatrix m η
  have twice : D * D.map star = 1 :=
    frobeniusCupMatrix_mul_conjugate m η laws conjTranspose_one (Matrix.one_mul m)
      (by rw [one_kronecker_one, Matrix.mul_one]) (by rw [one_kronecker_one, Matrix.mul_one])
  have norm : (Dᴴ * D).trace = (1 : Matrix X X ℂ).trace := by
    rw [frobeniusCupMatrix_normSq m η laws.special (Matrix.one_mul η), unitNorm, trace_one]
  have symm := antilinearInvolution_matrix_symmetric D 1 conjTranspose_one twice norm
  have gram := antilinearInvolution_matrix_gram D 1 conjTranspose_one twice norm
  have reshape (i j : X) : (mᴴ * η) (i, j) () = D i j := by
    change D j i = D i j
    exact congrArg (fun M : Matrix X X ℂ => M j i) symm
  rw [cup_reshape_trace (mᴴ * η) D T reshape, gram, Matrix.mul_one]

end Cup

section HostFlat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  (Hs : GradedHost (BalObj.monoidalDagger A) Γ)

/-- The flat coproduct is left linear over the reference: `(l(x) ⊗ 1) mᴴ = mᴴ l(x)`. -/
theorem left_kron_one_hostFlat_adj (laws : Hs.FrobeniusLaws) (x : K) :
    (Hs.H.bo.bim.left x ⊗ₖ (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ)) * (hostFlatMul Hs)ᴴ =
      (hostFlatMul Hs)ᴴ * Hs.H.bo.bim.left x := by
  have h := congrArg conjTranspose (hostFlat_left_kron_one Hs laws (star x))
  rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
    Hs.H.bo.bim.left_star, conjTranspose_conjTranspose] at h

/-- **The closure of an endomorphism by the cup of a standard host is the standard trace**
(Lemma 15.17): paired with the
unit of the reference and cut by `x`, it is `Tr (f l(x))`. -/
theorem hostFlat_closure_trace (laws : Hs.FrobeniusLaws) (hstd : Hs.FlatStandard) (f : Hs.H ⟶ Hs.H) (x : K) :
    ((refOne F)ᴴ * (mat (BalObj.hom (frobeniusClosure (BalObj.monoidalDagger A) Hs.mul Hs.unit f)) *
      ((unitObj F).bim.left x * refOne F))) () () = (mat (BalObj.hom f) * Hs.H.bo.bim.left x).trace := by
  have hU : mat (BalObj.hom Hs.unit) * (unitObj F).bim.left x =
      Hs.H.bo.bim.left x * mat (BalObj.hom Hs.unit) := (BalObj.hom Hs.unit).left_comm x
  have e1 : mat (BalObj.hom (frobeniusClosure (BalObj.monoidalDagger A) Hs.mul Hs.unit f)) =
      (((mat (BalObj.hom Hs.mul))ᴴ * mat (BalObj.hom Hs.unit))ᴴ *
        ((Eb Hs.H.bo Hs.H.bo)ᴴ * (mat (BalObj.hom f) ⊗ₖ (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ)) *
          Eb Hs.H.bo Hs.H.bo)) * ((mat (BalObj.hom Hs.mul))ᴴ * mat (BalObj.hom Hs.unit)) := rfl
  have e3 : ((mat (BalObj.hom f) * Hs.H.bo.bim.left x) ⊗ₖ (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ)) =
      (mat (BalObj.hom f) ⊗ₖ (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ)) *
        (Hs.H.bo.bim.left x ⊗ₖ (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  have key : (refOne F)ᴴ * (mat (BalObj.hom (frobeniusClosure (BalObj.monoidalDagger A) Hs.mul Hs.unit f)) *
      ((unitObj F).bim.left x * refOne F)) =
      ((hostFlatMul Hs)ᴴ * hostFlatUnit Hs)ᴴ * (((mat (BalObj.hom f) * Hs.H.bo.bim.left x) ⊗ₖ
        (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ)) * ((hostFlatMul Hs)ᴴ * hostFlatUnit Hs)) := by
    have adj := left_kron_one_hostFlat_adj Hs laws x
    unfold hostFlatMul at adj ⊢
    unfold hostFlatUnit
    rw [e1, e3, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (mat (BalObj.hom Hs.unit)) ((unitObj F).bim.left x), hU]
    rw [conjTranspose_mul, conjTranspose_conjTranspose] at adj
    simp only [Matrix.mul_assoc] at adj
    have adj' : ∀ Y : Matrix Hs.H.bo.bim.ι Unit ℂ,
        (Hs.H.bo.bim.left x ⊗ₖ (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ)) *
          (Eb Hs.H.bo Hs.H.bo * ((mat (BalObj.hom Hs.mul))ᴴ * Y)) =
        Eb Hs.H.bo Hs.H.bo * ((mat (BalObj.hom Hs.mul))ᴴ * (Hs.H.bo.bim.left x * Y)) := by
      intro Y
      calc (Hs.H.bo.bim.left x ⊗ₖ (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ)) *
            (Eb Hs.H.bo Hs.H.bo * ((mat (BalObj.hom Hs.mul))ᴴ * Y))
          = ((Hs.H.bo.bim.left x ⊗ₖ (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ)) *
              (Eb Hs.H.bo Hs.H.bo * (mat (BalObj.hom Hs.mul))ᴴ)) * Y := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [adj]; simp only [Matrix.mul_assoc]
    rw [conjTranspose_mul (mat (BalObj.hom Hs.mul)), conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [adj']
  rw [key]
  exact cup_closure_trace (hostFlat_laws Hs laws) hstd _

/-- **The block count at one copy** (Lemma 15.17): if the closure of `Z` is `r` on the
component, `Z` is neutral at the copy `p` (`l(p) Z = r(p) Z`, so the copy of `Z` is `l(p) r(p) Z`), and the copy of
`Z` in the coordinates `W` of `l(p) r(p)` is `∑ u_i u_iᴴ` for unit vectors `u_i` (the normalised literal units), then
`r ⟨1, p 1⟩ = |ι|`. -/
theorem copy_count (laws : Hs.FrobeniusLaws) (hstd : Hs.FlatStandard) (Z : Hs.H ⟶ Hs.H) (r : ℂ)
    (hcl : mat (BalObj.hom (frobeniusClosure (BalObj.monoidalDagger A) Hs.mul Hs.unit Z)) = r • 1)
    {p : K} (hp2 : p * p = p) (hneutral : Hs.H.bo.bim.left p * mat (BalObj.hom Z) =
      Hs.H.bo.bim.right (op p) * mat (BalObj.hom Z))
    {Y : Type} [Fintype Y] [DecidableEq Y] {W : Matrix Hs.H.bo.bim.ι Y ℂ}
    (hQ : W * Wᴴ = Hs.H.bo.bim.left p * Hs.H.bo.bim.right (op p))
    {ι : Type} [Fintype ι] (u : ι → Matrix Y Unit ℂ) (hnorm : ∀ i, (u i)ᴴ * u i = 1)
    (hspan : Wᴴ * mat (BalObj.hom Z) * W = ∑ i, u i * (u i)ᴴ) :
    r * ((refOne F)ᴴ * ((unitObj F).bim.left p * refOne F)) () () = Fintype.card ι := by
  have h := hostFlat_closure_trace Hs laws hstd Z p
  rw [hcl, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul] at h
  rw [h]
  have hcomm : mat (BalObj.hom Z) * Hs.H.bo.bim.left p = Hs.H.bo.bim.left p * mat (BalObj.hom Z) :=
    (BalObj.hom Z).left_comm p
  have hll : Hs.H.bo.bim.left p * Hs.H.bo.bim.left p = Hs.H.bo.bim.left p := by rw [← map_mul, hp2]
  calc (mat (BalObj.hom Z) * Hs.H.bo.bim.left p).trace
      = (Hs.H.bo.bim.left p * (Hs.H.bo.bim.left p * mat (BalObj.hom Z))).trace := by
        rw [hcomm, ← Matrix.mul_assoc, hll]
    _ = (W * Wᴴ * mat (BalObj.hom Z)).trace := by
        rw [hneutral, hQ, Matrix.mul_assoc]
    _ = (Wᴴ * mat (BalObj.hom Z) * W).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = Fintype.card ι := by
        rw [hspan, Matrix.trace_sum]
        simp only [Matrix.trace_mul_comm (u _), hnorm, Matrix.trace_one, Fintype.card_unit, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, Nat.cast_one, mul_one]

end HostFlat

end SymPlGH.Evaluation.Odd.Fine

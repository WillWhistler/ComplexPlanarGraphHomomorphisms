module

public import SymPlGH.Core.AlgebraicHermitianEigenvalues
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Exact normalization of a positive Hermitian form

The eigenvalues of an embedded Hermitian matrix lift to the
algebraically closed coefficient field. Polynomial interpolation
of the inverse square roots lifts the normalizing operator without
requiring any of the chosen complex eigenvectors to lift.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open Matrix Polynomial
open scoped Classical ComplexOrder Matrix Polynomial

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

private theorem exactHermitian_interpolate
    (A : Matrix I I K) (embed : K →+* ℂ) (hA : (A.map embed).IsHermitian)
    (lift : I → K) (read : ∀ i, embed (lift i) = (hA.eigenvalues i : ℂ)) (f : K → K) :
    ∃ B : Matrix I I K, B.map embed =
      (Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) hA.eigenvectorUnitary)
        (Matrix.diagonal (fun i => embed (f (lift i)))) := by
  let nodes := Finset.univ.image lift
  let p : K[X] := Lagrange.interpolate nodes id f
  have atNode (i : I) : p.eval (lift i) = f (lift i) :=
    Lagrange.eval_interpolate_at_node (s := nodes) (v := id) f (fun _ _ _ _ eq => eq)
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)
  let U := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) hA.eigenvectorUnitary
  let D : (I → ℂ) →ₐ[ℂ] Matrix I I ℂ :=
    U.toAlgEquiv.toAlgHom.comp (Matrix.diagonalAlgHom ℂ)
  let fPi := (algebraMap ℂ (I → ℂ)).comp embed
  let eigenRead : I → ℂ := fun i => (hA.eigenvalues i : ℂ)
  have diagonal : A.map embed = D eigenRead := hA.spectral_theorem
  have mapsScalar : embed.mapMatrix.comp (Matrix.scalar I) = D.toRingHom.comp fPi := by
    have mapScalar : embed.mapMatrix.comp (Matrix.scalar I) =
        (algebraMap ℂ (Matrix I I ℂ)).comp embed := by
      ext c i j
      change (Matrix.scalar I c).map embed i j = Matrix.scalar I (embed c) i j
      by_cases equal : i=j <;> simp [Matrix.scalar_apply,equal]
    rw [mapScalar]
    apply RingHom.ext
    intro c
    exact (D.commutes (embed c)).symm
  have reads (i : I) : p.eval₂ fPi eigenRead i = embed (f (lift i)) := by
    let ev : (I → ℂ) →+* ℂ := Pi.evalRingHom (fun _ : I => ℂ) i
    have comp : ev.comp fPi = embed := rfl
    change ev (p.eval₂ fPi eigenRead) = _
    rw [Polynomial.hom_eval₂,comp,show ev eigenRead = (hA.eigenvalues i : ℂ) from rfl,
      ← read,Polynomial.eval₂_hom,atNode]
  refine ⟨p.eval₂ (Matrix.scalar I) A,?_⟩
  change embed.mapMatrix (p.eval₂ (Matrix.scalar I) A) = D (fun i => embed (f (lift i)))
  rw [Polynomial.hom_eval₂,mapsScalar,show embed.mapMatrix A = A.map embed from rfl,diagonal]
  calc
    _ = D (p.eval₂ fPi eigenRead) := (Polynomial.hom_eval₂ p fPi D.toRingHom eigenRead).symm
    _ = _ := congrArg D (funext reads)

variable [IsAlgClosed K]

private theorem exists_lift_realSqrt (embed : K →+* ℂ)
    (a : K) (r : ℝ) (read : embed a = (r : ℂ)) (nonnegative : 0 ≤ r) :
    ∃ s : K, embed s = (Real.sqrt r : ℂ) := by
  obtain ⟨v,power⟩ := IsAlgClosed.exists_pow_nat_eq a zero_lt_two
  have mapped : embed v ^ 2 = (Real.sqrt r : ℂ) ^ 2 := by
    rw [← map_pow,power,read,← Complex.ofReal_pow,Real.sq_sqrt nonnegative]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp mapped with direct | sign
  · exact ⟨v,direct⟩
  · exact ⟨-v,by rw [map_neg,sign,neg_neg]⟩

/-- A positive definite Hermitian form given over an algebraically
closed coefficient field has a normalizing matrix in that field.
This is an exact congruence to the identity in the complex read. -/
theorem exists_algebraicHermitianNormalization
    (A : Matrix I I K) (embed : K →+* ℂ) (positive : (A.map embed).PosDef) :
    ∃ B : Matrix I I K, IsUnit B ∧ (B.map embed)ᴴ * (A.map embed) * B.map embed = 1 := by
  let H := positive.isHermitian
  let eigen (i : I) := H.eigenvalues i
  have diagonal : A.map embed =
      (Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) H.eigenvectorUnitary)
        (Matrix.diagonal (fun i => (eigen i : ℂ))) := H.spectral_theorem
  have strictly (i : I) : 0 < eigen i := positive.eigenvalues_pos i
  choose lift read using exists_lift_of_hermitian_eigenvalue A embed
    (IsAlgClosed.splits A.charpoly) H
  choose root readRoot using fun i => exists_lift_realSqrt embed (lift i) (eigen i) (read i) (strictly i).le
  let f (z : K) : K := if hz : ∃ i, lift i = z then (root (Classical.choose hz))⁻¹ else 0
  let inverseRoot (i : I) : ℝ := (Real.sqrt (eigen i))⁻¹
  have fRead (i : I) : embed (f (lift i)) = (inverseRoot i : ℂ) := by
    let witness : ∃ j, lift j = lift i := ⟨i,rfl⟩
    have same : eigen (Classical.choose witness) = eigen i := Complex.ofReal_inj.mp <|
      (read _).symm.trans ((congrArg embed (Classical.choose_spec witness)).trans (read i))
    dsimp only [f]
    rw [dite_eq_left witness,map_inv₀,readRoot,same,Complex.ofReal_inv]
  obtain ⟨B,readB⟩ := exactHermitian_interpolate A embed H lift read f
  simp only [fRead] at readB
  let U := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) H.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (inverseRoot i : ℂ))
  let E := Matrix.diagonal (fun i => (eigen i : ℂ))
  have self : Dᴴ=D := by
    unfold D
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    all_goals (funext i; exact Complex.conj_ofReal (inverseRoot i))
  have localExact (i : I) : inverseRoot i * eigen i * inverseRoot i = 1 := by
    let s := Real.sqrt (eigen i)
    have square : s^2 = eigen i := Real.sq_sqrt (strictly i).le
    have live : s ≠ 0 := (Real.sqrt_pos.mpr (strictly i)).ne'
    change s⁻¹ * eigen i * s⁻¹ = 1
    calc
      _ = s⁻¹ * s^2 * s⁻¹ := congrArg (fun a => s⁻¹ * a * s⁻¹) square.symm
      _ = 1 := by field_simp
  have normal : (B.map embed)ᴴ * (A.map embed) * B.map embed = 1 := by
    calc
      _ = (U D)ᴴ * (A.map embed) * U D :=
        congrArg (fun M => Mᴴ * A.map embed * M) readB
      _ = (U D)ᴴ * U E * U D :=
        congrArg (fun M => (U D)ᴴ * M * U D) diagonal
      _ = 1 := by
        change star (U D) * U E * U D = 1
        rw [← map_star,← map_mul,← map_mul]
        change U (Dᴴ*E*D) = 1
        rw [self,show (1 : Matrix I I ℂ) = U 1 from (map_one U).symm]
        apply congrArg U
        unfold D E
        rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
        congr 1
        funext i
        exact_mod_cast localExact i
  refine ⟨B,(Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr ?_),normal⟩
  intro zero
  have detZero : (B.map embed).det = 0 := by
    change (embed.mapMatrix B).det = 0
    rw [← embed.map_det,zero,map_zero]
  have eq := congrArg Matrix.det normal
  rw [Matrix.det_mul,detZero,mul_zero,Matrix.det_one] at eq
  exact zero_ne_one eq

/-- An injective exact column array can be orthonormalized by an
invertible change of its column coordinates over the same field. -/
theorem exists_algebraicOrthonormalColumns
    {X : Type*} [Fintype X] [DecidableEq X] (A : Matrix X I K)
    (embed : K →+* ℂ) (conjugate : K →+* K)
    (readConj : ∀ z, embed (conjugate z) = star (embed z))
    (independent : Function.Injective (A.map embed).mulVec) :
    ∃ T : (Matrix I I K)ˣ,
      ((A * (↑T : Matrix I I K)).map embed)ᴴ *
        (A * (↑T : Matrix I I K)).map embed = 1 := by
  let W := A.map embed
  let Gram := A.transpose.map conjugate * A
  have read : Gram.map embed = Wᴴ * W := by
    unfold Gram
    rw [Matrix.map_mul]
    congr 1
    ext i j
    exact readConj (A j i)
  have positive : (Gram.map embed).PosDef := by
    rw [read]
    simpa only [Matrix.mul_one] using
      (Matrix.PosDef.one : (1 : Matrix X X ℂ).PosDef).conjTranspose_mul_mul_same independent
  obtain ⟨B,⟨T,rfl⟩,normal⟩ := exists_algebraicHermitianNormalization Gram embed positive
  rw [read] at normal
  use T
  rw [Matrix.map_mul,Matrix.conjTranspose_mul]
  simpa only [W,Matrix.mul_assoc] using normal

end SymPlGH

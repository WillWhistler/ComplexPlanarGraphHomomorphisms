module

public import SymPlGH.Problem.Odd.OddFieldBlockActions
public import SymPlGH.Problem.ClassDiamondFactorization
public import SymPlGH.Problem.HadamardTensorFactors
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionClassRowGram

/-!
# The square obstruction in the joint primary coordinates

The symmetric odd part loses its proportional-row gauges.
The Hermitian two-primary part retains one conjugate diagonal
gauge on the same index set. In the joint coordinates the latter
factor's square vanishes off its diagonal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators Matrix Kronecker

set_option Elab.async false in
/-- The normalized odd-field block cannot have an odd first
quotient and joint coordinates for its two primary factors. -/
theorem OddFieldBlockActions.false_of_jointPrimaryCoordinates
    {q u v d p a b : ℕ} {M : Matrix (Fin q) (Fin q) ℂ}
    (action : OddFieldBlockActions M d p) (hadamard : M.IsHadamard)
    (positive : 0 < q) (even : Even q) (odd : Odd u) (oddPrime : Odd p)
    (dPositive : 0 < d) (coprime : d.Coprime p)
    (diag : ∀ i, M i i = 1) (roots : ∀ i j, M i j ^ (d*p) = 1)
    (coords : Fin q ≃ Fin u × Fin v)
    (aDiv : d ∣ a) (bDiv : p ∣ b) (combined : a+b ≡ 1 [MOD d*p])
    (oddRows : ∀ i j, (coords i).1 = (coords j).1 →
      RectRowProportional (fun x y => M x y ^ a) i j)
    (evenRows : ∀ i j, (coords i).2 = (coords j).2 →
      RectRowProportional (fun x y => M x y ^ b) i j) : False := by
  let O (i j : Fin q) := M i j ^ a
  let V (i j : Fin q) := M i j ^ b
  have diagO (i : Fin q) : O i i = 1 := by simp only [O,diag,one_pow]
  have diagV (i : Fin q) : V i i = 1 := by simp only [V,diag,one_pow]
  have rootO (i j : Fin q) : O i j ^ p = 1 := by
    change (M i j ^ a) ^ p = 1
    rw [← pow_mul,pow_eq_pow_of_modEq (Nat.mul_dvd_mul_right aDiv p).modEq_zero_nat (roots i j),pow_zero]
  have rootV (i j : Fin q) : V i j ^ d = 1 := by
    have mulDivides : d*p ∣ b*d := by simpa only [Nat.mul_comm] using Nat.mul_dvd_mul_right bDiv d
    change (M i j ^ b) ^ d = 1
    rw [← pow_mul,pow_eq_pow_of_modEq mulDivides.modEq_zero_nat (roots i j),pow_zero]
  have symmO (i j : Fin q) : O i j = O j i := action.oddSymmetric a aDiv i j
  have hermV (i j : Fin q) : V i j = star (V j i) := action.evenHermitian b bDiv i j
  have eRows (i j : Fin q) (same : (coords i).1 = (coords j).1) (k : Fin q) : O i k = O j k := by
    obtain ⟨c,_,factor⟩ := oddRows i j same
    have copy (k) : O i k = c * O j k := factor k
    have atIJ := copy j
    rw [diagO,mul_one] at atIJ
    have atJI : O j i = c := (symmO j i).trans atIJ
    have orderTwo : c ^ 2 = 1 := by
      have read := copy i
      rw [diagO,atJI,← pow_two] at read
      exact read.symm
    have orderOdd : c ^ p = 1 := atIJ ▸ rootO i j
    have co : (2 : ℕ).Coprime p := Nat.prime_two.coprime_iff_not_dvd.mpr oddPrime.not_two_dvd_nat
    have order := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one orderTwo) (orderOf_dvd_of_pow_eq_one orderOdd)
    rw [co.gcd_eq_one] at order
    have one : c = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp order)
    rw [copy,one,one_mul]
  let base : Fin q := ⟨0,positive⟩
  let x₀ := (coords base).1
  let y₀ := (coords base).2
  let first (x : Fin u) := coords.symm (x,y₀)
  let second (y : Fin v) := coords.symm (x₀,y)
  have firstRead (x : Fin u) : (coords (first x)).1 = x := congrArg Prod.fst (coords.apply_symm_apply _)
  have secondRead (y : Fin v) : (coords (second y)).2 = y := congrArg Prod.snd (coords.apply_symm_apply _)
  let F : Matrix (Fin u) (Fin u) ℂ := fun x x' => O (first x) (first x')
  let H : Matrix (Fin v) (Fin v) ℂ := fun y y' => V (second y) (second y')
  have readO (i j : Fin q) : O i j = F (coords i).1 (coords j).1 := by
    calc
      _ = O (first (coords i).1) j := eRows _ _ (firstRead _).symm _
      _ = O j (first (coords i).1) := symmO _ _
      _ = O (first (coords j).1) (first (coords i).1) := eRows _ _ (firstRead _).symm _
      _ = _ := symmO _ _
  let gauge (i : Fin q) := V i (second (coords i).2)
  have readRow (i k : Fin q) : V i k = gauge i * V (second (coords i).2) k := by
    obtain ⟨c,_,prop⟩ := evenRows i (second (coords i).2) (secondRead _).symm
    have atRep : gauge i = c := by
      change V i (second (coords i).2) = c
      have cell : V i (second (coords i).2) = c * V (second (coords i).2) (second (coords i).2) := prop _
      rw [cell,diagV,mul_one]
    rw [atRep]
    exact prop k
  have readV (i j : Fin q) : V i j = gauge i * H (coords i).2 (coords j).2 * star (gauge j) := by
    have opposite : V (second (coords i).2) j = star (V j (second (coords i).2)) := hermV _ _
    rw [readRow i j,opposite,readRow j (second (coords i).2),star_mul,← hermV (second (coords i).2)]
    change gauge i * (H (coords i).2 (coords j).2 * star (gauge j)) = _
    rw [mul_assoc]
  let Q : Matrix (Fin u × Fin v) (Fin u × Fin v) ℂ := F ⊗ₖ H
  have literal (i j : Fin q) : M i j = gauge i * Q (coords i) (coords j) * star (gauge j) := by
    have split : O i j * V i j = M i j := by
      change M i j ^ a * M i j ^ b = M i j
      rw [← pow_add,pow_eq_pow_of_modEq combined (roots i j),pow_one]
    rw [← split, readO,readV]
    change _ = gauge i * (F (coords i).1 (coords j).1 * H (coords i).2 (coords j).2) * star (gauge j)
    ring
  have unitOfRoot {m : ℕ} {z : ℂ} (pos : 0 < m) (h : z ^ m = 1) : z ∈ unitary ℂ := by
    have norm := Complex.norm_eq_one_of_pow_eq_one h pos.ne'
    exact (isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp (norm.trans_ne one_ne_zero))).mem_unitary_of_mul_star_self
      (unitPhase_mul_star _ norm)
  have unitGauge (i : Fin q) : gauge i ∈ unitary ℂ := unitOfRoot dPositive (rootV _ _)
  have unphase := gaugeCore_hadamard M positive hadamard (fun i => star (gauge i)) gauge
    (fun i => Unitary.star_mem (unitGauge i)) unitGauge
  have ungauged : Matrix.reindex coords coords (gaugeCore M (fun i => star (gauge i)) gauge) = Q := by
    ext i j
    let x := coords.symm i
    let y := coords.symm j
    change star (gauge x) * M x y * gauge y = Q i j
    rw [literal,show coords x = i from coords.apply_symm_apply _,show coords y = j from coords.apply_symm_apply _]
    calc
      _ = (gauge x * star (gauge x)) * (gauge y * star (gauge y)) * Q i j := by ring
      _ = _ := by
          rw [Unitary.mul_star_self_of_mem (unitGauge x), Unitary.mul_star_self_of_mem (unitGauge y), one_mul, one_mul]
  have qHad := unphase.reindex coords coords
  rw [ungauged] at qHad
  let : Nonempty (Fin u) := ⟨x₀⟩
  let : Nonempty (Fin v) := ⟨y₀⟩
  have hHad := (hadamardFactors_of_unitaryKronecker F H (fun _ _ => unitOfRoot oddPrime.pos (rootO _ _))
    (fun _ _ => unitOfRoot dPositive (rootV _ _)) qHad).2
  have adjoint : Hᴴ = H := by
    ext i j
    exact (hermV (second i) (second j)).symm
  have hSquare : H ^ 2 = (v : ℂ) • (1 : Matrix (Fin v) (Fin v) ℂ) := by
    have gram := hHad.mul_conjTranspose
    rwa [adjoint,← pow_two,Fintype.card_fin] at gram
  have squareRead (i j : Fin q) : (M ^ 2) i j = gauge i * (Q ^ 2) (coords i) (coords j) * star (gauge j) := by
    rw [pow_two,pow_two,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
    apply Fintype.sum_equiv coords
    intro k
    rw [literal i k,literal k j]
    calc
      _ = (gauge k * star (gauge k)) *
          (gauge i * (Q (coords i) (coords k) * Q (coords k) (coords j)) * star (gauge j)) := by ring
      _ = _ := by rw [Unitary.mul_star_self_of_mem (unitGauge k),one_mul]
  have total : q = u*v := by simpa only [Fintype.card_fin,Fintype.card_prod] using Fintype.card_congr coords
  have bEven : Even v := by
    have product : Even (u*v) := total ▸ even
    rcases (Nat.even_mul.mp product) with uEven | vEven
    · exact ((Nat.not_even_iff_odd.mpr odd) uEven).elim
    · exact vEven
  have vPositive : 0 < v := (Nat.zero_le _).trans_lt y₀.isLt
  have vWide : 2 ≤ v := by obtain ⟨n,hn⟩ := bEven; omega
  let y : Fin v := ⟨0,vPositive⟩
  let z : Fin v := ⟨1,vWide⟩
  let i := coords.symm (x₀,y)
  let j := coords.symm (x₀,z)
  have apart : y ≠ z := by intro h; exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
  have atZero : (Q ^ 2) (x₀,y) (x₀,z) = 0 := by
    rw [show Q ^ 2 = (F ^ 2) ⊗ₖ (H ^ 2) by simp only [Q,pow_two,Matrix.mul_kronecker_mul],hSquare]
    simp only [Matrix.kronecker_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,ite_eq_right apart,mul_zero]
  have noSquare : (M ^ 2) i j = 0 := by
    rw [squareRead,show coords i = (x₀,y) from coords.apply_symm_apply _,
      show coords j = (x₀,z) from coords.apply_symm_apply _,atZero,mul_zero,zero_mul]
  let e := Nat.chineseRemainder coprime 1 2
  obtain ⟨c,_,covariance⟩ := action.square
  have value := covariance e.val e.property.1 e.property.2 i j
  rw [noSquare,mul_zero] at value
  have live : M i j ≠ 0 := nonzero_of_unitary (hadamard.apply_mem _ _)
  exact pow_ne_zero _ live value

end SymPlGH.TwoSorted

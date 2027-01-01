module

public import SymPlGH.Problem.Odd.OddComplexFieldBlocks
public import SymPlGH.Problem.Odd.OddFieldCyclotomicCovariance

/-!
# Galois read of a normalized odd-field block

The action is computed in the cyclotomic field of the selected
weighted kernel. The compared entries are its original complex
coordinates, independent of the ambient exact field presentation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators Matrix Cyclotomic

/-- The odd entry powers are symmetric, the two-primary powers
are Hermitian, and the action squaring the odd roots reads the
actual matrix square up to a single nonzero scalar. -/
structure OddFieldBlockActions {J : Type} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℂ) (dyadic prime : ℕ) : Prop where
  oddSymmetric : ∀ e, dyadic ∣ e → ∀ i j, M i j ^ e = M j i ^ e
  evenHermitian : ∀ e, prime ∣ e → ∀ i j, M i j ^ e = star (M j i ^ e)
  square : ∃ c : ℂ, c ≠ 0 ∧ ∀ e, e ≡ 1 [MOD dyadic] → e ≡ 2 [MOD prime] →
    ∀ i j, M i j ^ e = c * (M ^ 2) i j

private theorem map_eq_power_of_rootActions {K : Type} [Field K]
    (σ : K →+* K) (d p m e : ℕ) (coprime : d.Coprime p)
    (fix : ∀ x : K, x ^ d = 1 → σ x = x) (acts : ∀ x : K, x ^ p = 1 → σ x = x ^ m)
    (onDyadic : e ≡ 1 [MOD d]) (onOdd : e ≡ m [MOD p]) {x : K} (root : x ^ (d*p) = 1) :
    σ x = x ^ e := by
  let a := Nat.chineseRemainder coprime 1 0
  let b := Nat.chineseRemainder coprime 0 1
  have aRoot : (x ^ a.val) ^ d = 1 := by
    obtain ⟨k,h⟩ := Nat.modEq_zero_iff_dvd.mp a.property.2
    rw [h,← pow_mul,Nat.mul_comm (p*k) d,← Nat.mul_assoc,pow_mul,root,one_pow]
  have bRoot : (x ^ b.val) ^ p = 1 := by
    obtain ⟨k,h⟩ := Nat.modEq_zero_iff_dvd.mp b.property.1
    rw [h,← pow_mul,Nat.mul_comm (d*k) p,← Nat.mul_assoc,Nat.mul_comm p d,pow_mul,root,one_pow]
  have recombine : a.val + b.val ≡ 1 [MOD d*p] :=
    (Nat.modEq_and_modEq_iff_modEq_mul coprime).mp ⟨
      by simpa only [Nat.add_zero] using a.property.1.add b.property.1,
      by simpa only [Nat.zero_add] using a.property.2.add b.property.2⟩
  have split : x ^ a.val * x ^ b.val = x := by
    rw [← pow_add,pow_eq_pow_of_modEq recombine root,pow_one]
  calc
    σ x = σ (x ^ a.val) * σ (x ^ b.val) := by rw [← map_mul,split]
    _ = (x ^ a.val) ^ e * (x ^ b.val) ^ e := by
      rw [fix _ aRoot,acts _ bRoot,pow_eq_pow_of_modEq onDyadic aRoot,pow_one,
        pow_eq_pow_of_modEq onOdd bRoot]
    _ = x ^ e := by rw [← mul_pow,split]

set_option Elab.async false in
/-- Compute both Galois actions on the selected normalized block
using the same lifted forward table and original weight cells. -/
theorem oddFieldBlockActions_of_complexKernel
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (W : Matrix I I ℂ) (hadamard : W.IsHadamard) (t p : ℕ) (prime : p.Prime) (odd : Odd p)
    (roots : ∀ i j, W i j ^ (2 ^ t : ℕ) = 1)
    (w : I → ℂ) (wRoots : ∀ i, w i ^ p = 1) (B : Finset I)
    (closed : ∀ i j, i ∈ B → j ∉ B → weightedHadamardKernel W w i j = 0)
    (sumLive : (∑ i, w i) ≠ 0)
    (blockRoot : ∀ i j : B, normalizedWeightedKernelClass W w B i j ^ (2 ^ t * p : ℕ) = 1) :
    OddFieldBlockActions (normalizedWeightedKernelClass W w B) (2 ^ t) p := by
  let N := 2 ^ t * p
  have nPositive : 0 < N := Nat.mul_pos (by positivity) prime.pos
  let : NeZero N := ⟨nPositive.ne'⟩
  let : NeZero (N : ℚ) := ⟨Nat.cast_ne_zero.mpr nPositive.ne'⟩
  let K := CyclotomicField N ℚ
  let : IsCyclotomicExtension {N} ℚ K := CyclotomicField.isCyclotomicExtension N ℚ
  obtain ⟨embed,L,v,lRoots,vRoots,tableRead,weightRead⟩ := exists_cyclotomicWeightLift W t p prime.pos roots w wRoots
  have tableEq : (fun i j => embed (L i j) : Matrix I I ℂ) = W := funext fun i => funext (tableRead i)
  have weightEq : (fun i => embed (v i)) = w := funext weightRead
  let A := fieldWeightedHadamardKernel L (twoPowerConjugateTable L t) v
  let s : K := ∑ x, v x
  let M := normalizedWeightedKernelClass W w B
  have normal (i j : B) : embed (A i.val j.val / s) = M i j := by
    have cell := fieldWeightedHadamardKernel_embed L (twoPowerConjugateTable L t) embed W tableRead
      (fun a b => (twoPowerConjugateTable_embed L embed t lRoots a b).trans (congrArg star (tableRead a b))) v i.val
          j.val
    rw [weightEq] at cell
    have sumRead : embed s = ∑ k, w k := (map_sum embed _ _).trans (by simp only [weightRead])
    exact (map_div₀ embed _ _).trans (congrArg₂ (· / ·) cell sumRead)
  have exactRoot (i j : B) : (A i.val j.val / s) ^ N = 1 := by
    apply embed.injective
    rw [map_pow,normal,map_one]
    exact blockRoot i j
  obtain ⟨neg,fixNeg,actsNeg,readNeg⟩ := exists_oddCyclotomicNormalizedKernel_conjugateAction
    embed t p prime odd L lRoots v vRoots B
  have negRead (i j : B) : embed (neg (A i.val j.val / s)) = star (M j i) := by
    have h := readNeg i j
    rw [tableEq,weightEq] at h
    exact h
  have copTwo : (2 : ℕ).Coprime p := Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat
  have coprime : (2 ^ t : ℕ).Coprime p := copTwo.pow_left t
  have hHad : Matrix.IsHadamard (fun i j => embed (L i j) : Matrix I I ℂ) := tableEq.symm ▸ hadamard
  have hClosed (i j : I) (inside : i ∈ B) (outside : j ∉ B) :
      weightedHadamardKernel (fun x y => embed (L x y)) (fun x => embed (v x)) i j = 0 := by
    rw [tableEq,weightEq]
    exact closed i j inside outside
  have hLive : (∑ i, embed (v i)) ≠ 0 := by simpa only [weightRead] using sumLive
  obtain ⟨pos,fixPos,actsPos,readPos⟩ := exists_oddCyclotomicNormalizedKernel_powerAction
    embed t p prime odd 2 copTwo L lRoots v vRoots hHad B hClosed hLive
  let scale : ℂ := embed s ^ 2 / ((Fintype.card I : ℂ) * embed (pos s))
  have sLive : s ≠ 0 := (map_ne_zero embed).mp (by rw [map_sum]; exact hLive)
  have scaleLive : scale ≠ 0 := div_ne_zero (pow_ne_zero _ ((map_ne_zero embed).mpr sLive))
    (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) ((map_ne_zero embed).mpr (map_ne_zero pos |>.mpr sLive)))
  have powersRead (i j : B) (e : ℕ) : embed ((A i.val j.val / s) ^ e) = M i j ^ e :=
    (map_pow embed _ e).trans (congrArg (· ^ e) (normal i j))
  have negativePower (i j : B) (e : ℕ) :
      embed (neg ((A i.val j.val / s) ^ e)) = star (M j i ^ e) := by
    calc
      _ = (embed (neg (A i.val j.val / s))) ^ e :=
        (congrArg embed (map_pow neg _ e)).trans (map_pow embed _ e)
      _ = (star (M j i)) ^ e := congrArg (· ^ e) (negRead i j)
      _ = _ := (star_pow (M j i) e).symm
  refine ⟨?_,?_,⟨scale,scaleLive,?_⟩⟩
  · intro e divides i j
    let z := A i.val j.val / s
    have period : N ∣ e * p := Nat.mul_dvd_mul_right divides p
    have root : (z ^ e) ^ p = 1 := by
      rw [← pow_mul, pow_eq_pow_of_modEq period.modEq_zero_nat (exactRoot i j),pow_zero]
    have complexRoot : (embed (z ^ e)) ^ p = 1 :=
      (map_pow embed _ p).symm.trans ((congrArg embed root).trans (map_one embed))
    have action : embed (neg (z ^ e)) = star (embed (z ^ e)) :=
      (congrArg embed (actsNeg _ root)).trans ((map_pow embed _ _).trans
        (complex_pow_pred_eq_star_of_root prime.pos complexRoot))
    exact (powersRead i j e).symm.trans (star_injective (action.symm.trans (negativePower i j e)))
  · intro e divides i j
    let z := A i.val j.val / s
    have period : N ∣ e * (2 ^ t : ℕ) := by
      simpa only [N,Nat.mul_comm] using Nat.mul_dvd_mul_right divides (2 ^ t : ℕ)
    have root : (z ^ e) ^ (2 ^ t : ℕ) = 1 := by
      rw [← pow_mul, pow_eq_pow_of_modEq period.modEq_zero_nat (exactRoot i j),pow_zero]
    exact (powersRead i j e).symm.trans ((congrArg embed (fixNeg _ root)).symm.trans (negativePower i j e))
  · intro e eDyadic eOdd i j
    have value := readPos i j
    rw [tableEq,weightEq] at value
    simp only [Nat.reduceSub,pow_one] at value
    have action : pos (A i.val j.val / s) = (A i.val j.val / s) ^ e :=
      map_eq_power_of_rootActions pos.toRingHom _ _ _ e coprime fixPos actsPos eDyadic eOdd (exactRoot i j)
    exact (powersRead i j e).symm.trans ((congrArg embed action).symm.trans value)

end SymPlGH.TwoSorted

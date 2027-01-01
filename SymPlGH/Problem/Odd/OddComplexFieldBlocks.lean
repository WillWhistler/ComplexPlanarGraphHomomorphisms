module

public import SymPlGH.Problem.Odd.OddFieldCyclotomicBlocks
public import SymPlGH.Problem.Binary.BinaryFiniteType

/-!
# Cyclotomic blocks on the complex support chart

The restricted Hadamard and weight tables have the indicated root
orders in the original complex embedding. Those exact entries can
be read in the fixed cyclotomic field used by the odd-prime argument.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators Matrix Cyclotomic

variable {I : Type}

/-- A two-primary table and its odd-prime weights fit in one
cyclotomic field with the same chosen complex embedding. -/
theorem exists_cyclotomicWeightLift
    (W : Matrix I I ℂ) (t p : ℕ) (positivePrime : 0 < p)
    (roots : ∀ i j, W i j ^ (2 ^ t : ℕ) = 1)
    (w : I → ℂ) (wRoots : ∀ i, w i ^ p = 1) :
    let K := CyclotomicField (2 ^ t * p) ℚ
    ∃ (emb : K →+* ℂ) (L : Matrix I I K) (v : I → K),
      (∀ i j, L i j ^ (2 ^ t : ℕ) = 1) ∧ (∀ i, v i ^ p = 1) ∧
      (∀ i j, emb (L i j) = W i j) ∧ ∀ i, emb (v i) = w i := by
  let N := 2 ^ t * p
  have positive : 0 < N := Nat.mul_pos (by positivity) positivePrime
  let : NeZero N := NeZero.of_pos positive
  let : NeZero (N : ℚ) := ⟨Nat.cast_ne_zero.mpr positive.ne'⟩
  let K := CyclotomicField N ℚ
  let : IsCyclotomicExtension {N} ℚ K := CyclotomicField.isCyclotomicExtension N ℚ
  let emb : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let ζ := IsCyclotomicExtension.zeta N ℚ K
  have primitive : IsPrimitiveRoot ζ N := IsCyclotomicExtension.zeta_spec N ℚ K
  have liftRoot {n : ℕ} (divides : n ∣ N) (z : ℂ) (root : z ^ n = 1) :
      ∃ x : K, x ^ n = 1 ∧ emb x = z := by
    have bigRoot : z ^ N = 1 := orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_pow_eq_one root).trans divides)
    obtain ⟨k,_,read⟩ := (primitive.map_of_injective emb.injective).eq_pow_of_pow_eq_one bigRoot
    have entry : emb (ζ ^ k) = z := (map_pow emb ζ k).trans read
    refine ⟨ζ ^ k,emb.injective ?_,entry⟩
    rw [map_pow,entry,root,map_one]
  have liftTable (i j : I) : ∃ x : K, x ^ (2 ^ t : ℕ) = 1 ∧ emb x = W i j :=
    liftRoot (dvd_mul_right _ _) _ (roots i j)
  have liftWeight (i : I) : ∃ x : K, x ^ p = 1 ∧ emb x = w i :=
    liftRoot (dvd_mul_left _ _) _ (wRoots i)
  choose L lRoots tableRead using liftTable
  choose v vRoots weightRead using liftWeight
  exact ⟨emb,L,v,lRoots,vRoots,tableRead,weightRead⟩

variable [Fintype I] [DecidableEq I]

/-- Extract the even weighted blocks directly from an original
complex support chart and its two checked torsion tests. -/
theorem oddWeightedKernel_columnBlocks_of_complex
    (W : Matrix I I ℂ) (hadamard : W.IsHadamard) (t p : ℕ) (prime : p.Prime) (odd : Odd p)
    (roots : ∀ i j, W i j ^ (2 ^ t : ℕ) = 1)
    (w : I → ℂ) (wRoots : ∀ i, w i ^ p = 1) (variation : ∃ i j, w i ≠ w j)
    (first : let B := weightedHadamardKernel W w
      HasTorsionRatios (fun ij : I × I => B ij.1 ij.2))
    (second : let S := matrixSquaredModulus (weightedHadamardKernel W w)
      HasTorsionRatios (fun ij : I × I => (S * S) ij.1 ij.2)) :
    let T := weightedHadamardKernel W w
    ∃ k : ℕ, 0 < k ∧ Even k ∧ (∑ x, w x) ≠ 0 ∧
      (∀ i, (matrixRowSupport T i).card = k) ∧
      (∀ i j, T i j ≠ 0 ↔ matrixRowSupport T i = matrixRowSupport T j) ∧
      ∀ i, (normalizedWeightedKernelClass W w (matrixRowSupport T i)).IsHadamard ∧
        (∀ x : matrixRowSupport T i, normalizedWeightedKernelClass W w (matrixRowSupport T i) x x = 1) ∧
        ∀ x y : matrixRowSupport T i,
          normalizedWeightedKernelClass W w (matrixRowSupport T i) x y ^ (2 ^ t * p : ℕ) = 1 := by
  let N := 2 ^ t * p
  have positive : 0 < N := Nat.mul_pos (by positivity) prime.pos
  let : NeZero N := NeZero.of_pos positive
  let : NeZero (N : ℚ) := ⟨Nat.cast_ne_zero.mpr positive.ne'⟩
  let K := CyclotomicField N ℚ
  let : IsCyclotomicExtension {N} ℚ K := CyclotomicField.isCyclotomicExtension N ℚ
  obtain ⟨emb,L,v,lRoots,vRoots,tableRead,weightRead⟩ := exists_cyclotomicWeightLift W t p prime.pos roots w wRoots
  have tableEq : (fun i j => emb (L i j) : Matrix I I ℂ) = W := funext fun i => funext (tableRead i)
  have weightEq : (fun i => emb (v i)) = w := funext weightRead
  have lHad : Matrix.IsHadamard (fun i j => emb (L i j) : Matrix I I ℂ) :=
    tableEq.symm ▸ hadamard
  have varying : ∃ i j, v i ≠ v j := by
    obtain ⟨i,j,distinct⟩ := variation
    exact ⟨i,j,fun eq => distinct ((weightRead i).symm.trans ((congrArg emb eq).trans (weightRead j)))⟩
  let B := fieldWeightedHadamardKernel L (twoPowerConjugateTable L t) v
  have BRead (i j : I) : emb (B i j) = weightedHadamardKernel W w i j := by
    have conjugated (a b : I) : emb (twoPowerConjugateTable L t a b) = star (W a b) :=
      (twoPowerConjugateTable_embed L emb t lRoots a b).trans (congrArg star (tableRead a b))
    rw [← weightEq]
    exact fieldWeightedHadamardKernel_embed L (twoPowerConjugateTable L t) emb W tableRead conjugated v i j
  have firstLift (i j a b : I) (live : B i j ≠ 0) (other : B a b ≠ 0) :
      IsOfFinOrder (B i j / B a b) := by
    have liveC : weightedHadamardKernel W w i j ≠ 0 := (BRead i j) ▸ (map_ne_zero emb).mpr live
    have otherC : weightedHadamardKernel W w a b ≠ 0 := (BRead a b) ▸ (map_ne_zero emb).mpr other
    obtain ⟨k,pk,read⟩ := isOfFinOrder_iff_pow_eq_one.mp (first (i,j) (a,b) liveC otherC)
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k,pk,emb.injective ?_⟩
    rw [map_pow,map_div₀,BRead,BRead,map_one]
    exact read
  have secondLift :
      let S := matrixSquaredModulus (weightedHadamardKernel (fun i j => emb (L i j)) (fun i => emb (v i)))
      ∀ i j a b, (S * S) i j ≠ 0 → (S * S) a b ≠ 0 → IsOfFinOrder ((S * S) i j / (S * S) a b) := by
    dsimp only
    rw [tableEq,weightEq]
    exact fun i j a b => second (i,j) (a,b)
  have result := oddCyclotomicWeightedKernel_columnBlocks emb t p prime odd L lRoots v vRoots
    varying lHad firstLift secondLift
  dsimp only at result
  rw [tableEq,weightEq] at result
  exact result

end SymPlGH.TwoSorted

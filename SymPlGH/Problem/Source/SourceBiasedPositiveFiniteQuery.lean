/-
The algebraic argument follows the copied
`PlanarHom/BiasedPositiveReduction.lean`, adapted from
`planar-homomorphisms-lean` commit
`9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import SymPlGH.Problem.Source.SourceAppendedProductBatch
public import SymPlGH.Problem.Source.SourceDiagonalUnaryBatch
public import SymPlGH.Problem.Source.SourceGaugeMomentBatch
public import PlanarHom.BiasedPositiveReduction

/-!
# Costed biased Boolean reduction

A positive symmetric two-state interaction with unequal diagonal
entries and nonzero determinant reads the signed-NAND language. Every
stage is a certified planar finite-query reduction: loops expose the
diagonal unary, product interpolation supplies prime and negative
unaries, endpoint decoration supplies a binary factor, and fixed label
aliases retain the original language. The exact field remains fixed.
-/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.BiasedPositiveHardness
open Complexity Complexity.MixedCode FiniteLanguageAliases ProductCompatibility BiasedBinaryProductSeparation
open SymPlGH.Reduction.Exact
variable {K : Type} [Field K] [Algebra ℚ K] {dimension : ℕ}

/-- A specified prime and product-collision map supply the complete
source-paid signed-NAND to biased-factor reduction. -/
def reductionWithPrimeStructured
    (basis : Module.Basis (Fin dimension) ℚ K) (ι : K →+* ℝ)
    (B : Matrix Bool Bool K) (hs : ∀ i j, B i j = B j i)
    (hpos : ∀ i j, 0 < ι (B i j))
    (hbias : B false false ≠ B true true) (p : ℕ) (hp : p.Prime)
    (hmap : HasProductMaps
      (pairWeight (B false false) (B false true * (p : K))
        (B true true * (p : K)^2))
      (pairWeight (1 : K) 1 0)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 1))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid 1 1} =>
        totalEvaluation (fun _ : Fin 1 => nandFin)
          (fun _ : Fin 1 => negativeFin) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation (fun _ : Fin 1 => matrixFin B)
          (noUnary (Fin 2)) (fun _ => 1) g.val) := by
  letI : DecidableEq K := Classical.decEq K
  let M : Fin 1 → Matrix (Fin 2) (Fin 2) K := fun _ => matrixFin B
  let U0 : Fin 0 → Fin 2 → K := noUnary (Fin 2)
  let H : Fin 1 → Fin 2 → K := appendOne U0 (fun i => matrixFin B i i)
  let D : Fin 2 → K := primeUnary p
  let U1 : Fin 2 → Fin 2 → K := appendOne H D
  let U2 : Fin 3 → Fin 2 → K := appendOne U1 negativeFin
  have hnonzero (i : Fin 2) : matrixFin B i i ≠ 0 := by
    intro hz
    have h := hpos (finTwoEquiv i) (finTwoEquiv i)
    change 0 < ι (matrixFin B i i) at h
    rw [hz, map_zero] at h
    exact (lt_irrefl 0 h)
  have hh (i : Fin 2) : H 0 i = matrixFin B i i := by
    exact congrFun (appendOne_aux U0 (fun i => matrixFin B i i)) i
  have hhfun : H 0 =
      (fun i : Fin 2 => bitWeight (B false false) (B true true) (finTwoEquiv i)) :=
    funext (fun i => (hh i).trans (diagonal_eq B i))
  have hhd : HasProductMaps (H 0) D := by
    rw [hhfun]
    exact unary_product_maps_fin ι (B false false) (B true true)
      (hpos false false) (hpos true true) hbias (bitWeight 1 (p : K))
  have hhn : HasProductMaps (U1 (Fin.castAdd 1 (0 : Fin 1))) negativeFin := by
    change HasProductMaps (appendOne H D (Fin.castAdd 1 (0 : Fin 1))) negativeFin
    rw [appendOne_old, hhfun]
    exact unary_product_maps_fin ι (B false false) (B true true)
      (hpos false false) (hpos true true) hbias (negativeUnary (K:=K))
  let rH := diagonalUnaryAppendStructuredFiniteQuery basis M U0 (fun _ => 1) (0 : Fin 1)
  let rD := unaryAppendProductStructuredFiniteQuery basis M H (fun _ => 1) D (0 : Fin 1)
    (fun i hz => False.elim (hnonzero i ((hh i).symm.trans hz))) hhd
  let rN := unaryAppendProductStructuredFiniteQuery basis M U1 (fun _ => 1)
    negativeFin (Fin.castAdd 1 (0 : Fin 1))
    (fun i hz => False.elim (hnonzero i (by simpa only [U1, appendOne_old, hh] using hz))) hhn
  let P := PlanarHom.EndpointUnaryDecoration.decorated (matrixFin B) D
  let MP := appendOne M P
  let MN := appendOne M nandFin
  have hD (i : Fin 2) : U2 (Fin.castAdd 1 (Fin.last 1)) i = D i := by
    simp only [U2, U1, appendOne_old, appendOne_aux]
  let rP := PlanarHom.EndpointUnarySource.gaugeMomentStructuredFiniteQuery
    basis M U2 (fun _ => 1) (0 : Fin 1) (Fin.castAdd 1 (Fin.last 1))
    (Fin.castAdd 1 (Fin.last 1)) 0
  have rP' : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 2 3))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 3))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid 2 3} => totalEvaluation MP U2 (fun _ => 1) g.val)
      (fun g : {g : MixedCode // g.PlanarValid 1 3} => totalEvaluation M U2 (fun _ => 1) g.val) := by
    have hPfun : PlanarHom.EndpointUnarySource.unaryGauge (M 0)
        (U2 (Fin.castAdd 1 (Fin.last 1))) = P := by
      funext i j
      change U2 (Fin.castAdd 1 (Fin.last 1)) i * matrixFin B i j *
        U2 (Fin.castAdd 1 (Fin.last 1)) j = D i * matrixFin B i j * D j
      rw [hD i, hD j]
    simpa only [hPfun, MP, mul_one, pow_zero] using rP
  have hpK : (p : K) ≠ 0 := by
    intro hz
    have hh : (p : ℝ) = 0 := by simpa using congrArg ι hz
    exact hp.ne_zero (by exact_mod_cast hh)
  have hd (i : Fin 2) : D i ≠ 0 := by
    change (if finTwoEquiv i then (p : K) else 1) ≠ 0
    split
    · exact hpK
    · exact one_ne_zero
  have hP (i j : Fin 2) : P i j ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero (hd i)
      intro hz
      have h := hpos (finTwoEquiv i) (finTwoEquiv j)
      change 0 < ι (matrixFin B i j) at h
      rw [hz, map_zero] at h
      exact lt_irrefl _ h
    · exact hd j
  have hmaps : HasProductMaps
      (fun e : Fin 2 × Fin 2 => P e.1 e.2)
      (fun e => nandFin e.1 e.2) := by
    rw [nand_pair]
    change HasProductMaps (fun e : Fin 2 × Fin 2 =>
      PlanarHom.EndpointUnaryDecoration.decorated (matrixFin B) (primeUnary p) e.1 e.2) _
    rw [decorated_pair B hs p]
    exact binary_product_maps_fin _ _ _ _ _ _ hmap
  let rB := binaryProductStructuredFiniteQuery basis MP MN U2 (fun _ => 1) (Fin.last 1)
    (fun l hl => appendOne_eq_of_ne_aux M nandFin P l hl)
    (by simpa only [MP, appendOne_aux] using (fun i j hz => False.elim (hP i j hz)))
    (by simpa only [MP, MN, appendOne_aux] using hmaps)
  have rUseB : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 3))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 2 3))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid 1 3} =>
        totalEvaluation (fun _ : Fin 1 => nandFin) U2 (fun _ => 1) g.val)
      (fun g : {g : MixedCode // g.PlanarValid 2 3} =>
        totalEvaluation MN U2 (fun _ => 1) g.val) := by
    simpa only [MN, Function.comp_def, appendOne_aux] using
      binaryRelabelStructuredFiniteQuery basis (fun _ : Fin 1 => Fin.last 1) MN U2 (fun _ => 1)
  have rUseU : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 1))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 3))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid 1 1} =>
        totalEvaluation (fun _ : Fin 1 => nandFin) (fun _ : Fin 1 => negativeFin) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // g.PlanarValid 1 3} =>
        totalEvaluation (fun _ : Fin 1 => nandFin) U2 (fun _ => 1) g.val) := by
    simpa only [U2, Function.comp_def, appendOne_aux] using
      unaryRelabelStructuredFiniteQuery basis (fun _ : Fin 1 => Fin.last 2)
        (fun _ : Fin 1 => nandFin) U2 (fun _ => 1)
  exact rH.comp (rD.comp (rN.comp (rP'.comp (rB.comp (rUseB.comp rUseU)))))

/-- Every positive symmetric biased nonsingular Boolean interaction has a
costed reduction from the planar signed-NAND mixed language. -/
theorem biased_positive_structured
    [Module.Finite ℚ K]
    (basis : Module.Basis (Fin dimension) ℚ K) (ι : K →+* ℝ)
    (B : Matrix Bool Bool K) (hs : ∀ i j, B i j = B j i)
    (hpos : ∀ i j, 0 < ι (B i j))
    (hbias : B false false ≠ B true true)
    (hdet : B false false * B true true ≠ B false true ^ 2) :
    Nonempty (StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 1))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid 1 1} =>
        totalEvaluation (fun _ : Fin 1 => nandFin)
          (fun _ : Fin 1 => negativeFin) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation (fun _ : Fin 1 => matrixFin B)
          (noUnary (Fin 2)) (fun _ => 1) g.val)) := by
  obtain ⟨p, hp, hmap⟩ := exists_prime_product_maps ι
    (B false false) (B false true) (B true true)
    (hpos false false) (hpos false true) (hpos true true) hdet
  exact ⟨reductionWithPrimeStructured basis ι B hs hpos hbias p hp
    (hmap 1 1 0)⟩

end PlanarHom.BiasedPositiveHardness

module

public import SymPlGH.Paper.Section15PairsOfLoopsGramBanks
public import SymPlGH.Paper.Section15PairsOfLoopsLaws
public import SymPlGH.Paper.Section15LoopsSwapCross

@[expose] public section

/-!
# Lemma 15.66: the product of the pairs of loops is unchanged by the passage of `J` through itself

On the string `𝖢 𝖢` of the pairs, with `E_J` the projection of the pairs of loops, `v` the product of pairs and `c`
the passage of `𝖢 𝖢` through itself, the product `E_J v (E_J ⊗ E_J)` of `J` is unchanged when it is preceded by the
passage `(E_J ⊗ E_J) c (E_J ⊗ E_J)` of `J` through itself. For `J` (`b = true`) this is the Gram argument of
Lemma 15.66 with the four realisable Grams; for `J′` (`b = false`, the two letters of the doubled wire in the other
order) it is carried along `V = U ⊗ U`, which conjugates the projections, the products and the passages of the two
orders. Read through any isometry `ι` onto the range of `E_J`, the product `ι^* v (ι ⊗ ι)` (and every multiple of it)
is unchanged by the passage `(ι^* ⊗ ι^*) c (ι ⊗ ι)` of the object through itself.

* `loopPairSwap_cross_right`: `(V ⊗ 1) C(Z, T T) = C(Z, F F) (1 ⊗ V)`;
* `loopPairSwap_pairCross`: `(V ⊗ V) c_{TT} = c_{FF} (V ⊗ V)`;
* `pairsMulE_cross`: the law for `J` on `𝖢 𝖢`;
* `pairsMulCut_cross`: **the law for `J` and `J′` on `𝖢 𝖢`**;
* `pairsMul₀_cross`: **the law for `J` and `J′` read through an isometry onto the range** (with a scalar).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **A unitary conjugation keeps the self-passage law**: if `P v (P ⊗ P) ((P ⊗ P) χ (P ⊗ P)) = P v (P ⊗ P)`, the
same holds for `V P V^*`, `V v (V ⊗ V)^*` and `(V ⊗ V) χ (V ⊗ V)^*`, for an isometry `V`. -/
theorem conj_cut_cross {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (V : Matrix n' n ℂ) (h1 : Vᴴ * V = 1) (P : Matrix n n ℂ) (v : Matrix n (n × n) ℂ) (χ : Matrix (n × n) (n × n) ℂ)
    (h : P * v * (P ⊗ₖ P) * ((P ⊗ₖ P) * χ * (P ⊗ₖ P)) = P * v * (P ⊗ₖ P)) :
    (V * P * Vᴴ) * (V * v * (V ⊗ₖ V)ᴴ) * ((V * P * Vᴴ) ⊗ₖ (V * P * Vᴴ)) *
        (((V * P * Vᴴ) ⊗ₖ (V * P * Vᴴ)) * ((V ⊗ₖ V) * χ * (V ⊗ₖ V)ᴴ) * ((V * P * Vᴴ) ⊗ₖ (V * P * Vᴴ))) =
      (V * P * Vᴴ) * (V * v * (V ⊗ₖ V)ᴴ) * ((V * P * Vᴴ) ⊗ₖ (V * P * Vᴴ)) := by
  have hk : (V * P * Vᴴ) ⊗ₖ (V * P * Vᴴ) = (V ⊗ₖ V) * (P ⊗ₖ P) * (V ⊗ₖ V)ᴴ := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have hW : (V ⊗ₖ V)ᴴ * (V ⊗ₖ V) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, h1, Matrix.one_kronecker_one]
  have c1 : ∀ {k : Type} (Y : Matrix n k ℂ), Vᴴ * (V * Y) = Y := fun Y => by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have c2 : ∀ {k : Type} (Y : Matrix (n × n) k ℂ), (V ⊗ₖ V)ᴴ * ((V ⊗ₖ V) * Y) = Y := fun Y => by
    rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
  have h' : ∀ {k : Type} (Y : Matrix (n × n) k ℂ),
      P * (v * ((P ⊗ₖ P) * ((P ⊗ₖ P) * (χ * ((P ⊗ₖ P) * Y))))) = P * (v * ((P ⊗ₖ P) * Y)) := fun Y => by
    have e := congrArg (· * Y) h
    simp only [Matrix.mul_assoc] at e
    exact e
  rw [hk]
  simp only [Matrix.mul_assoc, c1, c2]
  rw [h']

section Swap

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **Naturality of the passage of a string through the pairs in the string passed**:
`(V ⊗ 1) C(Z, T T) = C(Z, F F) (1 ⊗ V)`, `V = U ⊗ U`. -/
theorem loopPairSwap_cross_right (Z : List FineLetter) :
    (loopPairSwap d ⊗ₖ (1 : Matrix (stringWire d Z) (stringWire d Z) ℂ)) * stringCross d Z (pairWord true) =
      stringCross d Z (pairWord false) * ((1 : Matrix (stringWire d Z) (stringWire d Z) ℂ) ⊗ₖ loopPairSwap d) := by
  set W := stringWireB d Z
  have hW := stringWireB_bothSides d Z
  have n1 : stringPass d W.pass (loopWord true ++ loopWord false) *
        (pairSwapFirst d ⊗ₖ (1 : Matrix (stringWire d Z) (stringWire d Z) ℂ)) =
      ((1 : Matrix (stringWire d Z) (stringWire d Z) ℂ) ⊗ₖ pairSwapFirst d) * stringPass d W.pass (pairWord false) :=
    letterSwapAt_natural false false (loopWord false) W.pass (fun i => (W.pass_blocks i).hermitian)
      (hW.1 false true (by decide)) []
  have n2 : stringPass d W.pass (pairWord true) *
        (pairSwapSecond d ⊗ₖ (1 : Matrix (stringWire d Z) (stringWire d Z) ℂ)) =
      ((1 : Matrix (stringWire d Z) (stringWire d Z) ℂ) ⊗ₖ pairSwapSecond d) *
        stringPass d W.pass (loopWord true ++ loopWord false) :=
    letterSwapAt_natural false false [] W.pass (fun i => (W.pass_blocks i).hermitian)
      (hW.1 false true (by decide)) (loopWord true)
  have eT : (stringCross d Z (pairWord true))ᴴ = stringPass d W.pass (pairWord true) :=
    (stringPass_wireB (pairWord true) Z).symm
  have eF : (stringCross d Z (pairWord false))ᴴ = stringPass d W.pass (pairWord false) :=
    (stringPass_wireB (pairWord false) Z).symm
  have n : (stringCross d Z (pairWord true))ᴴ *
        ((loopPairSwap d)ᴴ ⊗ₖ (1 : Matrix (stringWire d Z) (stringWire d Z) ℂ)) =
      ((1 : Matrix (stringWire d Z) (stringWire d Z) ℂ) ⊗ₖ (loopPairSwap d)ᴴ) *
        (stringCross d Z (pairWord false))ᴴ := by
    rw [eT, eF, ← letterSwap_pair]
    have e1 : (pairSwapSecond d * pairSwapFirst d) ⊗ₖ (1 : Matrix (stringWire d Z) (stringWire d Z) ℂ) =
        (pairSwapSecond d ⊗ₖ (1 : Matrix (stringWire d Z) (stringWire d Z) ℂ)) *
          (pairSwapFirst d ⊗ₖ (1 : Matrix (stringWire d Z) (stringWire d Z) ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have e2 : (1 : Matrix (stringWire d Z) (stringWire d Z) ℂ) ⊗ₖ (pairSwapSecond d * pairSwapFirst d) =
        ((1 : Matrix (stringWire d Z) (stringWire d Z) ℂ) ⊗ₖ pairSwapSecond d) *
          ((1 : Matrix (stringWire d Z) (stringWire d Z) ℂ) ⊗ₖ pairSwapFirst d) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [e1, e2, ← Matrix.mul_assoc, n2, Matrix.mul_assoc, n1, Matrix.mul_assoc]
  have h2 := congrArg Matrix.conjTranspose
    (kron_conj_cancel (loopPairSwap d) (loopPairSwap_iso d) (loopPairSwap_coiso d) _ _ n)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose] at h2
  exact kron_conj_cancel' (loopPairSwap d) (loopPairSwap_iso d) (loopPairSwap_coiso d) _ _ h2

/-- **The passage of `𝖢 𝖢` through itself, in the two orders of the letters of the doubled wire, is conjugate by
`V ⊗ V`**: `(V ⊗ V) c_{TT} = c_{FF} (V ⊗ V)`. -/
theorem loopPairSwap_pairCross :
    (loopPairSwap d ⊗ₖ loopPairSwap d) * stringCross d (pairWord true) (pairWord true) =
      stringCross d (pairWord false) (pairWord false) * (loopPairSwap d ⊗ₖ loopPairSwap d) := by
  have eU : loopPairSwap d ⊗ₖ loopPairSwap d =
      ((1 : Matrix (stringWire d (pairWord false)) (stringWire d (pairWord false)) ℂ) ⊗ₖ loopPairSwap d) *
        (loopPairSwap d ⊗ₖ (1 : Matrix (stringWire d (pairWord true)) (stringWire d (pairWord true)) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have eU' : loopPairSwap d ⊗ₖ loopPairSwap d =
      (loopPairSwap d ⊗ₖ (1 : Matrix (stringWire d (pairWord false)) (stringWire d (pairWord false)) ℂ)) *
        ((1 : Matrix (stringWire d (pairWord true)) (stringWire d (pairWord true)) ℂ) ⊗ₖ loopPairSwap d) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hB := loopPairSwap_cross_right d (pairWord true)
  have hA := loopPairSwap_cross_left d (pairWord false)
  rw [eU, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, ← eU', ← eU]

/-- `c_{FF} = (V ⊗ V) c_{TT} (V ⊗ V)^*`. -/
theorem pairCross_false_conj :
    stringCross d (pairWord false) (pairWord false) =
      (loopPairSwap d ⊗ₖ loopPairSwap d) * stringCross d (pairWord true) (pairWord true) *
        (loopPairSwap d ⊗ₖ loopPairSwap d)ᴴ := by
  have hu : (loopPairSwap d ⊗ₖ loopPairSwap d) * (loopPairSwap d ⊗ₖ loopPairSwap d)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, loopPairSwap_coiso, Matrix.one_kronecker_one]
  rw [loopPairSwap_pairCross, Matrix.mul_assoc, hu, Matrix.mul_one]

end Swap

section Law

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **Lemma 15.66 for `J` on `𝖢 𝖢`**: the product `E_J v (E_J ⊗ E_J)` of `J` is unchanged when it is preceded by the
passage `(E_J ⊗ E_J) c (E_J ⊗ E_J)` of `J` through itself. -/
theorem pairsMulE_cross : pairsMulE (d := d) * pairCrossJ (d := d) = pairsMulE (d := d) :=
  pairsMulJ_cross_of_bankMaps (pairGram_bankA d) (pairGram_bankB d) (pairGram_bankB₀ d) (pairGram_bankH d)

/-- The product of `J` on `𝖢 𝖢` is the product of pairs cut by the projection of the pairs of loops. -/
theorem pairsMulE_eq_pairsMulCut : pairsMulE (d := d) = pairsMulCut d true := rfl

/-- **Lemma 15.66 for `J` (`b = true`) and `J′` (`b = false`) on `𝖢 𝖢`**: the product `E v (E ⊗ E)` of the pairs
of loops is unchanged when it is preceded by the passage `(E ⊗ E) c (E ⊗ E)` of the object through itself, `E` the
projection of the pairs of loops and `c` the passage of the string of the pairs through itself. -/
theorem pairsMulCut_cross (b : Bool) :
    pairsMulCut d b * ((pairLoopsProj d b ⊗ₖ pairLoopsProj d b) * stringCross d (pairWord b) (pairWord b) *
      (pairLoopsProj d b ⊗ₖ pairLoopsProj d b)) = pairsMulCut d b := by
  cases b with
  | true => exact pairsMulE_cross d
  | false =>
      rw [pairsMulCut, loopPairSwap_pairLoopsProj, loopPairSwap_pairsMul, pairCross_false_conj]
      exact conj_cut_cross (loopPairSwap d) (loopPairSwap_iso d) _ _ _ (pairsMulE_cross d)

/-- **Lemma 15.66 for `J` and `J′`, read through an isometry onto the range**: for `ι^* ι = 1` and `ι ι^* = E`, every
multiple `s • ι^* v (ι ⊗ ι)` of the product is unchanged when it is preceded by the passage `(ι^* ⊗ ι^*) c (ι ⊗ ι)` of
the object through itself. -/
theorem pairsMul₀_cross_smul (b : Bool) {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {ι : Matrix (stringWire d (pairWord b)) Xo ℂ} (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = pairLoopsProj d b) (s : ℂ) :
    (s • pairsMul₀ d b ι) * ((ιᴴ ⊗ₖ ιᴴ) * stringCross d (pairWord b) (pairWord b) * (ι ⊗ₖ ι)) =
      s • pairsMul₀ d b ι :=
  compress_cross (pairLoopsProj d b) (pairsMul d b) (stringCross d (pairWord b) (pairWord b)) ι hι hp
    (pairsMulCut_cross d b) s

/-- **Lemma 15.66 for `J` and `J′`, read through an isometry onto the range**: `ι^* v (ι ⊗ ι)` is unchanged when it
is preceded by the passage `(ι^* ⊗ ι^*) c (ι ⊗ ι)` of the object through itself. -/
theorem pairsMul₀_cross (b : Bool) {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {ι : Matrix (stringWire d (pairWord b)) Xo ℂ} (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = pairLoopsProj d b) :
    pairsMul₀ d b ι * ((ιᴴ ⊗ₖ ιᴴ) * stringCross d (pairWord b) (pairWord b) * (ι ⊗ₖ ι)) = pairsMul₀ d b ι := by
  have h := pairsMul₀_cross_smul d b hι hp 1
  simpa only [one_smul] using h

end Law

end SymPlGH.Paper.Section15Steps

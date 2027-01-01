module

public import SymPlGH.Paper.Section15ConjPairsBundle
public import SymPlGH.Paper.Section15ConjFineMap

/-!
# Lemma 15.66: the product of `J′` is a map of `𝔉₀` with the conjugate passages

The product `v′ = v̄` of pairs of the second structure of piece labels `J′ = J̄` is composed of `cp*`, of the conjugate
`ū` of the passage of Step 1, of passages of Step 1 and of the anchored projection of `J′` (Lemma 15.66): on the
juxtaposed string `𝖢 𝖢 𝖢 𝖢` the product of pairs is the passage of the first pair through the letter after it,
followed by the two products of `𝖢`; conjugated, the two products become `m̄ = (cp* ⊗ cp*)(1 ⊗ ū ⊗ 1)`, and the
passage of the pair, which lies in the part of grade zero, is fixed by conjugation ((15.conjpass)). So the product of
`J′`, read through its inclusion `ῑ`, is the compression of a map of `FineMapC`.

* `strMul_entryConj`, `conjLoopMulJ_fineMapC`: `m̄` on the string `𝖢 𝖢` is a map of `FineMapC`;
* `pairPassing_regroup`, `entryConj_pairsMulG1_mul_juxt`: the conjugate passage of the first pair through the letter
  after it agrees with the passage on pairs of grade zero;
* `FineMapC.of_eqC`, `F0MapC.of_rawC`: compressions of maps of `FineMapC` between objects of grade zero;
* `conjPairsMul₀_compress`: the product of `J′` read through `ῑ` is the compression of `m̄ ⊗ m̄` after the passage;
* `conjPairsBundle_mul_F0C`: **the product of `J′` is a nonzero multiple of a map of `F0MapC`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Strings

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

local notation "PW" => stringWire d (pairWord true)
local notation "LW" => stringWire d (loopWord true)

/-- The product `cp*` of a side is real. -/
theorem strMul_entryConj (b : Bool) : entryConj (strMul d b) = strMul d b := by
  ext x y
  simp only [entryConj, Matrix.map_apply, strMul, Matrix.of_apply]
  split_ifs <;> simp

theorem pairPassingSplit_fst_fst (x : stringWire d (pairWord true ++ pairWord true)) :
    (pairPassingSplit d true x).1.1 = (stringAppendEquiv d (pairWord true) (pairWord true) x).1 := by
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, ⟨⟩⟩ := x
  rfl

theorem pairSplit_pairPassingSplit (x : stringWire d (pairWord true ++ pairWord true)) :
    pairSplit d true (stringAppendEquiv d (pairWord true) (pairWord true) x).2 =
      ((pairPassingSplit d true x).1.2, (pairPassingSplit d true x).2) := by
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, ⟨⟩⟩ := x
  rfl

/-- **The regrouping of `𝖢 𝖢 𝖢 𝖢` before the passage**: a map `A` on the first pair, read as a pair, a letter and a
letter, is `A ⊗ 1` on two pairs. -/
theorem pairPassing_regroup (A : Matrix PW PW ℂ) :
    ((A ⊗ₖ (1 : Matrix LW LW ℂ)) ⊗ₖ (1 : Matrix LW LW ℂ)).submatrix (pairPassingSplit d true)
        (pairPassingSplit d true) =
      (A ⊗ₖ (1 : Matrix PW PW ℂ)).submatrix (stringAppendEquiv d (pairWord true) (pairWord true))
        (stringAppendEquiv d (pairWord true) (pairWord true)) := by
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, pairPassingSplit_fst_fst]
  rw [mul_assoc]
  congr 1
  have e : (stringAppendEquiv d (pairWord true) (pairWord true) x).2 =
      (stringAppendEquiv d (pairWord true) (pairWord true) y).2 ↔
      (pairPassingSplit d true x).1.2 = (pairPassingSplit d true y).1.2 ∧
        (pairPassingSplit d true x).2 = (pairPassingSplit d true y).2 := by
    rw [← (pairSplit d true).apply_eq_iff_eq, pairSplit_pairPassingSplit, pairSplit_pairPassingSplit,
      Prod.mk.injEq]
  rw [Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h1 : (pairPassingSplit d true x).1.2 = (pairPassingSplit d true y).1.2
  · by_cases h2 : (pairPassingSplit d true x).2 = (pairPassingSplit d true y).2
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (e.2 ⟨h1, h2⟩), one_mul]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 (e.1 h).2), mul_zero]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (e.1 h).1), zero_mul]

/-- **(15.conjpass) for the passage of the first pair through the letter after it**: on two pairs whose first pair
lies in the part of grade zero, the conjugate passage is the passage of Step 1. -/
theorem entryConj_pairsMulG1_mul_juxt {Xo : Type} [Fintype Xo] [DecidableEq Xo] (ι : Matrix PW Xo ℂ)
    (hP : gradeZeroProj d (pairWord true) * ι = ι) :
    entryConj (pairsMulG1 d true) * (ι ⊗ₖ ι).submatrix (stringAppendEquiv d (pairWord true) (pairWord true)) id =
      pairsMulG1 d true * (ι ⊗ₖ ι).submatrix (stringAppendEquiv d (pairWord true) (pairWord true)) id := by
  set Pz := gradeZeroProj d (pairWord true)
  have hJ : (ι ⊗ₖ ι).submatrix (stringAppendEquiv d (pairWord true) (pairWord true)) id =
      ((Pz ⊗ₖ (1 : Matrix LW LW ℂ)) ⊗ₖ (1 : Matrix LW LW ℂ)).submatrix (pairPassingSplit d true)
        (pairPassingSplit d true) *
        (ι ⊗ₖ ι).submatrix (stringAppendEquiv d (pairWord true) (pairWord true)) id := by
    rw [pairPassing_regroup, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, hP, Matrix.one_mul]
  have hX := stringCrossOf_conj_gradeZero d (pairWord true) (loopWord true)
  have hG : entryConj (pairsMulG1 d true) * ((Pz ⊗ₖ (1 : Matrix LW LW ℂ)) ⊗ₖ (1 : Matrix LW LW ℂ)).submatrix
        (pairPassingSplit d true) (pairPassingSplit d true) =
      pairsMulG1 d true * ((Pz ⊗ₖ (1 : Matrix LW LW ℂ)) ⊗ₖ (1 : Matrix LW LW ℂ)).submatrix
        (pairPassingSplit d true) (pairPassingSplit d true) := by
    rw [pairsMulG1_eq, entryConj_submatrix, entryConj_kronecker, entryConj_one, stringCross_eq_stringCrossOf,
      entryConj_stringCrossOf, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, hX]
  rw [hJ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hG]

/-- The conjugate of the product of pairs on `𝖢 𝖢 𝖢 𝖢` is `m̄ ⊗ m̄` after the conjugate passage of the first pair. -/
theorem entryConj_pairsMulJ :
    entryConj (pairsMulJ d true) = entryConj (pairsMulG2 d true) * entryConj (pairsMulG1 d true) := by
  rw [← pairsMulG_eq, entryConj_mul]

/-- **The product of `J′` read through `ῑ` is the compression of `m̄ ⊗ m̄` after the passage of Step 1**, for an
isometry onto a range in the part of grade zero. -/
theorem conjPairsMul₀_compress {Xo : Type} [Fintype Xo] [DecidableEq Xo] (ι : Matrix PW Xo ℂ)
    (hP : gradeZeroProj d (pairWord true) * ι = ι) :
    ιᴴ * (entryConj (pairsMulG2 d true) * pairsMulG1 d true) *
        (ι ⊗ₖ ι).submatrix (stringAppendEquiv d (pairWord true) (pairWord true)) id =
      conjPairsMul₀ d ι := by
  have hc : ιᴴ * entryConj (pairsMulJ d true) *
      (ι ⊗ₖ ι).submatrix (stringAppendEquiv d (pairWord true) (pairWord true)) id = conjPairsMul₀ d ι := by
    rw [pairsMulJ, entryConj_submatrix, Matrix.mul_assoc, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
      ← Matrix.mul_assoc]
    rfl
  rw [← hc, entryConj_pairsMulJ, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    entryConj_pairsMulG1_mul_juxt d ι hP]

end Strings

section Fine

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

/-- A map of `FineMapC` equal to another matrix is that matrix. -/
theorem FineMapC.of_eqC {W W' : List FineLetter} {g g' : Matrix (stringWire d W') (stringWire d W) ℂ}
    (hg : FineMapC M d sort pc FP W W' g) (e : g = g') : FineMapC M d sort pc FP W W' g' := e ▸ hg

/-- `μ ⊗ μ` on `F_b F_b F_{!b} F_{!b}` is real. -/
theorem loopMulG2_entryConj (b : Bool) : entryConj (loopMulG2 d b) = loopMulG2 d b := by
  unfold loopMulG2
  rw [entryConj_submatrix, entryConj_kronecker, strMul_entryConj, strMul_entryConj]

/-- **`m̄` on the string `𝖢 𝖢` is a map of `FineMapC`**: `(cp* ⊗ cp*)(1 ⊗ ū ⊗ 1)`. -/
theorem conjLoopMulJ_fineMapC (b : Bool) :
    FineMapC M d sort pc FP (loopWord b ++ loopWord b) (loopWord b) (entryConj (loopMulJ d b)) := by
  have e1 : entryConj (loopMulG1 d b) =
      ((1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ) ⊗ₖ
        (((strPass d (!b) b).map (starRingEnd ℂ) ⊗ₖ
            (1 : Matrix (stringWire d [(!b, false)]) (stringWire d [(!b, false)]) ℂ)).submatrix
          (stringAppendEquiv d [(b, false), (!b, false)] [(!b, false)])
          (stringAppendEquiv d [(!b, false), (b, false)] [(!b, false)]))).submatrix
        (stringAppendEquiv d [(b, false)] ([(b, false), (!b, false)] ++ [(!b, false)]))
        (stringAppendEquiv d [(b, false)] ([(!b, false), (b, false)] ++ [(!b, false)])) := by
    unfold loopMulG1
    rw [entryConj_submatrix, entryConj_kronecker, entryConj_one, entryConj_submatrix, entryConj_kronecker,
      entryConj_one]
    rfl
  have e : entryConj (loopMulJ d b) = loopMulG2 d b * entryConj (loopMulG1 d b) := by
    rw [← loopMulG_eq, entryConj_mul, loopMulG2_entryConj]
  rw [e, e1]
  exact FineMapC.comp (FineMapC.juxt (FineMapC.id [(b, false)])
      (FineMapC.juxt (FineMapC.passConj (!b) b) (FineMapC.id [(!b, false)])))
    (FineMapC.juxt (FineMapC.mul b) (FineMapC.mul (!b)))

/-- **`m̄ ⊗ m̄` after the passage of the first pair through the letter after it is a map of `FineMapC`.** -/
theorem conjPairsMulG_fineMapC :
    FineMapC M d sort pc FP (pairWord true ++ pairWord true) (pairWord true)
      (entryConj (pairsMulG2 d true) * pairsMulG1 d true) := by
  have h1' := FineMap.juxt (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP)
    (fineMap_crossX (pairWord true) (loopWord true)) (FineMap.id (loopWord true))
  have h1 : FineMap M d sort pc FP (pairWord true ++ pairWord true) (pairWord true ++ pairWord true)
      (pairsMulG1 d true) := h1'
  have h2' := FineMapC.juxt (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP)
    (conjLoopMulJ_fineMapC true) (conjLoopMulJ_fineMapC true)
  have e2 : entryConj (pairsMulG2 d true) =
      (entryConj (loopMulJ d true) ⊗ₖ entryConj (loopMulJ d true)).submatrix
        (stringAppendEquiv d (loopWord true) (loopWord true))
        (stringAppendEquiv d (pairWord true) (pairWord true)) := by
    unfold pairsMulG2
    rw [entryConj_submatrix, entryConj_kronecker]
  have h2 : FineMapC M d sort pc FP (pairWord true ++ pairWord true) (pairWord true)
      (entryConj (pairsMulG2 d true)) := by
    rw [e2]; exact h2'
  exact FineMapC.comp (FineMapC.ofFineMap h1) h2

/-- **A map `ι'^* g ι` between objects of grade zero, for a map `g` of `FineMapC` between their strings, is a map of
`F0MapC`**: `g` cut by the projections onto the two objects carries the one range into the other. -/
theorem F0MapC.of_rawC (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (X X' : GradeZeroRange M d sort pc FP) {g : Matrix (stringWire d X'.word) (stringWire d X.word) ℂ}
    (hg : FineMapC M d sort pc FP X.word X'.word g) : F0MapC X X' (X'.inclᴴ * g * X.incl) := by
  have hE := FineMapC.ofFineMap (X.fineMap_proj xfer conj keep)
  have hE' := FineMapC.ofFineMap (X'.fineMap_proj xfer conj keep)
  have iE : (X.incl * X.inclᴴ) * (X.incl * X.inclᴴ) = X.incl * X.inclᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc X.inclᴴ, X.iso, Matrix.one_mul]
  have iE' : (X'.incl * X'.inclᴴ) * (X'.incl * X'.inclᴴ) = X'.incl * X'.inclᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc X'.inclᴴ, X'.iso, Matrix.one_mul]
  refine ⟨(X'.incl * X'.inclᴴ) * (g * (X.incl * X.inclᴴ)), (hE.comp hg).comp hE', ?_, ?_⟩
  · rw [Matrix.mul_assoc (X'.incl * X'.inclᴴ), Matrix.mul_assoc g, iE,
      ← Matrix.mul_assoc (X'.incl * X'.inclᴴ) (X'.incl * X'.inclᴴ), iE']
  · simp only [Matrix.mul_assoc]
    rw [X.iso, Matrix.mul_one, ← Matrix.mul_assoc X'.inclᴴ X'.incl, X'.iso, Matrix.one_mul]

end Fine

section Bundles

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- **The product of `J′` is a nonzero multiple of a map of `F0MapC`** (Lemma 15.66): `c^{1/2} m′ = ῑ^* v̄ (ῑ ⊗ ῑ)`
is the compression of `m̄ ⊗ m̄` after the passage of the first pair through the letter after it. -/
theorem conjPairsBundle_mul_F0C (hpc : IsPlace M bundleSort pc) :
    ∃ c : ℂ, c ≠ 0 ∧ F0MapC ((conjPairsBundle M xfer roots conj keep positive d hpc).juxt
      (conjPairsBundle M xfer roots conj keep positive d hpc)).X
      (conjPairsBundle M xfer roots conj keep positive d hpc).X
      (c • conjPairsBundleMul M xfer roots conj keep positive d hpc) := by
  set s : ℂ := (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true) : ℝ) : ℂ)) with hs
  have hs0 : s ≠ 0 := pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc true
  have hsr : star s = s := by rw [hs, Complex.star_def, Complex.conj_ofReal]
  refine ⟨s, hs0, ?_⟩
  let ι : Matrix (stringWire d (pairWord true)) (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.Xo ℂ :=
    (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl
  have hf := ((conjPairsBundle M xfer roots conj keep positive d hpc).X).range_facts xfer conj keep
  have hiso : (entryConj ι)ᴴ * entryConj ι = 1 :=
    entryConj_iso_of (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.iso
  have h3 : gradeZeroProj d (pairWord true) * (entryConj ι * (entryConj ι)ᴴ) = entryConj ι * (entryConj ι)ᴴ :=
    hf.2.2.1
  have hP : gradeZeroProj d (pairWord true) * entryConj ι = entryConj ι := by
    calc gradeZeroProj d (pairWord true) * entryConj ι
        = gradeZeroProj d (pairWord true) * (entryConj ι * (entryConj ι)ᴴ) * entryConj ι := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hiso, Matrix.mul_one]
      _ = entryConj ι := by rw [h3, Matrix.mul_assoc, hiso, Matrix.mul_one]
  have h := F0MapC.of_rawC xfer conj keep ((conjPairsBundle M xfer roots conj keep positive d hpc).juxt
      (conjPairsBundle M xfer roots conj keep positive d hpc)).X
    (conjPairsBundle M xfer roots conj keep positive d hpc).X (conjPairsMulG_fineMapC (M := M) (d := d))
  refine (congrArg _ ?_).mpr h
  show s • entryConj (s⁻¹ • pairsMul₀ d true ι) =
    (entryConj ι)ᴴ * (entryConj (pairsMulG2 d true) * pairsMulG1 d true) *
      (entryConj ι ⊗ₖ entryConj ι).submatrix (stringAppendEquiv d (pairWord true) (pairWord true)) id
  rw [conjPairsMul₀_compress d (entryConj ι) hP, conjPairsMul₀_eq, entryConj_entryConj, entryConj_smul, star_inv₀,
    hsr, smul_smul, mul_inv_cancel₀ hs0, one_smul]

end Bundles

end SymPlGH.Paper.Section15Steps

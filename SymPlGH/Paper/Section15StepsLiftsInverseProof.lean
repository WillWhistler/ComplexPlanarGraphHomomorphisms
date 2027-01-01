module

public import SymPlGH.Paper.Section15StepsLiftsInverseAssembly
public import SymPlGH.Paper.Section15StepsLiftsInverseRange
public import SymPlGH.Paper.Section15StepsLiftsInversePadded
public import SymPlGH.Paper.Section15CutsFiniteTest
public import SymPlGH.Paper.Section15GradeZeroOnes

/-!
# Section 15.11, Lemma 15.48 ((10d)): the two passages are inverse to each other

The object `partRange X'` of the part of grade zero of the string of `X'`, lifted at `c'`, contains the vector `𝟙`;
for it `c_{Y,X} c_{X,Y} = 1` by the padded passages agreeing (`liftCross_padGen_agree`, `liftCross_inverse_of_padded`),
and the object `X'` is the range of a projection on it (`liftCross_inverse_of_range`, with the lift of the
inclusion).

* `partRange`: the part of grade zero of the string of an object, as an object.
* `F0Map_partRange_incl`, `realOf_partRange_incl`: the inclusion of an object into the part of grade zero of its
  string, and the realisations.
* `liftCross_inverse`: **Lemma 15.48** (`liftCross_inverse_statement`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Part
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

/-- **The part of grade zero of the string of an object, as an object of grade zero.** -/
abbrev partRange (X : GradeZeroRange M d sort pc FP) : GradeZeroRange M d sort pc FP where
  word := X.word
  Xo := Fin (SymPlGH.Decision.Spaces.Pair.isoRank X.part.P)
  incl := SymPlGH.Decision.Spaces.Pair.isoMat X.part.P
  iso := (SymPlGH.Decision.Spaces.Pair.isoMat_spec X.part.herm X.part.idem).1
  part := X.part
  admitted := Or.inl (SymPlGH.Decision.Spaces.Pair.isoMat_spec X.part.herm X.part.idem).2

theorem partRange_proj (X : GradeZeroRange M d sort pc FP) :
    (partRange X).incl * (partRange X).inclᴴ = X.part.P :=
  (SymPlGH.Decision.Spaces.Pair.isoMat_spec X.part.herm X.part.idem).2

/-- The part of grade zero fixes the inclusion of the object. -/
theorem part_mul_incl (X : GradeZeroRange M d sort pc FP) : X.part.P * X.incl = X.incl := by
  rcases X.admitted with h | ⟨h, -⟩
  · rw [← h, Matrix.mul_assoc, X.iso, Matrix.mul_one]
  · calc X.part.P * X.incl = X.part.P * (X.incl * (X.inclᴴ * X.incl)) := by rw [X.iso, Matrix.mul_one]
      _ = X.part.P * (X.incl * X.inclᴴ) * X.incl := by simp only [Matrix.mul_assoc]
      _ = X.incl := by rw [h, Matrix.mul_assoc, X.iso, Matrix.mul_one]

/-- **The inclusion of an object into the part of grade zero of its string is a map of `𝔉₀`.** -/
theorem F0Map_partRange_incl (X : GradeZeroRange M d sort pc FP) :
    F0Map X (partRange X) ((partRange X).inclᴴ * X.incl) := by
  rcases X.admitted with h | ⟨h, hr, hk⟩
  · refine ⟨1, FineMap.id X.word, ?_, by rw [Matrix.mul_one]⟩
    show 1 * (X.incl * X.inclᴴ) = ((partRange X).incl * (partRange X).inclᴴ) * 1
    rw [partRange_proj, h, Matrix.one_mul, Matrix.mul_one]
  · have hh : (X.incl * X.inclᴴ)ᴴ = X.incl * X.inclᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hi : X.incl * X.inclᴴ * (X.incl * X.inclᴴ) = X.incl * X.inclᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc X.inclᴴ, X.iso, Matrix.one_mul]
    refine ⟨X.incl * X.inclᴴ, FineMap.objProj X.word X.part _ hh hi h hr hk, ?_, ?_⟩
    · show (X.incl * X.inclᴴ) * (X.incl * X.inclᴴ) = ((partRange X).incl * (partRange X).inclᴴ) * (X.incl * X.inclᴴ)
      rw [partRange_proj, h, Matrix.mul_assoc, ← Matrix.mul_assoc X.inclᴴ, X.iso, Matrix.one_mul]
    · show (partRange X).inclᴴ * X.incl = (partRange X).inclᴴ * (X.incl * X.inclᴴ) * X.incl
      rw [Matrix.mul_assoc, Matrix.mul_assoc, X.iso, Matrix.mul_one]

/-- The identity is a map of `𝔉₀`. -/
theorem F0Map_one (X : GradeZeroRange M d sort pc FP) : F0Map X X 1 :=
  ⟨1, FineMap.id X.word, by rw [Matrix.one_mul, Matrix.mul_one], by rw [Matrix.mul_one, X.iso]⟩

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- **The encoding carries a lifted map**: for a lift `f^♮` of `f : X → X'` whose adjoint lifts `f^*`,
`A_{X'} f^♮ = (1 ⊗ f ⊗ 1) A_X`. -/
theorem liftEncoding_mul_lift {Xo Xo' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo']
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    {cX' : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo') (Xo' × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (pc := pc) Xo cX) (Y' : PlaceLift (pc := pc) Xo' cX') (f : Matrix Xo' Xo ℂ)
    (fl : Matrix Y'.Λ.L Y.Λ.L ℂ) (h : IsLiftOf Y' Y fᴴ flᴴ) :
    liftEncoding Y' * fl = ((1 : Matrix Gh Gh ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix Gm Gm ℂ))) * liftEncoding Y := by
  have k := congrArg conjTranspose h.2.1
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose] at k
  ext ⟨hh, x', m'⟩ x
  have e : ∀ m, ∑ l, (Y'.Λ.φ)ᴴ (x', m') (m, l) * fl l x = ∑ x₂, f x' x₂ * (Y.Λ.φ)ᴴ (x₂, m') (m, x) := by
    intro m
    have k' := congrFun (congrFun k (x', m')) (m, x)
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite,
      ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at k'
    rw [← k']
  have lhs : (liftEncoding Y' * fl) (hh, (x', m')) x =
      ∑ m, capVec M sort pc (hh, m) * ∑ l, (Y'.Λ.φ)ᴴ (x', m') (m, l) * fl l x := by
    simp only [liftEncoding, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have rhs : (((1 : Matrix Gh Gh ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix Gm Gm ℂ))) * liftEncoding Y) (hh, (x', m')) x =
      ∑ x₂, f x' x₂ * ∑ m, capVec M sort pc (hh, m) * (Y.Λ.φ)ᴴ (x₂, m') (m, x) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero, liftEncoding, Matrix.of_apply]
  rw [lhs, rhs]
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The realisation of an object is that of the part of grade zero of its string, after the lifted inclusion**:
`ρ_{X} = ρ_{P_X} ι^♮`. -/
theorem realOf_partRange_incl (hpc : IsPlace M sort pc) (J : Readout M d sort) (X : GradeZeroRange M d sort pc FP)
    (Y : Lifted X) (Yp : Lifted (partRange X)) (il : Matrix Yp.Λ.L Y.Λ.L ℂ)
    (hil : IsLiftOf Y Yp ((partRange X).inclᴴ * X.incl) il) :
    realOf J Yp * il = realOf J Y := by
  have hA := liftEncoding_mul_lift Y Yp ((partRange X).inclᴴ * X.incl) il (isLiftOf_conjTranspose hpc hil)
  unfold realOf
  rw [Matrix.mul_assoc, hA, ← Matrix.mul_assoc, Matrix.mul_assoc (J (partRange X).word),
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc,
    partRange_proj, part_mul_incl]

end Part

section Final
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  {N : ℕ} (sort : Fin (N + 1) → Bool)
  {d : FineCodeData M.X S.charts.right S.charts.left}
  {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}

include xfer roots conj keep in
/-- **Lemma 15.48 ((10d) The two passages are inverse to each other)**: `c_{Y,X} c_{X,Y} = 1` on
`X^♮ ⊗_𝒩 Y^♮`, for objects `X`, `Y` of grade zero lifted at the places `c`, `c'`, with the realisations read out of
their strings. The lifts of the strings, of the letters with their products and units, of the part of grade zero
`P_Y` of the string of `Y` (an object containing `𝟙`), and the laws (L1), (L2), (L4) and (10b), (10c) of these lifts
are the data of the construction (Lemmas 15.43, 15.46, 15.47, 15.50). -/
theorem liftCross_inverse (positive : 0 < q) (lxfer : LocalToFine D period M.X hl hr)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    {FPc' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' T}
    (hSH : Corner.FinePassesSeedHost M d sort pc FPc)
    {J : Readout M d sort} {ν : List FineLetter → ℝ} {J' : Readout M d sort} {ν' : List FineLetter → ℝ}
    (Ys : ∀ L : List FineLetter, LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => FPc (padded T)) L)
    (hprod : ∀ L L', ∃ U, IsProductLift (Ys L) (Ys L') (Ys (L ++ L')) (stringJuxt d L L') U)
    (hunique : ∀ L L' f, FineMap M d sort pc (fun T => FPc (padded T)) L L' f → ∃! fl, IsLiftOf (Ys L) (Ys L') f fl)
    (hadj : ∀ L L' f fl, FineMap M d sort pc (fun T => FPc (padded T)) L L' f → IsLiftOf (Ys L) (Ys L') f fl →
      IsLiftOf (Ys L') (Ys L) fᴴ flᴴ)
    (hcomp : ∀ L L' L'' f g fl gl, FineMap M d sort pc (fun T => FPc (padded T)) L L' f →
      FineMap M d sort pc (fun T => FPc (padded T)) L' L'' g →
      IsLiftOf (Ys L) (Ys L') f fl → IsLiftOf (Ys L') (Ys L'') g gl → IsLiftOf (Ys L) (Ys L'') (g * f) (gl * fl))
    (hul : ∀ b, ∃ u, IsLiftedVector (Ys [(b, false)]) (fun _ => 1) u)
    (hR0 : ∀ b, liftPassage_empty_statement (Ys [(b, false)]))
    (hpadR : ∀ b, PaddingsRealised M sort (d := d) (Ys [(b, false)]) 1 (realOfString J (Ys [(b, false)])) (ν [(b, false)]))
    {X : GradeZeroRange M d sort pc (fun T => FPc (padded T))} (Y₁ : Lifted X) (hL4₁ : rule_L4 Y₁)
    (il : Matrix (Ys X.word).Λ.L Y₁.Λ.L ℂ)
    (hil : IsLiftOf Y₁ (Ys X.word) X.incl il) (hrange : realisation_range_statement FPc Y₁ (Ys X.word) il J ν)
    {X' : GradeZeroRange M d sort pc' (fun T => FPc' (padded T))} (Y₂ : Lifted X')
    (Yp : Lifted (partRange X')) (hL1p : rule_L1 Yp) (hL4p : rule_L4 Yp) (hL2 : rule_L2 Y₂ Yp) (hL2' : rule_L2 Y₂ Y₂)
    (Ys' : ∀ L : List FineLetter, LiftedString (M := M) (d := d) (sort := sort) (pc := pc')
      (FP := fun T => FPc' (padded T)) L)
    (ilp : Matrix (Ys' X'.word).Λ.L Yp.Λ.L ℂ) (hilp : IsLiftOf Yp (Ys' X'.word) (partRange X').incl ilp)
    (hrangep : realisation_range_statement FPc' Yp (Ys' X'.word) ilp J' ν')
    (il₂ : Matrix (Ys' X'.word).Λ.L Y₂.Λ.L ℂ) (hil₂ : IsLiftOf Y₂ (Ys' X'.word) X'.incl il₂)
    (hrange₂ : realisation_range_statement FPc' Y₂ (Ys' X'.word) il₂ J' ν')
    (huYp : ∃ uY, IsLiftedVector Yp ((partRange X').inclᴴ *ᵥ fun _ => 1) uY)
    (hYpp : PassagesRealised Yp (wordLen X'.word) (realOf J' Yp) (ν' X'.word))
    (hsingle : ∀ b U μl ul, liftCross_single_statement Yp b (Ys [(b, false)]) (Ys [(b, false), (b, false)]) U μl ul
      (realOfString J (Ys [(b, false)])) (ν [(b, false)]))
    (hunitP : ∀ b, LiftPassesUnchanged (Ys [(b, false)]) (realPow (wordLen X'.word))
      (realUnitPow M sort pc' (wordLen X'.word))) :
    liftCross_inverse_statement FPc FPc' Y₁ Y₂ J J' ν ν' := by
  intro hpc hpc' hJ hJ'
  -- the part of grade zero contains `𝟙`
  have h1p : ((partRange X').incl * (partRange X').inclᴴ) *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
    rw [partRange_proj, X'.part.eq]; exact gradeZeroProj_ones d X'.word
  -- `c_{Y,X} c_{X,Y} = 1` for the part of grade zero
  have hpad := liftCross_padGen_agree M xfer roots conj keep sort positive lxfer hpc hpc' hSH hJ hJ' Ys hprod hunique
    hadj hcomp hul hR0 hpadR X Y₁ il hil hrange (partRange X') Yp hL1p hL4p Ys' ilp hilp hrangep h1p huYp hYpp
    hsingle hunitP
  obtain ⟨-, hURp, -⟩ := hrangep hpc' hJ' hilp
  obtain ⟨-, hURX, -⟩ := hrange hpc hJ hil
  have hsym := liftCross_inverse_of_padded hpc Y₁ Yp hL4p (wordLen X'.word) (realOf J' Yp) (ν' X'.word) hURp.1
    (wordLen X.word) (realOf J Y₁) (ν X.word) hURX.1 hpad
  -- the lifted inclusion of `Y` into the part of grade zero
  obtain ⟨ilY, hilY, -⟩ := hL2.1 _ (F0Map_partRange_incl X')
  have hilA := hL2.2.1 _ _ (F0Map_partRange_incl X') hilY
  have hjj : ((partRange X').inclᴴ * X'.incl)ᴴ * ((partRange X').inclᴴ * X'.incl) = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (partRange X').incl,
      partRange_proj, part_mul_incl, X'.iso]
  have hiso : ilYᴴ * ilY = 1 := by
    have hc := isLiftOf_comp hilY hilA
    rw [hjj] at hc
    obtain ⟨fl, -, huniq⟩ := hL2'.1 1 (F0Map_one X')
    exact (huniq _ hc).trans (huniq _ (isLiftOf_one Y₂)).symm
  have hcomm := hL2.2.2 _ _ (F0Map_partRange_incl X') hilY
  have hreal := realOf_partRange_incl hpc' J' X' Y₂ Yp ilY hilY
  obtain ⟨-, hUR₂, -⟩ := hrange₂ hpc' hJ' hil₂
  have hρ' : IsRealisation Y₂ (wordLen X'.word) (realOf J' Yp * ilY) (ν' X'.word) := by rw [hreal]; exact hUR₂.1
  have h := liftCross_inverse_of_range Y₁ Yp Y₂ hL4₁ ilY hiso hilY.1 hcomm (wordLen X'.word) (realOf J' Yp)
    (ν' X'.word) hURp.1.2.1 hρ' (wordLen X.word) (realOf J Y₁) (ν X.word) hsym
  rw [hreal] at h
  exact h

end Final

end SymPlGH.Paper.Section15Steps

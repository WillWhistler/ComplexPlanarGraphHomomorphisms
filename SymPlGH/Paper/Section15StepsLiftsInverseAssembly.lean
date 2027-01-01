module

public import SymPlGH.Paper.Section15StepsLiftsInverseWays
public import SymPlGH.Paper.Section15StepsLiftsSecondWayString
public import SymPlGH.Paper.Section15StepsShoreChartsKinds

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.48 ((10d)): the padded passages agree, from the two ways

The wire `T_Y⁺` with the first way (the passages `FPc` of Lemma 15.39), the wire `Z` realised in `T_Y⁺` with the second
way, and the map `Q_Z` between them: the map rule and the projection rule (with `U = 1`, by the transparent vector
`ρ_Y⁺ 𝔱`), the second way carried into `T_Y⁺`, and the second way of `X` read as the padding of `c_{Y,X}^*` give
`padGen(R_{X,T_Y} (1 ⊗ E)) = padGen(ν⁻¹ (ρ_Y ⊗ 1) c_{Y,X}^* (1 ⊗ ρ_Y^*))`.

* `stringPass_zOp_fix`: a string of passages on a range is fixed by the range on the left once cut on the right.
* `fine_transparent_of_cut`: a vector of the returning string transparent for the cut passage of a letter is
  transparent for the passage of the fine wire.
* `unitRealisation_of_string`: a realisation that carries the lifted unit to a multiple of the realised units.
* `liftCross_padGen_agree`.
-/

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

section Strings

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  {Tw : Type} [Fintype Tw] [DecidableEq Tw]

/-- **A string of passages on the range of `Q` is fixed by `Q` on the left once cut by `Q` on the right**, block by
block. -/
theorem stringPass_block_fix (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) (Q : Matrix Tw Tw ℂ)
    (hQ : Q * Q = Q) (hc : ∀ b a x, Q * passageBlock (c b) a x = passageBlock (c b) a x)
    (hch : ∀ b a x, (passageBlock (c b) a x)ᴴ = passageBlock (c b) a x) :
    ∀ (L : List FineLetter) (a x : stringWire d L),
      Q * passageBlock (stringPass d c L) a x * Q = passageBlock (stringPass d c L) a x * Q
  | [], a, x => by
      have e : passageBlock (stringPass d c []) a x = 1 := by
        ext u v
        simp [passageBlock, stringPass, Matrix.one_apply]
      rw [e, Matrix.mul_one, Matrix.one_mul, hQ]
  | l :: L, a, x => by
      have hl : Q * passageBlock (letterPass d c l) a.1 x.1 = passageBlock (letterPass d c l) a.1 x.1 := by
        unfold letterPass
        split_ifs
        · rw [passageBlock_letterPassDual, hch]; exact hc _ _ _
        · exact hc _ _ _
      show Q * passageBlock (successiveCablePassage (letterPass d c l) (stringPass d c L)) (a.1, a.2) (x.1, x.2) * Q =
        passageBlock (successiveCablePassage (letterPass d c l) (stringPass d c L)) (a.1, a.2) (x.1, x.2) * Q
      rw [passageBlock_successiveCablePassage, ← Matrix.mul_assoc, hl]

/-- The matrix form of `stringPass_block_fix`: `(Q ⊗ 1) c_L (1 ⊗ Q) = c_L (1 ⊗ Q)`. -/
theorem stringPass_zOp_fix (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) (Q : Matrix Tw Tw ℂ)
    (hQ : Q * Q = Q) (hc : ∀ b a x, Q * passageBlock (c b) a x = passageBlock (c b) a x)
    (hch : ∀ b a x, (passageBlock (c b) a x)ᴴ = passageBlock (c b) a x) (L : List FineLetter) :
    (Q ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) * stringPass d c L *
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Q) =
      stringPass d c L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Q) := by
  have h := stringPass_block_fix d c Q hQ hc hch L
  ext ⟨t, a⟩ ⟨x, t'⟩
  have e := congrFun (congrFun (h a x) t) t'
  simp only [passageBlock, Matrix.mul_apply] at e
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, ite_mul,
    mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [← e]

end Strings

section Letters
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **A vector of the returning string transparent for the cut passage of a letter is transparent for the passage of
the fine wire.** -/
theorem fine_transparent_of_cut (T : List Bool) (b : Bool) (v : G × strType q (padded T) → ℂ)
    (hv : returning (shoreKindCharts M) sort pc (padded T) *ᵥ v = v)
    (h : Transparent (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T [(b, false)]) v) :
    Transparent (finePassOf (FP T) b) v := by
  intro a c
  have k := h ((letterEquiv b).symm a) ((letterEquiv b).symm c)
  unfold cutStringThrough at k
  rw [passageBlock_mul_kron_one, ← Matrix.mulVec_mulVec, hv] at k
  have e2 : passageBlock (stringThrough M d sort pc FP T [(b, false)]) ((letterEquiv b).symm a)
      ((letterEquiv b).symm c) =
      passageBlock (letterPass d (paddedFinePass M d sort pc FP T) (b, false)) a c *
        passageBlock (stringPass d (paddedFinePass M d sort pc FP T) []) () () := rfl
  have e3 : passageBlock (stringPass d (paddedFinePass M d sort pc FP T) []) () () = 1 := by
    ext u v
    simp [passageBlock, stringPass, Matrix.one_apply]
  have e4 : letterPass d (paddedFinePass M d sort pc FP T) (b, false) = finePassOf (FP T) b := by
    simp [letterPass]
  rw [e2, e3, Matrix.mul_one, e4] at k
  rw [k]
  simp only [(letterEquiv b).symm.injective.eq_iff]

/-- **A realisation that carries the lifted vector to a positive multiple of the realised units carries it to the
realised units cut by its range** (15.realunit). -/
theorem unitRealisation_of_mul {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (pc := pc) Xo cX) (v : Xo → ℂ) (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ)
    (hρ : IsRealisation Y n ρ ν)
    (hu : ∀ u, IsLiftedVector Y v u → ∃ c : ℝ, 0 < c ∧ ρ * u = (c : ℂ) • realUnitPow M sort pc n) :
    IsUnitRealisation Y v n ρ ν := by
  refine ⟨hρ, fun u hu' => ?_⟩
  obtain ⟨c, hc, e⟩ := hu u hu'
  refine ⟨c, hc, ?_⟩
  have hν : (ν : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hρ.1
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hc
  have hU : realUnitPow M sort pc n = (c : ℂ)⁻¹ • (ρ * u) := by
    rw [e, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  rw [hU, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ρᴴ, hρ.2.1, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, smul_smul, smul_smul, smul_smul, mul_inv_cancel₀ hc0, one_mul,
    inv_mul_cancel₀ hν, one_smul]

end Letters

section Assembly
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

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

include xfer roots conj keep in
/-- **Lemma 15.48 ((10d)), the padded passages agree**: for an object `X` of grade zero lifted at the place `c` and the
part `Y` of grade zero of a string, lifted at `c'`, with the realisations read out of their strings, the two paddings
of Lemma 15.48 agree, `padGen(R_{X,T_Y} (1 ⊗ E)) = padGen(ν⁻¹ (ρ_Y ⊗ 1) c_{Y,X}^* (1 ⊗ ρ_Y^*))`. The proof compares
the two ways of passing the wire `Z` by the map rule. -/
theorem liftCross_padGen_agree (positive : 0 < q) (lxfer : LocalToFine D period M.X hl hr)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    {FPc' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' T}
    (hpc : IsPlace M sort pc) (hpc' : IsPlace M sort pc')
    (hSH : Corner.FinePassesSeedHost M d sort pc FPc)
    {J : Readout M d sort} {ν : List FineLetter → ℝ} (hJ : StringReadout FPc J ν)
    {J' : Readout M d sort} {ν' : List FineLetter → ℝ} (hJ' : StringReadout FPc' J' ν')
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
    (X : GradeZeroRange M d sort pc (fun T => FPc (padded T))) (Y₁ : Lifted X) (il : Matrix (Ys X.word).Λ.L Y₁.Λ.L ℂ)
    (hil : IsLiftOf Y₁ (Ys X.word) X.incl il) (hrange : realisation_range_statement FPc Y₁ (Ys X.word) il J ν)
    (X' : GradeZeroRange M d sort pc' (fun T => FPc' (padded T))) (Y : Lifted X') (hL1 : rule_L1 Y) (hL4 : rule_L4 Y)
    (Ys' : ∀ L : List FineLetter, LiftedString (M := M) (d := d) (sort := sort) (pc := pc')
      (FP := fun T => FPc' (padded T)) L)
    (il' : Matrix (Ys' X'.word).Λ.L Y.Λ.L ℂ) (hil' : IsLiftOf Y (Ys' X'.word) X'.incl il')
    (hrange' : realisation_range_statement FPc' Y (Ys' X'.word) il' J' ν')
    (hX'1 : (X'.incl * X'.inclᴴ) *ᵥ (fun _ => 1) = fun _ => 1)
    (huY : ∃ uY, IsLiftedVector Y (X'.inclᴴ *ᵥ fun _ => 1) uY)
    (hYp : PassagesRealised Y (wordLen X'.word) (realOf J' Y) (ν' X'.word))
    (hsingle : ∀ b U μl ul, liftCross_single_statement Y b (Ys [(b, false)]) (Ys [(b, false), (b, false)]) U μl ul
      (realOfString J (Ys [(b, false)])) (ν [(b, false)]))
    (hunitP : ∀ b, LiftPassesUnchanged (Ys [(b, false)]) (realPow (wordLen X'.word))
      (realUnitPow M sort pc' (wordLen X'.word))) :
    padGen (padConc (shoreKindCharts M) sort (realPow (wordLen X'.word))) Y₁.Λ.ψ Y₁.Λ.φ
        (Y₁.R (realPow (wordLen X'.word)) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ
          ((ν' X'.word : ℂ)⁻¹ • (realOf J' Y * (realOf J' Y)ᴴ)))) =
      padGen (padConc (shoreKindCharts M) sort (realPow (wordLen X'.word))) Y₁.Λ.ψ Y₁.Λ.φ
        ((ν' X'.word : ℂ)⁻¹ • ((realOf J' Y ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) *
          (liftCross Y Y₁ (wordLen X.word) (realOf J Y₁) (ν X.word))ᴴ *
          ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ (realOf J' Y)ᴴ))) := by
  -- the realisation of `Y`
  obtain ⟨-, hUR, hcont⟩ := hrange' hpc' hJ' hil'
  have hρ := hUR.1
  obtain ⟨uY, huY⟩ := huY
  obtain ⟨κ, hκ, hρu⟩ := hcont hX'1 uY huY
  haveI : Nonempty (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) := by
    obtain ⟨⟨g, t⟩, -⟩ : ∃ p, ((FPc [true, false]).seed : _ → ℂ) p ≠ 0 := by
      by_contra h; push_neg at h; exact (FPc [true, false]).seed_ne (funext h)
    exact ⟨(g, (t.2.1, ()))⟩
  have huY0 := liftedUnit_ne_zero (d := d) hpc' Y uY huY hX'1
  -- the letters
  have hreal : ∀ b, IsUnitRealisation (Ys [(b, false)]) (fun _ => 1) 1 (realOfString J (Ys [(b, false)]))
      (ν [(b, false)]) := fun b =>
    unitRealisation_of_mul _ _ 1 _ _ (hJ.1.1 [(b, false)] (Ys [(b, false)])).1
      (hJ.1.1 [(b, false)] (Ys [(b, false)])).2
  obtain ⟨UL, hUL⟩ := hprod [(false, false)] [(false, false)]
  obtain ⟨UR, hUR'⟩ := hprod [(true, false)] [(true, false)]
  obtain ⟨μL, hμL, -⟩ := hunique _ _ _ (FineMap.mul false)
  obtain ⟨μR, hμR, -⟩ := hunique _ _ _ (FineMap.mul true)
  obtain ⟨uL, huL⟩ := hul false
  obtain ⟨uR, huR⟩ := hul true
  let WL : SecondWayLetter M sort (FP := fun T => FPc (padded T)) Y false :=
    ⟨Ys [(false, false)], Ys [(false, false), (false, false)], UL, μL, uL, realOfString J (Ys [(false, false)]),
      ν [(false, false)], hsingle false UL μL uL, hreal false, hUL, hμL, huL, hR0 false, hpadR false⟩
  let WR : SecondWayLetter M sort (FP := fun T => FPc (padded T)) Y true :=
    ⟨Ys [(true, false)], Ys [(true, false), (true, false)], UR, μR, uR, realOfString J (Ys [(true, false)]),
      ν [(true, false)], hsingle true UR μR uR, hreal true, hUR', hμR, huR, hR0 true, hpadR true⟩
  -- (7d)
  have h7 : ∀ b, Transparent (finePassOf ((fun T => FPc (padded T)) []) b) (hostUnit M sort pc) := by
    intro b; cases b
    · exact hSH.2.2.2.2.1
    · exact hSH.2.2.2.2.2
  -- the seed
  have hne := secondSeed_ne hpc Y false WL.Pw WL.P2 WL.U WL.μl WL.ul WL.ρP WL.νP WL.single WL.real WL.prod WL.lift
    WL.unit WL.empty (h7 false) uY huY huY0 (wordLen X'.word) (realOf J' Y) (ν' X'.word) hρ
  -- the two wires
  let W₂ := secondWay M xfer roots conj keep sort positive hpc Y (wordLen X'.word) (realOf J' Y) (ν' X'.word) hρ hYp
    WL WR h7 uY huY hne
  obtain ⟨hlf, hrf, hcent⟩ := isPlace_facts hpc
  let W₁ := (FPc (padded (realPow (wordLen X'.word)))).toOn
    (kindList_returning_realisable M xfer roots conj keep sort positive hpc (padded (realPow (wordLen X'.word))))
    (returning_herm_of hpc _) (returning_idem_of hpc _)
    (fun η => returning_comm (shoreKindCharts M) sort pc _ hcent η)
  have hW₁ : ∀ b, finePassOfOn W₁ b = finePassOf (FPc (padded (realPow (wordLen X'.word)))) b := by
    intro b; cases b <;> rfl
  have hW₂ : ∀ b, finePassOfOn W₂ b = secondPass Y (wordLen X'.word) (realOf J' Y) (ν' X'.word) b (Ys [(b, false)])
      (realOfString J (Ys [(b, false)])) (ν [(b, false)]) := by
    intro b; cases b <;> rfl
  -- the transparent vector `ρ_Y⁺ 𝔱`
  have hQv := secondSeed_mem (pc := pc) hpc Y (wordLen X'.word) (realOf J' Y) (ν' X'.word) hρ uY
  have h_rq := zRange_below hpc Y.Λ.bim (realPow (wordLen X'.word)) (realOf J' Y) (ν' X'.word)
  have hQh := zRange_herm hpc Y.Λ.bim (realPow (wordLen X'.word)) (realOf J' Y) (ν' X'.word)
  have hQR : zRange M sort pc Y.Λ.bim (realPow (wordLen X'.word)) (realOf J' Y) (ν' X'.word) *
      returning (shoreKindCharts M) sort pc (padded (realPow (wordLen X'.word))) =
      zRange M sort pc Y.Λ.bim (realPow (wordLen X'.word)) (realOf J' Y) (ν' X'.word) := by
    have k := congrArg conjTranspose h_rq
    rwa [conjTranspose_mul, hQh, returning_herm_of hpc] at k
  have hRv : returning (shoreKindCharts M) sort pc (padded (realPow (wordLen X'.word))) *ᵥ
      secondSeed (pc := pc) Y (wordLen X'.word) (realOf J' Y) uY = secondSeed (pc := pc) Y (wordLen X'.word) (realOf J' Y) uY := by
    rw [← hQv, Matrix.mulVec_mulVec, h_rq]
  -- first way: the letters pass `ρ_Y u_Y = κ U` unchanged
  have hgr : ∀ η, realOf J' Y * uY * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen X'.word))) η * (realOf J' Y * uY) := by
    intro η
    rw [Matrix.mul_assoc, (huY.1 η).2, ← Matrix.mul_assoc, (hρ.2.2.1 η).2, Matrix.mul_assoc]
  have hpassg : ∀ b, LiftPassesUnchanged (Ys [(b, false)]) (realPow (wordLen X'.word)) (realOf J' Y * uY) := by
    intro b
    have k := hunitP b
    unfold LiftPassesUnchanged at k ⊢
    rw [hρu, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, k, Matrix.smul_kronecker, Matrix.smul_mul,
      Matrix.smul_mul]
  have hseedeq : secondSeed (pc := pc) Y (wordLen X'.word) (realOf J' Y) uY =
      padConc (shoreKindCharts M) sort (realPow (wordLen X'.word)) *ᵥ
        ((((1 : Matrix Gm Gm ℂ) ⊗ₖ (realOf J' Y * uY * (emptyIns (M := M) (sort := sort) (q := q))ᴴ)) ⊗ₖ
          (1 : Matrix Gh Gh ℂ)) *ᵥ ((padConc (shoreKindCharts M) sort [])ᴴ *ᵥ hostUnit M sort pc)) := by
    unfold secondSeed zSeed realPad
    simp only [Matrix.mulVec_mulVec]
    congr 1
    simp only [← Matrix.mul_assoc]
    congr 1
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  have hvt1 : ∀ b, Transparent (finePassOf (FPc (padded (realPow (wordLen X'.word)))) b)
      (secondSeed (pc := pc) Y (wordLen X'.word) (realOf J' Y) uY) := by
    intro b
    refine fine_transparent_of_cut (FP := fun T => FPc (padded T)) _ b _ hRv ?_
    rw [hseedeq]
    exact cutString_transparent_of_passes hpc (Ys [(b, false)]) _ _ hgr (hpassg b) (hR0 b)
      (cutLetter_host_transparent hpc b (h7 b))
  -- the two map rules
  have hQreal := W₂.Q_real
  have hne' : zRange M sort pc Y.Λ.bim (realPow (wordLen X'.word)) (realOf J' Y) (ν' X'.word) *ᵥ
      secondSeed (pc := pc) Y (wordLen X'.word) (realOf J' Y) uY ≠ 0 := by rw [hQv]; exact hne
  have hvt1' : ∀ b, Transparent (finePassOfOn W₁ b) (secondSeed (pc := pc) Y (wordLen X'.word) (realOf J' Y) uY) :=
    fun b => by rw [hW₁]; exact hvt1 b
  have hvt1Q : ∀ b, Transparent (finePassOfOn W₁ b)
      (zRange M sort pc Y.Λ.bim (realPow (wordLen X'.word)) (realOf J' Y) (ν' X'.word) *ᵥ
        secondSeed (pc := pc) Y (wordLen X'.word) (realOf J' Y) uY) := fun b => by rw [hQv]; exact hvt1' b
  have hvt2 : ∀ b, Transparent (finePassOfOn W₂ b)
      (zRange M sort pc Y.Λ.bim (realPow (wordLen X'.word)) (realOf J' Y) (ν' X'.word) *ᵥ
        secondSeed (pc := pc) Y (wordLen X'.word) (realOf J' Y) uY) := by
    intro b; rw [hQv]; cases b
    · exact W₂.seed_transparentL
    · exact W₂.seed_transparentR
  have hproj := string_map_rule_unit lxfer W₁ W₁ _ hQreal
    (by rw [Matrix.mul_assoc, hQR, h_rq]) X.word X.part _ hRv hvt1' hvt1Q hne'
  have hmap := string_map_rule_unit lxfer W₁ W₂ _ hQreal
    (by rw [Matrix.mul_assoc, hQR, W₂.Q_idem]) X.word X.part _ hRv hvt1' hvt2 hne'
  have eW₁ : finePassOfOn W₁ = finePassOf (FPc (padded (realPow (wordLen X'.word)))) := funext hW₁
  rw [eW₁] at hproj hmap
  -- the second way on `Z` is a passage on the range of `Π_Z`
  have hon : ∀ b, PassageOnRange (zOp M sort pc Y.Λ.bim) (letterSecondPass Y Ys J ν b) := by
    intro b; cases b
    · exact secondPassZ_onRange hpc Y false WL.Pw WL.P2 WL.U WL.μl WL.ul WL.ρP WL.νP WL.single WL.real WL.prod
        WL.lift WL.unit
    · exact secondPassZ_onRange hpc Y true WR.Pw WR.P2 WR.U WR.μl WR.ul WR.ρP WR.νP WR.single WR.real WR.prod
        WR.lift WR.unit
  have hon₂ : ∀ b, PassageOnRange (zRange M sort pc Y.Λ.bim (realPow (wordLen X'.word)) (realOf J' Y) (ν' X'.word))
      (finePassOfOn W₂ b) := finePassOfOn_onRange W₂
  -- the second way carried into `T_Y⁺`
  have hcarry := stringPass_intertwine d (finePassOfOn W₂) (letterSecondPass Y Ys J ν)
    (realPad M sort (realPow (wordLen X'.word)) (realOf J' Y) * zLegs M sort pc Y.Λ.L)
    (fun b => by rw [hW₂]; exact secondPass_carry hpc Y b (Ys [(b, false)]) _ _ _ _ _ hρ (hon b))
    (fun b a x => (hon₂ b).block_herm' a x) (fun b a x => (hon b).block_herm' a x) X.word
  -- the second way of `X` is the padding of `c_{Y,X}^*` (C)
  have hobj := secondWay_object hpc hJ Y hL1 hL4 Ys hprod hunique hadj hcomp hon X Y₁ il hil hrange
  have hfix : (zOp M sort pc Y.Λ.bim ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) *
      secondPassRaw Y₁.Λ (liftCross Y Y₁ (wordLen X.word) (realOf J Y₁) (ν X.word)) =
      secondPassRaw Y₁.Λ (liftCross Y Y₁ (wordLen X.word) (realOf J Y₁) (ν X.word)) := by
    have hz := stringPass_zOp_fix d (letterSecondPass Y Ys J ν) (zOp M sort pc Y.Λ.bim) (zOp_idem hpc Y.Λ.bim)
      (fun b a x => ((hon b).2.2.1 a x).2) (fun b a x => (hon b).block_herm' a x) X.word
    rw [← hobj]
    have k1 : (zOp M sort pc Y.Λ.bim ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) *
        ((1 : Matrix ((Gm × Y.Λ.L) × Gh) ((Gm × Y.Λ.L) × Gh) ℂ) ⊗ₖ X.inclᴴ) =
        ((1 : Matrix ((Gm × Y.Λ.L) × Gh) ((Gm × Y.Λ.L) × Gh) ℂ) ⊗ₖ X.inclᴴ) *
          (zOp M sort pc Y.Λ.bim ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one]
    have k2 : (X.incl ⊗ₖ (1 : Matrix ((Gm × Y.Λ.L) × Gh) ((Gm × Y.Λ.L) × Gh) ℂ)) *
        ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ zOp M sort pc Y.Λ.bim) =
        ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ zOp M sort pc Y.Λ.bim) *
          (X.incl ⊗ₖ (1 : Matrix ((Gm × Y.Λ.L) × Gh) ((Gm × Y.Λ.L) × Gh) ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one]
    have hz' : ∀ {Z' : Type} (W : Matrix (stringWire d X.word × ((Gm × Y.Λ.L) × Gh)) Z' ℂ),
        (zOp M sort pc Y.Λ.bim ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) *
          (stringPass d (letterSecondPass Y Ys J ν) X.word *
            (((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ zOp M sort pc Y.Λ.bim) * W)) =
        stringPass d (letterSecondPass Y Ys J ν) X.word *
          (((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ zOp M sort pc Y.Λ.bim) * W) := by
      intro Z' W
      have := congrArg (· * W) hz
      simpa only [Matrix.mul_assoc] using this
    simp only [Matrix.mul_assoc]
    rw [k2, ← Matrix.mul_assoc (zOp M sort pc Y.Λ.bim ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)), k1, Matrix.mul_assoc, hz']
  -- `P ι = ι`
  have hPincl : X.part.P * X.incl = X.incl := by
    rcases X.admitted with h | ⟨h, -⟩
    · rw [← h, Matrix.mul_assoc, X.iso, Matrix.mul_one]
    · calc X.part.P * X.incl = X.part.P * (X.incl * (X.inclᴴ * X.incl)) := by rw [X.iso, Matrix.mul_one]
        _ = X.part.P * (X.incl * X.inclᴴ) * X.incl := by simp only [Matrix.mul_assoc]
        _ = X.incl := by rw [h, Matrix.mul_assoc, X.iso, Matrix.mul_one]
  exact padGen_eq_of_ways hpc Y₁ Y (wordLen X'.word) (realOf J' Y) (ν' X'.word) hρ _ (finePassOfOn W₂)
    (letterSecondPass Y Ys J ν) hPincl hproj hmap hcarry hobj hfix

end Assembly

end SymPlGH.Paper.Section15Steps

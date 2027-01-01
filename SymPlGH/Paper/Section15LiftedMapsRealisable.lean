module

public import SymPlGH.Paper.Section15StepsLiftsRangeRealisationsHolds
public import SymPlGH.Paper.Section15StepsLiftsRealisableProjectionsProductRealisable
public import SymPlGH.Paper.Section15GradeZeroStringBank

/-!
# Section 15.11: the maps of `𝔉₁` are realisable, and the lifts of the maps of `𝔉₀`, read through the realisations

The generators of `𝔉₁` (Lemma 15.43) are realisable maps between strings of fine classes: the products and units of
the two sides, the passages of Lemma 15.26, the cups of the letters (the COPY after the unit, the letter and its dual
having the same chart), the anchored projections and the projections onto the objects of grade zero; composites,
adjoints and juxtapositions of realisable maps are realisable. For a map `f = ι'^* g ι` of `𝔉₀` and its lift `f^♮`,
the padding gives `A_{X'} f^♮ = (1 ⊗ f ⊗ 1) A_X` and (60c) gives `A_X A_X^* = λ₀⁻¹ S_host^* S_host`, so

  `ρ_{X'} f^♮ ρ_X^* = λ₀⁻¹ J_{W'} (1 ⊗ ι' ι'^* g ⊗ 1)(1 ⊗ ι ⊗ 1) S_host^* S_host (1 ⊗ ι^* ⊗ 1) J_W^*`

is realisable (Lemma 15.46, (10b)).

* `fineOnes_realisable`, `finePass_realisable`: the unit of a fine wire and the passage of Lemma 15.26.
* `strUnit_realisable`, `strPass_realisable`, `strCup_realisable`: the same on the strings of fine classes.
* `FineMap.stringRealisable`: **every map of `𝔉₁` is realisable**.
* `liftedMap_realised_realisable`: **the lift of a map of `𝔉₀`, read through the realisations, is realisable**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

open WordChart SymPlGH.Evaluation.Odd.Record MarkedRectangularOperator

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
  (d : FineCodeData M.X S.charts.right S.charts.left)

local notation "LP" => FramedCyclicPresentation.localPalette D period

include xfer in
/-- **The unit of a fine wire is realisable**, from the empty string. -/
theorem fineOnes_realisable (b : Bool) :
    (stringWC M (d := d) []).Realisable (fineWordAt M d b) (onesCol (fineWire d b)) := by
  have h := fineToLocal_zero xfer (d.onesCol_port_mem b)
  exact h

include xfer in
/-- **The passage of Lemma 15.26 of the fine classes of the side `i` through those of the side `j` is realisable.** -/
theorem finePass_realisable (i j : Bool) :
    ((fineWordAt M d i).tensor (fineWordAt M d j)).Realisable ((fineWordAt M d j).tensor (fineWordAt M d i))
      (finePass d i j) := by
  have sz : (0 : Fin 2 → M.X.palette.PortCurrent) = Fin.append (0 : Fin 1 → _) (0 : Fin 1 → _) := by
    funext k; fin_cases k <;> rfl
  have h : finePass d i j ∈ M.X.palette.currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore i)
      (fun _ : Fin 1 => d.F.shore j)) (Fin.append (fun _ : Fin 1 => d.F.shore j) (fun _ : Fin 1 => d.F.shore i))
      0 0 (orderedProductChart (d.F.chart i) (d.F.chart j)) (orderedProductChart (d.F.chart j) (d.F.chart i)) :=
    ⟨(d.F.exchange i j).placement, (d.F.exchange i j).scale, (d.F.exchange i j).scaleLive, (d.F.exchange i j).read⟩
  have h' := fineToLocal_zero xfer h
  show finePass d i j ∈ (LP).currentCodeMapBank _ _ (Fin.append 0 0) (Fin.append 0 0) _ _
  simp only [SymPlGH.finAppend_zero_zero]
  exact h'

include xfer conj keep in
/-- **The unit `𝟙` of a side is realisable** on the strings of fine classes. -/
theorem strUnit_realisable (b : Bool) :
    (stringWC M (d := d) []).Realisable (stringWC M (d := d) [(b, false)]) (strUnit d b) := by
  have hF := fineWordAt_wire M xfer (d := d) b
  have u := (fineOnes_realisable M xfer d b).comp (hF.unitRight C conj keep)
  rw [stringWC_nil] at u
  rw [stringWC_cons, stringWC_nil]
  refine u.of_eq ?_
  ext ⟨x, ⟨⟩⟩ ⟨⟩
  change ∑ j, coordRelabel (Equiv.prodPUnit (fineWire d b)) (x, PUnit.unit) j * (1 : ℂ) = 1
  simp [coordRelabel_apply]

include xfer conj keep in
/-- **The passage of Lemma 15.26 is realisable** on the strings of fine classes. -/
theorem strPass_realisable (i j : Bool) :
    (stringWC M (d := d) [(i, false), (j, false)]).Realisable (stringWC M (d := d) [(j, false), (i, false)])
      (strPass d i j) := by
  rw [stringWC_cons, stringWC_cons, stringWC_cons, stringWC_cons, stringWC_nil]
  have hi := fineWordAt_wire M xfer (d := d) i
  have hj := fineWordAt_wire M xfer (d := d) j
  have u1 := hi.tensor hj.unitRight_symm
  have u2 := hj.tensor (hi.unitRight C conj keep)
  refine ((u1.comp (finePass_realisable M xfer d i j)).comp u2).of_eq ?_
  ext ⟨y₁, y₂, ⟨⟩⟩ ⟨x₁, x₂, ⟨⟩⟩
  simp [coordRelabel_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    strPass, stringWireCons]
  rfl

include xfer conj keep in
/-- **The cup of a letter and its dual is realisable**: the COPY after the unit. -/
theorem strCup_realisable (b du : Bool) :
    (stringWC M (d := d) []).Realisable (stringWC M (d := d) [(b, du), (b, !du)]) (strCup d b du) := by
  have hF := fineWordAt_wire M xfer (d := d) b
  have u := ((fineOnes_realisable M xfer d b).comp (fineCopy_realisable M xfer d b)).comp
    (hF.tensor (hF.unitRight C conj keep))
  rw [stringWC_nil] at u
  rw [stringWC_cons, stringWC_cons, stringWC_nil]
  refine u.of_eq ?_
  ext ⟨y₁, y₂, ⟨⟩⟩ ⟨⟩
  change ∑ p : fineWire d b × fineWire d b, ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ
      coordRelabel (Equiv.prodPUnit (fineWire d b))) (y₁, y₂, PUnit.unit) p *
      (∑ x : fineWire d b, (coordinateCopy : Matrix (fineWire d b × fineWire d b) (fineWire d b) ℂ) p x * 1) = _
  simp [coordRelabel_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    strCup, stringWireCons, coordinateCopy]
  change _ = if y₁ = y₂ then (1 : ℂ) else 0
  by_cases h : y₁ = y₂
  · subst h
    rw [if_pos rfl]
    have : (Finset.univ.filter fun x => y₁ = x ∧ y₁ = x) = {y₁} := by
      ext x; simp [eq_comm]
    rw [this]; simp
  · rw [if_neg h]
    have : (Finset.univ.filter fun x => y₁ = x ∧ y₂ = x) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, rfl⟩; exact h rfl
    rw [this]; simp

include xfer conj keep in
/-- **Every map of `𝔉₁` is realisable** (Lemma 15.43): by induction on the generators. -/
theorem FineMap.stringRealisable {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    {L L' : List FineLetter} {g : Matrix (stringWire d L') (stringWire d L) ℂ}
    (hg : FineMap M d sort pc FP L L' g) : StringRealisable M d L L' g := by
  induction hg with
  | mul b => exact strMul_realisable M xfer conj keep d b
  | unit b => exact strUnit_realisable M xfer conj keep d b
  | pass i j => exact strPass_realisable M xfer conj keep d i j
  | cup b du => exact strCup_realisable M xfer conj keep d b du
  | anchored L e he => exact he.1
  | objProj L Pz e _ _ _ hr _ => exact hr
  | id L => exact fineToLocal_zero xfer (stringWire_one_mem d L)
  | @comp L₁ L₂ L₃ f₁ g₁ _ _ hf hg =>
    have hf' : (stringWC M (d := d) L₁).Realisable (stringWC M (d := d) L₂) f₁ := hf
    have hg' : (stringWC M (d := d) L₂).Realisable (stringWC M (d := d) L₃) g₁ := hg
    exact hf'.comp hg'
  | @adjoint L₁ L₂ f₁ _ hf =>
    have hf' : (stringWC M (d := d) L₁).Realisable (stringWC M (d := d) L₂) f₁ := hf
    exact hf'.adjoint C conj keep
  | juxt _ _ h₁ h₂ => exact stringRealisable_juxt h₁ h₂

local notation "LC" sort => KindCharts.listChart (shoreKindCharts M) sort
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

include xfer roots conj keep in
/-- **The lift of a map of `𝔉₀`, read through the realisations, is realisable** (Lemma 15.46): for a map `f : X → X'`
of `𝔉₀` between objects of grade zero at a place, with lifts `Y`, `Y'` and the lift `f^♮`, the map
`ρ_{X'} f^♮ ρ_X^*` from `𝒩 ⊗ (Vᵛ V Vᵛ V)^n` to `𝒩 ⊗ (Vᵛ V Vᵛ V)^{n'}` is realisable. -/
theorem liftedMap_realised_realisable (positive : 0 < q) {N : ℕ} (sort : Fin (N + 1) → Bool)
    {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (X X' : GradeZeroRange M d sort pc (fun T => FPc (padded T))) (Y : Lifted X) (Y' : Lifted X')
    {f : Matrix X'.Xo X.Xo ℂ} (hf : F0Map X X' f) (fl : Matrix Y'.Λ.L Y.Λ.L ℂ) (hfl : IsLiftOf Y Y' f fl) :
    (shoreKindCharts M).Realisable sort (realPow (wordLen X.word)) (realPow (wordLen X'.word))
      (realOf (placeReadout M d sort pc FPc) Y' * fl * (realOf (placeReadout M d sort pc FPc) Y)ᴴ) := by
  obtain ⟨g, hg, -, rfl⟩ := hf
  obtain ⟨hP, hPh, hQ, lam, hlam, hgram, hlamK⟩ := place_leg_facts M sort hpc
  obtain ⟨-, hlam0⟩ := place_legCap_gram hpc
  have hl0 : ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast hlam0.ne'
  have hl0K : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t =
      ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) :=
    ⟨(pair.rightSupport.card : D.presentation.field.K) * pair.leftSupport.card * (q : D.presentation.field.K)⁻¹, by
      rw [map_mul, map_mul, map_inv₀, map_natCast, map_natCast, map_natCast]; push_cast; rfl⟩
  have hPr := GradeZeroRange.inclProj_realisable M xfer d sort X
  have hPr' := GradeZeroRange.inclProj_realisable M xfer d sort X'
  have hX := rangeChart_wire X.iso hPr
  have hι := rangeChart_incl X.iso hPr
  have hιa := rangeChart_incl_adjoint X.iso hPr
  have hLC := listChart_wire (M := M) xfer positive sort
  have hH := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [false])
  have hM := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [true])
  have hJ := stringJ_realisable M xfer roots conj keep d sort positive hpc (fun T => FPc (padded T)) _ hl0 hl0K X.word
  have hJ' := stringJ_realisable M xfer roots conj keep d sort positive hpc (fun T => FPc (padded T)) _ hl0 hl0K X'.word
  have hgR : (stringWC M (d := d) X.word).Realisable (stringWC M (d := d) X'.word) g :=
    FineMap.stringRealisable M xfer conj keep d hg
  have hmid := hH.tensor ((hgR.comp hPr').tensor hM)
  have h0 : ((rangeChart (stringWC M (d := d) X.word) X.incl X.iso).tensor
      (((shoreKindCharts M).listChart sort).tensor (Ls (padded [])))).Realisable
      ((((shoreKindCharts M).listChart sort).tensor (Ls (padded []))).tensor
        (rangeChart (stringWC M (d := d) X.word) X.incl X.iso)) (X.pass []) := by
    have hY := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive (padded []))
    have r1 := hX.tensor (kindList_returning_realisable M xfer roots conj keep sort positive hpc (padded []))
    have r2 := hι.tensor hY
    have r3 := stringThrough_realisable M xfer conj keep d sort positive (fun T => FPc (padded T)) [] X.word
    have r4 := hY.tensor hιa
    exact (((r1.comp r2).comp r3).comp r4).of_eq (by unfold GradeZeroRange.pass; simp only [Matrix.mul_assoc])
  have hS := hostSandwich_realisable M xfer conj keep sort (unitRealisable_kinds M xfer roots sort)
    (concatsRealisable_kinds M xfer roots conj keep sort positive) positive hX
    (legHs_realisable M xfer roots conj keep sort positive hpc) (legMs_realisable M xfer roots conj keep sort positive hpc) h0
  have hSS := ((hH.tensor (hιa.tensor hM)).comp (hS.comp (hS.adjoint C conj keep))).comp (hH.tensor (hι.tensor hM))
  obtain ⟨t, ht, het⟩ : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = lam⁻¹ := by
    obtain ⟨a, ha⟩ := hlamK
    refine ⟨a⁻¹, ?_, by rw [map_inv₀, ha]⟩
    intro h0; rw [inv_eq_zero] at h0; rw [h0, map_zero] at ha; exact hlam ha.symm
  have tot := ((((hJ.adjoint C conj keep).comp hSS).comp hmid).comp hJ').smul ht
  refine tot.of_eq ?_
  have hA := liftEncoding_mul_lift_of Y Y' (X'.inclᴴ * g * X.incl) fl (isLiftOf_conjTranspose hpc hfl)
  have hG := hostSandwich_gram Y lam hlam hgram hP hQ
  unfold realOf
  have hK : ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ) ⊗ₖ
        (X'.incl ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ))) *
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ) ⊗ₖ
        ((X'.inclᴴ * g * X.incl) ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ))) =
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ) ⊗ₖ
        ((X'.incl * X'.inclᴴ * g) ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ))) *
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ) ⊗ₖ
        (X.incl ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ))) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_assoc, Matrix.one_mul]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_one]
  symm
  calc _ = placeReadout M d sort pc FPc X'.word * (((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ) ⊗ₖ
        (X'.incl ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ))) *
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ) ⊗ₖ
        ((X'.inclᴴ * g * X.incl) ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ)))) *
        (liftEncoding Y * (liftEncoding Y)ᴴ) *
        ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ) ⊗ₖ
        (X.inclᴴ ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ))) *
        (placeReadout M d sort pc FPc X.word)ᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (liftEncoding Y') fl, hA]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hK, ← hG, het]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps

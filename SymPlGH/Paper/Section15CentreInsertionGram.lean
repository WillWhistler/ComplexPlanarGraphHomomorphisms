module

public import SymPlGH.Paper.Section15PiecesCentreAct
public import SymPlGH.Paper.Section15BundlesLabelsActDef
public import SymPlGH.Paper.Section15PairsOfLoopsSideTwo
public import SymPlGH.Paper.Section15GradeZeroUnitGram
public import SymPlGH.Paper.Section15PairsOfLoopsHatGram
public import SymPlGH.Paper.Section15StepsLiftsRangeRealisationsCore

/-!
# Lemma 15.17(b), Step 6: the insertion of the centre into `J` and the traces of the slices

The left insertion `f` of the centre into the structure of piece labels `J` has the Gram `f^* f = ct` (15.k)
(`centreLeftMap_gram`), `ct = (c_J / c_Z) ‖𝟙‖²` (`centreGramScale`), and so has its lift `f̲` (`centreJLift_gram`).
On `J` the map `1 ⊗ 𝟙^*` is a multiple of `f^*`: a pair of loops of grade zero read against the unit on its second
letter is an element of the centre (`centre_pairLeftIns_adj`, from `ℓ^* P_{𝖢𝖢} ℓ = |F_R| |F_L| P_𝖢`). Closing the leg
`V` of the action `υ_J` of Lemma 15.68 the second letter contributes the trace of its matrix, and the trace form
`λ ↦ tr ρ_λ` of the slices is `(tr b) f̲^*` (`trace_slice_bundlePairAct`): the vector of the conjugate traces lies in
the range of `f̲` (`trace_slices_mem_range_centreJLift`).

Paper: Lemma 15.17(b), Step 6 ("The Gram of the slices", "The trace over one leg"); (15.k); Lemma 15.68.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Grade

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- The exchange of a letter of `F_L` past a letter of `F_R`, read against `𝟙` on the passed letter. -/
theorem exch_rowSum (r : fineWire d true) (l l₁ : fineWire d false) :
    ∑ a, d.exch false true (r, l) (l₁, a) = if l = l₁ then 1 else 0 := by
  have e := congrFun (congrFun (FineCodeData.exch_unitNatural d false true) (r, l)) l₁
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, onesCol, Matrix.of_apply,
    CodeFamily.Carrier.rightUnitorMat, CodeFamily.Carrier.leftUnitorMat, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, apply_ite star, star_one, star_zero, mul_one, one_mul, mul_ite, ite_mul, mul_zero,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.univ_unique,
    Finset.sum_singleton] at e
  rw [← e, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem conjSandwich_apply {A B : Type} [Fintype A] [Fintype B] (P : Matrix A A ℂ) (U : Matrix A B ℂ) (i i' : B) :
    (Uᴴ * P * U) i i' = ∑ k, ∑ j, star (U k i) * P k j * U j i' := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **The part of grade zero of two letters of a side, read against `𝟙` on the second letter on both sides**:
`Σ_{y, y'} P₂((x, y), (x', y')) = |F| P₀(x, x')`. -/
theorem sideAtomProj_unitSum (b : Bool) (x x' : fineWire d b) :
    ∑ y, ∑ y', sideAtomProj (d := d) b (x, y) (x', y') =
      (Fintype.card (fineWire d b) : ℂ) * fineLabel d b (fineZero d b) x x' := by
  have e := congrFun (congrFun (unit_gram_side (d := d) b) (x, ())) (x', ())
  have h1 : sideProjOne d b (x, ()) (x', ()) = fineLabel d b (fineZero d b) x x' := by
    rw [sideProjOne, ← gradeZeroProj_eq_side d b [(b, false)] (by simp)]
    exact gradeZeroProj_single d b (x, ()) (x', ())
  rw [Matrix.smul_apply, h1, smul_eq_mul, conjSandwich_apply] at e
  rw [← e]
  have hU : ∀ p (i : fineWire d b × Unit), unitSecond d b p i = if p.1 = i.1 then 1 else 0 := by
    intro p i
    simp [unitSecond, letterUnitCol, Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp only [hU, Fintype.sum_prod_type, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  exact (sideTwoProj_apply_pair (d := d) b x y x' y' () ()).symm

/-- `x ↦ x ⊗ 𝟙` on two letters of a side, in the coordinates of pairs. -/
def pairUnitIns (b : Bool) : Matrix (fineWire d b × fineWire d b) (fineWire d b) ℂ :=
  Matrix.of fun y x => if y.1 = x then 1 else 0

/-- `x ↦ x ⊗ 𝟙` on the string `𝖢 𝖢`, in host coordinates. -/
def hostLeftIns : Matrix ((fineWire d true × fineWire d false) × (fineWire d true × fineWire d false))
    (fineWire d true × fineWire d false) ℂ :=
  Matrix.of fun y x => if y.1 = x then 1 else 0

theorem pairUnitIns_gram (b : Bool) :
    (pairUnitIns d b)ᴴ * sideAtomProj (d := d) b * pairUnitIns d b =
      (Fintype.card (fineWire d b) : ℂ) • Matrix.of (fineLabel d b (fineZero d b)) := by
  ext x x'
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [← sideAtomProj_unitSum, conjSandwich_apply]
  simp only [pairUnitIns, Matrix.of_apply, Fintype.sum_prod_type, apply_ite star, star_one, star_zero, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The middle exchange carries `x ⊗ 𝟙` to `(x_R ⊗ 𝟙) ⊗ (x_L ⊗ 𝟙)`.** -/
theorem twistMid_hostLeftIns :
    twistMid (d.exch false true) * hostLeftIns d = pairUnitIns d true ⊗ₖ pairUnitIns d false := by
  ext ⟨⟨r, r'⟩, ⟨l, l'⟩⟩ ⟨a, l₁⟩
  simp only [twistMid, hostLeftIns, pairUnitIns, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, twistRegroupR, twistRegroupH,
    Equiv.coe_fn_mk, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, ite_and]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  rw [exch_rowSum]
  split_ifs <;> simp_all

theorem pairLeftIns_eq_host :
    pairLeftIns d true = (hostLeftIns d).submatrix (pairHostEquiv d) (loopPair d true) := by
  ext r x
  simp only [pairLeftIns, hostLeftIns, Matrix.of_apply, Matrix.submatrix_apply]
  have e : ((pairHostEquiv d) r).1 = loopPair d true (pairSplit d true r).1 := rfl
  by_cases h : (pairSplit d true r).1 = x
  · rw [ite_eq_left h, ite_eq_left (by rw [e, h])]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((loopPair d true).injective (e ▸ h')))]

/-- **The pairs of grade zero read against `𝟙` on the second letter on both sides**:
`ℓ^* P_{𝖢𝖢} ℓ = |F_R| |F_L| P_𝖢`. -/
theorem pairLeftIns_gradeZero_gram :
    (pairLeftIns d true)ᴴ * gradeZeroProj d (pairWord true) * pairLeftIns d true =
      ((Fintype.card (fineWire d true) : ℂ) * (Fintype.card (fineWire d false) : ℂ)) •
        gradeZeroProj d (loopWord true) := by
  rw [pairLeftIns_eq_host, gradeZeroProj_pairWord_twist, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  have hW := twistMid_hostLeftIns d
  have e : (hostLeftIns d)ᴴ * ((twistMid (d.exch false true))ᴴ *
      ((∑ x, ((d.D true).codeAtom x)ᵀ ⊗ₖ (d.D true).codeAtom x) ⊗ₖ
        (∑ y, ((d.D false).codeAtom y)ᵀ ⊗ₖ (d.D false).codeAtom y)) * twistMid (d.exch false true)) * hostLeftIns d =
      ((pairUnitIns d true)ᴴ * sideAtomProj (d := d) true * pairUnitIns d true) ⊗ₖ
        ((pairUnitIns d false)ᴴ * sideAtomProj (d := d) false * pairUnitIns d false) := by
    calc _ = (twistMid (d.exch false true) * hostLeftIns d)ᴴ *
          ((∑ x, ((d.D true).codeAtom x)ᵀ ⊗ₖ (d.D true).codeAtom x) ⊗ₖ
            (∑ y, ((d.D false).codeAtom y)ᵀ ⊗ₖ (d.D false).codeAtom y)) *
          (twistMid (d.exch false true) * hostLeftIns d) := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hW, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  rw [e, pairUnitIns_gram, pairUnitIns_gram]
  ext z z'
  rw [Matrix.submatrix_apply, Matrix.smul_apply, gradeZeroProj_loopWord, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_mul_mul_comm]
  rfl

/-- **A pair of grade zero read against `𝟙` on its second letter has its first letter of grade zero**:
`P_𝖢 ℓ^* P_{𝖢𝖢} = ℓ^* P_{𝖢𝖢}`. -/
theorem gradeZero_pairLeftIns_adj :
    gradeZeroProj d (loopWord true) * (pairLeftIns d true)ᴴ * gradeZeroProj d (pairWord true) =
      (pairLeftIns d true)ᴴ * gradeZeroProj d (pairWord true) := by
  have hQ := gradeZeroProj_isOrth d (loopWord true)
  have hQ₄ := gradeZeroProj_isOrth d (pairWord true)
  have hG := pairLeftIns_gradeZero_gram d
  set Q := gradeZeroProj d (loopWord true)
  set Q₄ := gradeZeroProj d (pairWord true)
  set L := pairLeftIns d true
  have hY : ((1 - Q) * Lᴴ * Q₄) * ((1 - Q) * Lᴴ * Q₄)ᴴ = 0 := by
    have e : ((1 - Q) * Lᴴ * Q₄) * ((1 - Q) * Lᴴ * Q₄)ᴴ = (1 - Q) * (Lᴴ * Q₄ * L) * (1 - Q) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hQ₄.hermitian,
        Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ.hermitian]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q₄ Q₄, hQ₄.idempotent]
    rw [e, hG, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul,
      hQ.idempotent, sub_self, Matrix.zero_mul, smul_zero]
  have h0 := eq_zero_of_mul_conjTranspose_self hY
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0
  exact h0.symm

/-- **On `J` the second letter read against `𝟙` leaves an element of the centre**: `Z ℓ^* E_J = ℓ^* E_J`. -/
theorem centre_pairLeftIns_adj :
    centreProj d true * (pairLeftIns d true)ᴴ * pairLoopsProj d true = (pairLeftIns d true)ᴴ * pairLoopsProj d true := by
  have hc := loopPairProj_comm d true
  have hΛ := loopProj_pairLeftIns_adj (d := d) (b := true)
  have h1 : loopProj d true * (pairLeftIns d true)ᴴ * pairLoopsProj d true =
      (pairLeftIns d true)ᴴ * pairLoopsProj d true := by
    rw [pairLoopsProj, ← hc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hΛ]
  calc centreProj d true * (pairLeftIns d true)ᴴ * pairLoopsProj d true
      = gradeZeroProj d (loopWord true) * (loopProj d true * (pairLeftIns d true)ᴴ * pairLoopsProj d true) := by
        rw [centreProj]; simp only [Matrix.mul_assoc]
    _ = (pairLeftIns d true)ᴴ * pairLoopsProj d true := by
        rw [h1, pairLoopsProj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, gradeZero_pairLeftIns_adj d,
          Matrix.mul_assoc]

/-- **`ℓ^* ℓ = |𝖢| 1`**: the insertion beside `𝟙` has the Gram the number of coordinates of the doubled wire. -/
theorem pairLeftIns_gram (b : Bool) :
    (pairLeftIns d b)ᴴ * pairLeftIns d b = (Fintype.card (stringWire d (loopWord b)) : ℂ) • 1 := by
  ext x x'
  rw [Matrix.mul_apply, ← (pairSplit d b).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, pairLeftIns, Matrix.of_apply, Equiv.apply_symm_apply, apply_ite star,
    star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : x = x'
  · subst h; simp
  · have h' : ¬x' = x := fun e => h e.symm
    simp [h, h']

end Grade

section Trace

variable {q : ℕ} {G L Xo : Type} [Fintype G] [DecidableEq G] [Fintype L] [DecidableEq L] [Fintype Xo]
  [DecidableEq Xo] {W : Type} [Fintype W] [DecidableEq W]

/-- **The trace over the leg `V` of the action of a lift, read through the first letter**: for the passage `Λ` of the
lift past `Vᵛ` and the matrices `ŵ` of the first letters `w`, read on the object by `B`,
`Σ_{o, g, c, ζ} Λ((g, c), ζ; μ, o) Σ_w B(w, ζ) ŵ(c, o)`. -/
def legTrace (Λ : Matrix ((G × (Fin q × Unit)) × Xo) (L × (Fin q × Unit)) ℂ) (B : Matrix W Xo ℂ)
    (h : W → Matrix (Fin q) (Fin q) ℂ) (μ : L) : ℂ :=
  ∑ o, ∑ g, ∑ c, ∑ ζ, Λ ((g, (c, ())), ζ) (μ, (o, ())) * ∑ w, B w ζ * h w c o

theorem legTrace_smul (Λ : Matrix ((G × (Fin q × Unit)) × Xo) (L × (Fin q × Unit)) ℂ) (B : Matrix W Xo ℂ)
    (h : W → Matrix (Fin q) (Fin q) ℂ) (μ : L) (a : ℂ) : legTrace (a • Λ) B h μ = a * legTrace Λ B h μ := by
  simp only [legTrace, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- A map of the objects read on the first letter is carried onto the passage of the lift. -/
theorem legTrace_mul_right {Xo' : Type} [Fintype Xo'] [DecidableEq Xo']
    (Λ : Matrix ((G × (Fin q × Unit)) × Xo) (L × (Fin q × Unit)) ℂ) (B : Matrix W Xo' ℂ) (K : Matrix Xo' Xo ℂ)
    (h : W → Matrix (Fin q) (Fin q) ℂ) (μ : L) :
    legTrace Λ (B * K) h μ =
      legTrace (((1 : Matrix (G × (Fin q × Unit)) (G × (Fin q × Unit)) ℂ) ⊗ₖ K) * Λ) B h μ := by
  unfold legTrace
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq,
    ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  calc _ = ∑ x, ∑ ζ, ∑ w, Λ ((g, (c, ())), x) (μ, (o, ())) * (B w ζ * K ζ x * h w c o) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ ζ, ∑ x, ∑ w, Λ ((g, (c, ())), x) (μ, (o, ())) * (B w ζ * K ζ x * h w c o) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun ζ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => ?_
        ring

/-- A map of the lifts after the passage comes out of the trace. -/
theorem legTrace_mul_kron {L' : Type} [Fintype L'] [DecidableEq L']
    (Λ : Matrix ((G × (Fin q × Unit)) × Xo) (L' × (Fin q × Unit)) ℂ) (B : Matrix W Xo ℂ) (Fm : Matrix L' L ℂ)
    (h : W → Matrix (Fin q) (Fin q) ℂ) (l : L) :
    legTrace (Λ * (Fm ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))) B h l = ∑ μ, legTrace Λ B h μ * Fm μ l := by
  unfold legTrace
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq,
    and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.univ_unique, Finset.sum_singleton, Finset.sum_mul, Finset.mul_sum]
  simp only [Finset.sum_comm (γ := L')]
  refine Finset.sum_congr rfl fun μ _ => ?_
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun ζ _ => Finset.sum_congr rfl fun w _ => ?_
  ring

end Trace

section LiftTrace

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}
  {d : FineCodeData M.X charts.right charts.left}

/-- **The trace of a slice of the action of a lift on the doubled wire** ("The trace over one leg"): closing the leg
`V`, the second letter contributes the trace `1/ν` of its matrix, and what is left is the trace over `Vᵛ` of the
first letter, read on the object by `ℓ^* ι`. -/
theorem trace_liftPairAct_slice (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX)
    (ι : Matrix (stringWire d (pairWord true)) Xo ℂ) (l : Y.Λ.L) :
    (placeSlice (liftPairAct Y (pairHatAct d true ι)) l).trace =
      ((loopHatNorm pair.rightSupport pair.leftSupport : ℝ) : ℂ) *
        legTrace (liftPastDual Y) ((pairLeftIns d true)ᴴ * ι) (loopHat d true) l := by
  have hν : ∀ w : stringWire d (loopWord true), ∑ o, loopHat d true w o o =
      ((loopHatNorm pair.rightSupport pair.leftSupport : ℝ) : ℂ) := fun w =>
    trace_fineCornerOf_mul d false w.1 w.2.1
  have hB : ∀ (x : Xo) (c o : Fin q), ∑ w, ((pairLeftIns d true)ᴴ * ι) w x * loopHat d true w c o =
      ∑ z, ι z x * loopHat d true (pairSplit d true z).1 c o := by
    intro x c o
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pairLeftIns, Matrix.of_apply, apply_ite star,
      star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold legTrace
  simp only [hB]
  simp only [Matrix.trace, placeSlice, liftPairAct, pairHatAct, Matrix.diag, Matrix.submatrix_apply, id,
    Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← hν (pairSplit d true z).2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun o' _ => ?_
  ring

end LiftTrace

section Bundles

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

/-- **The count `ct` of (15.k)**: `f^* f = ct`, `ct = (c_J / c_Z) ‖𝟙‖²` with `c_J`, `c_Z` the Grams of the products of
`J` and of the centre and `‖𝟙‖²` the number of coordinates of the doubled wire. -/
def centreGramScale : ℂ :=
  ((pairLoopsScale M xfer roots conj keep positive d hpc true : ℝ) : ℂ) /
      ((centreScale M xfer roots conj keep positive d hpc : ℝ) : ℂ) *
    (Fintype.card (stringWire d (loopWord true)) : ℂ)

theorem centreGramScale_ne : centreGramScale M xfer roots conj keep positive d hpc ≠ 0 := by
  have h1 := (pairLoopsScale_pos M xfer roots conj keep positive d hpc true).ne'
  have h2 := (centreScale_pos M xfer roots conj keep positive d hpc).ne'
  have h3 : (Fintype.card (stringWire d (loopWord true)) : ℂ) ≠ 0 := by
    have := stringWire_nonempty d (loopWord true)
    exact_mod_cast Fintype.card_ne_zero
  unfold centreGramScale
  exact mul_ne_zero (div_ne_zero (by exact_mod_cast h1) (by exact_mod_cast h2)) h3

/-- **The count in terms of the scalar of the count of the two insertions**: `ct = κ c_Z ‖𝟙‖²`, `κ = c_J / c_Z²`. -/
theorem centreGramScale_eq :
    centreGramScale M xfer roots conj keep positive d hpc =
      centreInsertScale M xfer roots conj keep positive d hpc *
        ((centreScale M xfer roots conj keep positive d hpc : ℝ) : ℂ) *
        (Fintype.card (stringWire d (loopWord true)) : ℂ) := by
  have h2 : ((centreScale M xfer roots conj keep positive d hpc : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (centreScale_pos M xfer roots conj keep positive d hpc).ne'
  unfold centreGramScale centreInsertScale
  field_simp

variable {M xfer roots conj keep positive d hpc}

theorem centreInsertRatio_star :
    star (centreInsertRatio M xfer roots conj keep positive d hpc) = centreInsertRatio M xfer roots conj keep positive d hpc := by
  unfold centreInsertRatio
  rw [star_div₀, star_sqrt_cast, star_sqrt_cast]

/-- **(15.k) on the objects**: `f^* f = ct`. -/
theorem centreLeftMap_gram :
    (centreLeftMap M xfer roots conj keep positive d hpc)ᴴ * centreLeftMap M xfer roots conj keep positive d hpc =
      centreGramScale M xfer roots conj keep positive d hpc • 1 := by
  have hI := incl_centreLeft₀ (centreIncl_iso (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) (hpc := hpc)) (centreIncl_range (M := M) (xfer := xfer) (roots := roots)
    (conj := conj) (keep := keep) (positive := positive) (d := d) (hpc := hpc))
    (pairLoopsIncl_range (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) (hpc := hpc))
  have hJ := pairLoopsIncl_iso (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) (hpc := hpc)
  have hZ := centreIncl_iso (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) (hpc := hpc)
  set ιJ := (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl
  set ιZ := (centreBundle M xfer roots conj keep positive d hpc).X.incl
  have h0 : (centreLeft₀ d true ιZ ιJ)ᴴ * centreLeft₀ d true ιZ ιJ =
      (Fintype.card (stringWire d (loopWord true)) : ℂ) • 1 := by
    have e : (centreLeft₀ d true ιZ ιJ)ᴴ * centreLeft₀ d true ιZ ιJ =
        (ιJ * centreLeft₀ d true ιZ ιJ)ᴴ * (ιJ * centreLeft₀ d true ιZ ιJ) := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ιJᴴ, hJ, Matrix.one_mul]
    rw [e, hI, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (pairLeftIns d true)ᴴ,
      pairLeftIns_gram, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hZ]
  have hr2 : centreInsertRatio M xfer roots conj keep positive d hpc *
      centreInsertRatio M xfer roots conj keep positive d hpc =
      ((pairLoopsScale M xfer roots conj keep positive d hpc true : ℝ) : ℂ) /
        ((centreScale M xfer roots conj keep positive d hpc : ℝ) : ℂ) := by
    unfold centreInsertRatio
    rw [div_mul_div_comm, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (pairLoopsScale_pos M xfer roots conj keep positive d hpc true).le,
      Real.mul_self_sqrt (centreScale_pos M xfer roots conj keep positive d hpc).le]
  unfold centreLeftMap
  rw [Matrix.conjTranspose_smul, centreInsertRatio_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h0, smul_smul,
    hr2]
  rfl

/-- A multiple of a lift lifts the multiple. -/
theorem isLiftOf_smul_of {Xo Xo' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo']
    {cX : ∀ T : List Bool, Matrix (((shoreFamily M).Tup bundleSort × strType q (padded T)) × Xo)
      (Xo × ((shoreFamily M).Tup bundleSort × strType q (padded T))) ℂ}
    {cX' : ∀ T : List Bool, Matrix (((shoreFamily M).Tup bundleSort × strType q (padded T)) × Xo')
      (Xo' × ((shoreFamily M).Tup bundleSort × strType q (padded T))) ℂ}
    {Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX}
    {Y' : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo' cX'} {f : Matrix Xo' Xo ℂ}
    {fl : Matrix Y'.Λ.L Y.Λ.L ℂ} (h : IsLiftOf Y Y' f fl) (c : ℂ) : IsLiftOf Y Y' (c • f) (c • fl) := by
  obtain ⟨hb, h1, h2⟩ := h
  refine ⟨fun η => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, (hb η).1]
  · rw [Matrix.smul_mul, Matrix.mul_smul, (hb η).2]
  · rw [Matrix.smul_kronecker, Matrix.mul_smul, h1, Matrix.kronecker_smul, Matrix.smul_mul]
  · rw [Matrix.smul_kronecker, Matrix.mul_smul, h2, Matrix.kronecker_smul, Matrix.smul_mul]

/-- **(15.k) on the bundles**: the lift `f̲` of the left insertion of the centre into `J` has the Gram `ct`,
`f̲^* f̲ = ct`. -/
theorem centreJLift_gram :
    HMul.hMul (centreJLift M xfer roots conj keep positive d hpc)ᴴ (centreJLift M xfer roots conj keep positive d hpc) =
      centreGramScale M xfer roots conj keep positive d hpc • 1 := by
  have hf := centreJLift_isLift M xfer roots conj keep positive d hpc
  have h1 := isLiftOf_comp_of hf (isLiftOf_adjoint hpc hf)
  rw [centreLeftMap_gram] at h1
  exact isLiftOf_unique hpc h1 (isLiftOf_smul_of (isLiftOf_one_lift _) _)

variable (M xfer roots conj keep positive d hpc) in
/-- The inclusion of `J` in the string `𝖢 𝖢`. -/
def jIncl : Matrix (stringWire d (pairWord true)) (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.Xo ℂ :=
  (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl

variable (M xfer roots conj keep positive d hpc) in
/-- The inclusion of the centre in the doubled wire. -/
def zIncl : Matrix (stringWire d (loopWord true)) (centreWithProduct M xfer roots conj keep positive d hpc).B.X.Xo ℂ :=
  (centreBundle M xfer roots conj keep positive d hpc).X.incl

variable (M xfer roots conj keep positive d hpc) in
/-- The adjoint `f^*` of the left insertion of the centre into `J`. -/
def insAdj : Matrix (centreWithProduct M xfer roots conj keep positive d hpc).B.X.Xo
    (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.Xo ℂ :=
  (centreLeftMap M xfer roots conj keep positive d hpc)ᴴ

variable (M xfer roots conj keep positive d hpc) in
/-- The adjoint `f̲^*` of the lift of the left insertion of the centre into `J`. -/
def insLiftAdj : Matrix (centreWithProduct M xfer roots conj keep positive d hpc).B.base.Λ.L
    (pairLoopsBundle M xfer roots conj keep positive d hpc true).base.Λ.L ℂ :=
  (centreJLift M xfer roots conj keep positive d hpc)ᴴ

/-- **On `J` the map `1 ⊗ 𝟙^*` is a multiple of `f^*`**: `ℓ^* ι_J = ι_Z (t/s)⁻¹ f^*`, the second letter of a pair of
loops of grade zero read against the unit leaving an element of the centre. -/
theorem pairLeftIns_adj_incl :
    (pairLeftIns d true)ᴴ * jIncl M xfer roots conj keep positive d hpc =
      zIncl M xfer roots conj keep positive d hpc *
        ((centreInsertRatio M xfer roots conj keep positive d hpc)⁻¹ • insAdj M xfer roots conj keep positive d hpc) := by
  have hJ : (jIncl M xfer roots conj keep positive d hpc)ᴴ * jIncl M xfer roots conj keep positive d hpc = 1 :=
    pairLoopsIncl_iso (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) (hpc := hpc)
  have hJp : jIncl M xfer roots conj keep positive d hpc * (jIncl M xfer roots conj keep positive d hpc)ᴴ =
      pairLoopsProj d true :=
    pairLoopsIncl_range (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) (hpc := hpc)
  have hZp : zIncl M xfer roots conj keep positive d hpc * (zIncl M xfer roots conj keep positive d hpc)ᴴ =
      centreProj d true :=
    centreIncl_range (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) (hpc := hpc)
  have hr := centreInsertRatio_ne (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) (hpc := hpc)
  have hf : insAdj M xfer roots conj keep positive d hpc = centreInsertRatio M xfer roots conj keep positive d hpc •
      ((zIncl M xfer roots conj keep positive d hpc)ᴴ * (pairLeftIns d true)ᴴ * jIncl M xfer roots conj keep positive d hpc) := by
    unfold insAdj
    rw [centreLeftMap, Matrix.conjTranspose_smul, centreInsertRatio_star, centreLeft₀, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rfl
  set ιJ := jIncl M xfer roots conj keep positive d hpc
  set ιZ := zIncl M xfer roots conj keep positive d hpc
  have hEι : pairLoopsProj d true * ιJ = ιJ := by rw [← hJp, Matrix.mul_assoc, hJ, Matrix.mul_one]
  rw [hf, smul_smul, inv_mul_cancel₀ hr, one_smul]
  calc (pairLeftIns d true)ᴴ * ιJ = (pairLeftIns d true)ᴴ * pairLoopsProj d true * ιJ := by
        rw [Matrix.mul_assoc, hEι]
    _ = centreProj d true * (pairLeftIns d true)ᴴ * pairLoopsProj d true * ιJ := by
        rw [centre_pairLeftIns_adj d]
    _ = ιZ * (ιZᴴ * (pairLeftIns d true)ᴴ * ιJ) := by
        rw [Matrix.mul_assoc _ (pairLoopsProj d true), hEι, ← hZp]
        simp only [Matrix.mul_assoc]

/-- The passages of the lifts past `Vᵛ` carry `f̲^*` to `f^*`. -/
theorem liftPastDual_insLiftAdj :
    liftPastDual (centreWithProduct M xfer roots conj keep positive d hpc).B.base *
        (insLiftAdj M xfer roots conj keep positive d hpc ⊗ₖ (1 : Matrix (strType q [false]) (strType q [false]) ℂ)) =
      ((1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [false])
          ((shoreFamily M).Tup bundleSort × strType q [false]) ℂ) ⊗ₖ insAdj M xfer roots conj keep positive d hpc) *
        liftPastDual (pairLoopsBundle M xfer roots conj keep positive d hpc true).base := by
  have hadj : IsLiftOf (pairLoopsBundle M xfer roots conj keep positive d hpc true).base
      (centreWithProduct M xfer roots conj keep positive d hpc).B.base (insAdj M xfer roots conj keep positive d hpc)
      (insLiftAdj M xfer roots conj keep positive d hpc) :=
    isLiftOf_adjoint hpc (centreJLift_isLift M xfer roots conj keep positive d hpc)
  unfold liftPastDual
  rw [Matrix.mul_assoc, freeR_natural _ (fun η => (hadj.1 η).2), ← Matrix.mul_assoc, hadj.2.2, Matrix.mul_assoc]

/-- **The trace over one leg**: `tr υ = (tr b) f̲^*`, the trace of the slice of `υ_J` at a label `λ` of `J` is
`Σ_μ β(μ) f̲^*(μ, λ)`. -/
theorem trace_slice_bundlePairAct (l : (pairLoopsBundle M xfer roots conj keep positive d hpc true).base.Λ.L) :
    (placeSlice (bundlePairAct M xfer roots conj keep positive d hpc true) l).trace =
      ∑ μ, (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true) : ℝ) : ℂ))⁻¹ *
          (((loopHatNorm pair.rightSupport pair.leftSupport : ℝ) : ℂ) *
            ((centreInsertRatio M xfer roots conj keep positive d hpc)⁻¹ *
              legTrace (liftPastDual (centreWithProduct M xfer roots conj keep positive d hpc).B.base)
                (zIncl M xfer roots conj keep positive d hpc) (loopHat d true) μ)) *
        insLiftAdj M xfer roots conj keep positive d hpc μ l := by
  have h1 : (placeSlice (bundlePairAct M xfer roots conj keep positive d hpc true) l).trace =
      (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true) : ℝ) : ℂ))⁻¹ *
        (((loopHatNorm pair.rightSupport pair.leftSupport : ℝ) : ℂ) *
          legTrace (liftPastDual (pairLoopsBundle M xfer roots conj keep positive d hpc true).base)
            ((pairLeftIns d true)ᴴ * jIncl M xfer roots conj keep positive d hpc) (loopHat d true) l) := by
    rw [← trace_liftPairAct_slice, ← smul_eq_mul, ← Matrix.trace_smul]
    rfl
  rw [h1, pairLeftIns_adj_incl, legTrace_mul_right, Matrix.kronecker_smul, Matrix.smul_mul, legTrace_smul,
    ← liftPastDual_insLiftAdj, legTrace_mul_kron, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  ring

/-- **The vector of the conjugate traces of the slices lies in the range of `f̲`** (Lemma 15.17(b), Step 6, "The
trace over one leg"). -/
theorem trace_slices_mem_range_centreJLift :
    ∃ w, (fun l : (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H =>
        star (placeSlice (bundlePairAct M xfer roots conj keep positive d hpc true) l).trace) =
      centreJLift M xfer roots conj keep positive d hpc *ᵥ w := by
  refine ⟨fun μ => star ((((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true) : ℝ) : ℂ))⁻¹ *
          (((loopHatNorm pair.rightSupport pair.leftSupport : ℝ) : ℂ) *
            ((centreInsertRatio M xfer roots conj keep positive d hpc)⁻¹ *
              legTrace (liftPastDual (centreWithProduct M xfer roots conj keep positive d hpc).B.base)
                (zIncl M xfer roots conj keep positive d hpc) (loopHat d true) μ))), ?_⟩
  funext l
  rw [trace_slice_bundlePairAct, star_sum]
  simp only [Matrix.mulVec, dotProduct, star_mul', insLiftAdj, Matrix.conjTranspose_apply, star_star]
  refine Finset.sum_congr rfl fun μ _ => ?_
  ring

end Bundles

end SymPlGH.Paper.Section15Steps

module

public import SymPlGH.Paper.Section15CentreInsertionGram
public import SymPlGH.Paper.Section15BundlesCodeHoms
public import SymPlGH.Evaluation.Odd.Record.FineCutLetterBend

/-!
# Lemma 15.17(b), Step 6: the right insertion of the centre into `J` and the trace over `Vᵛ`

The right insertion `f′ = g` of the centre into the structure of piece labels `J`, `z ↦ (t/s) ι_J^* (𝟙 ⊗ ι_Z z)`, has
the Gram `g^* g = ct` of (15.k), as the left insertion has (`centreRightMap_gram`), and so has its lift `g̲`
(`centreJLiftRight`, `centreJLiftRight_gram`), a homomorphism of the bundled products and units
(`centreJLiftRight_mul`, `centreJLiftRight_unit`). On `J` the map `u^* ⊗ 1` is a multiple of `g^*`: a pair of loops
of grade zero read against the unit on its first letter is an element of the centre (`centre_pairRightIns_adj`, from
`r^* P_{𝖢𝖢} r = |F_R| |F_L| P_𝖢`), so that `r^* ι_J = ι_Z (t/s)⁻¹ g^*` (`pairRightIns_adj_incl`).

An element that comes from the right is carried back past the leg `V` and cut at the place (`liftPastLegInv`); its
first letter acts on `Vᵛ` from the right and its second on `V` from the left (`liftPairActRight`). Closing the leg
`Vᵛ`, the first letter contributes the trace `1/ν` of its matrix, and what is left is the trace over `V` of the second
letter, read on the object by `r^* ι` (`trace_liftPairActRight`). The lifts carried back past `V` carry `g̲^*` to `g^*`
(`liftPastLegInv_insLiftAdjRight`), so that the trace form read on `J` is `(t/s)⁻¹ (tr b′) g̲^*`
(`legTraceR_pairRightIns`).

Paper: Lemma 15.17(b), Step 6 ("The trace over one leg", "The insertion on the other side"); (15.k).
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

section GradeRight

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- The exchange of a letter of `F_L` past a letter of `F_R`, read against `𝟙` on the letter of `F_L`. -/
theorem exch_colSum (r r₁ : fineWire d true) (l : fineWire d false) :
    ∑ a, d.exch false true (r, l) (a, r₁) = if r = r₁ then 1 else 0 := by
  have e := FineCodeData.exch_unitNatural d true false
  have hb : d.exch true false = (d.exch false true)ᴴ := d.back
  have hc : d.exch false true * (d.exch false true)ᴴ = 1 := (d.F.exchange false true).coiso
  rw [hb] at e
  have e2 := congrArg (fun A => d.exch false true * A) e
  simp only [← Matrix.mul_assoc, hc, Matrix.one_mul] at e2
  have e3 := congrFun (congrFun e2 (r, l)) r₁
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, onesCol, Matrix.of_apply,
    CodeFamily.Carrier.rightUnitorMat, CodeFamily.Carrier.leftUnitorMat, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, apply_ite star, star_one, star_zero, mul_one, one_mul, mul_ite, ite_mul, mul_zero,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.univ_unique,
    Finset.sum_singleton] at e3
  rw [← e3]

/-- **The projection `P₀` of the label of grade zero is symmetric**, being real and self-adjoint. -/
theorem fineLabel_zero_symm (b : Bool) (x x' : fineWire d b) :
    fineLabel d b (fineZero d b) x' x = fineLabel d b (fineZero d b) x x' := by
  have hσ : d.atomConj b (d.root b) = d.root b := by
    by_contra hne
    have hl := d.line b (d.atomConj b (d.root b))
    rw [ite_eq_right hne, ← d.codeAtom_map_star b (d.root b)] at hl
    have h0 := d.line b (d.root b)
    rw [ite_eq_left rfl] at h0
    obtain ⟨x₀⟩ := stringWire_nonempty d [(b, false)]
    have e1 := congrFun hl x₀.1
    have e0 := congrFun h0 x₀.1
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.one_apply, mul_one, Pi.zero_apply] at e1 e0
    have : star (∑ j, (d.D b).codeAtom (d.root b) x₀.1 j) = ∑ j, star ((d.D b).codeAtom (d.root b) x₀.1 j) :=
      star_sum _ _
    rw [e0, star_one, e1] at this
    exact one_ne_zero this
  rw [← fineLabel_star]
  have e := congrFun (congrFun (d.codeAtom_map_star b (d.root b)) x) x'
  rw [hσ, Matrix.map_apply] at e
  exact e

/-- **The part of grade zero of two letters of a side, read against `𝟙` on the first letter on both sides**:
`Σ_{y, y'} P₂((y, x), (y', x')) = |F| P₀(x, x')`. -/
theorem sideAtomProj_unitSumFst (b : Bool) (x x' : fineWire d b) :
    ∑ y, ∑ y', sideAtomProj (d := d) b (y, x) (y', x') =
      (Fintype.card (fineWire d b) : ℂ) * fineLabel d b (fineZero d b) x x' := by
  have h := sideAtomProj_unitSum d b x' x
  rw [fineLabel_zero_symm] at h
  rw [← h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- `x ↦ 𝟙 ⊗ x` on two letters of a side, in the coordinates of pairs. -/
def pairUnitInsFst (b : Bool) : Matrix (fineWire d b × fineWire d b) (fineWire d b) ℂ :=
  Matrix.of fun y x => if y.2 = x then 1 else 0

/-- `x ↦ 𝟙 ⊗ x` on the string `𝖢 𝖢`, in host coordinates. -/
def hostRightIns : Matrix ((fineWire d true × fineWire d false) × (fineWire d true × fineWire d false))
    (fineWire d true × fineWire d false) ℂ :=
  Matrix.of fun y x => if y.2 = x then 1 else 0

theorem pairUnitInsFst_gram (b : Bool) :
    (pairUnitInsFst d b)ᴴ * sideAtomProj (d := d) b * pairUnitInsFst d b =
      (Fintype.card (fineWire d b) : ℂ) • Matrix.of (fineLabel d b (fineZero d b)) := by
  ext x x'
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [← sideAtomProj_unitSumFst, conjSandwich_apply]
  simp only [pairUnitInsFst, Matrix.of_apply, Fintype.sum_prod_type, apply_ite star, star_one, star_zero, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The middle exchange carries `𝟙 ⊗ x` to `(𝟙 ⊗ x_R) ⊗ (𝟙 ⊗ x_L)`.** -/
theorem twistMid_hostRightIns :
    twistMid (d.exch false true) * hostRightIns d = pairUnitInsFst d true ⊗ₖ pairUnitInsFst d false := by
  ext ⟨⟨r, r'⟩, ⟨l, l'⟩⟩ ⟨a, l₁⟩
  simp only [twistMid, hostRightIns, pairUnitInsFst, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, twistRegroupR, twistRegroupH,
    Equiv.coe_fn_mk, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, ite_and]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  rw [exch_colSum]

theorem pairRightIns_eq_host :
    pairRightIns d true = (hostRightIns d).submatrix (pairHostEquiv d) (loopPair d true) := by
  ext r x
  simp only [pairRightIns, hostRightIns, Matrix.of_apply, Matrix.submatrix_apply]
  have e : ((pairHostEquiv d) r).2 = loopPair d true (pairSplit d true r).2 := rfl
  by_cases h : (pairSplit d true r).2 = x
  · rw [ite_eq_left h, ite_eq_left (by rw [e, h])]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((loopPair d true).injective (e ▸ h')))]

/-- **The pairs of grade zero read against `𝟙` on the first letter on both sides**:
`r^* P_{𝖢𝖢} r = |F_R| |F_L| P_𝖢`. -/
theorem pairRightIns_gradeZero_gram :
    (pairRightIns d true)ᴴ * gradeZeroProj d (pairWord true) * pairRightIns d true =
      ((Fintype.card (fineWire d true) : ℂ) * (Fintype.card (fineWire d false) : ℂ)) •
        gradeZeroProj d (loopWord true) := by
  rw [pairRightIns_eq_host, gradeZeroProj_pairWord_twist, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  have hW := twistMid_hostRightIns d
  have e : (hostRightIns d)ᴴ * ((twistMid (d.exch false true))ᴴ *
      ((∑ x, ((d.D true).codeAtom x)ᵀ ⊗ₖ (d.D true).codeAtom x) ⊗ₖ
        (∑ y, ((d.D false).codeAtom y)ᵀ ⊗ₖ (d.D false).codeAtom y)) * twistMid (d.exch false true)) *
          hostRightIns d =
      ((pairUnitInsFst d true)ᴴ * sideAtomProj (d := d) true * pairUnitInsFst d true) ⊗ₖ
        ((pairUnitInsFst d false)ᴴ * sideAtomProj (d := d) false * pairUnitInsFst d false) := by
    calc _ = (twistMid (d.exch false true) * hostRightIns d)ᴴ *
          ((∑ x, ((d.D true).codeAtom x)ᵀ ⊗ₖ (d.D true).codeAtom x) ⊗ₖ
            (∑ y, ((d.D false).codeAtom y)ᵀ ⊗ₖ (d.D false).codeAtom y)) *
          (twistMid (d.exch false true) * hostRightIns d) := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hW, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  rw [e, pairUnitInsFst_gram, pairUnitInsFst_gram]
  ext z z'
  rw [Matrix.submatrix_apply, Matrix.smul_apply, gradeZeroProj_loopWord, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_mul_mul_comm]
  rfl

/-- **A pair of grade zero read against `𝟙` on its first letter has its second letter of grade zero**:
`P_𝖢 r^* P_{𝖢𝖢} = r^* P_{𝖢𝖢}`. -/
theorem gradeZero_pairRightIns_adj :
    gradeZeroProj d (loopWord true) * (pairRightIns d true)ᴴ * gradeZeroProj d (pairWord true) =
      (pairRightIns d true)ᴴ * gradeZeroProj d (pairWord true) := by
  have hQ := gradeZeroProj_isOrth d (loopWord true)
  have hQ₄ := gradeZeroProj_isOrth d (pairWord true)
  have hG := pairRightIns_gradeZero_gram d
  set Q := gradeZeroProj d (loopWord true)
  set Q₄ := gradeZeroProj d (pairWord true)
  set L := pairRightIns d true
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

theorem pairRightIns_adj_pairPV (b : Bool) (x y : stringWire d (loopWord b) → ℂ) :
    (pairRightIns d b)ᴴ *ᵥ pairPV d b x y = (∑ w, x w) • y := by
  funext u
  simp only [pairRightIns, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.of_apply, pairPV,
    Pi.smul_apply, smul_eq_mul]
  rw [pairWord_sum d b]
  simp only [Equiv.apply_symm_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]

/-- The second letter of a pair of loops, read against `𝟙` on the first, is a loop: `Λ r^* (Λ ⊗ Λ) = r^* (Λ ⊗ Λ)`. -/
theorem loopProj_pairRightIns_adj (b : Bool) :
    loopProj d b * (pairRightIns d b)ᴴ * loopPairProj d b = (pairRightIns d b)ᴴ * loopPairProj d b := by
  have hP := (loopProj_spec d b).2.2.2.1
  refine loop_matrix_ext_mulVec fun p => ?_
  simp only [← Matrix.mulVec_mulVec]
  rw [pairPV_single d b p, loopPairProj_pairPV, pairRightIns_adj_pairPV, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    hP.idempotent]

/-- **On `J` the first letter read against `𝟙` leaves an element of the centre**: `Z r^* E_J = r^* E_J`. -/
theorem centre_pairRightIns_adj :
    centreProj d true * (pairRightIns d true)ᴴ * pairLoopsProj d true =
      (pairRightIns d true)ᴴ * pairLoopsProj d true := by
  have hc := loopPairProj_comm d true
  have hΛ := loopProj_pairRightIns_adj d true
  have h1 : loopProj d true * (pairRightIns d true)ᴴ * pairLoopsProj d true =
      (pairRightIns d true)ᴴ * pairLoopsProj d true := by
    rw [pairLoopsProj, ← hc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hΛ]
  calc centreProj d true * (pairRightIns d true)ᴴ * pairLoopsProj d true
      = gradeZeroProj d (loopWord true) * (loopProj d true * (pairRightIns d true)ᴴ * pairLoopsProj d true) := by
        rw [centreProj]; simp only [Matrix.mul_assoc]
    _ = (pairRightIns d true)ᴴ * pairLoopsProj d true := by
        rw [h1, pairLoopsProj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, gradeZero_pairRightIns_adj d,
          Matrix.mul_assoc]

/-- **`r^* r = |𝖢| 1`**: the insertion behind `𝟙` has the Gram the number of coordinates of the doubled wire. -/
theorem pairRightIns_gram (b : Bool) :
    (pairRightIns d b)ᴴ * pairRightIns d b = (Fintype.card (stringWire d (loopWord b)) : ℂ) • 1 := by
  ext x x'
  rw [Matrix.mul_apply, ← (pairSplit d b).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.conjTranspose_apply, pairRightIns, Matrix.of_apply, Equiv.apply_symm_apply, apply_ite star,
    star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : x = x'
  · subst h; simp
  · have h' : ¬x' = x := fun e => h e.symm
    simp [h, h']

end GradeRight

section TraceRight

variable {q : ℕ} {G L Xo : Type} [Fintype G] [DecidableEq G] [Fintype L] [DecidableEq L] [Fintype Xo]
  [DecidableEq Xo] {W : Type} [Fintype W] [DecidableEq W]

/-- **The trace over the leg `V` of the action of a lift entering from the right** (`tr b′` of Step 6): for the lift
`Λ′` carried back past `V`, cut at the place, and the matrices `ŵ` of the letters `w` acting on `V` from the left,
read on the object by `B`, `Σ_{o, g, c, ζ} Λ′(ζ, (g, c); o, μ) Σ_w B(w, ζ) ŵ(o, c)`. -/
def legTraceR (Λ' : Matrix (Xo × (G × (Fin q × Unit))) ((Fin q × Unit) × L) ℂ) (B : Matrix W Xo ℂ)
    (h : W → Matrix (Fin q) (Fin q) ℂ) (μ : L) : ℂ :=
  ∑ o, ∑ g, ∑ c, ∑ ζ, Λ' (ζ, (g, (c, ()))) ((o, ()), μ) * ∑ w, B w ζ * h w o c

theorem legTraceR_smul (Λ' : Matrix (Xo × (G × (Fin q × Unit))) ((Fin q × Unit) × L) ℂ) (B : Matrix W Xo ℂ)
    (h : W → Matrix (Fin q) (Fin q) ℂ) (μ : L) (a : ℂ) : legTraceR (a • Λ') B h μ = a * legTraceR Λ' B h μ := by
  simp only [legTraceR, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- A map of the objects read on the second letter is carried onto the passage of the lift. -/
theorem legTraceR_mul_right {Xo' : Type} [Fintype Xo'] [DecidableEq Xo']
    (Λ' : Matrix (Xo × (G × (Fin q × Unit))) ((Fin q × Unit) × L) ℂ) (B : Matrix W Xo' ℂ) (K : Matrix Xo' Xo ℂ)
    (h : W → Matrix (Fin q) (Fin q) ℂ) (μ : L) :
    legTraceR Λ' (B * K) h μ =
      legTraceR ((K ⊗ₖ (1 : Matrix (G × (Fin q × Unit)) (G × (Fin q × Unit)) ℂ)) * Λ') B h μ := by
  unfold legTraceR
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq,
    ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum, Finset.univ_unique,
    Finset.sum_singleton]
  calc _ = ∑ x, ∑ ζ, ∑ w, Λ' (x, (g, (c, ()))) ((o, ()), μ) * (B w ζ * K ζ x * h w o c) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ ζ, ∑ x, ∑ w, Λ' (x, (g, (c, ()))) ((o, ()), μ) * (B w ζ * K ζ x * h w o c) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun ζ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => ?_
        simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, PUnit.default_eq_unit]
        ring

/-- A map of the lifts after the passage comes out of the trace. -/
theorem legTraceR_mul_kron {L' : Type} [Fintype L'] [DecidableEq L']
    (Λ' : Matrix (Xo × (G × (Fin q × Unit))) ((Fin q × Unit) × L') ℂ) (B : Matrix W Xo ℂ) (Fm : Matrix L' L ℂ)
    (h : W → Matrix (Fin q) (Fin q) ℂ) (l : L) :
    legTraceR (Λ' * ((1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) ⊗ₖ Fm)) B h l =
      ∑ μ, legTraceR Λ' B h μ * Fm μ l := by
  unfold legTraceR
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq,
    and_true, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.univ_unique, Finset.sum_singleton, Finset.sum_mul, Finset.mul_sum]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, PUnit.default_eq_unit]
  simp only [Finset.sum_comm (γ := L')]
  refine Finset.sum_congr rfl fun μ _ => ?_
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun ζ _ => Finset.sum_congr rfl fun w _ => ?_
  ring

end TraceRight

section LiftTraceRight

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}
  {d : FineCodeData M.X charts.right charts.left}

/-- **The lift carried back past `V` from the right and cut at the place**: `φ^*` after the identification of
`V ⊗ X̲` with `(𝒪 ⊗ V) ⊗_𝒪 X^♮`, a map `V ⊗ X̲ → X ⊗ (𝒪 ⊗ V)` (the map `b′` of Step 6 before the action). -/
def liftPastLegInv (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) :
    Matrix (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q [true])) (strType q [true] × Y.Λ.L) ℂ :=
  Y.Λ.φᴴ * freeL ((shoreKindCharts M).strCarrier [true]) Y.Λ.bim.l

/-- **The action of the lift of an object entering from the right on the doubled wire**: the lift is carried back
past `V` and cut at the place (`liftPastLegInv`), the object acts at the junction by `a`:
`υ′(c ⊗ m; l) = Σ_{g, m', x} φ̃(x, (g, m'); m, l) a(x)(c ⊗ m')`. -/
def liftPairActRight (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX)
    (a : Xo → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    Matrix (Fin q × Fin q) ((Fin q × Fin q) × Y.Λ.L) ℂ :=
  Matrix.of fun o p => ∑ g, ∑ c : Fin q, ∑ x, liftPastLegInv Y (x, (g, (c, ()))) ((p.1.2, ()), p.2) *
    a x o (p.1.1, c)

/-- **The trace over `Vᵛ` of the right action** ("The trace over one leg", for the element entering from the right):
closing the leg `Vᵛ`, the first letter contributes the trace `1/ν` of its matrix (the right action on `H` being the
transpose of the left action on `M`), and what is left is the trace over `V` of the second letter, read on the object
by `r^* ι`. -/
theorem trace_liftPairActRight (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX)
    (ι : Matrix (stringWire d (pairWord true)) Xo ℂ) (l : Y.Λ.L) :
    ∑ o, liftPairActRight Y (pairHatAct d true ι) o (o, l) =
      ((loopHatNorm pair.rightSupport pair.leftSupport : ℝ) : ℂ) *
        legTraceR (liftPastLegInv Y) ((pairRightIns d true)ᴴ * ι) (loopHat d true) l := by
  have hν : ∀ w : stringWire d (loopWord true), ∑ o, loopHat d true w o o =
      ((loopHatNorm pair.rightSupport pair.leftSupport : ℝ) : ℂ) := fun w =>
    trace_fineCornerOf_mul d false w.1 w.2.1
  have hB : ∀ (x : Xo) (o c : Fin q), ∑ w, ((pairRightIns d true)ᴴ * ι) w x * loopHat d true w o c =
      ∑ z, ι z x * loopHat d true (pairSplit d true z).2 o c := by
    intro x o c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pairRightIns, Matrix.of_apply, apply_ite star,
      star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold legTraceR
  simp only [hB]
  simp only [liftPairActRight, pairHatAct, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← hν (pairSplit d true z).1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  ring

end LiftTraceRight

section FreeNatural

variable {F : CodeFamily Bool} {Yt : Type} [Fintype Yt] [DecidableEq Yt]

/-- A map of the lifts commuting with the left actions passes the identification `V ⊗ X̲ ≅ (𝒪 ⊗ V) ⊗_𝒪 X^♮`. -/
theorem freeL_mul_natural {L L' : Type} [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L'] (Pc : F.Carrier Yt)
    {l : (F.Tup bundleSort → ℂ) → Matrix L L ℂ} {l' : (F.Tup bundleSort → ℂ) → Matrix L' L' ℂ} (fl : Matrix L' L ℂ)
    (h : ∀ η, fl * l η = l' η * fl) :
    ((1 : Matrix (F.Tup bundleSort × Yt) (F.Tup bundleSort × Yt) ℂ) ⊗ₖ fl) * freeL Pc l =
      freeL Pc l' * ((1 : Matrix Yt Yt ℂ) ⊗ₖ fl) := by
  rw [freeL, freeL, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, h]

end FreeNatural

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

/-- **The lift `g̲` of the right insertion of the centre into `J`.** -/
def centreJLiftRight :
    Matrix (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H
      (centreWithProduct M xfer roots conj keep positive d hpc).code.H ℂ :=
  (BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc
    (B := (centreWithProduct M xfer roots conj keep positive d hpc).B)
    (B' := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B)
    (centreRightMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) (hpc := hpc))).choose

theorem centreJLiftRight_isLift :
    IsLiftOf (centreWithProduct M xfer roots conj keep positive d hpc).B.base
      (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B.base
      (centreRightMap M xfer roots conj keep positive d hpc) (centreJLiftRight M xfer roots conj keep positive d hpc) :=
  (BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc
    (B := (centreWithProduct M xfer roots conj keep positive d hpc).B)
    (B' := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B)
    (centreRightMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) (hpc := hpc))).choose_spec

/-- The adjoint `g^*` of the right insertion of the centre into `J`. -/
def insAdjRight : Matrix (centreWithProduct M xfer roots conj keep positive d hpc).B.X.Xo
    (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.Xo ℂ :=
  (centreRightMap M xfer roots conj keep positive d hpc)ᴴ

/-- The adjoint `g̲^*` of the lift of the right insertion of the centre into `J`. -/
def insLiftAdjRight : Matrix (centreWithProduct M xfer roots conj keep positive d hpc).B.base.Λ.L
    (pairLoopsBundle M xfer roots conj keep positive d hpc true).base.Λ.L ℂ :=
  (centreJLiftRight M xfer roots conj keep positive d hpc)ᴴ

variable {M xfer roots conj keep positive d hpc}

/-- **(15.k) for the right insertion, on the objects**: `g^* g = ct`. -/
theorem centreRightMap_gram :
    (centreRightMap M xfer roots conj keep positive d hpc)ᴴ * centreRightMap M xfer roots conj keep positive d hpc =
      centreGramScale M xfer roots conj keep positive d hpc • 1 := by
  have hI := incl_centreRight₀ (centreIncl_iso (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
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
  have h0 : (centreRight₀ d true ιZ ιJ)ᴴ * centreRight₀ d true ιZ ιJ =
      (Fintype.card (stringWire d (loopWord true)) : ℂ) • 1 := by
    have e : (centreRight₀ d true ιZ ιJ)ᴴ * centreRight₀ d true ιZ ιJ =
        (ιJ * centreRight₀ d true ιZ ιJ)ᴴ * (ιJ * centreRight₀ d true ιZ ιJ) := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ιJᴴ, hJ, Matrix.one_mul]
    rw [e, hI, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (pairRightIns d true)ᴴ,
      pairRightIns_gram, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hZ]
  have hr2 : centreInsertRatio M xfer roots conj keep positive d hpc *
      centreInsertRatio M xfer roots conj keep positive d hpc =
      ((pairLoopsScale M xfer roots conj keep positive d hpc true : ℝ) : ℂ) /
        ((centreScale M xfer roots conj keep positive d hpc : ℝ) : ℂ) := by
    unfold centreInsertRatio
    rw [div_mul_div_comm, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (pairLoopsScale_pos M xfer roots conj keep positive d hpc true).le,
      Real.mul_self_sqrt (centreScale_pos M xfer roots conj keep positive d hpc).le]
  unfold centreRightMap
  rw [Matrix.conjTranspose_smul, centreInsertRatio_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h0, smul_smul,
    hr2]
  rfl

/-- **(15.k) on the bundles for the right insertion**: `g̲^* g̲ = ct`. -/
theorem centreJLiftRight_gram :
    HMul.hMul (centreJLiftRight M xfer roots conj keep positive d hpc)ᴴ
        (centreJLiftRight M xfer roots conj keep positive d hpc) =
      centreGramScale M xfer roots conj keep positive d hpc • 1 := by
  have hf := centreJLiftRight_isLift M xfer roots conj keep positive d hpc
  have h1 := isLiftOf_comp_of hf (isLiftOf_adjoint hpc hf)
  rw [centreRightMap_gram] at h1
  exact isLiftOf_unique hpc h1 (isLiftOf_smul_of (isLiftOf_one_lift _) _)

/-- **The lift of the right insertion is a homomorphism of the bundled products**: `g̲ m̲_Z = m̲_J (g̲ ⊗ g̲)`. -/
theorem centreJLiftRight_mul :
    HMul.hMul (centreJLiftRight M xfer roots conj keep positive d hpc)
        (centreWithProduct M xfer roots conj keep positive d hpc).code.m =
      HMul.hMul (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.m
        (centreJLiftRight M xfer roots conj keep positive d hpc ⊗ₖ
          centreJLiftRight M xfer roots conj keep positive d hpc) :=
  bundleCode_hom_mul (W := centreWithProduct M xfer roots conj keep positive d hpc)
    (W' := pairLoopsWithProduct M xfer roots conj keep positive d hpc true)
    (centreJLiftRight_isLift M xfer roots conj keep positive d hpc) centreRightMap_mul

/-- **The lift of the right insertion carries the bundled unit to the bundled unit**: `g̲ η̲_Z = η̲_J`. -/
theorem centreJLiftRight_unit :
    HMul.hMul (centreJLiftRight M xfer roots conj keep positive d hpc)
        (centreWithProduct M xfer roots conj keep positive d hpc).code.η =
      (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.η :=
  bundleCode_hom_unit (W := centreWithProduct M xfer roots conj keep positive d hpc)
    (W' := pairLoopsWithProduct M xfer roots conj keep positive d hpc true)
    (centreJLiftRight_isLift M xfer roots conj keep positive d hpc) centreRightMap_unit

/-- **On `J` the map `𝟙^* ⊗ 1` is a multiple of `g^*`**: `r^* ι_J = ι_Z (t/s)⁻¹ g^*`, the first letter of a pair of
loops of grade zero read against the unit leaving an element of the centre. -/
theorem pairRightIns_adj_incl :
    (pairRightIns d true)ᴴ * jIncl M xfer roots conj keep positive d hpc =
      zIncl M xfer roots conj keep positive d hpc *
        ((centreInsertRatio M xfer roots conj keep positive d hpc)⁻¹ •
          insAdjRight M xfer roots conj keep positive d hpc) := by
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
  have hf : insAdjRight M xfer roots conj keep positive d hpc = centreInsertRatio M xfer roots conj keep positive d hpc •
      ((zIncl M xfer roots conj keep positive d hpc)ᴴ * (pairRightIns d true)ᴴ *
        jIncl M xfer roots conj keep positive d hpc) := by
    unfold insAdjRight
    rw [centreRightMap, Matrix.conjTranspose_smul, centreInsertRatio_star, centreRight₀, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rfl
  set ιJ := jIncl M xfer roots conj keep positive d hpc
  set ιZ := zIncl M xfer roots conj keep positive d hpc
  have hEι : pairLoopsProj d true * ιJ = ιJ := by rw [← hJp, Matrix.mul_assoc, hJ, Matrix.mul_one]
  rw [hf, smul_smul, inv_mul_cancel₀ hr, one_smul]
  calc (pairRightIns d true)ᴴ * ιJ = (pairRightIns d true)ᴴ * pairLoopsProj d true * ιJ := by
        rw [Matrix.mul_assoc, hEι]
    _ = centreProj d true * (pairRightIns d true)ᴴ * pairLoopsProj d true * ιJ := by
        rw [centre_pairRightIns_adj d]
    _ = ιZ * (ιZᴴ * (pairRightIns d true)ᴴ * ιJ) := by
        rw [Matrix.mul_assoc _ (pairLoopsProj d true), hEι, ← hZp]
        simp only [Matrix.mul_assoc]

/-- **The lifts carried back past `V` carry `g̲^*` to `g^*`**: `(g^* ⊗ 1) φ̃_J = φ̃_Z (1 ⊗ g̲^*)`. -/
theorem liftPastLegInv_insLiftAdjRight :
    (insAdjRight M xfer roots conj keep positive d hpc ⊗ₖ
        (1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [true])
          ((shoreFamily M).Tup bundleSort × strType q [true]) ℂ)) *
        liftPastLegInv (pairLoopsBundle M xfer roots conj keep positive d hpc true).base =
      liftPastLegInv (centreWithProduct M xfer roots conj keep positive d hpc).B.base *
        ((1 : Matrix (strType q [true]) (strType q [true]) ℂ) ⊗ₖ insLiftAdjRight M xfer roots conj keep positive d hpc) := by
  have hg := centreJLiftRight_isLift M xfer roots conj keep positive d hpc
  have hadj : IsLiftOf (pairLoopsBundle M xfer roots conj keep positive d hpc true).base
      (centreWithProduct M xfer roots conj keep positive d hpc).B.base
      (insAdjRight M xfer roots conj keep positive d hpc) (insLiftAdjRight M xfer roots conj keep positive d hpc) :=
    isLiftOf_adjoint hpc hg
  have hφ := congrArg Matrix.conjTranspose hg.2.1
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at hφ
  unfold liftPastLegInv
  rw [← Matrix.mul_assoc]
  unfold insAdjRight
  erw [hφ]
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  exact freeL_mul_natural _ _ (fun η => (hadj.1 η).1)

/-- **The trace form of the right action read on `J`** ("The insertion on the other side"): the trace over `V` of the
lift of `J` entering from the right, read through the second letter, is `(t/s)⁻¹ (tr b′) g̲^*`,
`Σ_μ (t/s)⁻¹ tr b′(μ) g̲^*(μ, λ)`. -/
theorem legTraceR_pairRightIns (l : (pairLoopsBundle M xfer roots conj keep positive d hpc true).base.Λ.L) :
    legTraceR (liftPastLegInv (pairLoopsBundle M xfer roots conj keep positive d hpc true).base)
        ((pairRightIns d true)ᴴ * jIncl M xfer roots conj keep positive d hpc) (loopHat d true) l =
      ∑ μ, (centreInsertRatio M xfer roots conj keep positive d hpc)⁻¹ *
          legTraceR (liftPastLegInv (centreWithProduct M xfer roots conj keep positive d hpc).B.base)
            (zIncl M xfer roots conj keep positive d hpc) (loopHat d true) μ *
        insLiftAdjRight M xfer roots conj keep positive d hpc μ l := by
  rw [pairRightIns_adj_incl, legTraceR_mul_right, Matrix.smul_kronecker, Matrix.smul_mul, legTraceR_smul,
    liftPastLegInv_insLiftAdjRight, legTraceR_mul_kron, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  ring

/-- **The trace over `Vᵛ` of the right action of `J`** (Lemma 15.17(b), Step 6): for the lift of `J` entering from the
right, `Σ_o υ′(o; o, λ) = ν (t/s)⁻¹ Σ_μ tr b′(μ) g̲^*(μ, λ)`. -/
theorem trace_slice_rightAct (l : (pairLoopsBundle M xfer roots conj keep positive d hpc true).base.Λ.L) :
    ∑ o, liftPairActRight (pairLoopsBundle M xfer roots conj keep positive d hpc true).base
        (pairHatAct d true (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl) o (o, l) =
      ∑ μ, ((loopHatNorm pair.rightSupport pair.leftSupport : ℝ) : ℂ) *
          ((centreInsertRatio M xfer roots conj keep positive d hpc)⁻¹ *
            legTraceR (liftPastLegInv (centreWithProduct M xfer roots conj keep positive d hpc).B.base)
              (zIncl M xfer roots conj keep positive d hpc) (loopHat d true) μ) *
        insLiftAdjRight M xfer roots conj keep positive d hpc μ l := by
  rw [trace_liftPairActRight]
  erw [legTraceR_pairRightIns]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  ring

end Bundles

end SymPlGH.Paper.Section15Steps

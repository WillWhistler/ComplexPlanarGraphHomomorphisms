module

public import SymPlGH.Paper.Section15StepsLiftsPassagesConcrete
public import SymPlGH.Paper.Section15StepsLiftsRuleProduct
public import SymPlGH.Paper.Section15StepsLiftsRuleProductStrings
public import SymPlGH.Paper.Section15StepsLiftsSecondWayString
public import SymPlGH.Paper.Section15StepsSingleLiftsStatements

/-!
# Section 15.11, Lemma 15.50 ((10f) Strings of single wires and their maps) at the passages of Lemma 15.39

At a place `p_c` of a list of numbers of both kinds, for the passages `bothSidesFP` of Lemma 15.39, every string of
copies of `F_L`, `F_R` and their duals has a lift with passages through the strings of legs, for which (L1), (L2) and
(L3) hold with the maps of `𝔉₁`.

* `prodLift_tensor`: the lift of a product of maps is the product of the lifts, read through the identifications of
  the lifts of the juxtapositions with the products of the lifts over `𝒩`, for any unitary juxtapositions.
* `stringJuxt_conj_kron`: the product of two maps between strings, read through `stringJuxt`, is their product on the
  juxtaposed strings.
* `strMul_mul_conjTranspose`: `μ μ^* = 1` for the product of a single wire.
* `Corner.bothSides_stringLifts`: **Lemma 15.50 ((10f))**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section General

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}

/-- **The product of two maps between strings, read through the juxtapositions**: `j'^* (f ⊗ f') j` is `f ⊗ f'` on
the juxtaposed strings. -/
theorem stringJuxt_conj_kron {L₁ L₁' L₂ L₂' : List FineLetter} (f₁ : Matrix (stringWire d L₁') (stringWire d L₁) ℂ)
    (f₂ : Matrix (stringWire d L₂') (stringWire d L₂) ℂ) :
    (stringJuxt d L₁' L₂')ᴴ * (f₁ ⊗ₖ f₂) * stringJuxt d L₁ L₂ =
      (f₁ ⊗ₖ f₂).submatrix (stringAppendEquiv d L₁' L₂') (stringAppendEquiv d L₁ L₂) := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (stringAppendEquiv d L₁ L₂ y)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (stringAppendEquiv d L₁' L₂' x)]
    · simp [stringJuxt]
    · intro p _ hp
      simp only [stringJuxt, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [if_neg (fun e => hp e.symm), star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro p _ hp
    simp only [stringJuxt, Matrix.of_apply]
    rw [if_neg (fun e => hp e.symm), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The product of a single wire is a coisometry**: `μ μ^* = 1`, since `μ^*` copies a basis vector. -/
theorem strMul_mul_conjTranspose (b : Bool) : strMul d b * (strMul d b)ᴴ = 1 := by
  let j : Matrix (stringWire d [(b, false)] × stringWire d [(b, false)]) (stringWire d [(b, false), (b, false)]) ℂ :=
    stringJuxt d [(b, false)] [(b, false)]
  have h := stringJuxt_mul_strMul_adjoint (d := d) b j rfl
  have hj : jᴴ * j = 1 := (stringJuxt_unitary (d := d) [(b, false)] [(b, false)]).1
  have e : strMul d b * (strMul d b)ᴴ = (strMul d b * jᴴ) * (j * (strMul d b)ᴴ) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc jᴴ, hj, Matrix.one_mul]
  rw [e, h]
  have h' : strMul d b * jᴴ =
      (Matrix.of fun (p : stringWire d [(b, false)] × stringWire d [(b, false)]) (x : stringWire d [(b, false)]) =>
        if p.1 = x ∧ p.2 = x then (1 : ℂ) else 0)ᴴ := by
    rw [← h, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h']
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hxy : x = y
  · subst hxy
    rw [Finset.sum_eq_single x, Finset.sum_eq_single x]
    · simp
    · intro p _ hp; simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro p _ hp
      refine Finset.sum_eq_zero fun p' _ => ?_
      simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hxy]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun p' _ => ?_
    by_cases h1 : p = x
    · subst h1
      by_cases h2 : p' = p
      · subst h2
        simp [hxy]
      · simp [h2]
    · simp [h1]

variable {N : ℕ} {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {Xo Xo' Xo'' Xo₁ Xo₁' Xo₁'' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo'] [Fintype Xo'']
  [DecidableEq Xo''] [Fintype Xo₁] [DecidableEq Xo₁] [Fintype Xo₁'] [DecidableEq Xo₁'] [Fintype Xo₁'']
  [DecidableEq Xo₁'']
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo')
    (Xo' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX'' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo'')
    (Xo'' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX₁ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo₁)
    (Xo₁ × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX₁' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo₁')
    (Xo₁' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX₁'' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo₁'')
    (Xo₁'' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

/-- **The lift of a product of maps** ((L2)): for unitary juxtapositions `j`, `j₁`, identifications `U`, `U₁` of the
lifts of the juxtapositions with the products of the lifts, and lifts `f^♮`, `f'^♮`, `F^♮` of `f`, `f'` and of
`j₁^* (f ⊗ f') j`, `U₁ F^♮ = (f^♮ ⊗ f'^♮) U`. -/
theorem prodLift_tensor (hpc : IsPlace M sort pc)
    {Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX} {Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX'}
    {Y'' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo'' cX''}
    {Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo₁ cX₁}
    {Y₁' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo₁' cX₁'}
    {Y₁'' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo₁'' cX₁''}
    {j : Matrix (Xo × Xo') Xo'' ℂ} {j₁ : Matrix (Xo₁ × Xo₁') Xo₁'' ℂ} (hj : jᴴ * j = 1) (hj₁ : j₁ * j₁ᴴ = 1)
    (hj₁' : j₁ᴴ * j₁ = 1)
    {U : Matrix (Y.Λ.L × Y'.Λ.L) Y''.Λ.L ℂ} {U₁ : Matrix (Y₁.Λ.L × Y₁'.Λ.L) Y₁''.Λ.L ℂ}
    (hU : IsProductLift Y Y' Y'' j U) (hU₁ : IsProductLift Y₁ Y₁' Y₁'' j₁ U₁)
    {f : Matrix Xo₁ Xo ℂ} {f' : Matrix Xo₁' Xo' ℂ} {fl : Matrix Y₁.Λ.L Y.Λ.L ℂ} {fl' : Matrix Y₁'.Λ.L Y'.Λ.L ℂ}
    {Fl : Matrix Y₁''.Λ.L Y''.Λ.L ℂ} (hfl : IsLiftOf Y Y₁ f fl) (hfl' : IsLiftOf Y' Y₁' f' fl')
    (hFl : IsLiftOf Y'' Y₁'' (j₁ᴴ * (f ⊗ₖ f') * j) Fl) : U₁ * Fl = (fl ⊗ₖ fl') * U := by
  refine cancel_phi Y''.Λ.φ (legSize M) (shore_size_ne_zero M) (lift_ptrL_phi hpc Y'') ?_
  have hφU : (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ U * Y''.Λ.φ =
      prodPhi Y Y' * (j ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ)) := by
    have k := hU.2.2.2.2.2.1
    rw [← prodPhi_eq_kron] at k
    rw [← k, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hj, Matrix.one_kronecker_one,
      Matrix.mul_one]
  have hφU₁ : (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ U₁ * Y₁''.Λ.φ =
      prodPhi Y₁ Y₁' * (j₁ ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ)) := by
    have k := hU₁.2.2.2.2.2.1
    rw [← prodPhi_eq_kron] at k
    rw [← k, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hj₁', Matrix.one_kronecker_one,
      Matrix.mul_one]
  have e1 : (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ (U₁ * Fl) =
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ U₁) *
        ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ Fl) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have e2 : (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ ((fl ⊗ₖ fl') * U) =
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ (fl ⊗ₖ fl')) *
        ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ U) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [e1, e2, Matrix.mul_assoc, ← hFl.2.1, ← Matrix.mul_assoc, hφU₁, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, ← Matrix.mul_assoc j₁, ← Matrix.mul_assoc j₁, hj₁, Matrix.one_mul, Matrix.mul_assoc,
    hφU, ← Matrix.mul_assoc, prodPhi_lift hfl hfl', Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

end General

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

namespace Corner

variable {N : ℕ} {sort : Fin (N + 1) → Bool}

/-- **Lemma 15.50 ((10f) Strings of single wires and their maps)** at the passages of Lemma 15.39: at the place `c`,
every string `X` of copies of `F_L`, `F_R` and their duals has a lift `X^♮_c` with passages `R^c_{X,T}` through the
strings of legs, for which (L1), (L2) and (L3) hold with the maps of `𝔉₁`: every map of `𝔉₁` has exactly one lift,
lifting respects adjoints and composition, the lifted maps commute with the passages through the strings of legs,
the lift of a juxtaposition is the product of the lifts over `𝒩` (with the lifts of the maps), and
`p_c X^♮ = p_c 𝒩 ⊗ X`; the lifted product of a single wire satisfies `μ^♮ (μ^♮)^* = 1`, and the lift of a single wire
has a lifted unit. -/
theorem bothSides_stringLifts {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    stringLifts_statement (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))
      (bothSidesFP M xfer roots conj keep positive d sort hpc) := by
  have hR := bothSides_capConcat_rows M xfer roots conj keep positive
  have hC := bothSides_capConcat_cols M xfer roots conj keep positive
  have h39 := finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc
  have hex := bothSides_lifts_exist M xfer roots conj keep positive d hR hC hpc
  let Ys := fun L : List FineLetter => (hex.2 L).some
  obtain ⟨hunique, hadj, hcomp⟩ := stringLift_maps hpc h39 Ys
  refine ⟨Ys, fun L => bothSides_rule_L1_string M xfer roots conj keep positive d hR hC hpc (Ys L),
    fun L => bothSides_rule_L3_string M xfer roots conj keep positive d hR hC hpc (Ys L), hunique, hadj, hcomp,
    fun L L' f fl hf hfl T => isLiftOf_passage hpc hfl T
      (bothSides_stringNatural M xfer roots conj keep positive d hR hC hpc hf T),
    fun L L' => rule_L2_product_string hpc L L' (Ys L) (Ys L') (Ys (L ++ L')), ?_, fun b => ⟨?_, ?_⟩⟩
  · intro L₁ L₁' L₂ L₂' f₁ f₂ fl₁ fl₂ Fl U U' _ _ hfl₁ hfl₂ hFl hU hU'
    rw [← stringJuxt_conj_kron] at hFl
    exact prodLift_tensor hpc (stringJuxt_unitary (d := d) L₁ L₂).1 (stringJuxt_unitary (d := d) L₁' L₂').2
      (stringJuxt_unitary (d := d) L₁' L₂').1 hU hU' hfl₁ hfl₂ hFl
  · intro μl hμ
    have h1 := isLiftOf_comp_lift (isLiftOf_adjoint hpc hμ) hμ
    rw [strMul_mul_conjTranspose] at h1
    exact isLiftOf_unique hpc h1 (isLiftOf_one_lift (Ys [(b, false)]))
  · exact liftedString_unit_exists hpc h39 (Ys [(b, false)])

end Corner

end SymPlGH.Paper.Section15Steps

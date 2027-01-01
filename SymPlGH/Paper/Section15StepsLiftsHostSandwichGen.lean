module

public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsReadoutGen
public import SymPlGH.Paper.Section15StepsLiftsEncodingMoritaGen
public import SymPlGH.Paper.Section15StepsLiftsEncodingGen
public import SymPlGH.Paper.Section15StepsLiftsHostSandwich

/-!
# The passages of a lift through the host and through the padded strings over a variable `K`

The declarations of `Section15StepsLiftsHostSandwich` that depend on the charts of the wires, restated for any charts `K`
over the coarse label wires of the shores (the charts of the shore and those with the legs exchanged, Lemma 15.17(a)),
with the passages `FP T` of the fine classes through the padded strings of `K`. Each name carries the suffix `Gen`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) (sort) → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The passage of an object through the host, read on `M ⊗ H`**: `D_host = (C^* ⊗ 1) c_{X,E} (1 ⊗ C)`,
`C = ε_{V,Vᵛ}`. -/
def liftHostPassGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    (cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ) :
    Matrix (((G × strType q [true]) × (G × strType q [false])) × Xo)
      (Xo × ((G × strType q [true]) × (G × strType q [false]))) ℂ :=
  ((strConcatTo K sort [true] [false] (padded []) rfl)ᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cX [] *
    ((1 : Matrix Xo Xo ℂ) ⊗ₖ strConcatTo K sort [true] [false] (padded []) rfl)

/-- **The balance of `M ⊗_𝒩 X^♮` fixes `φ`**: `B φ = φ`, when the leg `M` is cut by an idempotent. -/
theorem balance_mul_phiGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) :
    balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [true])) Y.Λ.bim.l * Y.Λ.φ =
      Y.Λ.φ := by
  set Bl := balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [true])) Y.Λ.bim.l
    with hBl
  have hidem : Bl * Bl = Bl := balanceWith_idem
    (isRightActionOf_adjRight (Y := strType q [true]) (sort := sort) (K.strCarrier [true]))
    Y.Λ.bim.isLeftActionOf
  have hcomm : Bl * (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) =
      (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Bl := by
    rw [hBl, balanceWith, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, legMs, adjLeft_adjRight_comm]
  have hsrc : Y.Λ.φᴴ * Y.Λ.φ = (1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc := Y.Λ.φ_source
  have hsi : ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) =
      (1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hP]
  have hpi : Y.Λ.φ * (Y.Λ.φᴴ * Y.Λ.φ) = Y.Λ.φ := by
    rw [hsrc]; exact mul_balance_of_gram _ _ hsrc hsi
  have hrng : Y.Λ.φ * Y.Λ.φᴴ = (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Bl := Y.Λ.φ_range
  calc Bl * Y.Λ.φ = Bl * (Y.Λ.φ * Y.Λ.φᴴ * Y.Λ.φ) := by rw [Matrix.mul_assoc, hpi]
    _ = (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (Bl * Bl) * Y.Λ.φ := by
        rw [hrng, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm]
        simp only [Matrix.mul_assoc]
    _ = Y.Λ.φ := by rw [hidem, ← hrng, Matrix.mul_assoc, hpi]

/-- **(60b), the host: `D_host = (1_M ⊗ ψ)(φ ⊗ 1_H)`.** -/
theorem liftHostPass_eqGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) :
    liftHostPassGen (K := K) cX =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.ψ).submatrix
          (Equiv.prodAssoc (G × strType q [true]) (G × strType q [false]) Xo) id *
        (Y.Λ.φ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)).submatrix
          (Equiv.prodAssoc (G × strType q [true]) Y.Λ.L (G × strType q [false])).symm
          (Equiv.prodAssoc Xo (G × strType q [true]) (G × strType q [false])).symm := by
  set Cc := strConcatTo K sort [true] [false] (padded []) rfl with hCc
  set Ψ' := ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Y.Λ.ψ).submatrix
    (Equiv.prodAssoc (G × strType q [true]) (G × strType q [false]) Xo) id with hΨ
  set Φ' := (Y.Λ.φ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)).submatrix
    (Equiv.prodAssoc (G × strType q [true]) Y.Λ.L (G × strType q [false])).symm
    (Equiv.prodAssoc Xo (G × strType q [true]) (G × strType q [false])).symm with hΦ
  have hhost : (Cc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Ψ' * Φ' = cX [] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Cc) := Y.Λ.host
  have hgram : Ccᴴ * Cc = balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [true]))
      (adjLeft (Y := strType q [false]) (shoreFamily M) sort) :=
    strConcat_adjoint_mul_succ K sort [true] [false]
  -- the balance of `M ⊗_𝒩 H` slides through `1 ⊗ ψ` to that of `M ⊗_𝒩 X^♮`
  have hslide : (balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [true]))
        (adjLeft (Y := strType q [false]) (shoreFamily M) sort) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Ψ' =
      Ψ' * (balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [true])) Y.Λ.bim.l ⊗ₖ
        (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)).submatrix
          (Equiv.prodAssoc (G × strType q [true]) Y.Λ.L (G × strType q [false])).symm
          (Equiv.prodAssoc (G × strType q [true]) Y.Λ.L (G × strType q [false])).symm := by
    have hterm : ∀ a b : G,
        ((adjRight (shoreFamily M) sort (K.strCarrier [true]) (Pi.single a 1) ⊗ₖ
            adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single b 1)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Ψ' =
          Ψ' * ((adjRight (shoreFamily M) sort (K.strCarrier [true]) (Pi.single a 1) ⊗ₖ
            Y.Λ.bim.l (Pi.single b 1)) ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)).submatrix
              (Equiv.prodAssoc (G × strType q [true]) Y.Λ.L (G × strType q [false])).symm
              (Equiv.prodAssoc (G × strType q [true]) Y.Λ.L (G × strType q [false])).symm := fun a b =>
      kron_slide_one_kron _ _ _ _ (Y.Λ.ψ_left (Pi.single b 1)).symm
    simp only [balanceWith, sum_kronecker_right, submatrix_finsum, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_kronecker,
      Matrix.submatrix_smul, Matrix.smul_mul, Matrix.mul_smul, hterm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Matrix.mul_smul]
    rfl
  have habs : (balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [true])) Y.Λ.bim.l ⊗ₖ
        (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)).submatrix
          (Equiv.prodAssoc (G × strType q [true]) Y.Λ.L (G × strType q [false])).symm
          (Equiv.prodAssoc (G × strType q [true]) Y.Λ.L (G × strType q [false])).symm * Φ' = Φ' := by
    rw [hΦ, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, balance_mul_phiGen Y hP]
  calc liftHostPassGen cX = (Ccᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (cX [] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Cc)) := by
        rw [liftHostPassGen, Matrix.mul_assoc]
    _ = ((Ccᴴ * Cc) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Ψ' * Φ' := by
        rw [← hhost]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Ccᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)), ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    _ = Ψ' * Φ' := by rw [hgram, hslide, Matrix.mul_assoc, habs]

/-- **The host sandwich** `S = (Ω^* ⊗ 1)(1_H ⊗ D ⊗ 1_M)(1 ⊗ Ω)` on `H ⊗ X ⊗ M` of a passage
`D : X ⊗ M H → M H ⊗ X`: a pair `H M` is inserted at the right by `Ω`, `D` passes `X` through the first `M` and
the new `H`, and the first `H M` is closed by `Ω^*`. -/
def hostSandwichGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    (Dm : Matrix (((G × strType q [true]) × (G × strType q [false])) × Xo)
      (Xo × ((G × strType q [true]) × (G × strType q [false]))) ℂ) :
    Matrix ((G × strType q [false]) × (Xo × (G × strType q [true])))
      ((G × strType q [false]) × (Xo × (G × strType q [true]))) ℂ :=
  Matrix.of fun o i => ∑ h' : G × strType q [false], ∑ m'' : G × strType q [true],
    star (capVecGen M K sort pc (i.1, m'')) * capVecGen M K sort pc (h', o.2.2) *
      Dm ((m'', o.1), o.2.1) (i.2.1, (i.2.2, h'))

/-- **(60b), the host sandwich: `S_host = B A^*`**, `A`, `B` the two encodings of the lift. -/
theorem hostSandwich_liftHostPassGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) :
    hostSandwichGen (K := K) (M := M) (pc := pc) (liftHostPassGen (K := K) cX) = liftEncodingRGen Y * (liftEncodingGen (K := K) Y)ᴴ := by
  rw [liftHostPass_eqGen Y hP]
  ext ⟨h'', ξ'', m'⟩ ⟨h, ξ, m⟩
  simp only [hostSandwichGen, liftEncodingGen, liftEncodingRGen, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, star_sum, star_mul', star_star, Prod.mk.injEq, ite_and,
    ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  rw [sum_five_reorder]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The passage of an object through a string, read on `M ⊗ U ⊗ H`**:
`D_T = (C_T^* ⊗ 1) c_{X,T⁺} (1 ⊗ C_T)`. -/
def liftStringPassGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    (cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ)
    (T : List Bool) :
    Matrix ((((G × strType q [true]) × (G × strType q T)) × (G × strType q [false])) × Xo)
      (Xo × (((G × strType q [true]) × (G × strType q T)) × (G × strType q [false]))) ℂ :=
  ((padConc K sort T)ᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cX T *
    ((1 : Matrix Xo Xo ℂ) ⊗ₖ padConc K sort T)

/-- **(60b), the strings: `D_T = (1_{MU} ⊗ ψ)(1_M ⊗ R_T ⊗ 1_H)(φ ⊗ 1_{UH})`.** -/
theorem liftStringPass_eqGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) (T : List Bool) :
    liftStringPassGen (K := K) cX T =
      padA2 (Mt := G × strType q [true]) (Ut := G × strType q T) Y.Λ.ψ * padA3 (Ht := G × strType q [false]) (Y.R T) *
        padA4 (Ut := G × strType q T) (Ht := G × strType q [false]) Y.Λ.φ := by
  have hpass := Y.isPass T
  have hgen : padGen (padConc K sort T) Y.Λ.ψ Y.Λ.φ (Y.R T) = cX T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ padConc K sort T) := hpass.2.2.2.2
  set BMU := balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [true]))
    (adjLeft (Y := strType q T) (shoreFamily M) sort) with hBMU
  set BML := balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [true])) Y.Λ.bim.l
    with hBML
  have hgram := padConc_gram_succ K sort T
  -- the balance of `M U` passes `1 ⊗ R ⊗ 1` as that of `M L`
  have hMU : onMU (Lt := Y.Λ.L) (Ht := G × strType q [false]) BMU * padA3 (Y.R T) =
      padA3 (Y.R T) * srcML BML := by
    rw [hBMU, hBML, balanceWith, balanceWith, onMU_sum, srcML_sum, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [onMU_smul, srcML_smul, Matrix.smul_mul, Matrix.mul_smul,
      padA3_srcML_kron (Y.R T) _ _ _ (hpass.2.2.1 (Pi.single p.2 1))]
  have hUL := onUL_padA3_of (Mt := G × strType q [true]) (Ht := G × strType q [false]) _ (Y.R T)
    (isLiftPassage_target_succ Y.Λ hpass)
  calc liftStringPassGen cX T
      = (((padConc K sort T)ᴴ * padConc K sort T) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
          padA2 (Mt := G × strType q [true]) (Ut := G × strType q T) Y.Λ.ψ *
          padA3 (Ht := G × strType q [false]) (Y.R T) * padA4 (Ut := G × strType q T) (Ht := G × strType q [false]) Y.Λ.φ := by
        rw [liftStringPassGen, Matrix.mul_assoc _ (cX T), ← hgen, padGen]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (_ ⊗ₖ (1 : Matrix Xo Xo ℂ)) (padConc K sort T ⊗ₖ (1 : Matrix Xo Xo ℂ)),
          ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    _ = padA2 (Mt := G × strType q [true]) (Ut := G × strType q T) Y.Λ.ψ * onMU BMU *
          onUL (Mt := G × strType q [true]) (balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier T)) Y.Λ.bim.l) *
          padA3 (Ht := G × strType q [false]) (Y.R T) * padA4 (Ut := G × strType q T) (Ht := G × strType q [false]) Y.Λ.φ := by
        rw [hgram, kron_one_mul_split, Matrix.mul_assoc (_ ⊗ₖ (1 : Matrix Xo Xo ℂ)) (_ ⊗ₖ (1 : Matrix Xo Xo ℂ)),
          padA2_onUL _ _ _ (lift_psi_balance_succ Y.Λ T), ← Matrix.mul_assoc, padA2_onMU]
    _ = _ := by
        rw [Matrix.mul_assoc _ (onUL _), hUL, Matrix.mul_assoc _ (onMU _), hMU]
        simp only [Matrix.mul_assoc]
        rw [srcML_mul_padA4, balance_mul_phiGen Y hP]

/-- **The string sandwich** `S_T = (Ω^* ⊗ 1)(1_H ⊗ D ⊗ 1_M)(1 ⊗ Ω)` of a passage
`D : X ⊗ M U H → M U H ⊗ X`, a map `H ⊗ X ⊗ M ⊗ U → U ⊗ H ⊗ X ⊗ M`. -/
def stringSandwichGen {Xo : Type} [Fintype Xo] [DecidableEq Xo] {T : List Bool}
    (Dm : Matrix ((((G × strType q [true]) × (G × strType q T)) × (G × strType q [false])) × Xo)
      (Xo × (((G × strType q [true]) × (G × strType q T)) × (G × strType q [false]))) ℂ) :
    Matrix ((G × strType q T) × ((G × strType q [false]) × (Xo × (G × strType q [true]))))
      (((G × strType q [false]) × (Xo × (G × strType q [true]))) × (G × strType q T)) ℂ :=
  Matrix.of fun o i => ∑ h' : G × strType q [false], ∑ m'' : G × strType q [true],
    star (capVecGen M K sort pc (i.1.1, m'')) * capVecGen M K sort pc (h', o.2.2.2) *
      Dm (((m'', o.1), o.2.1), o.2.2.1) (i.1.2.1, ((i.1.2.2, i.2), h'))

/-- **(60b), the strings: `S_T = (1_U ⊗ B) R_T (A^* ⊗ 1_U)`.** -/
theorem stringSandwich_liftStringPassGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) (T : List Bool) :
    stringSandwichGen (K := K) (M := M) (pc := pc) (liftStringPassGen (K := K) cX T) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ liftEncodingRGen Y) * Y.R T *
        ((liftEncodingGen (K := K) Y)ᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) := by
  rw [liftStringPass_eqGen Y hP T]
  ext ⟨u'', h'', ξ'', m'⟩ ⟨⟨h, ξ, m⟩, u⟩
  simp only [stringSandwichGen, padA2, padA3, padA4, liftEncodingGen, liftEncodingRGen, Matrix.of_apply, Matrix.mul_apply,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply,
    Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.refl_apply, Equiv.coe_refl, Prod.map_apply, id, star_sum, star_mul',
    star_star, Prod.mk.injEq, ite_and, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul,
    Finset.mul_sum]
  rw [sum_six_reorder]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **(60c), the host**: `λ₀⁻¹ S_host^* S_host = A A^*`. -/
theorem hostSandwich_gramGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (lam : ℂ) (hlam : lam ≠ 0)
    (hgram : legCap K sort pc * (legCap K sort pc)ᴴ = lam • 1)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hQ : legHs K sort pc * legHs K sort pc = legHs K sort pc) :
    lam⁻¹ • ((hostSandwichGen (K := K) (M := M) (pc := pc) (liftHostPassGen (K := K) cX))ᴴ * hostSandwichGen (K := K) (M := M) (pc := pc) (liftHostPassGen (K := K) cX)) =
      liftEncodingGen (K := K) Y * (liftEncodingGen (K := K) Y)ᴴ := by
  rw [hostSandwich_liftHostPassGen Y hP, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    show liftEncodingGen (K := K) Y * (liftEncodingRGen Y)ᴴ * (liftEncodingRGen Y * (liftEncodingGen (K := K) Y)ᴴ) =
      liftEncodingGen (K := K) Y * ((liftEncodingRGen Y)ᴴ * liftEncodingRGen Y) * (liftEncodingGen (K := K) Y)ᴴ by simp only [Matrix.mul_assoc],
    liftEncodingR_gramGen Y lam hgram hQ, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul,
    inv_mul_cancel₀ hlam, one_smul]

/-- **(60c), the strings**: `λ₀⁻¹ (1_U ⊗ S_host^*) S_T = (1_U ⊗ A) R_T (A^* ⊗ 1_U)`. -/
theorem stringSandwich_compressGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (lam : ℂ) (hlam : lam ≠ 0)
    (hgram : legCap K sort pc * (legCap K sort pc)ᴴ = lam • 1)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hQ : legHs K sort pc * legHs K sort pc = legHs K sort pc)
    (T : List Bool) :
    lam⁻¹ • (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ
        (hostSandwichGen (K := K) (M := M) (pc := pc) (liftHostPassGen (K := K) cX))ᴴ) *
        stringSandwichGen (K := K) (M := M) (pc := pc) (liftStringPassGen (K := K) cX T)) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ liftEncodingGen (K := K) Y) * Y.R T *
        ((liftEncodingGen (K := K) Y)ᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) := by
  rw [hostSandwich_liftHostPassGen Y hP, stringSandwich_liftStringPassGen Y hP T, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  have e : ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ (liftEncodingGen (K := K) Y * (liftEncodingRGen Y)ᴴ)) *
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ liftEncodingRGen Y) =
      lam • ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ liftEncodingGen (K := K) Y) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, liftEncodingR_gramGen Y lam hgram hQ,
      Matrix.mul_smul, Matrix.mul_one, Matrix.kronecker_smul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.smul_mul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hlam,
    one_smul]

end Shores

end SymPlGH.Paper.Section15Steps

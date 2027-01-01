module

public import SymPlGH.Paper.Section15GradeZeroEmbedding
public import SymPlGH.Paper.Section15GradeZeroUnitGram
public import SymPlGH.Paper.Section15StepsLiftsCrossJuxt
public import SymPlGH.Paper.Section15StepsLiftsOfMaps
public import SymPlGH.Paper.Section15StepsLiftsProductLift
public import SymPlGH.Paper.Section15StepsLiftsSecondWayCopy

/-!
# Section 15.11, Lemma 15.55 ((10k)), (K5): the lifted fusion identity

* `point_gram_side`: the part of grade zero of two letters of one side, read at a point of the second letter, is
  `s⁻¹`, `s` the number of the grades of the side.
* `raw_fusion`: the fusion identity `s (1 ⊗ Δ^*)(Π' ⊗ 1)(1 ⊗ Δ) = 1` of a letter, `Δ` the copying.
* `phiTwo_fusion`: the identity carried along the paddings of the lift.
* `lifted_fusion`: **(K5)**, `s (1 ⊗ μ^♮)(Π^♮ ⊗ 1)(1 ⊗ (μ^♮)^*) = 1` on `P ⊗_𝒩 P`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section PointGram

open SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record MarkedRectangularOperator SymPlGH.Paper.StepsFamilyNumbering

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d) (b : Bool)

/-- A sum beside a matrix. -/
theorem fusionSum_kron_left {ι A B C E : Type} [Fintype ι] (M : ι → Matrix A B ℂ) (N : Matrix C E ℂ) :
    (∑ i, M i) ⊗ₖ N = ∑ i, M i ⊗ₖ N := by
  ext a c'
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

/-- A matrix beside a sum. -/
theorem fusionSum_kron_right {ι A B C E : Type} [Fintype ι] (M : Matrix A B ℂ) (N : ι → Matrix C E ℂ) :
    M ⊗ₖ (∑ i, N i) = ∑ i, M ⊗ₖ N i := by
  ext a c'
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

variable (d) in
/-- The point `y` of a letter, as a column on the string of one letter. -/
def letterPointCol (y : fineWire d b) : Matrix (fineWire d b × Unit) Unit ℂ :=
  Matrix.of fun z _ => if z.1 = y then 1 else 0

variable (d) in
/-- **The insertion of a point** `x ↦ x ⊗ e_y` from a letter `l` of the side `b` to `l l`. -/
def pointSecond (y : fineWire d b) : Matrix (fineWire d b × (fineWire d b × Unit)) (fineWire d b × Unit) ℂ :=
  (1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ letterPointCol d b y

/-- **The numbered part of a letter read at a point** is `s⁻¹`: the minimal projections of `𝒜` have the diagonal
`s⁻¹`, and the numbers of the points at a slot sum to the unit. -/
theorem point_sandwich_letterTheta (g : CutNum c b) (y : fineWire d b) :
    ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ (letterPointCol d b y)ᴴ) *
        (liftTail (letterTheta c b false g) : Matrix (Fin c.k × (fineWire d b × Unit)) (Fin c.k × (fineWire d b × Unit)) ℂ) *
        ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ letterPointCol d b y) =
      ((fineCount d b : ℕ) : ℂ)⁻¹ • (1 : Matrix (Fin c.k × Unit) (Fin c.k × Unit) ℂ) := by
  have hR : ∀ x, letterRead d (b, false) b x = fineLabel d b x := fun x => by
    have e := letterRead_self d (b, false) x
    simpa using e
  have hY : ∀ x : Fin (fineCount d b), (letterPointCol d b y)ᴴ * (fineLabel d b x ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
      letterPointCol d b y = ((fineCount d b : ℕ) : ℂ)⁻¹ • (1 : Matrix Unit Unit ℂ) := by
    intro x
    ext ⟨⟩ ⟨⟩
    rw [← fineLabel_diag' b x y]
    simp [Matrix.mul_apply, Fintype.sum_prod_type, letterPointCol, kroneckerMap_apply, Matrix.conjTranspose_apply,
      apply_ite star]
  rw [letterTheta_eq]
  simp only [hR]
  rw [liftTail_sum', Matrix.mul_sum, Matrix.sum_mul]
  simp only [liftTail_kron, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hY, Matrix.kronecker_smul]
  rw [← Finset.smul_sum, ← fusionSum_kron_left, cutΓ_sum, Matrix.one_kronecker_one]

/-- The numbered parts of a letter sum to the unit. -/
theorem letterTheta_sum : ∑ h : CutNum c b, letterTheta c b false h = 1 := by
  have hR : ∀ x, letterRead d (b, false) b x = fineLabel d b x := fun x => by
    have e := letterRead_self d (b, false) x
    simpa using e
  simp only [letterTheta_eq, hR]
  rw [Finset.sum_comm]
  simp only [← fusionSum_kron_left]
  have h1 : ∀ x : Fin (fineCount d b), ∑ h : CutNum c b, cutΓ c b h x = 1 := fun x =>
    sum_slotIdem c.R c.full b x
  simp only [h1]
  rw [← fusionSum_kron_right]
  have h2 : ∑ x : Fin (fineCount d b), fineLabel d b x = 1 := (d.D b).codeAtom_sum
  simp only [fineLabel] at h2
  simp only [fineLabel, h2]
  exact Matrix.one_kronecker_one


/-- **The fusion identity of two letters read at a point** (Lemma 15.55, (K5) before lifting): the part of grade zero
of `l l` read at a point `y` of the second letter is `s⁻¹`, `U_y^* Π U_y = s⁻¹`. -/
theorem point_gram_side (y : fineWire d b) :
    (pointSecond d b y)ᴴ * sideProjTwo d b * pointSecond d b y =
      ((fineCount d b : ℕ) : ℂ)⁻¹ • (1 : Matrix (fineWire d b × Unit) (fineWire d b × Unit) ℂ) := by
  obtain ⟨c⟩ := FineCut.nonempty d
  have hu := letterPn_unitary c b false
  set UK : Matrix (Fin c.k × (fineWire d b × (fineWire d b × Unit))) (Fin c.k × (fineWire d b × Unit)) ℂ :=
    (1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ pointSecond d b y with hUK
  set E1 : Matrix (Fin c.k × (fineWire d b × Unit)) (Fin c.k × (fineWire d b × Unit)) ℂ :=
    (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b × Unit) (fineWire d b × Unit) ℂ) with hE1
  set E2 : Matrix (Fin c.k × (fineWire d b × (fineWire d b × Unit))) (Fin c.k × (fineWire d b × (fineWire d b × Unit))) ℂ :=
    (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b × (fineWire d b × Unit)) (fineWire d b × (fineWire d b × Unit)) ℂ)
    with hE2
  have hP2 : (c.V * c.Vᴴ) ⊗ₖ sideProjTwo d b = E2 * numPartsTwo c b 0 := (cutPk_numPartsOn_zero c b _).symm
  have hUKa : UKᴴ = (1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ
      (letterPointCol d b y)ᴴ) := by
    rw [hUK, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, pointSecond, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one]
  have hUKb : UK = ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ
      (letterPointCol d b y)ᴴ))ᴴ := by
    rw [← hUKa, Matrix.conjTranspose_conjTranspose]
  have hUE : UKᴴ * E2 = E1 * UKᴴ := by
    rw [hUKa]; exact one_kron_comm_kron_one _ _
  have hUΘ : ∀ h, (liftTail (letterTheta c b false h) :
      Matrix (Fin c.k × (fineWire d b × (fineWire d b × Unit))) (Fin c.k × (fineWire d b × (fineWire d b × Unit))) ℂ) * UK =
      UK * liftTail (letterTheta c b false h) := fun h => by
    rw [hUK, pointSecond]
    exact (one_one_kron_liftTail (letterPointCol d b y) _).symm
  have hterm : ∀ h, UKᴴ * (E2 * (carryAcross (letterPn c b false) (liftTail (letterTheta c b false (0 - h))) *
      liftTail (letterTheta c b false h))) * UK =
      ((fineCount d b : ℕ) : ℂ)⁻¹ • (E1 * liftTail (letterTheta c b false h)) := fun h => by
    have s1 : UKᴴ * (E2 * (carryAcross (letterPn c b false) (liftTail (letterTheta c b false (0 - h))) *
        liftTail (letterTheta c b false h))) * UK =
        E1 * (UKᴴ * carryAcross (letterPn c b false) (liftTail (letterTheta c b false (0 - h))) * UK) *
          liftTail (letterTheta c b false h) := by
      rw [← Matrix.mul_assoc UKᴴ E2, hUE]
      simp only [Matrix.mul_assoc]
      rw [hUΘ]
    have s2 : UKᴴ * carryAcross (letterPn c b false) (liftTail (letterTheta c b false (0 - h))) * UK =
        ((fineCount d b : ℕ) : ℂ)⁻¹ • 1 := by
      rw [hUKa, hUKb, carryAcross_conj, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        Matrix.conjTranspose_conjTranspose, point_sandwich_letterTheta, carryAcross_smul, carryAcross_one hu.1]
    rw [s1, s2, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  refine kron_cutP_cancel d c ?_
  have lhs : (c.V * c.Vᴴ) ⊗ₖ ((pointSecond d b y)ᴴ * sideProjTwo d b * pointSecond d b y) =
      UKᴴ * ((c.V * c.Vᴴ) ⊗ₖ sideProjTwo d b) * UK := by
    rw [hUK, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [lhs, hP2, numPartsTwo_eq, Matrix.mul_sum, Matrix.mul_sum, Matrix.sum_mul]
  simp only [numPartsOne_eq, hterm]
  rw [← Finset.smul_sum, ← Matrix.mul_sum, ← liftTail_sum', letterTheta_sum, liftTail_one, Matrix.mul_one,
    Matrix.kronecker_smul]

end PointGram

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]

section Fusion

variable (d) in
/-- The juxtaposition of a letter with itself, onto the string of two letters. -/
abbrev juxtTwo (b : Bool) : Matrix (stringWire d [(b, false)] × stringWire d [(b, false)])
    (stringWire d [(b, false), (b, false)]) ℂ :=
  stringJuxt d [(b, false)] [(b, false)]

variable {b : Bool} (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false)])
  (P2 : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false), (b, false)])
  (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ) (Pil : Matrix P2.Λ.L P2.Λ.L ℂ)

/-- The padding of the product of the lift with itself is the padding of the lift of the string of two letters,
read through `U` and the juxtaposition. -/
theorem fusion_prodPhi (hprod : IsProductLift Pw Pw P2 (stringJuxt d [(b, false)] [(b, false)]) U) :
    prodPhi Pw Pw = ((1 : Matrix Gm Gm ℂ) ⊗ₖ U) * P2.Λ.φ *
      ((juxtTwo d b)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
  rw [prodPhi_eq_kron, ← hprod.2.2.2.2.2.1]

/-- (a): the lifted product carries the padding of the product to the padding of the lift, after `μ j^*`. -/
theorem fusion_mul_phi (hprod : IsProductLift Pw Pw P2 (stringJuxt d [(b, false)] [(b, false)]) U)
    (hμ : IsLiftOf P2 Pw (strMul d b) μl) :
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ (μl * Uᴴ)) * prodPhi Pw Pw =
      Pw.Λ.φ * ((strMul d b * (juxtTwo d b)ᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
  rw [fusion_prodPhi Pw P2 U hprod, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_assoc μl, hprod.1, Matrix.mul_one, ← hμ.2.1, Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- (b): the adjoint of the lifted product carries the padding of the lift to the padding of the product, after the
copying `j μ^*`. -/
theorem fusion_comul_phi (hpc : IsPlace M sort pc)
    (hprod : IsProductLift Pw Pw P2 (stringJuxt d [(b, false)] [(b, false)]) U)
    (hμ : IsLiftOf P2 Pw (strMul d b) μl) :
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ (μl * Uᴴ)ᴴ) * Pw.Λ.φ =
      prodPhi Pw Pw * ((juxtTwo d b * (strMul d b)ᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
  have hadj := isLiftOf_adjoint hpc hμ
  rw [fusion_prodPhi Pw P2 U hprod, conjTranspose_mul, conjTranspose_conjTranspose,
    show (1 : Matrix Gm Gm ℂ) ⊗ₖ (U * μlᴴ) = ((1 : Matrix Gm Gm ℂ) ⊗ₖ U) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ μlᴴ) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    Matrix.mul_assoc, ← hadj.2.1, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    ← Matrix.mul_assoc _ (juxtTwo d b), stringJuxt_adjoint_mul, Matrix.one_mul]

/-- (c): the lift of the projection onto the part of grade zero, read on the product, carries the padding of the
product to itself after `j Π j^*`. -/
theorem fusion_proj_phi (hprod : IsProductLift Pw Pw P2 (stringJuxt d [(b, false)] [(b, false)]) U)
    (hPil : IsLiftOf P2 P2 (gradeZeroProj d [(b, false), (b, false)]) Pil) :
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ (U * Pil * Uᴴ)) * prodPhi Pw Pw =
      prodPhi Pw Pw * ((juxtTwo d b * gradeZeroProj d [(b, false), (b, false)] *
        (juxtTwo d b)ᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
  rw [fusion_prodPhi Pw P2 U hprod]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc _ Uᴴ U,
    hprod.1, Matrix.mul_one,
    show (1 : Matrix Gm Gm ℂ) ⊗ₖ (U * Pil) = ((1 : Matrix Gm Gm ℂ) ⊗ₖ U) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ Pil) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    Matrix.mul_assoc _ _ P2.Λ.φ, ← hPil.2.1]
  simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [← Matrix.mul_assoc (juxtTwo d b)ᴴ (juxtTwo d b),
    stringJuxt_adjoint_mul, Matrix.one_mul]


variable {L Xo : Type} [Fintype L] [DecidableEq L] [Fintype Xo] [DecidableEq Xo]

/-- **The padding of a product of three copies of a lift**, `(φ ⊗ 1 ⊗ 1)(1 ⊗ φ ⊗ 1)(1 ⊗ 1 ⊗ φ)`. -/
def phiThree (φ : Matrix (Gm × L) (Xo × Gm) ℂ) : Matrix (Gm × (L × (L × L))) ((Xo × (Xo × Xo)) × Gm) ℂ :=
  Matrix.of fun p r => ∑ a₁ : Gm, ∑ a₂ : Gm, φ (p.1, p.2.1) (r.1.1, a₁) * φ (a₁, p.2.2.1) (r.1.2.1, a₂) *
    φ (a₂, p.2.2.2) (r.1.2.2, r.2)

/-- The padding of the product of two copies of a lift. -/
def phiTwo (φ : Matrix (Gm × L) (Xo × Gm) ℂ) : Matrix (Gm × (L × L)) ((Xo × Xo) × Gm) ℂ :=
  Matrix.of fun p r => ∑ a₁ : Gm, φ (p.1, p.2.1) (r.1.1, a₁) * φ (a₁, p.2.2) (r.1.2, r.2)

theorem phiBlk_phiThree (φ : Matrix (Gm × L) (Xo × Gm) ℂ) (p r t : L) (x y z : Xo) :
    phiBlk (phiThree φ) (p, (r, t)) (x, (y, z)) = phiBlk φ p x * phiBlk φ r y * phiBlk φ t z := by
  ext a a'
  simp only [phiBlk, phiThree, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem phiBlk_phiTwo (φ : Matrix (Gm × L) (Xo × Gm) ℂ) (p r : L) (x y : Xo) :
    phiBlk (phiTwo φ) (p, r) (x, y) = phiBlk φ p x * phiBlk φ r y := by
  ext a a'
  simp only [phiBlk, phiTwo, Matrix.of_apply, Matrix.mul_apply]

/-- **The fusion identity is lifted along the paddings** (Lemma 15.55, (K5)): if a map `m` on the product, its adjoint
and a map `J` carry the paddings as the maps `c^*`, `c` and `Pz` of the letters, then
`s (1 ⊗ m)(J ⊗ 1)(1 ⊗ m^*)` carries the padding of the product as `s (1 ⊗ c^*)(Pz ⊗ 1)(1 ⊗ c)`. -/
theorem phiTwo_fusion (φ : Matrix (Gm × L) (Xo × Gm) ℂ) (m : Matrix L (L × L) ℂ) (J : Matrix (L × L) (L × L) ℂ)
    (c : Matrix (Xo × Xo) Xo ℂ) (Pz : Matrix (Xo × Xo) (Xo × Xo) ℂ) (s : ℂ)
    (ha : ((1 : Matrix Gm Gm ℂ) ⊗ₖ m) * phiTwo φ = φ * (cᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)))
    (hb : ((1 : Matrix Gm Gm ℂ) ⊗ₖ mᴴ) * φ = phiTwo φ * (c ⊗ₖ (1 : Matrix Gm Gm ℂ)))
    (hc : ((1 : Matrix Gm Gm ℂ) ⊗ₖ J) * phiTwo φ = phiTwo φ * (Pz ⊗ₖ (1 : Matrix Gm Gm ℂ)))
    (hraw : s • (((1 : Matrix Xo Xo ℂ) ⊗ₖ cᴴ) *
        (Pz ⊗ₖ (1 : Matrix Xo Xo ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ c)) = 1) :
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ (s • (((1 : Matrix L L ℂ) ⊗ₖ m) *
        (J ⊗ₖ (1 : Matrix L L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        ((1 : Matrix L L ℂ) ⊗ₖ mᴴ)))) * phiTwo φ = phiTwo φ := by
  -- the three steps on the blocks
  have hA : ∀ l x y, ∑ k : L × L, m l k • phiBlk (phiTwo φ) k (x, y) = ∑ z, cᴴ z (x, y) • phiBlk φ l z := by
    intro l x y
    have e := congrArg (fun W => phiBlk W l (x, y)) ha
    simpa only [phiBlk_mapL, phiBlk_mapX] using e
  have hB : ∀ k z, ∑ l, mᴴ k l • phiBlk φ l z = ∑ w : Xo × Xo, c w z • phiBlk (phiTwo φ) k w := by
    intro k z
    have e := congrArg (fun W => phiBlk W k z) hb
    simpa only [phiBlk_mapL, phiBlk_mapX] using e
  have hC : ∀ k w', ∑ k', J k k' • phiBlk (phiTwo φ) k' w' = ∑ w, Pz w w' • phiBlk (phiTwo φ) k w := by
    intro k w'
    have e := congrArg (fun W => phiBlk W k w') hc
    simpa only [phiBlk_mapL, phiBlk_mapX] using e
  -- (D) the adjoint of the product on the second factor
  have hD : ((1 : Matrix Gm Gm ℂ) ⊗ₖ ((1 : Matrix L L ℂ) ⊗ₖ mᴴ)) * phiTwo φ =
      phiThree φ * (((1 : Matrix Xo Xo ℂ) ⊗ₖ c) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
    refine phiBlk_ext fun ⟨p, q, r⟩ ⟨x, y⟩ => ?_
    rw [phiBlk_mapL, phiBlk_mapX, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, ite_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, phiBlk_phiTwo]
    have e := hB (q, r) y
    simp only [phiBlk_phiTwo, Fintype.sum_prod_type] at e
    rw [Finset.sum_eq_single p (fun b' _ hb => Finset.sum_eq_zero fun _ _ => if_neg (Ne.symm hb)) (by simp),
      Finset.sum_eq_single x (fun b' _ hb => Finset.sum_eq_zero fun _ _ => if_neg hb) (by simp)]
    simp only [if_true, phiBlk_phiThree, Fintype.sum_prod_type]
    calc ∑ l, mᴴ (q, r) l • (phiBlk φ p x * phiBlk φ l y)
        = phiBlk φ p x * ∑ l, mᴴ (q, r) l • phiBlk φ l y := by
          rw [Matrix.mul_sum]; simp only [Matrix.mul_smul]
      _ = _ := by
          rw [e, Matrix.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Matrix.mul_smul, Matrix.mul_assoc]
  -- (K) the projection on the first two factors
  have hK : ((1 : Matrix Gm Gm ℂ) ⊗ₖ
        (J ⊗ₖ (1 : Matrix L L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) * phiThree φ =
      phiThree φ * ((Pz ⊗ₖ (1 : Matrix Xo Xo ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm ⊗ₖ
        (1 : Matrix Gm Gm ℂ)) := by
    refine phiBlk_ext fun ⟨p, q, r⟩ ⟨x, y, z⟩ => ?_
    rw [phiBlk_mapL, phiBlk_mapX, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      phiBlk_phiThree]
    have e := hC (p, q) (x, y)
    simp only [phiBlk_phiTwo, Fintype.sum_prod_type] at e
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have e' := congrArg (fun W => W * phiBlk φ r z) e
    simp only [Finset.sum_mul, Matrix.smul_mul] at e'
    exact e'
  -- (M) the product on the second factor
  have hM : ((1 : Matrix Gm Gm ℂ) ⊗ₖ ((1 : Matrix L L ℂ) ⊗ₖ m)) * phiThree φ =
      phiTwo φ * (((1 : Matrix Xo Xo ℂ) ⊗ₖ cᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
    refine phiBlk_ext fun ⟨p, q⟩ ⟨x, y, z⟩ => ?_
    rw [phiBlk_mapL, phiBlk_mapX, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, ite_smul, zero_smul,
      phiBlk_phiTwo]
    have e := hA q y z
    simp only [phiBlk_phiTwo, Fintype.sum_prod_type] at e
    rw [Finset.sum_eq_single p (fun b' _ hb => Finset.sum_eq_zero fun _ _ => if_neg (Ne.symm hb)) (by simp),
      Finset.sum_eq_single x (fun b' _ hb => Finset.sum_eq_zero fun _ _ => if_neg hb) (by simp)]
    simp only [if_true, phiBlk_phiThree, Fintype.sum_prod_type]
    have e' := congrArg (fun W => phiBlk φ p x * W) e
    simp only [Matrix.mul_sum, Matrix.mul_smul, ← Matrix.mul_assoc] at e'
    exact e'
  -- the three steps together, and the identity before lifting
  have hsplit : (1 : Matrix Gm Gm ℂ) ⊗ₖ (s • (((1 : Matrix L L ℂ) ⊗ₖ m) *
        (J ⊗ₖ (1 : Matrix L L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        ((1 : Matrix L L ℂ) ⊗ₖ mᴴ))) =
      s • (((1 : Matrix Gm Gm ℂ) ⊗ₖ ((1 : Matrix L L ℂ) ⊗ₖ m)) *
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ (J ⊗ₖ (1 : Matrix L L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm) *
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ ((1 : Matrix L L ℂ) ⊗ₖ mᴴ))) := by
    rw [Matrix.kronecker_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  rw [hsplit, Matrix.smul_mul, Matrix.mul_assoc, hD, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (phiThree φ), hK,
    ← Matrix.mul_assoc, hM, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.one_mul, ← Matrix.mul_smul, ← Matrix.smul_kronecker, ← Matrix.mul_assoc, hraw,
    Matrix.one_kronecker_one, Matrix.mul_one]

end Fusion


section RawFusion

variable (d) (b : Bool)

theorem juxtTwo_conj_apply (A : Matrix (stringWire d [(b, false), (b, false)]) (stringWire d [(b, false), (b, false)]) ℂ)
    (p p' : stringWire d [(b, false)] × stringWire d [(b, false)]) :
    (juxtTwo d b * A * (juxtTwo d b)ᴴ) p p' =
      A ((stringAppendEquiv d [(b, false)] [(b, false)]).symm p) ((stringAppendEquiv d [(b, false)] [(b, false)]).symm p') := by
  simp only [juxtTwo, stringJuxt, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star,
    star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Equiv.apply_eq_iff_eq_symm_apply,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The part of grade zero of two letters read at a point of the second letter. -/
theorem gradeZeroProj_point (x₁ x₂ y : fineWire d b) :
    gradeZeroProj d [(b, false), (b, false)] (x₁, (y, ())) (x₂, (y, ())) =
      if x₁ = x₂ then ((fineCount d b : ℕ) : ℂ)⁻¹ else 0 := by
  have h := congrFun (congrFun (point_gram_side b y) (x₁, ())) (x₂, ())
  rw [sideProjTwo, ← gradeZeroProj_eq_side d b [(b, false), (b, false)] (by simp)] at h
  simp only [pointSecond, letterPointCol, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, apply_ite star,
    star_one, star_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Fintype.sum_unique] at h
  erw [Matrix.mul_apply] at h
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    Fintype.sum_prod_type, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_one, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Fintype.sum_unique] at h
  refine h.trans ?_
  by_cases hx : x₁ = x₂ <;> simp [hx]

theorem stringAppendEquiv_two_symm (p p' : stringWire d [(b, false)]) :
    (stringAppendEquiv d [(b, false)] [(b, false)]).symm (p, p') = (p.1, p') := rfl

theorem gradeZeroProj_point' (x₁ x₂ : fineWire d b) (y : stringWire d [(b, false)]) :
    gradeZeroProj d [(b, false), (b, false)] (x₁, y) (x₂, y) =
      if x₁ = x₂ then ((fineCount d b : ℕ) : ℂ)⁻¹ else 0 :=
  gradeZeroProj_point d b x₁ x₂ y.1

end RawFusion

section CopySandwich

variable {Xc : Type} [Fintype Xc] [DecidableEq Xc]

/-- The copying `x ↦ x ⊗ x`. -/
abbrev fusionCopy (Xc : Type) [Fintype Xc] [DecidableEq Xc] : Matrix (Xc × Xc) Xc ℂ :=
  Matrix.of fun p x => if p.1 = x ∧ p.2 = x then 1 else 0

theorem copy_sandwich_entry (Q : Matrix (Xc × Xc) (Xc × Xc) ℂ) (a' y' a y : Xc) :
    (((1 : Matrix Xc Xc ℂ) ⊗ₖ (fusionCopy Xc)ᴴ) *
      (Q ⊗ₖ (1 : Matrix Xc Xc ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
      ((1 : Matrix Xc Xc ℂ) ⊗ₖ fusionCopy Xc)) (a', y') (a, y) = if y' = y then Q (a', y') (a, y) else 0 := by
  have h1 : (Q ⊗ₖ (1 : Matrix Xc Xc ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
      ((1 : Matrix Xc Xc ℂ) ⊗ₖ fusionCopy Xc) =
      Matrix.of fun (c : Xc × (Xc × Xc)) (p : Xc × Xc) => if c.2.2 = p.2 then Q (c.1, c.2.1) p else 0 := by
    ext ⟨c1, c2, c3⟩ ⟨a, y⟩
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, fusionCopy, ite_and]
    by_cases h : c3 = y
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Matrix.mul_assoc, h1]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, Fintype.sum_prod_type, apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, fusionCopy, ite_and,
    Matrix.conjTranspose_apply]
  by_cases h : y' = y
  · subst h; simp
  · simp [h, Ne.symm h]

end CopySandwich

section RawFusion2

variable (d) (b : Bool)

/-- **The fusion identity of a letter** (Lemma 15.55, (K5) before lifting):
`s (1 ⊗ Δ^*)(Π' ⊗ 1)(1 ⊗ Δ) = 1` on `l ⊗ l`, `Δ = j μ^*` the copying and `Π' = j Π j^*` the part of grade zero of
`l l`, `s` the number of the grades of the side. -/
theorem raw_fusion :
    ((fineCount d b : ℕ) : ℂ) • (((1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ) ⊗ₖ
        (juxtTwo d b * (strMul d b)ᴴ)ᴴ) *
      ((juxtTwo d b * gradeZeroProj d [(b, false), (b, false)] * (juxtTwo d b)ᴴ) ⊗ₖ
        (1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ)).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
      ((1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ) ⊗ₖ (juxtTwo d b * (strMul d b)ᴴ))) = 1 := by
  rw [stringJuxt_mul_strMul_adjoint d b (juxtTwo d b) rfl]
  ext ⟨a', y'⟩ ⟨a, y⟩
  rw [Matrix.smul_apply, copy_sandwich_entry, Matrix.one_apply]
  have hs : ((fineCount d b : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ⟨fineZero d b⟩).ne'
  by_cases hz : y' = y
  · subst hz
    rw [if_pos rfl, juxtTwo_conj_apply, stringAppendEquiv_two_symm, stringAppendEquiv_two_symm, gradeZeroProj_point']
    by_cases hx : a'.1 = a.1
    · have ha : a' = a := Prod.ext hx rfl
      subst ha; simp [hs]
    · have ha : (a', y') ≠ (a, y') := fun h => hx (congrArg (fun p => p.1.1) h)
      rw [if_neg hx, if_neg ha, smul_zero]
  · rw [if_neg hz, if_neg (fun h => hz (congrArg Prod.snd h)), smul_zero]

end RawFusion2




section Lifted

variable {b : Bool} (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false)])
  (P2 : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false), (b, false)])
  (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ) (Pil : Matrix P2.Λ.L P2.Λ.L ℂ)

set_option maxHeartbeats 1600000 in
/-- **(K5) of Lemma 15.55, the lifted fusion identity**: for the lift `P` of a single wire at a place, with the lift of
the string of two letters read as `P ⊗_𝒩 P` through `U`, the lifted product `μ^♮` and the lift `Π^♮` of the projection
onto the part of grade zero of `D ⊗ D`, `s (1 ⊗ μ^♮)(Π^♮ ⊗ 1)(1 ⊗ (μ^♮)^*) = 1` on `P ⊗_𝒩 P`, `s` the number of the
grades of the side: the identity holds on the paddings by the fusion identity of a letter, and the product over `𝒩` is
read off the paddings by the partial trace. -/
theorem lifted_fusion (hpc : IsPlace M sort pc)
    (hprod : IsProductLift Pw Pw P2 (stringJuxt d [(b, false)] [(b, false)]) U) (hμ : IsLiftOf P2 Pw (strMul d b) μl)
    (hPil : IsLiftOf P2 P2 (gradeZeroProj d [(b, false), (b, false)]) Pil) :
    ((fineCount d b : ℕ) : ℂ) •
        (((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ (μl * Uᴴ)) *
          ((U * Pil * Uᴴ) ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
            (Equiv.prodAssoc _ _ _).symm *
          ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ (μl * Uᴴ)ᴴ)) =
      balanceWith sort Pw.Λ.bim.r Pw.Λ.bim.l := by
  set T := ((fineCount d b : ℕ) : ℂ) •
        (((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ (μl * Uᴴ)) *
          ((U * Pil * Uᴴ) ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
            (Equiv.prodAssoc _ _ _).symm *
          ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ (μl * Uᴴ)ᴴ)) with hTdef
  set E := balanceWith sort Pw.Λ.bim.r Pw.Λ.bim.l with hE
  have ha : ((1 : Matrix Gm Gm ℂ) ⊗ₖ (μl * Uᴴ)) * phiTwo Pw.Λ.φ =
      Pw.Λ.φ * ((juxtTwo d b * (strMul d b)ᴴ)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    exact fusion_mul_phi Pw P2 U μl hprod hμ
  have hb : ((1 : Matrix Gm Gm ℂ) ⊗ₖ (μl * Uᴴ)ᴴ) * Pw.Λ.φ =
      phiTwo Pw.Λ.φ * ((juxtTwo d b * (strMul d b)ᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ)) :=
    fusion_comul_phi Pw P2 U μl hpc hprod hμ
  have hc : ((1 : Matrix Gm Gm ℂ) ⊗ₖ (U * Pil * Uᴴ)) * phiTwo Pw.Λ.φ =
      phiTwo Pw.Λ.φ * ((juxtTwo d b * gradeZeroProj d [(b, false), (b, false)] * (juxtTwo d b)ᴴ) ⊗ₖ
        (1 : Matrix Gm Gm ℂ)) :=
    fusion_proj_phi Pw P2 U Pil hprod hPil
  have hT : ((1 : Matrix Gm Gm ℂ) ⊗ₖ T) * phiTwo Pw.Λ.φ = phiTwo Pw.Λ.φ :=
    phiTwo_fusion Pw.Λ.φ _ _ _ _ _ ha hb hc (raw_fusion d b)
  -- `T E = E`, by the partial trace over the leg
  have hm := shore_size_ne_zero M
  have hTE : T * E = E := by
    have k := congrArg (fun W => ptrL (W * (phiTwo Pw.Λ.φ)ᴴ)) hT
    rw [Matrix.mul_assoc, ptrL_one_kron_mul] at k
    have hp : ptrL (phiTwo Pw.Λ.φ * (phiTwo Pw.Λ.φ)ᴴ) = legSize M • E := prodPhi_ptrL hpc
    rw [hp, Matrix.mul_smul] at k
    have k' := congrArg (fun W => (legSize M)⁻¹ • W) k
    simp only [smul_smul, inv_mul_cancel₀ hm, one_smul] at k'
    exact k'
  -- `T E = T`: the adjoint of the product lands in the product over `𝒩`, and `J` is fixed by it
  have hadj := isLiftOf_adjoint hpc hμ
  have hml : ∀ g, (μl * Uᴴ)ᴴ * Pw.Λ.bim.l (Pi.single g 1) =
      (Pw.Λ.bim.l (Pi.single g 1) ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) * (μl * Uᴴ)ᴴ := by
    intro g
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, (hadj.1 _).1, ← Matrix.mul_assoc,
      hprod.2.2.1, Matrix.mul_assoc]
  have hB := balanceWith_intertwine_right Pw.Λ.bim.r (fun η => Pw.Λ.bim.l η ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ))
    Pw.Λ.bim.l (μl * Uᴴ)ᴴ hml
  rw [← balanceWith_kron_one_assoc] at hB
  have hUE : Uᴴ * E = Uᴴ := by rw [hE, ← hprod.2.1, ← Matrix.mul_assoc, hprod.1, Matrix.one_mul]
  have hKE : ((U * Pil * Uᴴ) ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm *
      (E ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm =
      ((U * Pil * Uᴴ) ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, hUE]
  have hTT : T * E = T := by
    rw [hTdef, Matrix.smul_mul, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, Matrix.mul_assoc _ _
      ((balanceWith sort Pw.Λ.bim.r Pw.Λ.bim.l ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm), hKE]
  rw [← hTT, hTE]

end Lifted

end SymPlGH.Paper.Section15Steps

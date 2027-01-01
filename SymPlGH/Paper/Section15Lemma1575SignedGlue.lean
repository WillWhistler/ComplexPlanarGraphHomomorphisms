module

public import SymPlGH.Paper.Section15Lemma1575AssemblyDefsE
public import SymPlGH.Paper.Section15Lemma1575KoszulGlue
public import SymPlGH.Paper.Section15Lemma1575T2eCoordsPhys
public import SymPlGH.Paper.Section15Lemma1575StringProductMap
public import SymPlGH.Paper.Section15PiecesChartSignedPQ

/-!
# Lemma 15.75 (T2e): the signed reading of the algebra of `T₁ T′` from those of `T₁` and `T′`

* `ReadingLawsSigned`: the signed clauses of `ReadingLaws` (the projection and the product are maps of the
  calculus, the product reads the product of the maps from the unit, the reading of the coordinate space as all
  matrices of a super space, multiplicative, with the parity and the unit, and the columns of the maps of the
  algebra lie in the coordinate space); `readingLaws_of_phys_signed`: with `ReadingLawsPhys`, the whole reading;
* `readingLawsSigned_glue`: the signed reading of `T = T₁ T′` at `e`, from those of `T₁` at `e` and of `T′` at `ẽ` in
  the carried coordinates, by the Koszul reading `Ξ(c₁ ⊗ c′) = Ξ₁ c₁ γ^{|c′|} ⊗ Ξ′ c′`.

Paper: Lemma 15.75 (T2e) and its proof, *the algebra of a string*, *the rest of a string*.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "bc" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "sL" => chartSingleLift M xfer roots conj keep positive d hpc k

set_option quotPrecheck false in
set_option hygiene false in
local notation "DWn" => fun (n : ℕ) => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

/-- **The signed clauses of a reading of the algebra of a string** at `e` (Lemma 15.75 (T2e), *two spaces*): the
projection `P` onto `𝖣` and the product `m` are maps of the calculus at `e`; `m` reads the product of `𝖣` on the maps
from the unit; `Ξ` is a bijection of the coordinate space, the range of `ω(P)`, onto all matrices of `S`,
multiplicative for `ω(m)` through the splitting of the coordinates, carrying the parity of the coordinates to that of
`S` and the column of the unit to `1`; and the column of a map from the unit fixed by `P` lies in the coordinate
space. -/
def ReadingLawsSigned (e : Fin k → ℂ)
    (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    (ys : List (Cs.X pieceSort)) (pairs : Fin ys.length → Cs.X centreSortJ × Cs.X centreSortJ)
    (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw ys.length))
      (wordL M xfer roots conj keep positive d hpc (zw ys.length)) ℂ)
    (one : LL k (zw ys.length) → ℂ)
    (m : Matrix (LL k (zw ys.length)) (LL k (zw ys.length ++ zw ys.length)) ℂ)
    (S : Type) [Fintype S] [DecidableEq S] (par : S → ZMod 2)
    (Ξ : (ω.S (zw ys.length) → ℂ) →ₗ[ℂ] Matrix S S ℂ) : Prop :=
  stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps (zw ys.length) (zw ys.length) ∧
  m ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps (zw ys.length ++ zw ys.length) (zw ys.length) ∧
  (∀ v ∈ stringDomain M xfer roots conj keep positive d lxfer hpc R e ys.length pairs, ∀ w ∈ stringDomain M xfer roots conj keep positive d lxfer hpc R e ys.length pairs,
    vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) v ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw ys.length) →
    vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) w ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw ys.length) →
    m * liftWordProd M xfer roots conj keep positive d lxfer hpc R (vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) v) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) w) =
      vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) (liftChartProduct (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R ys.length)
        (stringMul M xfer roots conj keep positive d hpc μ ys.length) v w)) ∧
  Set.BijOn Ξ (LinearMap.range (Matrix.toLin' (ω.ω (zw ys.length) (zw ys.length)
    (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs)))) Set.univ ∧
  (∀ c₁ ∈ LinearMap.range (Matrix.toLin' (ω.ω (zw ys.length) (zw ys.length) (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs))),
    ∀ c₂ ∈ LinearMap.range (Matrix.toLin' (ω.ω (zw ys.length) (zw ys.length) (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs))),
      Ξ (ω.ω (zw ys.length ++ zw ys.length) (zw ys.length) m *ᵥ
          fun s => c₁ (ω.split (zw ys.length) (zw ys.length) s).1 * c₂ (ω.split (zw ys.length) (zw ys.length) s).2) =
        Ξ c₁ * Ξ c₂) ∧
  (∀ c, Ξ (parityOpS (ω.par (zw ys.length)) *ᵥ c) = parityOpS par * Ξ c * parityOpS par) ∧
  (vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) one ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw ys.length) ∧
    Ξ (stringColOf (ω.ω [] (zw ys.length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) one))) = 1) ∧
  ∀ z ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw ys.length), stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs * z = z →
    stringColOf (ω.ω [] (zw ys.length) z) ∈
      LinearMap.range (Matrix.toLin' (ω.ω (zw ys.length) (zw ys.length) (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs)))


/-- **A reading of the algebra of a string is its physical and its signed clauses.** -/
theorem readingLaws_of_phys_signed (e : Fin k → ℂ)
    (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    (ys : List (Cs.X pieceSort)) (pairs : Fin ys.length → Cs.X centreSortJ × Cs.X centreSortJ)
    (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw ys.length))
      (wordL M xfer roots conj keep positive d hpc (zw ys.length)) ℂ)
    (one : LL k (zw ys.length) → ℂ)
    (m : Matrix (LL k (zw ys.length)) (LL k (zw ys.length ++ zw ys.length)) ℂ)
    (S : Type) [Fintype S] [DecidableEq S] (par : S → ZMod 2)
    (Ξ : (ω.S (zw ys.length) → ℂ) →ₗ[ℂ] Matrix S S ℂ)
    (hph : ReadingLawsPhys M xfer roots conj keep positive d lxfer hpc R e ys pairs μ Sw one)
    (hsg : ReadingLawsSigned M xfer roots conj keep positive d lxfer hpc hper R e ω ys pairs μ Sw one m S par Ξ) :
    ReadingLaws M xfer roots conj keep positive d lxfer hpc hper R e ω ys pairs μ Sw one m S par Ξ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hph
  exact ⟨h1, h2, h3, h4, h5, h6, h7, hsg⟩

/-! ### Signed coordinates: columns, parities, products -/

section Generic

variable {F : MatFrame.{1}} {K : CutCalc F} (ω : CutSignedCoords K)

/-- The column of a product. -/
theorem stringColOf_mul {A B C : Type} [Fintype B] [Fintype C] (X : Matrix A B ℂ) (Y : Matrix B C ℂ) :
    stringColOf (X * Y) = X *ᵥ stringColOf Y := by
  funext a
  simp only [stringColOf, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_comm

/-- **The column of a map fixed by a projection lies in the coordinate space of the projection.** -/
theorem omega_col_mem_range {U W : F.Obj} {P : Matrix (F.L W) (F.L W) ℂ} {z : Matrix (F.L W) (F.L U) ℂ}
    (hP : P ∈ K.maps W W) (hz : z ∈ K.maps U W) (h : P * z = z) :
    stringColOf (ω.ω U W z) ∈ LinearMap.range (Matrix.toLin' (ω.ω W W P)) := by
  refine ⟨stringColOf (ω.ω U W z), ?_⟩
  rw [Matrix.toLin'_apply, ← stringColOf_mul, ← ω.comp z P hz hP, h]

/-- **The coordinate space of a map of the calculus is closed under the even part.** -/
theorem omega_range_evV {W : F.Obj} {P : Matrix (F.L W) (F.L W) ℂ} (hP : P ∈ K.maps W W) :
    ∀ c ∈ LinearMap.range (Matrix.toLin' (ω.ω W W P)), evV (ω.par W) c ∈ LinearMap.range (Matrix.toLin' (ω.ω W W P)) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨evV (ω.par W) x, ?_⟩
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, evV_eq_half, evV_eq_half, Matrix.mulVec_smul, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ω.even P hP]

/-- **The product read in signed coordinates is even.** -/
theorem omega_mulBy_even {W : F.Obj} {m : Matrix (F.L W) (F.L (F.prod W W)) ℂ} (hm : m ∈ K.maps (F.prod W W) W)
    (c d : ω.S W → ℂ) :
    parityOpS (ω.par W) *ᵥ mulBy (ω.ω (F.prod W W) W m) (ω.split W W) c d =
      mulBy (ω.ω (F.prod W W) W m) (ω.split W W) (parityOpS (ω.par W) *ᵥ c) (parityOpS (ω.par W) *ᵥ d) := by
  unfold mulBy
  rw [Matrix.mulVec_mulVec, ← ω.even m hm, ← Matrix.mulVec_mulVec]
  congr 1
  rw [parityOpS_mulVec, parityOpS_mulVec, parityOpS_mulVec]
  funext s
  rw [ω.par_split, zSign_add]
  ring

end Generic

/-- **The column of a map from an object of even parity is even.** -/
theorem omega_col_even {F : MatFrame.{1}} {K : CutCalc F} (ω : CutSignedCoords K) {U W : F.Obj}
    (hU : ∀ s, ω.par U s = 0) {f : Matrix (F.L W) (F.L U) ℂ} (hf : f ∈ K.maps U W) :
    IsHomV (ω.par W) 0 (stringColOf (ω.ω U W f)) := by
  have h1 : parityOpS (ω.par U) = 1 := by
    unfold parityOpS; rw [← Matrix.diagonal_one]; congr 1; funext s; rw [hU]; simp
  unfold IsHomV
  rw [← stringColOf_mul, ← ω.even f hf, h1, Matrix.mul_one]
  simp [zSign]

/-- **The coordinates of the unit word are a point**, of even parity. -/
theorem omega_nil_card (e : Fin k → ℂ)
    (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e)) :
    Fintype.card (ω.S []) = 1 := by
  have h := ω.trace _ (cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [])
  rw [ω.id, Matrix.trace_one] at h
  have hc := ω.cutTrace_ne
  have ht : Matrix.trace ((cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).idm []) =
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).cutTrace := by
    change Matrix.trace (wordLeft M xfer roots conj keep positive d lxfer hpc R [] e) = Matrix.trace (leftMulR (frobRegAlg R) e)
    have hc1 : Fintype.card (wordL M xfer roots conj keep positive d hpc []) = 1 := rfl
    unfold wordLeft
    rw [Matrix.trace_kronecker, Matrix.trace_one, hc1, Nat.cast_one, mul_one]
  rw [ht] at h
  have : ((Fintype.card (ω.S [])) : ℂ) = 1 := by
    have h2 := mul_left_cancel₀ hc (h.symm.trans (mul_one _).symm)
    exact h2
  exact_mod_cast this

theorem omega_nil_par (e : Fin k → ℂ)
    (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e)) (s : ω.S []) :
    ω.par [] s = 0 := by
  have hsub : Subsingleton (ω.S []) := Fintype.card_le_one_iff_subsingleton.mp (omega_nil_card M xfer roots conj keep
    positive d lxfer hpc hper R e ω).le
  have h := ω.par_split [] [] s
  have e1 : ((ω.split [] []) s).1 = s := Subsingleton.elim _ _
  have e2 : ((ω.split [] []) s).2 = s := Subsingleton.elim _ _
  change ω.par [] s = ω.par [] (ω.split [] [] s).1 + ω.par [] (ω.split [] [] s).2 at h
  rw [e1, e2] at h
  rcases zmod2_cases_koszul (ω.par [] s) with h0 | h0
  · exact h0
  · rw [h0] at h; exact absurd h (by decide)

/-- The coordinates of the word of `T₁ T′` split as those of `T₁` and of `T′`. -/
abbrev splitT (e : Fin k → ℂ) (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    (xs ys : List (Cs.X pieceSort)) : ω.S (zw (xs ++ ys).length) ≃ ω.S (zw xs.length) × ω.S (zw ys.length) :=
  (Equiv.cast (congrArg ω.S (zw_append M xfer roots conj keep positive d lxfer hpc xs ys))).trans
    (ω.split (zw xs.length) (zw ys.length))

/-- **The signed reading of the algebra of `T = T₁ T′`** (Lemma 15.75 (T2e), *the algebra of a string*, *the rest of a
string*): from the signed readings of `T₁` at `e` and of `T′` at `ẽ` in the coordinates carried from `e`, when the
coordinate space of `T` is spanned by the tensors of those of `T₁` and `T′`, the parities add, the product of `T` is
the graded product of those of `T₁` and `T′` (the passages read as the signed exchanges) and the unit of `T` is the
tensor of the units, the Koszul reading `Ξ(c₁ ⊗ c′) = Ξ₁ c₁ γ^{|c′|} ⊗ Ξ′ c′` is a signed reading of `T`, of the
super space `S₁ × S′`. -/
theorem readingLawsSigned_glue (e f : Fin k → ℂ)
    (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    (τ : CalcReading (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e)
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f))
    (xs ys : List (Cs.X pieceSort))
    (pairs₁ : Fin xs.length → Cs.X centreSortJ × Cs.X centreSortJ) (μ₁ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw₁ : Matrix (wordL M xfer roots conj keep positive d hpc (zw xs.length)) (wordL M xfer roots conj keep positive d hpc (zw xs.length)) ℂ)
    (one₁ : LL k (zw xs.length) → ℂ) (m₁ : Matrix (LL k (zw xs.length)) (LL k (zw xs.length ++ zw xs.length)) ℂ)
    (S₁ : Type) [Fintype S₁] [DecidableEq S₁] (par₁ : S₁ → ZMod 2) (Ξ₁ : (ω.S (zw xs.length) → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ)
    (h₁ : ReadingLawsSigned M xfer roots conj keep positive d lxfer hpc hper R e ω xs pairs₁ μ₁ Sw₁ one₁ m₁ S₁ par₁ Ξ₁)
    (pairs' : Fin ys.length → Cs.X centreSortJ × Cs.X centreSortJ) (μ' : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw' : Matrix (wordL M xfer roots conj keep positive d hpc (zw ys.length)) (wordL M xfer roots conj keep positive d hpc (zw ys.length)) ℂ)
    (one' : LL k (zw ys.length) → ℂ) (m' : Matrix (LL k (zw ys.length)) (LL k (zw ys.length ++ zw ys.length)) ℂ)
    (S' : Type) [Fintype S'] [DecidableEq S'] (par' : S' → ZMod 2)
    (Ξ' : ((ω.carried τ).S (zw ys.length) → ℂ) →ₗ[ℂ] Matrix S' S' ℂ)
    (h' : ReadingLawsSigned M xfer roots conj keep positive d lxfer hpc hper R f (ω.carried τ) ys pairs' μ' Sw' one' m' S' par' Ξ')
    (pairs : Fin (xs ++ ys).length → Cs.X centreSortJ × Cs.X centreSortJ) (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw (xs ++ ys).length)) (wordL M xfer roots conj keep positive d hpc (zw (xs ++ ys).length)) ℂ)
    (one : LL k (zw (xs ++ ys).length) → ℂ)
    (m : Matrix (LL k (zw (xs ++ ys).length)) (LL k (zw (xs ++ ys).length ++ zw (xs ++ ys).length)) ℂ)
    (hP : stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps (zw (xs ++ ys).length) (zw (xs ++ ys).length))
    (hm : m ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps
      (zw (xs ++ ys).length ++ zw (xs ++ ys).length) (zw (xs ++ ys).length))
    (hmlaw : ∀ v ∈ stringDomain M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs,
      ∀ w ∈ stringDomain M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs,
      vecCol M xfer roots conj keep positive d lxfer hpc R (zw (xs ++ ys).length) v ∈
        (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw (xs ++ ys).length) →
      vecCol M xfer roots conj keep positive d lxfer hpc R (zw (xs ++ ys).length) w ∈
        (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw (xs ++ ys).length) →
      m * liftWordProd M xfer roots conj keep positive d lxfer hpc R (vecCol M xfer roots conj keep positive d lxfer hpc R (zw (xs ++ ys).length) v)
          (vecCol M xfer roots conj keep positive d lxfer hpc R (zw (xs ++ ys).length) w) =
        vecCol M xfer roots conj keep positive d lxfer hpc R (zw (xs ++ ys).length)
          (liftChartProduct (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R (xs ++ ys).length)
            (stringMul M xfer roots conj keep positive d hpc μ (xs ++ ys).length) v w))
    (hone : vecCol M xfer roots conj keep positive d lxfer hpc R (zw (xs ++ ys).length) one ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw (xs ++ ys).length))
    (hV : LinearMap.range (Matrix.toLin' (ω.ω (zw (xs ++ ys).length) (zw (xs ++ ys).length)
        (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs))) =
      tensSpan (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys)
        (LinearMap.range (Matrix.toLin' (ω.ω (zw xs.length) (zw xs.length)
          (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e xs.length pairs₁))))
        (LinearMap.range (Matrix.toLin' ((ω.carried τ).ω (zw ys.length) (zw ys.length)
          (stringDomainProj M xfer roots conj keep positive d lxfer hpc R f ys.length pairs')))))
    (hpar : ∀ s, ω.par (zw (xs ++ ys).length) s =
      ω.par (zw xs.length) (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys s).1 +
        ω.par (zw ys.length) (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys s).2)
    (hglue : GradedGlue (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys)
      (ω.par (zw xs.length)) (ω.par (zw ys.length))
      (ω.ω (zw xs.length ++ zw xs.length) (zw xs.length) m₁) (ω.split (zw xs.length) (zw xs.length))
      ((ω.carried τ).ω (zw ys.length ++ zw ys.length) (zw ys.length) m') (ω.split (zw ys.length) (zw ys.length))
      (ω.ω (zw (xs ++ ys).length ++ zw (xs ++ ys).length) (zw (xs ++ ys).length) m)
      (ω.split (zw (xs ++ ys).length) (zw (xs ++ ys).length)))
    (hunit : stringColOf (ω.ω [] (zw (xs ++ ys).length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw (xs ++ ys).length) one)) =
      tensV (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys)
        (stringColOf (ω.ω [] (zw xs.length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw xs.length) one₁)))
        (stringColOf ((ω.carried τ).ω [] (zw ys.length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) one')))) :
    ReadingLawsSigned M xfer roots conj keep positive d lxfer hpc hper R e ω (xs ++ ys) pairs μ Sw one m (S₁ × S')
      (fun s => par₁ s.1 + par' s.2)
      (koszulRead (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys) (ω.par (zw ys.length)) par₁ Ξ₁ Ξ') := by
  set sp := splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys
  obtain ⟨a1, a2, a3, a4, a5, a6, ⟨a7, a7'⟩, a8⟩ := h₁
  obtain ⟨b1, b2, b3, b4, b5, b6, ⟨b7, b7'⟩, b8⟩ := h'
  have hev₁ := omega_range_evV ω a1
  have hev₂ := omega_range_evV (ω.carried τ) b1
  have hpar' : parityOpS (ω.par (zw (xs ++ ys).length)) =
      parityOpS (fun x => ω.par (zw xs.length) (sp x).1 + ω.par (zw ys.length) (sp x).2) := by
    congr 1; funext s; exact hpar s
  refine ⟨hP, hm, hmlaw, ?_, ?_, ?_, ⟨hone, ?_⟩, fun z hz hPz => omega_col_mem_range ω hP hz hPz⟩
  · rw [hV]
    exact koszulRead_bijOn sp (ω.par (zw xs.length)) (ω.par (zw ys.length)) par₁ par' a4 b4 b6 hev₂
  · intro c₁ hc₁ c₂ hc₂
    rw [hV] at hc₁ hc₂
    exact koszulRead_mul sp (ω.par (zw xs.length)) (ω.par (zw ys.length)) par₁ Ξ₁ Ξ' _ _ _ _ _ _ _ _ hglue
      a5 b5 a6 (omega_mulBy_even (ω.carried τ) b2) hev₁ hev₂ c₁ hc₁ c₂ hc₂
  · intro c
    rw [hpar']
    exact koszulRead_parity sp (ω.par (zw xs.length)) (ω.par (zw ys.length)) par₁ par' Ξ₁ Ξ' a6 b6 c
  · rw [hunit]
    exact koszulRead_unit sp (ω.par (zw ys.length)) par₁ Ξ₁ Ξ'
      (omega_col_even (ω.carried τ) (omega_nil_par M xfer roots conj keep positive d lxfer hpc hper R f (ω.carried τ)) b7)
      a7' b7'

/-- **The Koszul reading of `T₁ T′` at a tensor** (Lemma 15.75 (T2e), clause (b) in its graded form):
`Ξ(c₁ ⊗ c′) = Ξ₁ c₁ ⊗ Ξ′(½(c′ + γ c′)) + Ξ₁ c₁ γ ⊗ Ξ′(½(c′ - γ c′))`. -/
theorem koszulRead_splitT_tens (e : Fin k → ℂ)
    (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    (xs ys : List (Cs.X pieceSort)) {S₁ S' : Type} [Fintype S₁] [DecidableEq S₁] [Fintype S'] [DecidableEq S']
    (par₁ : S₁ → ZMod 2) (Ξ₁ : (ω.S (zw xs.length) → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ)
    (Ξ' : (ω.S (zw ys.length) → ℂ) →ₗ[ℂ] Matrix S' S' ℂ) (c₁ : ω.S (zw xs.length) → ℂ) (c' : ω.S (zw ys.length) → ℂ) :
    koszulRead (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys) (ω.par (zw ys.length)) par₁ Ξ₁ Ξ'
        (fun s => c₁ (ω.split (zw xs.length) (zw ys.length) (Equiv.cast (congrArg ω.S
          (zw_append M xfer roots conj keep positive d lxfer hpc xs ys)) s)).1 *
          c' (ω.split (zw xs.length) (zw ys.length) (Equiv.cast (congrArg ω.S
          (zw_append M xfer roots conj keep positive d lxfer hpc xs ys)) s)).2) =
      (Ξ₁ c₁ ⊗ₖ Ξ' ((1 / 2 : ℂ) • (c' + parityOpS (ω.par (zw ys.length)) *ᵥ c')) +
        (Ξ₁ c₁ * parityOpS par₁) ⊗ₖ Ξ' ((1 / 2 : ℂ) • (c' - parityOpS (ω.par (zw ys.length)) *ᵥ c'))).submatrix
          (Equiv.refl (S₁ × S')) (Equiv.refl (S₁ × S')) := by
  have h := koszulRead_tens (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys) (ω.par (zw ys.length))
    par₁ Ξ₁ Ξ' c₁ c'
  rw [evV_eq_half, odV_eq_half] at h
  exact h

/-! ### The inputs of the glue from the physical identities -/

theorem omega_cast_par (e : Fin k → ℂ) (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    {U U' : List (LiftObj M xfer roots conj keep positive d hpc)} (h : U = U') (s : ω.S U) :
    ω.par U s = ω.par U' (Equiv.cast (congrArg ω.S h) s) := by
  subst h; rfl

/-- **The parities of the coordinates of `T₁ T′` add.** -/
theorem splitT_par (e : Fin k → ℂ) (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    (xs ys : List (Cs.X pieceSort)) (s : ω.S (zw (xs ++ ys).length)) :
    ω.par (zw (xs ++ ys).length) s =
      ω.par (zw xs.length) (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys s).1 +
        ω.par (zw ys.length) (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys s).2 := by
  rw [omega_cast_par M xfer roots conj keep positive d lxfer hpc hper R e ω
    (zw_append M xfer roots conj keep positive d lxfer hpc xs ys) s]
  exact ω.par_split _ _ _

theorem omega_cast_mat (e : Fin k → ℂ) (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    {U U' : List (LiftObj M xfer roots conj keep positive d hpc)} (h : U = U') (A : Matrix (LL k U) (LL k U) ℂ) :
    ω.ω U' U' (A.submatrix (Equiv.cast (congrArg (fun U => LL k U) h)).symm (Equiv.cast (congrArg (fun U => LL k U) h)).symm) =
      (ω.ω U U A).submatrix (Equiv.cast (congrArg ω.S h)).symm (Equiv.cast (congrArg ω.S h)).symm := by
  subst h; simp

/-- **The coordinate space of `T₁ T′` is spanned by the tensors of those of `T₁` and `T′`**, from the projection
identity of (T2e) (clause (a)): `P_T = P₁ ⊗_𝒩 τ(P′)`. -/
theorem splitT_range (e f : Fin k → ℂ)
    (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    (τ : CalcReading (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e)
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f))
    (xs ys : List (Cs.X pieceSort)) (pairs : Fin (xs ++ ys).length → Cs.X centreSortJ × Cs.X centreSortJ)
    (pairs₁ : Fin xs.length → Cs.X centreSortJ × Cs.X centreSortJ) (pairs' : Fin ys.length → Cs.X centreSortJ × Cs.X centreSortJ)
    (hP₁ : stringDomainProj M xfer roots conj keep positive d lxfer hpc R e xs.length pairs₁ ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps (zw xs.length) (zw xs.length))
    (hP' : stringDomainProj M xfer roots conj keep positive d lxfer hpc R f ys.length pairs' ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f).maps (zw ys.length) (zw ys.length))
    (ha : (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs).submatrix
        (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc xs ys))).symm
        (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc xs ys))).symm =
      liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e xs.length pairs₁)
        (τ.τ (zw ys.length) (zw ys.length) (stringDomainProj M xfer roots conj keep positive d lxfer hpc R f ys.length pairs'))) :
    LinearMap.range (Matrix.toLin' (ω.ω (zw (xs ++ ys).length) (zw (xs ++ ys).length)
        (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs))) =
      tensSpan (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys)
        (LinearMap.range (Matrix.toLin' (ω.ω (zw xs.length) (zw xs.length)
          (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e xs.length pairs₁))))
        (LinearMap.range (Matrix.toLin' ((ω.carried τ).ω (zw ys.length) (zw ys.length)
          (stringDomainProj M xfer roots conj keep positive d lxfer hpc R f ys.length pairs')))) := by
  have h1 := omega_cast_mat M xfer roots conj keep positive d lxfer hpc hper R e ω
    (zw_append M xfer roots conj keep positive d lxfer hpc xs ys)
    (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs)
  rw [ha] at h1
  have h2 := ω.prod _ _ hP₁ (τ.maps _ hP')
  change ω.ω (zw xs.length ++ zw ys.length) (zw xs.length ++ zw ys.length)
    (liftWordProd M xfer roots conj keep positive d lxfer hpc R _ _) = _ at h2
  rw [h2] at h1
  have h3 : ω.ω (zw (xs ++ ys).length) (zw (xs ++ ys).length)
      (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (xs ++ ys).length pairs) =
      ((ω.ω (zw xs.length) (zw xs.length) (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e xs.length pairs₁)) ⊗ₖ
        ((ω.carried τ).ω (zw ys.length) (zw ys.length)
          (stringDomainProj M xfer roots conj keep positive d lxfer hpc R f ys.length pairs'))).submatrix
        (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys)
        (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys) := by
    have h4 := congrArg (fun A => A.submatrix (Equiv.cast (congrArg ω.S (zw_append M xfer roots conj keep positive d lxfer hpc xs ys)))
      (Equiv.cast (congrArg ω.S (zw_append M xfer roots conj keep positive d lxfer hpc xs ys)))) h1
    simp only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id] at h4
    rw [← h4]
    rfl
  rw [h3]
  exact (tensSpan_range_kron _ _ _).symm

/-! ### The signed reading of one letter -/

/-- The grading of `ℂ^{p|q}` is its parity operator. -/
theorem gradingOp_eq_parityOpS {S : Type} [Fintype S] [DecidableEq S] (q : S → ZMod 2) :
    SymPlGH.Algebra.Super.gradingOp q = parityOpS q := by
  unfold SymPlGH.Algebra.Super.gradingOp parityOpS
  congr 1; funext s; rw [zSign_eq_pow]; rfl

/-- **The product of two columns of maps, read in the coordinates**: `ω(m)(ω(f) ⊗ ω(g)) = ω(m (f ⊗_𝒩 g))`. -/
theorem omega_mul_cols (e : Fin k → ℂ) (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    (he : regAlgProd (frobRegAlg R) e e = e) (hcen : RegAlgCentral (frobRegAlg R) e)
    (hact : ∀ W : List (LiftObj M xfer roots conj keep positive d hpc),
      wordRight M xfer roots conj keep positive d lxfer hpc R W e = wordLeft M xfer roots conj keep positive d lxfer hpc R W e)
    {W : List (LiftObj M xfer roots conj keep positive d hpc)} {m : Matrix (LL k W) (LL k (W ++ W)) ℂ}
    {f g : Matrix (LL k W) (LL k []) ℂ}
    (hm : m ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps (W ++ W) W)
    (hf : f ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] W)
    (hg : g ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] W) :
    mulBy (ω.ω (W ++ W) W m) (ω.split W W) (stringColOf (ω.ω [] W f)) (stringColOf (ω.ω [] W g)) =
      stringColOf (ω.ω [] W (m * liftWordProd M xfer roots conj keep positive d lxfer hpc R f g)) := by
  have hfg := cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R he hcen hact hf hg
  have hsub : Subsingleton (ω.S []) := Fintype.card_le_one_iff_subsingleton.mp
    (omega_nil_card M xfer roots conj keep positive d lxfer hpc hper R e ω).le
  have hc := ω.comp _ _ hfg hm
  change ω.ω [] W (m * liftWordProd M xfer roots conj keep positive d lxfer hpc R f g) = _ at hc
  rw [hc, stringColOf_mul]
  unfold mulBy
  congr 1
  have hp := ω.prod f g hf hg
  change ω.ω ([] ++ []) (W ++ W) (liftWordProd M xfer roots conj keep positive d lxfer hpc R f g) = _ at hp
  rw [hp]
  funext s
  have hne : Nonempty (ω.S []) := by
    rw [← Fintype.card_pos_iff, omega_nil_card M xfer roots conj keep positive d lxfer hpc hper R e ω]; exact one_pos
  obtain ⟨t₀⟩ := hne
  have huniq : ∀ t : ω.S [], t = t₀ := fun t => Subsingleton.elim _ _
  simp only [stringColOf, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [Fintype.sum_eq_single t₀ (fun t ht => absurd (huniq t) ht), Fintype.sum_eq_single t₀ (fun t ht => absurd (huniq t) ht),
    Fintype.sum_eq_single t₀ (fun t ht => absurd (huniq t) ht)]
  have h1 : ((ω.split [] []) t₀).1 = t₀ := huniq _
  have h2 : ((ω.split [] []) t₀).2 = t₀ := huniq _
  rw [h1, h2]

open SymPlGH.Algebra.SuperStar in
/-- **The signed reading of the algebra of one letter** (Lemma 15.72(ii) at a cut, read as in Lemma 15.75 (T2e)):
from an isometry `J` onto the coordinate space of the letter, carrying the parity to that of a finite superalgebra
`Sg` whose product is, up to one nonzero factor, the reading `J^* ω(m) (J ⊗ J)` of the product `m` of the string, and
whose unit is read as the column of the unit `one` (with `one one = one`), and a chart `Φ` of `Sg` as the matrices
of `ℂ^{p|q}`, the reading `Ξ = Φ⁻¹ J^*` is a signed reading of the algebra of the letter. -/
theorem readingLawsSigned_letter (e : Fin k → ℂ)
    (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    (he : regAlgProd (frobRegAlg R) e e = e) (hcen : RegAlgCentral (frobRegAlg R) e)
    (hact : ∀ W : List (LiftObj M xfer roots conj keep positive d hpc),
      wordRight M xfer roots conj keep positive d lxfer hpc R W e = wordLeft M xfer roots conj keep positive d lxfer hpc R W e)
    (ys : List (Cs.X pieceSort))
    (pairs : Fin ys.length → Cs.X centreSortJ × Cs.X centreSortJ) (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw ys.length)) (wordL M xfer roots conj keep positive d hpc (zw ys.length)) ℂ)
    (one : LL k (zw ys.length) → ℂ)
    (hP : stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps (zw ys.length) (zw ys.length))
    (hm : strProdMap M xfer roots conj keep positive d lxfer hpc R e μ ys.length ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps (zw ys.length ++ zw ys.length) (zw ys.length))
    (hone : vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) one ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw ys.length))
    (hprod : liftChartProduct (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R ys.length)
      (stringMul M xfer roots conj keep positive d hpc μ ys.length) one one = one)
    {p q : ℕ} (Sg : FinSuperStarAlgebra) (Φ : PQChart Sg p q) (J : Matrix (ω.S (zw ys.length)) (Fin Sg.N) ℂ)
    (hJ1 : Jᴴ * J = 1)
    (hJ2 : J * Jᴴ = ω.ω (zw ys.length) (zw ys.length) (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs))
    (hγ : parityOpS (ω.par (zw ys.length)) * J = J * Sg.γ)
    (hmul : ∃ c : ℂ, c ≠ 0 ∧ ∀ y y' : Fin Sg.N → ℂ, Sg.mul y y' = c • (Jᴴ *ᵥ
      mulBy (ω.ω (zw ys.length ++ zw ys.length) (zw ys.length) (strProdMap M xfer roots conj keep positive d lxfer hpc R e μ ys.length))
        (ω.split (zw ys.length) (zw ys.length)) (J *ᵥ y) (J *ᵥ y')))
    (hu : J *ᵥ Sg.u = stringColOf (ω.ω [] (zw ys.length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) one))) :
    ReadingLawsSigned M xfer roots conj keep positive d lxfer hpc hper R e ω ys pairs μ Sw one
      (strProdMap M xfer roots conj keep positive d lxfer hpc R e μ ys.length) (Fin p ⊕ Fin q) (pqPar p q)
      (Φ.Φ.symm.toLinearMap ∘ₗ Matrix.mulVecLin Jᴴ) := by
  have hΞ : ∀ x, (Φ.Φ.symm.toLinearMap ∘ₗ Matrix.mulVecLin Jᴴ) x = Φ.Φ.symm (Jᴴ *ᵥ x) := fun x => rfl
  have hcol : mulBy (ω.ω (zw ys.length ++ zw ys.length) (zw ys.length) (strProdMap M xfer roots conj keep positive d lxfer hpc R e μ ys.length)) (ω.split (zw ys.length) (zw ys.length)) (stringColOf (ω.ω [] (zw ys.length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) one))) (stringColOf (ω.ω [] (zw ys.length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) one))) = (stringColOf (ω.ω [] (zw ys.length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) one))) := by
    rw [omega_mul_cols M xfer roots conj keep positive d lxfer hpc hper R e ω he hcen hact hm hone hone,
      strProdMap_vecCol M xfer roots conj keep positive d lxfer hpc hper R he hcen μ ys.length hone hone, hprod]
  have hJu : Jᴴ *ᵥ (stringColOf (ω.ω [] (zw ys.length) (vecCol M xfer roots conj keep positive d lxfer hpc R (zw ys.length) one))) = Sg.u := by rw [← hu, Matrix.mulVec_mulVec, hJ1, Matrix.one_mulVec]
  have hmul1 : ∀ y y' : Fin Sg.N → ℂ, Sg.mul y y' = Jᴴ *ᵥ mulBy (ω.ω (zw ys.length ++ zw ys.length) (zw ys.length) (strProdMap M xfer roots conj keep positive d lxfer hpc R e μ ys.length)) (ω.split (zw ys.length) (zw ys.length)) (J *ᵥ y) (J *ᵥ y') := by
    obtain ⟨c, hc0, hc⟩ := hmul
    by_cases hu0 : Sg.u = 0
    · intro y y'
      have hz : ∀ v : Fin Sg.N → ℂ, v = 0 := by
        intro v
        have h := Sg.unit_left v
        rw [hu0] at h
        rw [← h]
        funext i
        simp [Matrix.mulVec, dotProduct, SymPlGH.Algebra.SuperStar.vecTensor]
      rw [hz (Sg.mul y y'), hz (Jᴴ *ᵥ _)]
    · have h1 := hc Sg.u Sg.u
      rw [hu, hcol, hJu] at h1
      have h2 : Sg.mul Sg.u Sg.u = Sg.u := Sg.unit_left Sg.u
      rw [h2] at h1
      have hc1 : c = 1 := by
        by_contra hne
        have h3 : (1 - c) • Sg.u = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
        exact hu0 ((smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr (Ne.symm hne)))
      intro y y'
      rw [hc y y', hc1, one_smul]
  have hrange : ∀ x, x ∈ LinearMap.range (Matrix.toLin' (ω.ω (zw ys.length) (zw ys.length)
      (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs))) ↔ J *ᵥ (Jᴴ *ᵥ x) = x := by
    intro x
    constructor
    · rintro ⟨z, rfl⟩
      rw [Matrix.toLin'_apply, ← hJ2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [Matrix.mul_assoc J, ← Matrix.mul_assoc Jᴴ J, hJ1, Matrix.one_mul]
    · intro hx
      exact ⟨x, by rw [Matrix.toLin'_apply, ← hJ2, ← Matrix.mulVec_mulVec, hx]⟩
  have hgrad : ∀ X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ,
      Sg.γ *ᵥ Φ.Φ X = Φ.Φ (parityOpS (pqPar p q) * X * parityOpS (pqPar p q)) := by
    intro X; rw [Φ.parity, pqGrading, gradingOp_eq_parityOpS]
  have hJγ : Jᴴ * parityOpS (ω.par (zw ys.length)) = Sg.γ * Jᴴ := by
    have h := congrArg Matrix.conjTranspose hγ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Sg.γ_herm] at h
    have hpH : (parityOpS (ω.par (zw ys.length)))ᴴ = parityOpS (ω.par (zw ys.length)) := by
      unfold parityOpS; rw [Matrix.diagonal_conjTranspose]; congr 1; funext s; simp [star_pow]
    rw [hpH] at h
    exact h
  refine ⟨hP, hm, fun v hv w hw hvm hwm =>
    strProdMap_vecCol M xfer roots conj keep positive d lxfer hpc hper R he hcen μ ys.length hvm hwm, ?_, ?_, ?_,
    ⟨hone, ?_⟩, fun z hz hPz => omega_col_mem_range ω hP hz hPz⟩
  · refine ⟨fun _ _ => Set.mem_univ _, fun x hx x' hx' hxx => ?_, fun X _ => ?_⟩
    · rw [hΞ, hΞ] at hxx
      have h := Φ.Φ.symm.injective hxx
      rw [← (hrange x).mp hx, ← (hrange x').mp hx', h]
    · refine ⟨J *ᵥ Φ.Φ X, (hrange _).mpr ?_, ?_⟩
      · rw [show Jᴴ *ᵥ (J *ᵥ Φ.Φ X) = Φ.Φ X by rw [Matrix.mulVec_mulVec, hJ1, Matrix.one_mulVec]]
      · rw [hΞ, Matrix.mulVec_mulVec, hJ1, Matrix.one_mulVec, LinearEquiv.symm_apply_apply]
  · intro c₁ hc₁ c₂ hc₂
    have e₁ := (hrange c₁).mp hc₁
    have e₂ := (hrange c₂).mp hc₂
    change (Φ.Φ.symm.toLinearMap ∘ₗ Matrix.mulVecLin Jᴴ) (mulBy (ω.ω (zw ys.length ++ zw ys.length) (zw ys.length) (strProdMap M xfer roots conj keep positive d lxfer hpc R e μ ys.length)) (ω.split (zw ys.length) (zw ys.length)) c₁ c₂) = (Φ.Φ.symm.toLinearMap ∘ₗ Matrix.mulVecLin Jᴴ) c₁ * (Φ.Φ.symm.toLinearMap ∘ₗ Matrix.mulVecLin Jᴴ) c₂
    rw [hΞ, hΞ, hΞ, ← e₁, ← e₂, ← hmul1]
    rw [show Jᴴ *ᵥ (J *ᵥ (Jᴴ *ᵥ c₁)) = Jᴴ *ᵥ c₁ by rw [Matrix.mulVec_mulVec, hJ1, Matrix.one_mulVec],
      show Jᴴ *ᵥ (J *ᵥ (Jᴴ *ᵥ c₂)) = Jᴴ *ᵥ c₂ by rw [Matrix.mulVec_mulVec, hJ1, Matrix.one_mulVec]]
    apply Φ.Φ.injective
    rw [LinearEquiv.apply_symm_apply, ← Φ.mul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · intro c
    rw [hΞ, hΞ, Matrix.mulVec_mulVec, hJγ, ← Matrix.mulVec_mulVec]
    apply Φ.Φ.injective
    rw [LinearEquiv.apply_symm_apply, ← hgrad, LinearEquiv.apply_symm_apply]
  · rw [hΞ, hJu]
    apply Φ.Φ.injective
    rw [LinearEquiv.apply_symm_apply, Φ.one]

/-- The reading of the coordinates of the empty word: the sum of the coordinates, as a matrix of the point. -/
def nilRead (e : Fin k → ℂ) (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e)) :
    (ω.S [] → ℂ) →ₗ[ℂ] Matrix Unit Unit ℂ where
  toFun c := Matrix.of fun _ _ => ∑ s, c s
  map_add' c c' := by ext; simp [Finset.sum_add_distrib]
  map_smul' a c := by ext; simp [Finset.mul_sum]

/-- **The signed reading of the algebra of the empty string** (Lemma 15.75 (T2e), `N = 0`): the coordinate space is the
point `S_∅`, read as the matrices of a point. -/
theorem readingLawsSigned_nil (e : Fin k → ℂ)
    (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    (he : regAlgProd (frobRegAlg R) e e = e) (hcen : RegAlgCentral (frobRegAlg R) e)
    (pairs : Fin ([] : List (Cs.X pieceSort)).length → Cs.X centreSortJ × Cs.X centreSortJ)
    (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw ([] : List (Cs.X pieceSort)).length))
      (wordL M xfer roots conj keep positive d hpc (zw ([] : List (Cs.X pieceSort)).length)) ℂ)
    (one : LL k (zw ([] : List (Cs.X pieceSort)).length) → ℂ)
    (hm : strProdMap M xfer roots conj keep positive d lxfer hpc R e μ ([] : List (Cs.X pieceSort)).length ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps
        (zw ([] : List (Cs.X pieceSort)).length ++ zw ([] : List (Cs.X pieceSort)).length) (zw ([] : List (Cs.X pieceSort)).length))
    (hone : vecCol M xfer roots conj keep positive d lxfer hpc R (zw ([] : List (Cs.X pieceSort)).length) one ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw ([] : List (Cs.X pieceSort)).length))
    (hunit : ∀ s, stringColOf (ω.ω [] (zw ([] : List (Cs.X pieceSort)).length)
      (vecCol M xfer roots conj keep positive d lxfer hpc R (zw ([] : List (Cs.X pieceSort)).length) one)) s = 1) :
    ReadingLawsSigned M xfer roots conj keep positive d lxfer hpc hper R e ω [] pairs μ Sw one
      (strProdMap M xfer roots conj keep positive d lxfer hpc R e μ ([] : List (Cs.X pieceSort)).length) Unit (fun _ => 0)
      (nilRead M xfer roots conj keep positive d lxfer hpc hper R e ω) := by
  have hsub : Subsingleton (ω.S []) := Fintype.card_le_one_iff_subsingleton.mp
    (omega_nil_card M xfer roots conj keep positive d lxfer hpc hper R e ω).le
  have hne : Nonempty (ω.S []) := by
    rw [← Fintype.card_pos_iff, omega_nil_card M xfer roots conj keep positive d lxfer hpc hper R e ω]; exact one_pos
  obtain ⟨t₀⟩ := hne
  have huniq : ∀ t : ω.S [], t = t₀ := fun t => Subsingleton.elim _ _
  have hsum : ∀ c : ω.S [] → ℂ, ∑ s, c s = c t₀ := fun c =>
    Fintype.sum_eq_single t₀ (fun t ht => absurd (huniq t) ht)
  have hread : ∀ c : ω.S (zw ([] : List (Cs.X pieceSort)).length) → ℂ,
      nilRead M xfer roots conj keep positive d lxfer hpc hper R e ω c = c t₀ • 1 := by
    intro c; ext ⟨⟩ ⟨⟩; simp [nilRead, hsum]
  have hP : stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ([] : List (Cs.X pieceSort)).length pairs ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps (zw ([] : List (Cs.X pieceSort)).length)
        (zw ([] : List (Cs.X pieceSort)).length) :=
    cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e []
  have hparv : ∀ c : ω.S [] → ℂ, parityOpS (ω.par (zw ([] : List (Cs.X pieceSort)).length)) *ᵥ c = c := by
    intro c; funext s
    rw [parityOpS_mulVec]
    have h0 : ω.par [] s = 0 := omega_nil_par M xfer roots conj keep positive d lxfer hpc hper R e ω s
    change zSign (ω.par [] s) * c s = c s
    rw [h0]; simp [zSign]
  have hparU : parityOpS (fun _ : Unit => (0 : ZMod 2)) = 1 := by
    ext i j; simp [parityOpS, Matrix.diagonal, Matrix.one_apply]
  have hid : ω.ω [] [] (wordLeft M xfer roots conj keep positive d lxfer hpc R [] e) = 1 := ω.id []
  have h0 : strProdMap M xfer roots conj keep positive d lxfer hpc R e μ ([] : List (Cs.X pieceSort)).length =
      wordLeft M xfer roots conj keep positive d lxfer hpc R [] e := by
    have hc1 : Fintype.card (wordL M xfer roots conj keep positive d hpc []) = 1 := rfl
    ext ⟨a, w⟩ ⟨b, w'⟩
    have hw : w = w' := Subsingleton.elim (h := Fintype.card_le_one_iff_subsingleton.mp hc1.le) _ _
    subst hw
    simp only [strProdMap, strProdMat, wordLeft, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.one_apply]
    simp [stringMul, Finset.sum_ite_eq', Fintype.sum_unique]
  refine ⟨hP, hm, fun v _ w _ hv hw => strProdMap_vecCol M xfer roots conj keep positive d lxfer hpc hper R he hcen μ 0 hv hw,
    ?_, ?_, ?_, ⟨hone, ?_⟩, fun z hz hPz => omega_col_mem_range ω hP hz hPz⟩
  · refine ⟨fun _ _ => Set.mem_univ _, fun x _ x' _ hxx => ?_, fun X _ => ?_⟩
    · have hxx' := (hread x).symm.trans (hxx.trans (hread x'))
      have h := congrFun (congrFun hxx' ()) ()
      simp at h
      funext s
      rw [huniq s, h]
    · refine ⟨fun _ => X () (), ⟨fun _ => X () (), ?_⟩, ?_⟩
      · rw [Matrix.toLin'_apply]
        change ω.ω [] [] (wordLeft M xfer roots conj keep positive d lxfer hpc R [] e) *ᵥ _ = _
        rw [hid, Matrix.one_mulVec]
      · refine (hread _).trans ?_; ext ⟨⟩ ⟨⟩; simp
  · intro c₁ _ c₂ _
    change nilRead M xfer roots conj keep positive d lxfer hpc hper R e ω
        (ω.ω [] [] (strProdMap M xfer roots conj keep positive d lxfer hpc R e μ ([] : List (Cs.X pieceSort)).length) *ᵥ
          fun s => c₁ (ω.split [] [] s).1 * c₂ (ω.split [] [] s).2) = _
    rw [h0, hid, Matrix.one_mulVec]
    refine (hread _).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· * ·) (hread c₁) (hread c₂)).symm
    rw [huniq (ω.split [] [] t₀).1, huniq (ω.split [] [] t₀).2, smul_mul_smul_comm, Matrix.one_mul]
  · intro c
    rw [hparv, hparU, Matrix.one_mul, Matrix.mul_one]
  · refine (hread _).trans ?_
    rw [hunit, one_smul]

end SymPlGH.Paper.Section15Steps

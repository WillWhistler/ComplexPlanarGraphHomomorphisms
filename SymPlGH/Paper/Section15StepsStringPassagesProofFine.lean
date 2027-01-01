module

public import SymPlGH.Paper.Section15StepsStringPassagesProofHerm
public import SymPlGH.Paper.Section15StepsTransferActions

/-!
# Section 15.11, Lemma 15.38 (7g): the fine tests at the two junctions commute with the passages

The source of the gluing map `Θ_{S,S'}` is `S^p ⊗ 𝒥 ⊗ S'^p` with the lists adjoined, passed by
`c = c_S c_𝒥 c_{S'}` (one after the other). The Gram matrix `Θ^* Θ` is built from the cuts `P`, the two
balancing projections `B₁₂`, `B₂₃` of the products over `𝒩`, and the two fine tests `K₁`, `K₂` at the
junctions, `K₁ = ∑_φ ρ_S(φ) ⊗ ℓ_𝒥(φ)^*`, the action of the fine class `φ` on the last letter of `S` beside
the adjoint of its action on the first letter of `𝒥`, and `K₂` the same at the second junction. Each of
them commutes with `c`.

For a passage `c` through `X` and the self-passage `σ` of `D`, the law `c (1 ⊗ ρ) = (ρ ⊗ 1) (c σ)` of
the action `ρ : X ⊗ D → X` on the last letter reads, in blocks, `c_{ab} ρ_φ = ∑ σ_{ah}(ψ, φ) ρ_ψ c_{hb}`
(`LastLetterLaw`); the adjoint of the law of an action `ℓ : D ⊗ X → X` on the first letter reads
`ℓ_ψ^* c_{ab} = ∑ σ_{hb}(ψ, φ) c_{ah} ℓ_φ^*` (`FirstLetterLaw`). The sum over the middle fine class
then cancels `σ` against itself, and no exchange property of `σ` is needed (`fineTest_comm`).

* `fineSelf_magic`: the blocks of the self-passage `σ` are orthogonal projections.
* `fineTest_comm`: `∑_φ ρ_φ ⊗ ℓ_φ^*` commutes with the successive passage.
* `gluingSource_commutes`: `P B₁₂ B₂₃ K₁ K₂ P` commutes with the passage of the source of `Θ_{S,S'}`, and so
  does each factor (`gluingSourceProj_commutes`, `gluingBalance12_commutes`, `gluingBalance23_commutes`,
  `gluingFine1_commutes`, `gluingFine2_commutes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {D X X' J Y : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype X']
  [DecidableEq X'] [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y]

theorem kron_finsum_left {ι A B C E : Type} [Fintype ι] (N : ι → Matrix A B ℂ) (M : Matrix C E ℂ) :
    (∑ i, N i) ⊗ₖ M = ∑ i, N i ⊗ₖ M := by
  ext a b
  simp [Matrix.sum_apply, Finset.sum_mul]

theorem kron_finsum_right {ι A B C E : Type} [Fintype ι] (M : Matrix A B ℂ) (N : ι → Matrix C E ℂ) :
    M ⊗ₖ (∑ i, N i) = ∑ i, M ⊗ₖ N i := by
  ext a b
  simp [Matrix.sum_apply, Finset.mul_sum]

/-- The blocks of a successive passage of two passages with Hermitian blocks are Hermitian. -/
theorem passageBlock_successive_herm {A : Matrix (X × D) (D × X) ℂ} {B : Matrix (J × D) (D × J) ℂ}
    (hA : ∀ a b, (passageBlock A a b)ᴴ = passageBlock A a b)
    (hB : ∀ a b, (passageBlock B a b)ᴴ = passageBlock B a b) (a b : D) :
    (passageBlock (successiveCarrierPassage A B) a b)ᴴ = passageBlock (successiveCarrierPassage A B) a b := by
  rw [passageBlock_successiveCarrierPassage, conjTranspose_sum]
  simp only [conjTranspose_kronecker, hA, hB]

/-- A map that commutes with every block of a passage commutes with the passage. -/
theorem commutesPass_of_block {c : Matrix (X × D) (D × X) ℂ} {A : Matrix X X ℂ}
    (h : ∀ a b, passageBlock c a b * A = A * passageBlock c a b) : CommutesPass c c A :=
  (commutesPass_iff_block c c A).2 h

/-- The projection onto the range of a passage on a range commutes with the passage. -/
theorem PassageOnRange.commutesPass_proj {Q : Matrix X X ℂ} {c : Matrix (X × D) (D × X) ℂ}
    (h : PassageOnRange Q c) : CommutesPass c c Q :=
  commutesPass_of_block fun a b => ((h.2.2.1 a b).1).trans ((h.2.2.1 a b).2).symm

/-- A finite sum of maps that commute with the passages commutes with them. -/
theorem CommutesPass.passFinsum {ι : Type} [Fintype ι] {c : Matrix (X × D) (D × X) ℂ}
    {c' : Matrix (X' × D) (D × X') ℂ} {f : ι → Matrix X' X ℂ} (h : ∀ i, CommutesPass c c' (f i)) :
    CommutesPass c c' (∑ i, f i) := by
  rw [commutesPass_iff_block]
  intro a b
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (commutesPass_iff_block c c' (f i)).1 (h i) a b

/-- **The law of an action of `D` on the last letter, in blocks**: `c_{ab} ρ_φ = ∑ σ_{ah}(ψ, φ) ρ_ψ c_{hb}`. -/
def LastLetterLaw (c : Matrix (X × D) (D × X) ℂ) (σ : Matrix (D × D) (D × D) ℂ) (L : D → Matrix X X ℂ) :
    Prop :=
  ∀ a b φ, passageBlock c a b * L φ = ∑ h, ∑ ψ, passageBlock σ a h ψ φ • (L ψ * passageBlock c h b)

/-- **The adjoint law of an action of `D` on the first letter, in blocks**:
`ℓ_ψ^* c_{ab} = ∑ σ_{hb}(ψ, φ) c_{ah} ℓ_φ^*`. -/
def FirstLetterLaw (c : Matrix (X × D) (D × X) ℂ) (σ : Matrix (D × D) (D × D) ℂ) (F : D → Matrix X X ℂ) :
    Prop :=
  ∀ a b ψ, F ψ * passageBlock c a b = ∑ h, ∑ φ, passageBlock σ h b ψ φ • (passageBlock c a h * F φ)

/-- The block of an action `X ⊗ D → X` at a fixed element of `D`. -/
def rowBlk (L : Matrix X (X × D) ℂ) (φ : D) : Matrix X X ℂ := Matrix.of fun z z' => L z (z', φ)

/-- The block of an action `D ⊗ X → X` at a fixed element of `D`. -/
def colBlk (F : Matrix X (D × X) ℂ) (φ : D) : Matrix X X ℂ := Matrix.of fun z z' => F z (φ, z')

/-- **The law `c (1 ⊗ ρ) = (ρ ⊗ 1)(c σ)` in blocks.** -/
theorem lastLetterLaw_of_commutes {c : Matrix (X × D) (D × X) ℂ} {σ : Matrix (D × D) (D × D) ℂ}
    {L : Matrix X (X × D) ℂ} (h : CommutesPass (successiveCarrierPassage c σ) c L) :
    LastLetterLaw c σ (rowBlk L) := by
  intro a b φ
  ext z z'
  have e := congrArg (fun A : Matrix X (X × D) ℂ => A z (z', φ)) ((commutesPass_iff_block _ _ _).1 h a b)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, passageBlock_successiveCarrierPassage, Matrix.sum_apply,
    kroneckerMap_apply] at e
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rowBlk, Matrix.of_apply]
  rw [e]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, ψ]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun h _ => by ring

/-- **The adjoint of the law `c (1 ⊗ ℓ) = (ℓ ⊗ 1)(σ c)` in blocks.** -/
theorem firstLetterLaw_of_commutes {c : Matrix (X × D) (D × X) ℂ} {σ : Matrix (D × D) (D × D) ℂ}
    {F : Matrix X (D × X) ℂ} (h : CommutesPass c (successiveCarrierPassage σ c) Fᴴ) :
    FirstLetterLaw c σ (fun φ => (colBlk F φ)ᴴ) := by
  intro a b ψ
  ext z z'
  have e := congrArg (fun A : Matrix (D × X) X ℂ => A (ψ, z) z') ((commutesPass_iff_block _ _ _).1 h a b)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, passageBlock_successiveCarrierPassage, Matrix.sum_apply,
    kroneckerMap_apply] at e
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, colBlk, Matrix.of_apply,
    Matrix.conjTranspose_apply]
  simp only [Matrix.conjTranspose_apply] at e
  rw [← e]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, φ]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun φ _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun h _ => by ring

/-- **The last-letter law passes to a successive passage**, the action on the last letter of the second
string. -/
theorem LastLetterLaw.prefix {cX : Matrix (X × D) (D × X) ℂ} {cJ : Matrix (J × D) (D × J) ℂ}
    {σ : Matrix (D × D) (D × D) ℂ} {L : D → Matrix J J ℂ} (hL : LastLetterLaw cJ σ L) :
    LastLetterLaw (successiveCarrierPassage cX cJ) σ (fun φ => (1 : Matrix X X ℂ) ⊗ₖ L φ) := by
  intro a b φ
  simp only [passageBlock_successiveCarrierPassage, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  calc ∑ g, (passageBlock cX g b ⊗ₖ passageBlock cJ a g : Matrix (X × J) (X × J) ℂ) * ((1 : Matrix X X ℂ) ⊗ₖ L φ)
      = ∑ g, (passageBlock cX g b ⊗ₖ (passageBlock cJ a g * L φ) : Matrix (X × J) (X × J) ℂ) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← mul_kronecker_mul, Matrix.mul_one]
    _ = ∑ g, ∑ h, ∑ ψ, passageBlock σ a h ψ φ •
          (passageBlock cX g b ⊗ₖ (L ψ * passageBlock cJ h g)) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [hL, kron_finsum_right]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [kron_finsum_right]
        exact Finset.sum_congr rfl fun ψ _ => by rw [kronecker_smul]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun g _ => ?_
        rw [← mul_kronecker_mul, Matrix.one_mul]

/-- **The fine test commutes with the successive passage**: for an action `ρ` on the last letter of `X`
and the adjoint `ℓ^*` of an action on the first letter of `J`, `∑_φ ρ_φ ⊗ ℓ_φ^*` commutes with the blocks of
the passage through `X ⊗ J`. The sum over the middle class cancels `σ` against itself. -/
theorem fineTest_comm {cX : Matrix (X × D) (D × X) ℂ} {cJ : Matrix (J × D) (D × J) ℂ}
    {σ : Matrix (D × D) (D × D) ℂ} {L : D → Matrix X X ℂ} {F : D → Matrix J J ℂ}
    (hL : LastLetterLaw cX σ L) (hF : FirstLetterLaw cJ σ F) :
    CommutesPass (successiveCarrierPassage cX cJ) (successiveCarrierPassage cX cJ) (∑ φ, L φ ⊗ₖ F φ) := by
  refine commutesPass_of_block fun a b => ?_
  rw [passageBlock_successiveCarrierPassage]
  calc (∑ g, (passageBlock cX g b ⊗ₖ passageBlock cJ a g : Matrix (X × J) (X × J) ℂ)) * ∑ φ, L φ ⊗ₖ F φ
      = ∑ g, ∑ φ, (passageBlock cX g b * L φ) ⊗ₖ (passageBlock cJ a g * F φ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun φ _ => by rw [← mul_kronecker_mul]
    _ = ∑ g, ∑ φ, ∑ h, ∑ ψ, passageBlock σ g h ψ φ •
          ((L ψ * passageBlock cX h b) ⊗ₖ (passageBlock cJ a g * F φ)) := by
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun φ _ => ?_
        rw [hL, kron_finsum_left]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [kron_finsum_left]
        exact Finset.sum_congr rfl fun ψ _ => by rw [smul_kronecker]
    _ = ∑ h, ∑ ψ, ((L ψ * passageBlock cX h b) ⊗ₖ
          (∑ g, ∑ φ, passageBlock σ g h ψ φ • (passageBlock cJ a g * F φ)) : Matrix (X × J) (X × J) ℂ) := by
        simp only [kron_finsum_right, kronecker_smul]
        conv_rhs => enter [2, h]; rw [Finset.sum_comm]
        conv_rhs => enter [2, h, 2, g]; rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        conv_rhs => enter [2, g]; rw [Finset.sum_comm]
    _ = ∑ h, ∑ ψ, ((L ψ * passageBlock cX h b) ⊗ₖ (F ψ * passageBlock cJ a h) : Matrix (X × J) (X × J) ℂ) := by
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun ψ _ => ?_
        rw [← hF]
    _ = _ := by
        rw [Finset.sum_mul, Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ψ _ => by rw [← mul_kronecker_mul]

end Generic

namespace Corner

open SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

local notation "S" => pair.rightSupport

/-- **The blocks of the self-passage `σ` of the fine classes of rows are orthogonal projections** (Step 1). -/
theorem fineSelf_magic : CheckerboardBlockProjections (fineSelf M) :=
  checkerboardBlockProjections_of_copyNatural _ (M.family.exchange false false).iso
    (M.family.exchange false false).coiso (M.family.exchange false false).copyLeft
    (rowUnit_of_unit M.shostLaws.r_unit)

theorem fineSelf_herm (a b : S) : (passageBlock (fineSelf M) a b)ᴴ = passageBlock (fineSelf M) a b :=
  ((fineSelf_magic M).hermitian a b).eq

variable (k : ℕ) (r : Fin k) (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

/-- The source of the gluing map `Θ_{S,S'}`, `(𝒩 ⊗ S) ⊗ (𝒩 ⊗ A A) ⊗ (𝒩 ⊗ S')`, `S = S₀ b`, `S' = b' S₁`. -/
abbrev GluingSource : Type :=
  ((ListTup M k × strType q (S₀ ++ [b])) × (ListTup M k × (Fin q × Fin q))) × (ListTup M k × strType q (b' :: S₁))

/-- **The cut `P` of the source** of `Θ_{S,S'}`: `l(p) r(p)` on each of the three factors. -/
def gluingSourceProj : Matrix (GluingSource M k S₀ b b' S₁) (GluingSource M k S₀ b b' S₁) ℂ :=
  (returning (shoreKindCharts M) (listR k)
      (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) (S₀ ++ [b]) ⊗ₖ
    transferProj M k r) ⊗ₖ
  returning (shoreKindCharts M) (listR k)
    (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) (b' :: S₁)

/-- **The balancing `B₁₂` of the first junction**: the product over `𝒩` of `𝒩 ⊗ S` (right action) and
`𝒩 ⊗ A A` (left action), beside `𝒩 ⊗ S'`. -/
def gluingBalance12 : Matrix (GluingSource M k S₀ b b' S₁) (GluingSource M k S₀ b b' S₁) ℂ :=
  balanceWith (listR k) (adjRight (outerCodeFamily _ _ M.hL M.hR) (listR k) ((shoreKindCharts M).strCarrier (S₀ ++ [b])))
      (adjLeft (Y := Fin q × Fin q) (outerCodeFamily _ _ M.hL M.hR) (listR k)) ⊗ₖ
    (1 : Matrix (ListTup M k × strType q (b' :: S₁)) (ListTup M k × strType q (b' :: S₁)) ℂ)

/-- **The balancing `B₂₃` of the second junction**: `∑ 1 ⊗ r(yᵢ) ⊗ l(y'ᵢ)` with `m^*(1) = ∑ yᵢ ⊗ y'ᵢ`, the right
action on `𝒩 ⊗ A A` through the carrier `A ⊗ A` and the left action on `𝒩 ⊗ S'`. -/
def gluingBalance23 : Matrix (GluingSource M k S₀ b b' S₁) (GluingSource M k S₀ b b' S₁) ℂ :=
  ∑ p : ListTup M k × ListTup M k,
    coUnit ((outerCodeFamily _ _ M.hL M.hR).frameMul (listR k)) ((outerCodeFamily _ _ M.hL M.hR).frameUnit (listR k)) p •
      (((1 : Matrix (ListTup M k × strType q (S₀ ++ [b])) (ListTup M k × strType q (S₀ ++ [b])) ℂ) ⊗ₖ
          adjRight (outerCodeFamily _ _ M.hL M.hR) (listR k) (M.AL.tensor M.AL) (Pi.single p.1 1)) ⊗ₖ
        adjLeft (Y := strType q (b' :: S₁)) (outerCodeFamily _ _ M.hL M.hR) (listR k) (Pi.single p.2 1))

/-- **The fine test `K₁` at the first junction**: `∑_φ ρ_S(φ) ⊗ ℓ_𝒥(φ)^*`, the action of the fine class `φ` on
the last letter of `S` beside the adjoint of its action on the first letter of `𝒥`, beside `𝒩 ⊗ S'`. -/
def gluingFine1 : Matrix (GluingSource M k S₀ b b' S₁) (GluingSource M k S₀ b b' S₁) ℂ :=
  (∑ φ : S, rowBlk (lastLetterAction M k S₀ b) φ ⊗ₖ (colBlk (transferFirstAction M k) φ)ᴴ) ⊗ₖ
    (1 : Matrix (ListTup M k × strType q (b' :: S₁)) (ListTup M k × strType q (b' :: S₁)) ℂ)

/-- **The fine test `K₂` at the second junction**: `∑_φ ρ_𝒥(φ) ⊗ ℓ_{S'}(φ)^*`, beside `𝒩 ⊗ S`. -/
def gluingFine2 : Matrix (GluingSource M k S₀ b b' S₁) (GluingSource M k S₀ b b' S₁) ℂ :=
  ∑ φ : S, ((1 : Matrix (ListTup M k × strType q (S₀ ++ [b])) (ListTup M k × strType q (S₀ ++ [b])) ℂ) ⊗ₖ
      rowBlk (transferLastAction M k) φ) ⊗ₖ (colBlk (firstLetterAction M k b' S₁) φ)ᴴ

/-- **The Gram projection of the source** of `Θ_{S,S'}`: `P B₁₂ B₂₃ K₁ K₂ P`. -/
def gluingSourceGram : Matrix (GluingSource M k S₀ b b' S₁) (GluingSource M k S₀ b b' S₁) ℂ :=
  gluingSourceProj M k r S₀ b b' S₁ * gluingBalance12 M k S₀ b b' S₁ * gluingBalance23 M k S₀ b b' S₁ *
    gluingFine1 M k S₀ b b' S₁ * gluingFine2 M k S₀ b b' S₁ * gluingSourceProj M k r S₀ b b' S₁

section Passages

variable {M k r S₀ b b' S₁}

/-- **The cut `P` commutes with the passage of the source.** -/
theorem gluingSourceProj_commutes
    {cX : Matrix ((ListTup M k × strType q (S₀ ++ [b])) × S) (S × (ListTup M k × strType q (S₀ ++ [b]))) ℂ}
    {cJ : Matrix ((ListTup M k × (Fin q × Fin q)) × S) (S × (ListTup M k × (Fin q × Fin q))) ℂ}
    {cY : Matrix ((ListTup M k × strType q (b' :: S₁)) × S) (S × (ListTup M k × strType q (b' :: S₁))) ℂ}
    (hX : PassageOnRange (returning (shoreKindCharts M) (listR k)
      (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) (S₀ ++ [b])) cX)
    (hJ : PassageOnRange (transferProj M k r) cJ)
    (hY : PassageOnRange (returning (shoreKindCharts M) (listR k)
      (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) (b' :: S₁)) cY) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage cX cJ) cY)
      (successiveCarrierPassage (successiveCarrierPassage cX cJ) cY) (gluingSourceProj M k r S₀ b b' S₁) := by
  unfold gluingSourceProj
  exact (hX.commutesPass_proj.passKron hJ.commutesPass_proj).passKron hY.commutesPass_proj

/-- **The balancing `B₁₂` commutes with the passage of the source**, by the commutation of the passages with
the right action on `𝒩 ⊗ S` and the left action on `𝒩 ⊗ A A` (the third remark of (7a)). -/
theorem gluingBalance12_commutes
    {cX : Matrix ((ListTup M k × strType q (S₀ ++ [b])) × S) (S × (ListTup M k × strType q (S₀ ++ [b]))) ℂ}
    {cJ : Matrix ((ListTup M k × (Fin q × Fin q)) × S) (S × (ListTup M k × (Fin q × Fin q))) ℂ}
    {cY : Matrix ((ListTup M k × strType q (b' :: S₁)) × S) (S × (ListTup M k × strType q (b' :: S₁))) ℂ}
    (hXr : ∀ (η : ListTup M k → ℂ) (a e : S), passageBlock cX a e *
        adjRight (outerCodeFamily _ _ M.hL M.hR) (listR k) ((shoreKindCharts M).strCarrier (S₀ ++ [b])) η =
      adjRight (outerCodeFamily _ _ M.hL M.hR) (listR k) ((shoreKindCharts M).strCarrier (S₀ ++ [b])) η *
        passageBlock cX a e)
    (hJl : ∀ (η : ListTup M k → ℂ) (a e : S), passageBlock cJ a e *
        adjLeft (outerCodeFamily _ _ M.hL M.hR) (listR k) η =
      adjLeft (outerCodeFamily _ _ M.hL M.hR) (listR k) η * passageBlock cJ a e) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage cX cJ) cY)
      (successiveCarrierPassage (successiveCarrierPassage cX cJ) cY) (gluingBalance12 M k S₀ b b' S₁) := by
  refine CommutesPass.passKron ?_ CommutesPass.passOne
  exact CommutesPass.passFinsum fun _ => CommutesPass.passSmul _
    ((commutesPass_of_block (hXr _)).passKron (commutesPass_of_block (hJl _)))

/-- **The balancing `B₂₃` commutes with the passage of the source.** -/
theorem gluingBalance23_commutes
    {cX : Matrix ((ListTup M k × strType q (S₀ ++ [b])) × S) (S × (ListTup M k × strType q (S₀ ++ [b]))) ℂ}
    {cJ : Matrix ((ListTup M k × (Fin q × Fin q)) × S) (S × (ListTup M k × (Fin q × Fin q))) ℂ}
    {cY : Matrix ((ListTup M k × strType q (b' :: S₁)) × S) (S × (ListTup M k × strType q (b' :: S₁))) ℂ}
    (hJr : ∀ (η : ListTup M k → ℂ) (a e : S), passageBlock cJ a e *
        adjRight (outerCodeFamily _ _ M.hL M.hR) (listR k) (M.AL.tensor M.AL) η =
      adjRight (outerCodeFamily _ _ M.hL M.hR) (listR k) (M.AL.tensor M.AL) η * passageBlock cJ a e)
    (hYl : ∀ (η : ListTup M k → ℂ) (a e : S), passageBlock cY a e *
        adjLeft (outerCodeFamily _ _ M.hL M.hR) (listR k) η =
      adjLeft (outerCodeFamily _ _ M.hL M.hR) (listR k) η * passageBlock cY a e) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage cX cJ) cY)
      (successiveCarrierPassage (successiveCarrierPassage cX cJ) cY) (gluingBalance23 M k S₀ b b' S₁) :=
  CommutesPass.passFinsum fun _ => CommutesPass.passSmul _
    ((CommutesPass.passOne.passKron (commutesPass_of_block (hJr _))).passKron (commutesPass_of_block (hYl _)))

/-- **The fine test `K₁` commutes with the passage of the source**: the action on the last letter of `S`
commutes with the passages (7g (ii)), and so does the action on the first letter of `𝒥` (Lemma 15.36), hence
its adjoint, the blocks being Hermitian. -/
theorem gluingFine1_commutes
    {cX : Matrix ((ListTup M k × strType q (S₀ ++ [b])) × S) (S × (ListTup M k × strType q (S₀ ++ [b]))) ℂ}
    {cJ : Matrix ((ListTup M k × (Fin q × Fin q)) × S) (S × (ListTup M k × (Fin q × Fin q))) ℂ}
    {cY : Matrix ((ListTup M k × strType q (b' :: S₁)) × S) (S × (ListTup M k × strType q (b' :: S₁))) ℂ}
    (hJ : PassageOnRange (transferProj M k r) cJ)
    (hXlast : cX * ((1 : Matrix S S ℂ) ⊗ₖ lastLetterAction M k S₀ b) =
      (lastLetterAction M k S₀ b ⊗ₖ (1 : Matrix S S ℂ)) * successiveCarrierPassage cX (fineSelf M))
    (hJfirst : cJ * ((1 : Matrix S S ℂ) ⊗ₖ transferFirstAction M k) =
      (transferFirstAction M k ⊗ₖ (1 : Matrix S S ℂ)) * successiveCarrierPassage (fineSelf M) cJ) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage cX cJ) cY)
      (successiveCarrierPassage (successiveCarrierPassage cX cJ) cY) (gluingFine1 M k S₀ b b' S₁) := by
  have hF := firstLetterLaw_of_commutes (commutesPass_adjoint_of_herm
    (passageBlock_successive_herm (fineSelf_herm M) hJ.block_herm) hJ.block_herm hJfirst)
  exact (fineTest_comm (lastLetterLaw_of_commutes hXlast) hF).passKron CommutesPass.passOne

/-- **The fine test `K₂` commutes with the passage of the source**: the action on the second letter of `𝒥`
(Lemma 15.36) and the adjoint of the action on the first letter of `S'` (7g (ii)). -/
theorem gluingFine2_commutes
    {cX : Matrix ((ListTup M k × strType q (S₀ ++ [b])) × S) (S × (ListTup M k × strType q (S₀ ++ [b]))) ℂ}
    {cJ : Matrix ((ListTup M k × (Fin q × Fin q)) × S) (S × (ListTup M k × (Fin q × Fin q))) ℂ}
    {cY : Matrix ((ListTup M k × strType q (b' :: S₁)) × S) (S × (ListTup M k × strType q (b' :: S₁))) ℂ}
    (hY : PassageOnRange (returning (shoreKindCharts M) (listR k)
      (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) (b' :: S₁)) cY)
    (hJlast : cJ * ((1 : Matrix S S ℂ) ⊗ₖ transferLastAction M k) =
      (transferLastAction M k ⊗ₖ (1 : Matrix S S ℂ)) * successiveCarrierPassage cJ (fineSelf M))
    (hYfirst : cY * ((1 : Matrix S S ℂ) ⊗ₖ firstLetterAction M k b' S₁) =
      (firstLetterAction M k b' S₁ ⊗ₖ (1 : Matrix S S ℂ)) * successiveCarrierPassage (fineSelf M) cY) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage cX cJ) cY)
      (successiveCarrierPassage (successiveCarrierPassage cX cJ) cY) (gluingFine2 M k S₀ b b' S₁) := by
  have hF := firstLetterLaw_of_commutes (commutesPass_adjoint_of_herm
    (passageBlock_successive_herm (fineSelf_herm M) hY.block_herm) hY.block_herm hYfirst)
  exact fineTest_comm (LastLetterLaw.prefix (cX := cX) (lastLetterLaw_of_commutes hJlast)) hF

/-- **The Gram projection `P B₁₂ B₂₃ K₁ K₂ P` of the source of `Θ_{S,S'}` commutes with the passage
`c_S c_𝒥 c_{S'}` of the source** (Lemma 15.38, the step of the induction): the passages are passages on the
ranges of the cuts, commute with the actions of `𝒩` (7g (i), Lemma 15.36) and with the actions of the fine
classes on the letters at the two junctions (7g (ii), Lemma 15.36). -/
theorem gluingSource_commutes
    {cX : Matrix ((ListTup M k × strType q (S₀ ++ [b])) × S) (S × (ListTup M k × strType q (S₀ ++ [b]))) ℂ}
    {cJ : Matrix ((ListTup M k × (Fin q × Fin q)) × S) (S × (ListTup M k × (Fin q × Fin q))) ℂ}
    {cY : Matrix ((ListTup M k × strType q (b' :: S₁)) × S) (S × (ListTup M k × strType q (b' :: S₁))) ℂ}
    (hX : PassageOnRange (returning (shoreKindCharts M) (listR k)
      (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) (S₀ ++ [b])) cX)
    (hJ : PassageOnRange (transferProj M k r) cJ)
    (hY : PassageOnRange (returning (shoreKindCharts M) (listR k)
      (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) (b' :: S₁)) cY)
    (hXr : ∀ (η : ListTup M k → ℂ) (a e : S), passageBlock cX a e *
        adjRight (outerCodeFamily _ _ M.hL M.hR) (listR k) ((shoreKindCharts M).strCarrier (S₀ ++ [b])) η =
      adjRight (outerCodeFamily _ _ M.hL M.hR) (listR k) ((shoreKindCharts M).strCarrier (S₀ ++ [b])) η *
        passageBlock cX a e)
    (hJl : ∀ (η : ListTup M k → ℂ) (a e : S), passageBlock cJ a e *
        adjLeft (outerCodeFamily _ _ M.hL M.hR) (listR k) η =
      adjLeft (outerCodeFamily _ _ M.hL M.hR) (listR k) η * passageBlock cJ a e)
    (hJr : ∀ (η : ListTup M k → ℂ) (a e : S), passageBlock cJ a e *
        adjRight (outerCodeFamily _ _ M.hL M.hR) (listR k) (M.AL.tensor M.AL) η =
      adjRight (outerCodeFamily _ _ M.hL M.hR) (listR k) (M.AL.tensor M.AL) η * passageBlock cJ a e)
    (hYl : ∀ (η : ListTup M k → ℂ) (a e : S), passageBlock cY a e *
        adjLeft (outerCodeFamily _ _ M.hL M.hR) (listR k) η =
      adjLeft (outerCodeFamily _ _ M.hL M.hR) (listR k) η * passageBlock cY a e)
    (hXlast : cX * ((1 : Matrix S S ℂ) ⊗ₖ lastLetterAction M k S₀ b) =
      (lastLetterAction M k S₀ b ⊗ₖ (1 : Matrix S S ℂ)) * successiveCarrierPassage cX (fineSelf M))
    (hJfirst : cJ * ((1 : Matrix S S ℂ) ⊗ₖ transferFirstAction M k) =
      (transferFirstAction M k ⊗ₖ (1 : Matrix S S ℂ)) * successiveCarrierPassage (fineSelf M) cJ)
    (hJlast : cJ * ((1 : Matrix S S ℂ) ⊗ₖ transferLastAction M k) =
      (transferLastAction M k ⊗ₖ (1 : Matrix S S ℂ)) * successiveCarrierPassage cJ (fineSelf M))
    (hYfirst : cY * ((1 : Matrix S S ℂ) ⊗ₖ firstLetterAction M k b' S₁) =
      (firstLetterAction M k b' S₁ ⊗ₖ (1 : Matrix S S ℂ)) * successiveCarrierPassage (fineSelf M) cY) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage cX cJ) cY)
      (successiveCarrierPassage (successiveCarrierPassage cX cJ) cY) (gluingSourceGram M k r S₀ b b' S₁) := by
  have hP := gluingSourceProj_commutes hX hJ hY
  unfold gluingSourceGram
  refine CommutesPass.passComp hP ?_
  refine CommutesPass.passComp (gluingFine2_commutes hY hJlast hYfirst) ?_
  refine CommutesPass.passComp (gluingFine1_commutes hJ hXlast hJfirst) ?_
  refine CommutesPass.passComp (gluingBalance23_commutes hJr hYl) ?_
  exact CommutesPass.passComp (gluingBalance12_commutes hXr hJl) hP

end Passages

end Corner

end SymPlGH.Paper.Section15Steps

module

public import SymPlGH.Paper.Section15CentreInPairsLaws
public import SymPlGH.Paper.Section15PairsOfLoopsCore
public import SymPlGH.Paper.Section15BundlesActionsNatural
public import SymPlGH.Paper.Section13DiagramsCentralMaps

@[expose] public section

/-!
# Lemmas 15.66, 15.67: the two insertions of the centre in `J` as central maps of the family

The lifts `f^♮`, `g^♮` of the two insertions of the centre in `J` (`centreLeftLift`, `centreRightLift`), read on the
words of the family of the bundles (`centreLeftWord`, `centreRightWord`), are cut by the identities of their words
and are passed by every code of the family: the coarse label wires and the bundles pass them by the passages of
Lemma 15.57 (`joint_lift_line_natural`). So they are central maps of the family (`centreInsertCentral`), with
`φ η_Z = η_J` and `φ m_Z = m_J (φ ⊗ φ)` on the bundled codes.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- A map between two one-letter words, read from a map between the codes. -/
abbrev oneWordMap {s s' : σ} (φ : Matrix (F.code s').H (F.code s).H ℂ) : Matrix (F.word [s']) (F.word [s]) ℂ :=
  φ.submatrix (wordOne (fun s => (F.code s).H) s') (wordOne (fun s => (F.code s).H) s)

/-- **The cabled crossing of a code with a one-letter word** is the crossing, cut to the codes. -/
theorem crossWord_one_letter (a t : σ) :
    F.crossWord a [t] = (((F.code t).P ⊗ₖ (F.code a).P) * (F.T a t * ((F.code a).P ⊗ₖ (F.code t).P))).submatrix
      (wordTwo (fun s => (F.code s).H) t a) (wordTwo (fun s => (F.code s).H) a t) := by
  have hn1 : wordNil (fun s => (F.code s).H) [t, a] = Equiv.refl _ := Equiv.ext fun _ => rfl
  have hn2 : wordNil (fun s => (F.code s).H) [a, t] = Equiv.refl _ := Equiv.ext fun _ => rfl
  have A1 : (id (wordKron (F.wordProj [t]) (F.wordProj [a])) : Matrix (F.word [t, a]) (F.word [t, a]) ℂ) =
      ((F.code t).P ⊗ₖ (F.code a).P).submatrix (wordTwo (fun s => (F.code s).H) t a)
        (wordTwo (fun s => (F.code s).H) t a) := by
    simp only [id]; rw [F.wordProj_single, F.wordProj_single]; rfl
  have A2 : (id (wordKron (F.crossGen a t) (F.wordProj [])) : Matrix (F.word [t, a]) (F.word [a, t]) ℂ) =
      (F.T a t * ((F.code a).P ⊗ₖ (F.code t).P)).submatrix (wordTwo (fun s => (F.code s).H) t a)
        (wordTwo (fun s => (F.code s).H) a t) := by
    simp only [id]; rw [FrobCodeFamily.wordProj_nil, wordKron_one_right, hn1, hn2]; rfl
  show (id (wordKron (F.wordProj [t]) (F.wordProj [a])) : Matrix (F.word [t, a]) (F.word [t, a]) ℂ) *
      (id (wordKron (F.crossGen a t) (F.wordProj [])) : Matrix (F.word [t, a]) (F.word [a, t]) ℂ) = _
  rw [A1, A2, Matrix.submatrix_mul_equiv]

/-- Block by block naturality of a passage gives the matrix naturality `P' (1 ⊗ f) = (f ⊗ 1) P`. -/
theorem pass_natural_of_blocks {H H' U : Type} [Fintype H] [DecidableEq H] [Fintype H'] [DecidableEq H']
    [Fintype U] [DecidableEq U] {P : Matrix (H × U) (U × H) ℂ} {P' : Matrix (H' × U) (U × H') ℂ}
    {fl : Matrix H' H ℂ} (h : ∀ a c, passageBlock P' a c * fl = fl * passageBlock P a c) :
    P' * ((1 : Matrix U U ℂ) ⊗ₖ fl) = (fl ⊗ₖ (1 : Matrix U U ℂ)) * P := by
  ext ⟨y, a⟩ ⟨c, x⟩
  have e := congrFun (congrFun (h a c) y) x
  simp only [Matrix.mul_apply, passageBlock] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact e

/-- **A map between codes with trivial projections is passed by every code whose passages it intertwines block by
block**: the naturality field of a central map from `[s]` to `[s']`. -/
theorem oneWordMap_natural {s s' : σ} (hP : (F.code s).P = 1) (hP' : (F.code s').P = 1)
    (φ : Matrix (F.code s').H (F.code s).H ℂ)
    (h : ∀ a (x y : (F.code a).H), passageBlock (F.T a s') x y * φ = φ * passageBlock (F.T a s) x y) (a : σ) :
    F.crossWord a [s'] * (id (wordKron (F.projGen a) (oneWordMap F φ)) : Matrix (F.word (a :: [s'])) (F.word (a :: [s])) ℂ) =
      wordKron (oneWordMap F φ) (F.projGen a) * F.crossWord a [s] := by
  have hT : ∀ t, F.T a t * ((F.code a).P ⊗ₖ (1 : Matrix (F.code t).H (F.code t).H ℂ)) =
      ((1 : Matrix (F.code t).H (F.code t).H ℂ) ⊗ₖ (F.code a).P) * F.T a t := fun t => (F.laws a t).support
  have hPa : (F.code a).P * (F.code a).P = (F.code a).P := (F.code a).idem
  have core := pass_natural_of_blocks (h a)
  have e1 : wordKron (F.projGen a) (oneWordMap F φ) = ((F.code a).P ⊗ₖ φ).submatrix
      (wordTwo (fun s => (F.code s).H) a s') (wordTwo (fun s => (F.code s).H) a s) := rfl
  have e2 : wordKron (oneWordMap F φ) (F.projGen a) = (φ ⊗ₖ (F.code a).P).submatrix
      (wordTwo (fun s => (F.code s).H) s' a) (wordTwo (fun s => (F.code s).H) s a) := rfl
  rw [id, e1, e2, crossWord_one_letter, crossWord_one_letter, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hP, hP']
  congr 1
  have k1 : ((F.code a).P ⊗ₖ (1 : Matrix (F.code s').H (F.code s').H ℂ)) * ((F.code a).P ⊗ₖ φ) =
      ((1 : Matrix (F.code a).H (F.code a).H ℂ) ⊗ₖ φ) * ((F.code a).P ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hPa, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  have k2 : (φ ⊗ₖ (F.code a).P) * ((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ (F.code a).P) =
      (φ ⊗ₖ (1 : Matrix (F.code a).H (F.code a).H ℂ)) *
        ((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ (F.code a).P) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hPa, Matrix.mul_one, Matrix.one_mul]
  have k3 : ((1 : Matrix (F.code s').H (F.code s').H ℂ) ⊗ₖ (F.code a).P) * (φ ⊗ₖ (1 : Matrix (F.code a).H (F.code a).H ℂ)) =
      (φ ⊗ₖ (1 : Matrix (F.code a).H (F.code a).H ℂ)) * ((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ (F.code a).P) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  calc _ = ((1 : Matrix (F.code s').H (F.code s').H ℂ) ⊗ₖ (F.code a).P) * (F.T a s' *
        (((F.code a).P ⊗ₖ (1 : Matrix (F.code s').H (F.code s').H ℂ)) * ((F.code a).P ⊗ₖ φ))) := by
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix (F.code s').H (F.code s').H ℂ) ⊗ₖ (F.code a).P) *
        ((F.T a s' * ((1 : Matrix (F.code a).H (F.code a).H ℂ) ⊗ₖ φ)) *
          ((F.code a).P ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ))) := by
        rw [k1, Matrix.mul_assoc]
    _ = (((1 : Matrix (F.code s').H (F.code s').H ℂ) ⊗ₖ (F.code a).P) * (φ ⊗ₖ (1 : Matrix (F.code a).H (F.code a).H ℂ))) *
        (F.T a s * ((F.code a).P ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ))) := by
        rw [core]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [k3, ← k2]; simp only [Matrix.mul_assoc]

theorem wordProj_single_of_one {s : σ} (hP : (F.code s).P = 1) : F.wordProj [s] = 1 := by
  rw [F.wordProj_single, FrobCodeFamily.projGen, hP, Matrix.submatrix_one_equiv]

theorem oneWordMap_mul_unitGen {s s' : σ} (hP : (F.code s).P = 1) (hP' : (F.code s').P = 1)
    (φ : Matrix (F.code s').H (F.code s).H ℂ) (h : φ * (F.code s).η = (F.code s').η) :
    oneWordMap F φ * F.unitGen s = F.unitGen s' := by
  rw [FrobCodeFamily.unitGen, FrobCodeFamily.unitGen, hP, hP', Matrix.one_mul, Matrix.one_mul,
    Matrix.submatrix_mul_equiv, h]

theorem oneWordMap_mul_mulGen {s s' : σ} (hP : (F.code s).P = 1) (hP' : (F.code s').P = 1)
    (φ : Matrix (F.code s').H (F.code s).H ℂ) (h : φ * (F.code s).m = (F.code s').m * (φ ⊗ₖ φ)) :
    oneWordMap F φ * F.mulGen s = F.mulGen s' *
      (id (wordKron (oneWordMap F φ) (oneWordMap F φ)) : Matrix (F.word [s', s']) (F.word [s, s]) ℂ) := by
  have e : (id (wordKron (oneWordMap F φ) (oneWordMap F φ)) : Matrix (F.word [s', s']) (F.word [s, s]) ℂ) =
      (φ ⊗ₖ φ).submatrix
      (wordTwo (fun s => (F.code s).H) s' s') (wordTwo (fun s => (F.code s).H) s s) := rfl
  rw [e, FrobCodeFamily.mulGen, FrobCodeFamily.mulGen, hP, hP', Matrix.one_kronecker_one, Matrix.one_kronecker_one,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, h]

/-- **A pairing of two maps through the product of a code, read on the words**: from
`η'^* m' (φ ⊗ ψ) = κ c^*` on the codes, the same with `unitGen`, `mulGen` and `wordKron`. -/
theorem oneWordMap_pair_count {s s' : σ} (hP' : (F.code s').P = 1) (φ ψ : Matrix (F.code s').H (F.code s).H ℂ)
    (κ : ℂ) (c : Matrix ((F.code s).H × (F.code s).H) Unit ℂ)
    (h : ((F.code s').η)ᴴ * (F.code s').m * (φ ⊗ₖ ψ) = κ • cᴴ) :
    HMul.hMul (HMul.hMul (F.unitGen s')ᴴ (F.mulGen s'))
        (id (wordKron (oneWordMap F φ) (oneWordMap F ψ)) : Matrix (F.word [s', s']) (F.word [s, s]) ℂ) =
      κ • (c.submatrix (wordTwo (fun s => (F.code s).H) s s) (fun _ => ()))ᴴ := by
  have e3 : (id (wordKron (oneWordMap F φ) (oneWordMap F ψ)) : Matrix (F.word [s', s']) (F.word [s, s]) ℂ) =
      (φ ⊗ₖ ψ).submatrix (wordTwo (fun s => (F.code s).H) s' s') (wordTwo (fun s => (F.code s).H) s s) := rfl
  rw [e3, FrobCodeFamily.unitGen, FrobCodeFamily.mulGen, hP', Matrix.one_mul, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.mul_one, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, h, Matrix.conjTranspose_submatrix]
  ext u x
  rfl

end Generic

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr)

/-- The sort of the centre in the family of the coarse label wires and the bundles of Lemma 15.67(a). -/
abbrev centreSort : Bool ⊕ PartCIndex := Sum.inr (Sum.inr (Sum.inl ()))

/-- **The lift of the left insertion of the centre in `J`** (rule (L2)). -/
def centreLeftLift :
    Matrix (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B.L
      (centreWithProduct M xfer roots conj keep positive d hpc).B.L ℂ :=
  (BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc
    (centreLeftMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) (hpc := hpc))).choose

/-- **The lift of the right insertion of the centre in `J`** (rule (L2)). -/
def centreRightLift :
    Matrix (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B.L
      (centreWithProduct M xfer roots conj keep positive d hpc).B.L ℂ :=
  (BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc
    (centreRightMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) (hpc := hpc))).choose

theorem centreLeftLift_isLift :
    IsLiftOf (centreWithProduct M xfer roots conj keep positive d hpc).B.base
      (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B.base
      (centreLeftMap M xfer roots conj keep positive d hpc) (centreLeftLift M xfer roots conj keep positive d hpc) :=
  (BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc
    (centreLeftMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) (hpc := hpc))).choose_spec

theorem centreRightLift_isLift :
    IsLiftOf (centreWithProduct M xfer roots conj keep positive d hpc).B.base
      (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B.base
      (centreRightMap M xfer roots conj keep positive d hpc) (centreRightLift M xfer roots conj keep positive d hpc) :=
  (BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc
    (centreRightMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) (hpc := hpc))).choose_spec

/-- **The left insertion of the centre in `J`, on the words of the family**. -/
def centreLeftWord :
    Matrix ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).word [pairLoopsSort true])
      ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).word [centreSort]) ℂ :=
  oneWordMap (pairLoopsFamily M xfer roots conj keep positive d hpc lxfer)
    (s := centreSort) (s' := pairLoopsSort true) (centreLeftLift M xfer roots conj keep positive d hpc)

/-- **The right insertion of the centre in `J`, on the words of the family**. -/
def centreRightWord :
    Matrix ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).word [pairLoopsSort true])
      ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).word [centreSort]) ℂ :=
  oneWordMap (pairLoopsFamily M xfer roots conj keep positive d hpc lxfer)
    (s := centreSort) (s' := pairLoopsSort true) (centreRightLift M xfer roots conj keep positive d hpc)

theorem pairLoopsFamily_P_centre :
    ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).code centreSort).P = 1 := rfl

theorem pairLoopsFamily_P_pair :
    ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).code (pairLoopsSort true)).P = 1 := rfl

end Bundles

section Central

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr)

/-- **(A0) The left insertion is cut by the identities of its words.** -/
theorem centreLeftWord_cut :
    HMul.hMul ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).wordProj [pairLoopsSort true])
        (centreLeftWord M xfer roots conj keep positive d hpc lxfer) = centreLeftWord M xfer roots conj keep positive d hpc lxfer ∧
      HMul.hMul (centreLeftWord M xfer roots conj keep positive d hpc lxfer)
        ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).wordProj [centreSort]) =
          centreLeftWord M xfer roots conj keep positive d hpc lxfer := by
  rw [wordProj_single_of_one _ (pairLoopsFamily_P_pair M xfer roots conj keep positive d hpc lxfer),
    wordProj_single_of_one _ (pairLoopsFamily_P_centre M xfer roots conj keep positive d hpc lxfer)]
  exact ⟨Matrix.one_mul _, Matrix.mul_one _⟩

/-- **(A0) The right insertion is cut by the identities of its words.** -/
theorem centreRightWord_cut :
    HMul.hMul ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).wordProj [pairLoopsSort true])
        (centreRightWord M xfer roots conj keep positive d hpc lxfer) = centreRightWord M xfer roots conj keep positive d hpc lxfer ∧
      HMul.hMul (centreRightWord M xfer roots conj keep positive d hpc lxfer)
        ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).wordProj [centreSort]) =
          centreRightWord M xfer roots conj keep positive d hpc lxfer := by
  rw [wordProj_single_of_one _ (pairLoopsFamily_P_pair M xfer roots conj keep positive d hpc lxfer),
    wordProj_single_of_one _ (pairLoopsFamily_P_centre M xfer roots conj keep positive d hpc lxfer)]
  exact ⟨Matrix.one_mul _, Matrix.mul_one _⟩

/-- **(A1) The left insertion carries the unit of the centre to the unit of `J`.** -/
theorem centreLeftWord_unit :
    HMul.hMul (centreLeftWord M xfer roots conj keep positive d hpc lxfer)
        ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).unitGen centreSort) =
      (pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).unitGen (pairLoopsSort true) :=
  oneWordMap_mul_unitGen _ (pairLoopsFamily_P_centre M xfer roots conj keep positive d hpc lxfer)
    (pairLoopsFamily_P_pair M xfer roots conj keep positive d hpc lxfer) _
    (bundleCode_hom_unit (centreLeftLift_isLift M xfer roots conj keep positive d hpc) centreLeftMap_unit)

/-- **(A1) The right insertion carries the unit of the centre to the unit of `J`.** -/
theorem centreRightWord_unit :
    HMul.hMul (centreRightWord M xfer roots conj keep positive d hpc lxfer)
        ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).unitGen centreSort) =
      (pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).unitGen (pairLoopsSort true) :=
  oneWordMap_mul_unitGen _ (pairLoopsFamily_P_centre M xfer roots conj keep positive d hpc lxfer)
    (pairLoopsFamily_P_pair M xfer roots conj keep positive d hpc lxfer) _
    (bundleCode_hom_unit (centreRightLift_isLift M xfer roots conj keep positive d hpc) centreRightMap_unit)

/-- **(A2) The left insertion is a homomorphism of the products.** -/
theorem centreLeftWord_mul :
    HMul.hMul (centreLeftWord M xfer roots conj keep positive d hpc lxfer)
        ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).mulGen centreSort) =
      HMul.hMul ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).mulGen (pairLoopsSort true))
        (id (wordKron (centreLeftWord M xfer roots conj keep positive d hpc lxfer)
          (centreLeftWord M xfer roots conj keep positive d hpc lxfer)) :
          Matrix ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).word [pairLoopsSort true, pairLoopsSort true])
            ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).word [centreSort, centreSort]) ℂ) :=
  oneWordMap_mul_mulGen _ (pairLoopsFamily_P_centre M xfer roots conj keep positive d hpc lxfer)
    (pairLoopsFamily_P_pair M xfer roots conj keep positive d hpc lxfer) _
    (bundleCode_hom_mul (centreLeftLift_isLift M xfer roots conj keep positive d hpc) centreLeftMap_mul)

/-- **(A2) The right insertion is a homomorphism of the products.** -/
theorem centreRightWord_mul :
    HMul.hMul (centreRightWord M xfer roots conj keep positive d hpc lxfer)
        ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).mulGen centreSort) =
      HMul.hMul ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).mulGen (pairLoopsSort true))
        (id (wordKron (centreRightWord M xfer roots conj keep positive d hpc lxfer)
          (centreRightWord M xfer roots conj keep positive d hpc lxfer)) :
          Matrix ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).word [pairLoopsSort true, pairLoopsSort true])
            ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).word [centreSort, centreSort]) ℂ) :=
  oneWordMap_mul_mulGen _ (pairLoopsFamily_P_centre M xfer roots conj keep positive d hpc lxfer)
    (pairLoopsFamily_P_pair M xfer roots conj keep positive d hpc lxfer) _
    (bundleCode_hom_mul (centreRightLift_isLift M xfer roots conj keep positive d hpc) centreRightMap_mul)

/-- **(A3) Every code of the family passes the left insertion.** -/
theorem centreLeftWord_natural (a : Bool ⊕ PartCIndex) :
    (pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).crossWord a [pairLoopsSort true] *
        (id (wordKron ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).projGen a)
          (centreLeftWord M xfer roots conj keep positive d hpc lxfer)) :
          Matrix ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).word (a :: [pairLoopsSort true]))
            ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).word (a :: [centreSort])) ℂ) =
      wordKron (centreLeftWord M xfer roots conj keep positive d hpc lxfer)
          ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).projGen a) *
        (pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).crossWord a [centreSort] :=
  oneWordMap_natural _ (pairLoopsFamily_P_centre M xfer roots conj keep positive d hpc lxfer)
    (pairLoopsFamily_P_pair M xfer roots conj keep positive d hpc lxfer) _
    (joint_lift_line_natural M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr true)) centreLeftMap_F0
      (centreLeftLift M xfer roots conj keep positive d hpc) (centreLeftLift_isLift M xfer roots conj keep positive d hpc))
    a

/-- **(A3) Every code of the family passes the right insertion.** -/
theorem centreRightWord_natural (a : Bool ⊕ PartCIndex) :
    (pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).crossWord a [pairLoopsSort true] *
        (id (wordKron ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).projGen a)
          (centreRightWord M xfer roots conj keep positive d hpc lxfer)) :
          Matrix ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).word (a :: [pairLoopsSort true]))
            ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).word (a :: [centreSort])) ℂ) =
      wordKron (centreRightWord M xfer roots conj keep positive d hpc lxfer)
          ((pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).projGen a) *
        (pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).crossWord a [centreSort] :=
  oneWordMap_natural _ (pairLoopsFamily_P_centre M xfer roots conj keep positive d hpc lxfer)
    (pairLoopsFamily_P_pair M xfer roots conj keep positive d hpc lxfer) _
    (joint_lift_line_natural M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr true)) centreRightMap_F0
      (centreRightLift M xfer roots conj keep positive d hpc) (centreRightLift_isLift M xfer roots conj keep positive d hpc))
    a

/-- **The two insertions of the centre in `J` as central maps of the family** (`true`: the left insertion, `false`:
the right insertion), both from the word `[Z]` to the word `[J]`. -/
def centreInsertCentral : (pairLoopsFamily M xfer roots conj keep positive d hpc lxfer).CentralMaps where
  ι := Bool
  src _ := [centreSort]
  tgt _ := [pairLoopsSort true]
  mat b := match b with
    | true => centreLeftWord M xfer roots conj keep positive d hpc lxfer
    | false => centreRightWord M xfer roots conj keep positive d hpc lxfer
  cut_left b := match b with
    | true => (centreLeftWord_cut M xfer roots conj keep positive d hpc lxfer).1
    | false => (centreRightWord_cut M xfer roots conj keep positive d hpc lxfer).1
  cut_right b := match b with
    | true => (centreLeftWord_cut M xfer roots conj keep positive d hpc lxfer).2
    | false => (centreRightWord_cut M xfer roots conj keep positive d hpc lxfer).2
  natural a b := match b with
    | true => centreLeftWord_natural M xfer roots conj keep positive d hpc lxfer a
    | false => centreRightWord_natural M xfer roots conj keep positive d hpc lxfer a

end Central

end SymPlGH.Paper.Section15Steps

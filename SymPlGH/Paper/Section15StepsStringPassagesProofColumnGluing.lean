module

public import SymPlGH.Paper.Section15StepsStringPassagesProofGluing
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnGlueAssoc
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnInduction

/-!
# Section 15.11, Lemma 15.39 (7g on the other side): the gluing maps commute with the passages

The two sides exchanged: the lists are those of the coarse classes of rows (`listL k`), `p = γ_𝔩(e_{rsup})`, and
the letters are the mirror legs. For every splitting `T = S S'` of a mirror string into nonempty strings the passage
`c_T` of the fine classes of columns is glued from `c_S`, the passage `c_𝒥'` of the transfer wire and `c_{S'}`
across `Θ_{S,S'}`: the associativity of the gluing maps regroups the inductive definition (which glues the first
letter to the rest) to any splitting. Hence `Θ_{S,S'}` commutes with the passages (7g (iii)).

* `stringPass_gluedColumn`: `c_{S S'} = κ⁻¹ (Θ ⊗ 1) (c_S c_𝒥' c_{S'}) (1 ⊗ Θ^*)` for every splitting;
* `stringPass_onRangeColumn`, `stringPass_actionsColumn`, `stringPass_lastLetterColumn`: 7g (i) and (ii) for every
  mirror string;
* `stringPass_gluingColumn`: the gluing clause of Lemma 15.38 on the other side.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "T'" => pair.leftSupport
local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "KK" => mirrorKindCharts M
local notation "NN" => ListTupC M k
local notation "JJ" => Fin q × Fin q
local notation "εA" => concatGen (listL k) M.AR (Y := Fin q)

local instance decEqListTupGluingColumn : DecidableEq (ListTupC M k) := inferInstance

/-- `Θ_{a b, b' S₁}`, in the coordinates of `a b b' S₁`. -/
def gluingTwoColumn (a b b' : Bool) (S₁ : List Bool) :
    Matrix (ListTupC M k × strType q (a :: b :: b' :: S₁))
      (((ListTupC M k × strType q [a, b]) × (ListTupC M k × (Fin q × Fin q))) × (ListTupC M k × strType q (b' :: S₁))) ℂ :=
  gluingC M k r [a] b b' S₁

/-- `Θ_{a c S₀ b, b' S₁}`, in the coordinates of `a c (S₀ b b' S₁)`. -/
def gluingLongColumn (a c : Bool) (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool) :
    Matrix (ListTupC M k × strType q (a :: c :: ((S₀ ++ [b]) ++ (b' :: S₁))))
      (((ListTupC M k × strType q (a :: c :: (S₀ ++ [b]))) × (ListTupC M k × (Fin q × Fin q))) ×
        (ListTupC M k × strType q (b' :: S₁))) ℂ :=
  gluingC M k r (a :: c :: S₀) b b' S₁

/-- `Θ_{c S₀ b, b' S₁}`, in the coordinates of `c (S₀ b b' S₁)`. -/
def gluingTailColumn (c : Bool) (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool) :
    Matrix (ListTupC M k × strType q (c :: ((S₀ ++ [b]) ++ (b' :: S₁))))
      (((ListTupC M k × strType q (c :: (S₀ ++ [b]))) × (ListTupC M k × (Fin q × Fin q))) ×
        (ListTupC M k × strType q (b' :: S₁))) ℂ :=
  gluingC M k r (c :: S₀) b b' S₁

section Five

variable (a : Bool) (Xs Ys : List Bool)

/-- The regrouping of the source of the five factors. -/
def fiveAssocColumn :
    Matrix (((((ListTupC M k × strType q [a]) × (ListTupC M k × JJ)) × (ListTupC M k × strType q Xs)) ×
        (ListTupC M k × JJ)) × (ListTupC M k × strType q Ys))
      (((ListTupC M k × strType q [a]) × (ListTupC M k × JJ)) ×
        (((ListTupC M k × strType q Xs) × (ListTupC M k × JJ)) × (ListTupC M k × strType q Ys))) ℂ :=
  (Carrier.assocMat ((ListTupC M k × strType q [a]) × (ListTupC M k × JJ)) (ListTupC M k × strType q Xs)
      (ListTupC M k × JJ) ⊗ₖ (1 : Matrix (ListTupC M k × strType q Ys) (ListTupC M k × strType q Ys) ℂ)) *
    Carrier.assocMat ((ListTupC M k × strType q [a]) × (ListTupC M k × JJ))
      ((ListTupC M k × strType q Xs) × (ListTupC M k × JJ)) (ListTupC M k × strType q Ys)

theorem fiveAssoc_mulVecColumn (u : ListTupC M k × strType q [a] → ℂ) (Z Z' : ListTupC M k × JJ → ℂ)
    (x : ListTupC M k × strType q Xs → ℂ) (y : ListTupC M k × strType q Ys → ℂ) :
    fiveAssocColumn M k a Xs Ys *ᵥ Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec u Z)
        (Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec x Z') y) =
      Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec
        (Evaluation.Frames.tensorVec u Z) x) Z') y := by
  rw [fiveAssocColumn, ← Matrix.mulVec_mulVec, assocMat_mulVec_tensorVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec,
    assocMat_mulVec_tensorVec]

/-- The decomposition of both transfer factors, `ε_A ⊗ ε_A`. -/
def fiveSplitColumn :
    Matrix (((ListTupC M k × strType q [a]) × (ListTupC M k × JJ)) ×
        (((ListTupC M k × strType q Xs) × (ListTupC M k × JJ)) × (ListTupC M k × strType q Ys)))
      (((ListTupC M k × strType q [a]) × ((ListTupC M k × Fin q) × (ListTupC M k × Fin q))) ×
        (((ListTupC M k × strType q Xs) × ((ListTupC M k × Fin q) × (ListTupC M k × Fin q))) ×
          (ListTupC M k × strType q Ys))) ℂ :=
  ((1 : Matrix (ListTupC M k × strType q [a]) (ListTupC M k × strType q [a]) ℂ) ⊗ₖ εA) ⊗ₖ
    (((1 : Matrix (ListTupC M k × strType q Xs) (ListTupC M k × strType q Xs) ℂ) ⊗ₖ εA) ⊗ₖ
      (1 : Matrix (ListTupC M k × strType q Ys) (ListTupC M k × strType q Ys) ℂ))

theorem fiveSplit_coisoColumn : fiveSplitColumn M k a Xs Ys * (fiveSplitColumn M k a Xs Ys)ᴴ = 1 := by
  have h := concatGen_coisometry (listL k) M.AR (Y := Fin q)
  simp only [fiveSplitColumn, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, h,
    Matrix.one_kronecker_one]

/-- **Matrices agreeing on the decomposed factors agree.** -/
theorem eq_of_fiveSplitColumn {T : Type} [Fintype T] [DecidableEq T]
    {A B : Matrix T (((ListTupC M k × strType q [a]) × (ListTupC M k × JJ)) ×
        (((ListTupC M k × strType q Xs) × (ListTupC M k × JJ)) × (ListTupC M k × strType q Ys))) ℂ}
    (h : ∀ (u : ListTupC M k × strType q [a] → ℂ) (z₁ z₂ z₁' z₂' : ListTupC M k × Fin q → ℂ)
      (x : ListTupC M k × strType q Xs → ℂ) (y : ListTupC M k × strType q Ys → ℂ),
      A *ᵥ Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec u (εA *ᵥ Evaluation.Frames.tensorVec z₁ z₂))
          (Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec x (εA *ᵥ Evaluation.Frames.tensorVec z₁' z₂')) y) =
        B *ᵥ Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec u (εA *ᵥ Evaluation.Frames.tensorVec z₁ z₂))
          (Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec x (εA *ᵥ Evaluation.Frames.tensorVec z₁' z₂')) y)) :
    A = B := by
  refine eq_of_mul_coiso (fiveSplit_coisoColumn M k a Xs Ys) (Matrix.ext_of_mulVec_single fun i => ?_)
  obtain ⟨⟨u, z₁, z₂⟩, ⟨⟨x, z₁', z₂'⟩, y⟩⟩ := i
  simp only [single_pair_tensorVec]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, fiveSplitColumn, kronecker_mulVec_tensorVec',
    kronecker_mulVec_tensorVec', kronecker_mulVec_tensorVec', kronecker_mulVec_tensorVec']
  simp only [Matrix.one_mulVec]
  exact h _ _ _ _ _ _ _

end Five

/-- **Associativity of the gluing maps** for `S'' = b`, as matrices. -/
theorem gluing_assoc_matrix_oneColumn (a b b' : Bool) (S₁ : List Bool) :
    gluingTwoColumn M k r a b b' S₁ * ((gluingConsColumn M k r a b [] ⊗ₖ (1 : Matrix (ListTupC M k × JJ) (ListTupC M k × JJ) ℂ)) ⊗ₖ
        (1 : Matrix (ListTupC M k × strType q (b' :: S₁)) (ListTupC M k × strType q (b' :: S₁)) ℂ)) *
        fiveAssocColumn M k a [b] (b' :: S₁) =
      gluingConsColumn M k r a b (b' :: S₁) *
        ((1 : Matrix ((ListTupC M k × strType q [a]) × (ListTupC M k × JJ)) ((ListTupC M k × strType q [a]) × (ListTupC M k × JJ)) ℂ) ⊗ₖ
          gluingConsColumn M k r b b' S₁) := by
  refine eq_of_fiveSplitColumn M k a [b] (b' :: S₁) fun u z₁ z₂ z₁' z₂' x y => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, fiveAssoc_mulVecColumn, kronecker_mulVec_tensorVec',
    kronecker_mulVec_tensorVec', Matrix.one_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    kronecker_mulVec_tensorVec', Matrix.one_mulVec]
  exact gluing_assoc_oneColumn M k r a b b' S₁ u z₁ z₂ z₁' z₂' x y

/-- **Associativity of the gluing maps** for `S'' = c S₀ b`, as matrices. -/
theorem gluing_assoc_matrix_consColumn (a c : Bool) (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool) :
    gluingLongColumn M k r a c S₀ b b' S₁ *
        ((gluingConsColumn M k r a c (S₀ ++ [b]) ⊗ₖ (1 : Matrix (ListTupC M k × JJ) (ListTupC M k × JJ) ℂ)) ⊗ₖ
          (1 : Matrix (ListTupC M k × strType q (b' :: S₁)) (ListTupC M k × strType q (b' :: S₁)) ℂ)) *
        fiveAssocColumn M k a (c :: (S₀ ++ [b])) (b' :: S₁) =
      gluingConsColumn M k r a c ((S₀ ++ [b]) ++ (b' :: S₁)) *
        ((1 : Matrix ((ListTupC M k × strType q [a]) × (ListTupC M k × JJ)) ((ListTupC M k × strType q [a]) × (ListTupC M k × JJ)) ℂ) ⊗ₖ
          gluingTailColumn M k r c S₀ b b' S₁) := by
  refine eq_of_fiveSplitColumn M k a (c :: (S₀ ++ [b])) (b' :: S₁) fun u z₁ z₂ z₁' z₂' x y => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, fiveAssoc_mulVecColumn, kronecker_mulVec_tensorVec',
    kronecker_mulVec_tensorVec', Matrix.one_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    kronecker_mulVec_tensorVec', Matrix.one_mulVec]
  exact gluing_assoc_consColumn M k r a c b b' S₀ S₁ u z₁ z₂ z₁' z₂' x y

/-- **The passage through a mirror string is glued from every splitting** (Lemma 15.39, 7g (iii)). -/
theorem stringPass_gluedColumn : ∀ (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool),
    stringPassColumn M k r ((S₀ ++ [b]) ++ (b' :: S₁)) =
      thetaPass (lamRColumn pair ^ 2) (gluingC M k r S₀ b b' S₁)
        (successiveCarrierPassage (successiveCarrierPassage (stringPassColumn M k r (S₀ ++ [b])) (transferPassC M k r))
          (stringPassColumn M k r (b' :: S₁)))
  | [], b, b', S₁ => rfl
  | [a], b, b', S₁ => by
    show thetaPass (lamRColumn pair ^ 2) (gluingConsColumn M k r a b (b' :: S₁))
        (successiveCarrierPassage (successiveCarrierPassage (legPassColumn M k r a) (transferPassC M k r))
          (thetaPass (lamRColumn pair ^ 2) (gluingConsColumn M k r b b' S₁)
            (successiveCarrierPassage (successiveCarrierPassage (legPassColumn M k r b) (transferPassC M k r))
              (stringPassColumn M k r (b' :: S₁))))) =
      thetaPass (lamRColumn pair ^ 2) (gluingTwoColumn M k r a b b' S₁)
        (successiveCarrierPassage (successiveCarrierPassage
          (thetaPass (lamRColumn pair ^ 2) (gluingConsColumn M k r a b [])
            (successiveCarrierPassage (successiveCarrierPassage (legPassColumn M k r a) (transferPassC M k r))
              (legPassColumn M k r b))) (transferPassC M k r)) (stringPassColumn M k r (b' :: S₁)))
    rw [successive_thetaPass_right, thetaPass_thetaPass, successive_thetaPass_left, successive_thetaPass_left,
      thetaPass_thetaPass, successive_five_assoc, thetaPass_conj]
    congr 1
    exact (gluing_assoc_matrix_oneColumn M k r a b b' S₁).symm
  | a :: c :: S₀, b, b', S₁ => by
    have ih := stringPass_gluedColumn (c :: S₀) b b' S₁
    show thetaPass (lamRColumn pair ^ 2) (gluingConsColumn M k r a c ((S₀ ++ [b]) ++ (b' :: S₁)))
        (successiveCarrierPassage (successiveCarrierPassage (legPassColumn M k r a) (transferPassC M k r))
          (stringPassColumn M k r (((c :: S₀) ++ [b]) ++ (b' :: S₁)))) =
      thetaPass (lamRColumn pair ^ 2) (gluingLongColumn M k r a c S₀ b b' S₁)
        (successiveCarrierPassage (successiveCarrierPassage
          (thetaPass (lamRColumn pair ^ 2) (gluingConsColumn M k r a c (S₀ ++ [b]))
            (successiveCarrierPassage (successiveCarrierPassage (legPassColumn M k r a) (transferPassC M k r))
              (stringPassColumn M k r ((c :: S₀) ++ [b])))) (transferPassC M k r)) (stringPassColumn M k r (b' :: S₁)))
    rw [ih]
    show thetaPass (lamRColumn pair ^ 2) (gluingConsColumn M k r a c ((S₀ ++ [b]) ++ (b' :: S₁)))
        (successiveCarrierPassage (successiveCarrierPassage (legPassColumn M k r a) (transferPassC M k r))
          (thetaPass (lamRColumn pair ^ 2) (gluingTailColumn M k r c S₀ b b' S₁)
            (successiveCarrierPassage (successiveCarrierPassage (stringPassColumn M k r ((c :: S₀) ++ [b]))
              (transferPassC M k r)) (stringPassColumn M k r (b' :: S₁))))) = _
    rw [successive_thetaPass_right, thetaPass_thetaPass, successive_thetaPass_left, successive_thetaPass_left,
      thetaPass_thetaPass, successive_five_assoc, thetaPass_conj]
    congr 1
    exact (gluing_assoc_matrix_consColumn M k r a c S₀ b b' S₁).symm

section Gluing

local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass

variable (hfin : FinitePowerRays (transportedProjection (transferAmbPassC M k) (transferRangeProjC M k r)))
include hfin

/-- **Every passage `c_T` is a passage on the range of `l(p) r(p)`.** -/
theorem stringPass_onRangeColumn (hk : 0 < k) : ∀ T : List Bool,
    PassageOnRange (returning (KK) (listL k) pR T) (stringPassColumn M k r T)
  | [] => emptyPass_onRangeColumn M k r
  | b :: T => (stringPassAux_lawsColumn M k r hfin hk T b).onRange

/-- **Every passage `c_T` commutes with the two actions of `𝒩`** (7g (i)). -/
theorem stringPass_actionsColumn (hk : 0 < k) : ∀ (T : List Bool) (η : ListTupC M k → ℂ) (a e : T'),
    passageBlock (stringPassColumn M k r T) a e * adjLeft (OF) (listL k) η =
        adjLeft (OF) (listL k) η * passageBlock (stringPassColumn M k r T) a e ∧
      passageBlock (stringPassColumn M k r T) a e * adjRight (OF) (listL k) ((KK).strCarrier T) η =
        adjRight (OF) (listL k) ((KK).strCarrier T) η * passageBlock (stringPassColumn M k r T) a e
  | [], η, a, e => emptyPass_actionsColumn M k r η a e
  | b :: T, η, a, e => ⟨(stringPassAux_lawsColumn M k r hfin hk T b).left η a e,
      (stringPassAux_lawsColumn M k r hfin hk T b).right η a e⟩

/-- **The action of the fine classes of columns on the last letter commutes with the passages** (7g (ii)),
for every mirror string. -/
theorem stringPass_lastLetterColumn (hk : 0 < k) : ∀ (S₀ : List Bool) (b : Bool),
    stringPassColumn M k r (S₀ ++ [b]) * ((1 : Matrix T' T' ℂ) ⊗ₖ lastLetterActionC M k S₀ b) =
      (lastLetterActionC M k S₀ b ⊗ₖ (1 : Matrix T' T' ℂ)) *
        successiveCarrierPassage (stringPassColumn M k r (S₀ ++ [b])) (fineSelfR M)
  | [], b => legPass_lastColumn M k r b
  | a :: L, b => stringPass_lastColumn M k r hfin hk L a b

/-- **The gluing maps commute with the passages** (7g (iii) on the other side):
`c_{S S'} (1 ⊗ Θ_{S,S'}) = (Θ_{S,S'} ⊗ 1) c_S c_𝒥' c_{S'}` for every splitting into nonempty mirror strings. -/
theorem stringPass_gluingColumn (hk : 0 < k) : StringPassagesGluingC M k r (transferPassC M k r) (stringPassColumn M k r) := by
  intro S₀ b b' S₁
  have hX := stringPass_onRangeColumn M k r hfin hk (S₀ ++ [b])
  have hY := stringPass_onRangeColumn M k r hfin hk (b' :: S₁)
  have hJ := transferPassC_onRange M k r hfin
  have hJa := transferPass_actionsC M k r hfin
  have hJt := transferPass_lettersC M k r hfin
  have hE := gluingSource_commutesColumn hX hJ hY (fun η a e => (stringPass_actionsColumn M k r hfin hk (S₀ ++ [b]) η a e).2)
    (fun η a e => (hJa η a e).1) (fun η a e => (hJa η a e).2)
    (fun η a e => (stringPass_actionsColumn M k r hfin hk (b' :: S₁) η a e).1)
    (stringPass_lastLetterColumn M k r hfin hk S₀ b) hJt.1 hJt.2 (stringPassAux_lawsColumn M k r hfin hk S₁ b').first
  rw [stringPass_gluedColumn]
  exact (gluing_thetaDataColumn M k r S₀ b b' S₁ hk).commutes hE

end Gluing

end Corner

end SymPlGH.Paper.Section15Steps

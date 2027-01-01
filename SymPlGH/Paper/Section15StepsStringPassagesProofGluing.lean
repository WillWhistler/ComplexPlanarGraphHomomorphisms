module

public import SymPlGH.Paper.Section15StepsStringPassagesProofGlueAssoc

/-!
# Section 15.11, Lemma 15.38 (7g (iii)): the passages commute with every gluing map

The passage through a string does not depend on the splitting at which it is glued: by the associativity
of the gluing maps, `c_T = λ^{-2} (Θ_{S,S'} ⊗ 1) (c_S c_𝒥 c_{S'}) (1 ⊗ Θ_{S,S'}^*)` for every splitting
`T = S S'` into nonempty strings, and so `Θ_{S,S'}` commutes with the passages (15.thetapass).

* `thetaPass_thetaPass`, `successive_thetaPass_right`, `successive_thetaPass_left`, `thetaPass_conj`: the
  algebra of carried passages.
* `successive_five_assoc`: the regrouping of five successive passages.
* `gluing_assoc_matrix_one`, `gluing_assoc_matrix_cons`: the associativity of the gluing maps as matrices.
* `stringPass_glued`: `c_T` is glued from every splitting; `stringPass_gluing`: 7g (iii).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {D X Y W V : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

/-- **A map conjugating the second passage conjugates the successive passage.** -/
theorem successive_conj_right' (P : Matrix (X × D) (D × X) ℂ) (A : Matrix Y W ℂ) (c : Matrix (W × D) (D × W) ℂ)
    (B : Matrix W Y ℂ) :
    successiveCarrierPassage P ((A ⊗ₖ (1 : Matrix D D ℂ)) * c * ((1 : Matrix D D ℂ) ⊗ₖ B)) =
      (((1 : Matrix X X ℂ) ⊗ₖ A) ⊗ₖ (1 : Matrix D D ℂ)) * successiveCarrierPassage P c *
        ((1 : Matrix D D ℂ) ⊗ₖ ((1 : Matrix X X ℂ) ⊗ₖ B)) := by
  refine passage_ext_blocks fun a b => ?_
  rw [passageBlock_sandwich, passageBlock_successiveCarrierPassage]
  change _ = ((1 : Matrix X X ℂ) ⊗ₖ A) * passageBlock (successiveCarrierPassage P c) a b * ((1 : Matrix X X ℂ) ⊗ₖ B)
  rw [passageBlock_successiveCarrierPassage, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, passageBlock_sandwich]
  rfl

/-- **A map conjugating the first passage conjugates the successive passage.** -/
theorem successive_conj_left' (P : Matrix (X × D) (D × X) ℂ) (A : Matrix Y W ℂ) (c : Matrix (W × D) (D × W) ℂ)
    (B : Matrix W Y ℂ) :
    successiveCarrierPassage ((A ⊗ₖ (1 : Matrix D D ℂ)) * c * ((1 : Matrix D D ℂ) ⊗ₖ B)) P =
      ((A ⊗ₖ (1 : Matrix X X ℂ)) ⊗ₖ (1 : Matrix D D ℂ)) * successiveCarrierPassage c P *
        ((1 : Matrix D D ℂ) ⊗ₖ (B ⊗ₖ (1 : Matrix X X ℂ))) := by
  refine passage_ext_blocks fun a b => ?_
  rw [passageBlock_sandwich, passageBlock_successiveCarrierPassage]
  change _ = (A ⊗ₖ (1 : Matrix X X ℂ)) * passageBlock (successiveCarrierPassage c P) a b * (B ⊗ₖ (1 : Matrix X X ℂ))
  rw [passageBlock_successiveCarrierPassage, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, passageBlock_sandwich]
  rfl

theorem successive_smul_right' (P : Matrix (X × D) (D × X) ℂ) (t : ℂ) (c : Matrix (Y × D) (D × Y) ℂ) :
    successiveCarrierPassage P (t • c) = t • successiveCarrierPassage P c := by
  ext ⟨⟨x, y⟩, u⟩ ⟨v, ⟨x', y'⟩⟩
  simp only [successiveCarrierPassage_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem successive_smul_left' (P : Matrix (X × D) (D × X) ℂ) (t : ℂ) (c : Matrix (Y × D) (D × Y) ℂ) :
    successiveCarrierPassage (t • c) P = t • successiveCarrierPassage c P := by
  ext ⟨⟨x, y⟩, u⟩ ⟨v, ⟨x', y'⟩⟩
  simp only [successiveCarrierPassage_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **A carried passage beside a passage** is carried by `1 ⊗ Θ`. -/
theorem successive_thetaPass_right (P : Matrix (X × D) (D × X) ℂ) (κ : ℂ) (Θ : Matrix Y W ℂ)
    (c : Matrix (W × D) (D × W) ℂ) :
    successiveCarrierPassage P (thetaPass κ Θ c) = thetaPass κ ((1 : Matrix X X ℂ) ⊗ₖ Θ) (successiveCarrierPassage P c) := by
  rw [thetaPass, thetaPass, successive_smul_right', successive_conj_right', conjTranspose_kronecker, conjTranspose_one]

theorem successive_thetaPass_left (P : Matrix (X × D) (D × X) ℂ) (κ : ℂ) (Θ : Matrix Y W ℂ)
    (c : Matrix (W × D) (D × W) ℂ) :
    successiveCarrierPassage (thetaPass κ Θ c) P = thetaPass κ (Θ ⊗ₖ (1 : Matrix X X ℂ)) (successiveCarrierPassage c P) := by
  rw [thetaPass, thetaPass, successive_smul_left', successive_conj_left', conjTranspose_kronecker, conjTranspose_one]

theorem thetaPass_thetaPass (κ κ' : ℂ) (A : Matrix Y W ℂ) (B : Matrix W X ℂ) (c : Matrix (X × D) (D × X) ℂ) :
    thetaPass κ A (thetaPass κ' B c) = thetaPass (κ * κ') (A * B) c := by
  simp only [thetaPass, Matrix.smul_mul, Matrix.mul_smul, smul_smul, conjTranspose_mul, mul_inv]
  congr 1
  rw [← kronOne_mul_kronOne, ← oneKron_mul_oneKron]
  simp only [Matrix.mul_assoc]

theorem thetaPass_conj (κ : ℂ) (Θ : Matrix Y W ℂ) (U : Matrix W X ℂ) (c : Matrix (X × D) (D × X) ℂ) :
    thetaPass κ Θ ((U ⊗ₖ (1 : Matrix D D ℂ)) * c * ((1 : Matrix D D ℂ) ⊗ₖ Uᴴ)) = thetaPass κ (Θ * U) c := by
  simp only [thetaPass, conjTranspose_mul]
  rw [← kronOne_mul_kronOne, ← oneKron_mul_oneKron]
  simp only [Matrix.mul_assoc]

/-- **The regrouping of three successive passages.** -/
theorem successive_assoc_conj (A : Matrix (X × D) (D × X) ℂ) (B : Matrix (Y × D) (D × Y) ℂ)
    (C : Matrix (W × D) (D × W) ℂ) :
    successiveCarrierPassage (successiveCarrierPassage A B) C =
      (Carrier.assocMat X Y W ⊗ₖ (1 : Matrix D D ℂ)) * successiveCarrierPassage A (successiveCarrierPassage B C) *
        ((1 : Matrix D D ℂ) ⊗ₖ (Carrier.assocMat X Y W)ᴴ) := by
  have h := commutesPass_assoc A B C
  unfold CommutesPass at h
  have hu := (assocMat_unitary (X := X) (Y := Y) (Z := W)).2
  rw [← h, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, hu, Matrix.one_kronecker_one, Matrix.mul_one]

theorem assocMat_mulVec_tensorVec (u : X → ℂ) (v : Y → ℂ) (w : W → ℂ) :
    Carrier.assocMat X Y W *ᵥ Evaluation.Frames.tensorVec u (Evaluation.Frames.tensorVec v w) =
      Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec u v) w := by
  funext ⟨⟨x, y⟩, z⟩
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (x, (y, z))]
  · simp [Carrier.assocMat, Evaluation.Frames.tensorVec, mul_assoc]
  · rintro ⟨x', y', z'⟩ _ h
    simp only [Carrier.assocMat, Matrix.of_apply]
    rw [if_neg]; · ring
    rintro ⟨e1, e2, e3⟩; exact h (by rw [e1, e2, e3])
  · simp

theorem single_pair_tensorVec (p : X) (p' : Y) :
    (Pi.single (p, p') (1 : ℂ) : X × Y → ℂ) =
      Evaluation.Frames.tensorVec (Pi.single p (1 : ℂ)) (Pi.single p' (1 : ℂ)) := by
  funext ⟨x, y⟩
  simp only [Evaluation.Frames.tensorVec, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : x = p <;> by_cases h2 : y = p' <;> simp [h1, h2]

/-- **Cancelling a coisometry on the right.** -/
theorem eq_of_mul_coiso {A B : Matrix Y W ℂ} {K : Matrix W X ℂ} (hK : K * Kᴴ = 1) (h : A * K = B * K) : A = B := by
  rw [← Matrix.mul_one A, ← Matrix.mul_one B, ← hK, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h]

/-- **The regrouping of five successive passages.** -/
theorem successive_five_assoc {X₁ X₂ X₃ X₄ X₅ : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    [Fintype X₃] [DecidableEq X₃] [Fintype X₄] [DecidableEq X₄] [Fintype X₅] [DecidableEq X₅]
    (c₁ : Matrix (X₁ × D) (D × X₁) ℂ) (c₂ : Matrix (X₂ × D) (D × X₂) ℂ) (c₃ : Matrix (X₃ × D) (D × X₃) ℂ)
    (c₄ : Matrix (X₄ × D) (D × X₄) ℂ) (c₅ : Matrix (X₅ × D) (D × X₅) ℂ) :
    successiveCarrierPassage (successiveCarrierPassage (successiveCarrierPassage
        (successiveCarrierPassage c₁ c₂) c₃) c₄) c₅ =
      (((Carrier.assocMat (X₁ × X₂) X₃ X₄ ⊗ₖ (1 : Matrix X₅ X₅ ℂ)) * Carrier.assocMat (X₁ × X₂) (X₃ × X₄) X₅) ⊗ₖ
          (1 : Matrix D D ℂ)) *
        successiveCarrierPassage (successiveCarrierPassage c₁ c₂) (successiveCarrierPassage (successiveCarrierPassage c₃ c₄) c₅) *
        ((1 : Matrix D D ℂ) ⊗ₖ ((Carrier.assocMat (X₁ × X₂) X₃ X₄ ⊗ₖ (1 : Matrix X₅ X₅ ℂ)) *
          Carrier.assocMat (X₁ × X₂) (X₃ × X₄) X₅)ᴴ) := by
  rw [successive_assoc_conj (successiveCarrierPassage c₁ c₂) c₃ c₄, successive_conj_left',
    successive_assoc_conj (successiveCarrierPassage c₁ c₂) (successiveCarrierPassage c₃ c₄) c₅,
    conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, ← kronOne_mul_kronOne, ← oneKron_mul_oneKron]
  simp only [Matrix.mul_assoc]

end Generic

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "S" => pair.rightSupport
local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "KK" => shoreKindCharts M
local notation "NN" => ListTup M k
local notation "JJ" => Fin q × Fin q
local notation "εA" => concatGen (listR k) M.AL (Y := Fin q)

local instance decEqListTupGluing : DecidableEq (ListTup M k) := inferInstance

/-- `Θ_{a b, b' S₁}`, in the coordinates of `a b b' S₁`. -/
def gluingTwo (a b b' : Bool) (S₁ : List Bool) :
    Matrix (ListTup M k × strType q (a :: b :: b' :: S₁))
      (((ListTup M k × strType q [a, b]) × (ListTup M k × (Fin q × Fin q))) × (ListTup M k × strType q (b' :: S₁))) ℂ :=
  gluing M k r [a] b b' S₁

/-- `Θ_{a c S₀ b, b' S₁}`, in the coordinates of `a c (S₀ b b' S₁)`. -/
def gluingLong (a c : Bool) (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool) :
    Matrix (ListTup M k × strType q (a :: c :: ((S₀ ++ [b]) ++ (b' :: S₁))))
      (((ListTup M k × strType q (a :: c :: (S₀ ++ [b]))) × (ListTup M k × (Fin q × Fin q))) ×
        (ListTup M k × strType q (b' :: S₁))) ℂ :=
  gluing M k r (a :: c :: S₀) b b' S₁

/-- `Θ_{c S₀ b, b' S₁}`, in the coordinates of `c (S₀ b b' S₁)`. -/
def gluingTail (c : Bool) (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool) :
    Matrix (ListTup M k × strType q (c :: ((S₀ ++ [b]) ++ (b' :: S₁))))
      (((ListTup M k × strType q (c :: (S₀ ++ [b]))) × (ListTup M k × (Fin q × Fin q))) ×
        (ListTup M k × strType q (b' :: S₁))) ℂ :=
  gluing M k r (c :: S₀) b b' S₁

section Five

variable (a : Bool) (Xs Ys : List Bool)

/-- The regrouping of the source of the five factors. -/
def fiveAssoc :
    Matrix (((((ListTup M k × strType q [a]) × (ListTup M k × JJ)) × (ListTup M k × strType q Xs)) ×
        (ListTup M k × JJ)) × (ListTup M k × strType q Ys))
      (((ListTup M k × strType q [a]) × (ListTup M k × JJ)) ×
        (((ListTup M k × strType q Xs) × (ListTup M k × JJ)) × (ListTup M k × strType q Ys))) ℂ :=
  (Carrier.assocMat ((ListTup M k × strType q [a]) × (ListTup M k × JJ)) (ListTup M k × strType q Xs)
      (ListTup M k × JJ) ⊗ₖ (1 : Matrix (ListTup M k × strType q Ys) (ListTup M k × strType q Ys) ℂ)) *
    Carrier.assocMat ((ListTup M k × strType q [a]) × (ListTup M k × JJ))
      ((ListTup M k × strType q Xs) × (ListTup M k × JJ)) (ListTup M k × strType q Ys)

theorem fiveAssoc_mulVec (u : ListTup M k × strType q [a] → ℂ) (Z Z' : ListTup M k × JJ → ℂ)
    (x : ListTup M k × strType q Xs → ℂ) (y : ListTup M k × strType q Ys → ℂ) :
    fiveAssoc M k a Xs Ys *ᵥ Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec u Z)
        (Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec x Z') y) =
      Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec
        (Evaluation.Frames.tensorVec u Z) x) Z') y := by
  rw [fiveAssoc, ← Matrix.mulVec_mulVec, assocMat_mulVec_tensorVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec,
    assocMat_mulVec_tensorVec]

/-- The decomposition of both transfer factors, `ε_A ⊗ ε_A`. -/
def fiveSplit :
    Matrix (((ListTup M k × strType q [a]) × (ListTup M k × JJ)) ×
        (((ListTup M k × strType q Xs) × (ListTup M k × JJ)) × (ListTup M k × strType q Ys)))
      (((ListTup M k × strType q [a]) × ((ListTup M k × Fin q) × (ListTup M k × Fin q))) ×
        (((ListTup M k × strType q Xs) × ((ListTup M k × Fin q) × (ListTup M k × Fin q))) ×
          (ListTup M k × strType q Ys))) ℂ :=
  ((1 : Matrix (ListTup M k × strType q [a]) (ListTup M k × strType q [a]) ℂ) ⊗ₖ εA) ⊗ₖ
    (((1 : Matrix (ListTup M k × strType q Xs) (ListTup M k × strType q Xs) ℂ) ⊗ₖ εA) ⊗ₖ
      (1 : Matrix (ListTup M k × strType q Ys) (ListTup M k × strType q Ys) ℂ))

theorem fiveSplit_coiso : fiveSplit M k a Xs Ys * (fiveSplit M k a Xs Ys)ᴴ = 1 := by
  have h := concatGen_coisometry (listR k) M.AL (Y := Fin q)
  simp only [fiveSplit, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, h,
    Matrix.one_kronecker_one]

/-- **Matrices agreeing on the decomposed factors agree.** -/
theorem eq_of_fiveSplit {T : Type} [Fintype T] [DecidableEq T]
    {A B : Matrix T (((ListTup M k × strType q [a]) × (ListTup M k × JJ)) ×
        (((ListTup M k × strType q Xs) × (ListTup M k × JJ)) × (ListTup M k × strType q Ys))) ℂ}
    (h : ∀ (u : ListTup M k × strType q [a] → ℂ) (z₁ z₂ z₁' z₂' : ListTup M k × Fin q → ℂ)
      (x : ListTup M k × strType q Xs → ℂ) (y : ListTup M k × strType q Ys → ℂ),
      A *ᵥ Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec u (εA *ᵥ Evaluation.Frames.tensorVec z₁ z₂))
          (Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec x (εA *ᵥ Evaluation.Frames.tensorVec z₁' z₂')) y) =
        B *ᵥ Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec u (εA *ᵥ Evaluation.Frames.tensorVec z₁ z₂))
          (Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec x (εA *ᵥ Evaluation.Frames.tensorVec z₁' z₂')) y)) :
    A = B := by
  refine eq_of_mul_coiso (fiveSplit_coiso M k a Xs Ys) (Matrix.ext_of_mulVec_single fun i => ?_)
  obtain ⟨⟨u, z₁, z₂⟩, ⟨⟨x, z₁', z₂'⟩, y⟩⟩ := i
  simp only [single_pair_tensorVec]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, fiveSplit, kronecker_mulVec_tensorVec',
    kronecker_mulVec_tensorVec', kronecker_mulVec_tensorVec', kronecker_mulVec_tensorVec']
  simp only [Matrix.one_mulVec]
  exact h _ _ _ _ _ _ _

end Five

/-- **Associativity of the gluing maps** for `S'' = b`, as matrices. -/
theorem gluing_assoc_matrix_one (a b b' : Bool) (S₁ : List Bool) :
    gluingTwo M k r a b b' S₁ * ((gluingCons M k r a b [] ⊗ₖ (1 : Matrix (ListTup M k × JJ) (ListTup M k × JJ) ℂ)) ⊗ₖ
        (1 : Matrix (ListTup M k × strType q (b' :: S₁)) (ListTup M k × strType q (b' :: S₁)) ℂ)) *
        fiveAssoc M k a [b] (b' :: S₁) =
      gluingCons M k r a b (b' :: S₁) *
        ((1 : Matrix ((ListTup M k × strType q [a]) × (ListTup M k × JJ)) ((ListTup M k × strType q [a]) × (ListTup M k × JJ)) ℂ) ⊗ₖ
          gluingCons M k r b b' S₁) := by
  refine eq_of_fiveSplit M k a [b] (b' :: S₁) fun u z₁ z₂ z₁' z₂' x y => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, fiveAssoc_mulVec, kronecker_mulVec_tensorVec',
    kronecker_mulVec_tensorVec', Matrix.one_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    kronecker_mulVec_tensorVec', Matrix.one_mulVec]
  exact gluing_assoc_one M k r a b b' S₁ u z₁ z₂ z₁' z₂' x y

/-- **Associativity of the gluing maps** for `S'' = c S₀ b`, as matrices. -/
theorem gluing_assoc_matrix_cons (a c : Bool) (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool) :
    gluingLong M k r a c S₀ b b' S₁ *
        ((gluingCons M k r a c (S₀ ++ [b]) ⊗ₖ (1 : Matrix (ListTup M k × JJ) (ListTup M k × JJ) ℂ)) ⊗ₖ
          (1 : Matrix (ListTup M k × strType q (b' :: S₁)) (ListTup M k × strType q (b' :: S₁)) ℂ)) *
        fiveAssoc M k a (c :: (S₀ ++ [b])) (b' :: S₁) =
      gluingCons M k r a c ((S₀ ++ [b]) ++ (b' :: S₁)) *
        ((1 : Matrix ((ListTup M k × strType q [a]) × (ListTup M k × JJ)) ((ListTup M k × strType q [a]) × (ListTup M k × JJ)) ℂ) ⊗ₖ
          gluingTail M k r c S₀ b b' S₁) := by
  refine eq_of_fiveSplit M k a (c :: (S₀ ++ [b])) (b' :: S₁) fun u z₁ z₂ z₁' z₂' x y => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, fiveAssoc_mulVec, kronecker_mulVec_tensorVec',
    kronecker_mulVec_tensorVec', Matrix.one_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    kronecker_mulVec_tensorVec', Matrix.one_mulVec]
  exact gluing_assoc_cons M k r a c b b' S₀ S₁ u z₁ z₂ z₁' z₂' x y

/-- **The passage through a string is glued from every splitting** (Lemma 15.38, (iii)). -/
theorem stringPass_glued : ∀ (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool),
    stringPass M k r ((S₀ ++ [b]) ++ (b' :: S₁)) =
      thetaPass (lamR pair ^ 2) (gluing M k r S₀ b b' S₁)
        (successiveCarrierPassage (successiveCarrierPassage (stringPass M k r (S₀ ++ [b])) (transferPass M k r))
          (stringPass M k r (b' :: S₁)))
  | [], b, b', S₁ => rfl
  | [a], b, b', S₁ => by
    show thetaPass (lamR pair ^ 2) (gluingCons M k r a b (b' :: S₁))
        (successiveCarrierPassage (successiveCarrierPassage (legPass M k r a) (transferPass M k r))
          (thetaPass (lamR pair ^ 2) (gluingCons M k r b b' S₁)
            (successiveCarrierPassage (successiveCarrierPassage (legPass M k r b) (transferPass M k r))
              (stringPass M k r (b' :: S₁))))) =
      thetaPass (lamR pair ^ 2) (gluingTwo M k r a b b' S₁)
        (successiveCarrierPassage (successiveCarrierPassage
          (thetaPass (lamR pair ^ 2) (gluingCons M k r a b [])
            (successiveCarrierPassage (successiveCarrierPassage (legPass M k r a) (transferPass M k r))
              (legPass M k r b))) (transferPass M k r)) (stringPass M k r (b' :: S₁)))
    rw [successive_thetaPass_right, thetaPass_thetaPass, successive_thetaPass_left, successive_thetaPass_left,
      thetaPass_thetaPass, successive_five_assoc, thetaPass_conj]
    congr 1
    exact (gluing_assoc_matrix_one M k r a b b' S₁).symm
  | a :: c :: S₀, b, b', S₁ => by
    have ih := stringPass_glued (c :: S₀) b b' S₁
    show thetaPass (lamR pair ^ 2) (gluingCons M k r a c ((S₀ ++ [b]) ++ (b' :: S₁)))
        (successiveCarrierPassage (successiveCarrierPassage (legPass M k r a) (transferPass M k r))
          (stringPass M k r (((c :: S₀) ++ [b]) ++ (b' :: S₁)))) =
      thetaPass (lamR pair ^ 2) (gluingLong M k r a c S₀ b b' S₁)
        (successiveCarrierPassage (successiveCarrierPassage
          (thetaPass (lamR pair ^ 2) (gluingCons M k r a c (S₀ ++ [b]))
            (successiveCarrierPassage (successiveCarrierPassage (legPass M k r a) (transferPass M k r))
              (stringPass M k r ((c :: S₀) ++ [b])))) (transferPass M k r)) (stringPass M k r (b' :: S₁)))
    rw [ih]
    show thetaPass (lamR pair ^ 2) (gluingCons M k r a c ((S₀ ++ [b]) ++ (b' :: S₁)))
        (successiveCarrierPassage (successiveCarrierPassage (legPass M k r a) (transferPass M k r))
          (thetaPass (lamR pair ^ 2) (gluingTail M k r c S₀ b b' S₁)
            (successiveCarrierPassage (successiveCarrierPassage (stringPass M k r ((c :: S₀) ++ [b]))
              (transferPass M k r)) (stringPass M k r (b' :: S₁))))) = _
    rw [successive_thetaPass_right, thetaPass_thetaPass, successive_thetaPass_left, successive_thetaPass_left,
      thetaPass_thetaPass, successive_five_assoc, thetaPass_conj]
    congr 1
    exact (gluing_assoc_matrix_cons M k r a c S₀ b b' S₁).symm

section Gluing

local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass

variable (hfin : FinitePowerRays (transportedProjection (transferAmbPass M k) (transferRangeProj M k r)))
include hfin

/-- **Every passage `c_T` is a passage on the range of `l(p) r(p)`.** -/
theorem stringPass_onRange (hk : 0 < k) : ∀ T : List Bool,
    PassageOnRange (returning (KK) (listR k) pR T) (stringPass M k r T)
  | [] => emptyPass_onRange M k r
  | b :: T => (stringPassAux_laws M k r hfin hk T b).onRange

/-- **Every passage `c_T` commutes with the two actions of `𝒩`** (7g (i)). -/
theorem stringPass_actions (hk : 0 < k) : ∀ (T : List Bool) (η : ListTup M k → ℂ) (a e : S),
    passageBlock (stringPass M k r T) a e * adjLeft (OF) (listR k) η =
        adjLeft (OF) (listR k) η * passageBlock (stringPass M k r T) a e ∧
      passageBlock (stringPass M k r T) a e * adjRight (OF) (listR k) ((KK).strCarrier T) η =
        adjRight (OF) (listR k) ((KK).strCarrier T) η * passageBlock (stringPass M k r T) a e
  | [], η, a, e => emptyPass_actions M k r η a e
  | b :: T, η, a, e => ⟨(stringPassAux_laws M k r hfin hk T b).left η a e,
      (stringPassAux_laws M k r hfin hk T b).right η a e⟩

/-- **The action of the fine classes on the last letter commutes with the passages** (7g (ii)), for every
string. -/
theorem stringPass_lastLetter (hk : 0 < k) : ∀ (S₀ : List Bool) (b : Bool),
    stringPass M k r (S₀ ++ [b]) * ((1 : Matrix S S ℂ) ⊗ₖ lastLetterAction M k S₀ b) =
      (lastLetterAction M k S₀ b ⊗ₖ (1 : Matrix S S ℂ)) *
        successiveCarrierPassage (stringPass M k r (S₀ ++ [b])) (fineSelf M)
  | [], b => legPass_last M k r b
  | a :: L, b => stringPass_last M k r hfin hk L a b

/-- **The gluing maps commute with the passages** (7g (iii)): `c_{S S'} (1 ⊗ Θ_{S,S'}) = (Θ_{S,S'} ⊗ 1) c_S c_𝒥 c_{S'}`
for every splitting into nonempty strings. -/
theorem stringPass_gluing (hk : 0 < k) : StringPassagesGluing M k r (transferPass M k r) (stringPass M k r) := by
  intro S₀ b b' S₁
  have hX := stringPass_onRange M k r hfin hk (S₀ ++ [b])
  have hY := stringPass_onRange M k r hfin hk (b' :: S₁)
  have hJ := transferPass_onRange M k r hfin
  have hJa := transferPass_actions M k r hfin
  have hJt := transferPass_letters M k r hfin
  have hE := gluingSource_commutes hX hJ hY (fun η a e => (stringPass_actions M k r hfin hk (S₀ ++ [b]) η a e).2)
    (fun η a e => (hJa η a e).1) (fun η a e => (hJa η a e).2)
    (fun η a e => (stringPass_actions M k r hfin hk (b' :: S₁) η a e).1)
    (stringPass_lastLetter M k r hfin hk S₀ b) hJt.1 hJt.2 (stringPassAux_laws M k r hfin hk S₁ b').first
  rw [stringPass_glued]
  exact (gluing_thetaData M k r S₀ b b' S₁ hk).commutes hE

end Gluing

end Corner

end SymPlGH.Paper.Section15Steps

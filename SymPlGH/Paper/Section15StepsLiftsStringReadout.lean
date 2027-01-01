module

public import SymPlGH.Paper.Section15StepsLiftsLetterStringGram

/-!
# Section 15.11, group D8: the readouts of the strings (Lemma 15.46)

The readout of a string of fine classes is built letter by letter (`stringJ`): the empty string is read out by
the normalised cap `λ₀⁻¹ ev` of the leg, and `J_{l W} = ε (J_{[l]} ⊗ J_W)(1_{H l} ⊗ F_W)`, the readout of the
first letter beside that of the rest after the splitter. The scale of a string is the product of the scales
`k λ₀` of its letters (`stringNu`).

* `juxtMat`: `ε (J₁ ⊗ J₂)(1 ⊗ F_{W₂})` for two matrices; `juxtJ_eq_juxtMat`.
* `capRow`, `stringJ`, `stringNu`.
* `stringJ_cons_cons`, `stringJ_dual`, `stringNu_dual`, `stringNu_append`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)
  (FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T))

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The readout of a juxtaposition from the readouts of its two strings**: `ε (J₁ ⊗ J₂)(1_{H W₁} ⊗ F_{W₂})`. -/
def juxtMat (L₁ L₂ : List FineLetter)
    (J₁ : Matrix (G × strType q (realPow (wordLen L₁))) ((G × strType q [false]) × (stringWire d L₁ × (G × strType q [true]))) ℂ)
    (J₂ : Matrix (G × strType q (realPow (wordLen L₂))) ((G × strType q [false]) × (stringWire d L₂ × (G × strType q [true]))) ℂ) :
    Matrix (G × strType q (realPow (wordLen (L₁ ++ L₂))))
      ((G × strType q [false]) × (stringWire d (L₁ ++ L₂) × (G × strType q [true]))) ℂ :=
  Matrix.of fun z p =>
    ∑ r₁, ∑ r₂, strConcatTo (shoreKindCharts M) sort (realPow (wordLen L₁)) (realPow (wordLen L₂))
        (realPow (wordLen (L₁ ++ L₂))) (by rw [realPow_append, wordLen, wordLen, wordLen, List.length_append]) z (r₁, r₂) *
      ∑ m₀, ∑ h₀, ∑ w₂, ∑ m', J₁ r₁ (p.1, ((stringAppendEquiv d L₁ L₂ p.2.1).1, m₀)) * J₂ r₂ (h₀, (w₂, m')) *
        hostSplitter FP L₂ (m₀, (h₀, (w₂, m'))) ((stringAppendEquiv d L₁ L₂ p.2.1).2, p.2.2)

theorem juxtJ_eq_juxtMat (J : Readout M d sort) (L₁ L₂ : List FineLetter) :
    juxtJ FP J L₁ L₂ = juxtMat M d sort pc FP L₁ L₂ (J L₁) (J L₂) := rfl

/-- **The readout of the empty string**: the normalised cap `λ₀⁻¹ ev` of the leg. -/
def capRow (lam : ℂ) :
    Matrix (G × strType q (realPow (wordLen ([] : List FineLetter))))
      ((G × strType q [false]) × (stringWire d [] × (G × strType q [true]))) ℂ :=
  Matrix.of fun z p => lam⁻¹ * legCap (shoreKindCharts M) sort pc z.1 (p.1, p.2.2)

/-- **The readouts of the strings**, letter by letter: the cap for `∅`, the readout of the letter for `[l]`, and
`J_{l W} = ε (J_{[l]} ⊗ J_W)(1 ⊗ F_W)` for a longer string. -/
def stringJ (lam : ℂ) : (L : List FineLetter) →
    Matrix (G × strType q (realPow (wordLen L))) ((G × strType q [false]) × (stringWire d L × (G × strType q [true]))) ℂ
  | [] => capRow M d sort pc lam
  | [l] => letterString M d sort pc l
  | l :: l' :: L => juxtMat M d sort pc FP [l] (l' :: L) (letterString M d sort pc l) (stringJ lam (l' :: L))

/-- **The scales of the strings**: the product of the scales `k λ₀` of the letters. -/
def stringNu (lam : ℝ) : List FineLetter → ℝ
  | [] => 1
  | l :: L => ((fineSize pair l.1 : ℕ) : ℝ) * lam * stringNu lam L

theorem stringJ_cons_cons (lam : ℂ) (l l' : FineLetter) (L : List FineLetter) :
    stringJ M d sort pc FP lam (l :: l' :: L) =
      juxtMat M d sort pc FP [l] (l' :: L) (letterString M d sort pc l) (stringJ M d sort pc FP lam (l' :: L)) :=
  rfl

/-- A dual letter has the readout of the letter. -/
theorem stringJ_dual (lam : ℂ) (b : Bool) :
    stringJ M d sort pc FP lam [(b, true)] = stringJ M d sort pc FP lam [(b, false)] := rfl

theorem stringNu_dual (lam : ℝ) (b : Bool) :
    stringNu (pair := pair) lam [(b, true)] = stringNu (pair := pair) lam [(b, false)] := rfl

theorem stringNu_append (lam : ℝ) : ∀ L₁ L₂ : List FineLetter,
    stringNu (pair := pair) lam (L₁ ++ L₂) = stringNu (pair := pair) lam L₁ * stringNu (pair := pair) lam L₂
  | [], L₂ => by simp [stringNu]
  | l :: L₁, L₂ => by
    rw [List.cons_append, stringNu, stringNu, stringNu_append lam L₁ L₂]
    ring

section Succ

variable {N' : ℕ} {sort' : Fin (N' + 1) → Bool} {pc' : CodeFamily.Tup (shoreFamily M) sort' → ℂ}
  (FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort' (shoreFineWires M d) pc' (padded T))

local notation "G'" => CodeFamily.Tup (shoreFamily M) sort'

/-- **The passage of the empty string through the host is the product over `𝒩`**: `D_{host,∅} = ε^* ε`. -/
theorem stringHostPass_nil_apply (x : (G' × strType q [true]) × (G' × strType q [false])) (u u' : stringWire d [])
    (y : (G' × strType q [true]) × (G' × strType q [false])) :
    stringHostPass FP' [] (x, u) (u', y) =
      balanceWith sort' (adjRight (shoreFamily M) sort' ((shoreKindCharts M).strCarrier [true]))
        (adjLeft (Y := strType q [false]) (shoreFamily M) sort') x y := by
  rw [← strConcat_adjoint_mul_succ (shoreKindCharts M) sort' [true] [false]]
  obtain ⟨⟩ := u
  obtain ⟨⟩ := u'
  simp only [stringHostPass, stringThrough, stringPass, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Fintype.sum_unique, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

end Succ

end SymPlGH.Paper.Section15Steps

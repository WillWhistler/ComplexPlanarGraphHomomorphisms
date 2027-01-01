module

public import SymPlGH.Paper.Section15StepsLiftsStringReadout
public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsLetterReadoutGen
public import SymPlGH.Paper.Section15StepsLiftsReadoutGen

/-!
# Section 15.11, group D8: the readouts of the strings (Lemma 15.46), over charts `K`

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
  (M : pair.ShoreMatrices C finite charts) (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)
  (jl : (b : Bool) → Matrix (strType q [true, false]) (fineWire d b) ℂ)
  (FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T))

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The readout of a letter, read on an object `Xo` with the coordinates of the fine wire**. -/
def letterReadoutAtGen {Xo : Type} [Fintype Xo] [DecidableEq Xo] (l : FineLetter) (e : Xo ≃ fineWire d l.1) :
    Matrix (G × strType q realString) ((G × strType q [false]) × (Xo × (G × strType q [true]))) ℂ :=
  (letterReadoutGen M K d sort pc jl l).submatrix id (letterIdx M d sort l e)

/-- **The readout of the string of one letter**: the readout of the letter, read through `D ⊗ ∅ = D`. -/
def letterStringGen (l : FineLetter) :
    Matrix (G × strType q (realPow (wordLen [l])))
      ((G × strType q [false]) × (stringWire d [l] × (G × strType q [true]))) ℂ :=
  letterReadoutAtGen M K d sort pc jl (Xo := stringWire d [l]) l (Equiv.prodPUnit (fineWire d l.1))

/-- **The readout of a juxtaposition from the readouts of its two strings**: `ε (J₁ ⊗ J₂)(1_{H W₁} ⊗ F_{W₂})`. -/
def juxtMatGen (L₁ L₂ : List FineLetter)
    (J₁ : Matrix (G × strType q (realPow (wordLen L₁))) ((G × strType q [false]) × (stringWire d L₁ × (G × strType q [true]))) ℂ)
    (J₂ : Matrix (G × strType q (realPow (wordLen L₂))) ((G × strType q [false]) × (stringWire d L₂ × (G × strType q [true]))) ℂ) :
    Matrix (G × strType q (realPow (wordLen (L₁ ++ L₂))))
      ((G × strType q [false]) × (stringWire d (L₁ ++ L₂) × (G × strType q [true]))) ℂ :=
  Matrix.of fun z p =>
    ∑ r₁, ∑ r₂, strConcatTo K sort (realPow (wordLen L₁)) (realPow (wordLen L₂))
        (realPow (wordLen (L₁ ++ L₂))) (by rw [realPow_append, wordLen, wordLen, wordLen, List.length_append]) z (r₁, r₂) *
      ∑ m₀, ∑ h₀, ∑ w₂, ∑ m', J₁ r₁ (p.1, ((stringAppendEquiv d L₁ L₂ p.2.1).1, m₀)) * J₂ r₂ (h₀, (w₂, m')) *
        hostSplitterGen (K := K) FP L₂ (m₀, (h₀, (w₂, m'))) ((stringAppendEquiv d L₁ L₂ p.2.1).2, p.2.2)

theorem juxtJ_eq_juxtMatGen (J : Readout M d sort) (L₁ L₂ : List FineLetter) :
    juxtJGen (K := K) FP J L₁ L₂ = juxtMatGen M K d sort pc FP L₁ L₂ (J L₁) (J L₂) := rfl

/-- **The readout of the empty string**: the normalised cap `λ₀⁻¹ ev` of the leg. -/
def capRowGen (lam : ℂ) :
    Matrix (G × strType q (realPow (wordLen ([] : List FineLetter))))
      ((G × strType q [false]) × (stringWire d [] × (G × strType q [true]))) ℂ :=
  Matrix.of fun z p => lam⁻¹ * legCap K sort pc z.1 (p.1, p.2.2)

/-- **The readouts of the strings**, letter by letter: the cap for `∅`, the readout of the letter for `[l]`, and
`J_{l W} = ε (J_{[l]} ⊗ J_W)(1 ⊗ F_W)` for a longer string. -/
def stringJGen (lam : ℂ) : (L : List FineLetter) →
    Matrix (G × strType q (realPow (wordLen L))) ((G × strType q [false]) × (stringWire d L × (G × strType q [true]))) ℂ
  | [] => capRowGen M K d sort pc lam
  | [l] => letterStringGen M K d sort pc jl l
  | l :: l' :: L => juxtMatGen M K d sort pc FP [l] (l' :: L) (letterStringGen M K d sort pc jl l) (stringJGen lam (l' :: L))

theorem stringJ_cons_consGen (lam : ℂ) (l l' : FineLetter) (L : List FineLetter) :
    stringJGen M K d sort pc jl FP lam (l :: l' :: L) =
      juxtMatGen M K d sort pc FP [l] (l' :: L) (letterStringGen M K d sort pc jl l) (stringJGen M K d sort pc jl FP lam (l' :: L)) :=
  rfl

/-- A dual letter has the readout of the letter. -/
theorem stringJ_dualGen (lam : ℂ) (b : Bool) :
    stringJGen M K d sort pc jl FP lam [(b, true)] = stringJGen M K d sort pc jl FP lam [(b, false)] := rfl

section Succ

variable {N' : ℕ} {sort' : Fin (N' + 1) → Bool} {pc' : CodeFamily.Tup (shoreFamily M) sort' → ℂ}
  (FP' : ∀ T : List Bool, FinePasses K sort' (shoreFineWires M d) pc' (padded T))

local notation "G'" => CodeFamily.Tup (shoreFamily M) sort'

/-- **The passage of the empty string through the host is the product over `𝒩`**: `D_{host,∅} = ε^* ε`. -/
theorem stringHostPass_nil_applyGen (x : (G' × strType q [true]) × (G' × strType q [false])) (u u' : stringWire d [])
    (y : (G' × strType q [true]) × (G' × strType q [false])) :
    stringHostPassGen (K := K) FP' [] (x, u) (u', y) =
      balanceWith sort' (adjRight (shoreFamily M) sort' (K.strCarrier [true]))
        (adjLeft (Y := strType q [false]) (shoreFamily M) sort') x y := by
  rw [← strConcat_adjoint_mul_succ K sort' [true] [false]]
  obtain ⟨⟩ := u
  obtain ⟨⟩ := u'
  simp only [stringHostPassGen, stringThroughGen, stringPass, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Fintype.sum_unique, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

end Succ

end SymPlGH.Paper.Section15Steps

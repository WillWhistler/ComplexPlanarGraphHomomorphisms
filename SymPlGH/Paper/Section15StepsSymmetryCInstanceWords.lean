module

public import SymPlGH.Paper.Section15StepsSymmetryCPassagesFamily
public import SymPlGH.Paper.Section15GradeZeroEmbedding

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.44(iii): the words of the calculus as strings of fine classes

A word `U` in the letters of the calculus (parts of grade zero of strings of one side) is the juxtaposition of
their strings (`wordString`), with the coordinates of the string (`wordStringEquiv`), and it is the object of grade
zero cut by the product of the parts of grade zero of its letters (`wordPartProj`). The passage of a letter through a
word (`wordCable`) is made of the passages of Lemma 15.44(ii) of the letter through the letters of the word, cut to
the parts of grade zero (`xcrossW`).

A map between two words **has a lift** (`IsF0WordMap`, the set `𝔉₀` of Lemma 15.43 between the words) if it is the
compression `P_V g P_U` of a map `g` of `𝔉₁` between their strings that carries the range of `P_U` into that of `P_V`.

The strings of lists that are equal are identified by their coordinates (`strCast`); a map of `𝔉₁` is carried
along such identifications (`FineMap.cast`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Codes MarkedRectangularOperator
  SymPlGH.Paper.Section15Steps.NumberedCalculus
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Words

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- The coordinates of two strings of equal lists identified. -/
def strCast {L K : List FineLetter} (h : L = K) : stringWire d L ≃ stringWire d K :=
  Equiv.cast (congrArg (stringWire d) h)

theorem strCast_rfl (L : List FineLetter) : strCast d (rfl : L = L) = Equiv.refl _ := rfl

theorem strCast_symm {L K : List FineLetter} (h : L = K) : (strCast d h).symm = strCast d h.symm := by
  subst h; rfl

theorem strCast_trans {L K J : List FineLetter} (h : L = K) (h' : K = J) (x : stringWire d L) :
    strCast d h' (strCast d h x) = strCast d (h.trans h') x := by
  subst h; subst h'; rfl

/-- The juxtaposition with the empty string. -/
theorem stringAppendEquiv_nil : ∀ (L : List FineLetter) (x : stringWire d (L ++ [])),
    stringAppendEquiv d L [] x = (strCast d (List.append_nil L) x, ())
  | [], x => rfl
  | l :: L, x => by
    obtain ⟨u, y⟩ := x
    have ih := stringAppendEquiv_nil L y
    show (((u, (stringAppendEquiv d L [] y).1), (stringAppendEquiv d L [] y).2) :
      (fineWire d l.1 × stringWire d L) × stringWire d []) = _
    rw [ih]
    refine Prod.ext ?_ rfl
    have : ∀ (K : List FineLetter) (hK : K = L) (z : stringWire d K),
        ((u, strCast d hK z) : fineWire d l.1 × stringWire d L) = strCast d (congrArg (l :: ·) hK) (u, z) := by
      intro K hK z; subst hK; rfl
    exact this _ (List.append_nil L) y

/-- The juxtaposition commutes with identifying the second string. -/
theorem stringAppendEquiv_cast_right (A : List FineLetter) {B B' : List FineLetter} (h : B = B')
    (x : stringWire d A) (y : stringWire d B) :
    strCast d (congrArg (A ++ ·) h) ((stringAppendEquiv d A B).symm (x, y)) =
      (stringAppendEquiv d A B').symm (x, strCast d h y) := by
  subst h; rfl

/-- The juxtaposition commutes with identifying the first string. -/
theorem stringAppendEquiv_cast_left {A A' : List FineLetter} (B : List FineLetter) (h : A = A')
    (x : stringWire d A) (y : stringWire d B) :
    strCast d (congrArg (· ++ B) h) ((stringAppendEquiv d A B).symm (x, y)) =
      (stringAppendEquiv d A' B).symm (strCast d h x, y) := by
  subst h; rfl

/-- **The string of a word**: the juxtaposition of the strings of its letters. -/
def wordString : List (Bool × List Bool) → List FineLetter
  | [] => []
  | a :: U => sideString a.1 a.2 ++ wordString U

/-- **The coordinates of a word are those of its string.** -/
def wordStringEquiv : (U : List (Bool × List Bool)) → wordOf (famX d) U ≃ stringWire d (wordString U)
  | [] => Equiv.refl Unit
  | a :: U => (Equiv.prodCongr (Equiv.refl _) (wordStringEquiv U)).trans
      (stringAppendEquiv d (sideString a.1 a.2) (wordString U)).symm

/-- **The object of grade zero of a word**: the product of the parts of grade zero of its letters. -/
def wordPartProj : (U : List (Bool × List Bool)) → Matrix (wordOf (famX d) U) (wordOf (famX d) U) ℂ
  | [] => 1
  | a :: U => famProj d a ⊗ₖ wordPartProj U

theorem wordPartProj_herm : ∀ U : List (Bool × List Bool), (wordPartProj d U)ᴴ = wordPartProj d U
  | [] => Matrix.conjTranspose_one
  | a :: U => by
    show (famProj d a ⊗ₖ wordPartProj d U)ᴴ = famProj d a ⊗ₖ wordPartProj d U
    rw [Matrix.conjTranspose_kronecker, gradeZeroProj_herm, wordPartProj_herm U]

theorem wordPartProj_idem : ∀ U : List (Bool × List Bool), wordPartProj d U * wordPartProj d U = wordPartProj d U
  | [] => Matrix.one_mul _
  | a :: U => by
    show (famProj d a ⊗ₖ wordPartProj d U) * (famProj d a ⊗ₖ wordPartProj d U) = famProj d a ⊗ₖ wordPartProj d U
    rw [← Matrix.mul_kronecker_mul, gradeZeroProj_idem, wordPartProj_idem U]

/-- The part projections of a word are its identity in the calculus, beside `e`. -/
theorem projW_famData (F : NumFactor (famX d) (famProj d)) (E : NumCut F) :
    ∀ U : List (Bool × List Bool), projW (famData F E) U = wordPartProj d U
  | [] => rfl
  | a :: U => by
    show famProj d a ⊗ₖ projW (famData F E) U = famProj d a ⊗ₖ wordPartProj d U
    rw [projW_famData F E U]

/-- The coordinates of a word of two letters. -/
def wordPairEquiv (a b : Bool × List Bool) : wordOf (famX d) [a, b] ≃ famX d a × famX d b :=
  Equiv.prodCongr (Equiv.refl (famX d a)) (Equiv.prodPUnit (famX d b))

/-- **The passage of a letter through a letter**, cut to the parts of grade zero, on the word of the two letters. -/
def xcrossW (a b : Bool × List Bool) : Matrix (wordOf (famX d) [b, a]) (wordOf (famX d) [a, b]) ℂ :=
  (xcross d (sideString a.1 a.2) (sideString b.1 b.2)).submatrix (wordPairEquiv d b a) (wordPairEquiv d a b)

theorem famCross_eq (F : NumFactor (famX d) (famProj d)) (E : NumCut F) (a b : Bool × List Bool) :
    famCross F E a b = ecut (famData F E) ⊗ₖ xcrossW d a b := rfl

/-- **The passage of a letter through a word**: the passages of the letter through the letters of the word, one
after the other, cut to the parts of grade zero. -/
def wordCable (a : Bool × List Bool) :
    (W : List (Bool × List Bool)) → Matrix (wordOf (famX d) (W ++ [a])) (wordOf (famX d) ([a] ++ W)) ℂ
  | [] => wordPartProj d [a]
  | b :: W => @HMul.hMul (Matrix (wordOf (famX d) ([b] ++ (W ++ [a]))) (wordOf (famX d) ([b] ++ ([a] ++ W))) ℂ)
      (Matrix (wordOf (famX d) ([b] ++ ([a] ++ W))) (wordOf (famX d) ([a, b] ++ W)) ℂ)
      (Matrix (wordOf (famX d) ([b] ++ (W ++ [a]))) (wordOf (famX d) ([a, b] ++ W)) ℂ) _
      ((wordPartProj d [b] ⊗ₖ wordCable a W).submatrix (wordAppend (famX d) [b] (W ++ [a]))
        (wordAppend (famX d) [b] ([a] ++ W)))
      ((xcrossW d a b ⊗ₖ wordPartProj d W).submatrix (wordAppend (famX d) [b, a] W)
        (wordAppend (famX d) [a, b] W))

/-- **A map between two words commutes with the passages of a letter**: `c_{a,V} (1_a ⊗ f) = (f ⊗ 1_a) c_{a,U}`. -/
def WordCommutesWithPassages {U V : List (Bool × List Bool)} (f : Matrix (wordOf (famX d) V) (wordOf (famX d) U) ℂ) :
    Prop :=
  ∀ a : Bool × List Bool, wordCable d a V *
      (wordPartProj d [a] ⊗ₖ f).submatrix (wordAppend (famX d) [a] V) (wordAppend (famX d) [a] U) =
    (f ⊗ₖ wordPartProj d [a]).submatrix (wordAppend (famX d) V [a]) (wordAppend (famX d) U [a]) * wordCable d a U

end Words

section Lifts

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin N → Bool) (pc : SymPlGH.Evaluation.Frames.CodeFamily.Tup (shoreFamily M) sort → ℂ)
  (FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T))

/-- **A map of `𝔉₁` carried along identifications of the strings.** -/
theorem FineMap.cast {L L' K K' : List FineLetter} (h : L = K) (h' : L' = K')
    {g : Matrix (stringWire d L') (stringWire d L) ℂ} (hg : FineMap M d sort pc FP L L' g) :
    FineMap M d sort pc FP K K' (g.submatrix (strCast d h').symm (strCast d h).symm) := by
  subst h; subst h'
  simpa [strCast_rfl] using hg

/-- **The maps between two words that have lifts** (the set `𝔉₀` of Lemma 15.43 between the words): the
compressions `P_V g P_U` of the maps `g` of `𝔉₁` between their strings with `g P_U = P_V g`. -/
def IsF0WordMap (U V : List (Bool × List Bool)) (f : Matrix (wordOf (famX d) V) (wordOf (famX d) U) ℂ) : Prop :=
  ∃ g : Matrix (stringWire d (wordString V)) (stringWire d (wordString U)) ℂ,
    FineMap M d sort pc FP (wordString U) (wordString V) g ∧
    g.submatrix (wordStringEquiv d V) (wordStringEquiv d U) * wordPartProj d U =
      wordPartProj d V * g.submatrix (wordStringEquiv d V) (wordStringEquiv d U) ∧
    f = wordPartProj d V * g.submatrix (wordStringEquiv d V) (wordStringEquiv d U) * wordPartProj d U

end Lifts

end SymPlGH.Paper.Section15Steps

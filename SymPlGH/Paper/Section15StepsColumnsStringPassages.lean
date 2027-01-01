module

public import SymPlGH.Paper.Section15StepsStringPassages
public import SymPlGH.Paper.Section15StepsColumnsEdgeCharts
public import SymPlGH.Paper.Section15StepsColumnsTransferActions

/-!
# Section 15.11, Lemma 15.38 (7g) on the other side: the statements for mirror strings

The two sides exchanged (Lemma 15.39, the paragraph on the fine classes of columns): the lists are those of the
coarse classes of rows (`listL k`), `p = γ_𝔩(e_{rsup})` the projection at the number `𝔩`, and a mirror string `T`
(`true` for `V_(R,-1)`, `false` for `V_(R,1)`) has the space `𝒩 ⊗ T`, read on the local palette through
`mirrorKindCharts M`. The fine classes of columns `D_R` have the coordinates `T` of the corner wire of the mirror
leg (`cornerPassC`, `cornerSeedR`).

* `stringSeedC T`: the seed `p ⊗ w̃' ⊗ ⋯` of the mirror string, from the seed of the mirror leg;
* `StringPassagesLawsC`, `StringPassagesSeedsC`, `StringPassagesJunctionC`, `StringPassagesHostC`,
  `StringPassagesLettersC`, `StringPassagesGluingC`: the clauses of Lemma 15.38 for the fine classes of columns;
* `stringPassages_statementC`: Lemma 15.38 on the other side, the existence of passages with these properties.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps.Corner

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (k : ℕ) (r : Fin k)

/-- The list algebra of `k` numbers of the coarse classes of rows, as a type. -/
abbrev ListTupC : Type := (outerCodeFamily _ _ M.hL M.hR).Tup (listL k)

local notation "T'" => pair.leftSupport

/-- **The place of the column side**: `p = γ_𝔩(e_{rsup})`. -/
abbrev placeC : ListTupC M k → ℂ := placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass

/-- **The seed `w̃'_T = p ⊗ w̃' ⊗ ⋯` of the mirror string returning to the place.** -/
abbrev stringSeedC (T : List Bool) : ListTupC M k × strType q T → ℂ :=
  mirrorSeedAt M (listL k) (placeC M k r) T

/-- The fine wire of columns, on one terminal of its shore. -/
abbrev fineColsWord (d : FineCodeData M.X charts.right charts.left) :=
  (shoreFineWires M d).wordR

/-- **7g (i) on the other side**: the passages `c T` of the fine classes of columns through the mirror strings
`T^p` are realisable, passages on the range of `l(p) r(p)`, and commute with the two actions of the list algebra. -/
def StringPassagesLawsC (d : FineCodeData M.X charts.right charts.left)
    (c : ∀ T : List Bool, Matrix ((ListTupC M k × strType q T) × T') (T' × (ListTupC M k × strType q T)) ℂ) :
    Prop :=
  ∀ T : List Bool,
    ((((mirrorKindCharts M).listChart (listL k)).tensor ((mirrorKindCharts M).legString T)).tensor
        (fineColsWord M d)).Realisable
      ((fineColsWord M d).tensor (((mirrorKindCharts M).listChart (listL k)).tensor
        ((mirrorKindCharts M).legString T))) (c T)ᴴ ∧
    PassageOnRange (returning (mirrorKindCharts M) (listL k) (placeC M k r) T) (c T) ∧
    ∀ (η : ListTupC M k → ℂ) (a b : T'),
      passageBlock (c T) a b * adjLeft (outerCodeFamily _ _ M.hL M.hR) (listL k) η =
          adjLeft (outerCodeFamily _ _ M.hL M.hR) (listL k) η * passageBlock (c T) a b ∧
        passageBlock (c T) a b * adjRight (outerCodeFamily _ _ M.hL M.hR) (listL k) ((mirrorKindCharts M).strCarrier T) η =
          adjRight (outerCodeFamily _ _ M.hL M.hR) (listL k) ((mirrorKindCharts M).strCarrier T) η *
            passageBlock (c T) a b

/-- **The seeds on the other side**: every seed `w̃'_T` lies in `T^p`, is not zero, and is transparent for
`c T`. -/
def StringPassagesSeedsC
    (c : ∀ T : List Bool, Matrix ((ListTupC M k × strType q T) × T') (T' × (ListTupC M k × strType q T)) ℂ) :
    Prop :=
  ∀ T : List Bool,
    returning (mirrorKindCharts M) (listL k) (placeC M k r) T *ᵥ stringSeedC M k r T = stringSeedC M k r T ∧
      stringSeedC M k r T ≠ 0 ∧ Transparent (c T) (stringSeedC M k r T)

/-- **A junction at the place on the other side**: on the part of `(S T)^p` cut by `p` at the junction, the
passage through `(S T)^p` is the passage through `S^p` followed by that through `T^p`. -/
def StringPassagesJunctionC
    (c : ∀ T : List Bool, Matrix ((ListTupC M k × strType q T) × T') (T' × (ListTupC M k × strType q T)) ℂ) :
    Prop :=
  ∀ T T₁ : List Bool,
    let J := strConcat (mirrorKindCharts M) (listL k) T T₁ *
      (returning (mirrorKindCharts M) (listL k) (placeC M k r) T ⊗ₖ
        returning (mirrorKindCharts M) (listL k) (placeC M k r) T₁)
    c (T ++ T₁) * ((1 : Matrix T' T' ℂ) ⊗ₖ J) = (J ⊗ₖ (1 : Matrix T' T' ℂ)) * successiveCarrierPassage (c T) (c T₁)

/-- The chart of the host of the mirror leg in the coordinates of the mirror string `V_(R,-1) V_(R,1)` with lists
adjoined: `L_p ⊗ G'`. -/
def hostStrChartC : Matrix (ListTupC M k × strType q [true, false]) (ListTupC M k × (T' × Fin q)) ℂ :=
  listLeft (outerCodeFamily _ _ M.hL M.hR) (listL k) (placeC M k r) ⊗ₖ (hostZChartR charts).submatrix hostStrEquiv id

/-- **The host on the other side**: for the mirror string `V_(R,-1) V_(R,1)` the passage is the passage `c_{Z'}` of
the host of the mirror leg, carried by the list algebra beside it, read through the chart of the host. -/
def StringPassagesHostC
    (c : ∀ T : List Bool, Matrix ((ListTupC M k × strType q T) × T') (T' × (ListTupC M k × strType q T)) ℂ) :
    Prop :=
  c [true, false] * ((1 : Matrix T' T' ℂ) ⊗ₖ hostStrChartC M k r) =
    (hostStrChartC M k r ⊗ₖ (1 : Matrix T' T' ℂ)) * listPass (outerCodeFamily _ _ M.hL M.hR) (listL k) (hostZPassR M)

/-- **The action of the fine classes of columns on the first letter** of a mirror string with lists adjoined. -/
def firstLetterActionC (b : Bool) (T : List Bool) :
    Matrix (ListTupC M k × strType q (b :: T)) (T' × (ListTupC M k × strType q (b :: T))) ℂ :=
  Matrix.of fun z w => (if z.1 = w.2.1 then 1 else 0) * legColAction (charts := charts) w.1 z.2.1 w.2.2.1 *
    (if z.2.2 = w.2.2.2 then 1 else 0)

/-- **The action of the fine classes of columns on the last letter** of a mirror string with lists adjoined. -/
def lastLetterActionC (T : List Bool) (b : Bool) :
    Matrix (ListTupC M k × strType q (T ++ [b])) ((ListTupC M k × strType q (T ++ [b])) × T') ℂ :=
  Matrix.of fun z w =>
    let u := strAppendEquiv T [b] z.2
    let u' := strAppendEquiv T [b] w.1.2
    (if z.1 = w.1.1 then 1 else 0) * (if u.1 = u'.1 then 1 else 0) * legColAction (charts := charts) w.2 u.2.1 u'.2.1

/-- **7g (ii) on the other side**: the actions of the fine classes of columns on the first and on the last letter
commute with the passages (the passage of `D_R` through `D_R` being the self-passage `σ'`). -/
def StringPassagesLettersC
    (c : ∀ T : List Bool, Matrix ((ListTupC M k × strType q T) × T') (T' × (ListTupC M k × strType q T)) ℂ) :
    Prop :=
  (∀ (b : Bool) (T : List Bool),
    c (b :: T) * ((1 : Matrix T' T' ℂ) ⊗ₖ firstLetterActionC M k b T) =
      (firstLetterActionC M k b T ⊗ₖ (1 : Matrix T' T' ℂ)) * successiveCarrierPassage (fineSelfR M) (c (b :: T))) ∧
  ∀ (T : List Bool) (b : Bool),
    c (T ++ [b]) * ((1 : Matrix T' T' ℂ) ⊗ₖ lastLetterActionC M k T b) =
      (lastLetterActionC M k T b ⊗ₖ (1 : Matrix T' T' ℂ)) * successiveCarrierPassage (c (T ++ [b])) (fineSelfR M)

/-- The concatenation of `𝒩 ⊗ X` and `𝒩 ⊗ Y` for a carrier `X`, lists of the left kind. -/
def listConcatC {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Pc : (outerCodeFamily _ _ M.hL M.hR).Carrier X) :
    Matrix (ListTupC M k × (X × Y)) ((ListTupC M k × X) × (ListTupC M k × Y)) ℂ :=
  Matrix.of fun z w => ∑ ζ, (outerCodeFamily _ _ M.hL M.hR).frameMul (listL k) z.1 (w.1.1, ζ) *
    ((outerCodeFamily _ _ M.hL M.hR).framePassage Pc (listL k))ᴴ (ζ, z.2.1) (w.1.2, w.2.1) *
      (if z.2.2 = w.2.2 then 1 else 0)

/-- **The gluing map on the other side** `Θ_{S,S'} : S^p ⊗_𝒩 𝒥' ⊗_𝒩 S'^p → (S S')^p`: it multiplies the last
letter of `S` by the first letter of the transfer wire `𝒥' = (A' A')^p` and the first letter of `S'` by the second,
the lists being carried to the left and multiplied; cut by `p` on its source and target. -/
def gluingC (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool) :
    Matrix (ListTupC M k × strType q ((S₀ ++ [b]) ++ (b' :: S₁)))
      (((ListTupC M k × strType q (S₀ ++ [b])) × (ListTupC M k × (Fin q × Fin q))) ×
        (ListTupC M k × strType q (b' :: S₁))) ℂ :=
  let K := mirrorKindCharts M
  returning K (listL k) (placeC M k r) ((S₀ ++ [b]) ++ (b' :: S₁)) *
    ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ thetaContract (q := q) S₀ b b' S₁) *
    listConcatC M k ((K.strCarrier (S₀ ++ [b])).tensor (M.AR.tensor M.AR)) (Y := strType q (b' :: S₁)) *
    (listConcatC M k (K.strCarrier (S₀ ++ [b])) (Y := Fin q × Fin q) ⊗ₖ
      (1 : Matrix (ListTupC M k × strType q (b' :: S₁)) _ ℂ)) *
    ((returning K (listL k) (placeC M k r) (S₀ ++ [b]) ⊗ₖ transferProjC M k r) ⊗ₖ
      returning K (listL k) (placeC M k r) (b' :: S₁))

/-- **7g (iii) on the other side**: for every splitting `T = S S'` into nonempty mirror strings, `Θ_{S,S'}` commutes
with the passages, the passage through `S^p ⊗ 𝒥' ⊗ S'^p` being made of `c S`, the passage `cJ` of the fine classes
of columns through the transfer wire and `c S'`. -/
def StringPassagesGluingC
    (cJ : Matrix ((ListTupC M k × (Fin q × Fin q)) × T') (T' × (ListTupC M k × (Fin q × Fin q))) ℂ)
    (c : ∀ T : List Bool, Matrix ((ListTupC M k × strType q T) × T') (T' × (ListTupC M k × strType q T)) ℂ) :
    Prop :=
  ∀ (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool),
    c ((S₀ ++ [b]) ++ (b' :: S₁)) * ((1 : Matrix T' T' ℂ) ⊗ₖ gluingC M k r S₀ b b' S₁) =
      (gluingC M k r S₀ b b' S₁ ⊗ₖ (1 : Matrix T' T' ℂ)) *
        successiveCarrierPassage (successiveCarrierPassage (c (S₀ ++ [b])) cJ) (c (b' :: S₁))

/-- **Lemma 15.38 (7g) on the other side, mirror strings**: the fine classes of columns pass every mirror string
returning to the place `p = γ_𝔩(e_{rsup})` by realisable passages that (i) commute with the two actions of the list
algebra, (ii) commute with the actions of the fine classes of columns on the first and the last letter, (iii) commute
with the gluing maps `Θ_{S,S'}` (with the passage `cJ` of the transfer wire `𝒥'`); and there is a junction at the
place, the seeds are transparent and not zero, and for `V_(R,-1) V_(R,1)` the passage is that of the host. -/
def stringPassages_statementC (d : FineCodeData M.X charts.right charts.left)
    (cJ : Matrix ((ListTupC M k × (Fin q × Fin q)) × T') (T' × (ListTupC M k × (Fin q × Fin q))) ℂ) : Prop :=
  ∃ c : ∀ T : List Bool, Matrix ((ListTupC M k × strType q T) × T') (T' × (ListTupC M k × strType q T)) ℂ,
    StringPassagesLawsC M k r d c ∧ StringPassagesLettersC M k c ∧ StringPassagesGluingC M k r cJ c ∧
      StringPassagesSeedsC M k r c ∧ StringPassagesJunctionC M k r c ∧ StringPassagesHostC M k r c

end SymPlGH.Paper.Section15Steps.Corner

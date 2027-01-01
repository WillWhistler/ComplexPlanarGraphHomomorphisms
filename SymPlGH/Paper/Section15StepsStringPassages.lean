module

public import SymPlGH.Paper.Section15StepsStringsCorner
public import SymPlGH.Paper.Section15StepsLiftsShores
public import SymPlGH.Paper.Section15StepsLiftsPad
public import SymPlGH.Paper.Section15StepsStringsTransfer

/-!
# Section 15.11, Lemma 15.38 (7g): the statements for strings

The lists are those of the coarse classes of columns (`listR k`), `p = γ_𝔯(e_{csup})` the projection at
the number `𝔯` (`placeOne`), and a string `T` of legs (`true` for `V = L_1`, `false` for `Vᵛ`) has the
space `𝒩 ⊗ T`, read on the local palette through `shoreKindCharts M`. The fine classes of rows `D` have
the coordinates `S` of the corner wire (Lemma 15.32, `cornerPass`, `cornerSeed`).

* `legSeed`: the seed `w̃ = U_m f̄` of the leg `V`, and `strSeed T`: the seed on every letter of `T`
  (`w̃` on `V`, `w̃̄` on `Vᵛ`); `stringSeed T`: `w̃_T = p ⊗ w̃ ⊗ ⋯`, a vector of `T^p`.
* `StringPassagesLaws c`: the passages `c T` of `D` through `T^p` are realisable passages on the range
  of `l(p) r(p)` that commute with the two actions of the list algebra (7g (i)).
* `StringPassagesSeeds c`: every seed `w̃_T` lies in `T^p`, is not zero and is transparent for `c T`.
* `StringPassagesJunction c`: the passage through `(S T)^p` is, on the part `S^p ⊗_𝒩 T^p` that is cut
  by `p` at the junction (the image of the concatenation), the passage through `S^p` followed by that
  through `T^p`.
* `StringPassagesHost c`: for `T = V Vᵛ` the passage is the passage `c_Z` of the host (Lemma 15.35),
  read through the chart of the host.
* `stringPassages_statement`: Lemma 15.38, the existence of passages with these properties.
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
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

/-- The list algebra of `k` numbers of the coarse classes of columns, as a type. -/
abbrev ListTup : Type := (outerCodeFamily _ _ M.hL M.hR).Tup (listR k)

local notation "S" => pair.rightSupport

/-- **The seed of the leg `V`**: `w̃ = U_m f̄`, the seed of the corner wire in the coordinates of `V`. -/
def legSeed : Fin q → ℂ := charts.right.maskedSource *ᵥ cornerSeed M

/-- **The seed on every letter of a string**: `w̃` on `V`, its conjugate on `Vᵛ`. -/
def strSeed : (T : List Bool) → strType q T → ℂ
  | [] => fun _ => 1
  | b :: T => fun y => (if b then legSeed M y.1 else star (legSeed M y.1)) * strSeed T y.2

/-- **The seed `w̃_T = p ⊗ w̃ ⊗ ⋯` of the string returning to the place.** -/
def stringSeed (T : List Bool) : ListTup M k × strType q T → ℂ :=
  fun z => placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass z.1 * strSeed M T z.2

/-- The fine wire of rows, on one terminal of its shore. -/
abbrev fineRowsWord (d : FineCodeData M.X charts.right charts.left) :=
  (shoreFineWires M d).wordL

/-- **7g (i)**: the passages `c T` of the fine classes of rows through the strings `T^p` are realisable,
passages on the range of `l(p) r(p)`, and commute with the two actions of the list algebra. -/
def StringPassagesLaws (d : FineCodeData M.X charts.right charts.left)
    (c : ∀ T : List Bool, Matrix ((ListTup M k × strType q T) × S) (S × (ListTup M k × strType q T)) ℂ) : Prop :=
  ∀ T : List Bool,
    ((((shoreKindCharts M).listChart (listR k)).tensor ((shoreKindCharts M).legString T)).tensor
        (fineRowsWord M d)).Realisable
      ((fineRowsWord M d).tensor (((shoreKindCharts M).listChart (listR k)).tensor
        ((shoreKindCharts M).legString T))) (c T)ᴴ ∧
    PassageOnRange (returning (shoreKindCharts M) (listR k) (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) T)
      (c T) ∧
    ∀ (η : ListTup M k → ℂ) (a b : S),
      passageBlock (c T) a b * adjLeft (outerCodeFamily _ _ M.hL M.hR) (listR k) η = adjLeft (outerCodeFamily _ _ M.hL M.hR) (listR k) η * passageBlock (c T) a b ∧
      passageBlock (c T) a b * adjRight (outerCodeFamily _ _ M.hL M.hR) (listR k) ((shoreKindCharts M).strCarrier T) η =
        adjRight (outerCodeFamily _ _ M.hL M.hR) (listR k) ((shoreKindCharts M).strCarrier T) η * passageBlock (c T) a b

/-- **The seeds** (7g): every seed `w̃_T` lies in `T^p`, is not zero, and is transparent for `c T`. -/
def StringPassagesSeeds (c : ∀ T : List Bool, Matrix ((ListTup M k × strType q T) × S) (S × (ListTup M k × strType q T)) ℂ) :
    Prop :=
  ∀ T : List Bool,
    returning (shoreKindCharts M) (listR k) (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) T *ᵥ
        stringSeed M k r T = stringSeed M k r T ∧
      stringSeed M k r T ≠ 0 ∧ Transparent (c T) (stringSeed M k r T)

/-- **A junction at the place** (7g): on the part of `(S T)^p` cut by `p` at the junction, the image of
`S^p ⊗ T^p` under the concatenation, the passage through `(S T)^p` is the passage through `S^p`
followed by that through `T^p`. -/
def StringPassagesJunction (c : ∀ T : List Bool, Matrix ((ListTup M k × strType q T) × S) (S × (ListTup M k × strType q T)) ℂ) :
    Prop :=
  ∀ T T' : List Bool,
    let p := placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass
    let J := strConcat (shoreKindCharts M) (listR k) T T' *
      (returning (shoreKindCharts M) (listR k) p T ⊗ₖ returning (shoreKindCharts M) (listR k) p T')
    c (T ++ T') * ((1 : Matrix S S ℂ) ⊗ₖ J) = (J ⊗ₖ (1 : Matrix S S ℂ)) * successiveCarrierPassage (c T) (c T')

/-- The coordinates of `End(V)`, as the string `V Vᵛ`. -/
def hostStrEquiv : strType q [true, false] ≃ Fin q × Fin q :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodPUnit _)

/-- The chart of the host in the coordinates of the string `V Vᵛ` with lists adjoined: `L_p ⊗ G_L`. -/
def hostStrChart : Matrix (ListTup M k × strType q [true, false]) (ListTup M k × (S × Fin q)) ℂ :=
  listLeft (outerCodeFamily _ _ M.hL M.hR) (listR k) (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) ⊗ₖ
    (hostZChart charts).submatrix hostStrEquiv id

/-- **The host** (7g): for the string `V Vᵛ` the passage is the passage `c_Z` of the host
(Lemma 15.35), carried by the list algebra beside it, read through the chart of the host. -/
def StringPassagesHost (c : ∀ T : List Bool, Matrix ((ListTup M k × strType q T) × S) (S × (ListTup M k × strType q T)) ℂ) :
    Prop :=
  c [true, false] * ((1 : Matrix S S ℂ) ⊗ₖ hostStrChart M k r) =
    (hostStrChart M k r ⊗ₖ (1 : Matrix S S ℂ)) * listPass (outerCodeFamily _ _ M.hL M.hR) (listR k) (hostZPass M)

/-- **The action of a fine class of rows on a leg**: the multiplication by the indicator of the class,
`P_φ`, on `V` and (the indicator being real) on `Vᵛ`. -/
def legRowAction (φ : S) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.diagonal fun x => if (charts.right.row x).2 = φ then 1 else 0

/-- **The action of the fine classes of rows on the first letter** of a string with lists adjoined,
`D ⊗ T^p → T^p`. -/
def firstLetterAction (b : Bool) (T : List Bool) :
    Matrix (ListTup M k × strType q (b :: T)) (S × (ListTup M k × strType q (b :: T))) ℂ :=
  Matrix.of fun z w => (if z.1 = w.2.1 then 1 else 0) * legRowAction (charts := charts) w.1 z.2.1 w.2.2.1 *
    (if z.2.2 = w.2.2.2 then 1 else 0)

/-- **The action of the fine classes of rows on the last letter** of a string with lists adjoined,
`T^p ⊗ D → T^p`. -/
def lastLetterAction (T : List Bool) (b : Bool) :
    Matrix (ListTup M k × strType q (T ++ [b])) ((ListTup M k × strType q (T ++ [b])) × S) ℂ :=
  Matrix.of fun z w =>
    let u := strAppendEquiv T [b] z.2
    let u' := strAppendEquiv T [b] w.1.2
    (if z.1 = w.1.1 then 1 else 0) * (if u.1 = u'.1 then 1 else 0) * legRowAction (charts := charts) w.2 u.2.1 u'.2.1

/-- **7g (ii)**: the actions of the fine classes of rows on the first and on the last letter commute
with the passages (the passage of `D` through `D` being the self-passage `σ` of Step 1). -/
def StringPassagesLetters (c : ∀ T : List Bool, Matrix ((ListTup M k × strType q T) × S) (S × (ListTup M k × strType q T)) ℂ) :
    Prop :=
  (∀ (b : Bool) (T : List Bool),
    c (b :: T) * ((1 : Matrix S S ℂ) ⊗ₖ firstLetterAction M k b T) =
      (firstLetterAction M k b T ⊗ₖ (1 : Matrix S S ℂ)) * successiveCarrierPassage (fineSelf M) (c (b :: T))) ∧
  ∀ (T : List Bool) (b : Bool),
    c (T ++ [b]) * ((1 : Matrix S S ℂ) ⊗ₖ lastLetterAction M k T b) =
      (lastLetterAction M k T b ⊗ₖ (1 : Matrix S S ℂ)) * successiveCarrierPassage (c (T ++ [b])) (fineSelf M)

/-- The concatenation of `𝒩 ⊗ X` and `𝒩 ⊗ Y` for a carrier `X` of the coarse label wires: the list of
the second factor passes `X` to the left and the lists multiply. -/
def listConcat {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Pc : (outerCodeFamily _ _ M.hL M.hR).Carrier X) :
    Matrix (ListTup M k × (X × Y)) ((ListTup M k × X) × (ListTup M k × Y)) ℂ :=
  Matrix.of fun z w => ∑ ζ, (outerCodeFamily _ _ M.hL M.hR).frameMul (listR k) z.1 (w.1.1, ζ) *
    ((outerCodeFamily _ _ M.hL M.hR).framePassage Pc (listR k))ᴴ (ζ, z.2.1) (w.1.2, w.2.1) *
      (if z.2.2 = w.2.2 then 1 else 0)

/-- The multiplication of the last letter of `S` by the first letter `a₁` of the transfer wire, and of
the first letter of `S'` by its second letter `a₂`, the letters of `S` and `S'` then side by side. -/
def thetaContract (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool) :
    Matrix (strType q ((S₀ ++ [b]) ++ (b' :: S₁)))
      ((strType q (S₀ ++ [b]) × (Fin q × Fin q)) × strType q (b' :: S₁)) ℂ :=
  Matrix.of fun y x =>
    let u := strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y
    (if u.1 = x.1.1 then 1 else 0) * (if u.2 = x.2 then 1 else 0) *
      (if (strAppendEquiv S₀ [b] u.1).2.1 = x.1.2.1 then 1 else 0) * (if x.1.2.2 = u.2.1 then 1 else 0)

/-- **The gluing map** `Θ_{S,S'} : S^p ⊗_𝒩 𝒥 ⊗_𝒩 S'^p → (S S')^p` (7f): it multiplies the last letter of
`S` by the first letter of the transfer wire `𝒥 = (A A)^p` and the first letter of `S'` by the second,
the lists being carried to the left and multiplied; cut by `p` on its source and target. -/
def gluing (r : Fin k) (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool) :
    Matrix (ListTup M k × strType q ((S₀ ++ [b]) ++ (b' :: S₁)))
      (((ListTup M k × strType q (S₀ ++ [b])) × (ListTup M k × (Fin q × Fin q))) ×
        (ListTup M k × strType q (b' :: S₁))) ℂ :=
  let K := shoreKindCharts M
  let p := placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass
  returning K (listR k) p ((S₀ ++ [b]) ++ (b' :: S₁)) *
    ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ thetaContract (q := q) S₀ b b' S₁) *
    listConcat M k ((K.strCarrier (S₀ ++ [b])).tensor (M.AL.tensor M.AL)) (Y := strType q (b' :: S₁)) *
    (listConcat M k (K.strCarrier (S₀ ++ [b])) (Y := Fin q × Fin q) ⊗ₖ
      (1 : Matrix (ListTup M k × strType q (b' :: S₁)) _ ℂ)) *
    ((returning K (listR k) p (S₀ ++ [b]) ⊗ₖ transferProj M k r) ⊗ₖ returning K (listR k) p (b' :: S₁))

/-- **7g (iii)**: for every splitting `T = S S'` into nonempty strings, `Θ_{S,S'}` commutes with the
passages, the passage through `S^p ⊗ 𝒥 ⊗ S'^p` being made of `c S`, the passage `cJ` of the fine
classes through the transfer wire (Lemma 15.36) and `c S'`. -/
def StringPassagesGluing (cJ : Matrix ((ListTup M k × (Fin q × Fin q)) × S) (S × (ListTup M k × (Fin q × Fin q))) ℂ)
    (c : ∀ T : List Bool, Matrix ((ListTup M k × strType q T) × S) (S × (ListTup M k × strType q T)) ℂ) :
    Prop :=
  ∀ (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool),
    c ((S₀ ++ [b]) ++ (b' :: S₁)) * ((1 : Matrix S S ℂ) ⊗ₖ gluing M k r S₀ b b' S₁) =
      (gluing M k r S₀ b b' S₁ ⊗ₖ (1 : Matrix S S ℂ)) *
        successiveCarrierPassage (successiveCarrierPassage (c (S₀ ++ [b])) cJ) (c (b' :: S₁))

/-- **Lemma 15.38 (7g), strings**: the fine classes of rows pass every string returning to the place
`p = γ_𝔯(e_{csup})` by realisable passages that (i) commute with the two actions of the list algebra,
(ii) commute with the actions of the fine classes on the first and the last letter, (iii) commute with
the gluing maps `Θ_{S,S'}` (with the passage `cJ` of the transfer wire, Lemma 15.36); and there is a
junction at the place, the seeds are transparent and not zero, and for `V Vᵛ` the passage is that of
the host. -/
def stringPassages_statement (d : FineCodeData M.X charts.right charts.left)
    (cJ : Matrix ((ListTup M k × (Fin q × Fin q)) × S) (S × (ListTup M k × (Fin q × Fin q))) ℂ) : Prop :=
  ∃ c : ∀ T : List Bool, Matrix ((ListTup M k × strType q T) × S) (S × (ListTup M k × strType q T)) ℂ,
    StringPassagesLaws M k r d c ∧ StringPassagesLetters M k c ∧ StringPassagesGluing M k r cJ c ∧
      StringPassagesSeeds M k r c ∧ StringPassagesJunction M k r c ∧ StringPassagesHost M k r c

/-! ### Both sides (Lemma 15.39) -/

/-- **The seed `w̃_T = p_c ⊗ w̃ ⊗ ⋯`** at a place `p_c` of the lists of both coarse label wires. -/
def stringSeedAt {N : ℕ} (sort : Fin N → Bool) (pc : (outerCodeFamily _ _ M.hL M.hR).Tup sort → ℂ)
    (T : List Bool) : (outerCodeFamily _ _ M.hL M.hR).Tup sort × strType q T → ℂ :=
  fun z => pc z.1 * strSeed M T z.2

/-- The chart of the host at the place `p_c`, in the coordinates of the string `V Vᵛ` with lists
adjoined: `L_{p_c} ⊗ G_L`. -/
def hostStrChartAt {N : ℕ} (sort : Fin N → Bool) (pc : (outerCodeFamily _ _ M.hL M.hR).Tup sort → ℂ) :
    Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup sort × strType q [true, false])
      ((outerCodeFamily _ _ M.hL M.hR).Tup sort × (S × Fin q)) ℂ :=
  listLeft (outerCodeFamily _ _ M.hL M.hR) sort pc ⊗ₖ (hostZChart charts).submatrix hostStrEquiv id

/-- The passage of the fine classes of rows of a wire that the fine classes pass, in the coordinates `S`. -/
def finePassRows (d : FineCodeData M.X charts.right charts.left) {N : ℕ} (sort : Fin N → Bool)
    (pc : (outerCodeFamily _ _ M.hL M.hR).Tup sort → ℂ) {T : List Bool}
    (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) :
    Matrix (((outerCodeFamily _ _ M.hL M.hR).Tup sort × strType q T) × S)
      (S × ((outerCodeFamily _ _ M.hL M.hR).Tup sort × strType q T)) ℂ :=
  W.cL

/-- **The passage of the fine classes of rows through the lists of both kinds and then through a wire**:
the lists are passed by the inverse of the passage of the lists through the fine classes (the exchange at
the numbers of the coarse classes of columns), then the wire by `c`. -/
def mixedListPass {N : ℕ} (sort : Fin N → Bool) {X : Type} [Fintype X] [DecidableEq X]
    (c : Matrix (X × S) (S × X) ℂ) :
    Matrix (((outerCodeFamily _ _ M.hL M.hR).Tup sort × X) × S)
      (S × ((outerCodeFamily _ _ M.hL M.hR).Tup sort × X)) ℂ :=
  successiveCarrierPassage ((outerCodeFamily _ _ M.hL M.hR).framePassage M.DL sort)ᴴ c

/-- **The chart of the host cut by the place on both sides**: `J = l(p_c) r(p_c) (L_{p_c} ⊗ G_L)`. -/
def hostCutChartAt {N : ℕ} (sort : Fin N → Bool) (pc : (outerCodeFamily _ _ M.hL M.hR).Tup sort → ℂ) :
    Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup sort × strType q [true, false])
      ((outerCodeFamily _ _ M.hL M.hR).Tup sort × (S × Fin q)) ℂ :=
  returning (shoreKindCharts M) sort pc [true, false] * hostStrChartAt M sort pc

/-- **The seeds and the host, both sides** (Lemma 15.39): the passages of the fine classes through the
strings `T^c` returning to the place have the seed `w̃_T = p_c ⊗ w̃ ⊗ ⋯`, the fine classes pass the lists by
the inverse of the passages of the lists through them, and for `V Vᵛ` the chart of the
host cut by the place maps onto the string returning to the place, the passage of the fine classes of
rows through it is the passage `c_Z` of the host, the lists of both kinds being passed by the inverse of
their passage through the fine classes, and the unit `u_E` of the host is transparent (7d). -/
def FinePassesSeedHost (d : FineCodeData M.X charts.right charts.left) {N : ℕ} (sort : Fin N → Bool)
    (pc : (outerCodeFamily _ _ M.hL M.hR).Tup sort → ℂ)
    (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) : Prop :=
  (∀ T : List Bool, ((FPc T).seed : (outerCodeFamily _ _ M.hL M.hR).Tup sort × strType q T → ℂ) =
      stringSeedAt M sort pc T) ∧
    (∀ T : List Bool, (FPc T).ρL = ((outerCodeFamily _ _ M.hL M.hR).framePassage M.DL sort)ᴴ ∧
      (FPc T).ρR = ((outerCodeFamily _ _ M.hL M.hR).framePassage M.DR sort)ᴴ) ∧
    hostCutChartAt M sort pc * (hostCutChartAt M sort pc)ᴴ = returning (shoreKindCharts M) sort pc [true, false] ∧
    finePassRows M d sort pc (FPc [true, false]) * ((1 : Matrix S S ℂ) ⊗ₖ hostCutChartAt M sort pc) =
      (hostCutChartAt M sort pc ⊗ₖ (1 : Matrix S S ℂ)) * mixedListPass M sort (hostZPass M) ∧
    -- (7d) the unit `u_E` of the host, the cup of `V Vᵛ` cut by the place, is transparent
    Transparent (FPc [true, false]).cL (returning (shoreKindCharts M) sort pc [true, false] *ᵥ
      fun a => if (paddedEquiv [] a.2).1 = (paddedEquiv [] a.2).2.2 then 1 else 0) ∧
    Transparent (FPc [true, false]).cR (returning (shoreKindCharts M) sort pc [true, false] *ᵥ
      fun a => if (paddedEquiv [] a.2).1 = (paddedEquiv [] a.2).2.2 then 1 else 0)

/-- **Lemma 15.39 (7h), with its seeds and host**: with the lists of both coarse label wires adjoined,
at every place `c = (𝔩, 𝔯)` every string returning to the place is a wire that the fine classes pass,
with the seed `w̃_T` and, for `V Vᵛ`, the passage of the host. -/
def bothSidesSeedHost_statement (d : FineCodeData M.X charts.right charts.left) {N : ℕ}
    (sort : Fin N → Bool) : Prop :=
  ∀ (lnum rnum : Fin N) (_ : sort lnum = false) (_ : sort rnum = true)
    (a : (outerCodeFamily _ _ M.hL M.hR).X (sort lnum)) (b : (outerCodeFamily _ _ M.hL M.hR).X (sort rnum)),
    HEq a charts.left.referenceClass → HEq b charts.right.referenceClass →
      ∃ FPc : ∀ T : List Bool,
          FinePasses (shoreKindCharts M) sort (shoreFineWires M d) (place _ sort lnum rnum a b) T,
        FinePassesSeedHost M d sort (place _ sort lnum rnum a b) FPc

end SymPlGH.Paper.Section15Steps.Corner

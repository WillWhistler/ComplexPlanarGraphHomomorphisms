module

public import SymPlGH.Paper.Section15StepsLiftsPassing
public import SymPlGH.Paper.Section15StepsLiftsCap
public import SymPlGH.Paper.Section15StepsStringPassages

/-!
# Section 15.11, group D8: the realisations read out of strings (Lemmas 15.46 to 15.49)

A lift `Y` of an object `X` at the place `c` is encoded in `H ⊗ X ⊗ M` by the cap of the leg,
`A_Y = (1_H ⊗ φ^*)(Ω ⊗ 1)` with `Ω = ev^*(𝟙)` (`liftEncoding`). A string `W` of fine classes has a readout
`J_W : H ⊗ W ⊗ M → 𝒩 ⊗ (Vᵛ V Vᵛ V)^N`; the realisation of the lift of `W` is `ρ_W = J_W A_W`, and that of the
lift of a range `X` of a projection on `W` is `ρ_X = J_W (1 ⊗ ι ⊗ 1) A_X` (`realOf`), which is `ρ_W ι^♮` by
the padding of the lift of the inclusion.

* `capVec`, `liftEncoding`: `Ω` and `A_Y`.
* `Readout`, `realOfString`, `realOf`: a family of readouts of the strings, and the realisations it gives.
* `stringHostPass`, `hostSplitter`: the passage `D_{host,W}` of a string through the host, and the splitter
  `F_W = (D_{host,W} ⊗ 1_M)(1_{W M} ⊗ Ω) : W M → M H W M`.
* `realPow_append`: `(Vᵛ V Vᵛ V)^a (Vᵛ V Vᵛ V)^b = (Vᵛ V Vᵛ V)^(a + b)`.
* `StringReadout J ν`: the readouts give realisations of the lifts of strings that carry the lifted unit
  to a positive multiple of the product of the realised units, and the readout of a juxtaposition is the
  product of the readouts after the splitter on the encodings of the lifts,
  `J_{W W'} = ε (J_W ⊗ J_{W'}) (1 ⊗ F_{W'})`, `ν_{W W'} = ν_W ν_{W'}`.
* Lemma 15.46 for strings, `realisation_string_statement`, is in `Section15StepsLiftsStringRealisations`, at the
  charts of the charged supports.
* `realisation_range_statement` (Lemma 15.46, ranges): `ρ_X = ρ_W ι^♮` is a realisation of the lift of the
  range carrying its lifted unit to `a E U`, and to `a U` when the range contains `𝟙`.
* `liftCross_inverse_statement` (Lemma 15.48): `c_{Y,X} c_{X,Y} = 1` for the realisations read out of strings.
* `liftCross_natural_right_statement` (Lemma 15.49, second argument).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **The powers of the realised string add**: `(Vᵛ V Vᵛ V)^a (Vᵛ V Vᵛ V)^b = (Vᵛ V Vᵛ V)^(a + b)`. -/
theorem realPow_append : ∀ a b : ℕ, realPow a ++ realPow b = realPow (a + b)
  | 0, b => by simp [realPow]
  | a + 1, b => by
    rw [Nat.succ_add]
    simp only [realPow, List.append_assoc, realPow_append a b]

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The vector `Ω = ev^*(𝟙)`** of `H ⊗ M`, the adjoint of the cap of the leg at the unit. -/
def capVec : (G × strType q [false]) × (G × strType q [true]) → ℂ :=
  (legCap (shoreKindCharts M) sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort

/-- **A readout of every string of fine classes**: `J_W : H ⊗ W ⊗ M → 𝒩 ⊗ (Vᵛ V Vᵛ V)^N`, `N` the number of
letters of `W`. -/
abbrev Readout :=
  ∀ L : List FineLetter, Matrix (G × strType q (realPow (wordLen L)))
    ((G × strType q [false]) × (stringWire d L × (G × strType q [true]))) ℂ

variable {M d sort pc} {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

/-- **The encoding of a lift in `H ⊗ X ⊗ M`**: `A_Y = (1_H ⊗ φ^*)(Ω ⊗ 1_{X^♮})`. -/
def liftEncoding {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) :
    Matrix ((G × strType q [false]) × (Xo × (G × strType q [true]))) Y.Λ.L ℂ :=
  Matrix.of fun a x => ∑ m : G × strType q [true], capVec M sort pc (a.1, m) * (Y.Λ.φ)ᴴ (a.2.1, a.2.2) (m, x)

/-- **The realisation of the lift of a string read out by `J`**: `ρ_W = J_W A_W`. -/
def realOfString (J : Readout M d sort) {L : List FineLetter} (Yw : LiftedString (FP := FP) L) :
    Matrix (G × strType q (realPow (wordLen L))) Yw.Λ.L ℂ :=
  J L * liftEncoding Yw

/-- **The realisation of the lift of an object read out by `J`**: `ρ_X = J_W (1 ⊗ ι ⊗ 1) A_X`, `W` the string
of `X` and `ι` its inclusion. -/
def realOf (J : Readout M d sort) {X : GradeZeroRange M d sort pc FP} (Y : Lifted X) :
    Matrix (G × strType q (realPow (wordLen X.word))) Y.Λ.L ℂ :=
  J X.word * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
    (X.incl ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ))) * liftEncoding Y

variable (FP) in
/-- **The passage of a string of fine classes through the host**, `D_{host,W} : W ⊗ M H → M H ⊗ W`, read on
`M ⊗ H` through the concatenation `V Vᵛ`. -/
def stringHostPass (L : List FineLetter) :
    Matrix (((G × strType q [true]) × (G × strType q [false])) × stringWire d L)
      (stringWire d L × ((G × strType q [true]) × (G × strType q [false]))) ℂ :=
  ((strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl)ᴴ ⊗ₖ
      (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *
    stringThrough M d sort pc FP [] L *
    ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl)

variable (FP) in
/-- **The splitter** `F_W = (D_{host,W} ⊗ 1_M)(1_{W M} ⊗ Ω) : W M → M H W M`: a new pair `H M` is inserted after
`W M` by `Ω`, and `W` passes the first `M` and the new `H`. -/
def hostSplitter (L : List FineLetter) :
    Matrix ((G × strType q [true]) × ((G × strType q [false]) × (stringWire d L × (G × strType q [true]))))
      (stringWire d L × (G × strType q [true])) ℂ :=
  Matrix.of fun o i => ∑ h : G × strType q [false], capVec M sort pc (h, o.2.2.2) *
    stringHostPass FP L ((o.1, o.2.1), o.2.2.1) (i.1, (i.2, h))

variable (FP) in
/-- **The product of two readouts after the splitter**, `ε (J_W ⊗ J_{W'}) (1_{H W} ⊗ F_{W'})`, a readout of
the juxtaposition `W W'`. -/
def juxtJ (J : Readout M d sort) (L₁ L₂ : List FineLetter) :
    Matrix (G × strType q (realPow (wordLen (L₁ ++ L₂))))
      ((G × strType q [false]) × (stringWire d (L₁ ++ L₂) × (G × strType q [true]))) ℂ :=
  Matrix.of fun z p =>
    ∑ r₁, ∑ r₂, strConcatTo (shoreKindCharts M) sort (realPow (wordLen L₁)) (realPow (wordLen L₂))
        (realPow (wordLen (L₁ ++ L₂))) (by rw [realPow_append, wordLen, wordLen, wordLen, List.length_append]) z (r₁, r₂) *
      ∑ m₀, ∑ h₀, ∑ w₂, ∑ m', J L₁ r₁ (p.1, ((stringAppendEquiv d L₁ L₂ p.2.1).1, m₀)) * J L₂ r₂ (h₀, (w₂, m')) *
        hostSplitter FP L₂ (m₀, (h₀, (w₂, m'))) ((stringAppendEquiv d L₁ L₂ p.2.1).2, p.2.2)

variable (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T)

/-- **A family of readouts of the strings** (Lemma 15.46), for the passages `FPc` of the fine classes through the
strings returning to the place, read on the padded strings: for every string `W` and every lift of `W` at the
place, `ρ_W = J_W A_W` is a realisation, with `ρ_W^* ρ_W = ν_W`, that carries the lift of the vector `𝟙` on
every letter to a positive multiple of the product of the realised units; and the readout of a juxtaposition
is the product of the readouts after the splitter, `J_{W W'} = ε (J_W ⊗ J_{W'}) (1_{H W} ⊗ F_{W'})` on the
encoding `A` of every lift of `W W'`, with `ν_{W W'} = ν_W ν_{W'}`; a dual letter has the readout of the letter (it is turned into a letter by the cups
of the fine classes first). -/
def StringReadout (J : Readout M d sort) (ν : List FineLetter → ℝ) : Prop :=
  ((∀ (L : List FineLetter) (Yw : LiftedString (FP := fun T => FPc (padded T)) L),
    IsRealisation Yw (wordLen L) (realOfString J Yw) (ν L) ∧
    ∀ u, IsLiftedVector Yw (fun _ => 1) u →
      ∃ c : ℝ, 0 < c ∧ realOfString J Yw * u = (c : ℂ) • realUnitPow M sort pc (wordLen L)) ∧
  ∀ L₁ L₂ : List FineLetter, ν (L₁ ++ L₂) = ν L₁ * ν L₂ ∧
    ∀ Y₁₂ : LiftedString (FP := fun T => FPc (padded T)) (L₁ ++ L₂),
      J (L₁ ++ L₂) * liftEncoding Y₁₂ = juxtJ (fun T => FPc (padded T)) J L₁ L₂ * liftEncoding Y₁₂) ∧
  ∀ b : Bool, J [(b, true)] = J [(b, false)] ∧ ν [(b, true)] = ν [(b, false)]

/-- **Lemma 15.46, for an object that is the range of a projection on a string**: for readouts `J` of the
strings, the realisation `ρ_X = J_W (1 ⊗ ι ⊗ 1) A_X` is `ρ_W ι^♮`; it is a realisation of the lift of `X`,
with `ν_X = ν_W`, that carries the lift of the vector `𝟙`, cut to the range, to a positive multiple of the
product `U` of the realised units cut by its range projection, and to a positive multiple of `U` itself
when the range contains `𝟙`. -/
def realisation_range_statement {X : GradeZeroRange M d sort pc (fun T => FPc (padded T))} (Y : Lifted X)
    (Yw : LiftedString (FP := fun T => FPc (padded T)) X.word) (il : Matrix Yw.Λ.L Y.Λ.L ℂ) (J : Readout M d sort)
    (ν : List FineLetter → ℝ) : Prop :=
  IsPlace M sort pc → StringReadout FPc J ν → IsLiftOf Y Yw X.incl il →
    realOf J Y = realOfString J Yw * il ∧
    IsUnitRealisation Y (X.inclᴴ *ᵥ fun _ => 1) (wordLen X.word) (realOf J Y) (ν X.word) ∧
    ((X.incl * X.inclᴴ) *ᵥ (fun _ => 1) = (fun _ => 1) →
      ∀ u, IsLiftedVector Y (X.inclᴴ *ᵥ fun _ => 1) u →
        ∃ c : ℝ, 0 < c ∧ realOf J Y * u = (c : ℂ) • realUnitPow M sort pc (wordLen X.word))

/-- **Lemma 15.48 ((10d) The two passages are inverse to each other).** For any two objects `X`, `Y` of
grade zero, lifted at any two places `c` and `c'` (`IsPlace`), with the realisations read out of their strings by
families of readouts at the two places, `c_{Y,X} c_{X,Y} = 1` on `X^♮ ⊗_𝒩 Y^♮` (15.liftsymm). -/
def liftCross_inverse_statement {pc' : G → ℂ}
    (FPc' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' T)
    {X : GradeZeroRange M d sort pc (fun T => FPc (padded T))} {X' : GradeZeroRange M d sort pc' (fun T => FPc' (padded T))} (Y₁ : Lifted X) (Y₂ : Lifted X')
    (J J' : Readout M d sort) (ν ν' : List FineLetter → ℝ) : Prop :=
  IsPlace M sort pc → IsPlace M sort pc' → StringReadout FPc J ν → StringReadout FPc' J' ν' →
    liftCross Y₂ Y₁ (wordLen X.word) (realOf J Y₁) (ν X.word) *
        liftCross Y₁ Y₂ (wordLen X'.word) (realOf J' Y₂) (ν' X'.word) =
      balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l

/-- **Lemma 15.49 ((10e)), naturality in the second argument**: for a map `f : X → X₁` of `𝔉₀`,
`c_{Y,X₁} (1 ⊗ f^♮) = (f^♮ ⊗ 1) c_{Y,X}`, the realisations of `X` and `X₁` read out of their strings. -/
def liftCross_natural_right_statement {pc' : G → ℂ}
    (FPc' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' T)
    {X X₁ : GradeZeroRange M d sort pc (fun T => FPc (padded T))}
    {X' : GradeZeroRange M d sort pc' (fun T => FPc' (padded T))}
    (Y : Lifted X) (Y₁ : Lifted X₁) (Y₂ : Lifted X') (J : Readout M d sort) (ν : List FineLetter → ℝ) : Prop :=
  IsPlace M sort pc → IsPlace M sort pc' → StringReadout FPc J ν →
  ∀ f fl, F0Map X X₁ f → IsLiftOf Y Y₁ f fl →
    liftCross Y₂ Y₁ (wordLen X₁.word) (realOf J Y₁) (ν X₁.word) * ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ fl) =
      (fl ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) * liftCross Y₂ Y (wordLen X.word) (realOf J Y) (ν X.word)

end SymPlGH.Paper.Section15Steps

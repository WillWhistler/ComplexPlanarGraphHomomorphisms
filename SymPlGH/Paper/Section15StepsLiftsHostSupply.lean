module

public import SymPlGH.Paper.Section15StepsLiftsHostLaws
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyStrings

/-!
# Section 15.11, Lemma 15.43(i): an object of grade zero passes the host and its actions

At a place `p_c`, with the host `E = (V Vᵛ)^c` and the padded strings `T⁺ = (V T Vᵛ)^c`:

* `capJunction S S'`: the cap of the leg on the two letters `Vᵛ V` in the middle of `S Vᵛ V S'`;
* `hostLeft T`, `hostRight T`: the two actions `λ_T = ε_{V, T Vᵛ} : E ⊗ T⁺ → T⁺` and
  `ρ_T = ε_{V T, Vᵛ} : T⁺ ⊗ E → T⁺` of the host on the padded string, on the inputs cut to the place;
* `FineHost FP`: the passages `FP` of the fine classes pass the product of the host and its two actions,
  letter by letter (Lemma 15.43(i) for the fine classes, from Lemma 15.42);
* for an object `X` of grade zero, whose passages commute with its projection
  (`GradeZeroRange.KeepsAll`): `pass_unitary`, the passage through every padded string is unitary on
  the string; `pass_hostProduct`, `pass_hostLeft`, `pass_hostRight`, the object passes the product of
  the host and its two actions on every padded string.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

variable (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-! ### The actions of the host on a padded string -/

/-- The coordinates of a string beginning with `Vᵛ V`. -/
def capLetters (S' : List Bool) : strType q (false :: true :: S') ≃ Fin q × (Fin q × strType q S') :=
  Equiv.refl _

/-- **The cap of the leg on the two letters `Vᵛ V` in the middle** of `S Vᵛ V S'`, onto `S S' = U`. -/
def capJunction (S S' U : List Bool) (h : S ++ S' = U) :
    Matrix (G × strType q U) (G × strType q (S ++ (false :: true :: S'))) ℂ :=
  Matrix.of fun a b =>
    let z := strAppendEquiv S S' (Equiv.cast (congrArg (strType q) h.symm) a.2)
    let y := strAppendEquiv S (false :: true :: S') b.2
    if a.1 = b.1 ∧ z.1 = y.1 ∧ (capLetters S' y.2).1 = (capLetters S' y.2).2.1 ∧ z.2 = (capLetters S' y.2).2.2
    then 1 else 0

theorem padded_append_padded (T : List Bool) : padded T ++ padded [] = (true :: T) ++ (false :: true :: [false]) := by
  simp [padded]

/-- **The left action of the host on the padded string** `λ_T = ε_{V, T Vᵛ} : E ⊗ T⁺ → T⁺`: the two
strings concatenated, the cap of the leg on the two letters in the middle, cut to the place on the
inputs and on the output. -/
def hostLeft (T : List Bool) :
    Matrix (G × strType q (padded T)) ((G × strType q (padded [])) × (G × strType q (padded T))) ℂ :=
  returning (shoreKindCharts M) sort pc (padded T) * capJunction M sort [true] (T ++ [false]) (padded T) rfl *
    strConcatTo (shoreKindCharts M) sort (padded []) (padded T) ([true] ++ (false :: true :: (T ++ [false]))) rfl *
    (returning (shoreKindCharts M) sort pc (padded []) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T))

/-- **The right action of the host on the padded string** `ρ_T = ε_{V T, Vᵛ} : T⁺ ⊗ E → T⁺`. -/
def hostRight (T : List Bool) :
    Matrix (G × strType q (padded T)) ((G × strType q (padded T)) × (G × strType q (padded []))) ℂ :=
  returning (shoreKindCharts M) sort pc (padded T) * capJunction M sort (true :: T) [false] (padded T) (by simp [padded]) *
    strConcatTo (shoreKindCharts M) sort (padded T) (padded []) ((true :: T) ++ (false :: true :: [false]))
      (padded_append_padded T) *
    (returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ returning (shoreKindCharts M) sort pc (padded []))

variable (FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T))

/-- **The fine classes pass the host** (Lemma 15.43(i) for the fine classes): the passages of the fine
classes of both sides through the host pass its product, and with those through every padded string
they pass the two actions of the host on it. -/
structure FineHost : Prop where
  product : ∀ b : Bool, HostProduct M sort pc (paddedFinePass M d sort pc FP [] b)
  left : ∀ (b : Bool) (T : List Bool), PassesHostMap (paddedFinePass M d sort pc FP [] b)
    (paddedFinePass M d sort pc FP T b) (paddedFinePass M d sort pc FP T b) (hostLeft M sort pc T)
  right : ∀ (b : Bool) (T : List Bool), PassesHostMap (paddedFinePass M d sort pc FP T b)
    (paddedFinePass M d sort pc FP [] b) (paddedFinePass M d sort pc FP T b) (hostRight M sort pc T)

/-! ### The passages of the fine classes on the padded strings -/

variable {M d sort pc FP}

theorem paddedFinePass_onRange (T : List Bool) (b : Bool) :
    PassageOnRange (returning (shoreKindCharts M) sort pc (padded T)) (paddedFinePass M d sort pc FP T b) := by
  cases b
  · exact (FP T).onRangeL
  · exact (FP T).onRangeR

theorem returning_proj_of_finePasses {d : FineCodeData M.X charts.right charts.left}
    (W : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)) (T : List Bool) :
    (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T) ∧
      returning (shoreKindCharts M) sort pc (padded T) * returning (shoreKindCharts M) sort pc (padded T) =
        returning (shoreKindCharts M) sort pc (padded T) := by
  haveI : Nonempty (fineWire d false) := FineCodeData.nonempty d false
  exact (paddedFinePass_onRange (FP := W) T false).proj

theorem paddedFinePass_herm (T : List Bool) (b : Bool) (a a' : fineWire d b) :
    (passageBlock (paddedFinePass M d sort pc FP T b) a a')ᴴ = passageBlock (paddedFinePass M d sort pc FP T b) a a' :=
  (paddedFinePass_onRange T b).hostSupply_herm a a'

/-! ### The passages of an object of grade zero -/

/-- The passages of the string of an object of grade zero through every padded string, cut to the string,
commute with the projection onto the object, `(1 ⊗ ι ιᴴ) c (1 ⊗ T⁺) = c (1 ⊗ T⁺) (ι ιᴴ ⊗ 1)`. -/
def GradeZeroRange.KeepsAll (X : GradeZeroRange M d sort pc FP) : Prop :=
  ∀ T : List Bool, ((1 : Matrix (G × strType q (padded T)) _ ℂ) ⊗ₖ (X.incl * X.inclᴴ)) *
      (stringThrough M d sort pc FP T X.word *
        ((1 : Matrix (stringWire d X.word) _ ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T))) =
    (stringThrough M d sort pc FP T X.word *
        ((1 : Matrix (stringWire d X.word) _ ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T))) *
      ((X.incl * X.inclᴴ) ⊗ₖ (1 : Matrix (G × strType q (padded T)) _ ℂ))

theorem passageBlock_mul_cut {Tw S : Type} [Fintype Tw] [DecidableEq Tw] [Fintype S] [DecidableEq S]
    (Cm : Matrix (Tw × S) (S × Tw) ℂ) (Q : Matrix Tw Tw ℂ) (a a' : S) :
    passageBlock (Cm * ((1 : Matrix S S ℂ) ⊗ₖ Q)) a a' = passageBlock Cm a a' * Q := by
  ext t t'
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  simp

theorem GradeZeroRange.pass_block (X : GradeZeroRange M d sort pc FP) (T : List Bool) (y x : X.Xo) :
    passageBlock (X.pass T) y x =
      compressFamily X.incl (cutBlock d (paddedFinePass M d sort pc FP T)
        (returning (shoreKindCharts M) sort pc (padded T)) X.word) y x := by
  unfold GradeZeroRange.pass
  rw [passageBlock_compressToRange]
  rfl

theorem GradeZeroRange.familyKeeps {X : GradeZeroRange M d sort pc FP} (hk : X.KeepsAll) (T : List Bool) :
    FamilyKeeps X.incl (cutBlock d (paddedFinePass M d sort pc FP T)
      (returning (shoreKindCharts M) sort pc (padded T)) X.word) := by
  intro a b
  have e := (keeps_iff_blocks _ _).1 (hk T) a b
  simp only [passageBlock_mul_cut] at e
  exact e

/-- **The passage of an object of grade zero through a padded string is unitary on the string**:
`cᴴ c = 1 ⊗ T⁺`, `c cᴴ = T⁺ ⊗ 1`. -/
theorem GradeZeroRange.pass_unitary {X : GradeZeroRange M d sort pc FP} (hk : X.KeepsAll) (T : List Bool) :
    (X.pass T)ᴴ * X.pass T = (1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T) ∧
      X.pass T * (X.pass T)ᴴ = returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ) := by
  have hQ := returning_proj_of_finePasses FP T
  have hc := paddedFinePass_onRange (FP := FP) T
  constructor
  · rw [hostSupply_adj_mul_iff]
    intro x x'
    simp only [GradeZeroRange.pass_block]
    exact compress_adj_blocks X.iso (GradeZeroRange.familyKeeps hk T) (cutBlock_adj d _ hc hQ X.word) x x'
  · rw [hostSupply_mul_adj_iff]
    intro y y'
    simp only [GradeZeroRange.pass_block]
    exact compress_mul_adj_blocks X.iso (GradeZeroRange.familyKeeps hk T) (cutBlock_mul_adj d _ hc hQ X.word) y y'

/-- **(H1)** The passage of an object of grade zero through the host is unitary on the host. -/
theorem GradeZeroRange.hostUnitary {X : GradeZeroRange M d sort pc FP} (hk : X.KeepsAll) :
    HostUnitary M sort pc (X.pass []) :=
  GradeZeroRange.pass_unitary hk []

/-- An object of grade zero passes a map cut to the ranges on both sides that every fine class passes. -/
theorem GradeZeroRange.passes_of_letters {X : GradeZeroRange M d sort pc FP} (hk : X.KeepsAll)
    (T₁ T₂ T₃ : List Bool)
    (f : Matrix (G × strType q (padded T₃)) ((G × strType q (padded T₁)) × (G × strType q (padded T₂))) ℂ)
    (hletter : ∀ b : Bool, PassesHostMap (paddedFinePass M d sort pc FP T₁ b) (paddedFinePass M d sort pc FP T₂ b)
      (paddedFinePass M d sort pc FP T₃ b) f)
    (hbase : returning (shoreKindCharts M) sort pc (padded T₃) * f =
      f * (returning (shoreKindCharts M) sort pc (padded T₁) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T₂))) :
    PassesHostMap (X.pass T₁) (X.pass T₂) (X.pass T₃) f := by
  rw [passesHostMap_iff_blocks]
  intro y x
  simp only [GradeZeroRange.pass_block]
  refine compress_passes X.iso (GradeZeroRange.familyKeeps hk T₁) ?_ y x
  exact cutBlock_passes d _ _ _ f (paddedFinePass_herm T₁) (paddedFinePass_herm T₂) (paddedFinePass_herm T₃)
    (fun b => (passesHostMap_iff_blocks _ _ _ f).1 (hletter b)) hbase X.word

/-- A map cut to the place on the output and on the inputs satisfies `Q₃ f = f (Q₁ ⊗ Q₂)`. -/
theorem cut_base {A₁ A₂ A₃ B : Type} [Fintype A₁] [Fintype A₂] [Fintype A₃] [Fintype B]
    [DecidableEq A₁] [DecidableEq A₂]
    {Q₁ : Matrix A₁ A₁ ℂ} {Q₂ : Matrix A₂ A₂ ℂ} {Q₃ : Matrix A₃ A₃ ℂ} (h₁ : Q₁ * Q₁ = Q₁) (h₂ : Q₂ * Q₂ = Q₂)
    (h₃ : Q₃ * Q₃ = Q₃) (g : Matrix A₃ B ℂ) (g' : Matrix B (A₁ × A₂) ℂ) :
    Q₃ * (Q₃ * g * g' * (Q₁ ⊗ₖ Q₂)) = Q₃ * g * g' * (Q₁ ⊗ₖ Q₂) * (Q₁ ⊗ₖ Q₂) := by
  rw [Matrix.mul_assoc (Q₃ * g * g'), ← Matrix.mul_kronecker_mul, h₁, h₂]
  simp only [← Matrix.mul_assoc, h₃]

/-- **(H2)** Under `FineHost`, an object of grade zero passes the product of the host. -/
theorem GradeZeroRange.hostProduct (FH : FineHost M d sort pc FP) {X : GradeZeroRange M d sort pc FP}
    (hk : X.KeepsAll) : HostProduct M sort pc (X.pass []) := by
  have hQ := (returning_proj_of_finePasses FP []).2
  refine GradeZeroRange.passes_of_letters hk [] [] [] (hostMul M sort pc) FH.product ?_
  unfold hostMul
  exact cut_base hQ hQ hQ _ _

/-- **The object passes the left action of the host on every padded string**:
`c_{X,T⁺} (1 ⊗ λ_T) = (λ_T ⊗ 1)(1 ⊗ c_{X,T⁺})(c_{X,E} ⊗ 1)`. -/
theorem GradeZeroRange.passesHostLeft (FH : FineHost M d sort pc FP) {X : GradeZeroRange M d sort pc FP}
    (hk : X.KeepsAll) (T : List Bool) :
    PassesHostMap (X.pass []) (X.pass T) (X.pass T) (hostLeft M sort pc T) := by
  have h0 := (returning_proj_of_finePasses FP []).2
  have hT := (returning_proj_of_finePasses FP T).2
  refine GradeZeroRange.passes_of_letters hk [] T T (hostLeft M sort pc T) (fun b => FH.left b T) ?_
  unfold hostLeft
  exact cut_base h0 hT hT _ _

/-- **The object passes the right action of the host on every padded string**:
`c_{X,T⁺} (1 ⊗ ρ_T) = (ρ_T ⊗ 1)(1 ⊗ c_{X,E})(c_{X,T⁺} ⊗ 1)`. -/
theorem GradeZeroRange.passesHostRight (FH : FineHost M d sort pc FP) {X : GradeZeroRange M d sort pc FP}
    (hk : X.KeepsAll) (T : List Bool) :
    PassesHostMap (X.pass T) (X.pass []) (X.pass T) (hostRight M sort pc T) := by
  have h0 := (returning_proj_of_finePasses FP []).2
  have hT := (returning_proj_of_finePasses FP T).2
  refine GradeZeroRange.passes_of_letters hk T [] T (hostRight M sort pc T) (fun b => FH.right b T) ?_
  unfold hostRight
  exact cut_base hT h0 hT _ _

/-- **The passages keep an admitted projection below the part of grade zero**: for an object of
grade zero whose projection commutes with the passages of its letters through every wire that the
fine classes pass. -/
theorem GradeZeroRange.keepsAll_of_commutes (X : GradeZeroRange M d sort pc FP)
    (h : ∀ (T : List Bool) (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T),
      ((1 : Matrix (G × strType q T) _ ℂ) ⊗ₖ (X.incl * X.inclᴴ)) * stringPass d (finePassOf W) X.word =
        stringPass d (finePassOf W) X.word * ((X.incl * X.inclᴴ) ⊗ₖ (1 : Matrix (G × strType q T) _ ℂ))) :
    X.KeepsAll := by
  intro T
  rw [← Matrix.mul_assoc, h (padded T) (FP T), Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

end SymPlGH.Paper.Section15Steps

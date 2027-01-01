module

public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsHostLawsGen
public import SymPlGH.Paper.Section15StepsLiftsHostSupply

/-!
# Lemma 15.43(i): an object of grade zero passes the host and its actions over a variable `K`

The declarations of `Section15StepsLiftsHostSupply` that depend on the charts of the wires, restated for any charts `K`
over the coarse label wires of the shores (the charts of the shore and those with the legs exchanged, Lemma 15.17(a)),
with the passages `FP T` of the fine classes through the padded strings of `K`. Each name carries the suffix `Gen`.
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

variable (M : pair.ShoreMatrices C finite charts) (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The left action of the host on the padded string** `λ_T = ε_{V, T Vᵛ} : E ⊗ T⁺ → T⁺`: the two
strings concatenated, the cap of the leg on the two letters in the middle, cut to the place on the
inputs and on the output. -/
def hostLeftGen (T : List Bool) :
    Matrix (G × strType q (padded T)) ((G × strType q (padded [])) × (G × strType q (padded T))) ℂ :=
  returning K sort pc (padded T) * capJunction M sort [true] (T ++ [false]) (padded T) rfl *
    strConcatTo K sort (padded []) (padded T) ([true] ++ (false :: true :: (T ++ [false]))) rfl *
    (returning K sort pc (padded []) ⊗ₖ returning K sort pc (padded T))

/-- **The right action of the host on the padded string** `ρ_T = ε_{V T, Vᵛ} : T⁺ ⊗ E → T⁺`. -/
def hostRightGen (T : List Bool) :
    Matrix (G × strType q (padded T)) ((G × strType q (padded T)) × (G × strType q (padded []))) ℂ :=
  returning K sort pc (padded T) * capJunction M sort (true :: T) [false] (padded T) (by simp [padded]) *
    strConcatTo K sort (padded T) (padded []) ((true :: T) ++ (false :: true :: [false]))
      (padded_append_padded T) *
    (returning K sort pc (padded T) ⊗ₖ returning K sort pc (padded []))

variable (FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T))

/-- **The fine classes pass the host** (Lemma 15.43(i) for the fine classes): the passages of the fine
classes of both sides through the host pass its product, and with those through every padded string
they pass the two actions of the host on it. -/
structure FineHostGen : Prop where
  product : ∀ b : Bool, HostProductGen M K sort pc (paddedFinePassGen M K d sort pc FP [] b)
  left : ∀ (b : Bool) (T : List Bool), PassesHostMap (paddedFinePassGen M K d sort pc FP [] b)
    (paddedFinePassGen M K d sort pc FP T b) (paddedFinePassGen M K d sort pc FP T b) (hostLeftGen M K sort pc T)
  right : ∀ (b : Bool) (T : List Bool), PassesHostMap (paddedFinePassGen M K d sort pc FP T b)
    (paddedFinePassGen M K d sort pc FP [] b) (paddedFinePassGen M K d sort pc FP T b) (hostRightGen M K sort pc T)

variable {M K d sort pc FP}

theorem paddedFinePass_onRangeGen (T : List Bool) (b : Bool) :
    PassageOnRange (returning K sort pc (padded T)) (paddedFinePassGen M K d sort pc FP T b) := by
  cases b
  · exact (FP T).onRangeL
  · exact (FP T).onRangeR

theorem returning_proj_of_finePassesGen {d : FineCodeData M.X charts.right charts.left}
    (W : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)) (T : List Bool) :
    (returning K sort pc (padded T))ᴴ = returning K sort pc (padded T) ∧
      returning K sort pc (padded T) * returning K sort pc (padded T) =
        returning K sort pc (padded T) := by
  haveI : Nonempty (fineWire d false) := FineCodeData.nonempty d false
  exact (paddedFinePass_onRangeGen (K := K) (FP := W) T false).proj

theorem paddedFinePass_hermGen (T : List Bool) (b : Bool) (a a' : fineWire d b) :
    (passageBlock (paddedFinePassGen M K d sort pc FP T b) a a')ᴴ = passageBlock (paddedFinePassGen M K d sort pc FP T b) a a' :=
  (paddedFinePass_onRangeGen T b).hostSupply_herm a a'

/-- The passages of the string of an object of grade zero through every padded string, cut to the string,
commute with the projection onto the object, `(1 ⊗ ι ιᴴ) c (1 ⊗ T⁺) = c (1 ⊗ T⁺) (ι ιᴴ ⊗ 1)`. -/
def GradeZeroRangeGen.KeepsAll (X : GradeZeroRangeGen M K d sort pc FP) : Prop :=
  ∀ T : List Bool, ((1 : Matrix (G × strType q (padded T)) _ ℂ) ⊗ₖ (X.incl * X.inclᴴ)) *
      (stringThroughGen M K d sort pc FP T X.word *
        ((1 : Matrix (stringWire d X.word) _ ℂ) ⊗ₖ returning K sort pc (padded T))) =
    (stringThroughGen M K d sort pc FP T X.word *
        ((1 : Matrix (stringWire d X.word) _ ℂ) ⊗ₖ returning K sort pc (padded T))) *
      ((X.incl * X.inclᴴ) ⊗ₖ (1 : Matrix (G × strType q (padded T)) _ ℂ))

theorem GradeZeroRangeGen.pass_block (X : GradeZeroRangeGen M K d sort pc FP) (T : List Bool) (y x : X.Xo) :
    passageBlock (X.pass T) y x =
      compressFamily X.incl (cutBlock d (paddedFinePassGen M K d sort pc FP T)
        (returning K sort pc (padded T)) X.word) y x := by
  unfold GradeZeroRangeGen.pass
  rw [passageBlock_compressToRange]
  rfl

theorem GradeZeroRangeGen.familyKeeps {X : GradeZeroRangeGen M K d sort pc FP} (hk : X.KeepsAll) (T : List Bool) :
    FamilyKeeps X.incl (cutBlock d (paddedFinePassGen M K d sort pc FP T)
      (returning K sort pc (padded T)) X.word) := by
  intro a b
  have e := (keeps_iff_blocks _ _).1 (hk T) a b
  simp only [passageBlock_mul_cut] at e
  exact e

/-- **The passage of an object of grade zero through a padded string is unitary on the string**:
`cᴴ c = 1 ⊗ T⁺`, `c cᴴ = T⁺ ⊗ 1`. -/
theorem GradeZeroRangeGen.pass_unitary {X : GradeZeroRangeGen M K d sort pc FP} (hk : X.KeepsAll) (T : List Bool) :
    (X.pass T)ᴴ * X.pass T = (1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning K sort pc (padded T) ∧
      X.pass T * (X.pass T)ᴴ = returning K sort pc (padded T) ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ) := by
  have hQ := returning_proj_of_finePassesGen FP T
  have hc := paddedFinePass_onRangeGen (K := K) (FP := FP) T
  constructor
  · rw [hostSupply_adj_mul_iff]
    intro x x'
    simp only [GradeZeroRangeGen.pass_block]
    exact compress_adj_blocks X.iso (GradeZeroRangeGen.familyKeeps hk T) (cutBlock_adj d _ hc hQ X.word) x x'
  · rw [hostSupply_mul_adj_iff]
    intro y y'
    simp only [GradeZeroRangeGen.pass_block]
    exact compress_mul_adj_blocks X.iso (GradeZeroRangeGen.familyKeeps hk T) (cutBlock_mul_adj d _ hc hQ X.word) y y'

/-- **(H1)** The passage of an object of grade zero through the host is unitary on the host. -/
theorem GradeZeroRangeGen.hostUnitary {X : GradeZeroRangeGen M K d sort pc FP} (hk : X.KeepsAll) :
    HostUnitaryGen M K sort pc (X.pass []) :=
  GradeZeroRangeGen.pass_unitary hk []

/-- An object of grade zero passes a map cut to the ranges on both sides that every fine class passes. -/
theorem GradeZeroRangeGen.passes_of_letters {X : GradeZeroRangeGen M K d sort pc FP} (hk : X.KeepsAll)
    (T₁ T₂ T₃ : List Bool)
    (f : Matrix (G × strType q (padded T₃)) ((G × strType q (padded T₁)) × (G × strType q (padded T₂))) ℂ)
    (hletter : ∀ b : Bool, PassesHostMap (paddedFinePassGen M K d sort pc FP T₁ b) (paddedFinePassGen M K d sort pc FP T₂ b)
      (paddedFinePassGen M K d sort pc FP T₃ b) f)
    (hbase : returning K sort pc (padded T₃) * f =
      f * (returning K sort pc (padded T₁) ⊗ₖ returning K sort pc (padded T₂))) :
    PassesHostMap (X.pass T₁) (X.pass T₂) (X.pass T₃) f := by
  rw [passesHostMap_iff_blocks]
  intro y x
  simp only [GradeZeroRangeGen.pass_block]
  refine compress_passes X.iso (GradeZeroRangeGen.familyKeeps hk T₁) ?_ y x
  exact cutBlock_passes d _ _ _ f (paddedFinePass_hermGen T₁) (paddedFinePass_hermGen T₂) (paddedFinePass_hermGen T₃)
    (fun b => (passesHostMap_iff_blocks _ _ _ f).1 (hletter b)) hbase X.word

/-- **(H2)** Under `FineHostGen`, an object of grade zero passes the product of the host. -/
theorem GradeZeroRangeGen.hostProduct (FH : FineHostGen M K d sort pc FP) {X : GradeZeroRangeGen M K d sort pc FP}
    (hk : X.KeepsAll) : HostProductGen M K sort pc (X.pass []) := by
  have hQ := (returning_proj_of_finePassesGen FP []).2
  refine GradeZeroRangeGen.passes_of_letters hk [] [] [] (hostMulGen M K sort pc) FH.product ?_
  unfold hostMulGen
  exact cut_base hQ hQ hQ _ _

/-- **The object passes the left action of the host on every padded string**:
`c_{X,T⁺} (1 ⊗ λ_T) = (λ_T ⊗ 1)(1 ⊗ c_{X,T⁺})(c_{X,E} ⊗ 1)`. -/
theorem GradeZeroRangeGen.passesHostLeft (FH : FineHostGen M K d sort pc FP) {X : GradeZeroRangeGen M K d sort pc FP}
    (hk : X.KeepsAll) (T : List Bool) :
    PassesHostMap (X.pass []) (X.pass T) (X.pass T) (hostLeftGen M K sort pc T) := by
  have h0 := (returning_proj_of_finePassesGen FP []).2
  have hT := (returning_proj_of_finePassesGen FP T).2
  refine GradeZeroRangeGen.passes_of_letters hk [] T T (hostLeftGen M K sort pc T) (fun b => FH.left b T) ?_
  unfold hostLeftGen
  exact cut_base h0 hT hT _ _

/-- **The object passes the right action of the host on every padded string**:
`c_{X,T⁺} (1 ⊗ ρ_T) = (ρ_T ⊗ 1)(1 ⊗ c_{X,E})(c_{X,T⁺} ⊗ 1)`. -/
theorem GradeZeroRangeGen.passesHostRight (FH : FineHostGen M K d sort pc FP) {X : GradeZeroRangeGen M K d sort pc FP}
    (hk : X.KeepsAll) (T : List Bool) :
    PassesHostMap (X.pass T) (X.pass []) (X.pass T) (hostRightGen M K sort pc T) := by
  have h0 := (returning_proj_of_finePassesGen FP []).2
  have hT := (returning_proj_of_finePassesGen FP T).2
  refine GradeZeroRangeGen.passes_of_letters hk T [] T (hostRightGen M K sort pc T) (fun b => FH.right b T) ?_
  unfold hostRightGen
  exact cut_base hT h0 hT _ _

/-- **The passages keep an admitted projection below the part of grade zero**: for an object of
grade zero whose projection commutes with the passages of its letters through every wire that the
fine classes pass. -/
theorem GradeZeroRangeGen.keepsAll_of_commutes (X : GradeZeroRangeGen M K d sort pc FP)
    (h : ∀ (T : List Bool) (W : FinePasses K sort (shoreFineWires M d) pc T),
      ((1 : Matrix (G × strType q T) _ ℂ) ⊗ₖ (X.incl * X.inclᴴ)) * stringPass d (finePassOfGen W) X.word =
        stringPass d (finePassOfGen W) X.word * ((X.incl * X.inclᴴ) ⊗ₖ (1 : Matrix (G × strType q T) _ ℂ))) :
    X.KeepsAll := by
  intro T
  rw [← Matrix.mul_assoc, h (padded T) (FP T), Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

end SymPlGH.Paper.Section15Steps

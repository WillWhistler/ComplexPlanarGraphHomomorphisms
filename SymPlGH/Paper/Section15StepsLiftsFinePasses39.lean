module

public import SymPlGH.Paper.Section15StepsLiftsHostSupply

/-!
# Section 15.11, Lemma 15.43 (8b): the properties of the passages of Lemma 15.39 used by the lifts

For the passages `FPc` of the fine classes through the strings returning to the place (Lemma 15.39), read on the
padded strings (`FP T = FPc T⁺`):

* `StringNatural L L' g`: a map `g` between two strings of fine classes commutes with their passages through every
  padded string, on the cut space: `c_{L', T⁺} (g ⊗ 1) = (1 ⊗ g) c_{L, T⁺}` (15.passingnat).
* `junctionConcat T T'`: the junction `T⁺ ⊗ T'⁺ → (T T')⁺` of two padded strings by the cap of the leg.
* `FinePasses39 FPc`: the fine classes pass the host and its actions (Lemma 15.43(i)) and the junctions of the
  padded strings (Lemma 15.43(ii)); the passages of Lemma 15.26
  satisfy the Yang–Baxter relation with the passages through every padded string ((Q1), Lemma 13.18); the
  products, the units and the cups of the letters commute with them ((Q2)); and so do the anchored projections
  ((Q3)).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **A map between strings commutes with their passages through every padded string** (15.passingnat), on the
cut space: `c_{L', T⁺} (g ⊗ 1) = (1 ⊗ g) c_{L, T⁺}`. -/
def StringNatural (FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T))
    (L L' : List FineLetter) (g : Matrix (stringWire d L') (stringWire d L) ℂ) : Prop :=
  ∀ T : List Bool,
    cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T L' *
        (g ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) =
      ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ g) *
        cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T L

theorem padded_append_junction (T T' : List Bool) :
    padded T ++ padded T' = (true :: T) ++ (false :: true :: (T' ++ [false])) := by
  simp [padded]

theorem padded_junction_eq (T T' : List Bool) : (true :: T) ++ (T' ++ [false]) = padded (T ++ T') := by
  simp [padded]

/-- **The junction of two padded strings** `ε_{V T, T' Vᵛ} : T⁺ ⊗ T'⁺ → (T T')⁺` (Lemma 15.43(ii)): the two strings
concatenated, the cap of the leg on the two letters `Vᵛ V` in the middle, cut to the place on the inputs and on
the output. -/
def junctionConcat (T T' : List Bool) :
    Matrix (G × strType q (padded (T ++ T'))) ((G × strType q (padded T)) × (G × strType q (padded T'))) ℂ :=
  returning (shoreKindCharts M) sort pc (padded (T ++ T')) *
    capJunction M sort (true :: T) (T' ++ [false]) (padded (T ++ T')) (padded_junction_eq T T') *
    strConcatTo (shoreKindCharts M) sort (padded T) (padded T') ((true :: T) ++ (false :: true :: (T' ++ [false])))
      (padded_append_junction T T') *
    (returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T'))

/-- **The passages of Lemma 15.39 as the lifts use them**, read on the padded strings: the fine classes pass the
host and its two actions (Lemma 15.43(i)); the passages of Lemma 15.26 (Q1), the products and units of the two
sides and the cups of the letters (Q2), and the anchored projections (Q3) commute with the passages of the
strings through every padded string. -/
structure FinePasses39 (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) :
    Prop where
  host : FineHost M d sort pc (fun T => FPc (padded T))
  junction : ∀ (b : Bool) (T T' : List Bool),
    PassesHostMap (paddedFinePass M d sort pc (fun T => FPc (padded T)) T b)
      (paddedFinePass M d sort pc (fun T => FPc (padded T)) T' b)
      (paddedFinePass M d sort pc (fun T => FPc (padded T)) (T ++ T') b) (junctionConcat M sort pc T T')
  pass : ∀ i j : Bool, StringNatural M d sort pc (fun T => FPc (padded T)) [(i, false), (j, false)]
    [(j, false), (i, false)] (strPass d i j)
  mul : ∀ b : Bool, StringNatural M d sort pc (fun T => FPc (padded T)) [(b, false), (b, false)] [(b, false)]
    (strMul d b)
  unit : ∀ b : Bool, StringNatural M d sort pc (fun T => FPc (padded T)) [] [(b, false)] (strUnit d b)
  cup : ∀ b dualFirst : Bool, StringNatural M d sort pc (fun T => FPc (padded T)) [] [(b, dualFirst), (b, !dualFirst)]
    (strCup d b dualFirst)
  anchored : ∀ (L : List FineLetter) (e : Matrix (stringWire d L) (stringWire d L) ℂ),
    Anchored M d sort pc (fun T => FPc (padded T)) L e →
      StringNatural M d sort pc (fun T => FPc (padded T)) L L e

end SymPlGH.Paper.Section15Steps

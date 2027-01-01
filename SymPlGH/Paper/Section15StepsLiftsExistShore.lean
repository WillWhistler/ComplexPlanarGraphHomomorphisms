module

public import SymPlGH.Paper.Section15StepsLiftsFinePasses39
public import SymPlGH.Paper.Section15StepsLiftsNatural
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyKeeps

/-!
# Section 15.11, Lemma 15.43(iv): the lifts exist at the shores

At a place of the distinguished classes, for the passages `FPc` of Lemma 15.39 (`FinePasses39`), read on the padded
strings, every object of grade zero and every string of fine classes has a lift at the place with its passages
through every string of legs (`lifts_exist_of_placeLift`): their passages through the padded strings are unitary on
the strings returning to the place and pass the product of the host and its two actions on every padded string
(`GradeZeroRange.pass_unitary`, `GradeZeroRange.hostProduct`, `GradeZeroRange.passesHostLeft`,
`GradeZeroRange.passesHostRight`; for the strings `cutStringThrough_unitary` and `cutStringThrough_passesHostMap`), which
is what the construction of the lift at a place (`PlaceLiftExists`) takes.

* `PlaceLiftExists`: the construction of the lift at a place, from those properties of the passages.
* `cutStringThrough_passesHostMap`: a string of fine classes passes a map cut to the place that every fine class
  passes.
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
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

variable (M) in
/-- **The construction of the lift at a place** (Lemma 15.43(iv)): every object whose passages through the padded
strings are unitary on the strings returning to the place and pass the product of the host and its two actions on
every padded string has a lift at the place with its passages through every string of legs. -/
def PlaceLiftExists {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) : Prop :=
  ∀ (Xo : Type) [Fintype Xo] [DecidableEq Xo]
    (cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ),
    (∀ T, (cX T)ᴴ * cX T = (1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T) ∧
      cX T * (cX T)ᴴ = returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ (1 : Matrix Xo Xo ℂ)) →
    HostProduct M sort pc (cX []) →
    (∀ T, PassesHostMap (cX []) (cX T) (cX T) (hostLeft M sort pc T)) →
    (∀ T, PassesHostMap (cX T) (cX []) (cX T) (hostRight M sort pc T)) →
    Nonempty (PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)

section Strings

variable {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

/-- **A string of fine classes passes a map of padded strings** cut to the place on both sides, when every fine class
does. -/
theorem cutStringThrough_passesHostMap (T₁ T₂ T₃ : List Bool)
    (f : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T₃))
      ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T₁)) ×
        (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T₂))) ℂ)
    (hb : ∀ b : Bool, PassesHostMap (paddedFinePass M d sort pc FP T₁ b) (paddedFinePass M d sort pc FP T₂ b)
      (paddedFinePass M d sort pc FP T₃ b) f)
    (hbase : returning (shoreKindCharts M) sort pc (padded T₃) * f =
      f * (returning (shoreKindCharts M) sort pc (padded T₁) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T₂)))
    (L : List FineLetter) :
    PassesHostMap (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T₁ L)
      (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T₂ L)
      (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T₃ L) f := by
  rw [passesHostMap_iff_blocks]
  intro y x
  simp only [cutStringThrough_block]
  exact cutBlock_passes d _ _ _ _ (paddedFinePass_herm T₁) (paddedFinePass_herm T₂) (paddedFinePass_herm T₃)
    (fun b => (passesHostMap_iff_blocks _ _ _ _).1 (hb b)) hbase L y x

end Strings

/-- **Lemma 15.43(iv), the lifts exist** (at the shores): at a place of the distinguished classes, for the passages of
Lemma 15.39, given the construction of the lift at the place, every object of grade zero and every string of fine
classes has a lift at the place with its passages through every string of legs. -/
theorem lifts_exist_of_placeLift (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (h39 : FinePasses39 M d sort pc FPc) (hPL : PlaceLiftExists M sort pc) :
    (∀ X : GradeZeroRange M d sort pc (fun T => FPc (padded T)), Nonempty (Lifted X)) ∧
      ∀ L : List FineLetter,
        Nonempty (LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) L) := by
  have FH := h39.host
  have hQ := fun T => (returning_proj_of_finePasses (fun T => FPc (padded T)) T).2
  refine ⟨fun X => ?_, fun L => ?_⟩
  · have hk := GradeZeroRange.keepsAll xfer conj keep X
    exact hPL X.Xo X.pass (GradeZeroRange.pass_unitary hk) (GradeZeroRange.hostProduct FH hk)
      (GradeZeroRange.passesHostLeft FH hk) (GradeZeroRange.passesHostRight FH hk)
  · refine hPL (stringWire d L) _ (fun T => cutStringThrough_unitary T L) ?_ (fun T => ?_) (fun T => ?_)
    · exact cutStringThrough_passesHostMap [] [] [] (hostMul M sort pc) FH.product
        (by unfold hostMul; exact cut_base (hQ []) (hQ []) (hQ []) _ _) L
    · exact cutStringThrough_passesHostMap [] T T (hostLeft M sort pc T) (fun b => FH.left b T)
        (by unfold hostLeft; exact cut_base (hQ []) (hQ T) (hQ T) _ _) L
    · exact cutStringThrough_passesHostMap T [] T (hostRight M sort pc T) (fun b => FH.right b T)
        (by unfold hostRight; exact cut_base (hQ T) (hQ []) (hQ T) _ _) L

end SymPlGH.Paper.Section15Steps

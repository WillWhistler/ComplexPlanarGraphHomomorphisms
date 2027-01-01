module

public import SymPlGH.Paper.Section15StepsLiftsConcatRule
public import SymPlGH.Paper.Section15StepsLiftsFinePasses39
public import SymPlGH.Paper.Section15StepsLiftsNatural
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyKeeps

/-!
# Section 15.11, Lemma 15.43 (8b), rule (L1) at the shores

At a place of the distinguished classes, for the passages `FPc` of Lemma 15.39 (`FinePasses39`), read on the padded
strings, the fine classes pass the junctions `ev_{T,T'}` of the padded strings; so do the strings of fine classes
(`cutStringThrough_passesJunction`) and the objects of grade zero (`GradeZeroRange.passesJunction`), and rule (L1)
holds for every lift of an object of grade zero (`rule_L1_shore`) and of a string of fine classes
(`rule_L1_string`).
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

/-- **(L1) for an object passing the junctions**: rule (L1) at a place, for any lift of an object whose passages
through the padded strings pass the junctions `ev_{T,T'}`. -/
theorem rule_L1_of_passesJunction {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    (hpc : IsPlace M sort pc) {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hJ : ∀ T T' : List Bool, PassesHostMap (cX T) (cX T') (cX (T ++ T')) (junctionConcat M sort pc T T')) :
    rule_L1 Y := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := by
    obtain ⟨lnum, rnum, hl, hr, -⟩ := hpc
    have hne : lnum ≠ rnum := fun e => by rw [e, hr] at hl; exact Bool.noConfusion hl
    refine ⟨N - 2, ?_⟩
    have h1 : lnum.val ≠ rnum.val := fun e => hne (Fin.ext e)
    have := lnum.isLt
    have := rnum.isLt
    omega
  exact rule_L1_of_junction hpc Y padded_junction_eq padded_append_junction hJ

section Junction

variable {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

/-- The junction is cut to the place on the output and on the inputs. -/
theorem junctionConcat_cut (W : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T))
    (T T' : List Bool) :
    returning (shoreKindCharts M) sort pc (padded (T ++ T')) * junctionConcat M sort pc T T' =
      junctionConcat M sort pc T T' *
        (returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T')) := by
  have hQ := fun T => (returning_proj_of_finePasses W T).2
  unfold junctionConcat
  exact cut_base (hQ T) (hQ T') (hQ (T ++ T')) _ _

/-- **A string of fine classes passes the junction** when every fine class does. -/
theorem cutStringThrough_passesJunction (T T' : List Bool)
    (hb : ∀ b : Bool, PassesHostMap (paddedFinePass M d sort pc FP T b) (paddedFinePass M d sort pc FP T' b)
      (paddedFinePass M d sort pc FP (T ++ T') b) (junctionConcat M sort pc T T'))
    (L : List FineLetter) :
    PassesHostMap (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T L)
      (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T' L)
      (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) (T ++ T') L)
      (junctionConcat M sort pc T T') := by
  rw [passesHostMap_iff_blocks]
  intro y x
  simp only [cutStringThrough_block]
  exact cutBlock_passes d _ _ _ _ (paddedFinePass_herm T) (paddedFinePass_herm T') (paddedFinePass_herm (T ++ T'))
    (fun b => (passesHostMap_iff_blocks _ _ _ _).1 (hb b)) (junctionConcat_cut FP T T') L y x

/-- **An object of grade zero passes the junction** when every fine class does. -/
theorem GradeZeroRange.passesJunction {X : GradeZeroRange M d sort pc FP} (hk : X.KeepsAll) (T T' : List Bool)
    (hb : ∀ b : Bool, PassesHostMap (paddedFinePass M d sort pc FP T b) (paddedFinePass M d sort pc FP T' b)
      (paddedFinePass M d sort pc FP (T ++ T') b) (junctionConcat M sort pc T T')) :
    PassesHostMap (X.pass T) (X.pass T') (X.pass (T ++ T')) (junctionConcat M sort pc T T') :=
  GradeZeroRange.passes_of_letters hk T T' (T ++ T') (junctionConcat M sort pc T T') hb
    (junctionConcat_cut FP T T')

end Junction

/-- **Rule (L1), letter by letter** (Lemma 15.43), for the objects of grade zero: at a place of the distinguished
classes, for the passages of Lemma 15.39, the passage of the lift of an object of grade zero through a concatenation
is made letter by letter. -/
theorem rule_L1_shore (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (h39 : FinePasses39 M d sort pc FPc) {X : GradeZeroRange M d sort pc (fun T => FPc (padded T))}
    (Y : Lifted X) : rule_L1 Y :=
  rule_L1_of_passesJunction hpc Y fun T T' =>
    GradeZeroRange.passesJunction (GradeZeroRange.keepsAll xfer conj keep X) T T' fun b => h39.junction b T T'

/-- **Rule (L1), letter by letter** (Lemmas 15.43, 15.50), for the strings of fine classes. -/
theorem rule_L1_string {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    (hpc : IsPlace M sort pc) {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (h39 : FinePasses39 M d sort pc FPc) {L : List FineLetter}
    (Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) L) :
    rule_L1 Y :=
  rule_L1_of_passesJunction hpc Y fun T T' =>
    cutStringThrough_passesJunction T T' (fun b => h39.junction b T T') L

end SymPlGH.Paper.Section15Steps

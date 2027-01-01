module

public import SymPlGH.Paper.Section15StepsLiftsRuleL3OwnPlace
public import SymPlGH.Paper.Section15StepsLiftsRulesConcrete
public import SymPlGH.Paper.Section15StepsBothSidesJunction
public import SymPlGH.Paper.Section15StepsHostPlacesRows
public import SymPlGH.Paper.Section15StepsHostPlacesCols
public import SymPlGH.Paper.Section15StepsLiftsFinePasses39Host
public import SymPlGH.Paper.Section15StepsSingleLiftsStatements
public import SymPlGH.Paper.Section15StepsSingleLiftsEveryPlace

/-!
# Section 15.11: rule (L3) of lifts at the passages of Lemma 15.39

At a place `p_c` of a list of numbers of both kinds, for the passages `bothSidesFP` of the fine classes through the
strings returning to the place (Lemma 15.39), the lifts of the objects of grade zero and of the strings of fine
classes satisfy rule (L3) (Lemma 15.43, the own place):

* `bothSides_hostHat_transparent`: `p̂_c` is transparent for the fine classes of both sides, as the unit of the host
  is (7d) and the action of the place at the inner junction of the host commutes with their passages
  (15.hostplaces);
* `bothSides_rule_L3`: (L3) for the lift of an object of grade zero;
* `bothSides_rule_L3_string`: (L3) for the lift of a string of fine classes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)

namespace Corner

variable (hR : CapConcatPasses M (shoreKindCharts M) (listR 1)
    (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) (stringPass M 1 0))
  (hC : CapConcatPasses M (shoreKindCharts M) (listL 1) (p1C M) (colCut M))

variable {N : ℕ} {sort : Fin (N + 1) → Bool} {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)

/-- **`p̂_c` is transparent for the fine classes of both sides** at the passages of Lemma 15.39: the unit of the host
is (7d), and the action of the place at the inner junction of the host commutes with the passages (15.hostplaces). -/
theorem bothSides_hostHat_transparent (b : Bool) :
    Transparent (finePassOf (bothSidesFP M xfer roots conj keep positive d sort hpc (padded [])) b)
      (hostHat M sort pc pc) := by
  have hcen := (isPlace_letterFacts _ _ _ hpc).2.1
  have hu := bothSides_host_transparent M xfer roots conj keep positive d hpc b
  have h1 : CommutesPass (finePassOf (bothSidesFP M xfer roots conj keep positive d sort hpc (padded [])) b)
      (finePassOf (bothSidesFP M xfer roots conj keep positive d sort hpc (padded [])) b)
      (junctionAt (shoreKindCharts M) sort [true] [false] (T := padded []) rfl pc) := by
    cases b
    · exact bothSides_hostPlacesRows M xfer roots conj keep positive d sort hpc pc hpc
    · exact bothSides_hostPlacesCols M xfer roots conj keep positive d sort hpc pc hpc
  exact Transparent.map hu h1

include hpc in
/-- `p̂_c` lies in the host. -/
theorem bothSides_hostHat_mem :
    returning (shoreKindCharts M) sort pc (padded []) *ᵥ hostHat M sort pc pc = hostHat M sort pc pc := by
  have hcen := (isPlace_letterFacts _ _ _ hpc).2.1
  unfold hostHat
  rw [Matrix.mulVec_mulVec, ← junctionAt_returning_comm (pc := pc) [true] [false] (T := padded []) rfl pc hcen,
    ← Matrix.mulVec_mulVec, returning_hostUnit hpc]

/-- The fine classes of both sides pass the product of the host. -/
theorem bothSides_letter_hostProduct (b : Bool) :
    HostProduct M sort pc (finePassOf (bothSidesFP M xfer roots conj keep positive d sort hpc (padded [])) b) := by
  have hfin := transfer_finitePowerRays M xfer roots conj keep positive 0 0
  have hfinC := transfer_finitePowerRaysC M xfer roots conj keep positive 0 0
  cases b
  · exact rowsPass_hostProduct M xfer roots conj keep positive d hfin sort hpc
  · exact colsPass_hostProduct M xfer roots conj keep positive d hfinC sort hpc

include lxfer in
/-- **Rule (L3), the own place** (Lemma 15.43), at the passages of Lemma 15.39: for the lift of an object of grade
zero, `y ↦ ŷ` is an isomorphism of the centres; the two actions of a central element `y` agree if and only if `ŷ`
is transparent for the passage of `X` through the host; for `y = p_c` they agree, `p_c X^♮ = p_c 𝒩 ⊗ X` by `W`, and
the passage `R_{X,T}`, cut by `p_c` at both ends, is the passage of `X` through `T^c`. -/
theorem bothSides_rule_L3
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    (Y : Lifted X) : rule_L3 Y (bothSidesFP M xfer roots conj keep positive d sort hpc) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
    obtain ⟨lnum, rnum, hsl, hsr, -⟩ := hpc
    have hne : lnum ≠ rnum := fun e => by rw [e, hsr] at hsl; exact Bool.noConfusion hsl
    refine ⟨N - 1, ?_⟩
    have h1 := lnum.isLt
    have h2 := rnum.isLt
    have : (lnum : ℕ) ≠ rnum := fun e => hne (Fin.ext e)
    omega
  have hk : ∀ T, CutKeeps d X.word X.incl (finePassOf ((bothSidesFP M xfer roots conj keep positive d sort hpc) T)) (returning (shoreKindCharts M) sort pc T) :=
    fun T => X.cutKeepsAt xfer conj keep ((bothSidesFP M xfer roots conj keep positive d sort hpc) T)
  set cp : ∀ T : List Bool, Matrix (((shoreFamily M).Tup sort × strType q T) × X.Xo)
      (X.Xo × ((shoreFamily M).Tup sort × strType q T)) ℂ :=
    fun T => cutComp d X.word X.incl (finePassOf ((bothSidesFP M xfer roots conj keep positive d sort hpc) T)) (returning (shoreKindCharts M) sort pc T) with hcp
  have hcut : ∀ T, cp T * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T) = cp T := by
    intro T
    simp only [hcp, cutComp, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      (returning_place_facts hpc T).1]
  have hU : ∀ T, (cp T)ᴴ * cp T = (1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T ∧
      cp T * (cp T)ᴴ = returning (shoreKindCharts M) sort pc T ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ) :=
    fun T => cutComp_unitary_at X.iso ((bothSidesFP M xfer roots conj keep positive d sort hpc) T) (hk T)
  have hpadT : ∀ T, X.pass T = cp (padded T) := fun T => rfl
  have hJ : ∀ T T' : List Bool, cp (T ++ T') * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ junctionCut M sort pc T T') =
      (junctionCut M sort pc T T' ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * successiveCarrierPassage (cp T) (cp T') :=
    fun T T' => cutComp_junction hpc (bothSides_passesJunctionsAtPlace M xfer roots conj keep positive d sort hpc)
      X.iso T T' (hk T)
  have hh : ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (finePassOf ((bothSidesFP M xfer roots conj keep positive d sort hpc) (padded [])) b) a a')ᴴ =
      passageBlock (finePassOf ((bothSidesFP M xfer roots conj keep positive d sort hpc) (padded [])) b) a a' := fun b => (finePassOf_onRange ((bothSidesFP M xfer roots conj keep positive d sort hpc) (padded [])) b).hostSupply_herm
  have hP : HostProduct M sort pc (X.pass []) :=
    cutComp_hostProduct X.iso ((bothSidesFP M xfer roots conj keep positive d sort hpc) (padded [])) (hk (padded []))
      (bothSides_letter_hostProduct M xfer roots conj keep positive d hpc)
  have hu : HostUnit M sort pc (X.pass []) :=
    hostUnit_of_transparent (cutComp_transparent d X.iso hh
      (fun b => bothSides_host_transparent M xfer roots conj keep positive d hpc b) (returning_hostUnit hpc))
  have ht : Transparent (X.pass []) (hostHat M sort pc pc) :=
    cutComp_transparent d X.iso hh (fun b => bothSides_hostHat_transparent M xfer roots conj keep positive d hpc b)
      (bothSides_hostHat_mem M hpc)
  obtain ⟨h2, h3⟩ := own_place_actions hpc Y (hU (padded [])) hP hu ht
  obtain ⟨W, w1, w2, w3, w4⟩ := own_place_cut hpc Y cp hcut (fun T => (hU T).2) (fun T => (hU T).1) hpadT hJ h3
  refine ⟨hostHat_centres_shore hpc, h2, h3, W, w1, w2, w3, fun T => ?_⟩
  rw [w4 T, Matrix.mul_assoc _ (X.passAt ((bothSidesFP M xfer roots conj keep positive d sort hpc) T))]
  rfl

include hR hC in
/-- **Rule (L3), the own place** (Lemma 15.43, Lemma 15.50), at the passages of Lemma 15.39: for the lift of a string
`L` of fine classes, `y ↦ ŷ` is an isomorphism of the centres; the two actions of a central element `y` agree if and
only if `ŷ` is transparent for the passage of `L` through the host; for `y = p_c` they agree,
`p_c L^♮ = p_c 𝒩 ⊗ L` by `W`, and the passage `R_{L,T}`, cut by `p_c` at both ends, is the passage of `L` through
`T^c`, letter by letter. -/
theorem bothSides_rule_L3_string
    {L : List FineLetter}
    (Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) L) :
    rule_L3_string Y (bothSidesFP M xfer roots conj keep positive d sort hpc) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
    obtain ⟨lnum, rnum, hsl, hsr, -⟩ := hpc
    have hne : lnum ≠ rnum := fun e => by rw [e, hsr] at hsl; exact Bool.noConfusion hsl
    refine ⟨N - 1, ?_⟩
    have h1 := lnum.isLt
    have h2 := rnum.isLt
    have : (lnum : ℕ) ≠ rnum := fun e => hne (Fin.ext e)
    omega
  have hι : (1 : Matrix (stringWire d L) (stringWire d L) ℂ)ᴴ * 1 = 1 := by
    rw [Matrix.conjTranspose_one, Matrix.one_mul]
  have hk : ∀ T, CutKeeps d L (1 : Matrix (stringWire d L) (stringWire d L) ℂ) (finePassOf ((bothSidesFP M xfer roots conj keep positive d sort hpc) T))
      (returning (shoreKindCharts M) sort pc T) := fun T => cutKeeps_one d L _ _
  set cp : ∀ T : List Bool, Matrix (((shoreFamily M).Tup sort × strType q T) × stringWire d L)
      (stringWire d L × ((shoreFamily M).Tup sort × strType q T)) ℂ :=
    fun T => cutComp d L 1 (finePassOf ((bothSidesFP M xfer roots conj keep positive d sort hpc) T)) (returning (shoreKindCharts M) sort pc T) with hcp
  have hcp' : ∀ T, cp T = SymPlGH.Paper.Section15Steps.stringPass d (finePassOf ((bothSidesFP M xfer roots conj keep positive d sort hpc) T)) L *
      ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T) :=
    fun T => cutComp_one d L _ _
  have hcut : ∀ T, cp T * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
      returning (shoreKindCharts M) sort pc T) = cp T := by
    intro T
    rw [hcp' T, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, (returning_place_facts hpc T).1]
  have hU : ∀ T, (cp T)ᴴ * cp T =
        (1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T ∧
      cp T * (cp T)ᴴ = returning (shoreKindCharts M) sort pc T ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ) :=
    fun T => cutComp_unitary_at hι ((bothSidesFP M xfer roots conj keep positive d sort hpc) T) (hk T)
  have hpadT : ∀ T, cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) T L = cp (padded T) :=
    fun T => (hcp' (padded T)).symm
  have hJ : ∀ T T' : List Bool, cp (T ++ T') *
      ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ junctionCut M sort pc T T') =
      (junctionCut M sort pc T T' ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *
        successiveCarrierPassage (cp T) (cp T') :=
    fun T T' => cutComp_junction hpc (bothSides_passesJunctionsAtPlace M xfer roots conj keep positive d sort hpc)
      hι T T' (hk T)
  have hh : ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (finePassOf ((bothSidesFP M xfer roots conj keep positive d sort hpc) (padded [])) b) a a')ᴴ =
      passageBlock (finePassOf ((bothSidesFP M xfer roots conj keep positive d sort hpc) (padded [])) b) a a' := fun b => (finePassOf_onRange ((bothSidesFP M xfer roots conj keep positive d sort hpc) (padded [])) b).hostSupply_herm
  have hP : HostProduct M sort pc (cp (padded [])) :=
    cutComp_hostProduct hι ((bothSidesFP M xfer roots conj keep positive d sort hpc) (padded [])) (hk (padded []))
      (bothSides_letter_hostProduct M xfer roots conj keep positive d hpc)
  have hu : HostUnit M sort pc (cp (padded [])) :=
    hostUnit_of_transparent (cutComp_transparent d hι hh
      (fun b => bothSides_host_transparent M xfer roots conj keep positive d hpc b) (returning_hostUnit hpc))
  have ht : Transparent (cp (padded [])) (hostHat M sort pc pc) :=
    cutComp_transparent d hι hh (fun b => bothSides_hostHat_transparent M xfer roots conj keep positive d hpc b)
      (bothSides_hostHat_mem M hpc)
  rw [← hpadT] at hP hu ht
  have hU0 := hU (padded [])
  rw [← hpadT] at hU0
  obtain ⟨h2, h3⟩ := own_place_actions hpc Y hU0 hP hu ht
  obtain ⟨W, w1, w2, w3, w4⟩ := own_place_cut hpc Y cp hcut (fun T => (hU T).2) (fun T => (hU T).1) hpadT hJ h3
  refine ⟨hostHat_centres_shore hpc, h2, h3, W, w1, w2, w3, fun T => ?_⟩
  rw [w4 T, hcp' T, Matrix.mul_assoc _ (SymPlGH.Paper.Section15Steps.stringPass d (finePassOf ((bothSidesFP M xfer roots conj keep positive d sort hpc) T)) L)]

end Corner

end SymPlGH.Paper.Section15Steps

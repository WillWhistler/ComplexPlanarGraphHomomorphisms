module

public import SymPlGH.Paper.Section15DualLegConjActCommute
public import SymPlGH.Paper.Section15SecondWireConjString
public import SymPlGH.Paper.Section15BundlesLabelsActStringSecond

/-!
# Lemma 15.68 for `J′ = J̄`: the anchor rule for the action on `V Vᵛ`

Lemma 15.68 ((5d), the action commutes with the passages of the bundles), Lemmas 15.57, (L5); Lemma 15.17(a).

The cup of `V Vᵛ`, cut at the place at the junction of its two letters, commutes with the two actions and is not zero
(`cutCupTF_ones_ne`); at the second numbers its value at the unit is that of the cut cup at the place, inserted at the
second numbers (`secondCupTF_ones`, `secondUnitsTF_ones`). So, for the action `f′` of a bundle through the conjugate hats
between strings of legs (`secondActRawConj`), if `f′` carries the product `𝗎 ⊗_𝒪 c` of the realised units with the cut
cup `c` to a nonzero multiple of `c`, every multiple of `f′`, read at the second numbers, is carried by the lift of
every bundle at the first numbers, with its adjoint (`secondActConj_anchorRule_of`): the anchor rule (L5), anchored at
the realised units of the place at the second numbers beside the cut cup of `V Vᵛ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Cup

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The cup of `V Vᵛ` commutes with the right action.** -/
theorem cupMap'_listRight (η : G → ℂ) :
    cupMap' (shoreFamily M) (q := q) sort * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true, false]) η *
        cupMap' (shoreFamily M) sort := by
  set c : Matrix (strType q [true, false]) (strType q []) ℂ := (legCapVec q)ᴴ with hc
  have hhom : CodeFamily.Carrier.Hom ((shoreKindCharts M).strCarrier []) ((shoreKindCharts M).strCarrier [true, false])
      c := (legCap'_hom M).adjoint
  have hcup : cupMap' (shoreFamily M) (q := q) sort =
      ((1 : Matrix G G ℂ) ⊗ₖ c) * emptyIns (M := M) (sort := sort) (q := q) := by
    ext ⟨g, ⟨y, z, v⟩⟩ g'
    simp only [cupMap', insertVec, legCupVec, emptyIns, hc, Matrix.mul_apply, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.sum_unique]
    rw [legCapVec_conj_apply]
    by_cases h : g = g' <;> simp [h]
  have hn := nilIns_listRight (K := shoreKindCharts M) (sort := sort) η
  change emptyIns (M := M) (sort := sort) (q := q) * listRight (shoreFamily M) sort η =
    adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier []) η * emptyIns (M := M) (sort := sort) (q := q) at hn
  rw [hcup, Matrix.mul_assoc, hn, ← Matrix.mul_assoc, adjRight_carrierHom sort _ _ c hhom η, Matrix.mul_assoc]

end Cup

section Shore

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

/-- **The cup of `V Vᵛ` cut at the place, at the unit**: `(r(p_c) cup′ 𝟙)(g, x, m) = Σ_{g′} r(p_c)((g, x), (g′, m))`. -/
theorem cutCupTF_ones_apply (g : G) (x m : Fin q) :
    ((junctionAction (shoreKindCharts M) bundleSort [true] [false] pc * cupMap' (shoreFamily M) bundleSort) *ᵥ
      (fun _ => (1 : ℂ))) (g, (x, (m, ()))) =
      ∑ g' : G, adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc
        (g, (x, ())) (g', (m, ())) := by
  have hJ : ∀ (g' : G) (a c : Fin q), junctionAction (shoreKindCharts M) bundleSort [true] [false] pc
      (g, (x, (m, ()))) (g', (a, (c, ()))) =
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc (g, (x, ())) (g', (a, ())) *
          (if m = c then 1 else 0) := by
    intro g' a c
    show (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
      (1 : Matrix (strType q [false]) (strType q [false]) ℂ)) ((g, (x, ())), (m, ())) ((g', (a, ())), (c, ())) = _
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases h : m = c
    · subst h; simp
    · have : ((m, ()) : strType q [false]) ≠ (c, ()) := fun e => h (congrArg Prod.fst e)
      simp [h, this]
  have hC : ∀ (g' : G) (a c : Fin q), (cupMap' (shoreFamily M) bundleSort *ᵥ (fun _ => (1 : ℂ)))
      (g', ((a, (c, ())) : strType q [true, false])) = if a = c then 1 else 0 := by
    intro g' a c
    simp [cupMap', insertVec, legCupVec, Matrix.mulVec, dotProduct]
  have hsum : ∀ f : strType q ([true] ++ [false]) → ℂ, ∑ y, f y = ∑ a : Fin q, ∑ c : Fin q, f (a, (c, ())) := by
    intro f
    exact (Fintype.sum_prod_type (f := f)).trans (Finset.sum_congr rfl fun a _ =>
      (Fintype.sum_prod_type (f := fun p : Fin q × strType q [] => f (a, p))).trans
        (Finset.sum_congr rfl fun c _ => by rw [Fintype.sum_unique]; rfl))
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g' _ => ?_
  rw [hsum]
  simp only [hJ, hC, mul_ite, ite_mul, mul_one, one_mul, zero_mul, mul_zero]
  rw [Finset.sum_eq_single m (fun a _ ha => Finset.sum_eq_zero fun c _ => by
    by_cases hac : a = c
    · subst hac; simp [Ne.symm ha]
    · simp [hac]) (by simp)]
  simp

/-- **The cup of `V Vᵛ` cut at the place is not zero.** -/
theorem cutCupTF_ones_ne (hpc : IsPlace M bundleSort pc) :
    (junctionAction (shoreKindCharts M) bundleSort [true] [false] pc * cupMap' (shoreFamily M) bundleSort) *ᵥ
      (fun _ => (1 : ℂ)) ≠ 0 := by
  obtain ⟨⟨x₀, -⟩⟩ := M.nonemptyS
  have h1 := sum_adjRight_place_coords hpc true x₀ x₀
  simp only [ite_true] at h1
  intro h0
  have e : ∀ g : G, ∑ g' : G, adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc
      (g, ((x₀, ()) : strType q [true])) (g', ((x₀, ()) : strType q [true])) = 0 := by
    intro g
    rw [← cutCupTF_ones_apply, h0, Pi.zero_apply]
  simp only [e, Finset.sum_const_zero] at h1
  exact zero_ne_one h1

/-- **The cup of `V Vᵛ` cut at an element at the second numbers, at the unit**, is the cut cup at the element, at the
unit, inserted at the second numbers. -/
theorem cutCupTF_secondIns_ones (η : G → ℂ) :
    (junctionAction (shoreKindCharts M) (CodeFamily.appendSort bundleSort bundleSort) [true] [false]
        (fun Z => η ((shoreFamily M).tupSplit bundleSort bundleSort Z).2) *
        cupMap' (shoreFamily M) (CodeFamily.appendSort bundleSort bundleSort)) *ᵥ (fun _ => (1 : ℂ)) =
      secondIns bundleSort (strType q [true, false]) *ᵥ
        ((junctionAction (shoreKindCharts M) bundleSort [true] [false] η * cupMap' (shoreFamily M) bundleSort) *ᵥ
          fun _ => (1 : ℂ)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cupMap', cupMap', insertVec_secondIns_ones]
  exact junctionAt_secondIns_mulVec (shoreKindCharts M) bundleSort [true] [false] rfl η _

/-- **The realised units at the second numbers beside the cut cup of `V Vᵛ`, at the unit.** -/
theorem secondUnitsTF_ones (k : ℕ) :
    concatMaps (M := M) (sort := bundleSort4)
        (realUnitPow M bundleSort4 (pairBraid M *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort pc) k)
        (junctionAction (shoreKindCharts M) bundleSort4 [true] [false]
            (pairBraid M *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort pc) *
          cupMap' (shoreFamily M) bundleSort4) *ᵥ (fun _ => (1 : ℂ)) =
      secondIns bundleSort (strType q (realPow k ++ [true, false])) *ᵥ
        (concatMaps (M := M) (sort := bundleSort) (realUnitPow M bundleSort pc k)
          (junctionAction (shoreKindCharts M) bundleSort [true] [false] pc * cupMap' (shoreFamily M) bundleSort) *ᵥ
            fun _ => (1 : ℂ)) := by
  rw [pairPlace₂_eq]
  exact concatMaps_secondIns_ones M _ _ _ _ (realUnitPow_secondIns_ones M pc k) (cutCupTF_secondIns_ones M pc)

/-- **The cut cup of `V Vᵛ` at the second numbers, at the unit.** -/
theorem secondCupTF_ones :
    (junctionAction (shoreKindCharts M) bundleSort4 [true] [false]
          (pairBraid M *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort pc) *
        cupMap' (shoreFamily M) bundleSort4) *ᵥ (fun _ => (1 : ℂ)) =
      secondIns bundleSort (strType q [true, false]) *ᵥ
        ((junctionAction (shoreKindCharts M) bundleSort [true] [false] pc * cupMap' (shoreFamily M) bundleSort) *ᵥ
          fun _ => (1 : ℂ)) := by
  rw [pairPlace₂_eq]
  exact cutCupTF_secondIns_ones M pc

end Shore

section Bundle

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)
  (ι : Matrix (stringWire d (pairWord true)) B.X.Xo ℂ)
  (hι : ∀ c, CommutesPass (objCodePass M xfer roots conj keep positive d B c)
    ((wordCarrier M d (pairWord true)).pass c) ι)

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "G₄" => CodeFamily.Tup (shoreFamily M) bundleSort4

/-- The anchor at the second numbers for `V Vᵛ`: the realised units of the place at the second numbers, beside the cup
of `V Vᵛ` cut by that place. -/
abbrev secondAnchorTF (k : ℕ) : Matrix (G₄ × strType q (realPow k ++ [true, false])) G₄ ℂ :=
  concatMaps (M := M) (sort := bundleSort4) (realUnitPow M bundleSort4 (pairBraid M *ᵥ
      (shoreFamily M).appendedConst bundleSort bundleSort pc) k)
    (junctionAction (shoreKindCharts M) bundleSort4 [true] [false]
      (pairBraid M *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort pc) * cupMap' (shoreFamily M) bundleSort4)

/-- The cup of `V Vᵛ` cut at the place, at the second numbers. -/
abbrev secondCupTF : Matrix (G₄ × strType q [true, false]) G₄ ℂ :=
  junctionAction (shoreKindCharts M) bundleSort4 [true] [false]
    (pairBraid M *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort pc) * cupMap' (shoreFamily M) bundleSort4

include lxfer hι in
/-- **Lemma 15.68 for `J′ = J̄`, the anchor rule** ((L5)): if the action `f′` of a bundle through the conjugate hats between
strings of legs is realisable and carries the product `𝗎 ⊗_𝒪 c` of the realised units with the cut cup `c` of `V Vᵛ` to
a nonzero multiple of `c`, then every multiple of `f′`, read at the second numbers, and its adjoint are carried by the
lift of every bundle at the first numbers, anchored at the realised units of the place at the second numbers beside
the cut cup. -/
theorem secondActConj_anchorRule_of
    (B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc)
    (hre : (shoreKindCharts M).Realisable bundleSort (realPow (wordLen B.X.word) ++ [true, false]) [true, false]
      (secondActRawConj M xfer roots conj keep positive d hpc B ι))
    (κ : ℂ) (hκ : κ ≠ 0)
    (hF0 : secondActRawConj M xfer roots conj keep positive d hpc B ι *
        concatMaps (M := M) (sort := bundleSort) (T₂ := [true, false])
          (realUnitPow M bundleSort pc (wordLen B.X.word))
          (junctionAction (shoreKindCharts M) bundleSort [true] [false] pc * cupMap' (shoreFamily M) bundleSort) =
        κ • (junctionAction (shoreKindCharts M) bundleSort [true] [false] pc * cupMap' (shoreFamily M) bundleSort))
    (t : ℂ) :
    anchorRule (BundleData.first M xfer roots conj keep positive d B')
        (realPow (wordLen B.X.word) ++ [true, false]) [true, false]
        (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier (realPow (wordLen B.X.word) ++ [true, false]))
          ((shoreKindCharts M).strCarrier [true, false])
          (t • secondActRawConj M xfer roots conj keep positive d hpc B ι)) ∧
      anchorRule (BundleData.first M xfer roots conj keep positive d B') [true, false]
        (realPow (wordLen B.X.word) ++ [true, false])
        (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier (realPow (wordLen B.X.word) ++ [true, false]))
          ((shoreKindCharts M).strCarrier [true, false])
          (t • secondActRawConj M xfer roots conj keep positive d hpc B ι))ᴴ := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hcR := secondActRawConj_hom M xfer roots conj keep positive d lxfer hpc B ι hι
  have hact := secondActRawConj_actsCommute M xfer roots conj keep positive d lxfer hpc B ι
  have hact₂ := pairHat_actsCommute hM hact hcR
  have hre₂ := pairHat_realisable xfer positive hre
  have hP₂ := pairPlace₂ M hpc
  have hP₁ := pairPlace₁ M hpc
  have hcen := (isPlace_facts hP₂).2.2
  have hRCP := realisableCentralProjection_place M xfer roots conj keep positive hP₂
  set k := wordLen B.X.word with hk
  set p₂ := pairBraid M *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort pc with hp₂
  have hgl₁ : ∀ η, realUnitPow M bundleSort4 p₂ k * listLeft (shoreFamily M) bundleSort4 η =
      adjLeft (shoreFamily M) bundleSort4 η * realUnitPow M bundleSort4 p₂ k := realUnitPow_listLeft _ k
  have hgr₁ : ∀ η, realUnitPow M bundleSort4 p₂ k * listRight (shoreFamily M) bundleSort4 η =
      adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier (realPow k)) η *
        realUnitPow M bundleSort4 p₂ k := realUnitPow_listRight _ hcen k
  have hgl₂ : ∀ η, secondCupTF M (pc := pc) * listLeft (shoreFamily M) bundleSort4 η =
      adjLeft (shoreFamily M) bundleSort4 η * secondCupTF M (pc := pc) := by
    intro η
    rw [secondCupTF, Matrix.mul_assoc, cupMap', insertVec_adjLeft, ← Matrix.mul_assoc, junctionAction_adjLeft_comm,
      Matrix.mul_assoc]
  have hgr₂ : ∀ η, secondCupTF M (pc := pc) * listRight (shoreFamily M) bundleSort4 η =
      adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier [true, false]) η *
        secondCupTF M (pc := pc) := by
    intro η
    rw [secondCupTF, Matrix.mul_assoc, cupMap'_listRight, ← Matrix.mul_assoc]
    erw [junctionAction_adjRight_comm [true] [false] _ hcen η]
    rw [Matrix.mul_assoc]
    rfl
  have hgl : ∀ η, secondAnchorTF M (pc := pc) k * listLeft (shoreFamily M) bundleSort4 η =
      adjLeft (shoreFamily M) bundleSort4 η * secondAnchorTF M (pc := pc) k :=
    fun η => concatMaps_listLeft _ _ hgl₁ η
  have hgr : ∀ η, secondAnchorTF M (pc := pc) k * listRight (shoreFamily M) bundleSort4 η =
      adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier (realPow k ++ [true, false])) η *
        secondAnchorTF M (pc := pc) k :=
    fun η => concatMaps_listRight _ _ hgr₁ hgl₂ hgr₂ η
  have hPC := Corner.bothSides_placesCups M lxfer xfer roots conj keep positive d hP₁
    (BundleData.first M xfer roots conj keep positive d B')
  have hcupP : LiftPassesUnchanged (BundleData.first M xfer roots conj keep positive d B') [true, false]
      (secondCupTF M (pc := pc)) :=
    passes_of_relRule _ (hPC.2.1 _ hRCP [true] [false]) hPC.2.2.2.1
  have hR0 := liftPassage_empty_of_place hP₁ (BundleData.first M xfer roots conj keep positive d B')
  have hL1 := rule_L1_shore xfer conj keep hP₁
    (Corner.finePasses39_bothSides M xfer roots conj keep positive d
      (Corner.pair_hR M xfer roots conj keep positive) (Corner.pair_hC M xfer roots conj keep positive) bundleSort4 hP₁)
    (BundleData.first M xfer roots conj keep positive d B')
  have hU := realUnitPow_passed_holds M xfer roots conj keep positive d lxfer
    (Corner.pair_hR M xfer roots conj keep positive) (Corner.pair_hC M xfer roots conj keep positive) hP₂ hP₁
    (BundleData.first M xfer roots conj keep positive d B') k
  have hp1 := passes_concat _ hL1 hR0 _ _ hgl₁ hgr₁ hgl₂ hU hcupP
  have hval : pairHat bundleSort (secondActRawConj M xfer roots conj keep positive d hpc B ι) *
      secondAnchorTF M (pc := pc) k = κ • secondCupTF M (pc := pc) := by
    refine eq_of_adjLeft_ones (F := shoreFamily M) (sort := bundleSort4) _ _ (fun η => ?_) (fun η => ?_) ?_
    · rw [Matrix.mul_assoc, hgl, ← Matrix.mul_assoc, (hact₂ η).1, Matrix.mul_assoc]
    · rw [Matrix.smul_mul, hgl₂, Matrix.mul_smul]
    · show _ *ᵥ (fun _ => (1 : ℂ)) = _ *ᵥ (fun _ => (1 : ℂ))
      rw [← Matrix.mulVec_mulVec, secondUnitsTF_ones, Matrix.mulVec_mulVec, pairHat_secondIns, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec (fun _ => (1 : ℂ)) (secondActRawConj M xfer roots conj keep positive d hpc B ι), hF0,
        Matrix.smul_mulVec, Matrix.mulVec_smul, ← secondCupTF_ones, Matrix.smul_mulVec]
  have hne : secondCupTF M (pc := pc) ≠ 0 := by
    intro h0
    apply cutCupTF_ones_ne M hpc
    funext ⟨g, y⟩
    have e := congrArg (fun v => v ((shoreFamily M).tupJoin bundleSort bundleSort g g, y))
      (congrArg (· *ᵥ (fun _ => (1 : ℂ))) h0)
    simp only [Matrix.zero_mulVec, Pi.zero_apply] at e
    rw [secondCupTF_ones, secondIns_mulVec_apply, (shoreFamily M).tupSplit_tupJoin] at e
    exact e
  have hp2 : LiftPassesUnchanged (BundleData.first M xfer roots conj keep positive d B') [true, false]
      (pairHat bundleSort (secondActRawConj M xfer roots conj keep positive d hpc B ι) * secondAnchorTF M (pc := pc) k) := by
    rw [hval]; exact passes_smul _ hcupP κ
  have hne₂ : pairHat bundleSort (secondActRawConj M xfer roots conj keep positive d hpc B ι) *
      secondAnchorTF M (pc := pc) k ≠ 0 := by
    rw [hval]; exact smul_ne_zero hκ hne
  have L5 := Corner.bothSides_rule_L5 M lxfer xfer roots conj keep positive d hP₁
    (BundleData.first M xfer roots conj keep positive d B') _ [true, false]
    (pairHat bundleSort (secondActRawConj M xfer roots conj keep positive d hpc B ι)) (secondAnchorTF M (pc := pc) k)
    hre₂ hact₂ hgl hgr hne₂ hp1 hp2
  have hS : secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier (realPow k ++ [true, false]))
      ((shoreKindCharts M).strCarrier [true, false]) (t • secondActRawConj M xfer roots conj keep positive d hpc B ι) =
      t • pairHat bundleSort (secondActRawConj M xfer roots conj keep positive d hpc B ι) := by
    rw [secondNumbersMap_eq_pairHat bundleSort _ _ _ (CodeFamily.Carrier.Hom.smul t hcR), pairHat_const_smul]
  rw [hS, Matrix.conjTranspose_smul]
  exact ⟨anchorRule_smul _ L5.1 _, anchorRule_smul _ L5.2 _⟩

end Bundle

end SymPlGH.Paper.Section15Steps

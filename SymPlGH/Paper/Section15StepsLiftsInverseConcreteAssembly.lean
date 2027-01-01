module

public import SymPlGH.Paper.Section15StepsLiftsInverseConcrete
public import SymPlGH.Paper.Section15StepsLiftsRangeRealisationsCore
public import SymPlGH.Paper.Section15StepsLiftsCrossSingleReadout
public import SymPlGH.Paper.Section15StepsLiftsProjectionRuleShore

/-!
# Section 15.11, Lemmas 15.48 and 15.49 at the passages of Lemma 15.39, from the lemmas on the lifts

At places `p_c`, `p_{c'}` of a list of numbers of both kinds, with the passages `bothSidesFP` of Lemma 15.39 and the
realisations read out of the strings by the readouts at the places (`placeReadout`, `placeScale`, Lemma 15.46):

* `Corner.bothSides_stringReadout`: the readouts at a place form a family of readouts, when the strings have lifts;
* `Corner.bothSides_liftCross_inverse_of`: **Lemma 15.48**, `c_{Y,X} c_{X,Y} = 1`, from the lifts of Lemma 15.43(iv),
  Lemma 15.46 for the ranges and their passages, the rules (L3), (L5), the lifted units and the realised units passed
  by the lifts of single wires (Lemma 15.52);
* `Corner.bothSides_liftNatural_right_of`: **Lemma 15.49, naturality in the second argument**, from Lemma 15.48;
* `Corner.bothSides_liftYB_of`: **Lemma 15.49, the Yang–Baxter relation**, from the anchor rule for the realised
  passages.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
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
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {N : ℕ} {sort : Fin (N + 1) → Bool}

namespace Corner

variable (hR : CapConcatPasses M (shoreKindCharts M) (listR 1)
    (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) (stringPass M 1 0))
  (hC : CapConcatPasses M (shoreKindCharts M) (listL 1) (p1C M) (colCut M))

/-- **Lemma 15.46 for strings at a place, with the readouts at the place**: when every string has a lift at the
place, the readouts `placeReadout` with the scales `placeScale` form a family of readouts for the passages of
Lemma 15.39. -/
theorem bothSides_stringReadout {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    (hex : ∀ L : List FineLetter, Nonempty (LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) L)) :
    StringReadout (bothSidesFP M xfer roots conj keep positive d sort hpc)
      (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) (placeScale pair) := by
  obtain ⟨hgram, hlam0⟩ := place_legCap_gram hpc
  have hlam : ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast hlam0.ne'
  exact stringReadout_holds xfer roots conj keep positive hpc (bothSidesFP_seedHost M xfer roots conj keep positive d sort hpc)
    hex (fun Y => capRow_realisation_nil xfer positive hpc hgram hlam Y)

include hR hC in
/-- **Lemma 15.48 ((10d) The two passages are inverse to each other)** at the passages of Lemma 15.39: for objects
`X`, `Y` of grade zero lifted at the places `c` and `c'` and the realisations read out of their strings by the
readouts at the places, `c_{Y,X} c_{X,Y} = 1` on `X^♮ ⊗_𝒩 Y^♮`. The inputs are Lemma 15.43(iv) (the lifts exist),
Lemma 15.46 for the ranges of projections on strings and the passages of their lifts read through the realisations,
the rules (L3) and (L5) for the lifts of objects of grade zero, the lifted units of the lifts of strings, and
Lemma 15.52 (the lift of a single wire passes the realised units of every place). -/
theorem bothSides_liftCross_inverse_of (lxfer : LocalToFine D period M.X hl hr)
    (hexL : ∀ {p : (shoreFamily M).Tup sort → ℂ} (hp : IsPlace M sort p),
      (∀ X : GradeZeroRange M d sort p (fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T)),
        Nonempty (Lifted X)) ∧
      ∀ L : List FineLetter, Nonempty (LiftedString (M := M) (d := d) (sort := sort) (pc := p)
        (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T)) L))
    (hrng : ∀ {p : (shoreFamily M).Tup sort → ℂ} (hp : IsPlace M sort p)
      {X : GradeZeroRange M d sort p (fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T))}
      (Y : Lifted X) (Yw : LiftedString (M := M) (d := d) (sort := sort) (pc := p)
        (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T)) X.word)
      (il : Matrix Yw.Λ.L Y.Λ.L ℂ),
      realisation_range_statement (bothSidesFP M xfer roots conj keep positive d sort hp) Y Yw il
        (placeReadout M d sort p (bothSidesFP M xfer roots conj keep positive d sort hp)) (placeScale pair))
    (hPR : ∀ {p : (shoreFamily M).Tup sort → ℂ} (hp : IsPlace M sort p)
      {X : GradeZeroRange M d sort p (fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T))}
      (Y : Lifted X),
      PassagesRealised Y (wordLen X.word)
        (realOf (placeReadout M d sort p (bothSidesFP M xfer roots conj keep positive d sort hp)) Y)
        (placeScale pair X.word))
    (hL35 : ∀ {p : (shoreFamily M).Tup sort → ℂ} (hp : IsPlace M sort p)
      {X : GradeZeroRange M d sort p (fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T))}
      (Y : Lifted X), rule_L3 Y (bothSidesFP M xfer roots conj keep positive d sort hp) ∧ rule_L5 Y)
    (hLU : ∀ {p : (shoreFamily M).Tup sort → ℂ} (hp : IsPlace M sort p) {L : List FineLetter}
      (Yw : LiftedString (M := M) (d := d) (sort := sort) (pc := p)
        (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T)) L),
      ∃ u, IsLiftedVector Yw (fun _ => 1) u)
    (hUP : ∀ {p p' : (shoreFamily M).Tup sort → ℂ} (hp : IsPlace M sort p) (hp' : IsPlace M sort p') (b : Bool)
      (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := p)
        (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T)) [(b, false)]) (n : ℕ),
      LiftPassesUnchanged Pw (realPow n) (realUnitPow M sort p' n))
    {pc pc' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (hpc' : IsPlace M sort pc')
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    {X' : GradeZeroRange M d sort pc' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T))}
    (Y₁ : Lifted X) (Y₂ : Lifted X') :
    liftCross_inverse_statement (bothSidesFP M xfer roots conj keep positive d sort hpc)
      (bothSidesFP M xfer roots conj keep positive d sort hpc') Y₁ Y₂
      (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc))
      (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc'))
      (placeScale pair) (placeScale pair) := by
  have hper : 0 < period := Nat.pos_of_neZero period
  have h39 := finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc
  have h39' := finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc'
  have hSH := bothSidesFP_seedHost M xfer roots conj keep positive d sort hpc
  have hSH' := bothSidesFP_seedHost M xfer roots conj keep positive d sort hpc'
  -- the lifts of the strings at the two places, and of the part of grade zero of the string of `X'`
  let Ys := fun L : List FineLetter => ((hexL hpc).2 L).some
  let Ys' := fun L : List FineLetter => ((hexL hpc').2 L).some
  let Yp : Lifted (partRange X') := ((hexL hpc').1 (partRange X')).some
  obtain ⟨hunique, hadj, hcomp⟩ := stringLift_maps hpc h39 Ys
  have hprod : ∀ L L', ∃ U, IsProductLift (Ys L) (Ys L') (Ys (L ++ L')) (stringJuxt d L L') U :=
    fun L L' => rule_L2_product_string hpc L L' (Ys L) (Ys L') (Ys (L ++ L'))
  have hul : ∀ b, ∃ u, IsLiftedVector (Ys [(b, false)]) (fun _ => 1) u := fun b => hLU hpc (Ys [(b, false)])
  have hR0 : ∀ b, liftPassage_empty_statement (Ys [(b, false)]) := fun b => liftPassage_empty_of_place hpc _
  have hpadR := fun b => placeReadout_letter_paddingsRealised M xfer roots conj keep d sort positive hpc b
    (Ys [(b, false)])
  have hL4₁ : rule_L4 Y₁ := rule_L4_shore lxfer xfer roots conj keep positive hpc Y₁
  obtain ⟨il, hil⟩ := isLiftOf_incl_exists xfer conj keep hpc Y₁ (Ys X.word)
  have hL1p : rule_L1 Yp := bothSides_rule_L1 M xfer roots conj keep positive d hR hC hpc' Yp
  have hL4p : rule_L4 Yp := rule_L4_shore lxfer xfer roots conj keep positive hpc' Yp
  have hL2 : rule_L2 Y₂ Yp := bothSides_rule_L2 M xfer roots conj keep positive d hR hC hpc' Y₂ Yp
  have hL2' : rule_L2 Y₂ Y₂ := bothSides_rule_L2 M xfer roots conj keep positive d hR hC hpc' Y₂ Y₂
  obtain ⟨ilp, hilp⟩ := isLiftOf_incl_exists xfer conj keep hpc' Yp (Ys' X'.word)
  obtain ⟨il₂, hil₂⟩ := isLiftOf_incl_exists xfer conj keep hpc' Y₂ (Ys' X'.word)
  have huYp : ∃ uY, IsLiftedVector Yp ((partRange X').inclᴴ *ᵥ fun _ => 1) uY := by
    obtain ⟨u, hu⟩ := hLU hpc' (Ys' X'.word)
    exact ⟨ilpᴴ * u, liftedVector_of_lift (isLiftOf_adjoint hpc' hilp) hu⟩
  obtain ⟨hL3p, hL5p⟩ := hL35 hpc' Yp
  have hsingle : ∀ b U μl ul, liftCross_single_statement Yp b (Ys [(b, false)]) (Ys [(b, false), (b, false)]) U μl ul
      (realOfString (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc))
        (Ys [(b, false)])) (placeScale pair [(b, false)]) :=
    fun b U μl ul => liftCross_single_readout M xfer roots conj keep d positive hper hpc hpc' h39' hSH'.1 Yp
      hL1p hL3p hL4p hL5p (liftPassage_empty_of_place hpc' Yp) b (Ys [(b, false)]) (Ys [(b, false), (b, false)])
      U μl ul _ _
  exact liftCross_inverse M xfer roots conj keep sort positive lxfer hSH Ys hprod hunique hadj hcomp hul hR0 hpadR
    Y₁ hL4₁ il hil (hrng hpc Y₁ (Ys X.word) il) Y₂ Yp hL1p hL4p hL2 hL2' Ys' ilp hilp (hrng hpc' Yp (Ys' X'.word) ilp)
    il₂ hil₂ (hrng hpc' Y₂ (Ys' X'.word) il₂) huYp (hPR hpc' Yp) hsingle
    (fun b => hUP hpc hpc' b (Ys [(b, false)]) (wordLen X'.word))

include hR hC in
/-- **Lemma 15.49 ((10e)), naturality in the second argument**, at the passages of Lemma 15.39: for a map
`f : X → X₁` of `𝔉₀`, `c_{Y,X₁} (1 ⊗ f^♮) = (f^♮ ⊗ 1) c_{Y,X}`, the realisations read out of the strings by the
readouts at the places; from Lemma 15.48 for the pairs `(X₁, Y)` and `(Y, X)` (with the same inputs as
`bothSides_liftCross_inverse_of`). -/
theorem bothSides_liftNatural_right_of (lxfer : LocalToFine D period M.X hl hr)
    (hexL : ∀ {p : (shoreFamily M).Tup sort → ℂ} (hp : IsPlace M sort p),
      (∀ X : GradeZeroRange M d sort p (fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T)),
        Nonempty (Lifted X)) ∧
      ∀ L : List FineLetter, Nonempty (LiftedString (M := M) (d := d) (sort := sort) (pc := p)
        (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T)) L))
    (hrng : ∀ {p : (shoreFamily M).Tup sort → ℂ} (hp : IsPlace M sort p)
      {X : GradeZeroRange M d sort p (fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T))}
      (Y : Lifted X) (Yw : LiftedString (M := M) (d := d) (sort := sort) (pc := p)
        (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T)) X.word)
      (il : Matrix Yw.Λ.L Y.Λ.L ℂ),
      realisation_range_statement (bothSidesFP M xfer roots conj keep positive d sort hp) Y Yw il
        (placeReadout M d sort p (bothSidesFP M xfer roots conj keep positive d sort hp)) (placeScale pair))
    (hPR : ∀ {p : (shoreFamily M).Tup sort → ℂ} (hp : IsPlace M sort p)
      {X : GradeZeroRange M d sort p (fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T))}
      (Y : Lifted X),
      PassagesRealised Y (wordLen X.word)
        (realOf (placeReadout M d sort p (bothSidesFP M xfer roots conj keep positive d sort hp)) Y)
        (placeScale pair X.word))
    (hL35 : ∀ {p : (shoreFamily M).Tup sort → ℂ} (hp : IsPlace M sort p)
      {X : GradeZeroRange M d sort p (fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T))}
      (Y : Lifted X), rule_L3 Y (bothSidesFP M xfer roots conj keep positive d sort hp) ∧ rule_L5 Y)
    (hLU : ∀ {p : (shoreFamily M).Tup sort → ℂ} (hp : IsPlace M sort p) {L : List FineLetter}
      (Yw : LiftedString (M := M) (d := d) (sort := sort) (pc := p)
        (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T)) L),
      ∃ u, IsLiftedVector Yw (fun _ => 1) u)
    (hUP : ∀ {p p' : (shoreFamily M).Tup sort → ℂ} (hp : IsPlace M sort p) (hp' : IsPlace M sort p') (b : Bool)
      (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := p)
        (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hp (padded T)) [(b, false)]) (n : ℕ),
      LiftPassesUnchanged Pw (realPow n) (realUnitPow M sort p' n))
    {pc pc' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (hpc' : IsPlace M sort pc')
    {X X₁ : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    {X' : GradeZeroRange M d sort pc' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T))}
    (Y : Lifted X) (Y₁ : Lifted X₁) (Y₂ : Lifted X') :
    liftCross_natural_right_statement (bothSidesFP M xfer roots conj keep positive d sort hpc)
      (bothSidesFP M xfer roots conj keep positive d sort hpc') Y Y₁ Y₂
      (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) (placeScale pair) := by
  let Ys := fun L : List FineLetter => ((hexL hpc).2 L).some
  obtain ⟨il, hil⟩ := isLiftOf_incl_exists xfer conj keep hpc Y (Ys X.word)
  obtain ⟨il₁, hil₁⟩ := isLiftOf_incl_exists xfer conj keep hpc Y₁ (Ys X₁.word)
  exact liftCross_natural_right Y Y₁ Y₂
    (bothSides_stringReadout M xfer roots conj keep positive d hpc' (hexL hpc').2)
    (bothSides_rule_L2 M xfer roots conj keep positive d hR hC hpc Y Y₁)
    (rule_L4_shore lxfer xfer roots conj keep positive hpc' Y₂) Ys il hil (hrng hpc Y (Ys X.word) il) il₁ hil₁
    (hrng hpc Y₁ (Ys X₁.word) il₁)
    (bothSides_liftCross_inverse_of M xfer roots conj keep positive d hR hC lxfer hexL hrng hPR hL35 hLU hUP hpc hpc'
      Y₁ Y₂)
    (bothSides_liftCross_inverse_of M xfer roots conj keep positive d hR hC lxfer hexL hrng hPR hL35 hLU hUP hpc' hpc
      Y₂ Y)

include hR hC in
/-- **Lemma 15.49 ((10e)), the Yang–Baxter relation** (15.liftyb), at the passages of Lemma 15.39: for the lift `Y`
of an object of grade zero at `c`, the lift `Y₂` of an object at `c'` with the realisation read out of its string
by the readouts at `c'`, and every string `T` of legs,
`(R^{c'}_{Y₂,T} ⊗ 1)(1 ⊗ R^c_{Y,T})(c ⊗ 1) = (1 ⊗ c)(R^c_{Y,T} ⊗ 1)(1 ⊗ R^{c'}_{Y₂,T})`, from the anchor rule (L5)
for the realised passages of `Y₂`. -/
theorem bothSides_liftYB_of (lxfer : LocalToFine D period M.X hl hr)
    {pc pc' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (hpc' : IsPlace M sort pc')
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    {X' : GradeZeroRange M d sort pc' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T))}
    (Y : Lifted X) (Y₂ : Lifted X')
    (hanc : ∀ T : List Bool, anchorRule Y (realPow (wordLen X'.word) ++ T) (T ++ realPow (wordLen X'.word))
      (realisedPassage Y₂ (realOf (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc'))
        Y₂) (placeScale pair X'.word) T)) :
    liftCross_yb_statement Y Y₂ (wordLen X'.word)
      (realOf (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
      (placeScale pair X'.word) :=
  liftCross_yb_of_rules Y Y₂ _ _ _ hpc (bothSides_rule_L1 M xfer roots conj keep positive d hR hC hpc Y)
    (rule_L4_shore lxfer xfer roots conj keep positive hpc Y) hanc

end Corner

end SymPlGH.Paper.Section15Steps

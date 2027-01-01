module

public import SymPlGH.Paper.Section15StepsLiftsYBConcrete
public import SymPlGH.Paper.Section15StepsLiftsCupsPass
public import SymPlGH.Paper.Section15StepsLiftsCrossStatements
public import SymPlGH.Paper.Section15StepsLiftsCrossSingleReadout
public import SymPlGH.Paper.Section15StepsAssemblyWireCross
public import SymPlGH.Paper.Section15StepsLiftsRealUnitPassed
public import SymPlGH.Paper.Section15StepsLiftsContractionRows
public import SymPlGH.Paper.Section15StepsLiftsContractionColumnPlace

/-!
# Section 15.11, the rules (L1)–(L5) and Lemmas 15.45–15.54 at the passages of Lemma 15.39

At a place `p_c` of a list of numbers of both kinds, for the passages `bothSidesFP` of Lemma 15.39 and, where a
realisation enters, the realisations read out of the strings by the readouts at the places (Lemma 15.46):

* `Corner.bothSides_capConcat_rows`, `Corner.bothSides_capConcat_cols`: the contraction at one number passes the
  passages of the fine classes of rows and of columns (Lemma 15.42);
* `Corner.bothSides_rules`: **the rules (L1)–(L5)** (Lemma 15.43) for the lifts of the objects of grade zero;
* `Corner.bothSides_placesCups`: **Lemma 15.45 ((10a) Places and cups pass every lift)**;
* `Corner.bothSides_realisations`: **Lemma 15.46 ((10b) Realisations)**;
* `Corner.bothSides_liftCross`, `Corner.bothSides_liftCross_single`: **Lemma 15.47 ((10c) The passage of one lift
  through another)**, and its second part for the lift of a single wire;
* `Corner.bothSides_liftCross_inverse_holds`: **Lemma 15.48 ((10d))**;
* `Corner.bothSides_naturality_yb`: **Lemma 15.49 ((10e) Naturality and the Yang–Baxter relation)**;
* `Corner.bothSides_everyPlace`: **Lemma 15.51 ((10g) Every place survives)**;
* `Corner.bothSides_capsUncut_holds`: **Lemma 15.52 ((10h) The caps of a leg, uncut)**;
* `Corner.bothSides_rangeRule`: **Lemma 15.53 ((10i) The range rule for a single wire)**;
* `Corner.bothSides_wireCross_holds`: **Lemma 15.54 ((10j) One single-wire lift passes another)**.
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

include xfer roots conj keep positive in
/-- **The contraction at one number passes the passages of the fine classes of rows** (Lemma 15.42). -/
theorem bothSides_capConcat_rows : CapConcatPasses M (shoreKindCharts M) (listR 1)
    (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) (stringPass M 1 0) :=
  stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)

include xfer roots conj keep positive in
/-- **The contraction at one number passes the passages of the fine classes of columns** (Lemma 15.42). -/
theorem bothSides_capConcat_cols : CapConcatPasses M (shoreKindCharts M) (listL 1) (p1C M) (colCut M) :=
  colCut_capConcat_place M xfer roots conj keep positive

variable {N : ℕ} {sort : Fin (N + 1) → Bool}

include lxfer in
/-- **The rules (L1)–(L5)** (Lemma 15.43) at the passages of Lemma 15.39: for the lifts `X^♮`, `X'^♮` of two objects
of grade zero at a place `c`, the passage of `X^♮` through a concatenation is made letter by letter (L1); the lifted
maps commute with the passages through every string of legs (L2); the own place (L3); the projection rule (L4); the
anchor rule (L5). -/
theorem bothSides_rules {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    {X X' : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    (Y : Lifted X) (Y' : Lifted X') :
    rule_L1 Y ∧ rule_L2 Y Y' ∧ rule_L3 Y (bothSidesFP M xfer roots conj keep positive d sort hpc) ∧ rule_L4 Y ∧
      rule_L5 Y :=
  ⟨bothSides_rule_L1 M xfer roots conj keep positive d (bothSides_capConcat_rows M xfer roots conj keep positive)
      (bothSides_capConcat_cols M xfer roots conj keep positive) hpc Y,
    bothSides_rule_L2 M xfer roots conj keep positive d (bothSides_capConcat_rows M xfer roots conj keep positive)
      (bothSides_capConcat_cols M xfer roots conj keep positive) hpc Y Y',
    bothSides_rule_L3 M lxfer xfer roots conj keep positive d hpc Y,
    rule_L4_shore lxfer xfer roots conj keep positive hpc Y,
    bothSides_rule_L5 M lxfer xfer roots conj keep positive d hpc Y⟩

include lxfer in
/-- **Lemma 15.45 ((10a) Places and cups pass every lift)** at the passages of Lemma 15.39: for the lift `X^♮` of an
object of grade zero at a place `c`, every realisable central projection of the list algebra acts in the same way from
the left and from the right on `X^♮`, so `R_{X,T}` commutes with its action at every junction of `T`; and the lift
passes the two cups of a leg, with no junction cut, and their adjoint caps. -/
theorem bothSides_placesCups {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    (Y : Lifted X) : places_cups_statement Y := by
  obtain ⟨hL1, -, hL3, hL4, hL5⟩ := bothSides_rules M lxfer xfer roots conj keep positive d hpc Y Y
  exact places_cups Y (bothSidesFP M xfer roots conj keep positive d sort hpc) hL1 hL3 hL4 hL5
    (liftPassage_empty_of_place hpc Y) (realisableCentralProjection_place M xfer roots conj keep positive hpc)
    (bothSidesFP_seedHost M xfer roots conj keep positive d sort hpc).1 xfer positive
    (Nat.pos_of_ne_zero (NeZero.ne period)) conj keep

include lxfer in
/-- **Lemma 15.46 ((10b) Realisations)** at the passages of Lemma 15.39, with the readouts `J` at the place `c` and
their scales `ν` (`placeReadout`, `placeScale`): the lift of every string of fine classes has the realisation read out
of its string, a realisable map that commutes with the two actions with `ρ^* ρ = ν > 0`, carrying the lifted unit to a
positive multiple of the product of the realised units, multiplicative under juxtaposition; the lift of an object of
grade zero that is the range of a projection on a string has the realisation `ρ_X = ρ_{string} i^♮`, a realisation of
its lift which carries its lifted unit to a positive multiple of the product of the realised units; and the lift of
every object of grade zero, at every place `c'`, passes the realised unit `𝗎_c` unchanged. -/
theorem bothSides_realisations {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    StringReadout (bothSidesFP M xfer roots conj keep positive d sort hpc)
        (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) (placeScale pair) ∧
      (∀ {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
        (Y : Lifted X) (Yw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
          (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) X.word)
        (il : Matrix Yw.Λ.L Y.Λ.L ℂ), IsLiftOf Y Yw X.incl il →
        realOf (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) Y =
            realOfString (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) Yw * il ∧
          IsUnitRealisation Y (X.inclᴴ *ᵥ fun _ => 1) (wordLen X.word)
            (realOf (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) Y)
            (placeScale pair X.word) ∧
          ((((X.incl * X.inclᴴ) *ᵥ fun _ => 1) = fun _ => 1) →
            ∀ u : Matrix Y.Λ.L ((shoreFamily M).Tup sort) ℂ, IsLiftedVector Y (X.inclᴴ *ᵥ fun _ => 1) u →
              ∃ c : ℝ, 0 < c ∧
                realOf (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) Y * u =
                  (c : ℂ) • realUnitPow M sort pc (wordLen X.word))) ∧
      realUnit_passed_statement M xfer roots conj keep positive d sort pc := by
  have hR := bothSides_capConcat_rows M xfer roots conj keep positive
  have hC := bothSides_capConcat_cols M xfer roots conj keep positive
  have h39 := finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc
  have hex := bothSides_lifts_exist M xfer roots conj keep positive d hR hC hpc
  have hJ := bothSides_stringReadout M xfer roots conj keep positive d hpc hex.2
  refine ⟨hJ, fun {X} Y Yw il hil => ?_, realUnit_passed_holds M xfer roots conj keep positive d lxfer hR hC sort pc⟩
  exact realisation_range_holds M xfer roots conj keep d sort h39 Y Yw il hpc hJ hil

include lxfer in
/-- **Lemma 15.47 ((10c) The passage of one lift through another)** at the passages of Lemma 15.39: for objects `X`,
`Y` of grade zero lifted at places `c` and `c'`, with the realisation `ρ_Y` of the lift of `Y` read out of its string
by the readout at `c'`, `ρ_Y` carries the lifted unit of `Y` to a positive multiple of the realised units, and
`c_{X,Y}` is a unitary from `X^♮ ⊗_𝒩 Y^♮` onto `Y^♮ ⊗_𝒩 X^♮` that commutes with the two actions, with
`R_{X,T_Y} (1 ⊗ ρ_Y) = (ρ_Y ⊗ 1) c_{X,Y}`, and carries both lifted units across. -/
theorem bothSides_liftCross {pc pc' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    (hpc' : IsPlace M sort pc')
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    {X' : GradeZeroRange M d sort pc' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T))}
    (Y₁ : Lifted X) (Y₂ : Lifted X') :
    IsUnitRealisation Y₂ (X'.inclᴴ *ᵥ fun _ => 1) (wordLen X'.word)
        (realOf (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
        (placeScale pair X'.word) ∧
      liftCross_statement Y₁ Y₂ (wordLen X'.word)
        (realOf (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
        (placeScale pair X'.word) := by
  have hR := bothSides_capConcat_rows M xfer roots conj keep positive
  have hC := bothSides_capConcat_cols M xfer roots conj keep positive
  have h39 := finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc
  have hex' := bothSides_lifts_exist M xfer roots conj keep positive d hR hC hpc'
  obtain ⟨Yw⟩ := hex'.2 X'.word
  obtain ⟨il₂, hil₂⟩ := isLiftOf_incl_exists xfer conj keep hpc' Y₂ Yw
  have hrange := (bothSides_realisations M lxfer xfer roots conj keep positive d hpc').2.1 Y₂ Yw il₂ hil₂
  refine ⟨hrange.2.1, ?_⟩
  exact liftCross_statement_of_rules Y₁ Y₂ _ _ _ (rule_L4_shore lxfer xfer roots conj keep positive hpc Y₁)
    (realUnitPow_passed_holds M xfer roots conj keep positive d lxfer hR hC hpc' hpc Y₁ _)
    (fun u₁ hu₁ => liftedVectorPasses_gradeZero xfer conj keep hpc h39 Y₁ _ u₁ hu₁)

include lxfer in
/-- **Lemma 15.47, second part** at the passages of Lemma 15.39: for the lift `Y` of an object of grade zero at a place
`c'` and the lift `P` of a single wire at a place `c`, with the realisation `ρ = J_W A_P` read out of the string, the
passage `u_{Y,P}` is a unitary from `Y^♮ ⊗_𝒩 P` onto `P ⊗_𝒩 Y^♮` that commutes with the two actions, respects the
lifted product and the lifted unit of `P`, and carries the lifted unit of `Y` across. -/
theorem bothSides_liftCross_single {pc pc' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    (hpc' : IsPlace M sort pc')
    {X' : GradeZeroRange M d sort pc' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T))}
    (Y : Lifted X') (b : Bool)
    (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) [(b, false)])
    (P2 : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) [(b, false), (b, false)])
    (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ)
    (ul : Matrix Pw.Λ.L ((shoreFamily M).Tup sort) ℂ) (lam : ℂ) (ν : ℝ) :
    liftCross_single_statement Y b Pw P2 U μl ul
      (realOfString (stringJ M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) lam)
        Pw) ν := by
  have hR := bothSides_capConcat_rows M xfer roots conj keep positive
  have hC := bothSides_capConcat_cols M xfer roots conj keep positive
  obtain ⟨hL1, -, hL3, hL4, hL5⟩ := bothSides_rules M lxfer xfer roots conj keep positive d hpc' Y Y
  exact liftCross_single_readout M xfer roots conj keep d positive (Nat.pos_of_ne_zero (NeZero.ne period)) hpc hpc'
    (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc')
    (bothSidesFP_seedHost M xfer roots conj keep positive d sort hpc').1 Y hL1 hL3 hL4 hL5
    (liftPassage_empty_of_place hpc' Y) b Pw P2 U μl ul lam ν

include lxfer in
/-- **Lemma 15.48 ((10d) The two passages are inverse to each other)** at the passages of Lemma 15.39: for any two
objects `X`, `Y` of grade zero, lifted at any two places `c` and `c'`, with the realisations read out of their strings
by the readouts at the places, `c_{Y,X} c_{X,Y} = 1` on `X^♮ ⊗_𝒩 Y^♮` (15.liftsymm). -/
theorem bothSides_liftCross_inverse_holds {pc pc' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    (hpc' : IsPlace M sort pc')
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    {X' : GradeZeroRange M d sort pc' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T))}
    (Y₁ : Lifted X) (Y₂ : Lifted X') :
    liftCross_inverse_statement (bothSidesFP M xfer roots conj keep positive d sort hpc)
      (bothSidesFP M xfer roots conj keep positive d sort hpc') Y₁ Y₂
      (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc))
      (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc'))
      (placeScale pair) (placeScale pair) :=
  bothSides_liftCross_inverse M xfer roots conj keep positive d (bothSides_capConcat_rows M xfer roots conj keep positive)
    (bothSides_capConcat_cols M xfer roots conj keep positive) lxfer hpc hpc' Y₁ Y₂

include lxfer in
/-- **Lemma 15.49 ((10e) Naturality and the Yang–Baxter relation)** at the passages of Lemma 15.39: for objects of
grade zero lifted at places `c` and `c'`, with the realisations read out of the strings by the readouts at the places,
the passages `c_{X,Y}` commute with the lifts of the maps of `𝔉₀` in either argument, and `c_{X,Y}`, `R^c_{X,T}` and
`R^{c'}_{Y,T}` satisfy the Yang–Baxter relation for every string `T` of legs. -/
theorem bothSides_naturality_yb_core {pc pc' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    (hpc' : IsPlace M sort pc')
    {X X₁ : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    {X' : GradeZeroRange M d sort pc' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T))}
    (Y : Lifted X) (Y₁ : Lifted X₁) (Y₂ : Lifted X') :
    liftCross_natural_statement Y Y₁ Y₂ (wordLen X'.word)
        (realOf (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
        (placeScale pair X'.word) ∧
      liftCross_natural_right_statement (bothSidesFP M xfer roots conj keep positive d sort hpc)
        (bothSidesFP M xfer roots conj keep positive d sort hpc') Y Y₁ Y₂
        (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) (placeScale pair) ∧
      liftCross_yb_statement Y Y₂ (wordLen X'.word)
        (realOf (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
        (placeScale pair X'.word) :=
  bothSides_liftNatural_yb M xfer roots conj keep positive d (bothSides_capConcat_rows M xfer roots conj keep positive)
    (bothSides_capConcat_cols M xfer roots conj keep positive) lxfer hpc hpc' Y Y₁ Y₂

/-- **Lemma 15.51 ((10g) Every place survives)** at the passages of Lemma 15.39: for the lift `D^♮_c` of `F_L` or
`F_R` at a place `c` and every place `c₁`, the action of `p_{c₁}` at the inner junction of the host commutes with the
passage of `D` through the host; `l(p_{c₁}) = r(p_{c₁})` on `D^♮_c`; and `R^c_{D,T}` commutes with the action of
`p_{c₁}` at every junction of every string `T` of legs. -/
theorem bothSides_everyPlace {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (b : Bool)
    (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) [(b, false)]) :
    everyPlace_statement b Pw := by
  have hR := bothSides_capConcat_rows M xfer roots conj keep positive
  have hC := bothSides_capConcat_cols M xfer roots conj keep positive
  exact everyPlace hpc (bothSidesFP_seedHost M xfer roots conj keep positive d sort hpc)
    (bothSides_hostPlacesRows M xfer roots conj keep positive d sort hpc)
    (bothSides_hostPlacesCols M xfer roots conj keep positive d sort hpc) b Pw
    (bothSides_rule_L1_string M xfer roots conj keep positive d hR hC hpc Pw)
    (bothSides_rule_L3_string M xfer roots conj keep positive d hR hC hpc Pw)

/-- **Lemma 15.52 ((10h) The caps of a leg, uncut)** at the passages of Lemma 15.39: the passages have their seeds and
host (Lemma 15.39), and for nonempty strings `S`, `S'` of legs the maps that apply the cap of the leg to the two
letters in the middle, uncut, commute with the passages of `F_L` and `F_R`; so the lift of a single wire at the place
passes the two cups of a leg and their caps, and the realised units `𝗎_{c'}` of all places unchanged. -/
theorem bothSides_capsUncut_holds {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    FinePassesSeedHost M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc) ∧
      capsUncut_statement (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))
        (bothSidesFP M xfer roots conj keep positive d sort hpc) := by
  have hR := bothSides_capConcat_rows M xfer roots conj keep positive
  have hC := bothSides_capConcat_cols M xfer roots conj keep positive
  refine ⟨bothSidesFP_seedHost M xfer roots conj keep positive d sort hpc, ?_⟩
  exact bothSides_capsUncut M xfer roots conj keep positive d hR hC hpc
    (capsUncutRows_of_strip M xfer roots conj keep positive d sort hpc
      (stripPass_capStr_commutes M xfer roots conj keep positive))
    (capsUncutCols_of_strip M xfer roots conj keep positive d sort hpc
      (stripPassC_capStr_commutes M xfer roots conj keep positive))
    (bothSides_hostPlacesRows M xfer roots conj keep positive d sort hpc)
    (bothSides_hostPlacesCols M xfer roots conj keep positive d sort hpc)
    (fun b Pw => bothSides_rule_L3_string M xfer roots conj keep positive d hR hC hpc Pw)

/-- **Lemma 15.53 ((10i) The range rule for a single wire)** at the passages of Lemma 15.39 (15.rangerule). -/
theorem bothSides_rangeRule {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (b : Bool)
    (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) [(b, false)]) :
    rangeRule_statement b Pw :=
  rangeRule_bothSides xfer roots conj keep positive d hpc b Pw

/-- **Lemma 15.54 ((10j) One single-wire lift passes another)** at the passages of Lemma 15.39: for the lift `P` of a
single wire at a place `c` and the lift `Q` of a single wire at a place `c'` with a realisation that carries its lifted
unit to a positive multiple of `𝗎_{c'}`, the compression `c_{P,Q}` is a unitary that commutes with the two actions,
with `R^c_{D,T_Q} (1 ⊗ ρ_Q) = (ρ_Q ⊗ 1) c_{P,Q}`, and (PR1)–(PR4) hold. -/
theorem bothSides_wireCross_holds {pc pc' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    (hpc' : IsPlace M sort pc')
    {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' (padded T)}
    (b b' : Bool)
    (Pw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) [(b, false)])
    (Qw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc') (FP := FP') [(b', false)])
    (ρ : Matrix ((shoreFamily M).Tup sort × strType q (realPow 1)) Qw.Λ.L ℂ) (ν : ℝ) :
    wireCross_statement b b' Pw Qw ρ ν :=
  bothSides_wireCross M xfer roots conj keep positive d (bothSides_capConcat_rows M xfer roots conj keep positive)
    (bothSides_capConcat_cols M xfer roots conj keep positive) hpc hpc'
    (bothSides_capsUncut_holds M xfer roots conj keep positive d hpc).2 b b' Pw Qw ρ ν

end Corner

end SymPlGH.Paper.Section15Steps

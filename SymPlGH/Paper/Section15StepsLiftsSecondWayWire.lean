module

public import SymPlGH.Paper.Section15StepsLiftsSecondWaySeed
public import SymPlGH.Paper.Section15StepsLiftsSecondWayActions
public import SymPlGH.Paper.Section15StepsLiftsSecondWayRealisable
public import SymPlGH.Paper.Section15StepsLiftsSecondWayBraid
public import SymPlGH.Paper.Section15StepsLiftsPaddingsRealisable
public import SymPlGH.Paper.Section15StepsLiftsHostUnitGenerates

/-!
# Section 15.11, Lemma 15.48 ((10d)): the second way is a wire that the fine classes pass

The wire `Z`, realised in the padded string `T_Y⁺` as the range of `Q_Z`, with the second ways `c^Z_D` of the two
fine wires realised in `T_Y⁺` and the transparent vector `ρ_Y⁺ 𝔱`, is a wire that the fine classes pass (7h), in the
form of the range of a projection (`FinePassesOn`).

* `liftedUnit_ne_zero`, `secondSeed_ne`: the realised transparent vector is not zero, the padding with the unit of
  the host being faithful.
* `SecondWayLetter`: the lift of a single wire with its product, unit and realisation, and the passage of `Y` through it.
* `secondWay`: the wire `(Z, Q_Z)` that the fine classes pass.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Seed
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool}
  {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' (padded T)}
  {X' : GradeZeroRange M d sort pc' FP'}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

theorem stringWire_nonempty' : ∀ L : List FineLetter, Nonempty (stringWire d L)
  | [] => ⟨()⟩
  | l :: L => ⟨((FineCodeData.nonempty d l.1).some, (stringWire_nonempty' L).some)⟩

/-- **The lifted unit is not zero** when the object contains the vector `𝟙`. -/
theorem liftedUnit_ne_zero (hpc' : IsPlace M sort pc') (Y : Lifted X') (uY : Matrix Y.Λ.L G ℂ)
    (huY : IsLiftedVector Y (X'.inclᴴ *ᵥ fun _ => 1) uY)
    (h1 : (X'.incl * X'.inclᴴ) *ᵥ (fun _ => 1) = fun _ => 1) [Nonempty Gh] : uY ≠ 0 := by
  haveI := stringWire_nonempty' (d := d) X'.word
  have : Nonempty G := ⟨(‹Nonempty Gh›.some).1⟩
  obtain ⟨-, -, -, lam, hlam, hcap, -⟩ := place_leg_facts M sort hpc'
  refine isLiftedVector_ne_zero Y huY (legHs_ne_zero_of_cap hlam hcap) ?_
  intro hv
  have e2 := h1
  rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero] at e2
  obtain ⟨w⟩ := ‹Nonempty (stringWire d X'.word)›
  have := congrFun e2 w
  simp at this

/-- **The realised transparent vector is not zero** (Lemma 15.48): `𝔱 ≠ 0` by the faithfulness of the padding with
the unit of the host, and `ρ_Y⁺ 𝔱 ≠ 0` as `ρ_Y⁺ (M ⊗ 1 ⊗ H)` is `√ν` times a partial isometry with initial
projection `Π_Z ∋ 𝔱`. -/
theorem secondSeed_ne (hpc : IsPlace M sort pc) (Y : Lifted X') (b : Bool)
    (Pw : LiftedString (FP := FP) [(b, false)]) (P2 : LiftedString (FP := FP) [(b, false), (b, false)])
    (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ)
    (ul : Matrix Pw.Λ.L (CodeFamily.Tup (shoreFamily M) sort) ℂ)
    (ρP : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow 1)) Pw.Λ.L ℂ) (νP : ℝ)
    (hsingle : liftCross_single_statement Y b Pw P2 U μl ul ρP νP)
    (hreal : IsUnitRealisation Pw (fun _ => 1) 1 ρP νP)
    (hprod : IsProductLift Pw Pw P2 (stringJuxt d [(b, false)] [(b, false)]) U)
    (hμ : IsLiftOf P2 Pw (strMul d b) μl) (hul : IsLiftedVector Pw (fun _ => 1) ul)
    (hR0 : liftPassage_empty_statement Pw) (h7 : Transparent (finePassOf (FP []) b) (hostUnit M sort pc))
    (uY : Matrix Y.Λ.L (CodeFamily.Tup (shoreFamily M) sort) ℂ) (huY : IsLiftedVector Y (X'.inclᴴ *ᵥ fun _ => 1) uY)
    (huY0 : uY ≠ 0)
    (n : ℕ) (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ)
    (hρ : IsRealisation Y n ρ ν) :
    secondSeed (pc := pc) Y n ρ uY ≠ 0 := by
  have ht0 : zSeed (pc := pc) Y uY ≠ 0 := by
    intro h0
    apply huY0
    refine hostUnit_padded_faithful M hpc Y.Λ.bim.l Y.Λ.bim.r uY huY.1 ?_
    rw [Matrix.mulVec_mulVec]
    exact h0
  -- `Π_Z 𝔱 = 𝔱`, from the transparency and the column sums
  have hon := secondPassZ_onRange hpc Y b Pw P2 U μl ul ρP νP hsingle hreal hprod hμ hul
  obtain ⟨hu1, hu2, hact, -, -, hYu⟩ := hsingle hreal hprod hμ hul
  have hraw := secondPassRaw_transparent hpc Y Pw (liftCross Y Pw 1 ρP νP) uY hu1 hu2 (fun η => (hact η).2) huY.1
    (hYu uY huY) hR0 (cutLetter_host_transparent hpc b h7)
  obtain ⟨x⟩ := FineCodeData.nonempty d b
  have hZt : zOp M sort pc Y.Λ.bim *ᵥ zSeed (pc := pc) Y uY = zSeed (pc := pc) Y uY := by
    rw [← hon.2.2.2.2.2 x, Matrix.sum_mulVec]
    have : ∀ a, passageBlock (secondPassZ Y b Pw ρP νP) a x *ᵥ zSeed (pc := pc) Y uY =
        if a = x then zSeed (pc := pc) Y uY else 0 := fun a => by
      rw [show passageBlock (secondPassZ Y b Pw ρP νP) a x =
        passageBlock (secondPassRaw Pw.Λ (liftCross Y Pw 1 ρP νP)) ((letterEquiv b).symm a) ((letterEquiv b).symm x)
        from rfl, hraw]
      simp only [(letterEquiv b).symm.injective.eq_iff]
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hν : (ν : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hρ.1
  have hg := realPadLegs_gram (pc := pc) hpc Y n ρ ν hρ
  have ht := zLegs_zSeed hpc Y uY
  intro h0
  apply ht0
  unfold secondSeed at h0
  have e : ((realPad M sort (realPow n) ρ * zLegs M sort pc Y.Λ.L)ᴴ *
      (realPad M sort (realPow n) ρ * zLegs M sort pc Y.Λ.L)) *ᵥ zSeed (pc := pc) Y uY = 0 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ht, h0, Matrix.mulVec_zero]
  rw [hg, Matrix.smul_mulVec, hZt] at e
  exact (smul_eq_zero.mp e).resolve_left hν
end Seed

section Wire
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  {N : ℕ} (sort : Fin (N + 1) → Bool)
  {d : FineCodeData M.X S.charts.right S.charts.left}
  {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' (padded T)}
  {X' : GradeZeroRange M d sort pc' FP'}

/-- **A lifted single wire of the side `b` for the second way** (Lemma 15.47, second part): the lift `P` of the
letter with the lift `P₂` of the string of two letters read as `P ⊗_𝒩 P` through `U`, the lifted product `μ^♮`, the
lifted unit `u_P`, a realisation `ρ_P` that carries the lifted unit, the passage `u_{Y,P}` (15.umult), the passage of
`P` through the empty string, and the paddings of `P` read through `ρ_P`, realisable. -/
structure SecondWayLetter (Y : Lifted (M := M) (sort := sort) X') (b : Bool) where
  Pw : LiftedString (M := M) (sort := sort) (pc := pc) (FP := FP) [(b, false)]
  P2 : LiftedString (M := M) (sort := sort) (pc := pc) (FP := FP) [(b, false), (b, false)]
  U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ
  μl : Matrix Pw.Λ.L P2.Λ.L ℂ
  ul : Matrix Pw.Λ.L (CodeFamily.Tup (shoreFamily M) sort) ℂ
  ρP : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow 1)) Pw.Λ.L ℂ
  νP : ℝ
  single : liftCross_single_statement Y b Pw P2 U μl ul ρP νP
  real : IsUnitRealisation Pw (fun _ => 1) 1 ρP νP
  prod : IsProductLift Pw Pw P2 (stringJuxt d [(b, false)] [(b, false)]) U
  lift : IsLiftOf P2 Pw (strMul d b) μl
  unit : IsLiftedVector Pw (fun _ => 1) ul
  empty : liftPassage_empty_statement Pw
  paddings : PaddingsRealised M sort (d := d) Pw 1 ρP νP

include xfer roots conj keep in
/-- **The second way is a wire that the fine classes pass** (Lemma 15.48): the range of `Q_Z` in `T_Y⁺`, with the
second ways `c^Z_{F_L}`, `c^Z_{F_R}` realised in `T_Y⁺`, the passages of the fine wires through the list wire of the
host, and the transparent vector `ρ_Y⁺ 𝔱`, the unit `u_E` of the host being transparent for the passages of the
letters through the host (7d). -/
def secondWay (positive : 0 < q) (hpc : IsPlace M sort pc) (Y : Lifted (M := M) (sort := sort) X') (n : ℕ)
    (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ)
    (hρ : IsRealisation Y n ρ ν) (hYp : PassagesRealised Y n ρ ν)
    (WL : SecondWayLetter M sort (FP := FP) Y false) (WR : SecondWayLetter M sort (FP := FP) Y true)
    (h7 : ∀ b, Transparent (finePassOf (FP []) b) (hostUnit M sort pc))
    (uY : Matrix Y.Λ.L (CodeFamily.Tup (shoreFamily M) sort) ℂ) (huY : IsLiftedVector Y (X'.inclᴴ *ᵥ fun _ => 1) uY)
    (hne : secondSeed (pc := pc) Y n ρ uY ≠ 0) :
    FinePassesOn (shoreKindCharts M) sort (shoreFineWires M d) pc (padded (realPow n))
      (zRange M sort pc Y.Λ.bim (realPow n) ρ ν) :=
  have hQr := zRange_realisable M xfer roots conj keep sort positive hpc Y.Λ.bim (realPow n) ρ ν hρ.2.2.2
  have hQh := zRange_herm hpc Y.Λ.bim (realPow n) ρ ν
  have hQi := zRange_idem hpc Y n ρ ν hρ
  have onL := secondPass_onRange hpc Y false WL.Pw WL.P2 WL.U WL.μl WL.ul WL.ρP WL.νP WL.single WL.real WL.prod
    WL.lift WL.unit n ρ ν hρ
  have onR := secondPass_onRange hpc Y true WR.Pw WR.P2 WR.U WR.μl WR.ul WR.ρP WR.νP WR.single WR.real WR.prod
    WR.lift WR.unit n ρ ν hρ
  have reL := secondPass_realL M xfer roots conj keep sort positive Y n ρ ν WL.Pw WL.ρP WL.νP hρ hYp WL.real.1 WL.paddings
  have reR := secondPass_realR M xfer roots conj keep sort positive Y n ρ ν WR.Pw WR.ρP WR.νP hρ hYp WR.real.1 WR.paddings
  have hmem := secondSeed_mem hpc Y n ρ ν hρ uY
  have tL := secondPass_transparent hpc Y false WL.Pw WL.P2 WL.U WL.μl WL.ul WL.ρP WL.νP WL.single WL.real WL.prod
    WL.lift WL.unit WL.empty (h7 false) uY huY n ρ ν hρ
  have tR := secondPass_transparent hpc Y true WR.Pw WR.P2 WR.U WR.μl WR.ul WR.ρP WR.νP WR.single WR.real WR.prod
    WR.lift WR.unit WR.empty (h7 true) uY huY n ρ ν hρ
  have legs := place_leg_facts M sort hpc
  { Q_real := hQr
    Q_herm := hQh
    Q_idem := hQi
    Q_below := zRange_below hpc Y.Λ.bim (realPow n) ρ ν
    Q_comm := zRange_comm hpc Y.Λ.bim (realPow n) ρ ν
    cL := secondPass Y n ρ ν false WL.Pw WL.ρP WL.νP
    cR := secondPass Y n ρ ν true WR.Pw WR.ρP WR.νP
    realL := reL
    realR := reR
    onRangeL := onL
    onRangeR := onR
    ρL := finePassRhoOf (FP []) false
    ρR := finePassRhoOf (FP []) true
    actionsL := secondPass_actions Y n ρ ν false WL.Pw WL.ρP WL.νP (finePassRhoOf (FP []) false)
      (secondPass_phi_hyp false WL.Pw _ (cutLetter_actions hpc false).1 legs.2.2.2.choose legs.2.2.2.choose_spec.1
        legs.2.2.2.choose_spec.2.1 legs.1 legs.2.2.1)
      (secondPass_psi_hyp_of false WL.Pw _ (cutLetter_actions hpc false).2 legs.1 legs.2.2.2.choose
        legs.2.2.2.choose_spec.2.1 legs.2.2.2.choose_spec.1)
    actionsR := secondPass_actions Y n ρ ν true WR.Pw WR.ρP WR.νP (finePassRhoOf (FP []) true)
      (secondPass_phi_hyp true WR.Pw _ (cutLetter_actions hpc true).1 legs.2.2.2.choose legs.2.2.2.choose_spec.1
        legs.2.2.2.choose_spec.2.1 legs.1 legs.2.2.1)
      (secondPass_psi_hyp_of true WR.Pw _ (cutLetter_actions hpc true).2 legs.1 legs.2.2.2.choose
        legs.2.2.2.choose_spec.2.1 legs.2.2.2.choose_spec.1)
    braid := secondPass_braid M xfer conj keep Y n ρ ν WL.Pw WL.ρP WL.νP WR.Pw WR.ρP WR.νP hQr hQh hQi onL onR reL reR
      (secondSeed (pc := pc) Y n ρ uY) hmem hne tL tR
    seed := secondSeed (pc := pc) Y n ρ uY
    seed_mem := hmem
    seed_ne := hne
    seed_transparentL := tL
    seed_transparentR := tR }

end Wire

end SymPlGH.Paper.Section15Steps

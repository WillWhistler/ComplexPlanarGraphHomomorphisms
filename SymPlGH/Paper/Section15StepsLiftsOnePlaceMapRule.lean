module

public import SymPlGH.Paper.Section15StepsLiftsOnePlaceHostUnitLaws
public import SymPlGH.Paper.Section15StepsSymmetryPassages

/-!
# Section 15.11, Lemma 15.58 (c): the passage of the fine classes through a realised string, by the map rule

Let `W` be a string of fine classes with a lift `B` at the place `p_c` and the realisation `ρ = J_W A_B` read out of a
readout. The realised insertion `F_W = ρ⁺ I_B : W → T⁺`, `T = (Vᵛ V Vᵛ V)^{|W|}`, is a realisable map from the wire `W`,
which the fine classes pass by the passages of Step 1 through its letters, to the padded string `T⁺`, which they pass
by the passages of Lemma 15.39; it carries the vector `𝟙` of `W`, transparent for the first, to the padded lifted unit
`ρ⁺ 𝔱`, nonzero and transparent for the second. By the map rule (Lemma 15.41), for the part of grade zero `P` of every
string `L`,

  `c_{L, T⁺} (1 ⊗ F_W) (P ⊗ 1) = (F_W ⊗ 1) c_{L, W} (P ⊗ 1)`,

`c_{L, W}` the passage of Step 1 of `L` through `W` (`stringCross`).

* `hostInsReal_one`: `F_W 𝟙 = ρ⁺ 𝔱`.
* `hostInsReal_returning`: `F_W` lands in the padded string returning to the place.
* `hostInsReal_one_ne`: `F_W 𝟙 ≠ 0`.
* `hostInsReal_mapRule`: the identity above.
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
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- **The realised insertion on a lifted vector is the padded lifted vector, realised**: `F v = ρ⁺ 𝔱`. -/
theorem hostInsReal_one (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ) {v : Xo → ℂ} {u : Matrix Y.Λ.L G ℂ}
    (hu : IsLiftedVector Y v u) :
    hostInsReal Y (realPow n) ρ *ᵥ v = secondSeed (pc := pc) Y n ρ u := by
  unfold hostInsReal secondSeed
  rw [← Matrix.mulVec_mulVec, hostIns_lifted hpc Y hu]

/-- **The realised insertion lands in the padded string returning to the place.** -/
theorem hostInsReal_returning (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (T : List Bool) (ρ : Matrix (G × strType q T) Y.Λ.L ℂ) :
    returning (shoreKindCharts M) sort pc (padded T) * hostInsReal Y T ρ = hostInsReal Y T ρ := by
  unfold hostInsReal
  rw [← Matrix.mul_assoc, realPad_returning (pc := pc) T ρ, Matrix.mul_assoc, hostIns_legs hpc Y]

/-- **The realised insertion is not zero on a lifted vector of a nonzero vector**: `ρ⁺^* ρ⁺` is `ν` times the two
products over `𝒩`, which fix `𝔱 = I v`, and `𝔱 ≠ 0` by the faithfulness of the padding with the unit of the host. -/
theorem hostInsReal_one_ne (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ) (hρ : IsRealisation Y n ρ ν)
    {v : Xo → ℂ} {u : Matrix Y.Λ.L G ℂ} (hu : IsLiftedVector Y v u) (hv : v ≠ 0) [Nonempty Gh] :
    hostInsReal Y (realPow n) ρ *ᵥ v ≠ 0 := by
  haveI : Nonempty G := ⟨(‹Nonempty Gh›.some).1⟩
  obtain ⟨-, -, -, lam, hlam, hcap, -⟩ := place_leg_facts M sort hpc
  have hu0 : u ≠ 0 := isLiftedVector_ne_zero Y hu (legHs_ne_zero_of_cap hlam hcap) hv
  have ht0 : zSeed (pc := pc) Y u ≠ 0 := by
    intro h0
    apply hu0
    refine hostUnit_padded_faithful M hpc Y.Λ.bim.l Y.Λ.bim.r u hu.1 ?_
    rw [Matrix.mulVec_mulVec]
    exact h0
  have hfix : ((balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) Y.Λ.bim.l ⊗ₖ
      (1 : Matrix Gh Gh ℂ)) *
      (((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _))) *ᵥ zSeed (pc := pc) Y u = zSeed (pc := pc) Y u := by
    rw [← hostIns_lifted hpc Y hu, Matrix.mulVec_mulVec, Matrix.mul_assoc, hostIns_balH, hostIns_balM hpc]
  have hν : (ν : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hρ.1
  rw [hostInsReal_one hpc Y n ρ hu]
  intro h0
  apply ht0
  have e : ((realPad M sort (realPow n) ρ)ᴴ * realPad M sort (realPow n) ρ) *ᵥ zSeed (pc := pc) Y u = 0 := by
    rw [← Matrix.mulVec_mulVec]
    unfold secondSeed at h0
    rw [h0, Matrix.mulVec_zero]
  rw [realPad_gram hpc Y n ρ ν hρ, Matrix.smul_mulVec, hfix] at e
  exact (smul_eq_zero.mp e).resolve_left hν

end Seed

section MapRule

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed WordChart SymPlGH.TwoSorted.MarkedRectangularOperator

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

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "LC" => KindCharts.listChart (shoreKindCharts M) sort
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

/-- The ports `0` of a wire beside the ports `0` of a fine letter. -/
theorem fin_append_zero_zero {a b : ℕ} {Z : Type} [Zero Z] :
    Fin.append (0 : Fin a → Z) (0 : Fin b → Z) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

include xfer roots conj keep in
/-- **The map rule from the string `W` to its realised padding** (Lemma 15.41, at the wire `W` passed by the passages
of Step 1 and the padded string `T⁺` passed by those of Lemma 15.39): for every string `L` with its part of grade
zero `P`, `c_{L, T⁺} (1 ⊗ F_W) (P ⊗ 1) = (F_W ⊗ 1) c_{L, W} (P ⊗ 1)`, `F_W = ρ⁺ I_B`. -/
theorem hostInsReal_mapRule (positive : 0 < q) (lxfer : LocalToFine D period M.X hl hr)
    {pc : G → ℂ} (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (hSH : Corner.FinePassesSeedHost M d sort pc FPc)
    {J : Readout M d sort} {ν : List FineLetter → ℝ} (hJ : StringReadout FPc J ν)
    {W : List FineLetter}
    (hJr : ((((LC).tensor (Ls [false])).tensor ((stringWC M (d := d) W).tensor ((LC).tensor (Ls [true]))))).Realisable
      ((LC).tensor (Ls (realPow (wordLen W)))) (J W))
    (B : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) W)
    {u : Matrix B.Λ.L G ℂ} (hu : IsLiftedVector B (fun _ => 1) u)
    (Ps : ∀ b : Bool, LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T))
      [(b, false)])
    (hR0 : ∀ b, liftPassage_empty_statement (Ps b))
    (hunitP : ∀ b, LiftPassesUnchanged (Ps b) (realPow (wordLen W)) (realUnitPow M sort pc (wordLen W)))
    (L : List FineLetter) (Pz : GradeZeroString d L) :
    stringPass d (finePassOf (FPc (padded (realPow (wordLen W))))) L *
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
          hostInsReal B (realPow (wordLen W)) (realOfString J B)) *
        (Pz.P ⊗ₖ (1 : Matrix (stringWire d W) (stringWire d W) ℂ)) =
      (hostInsReal B (realPow (wordLen W)) (realOfString J B) ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *
        stringCross d L W * (Pz.P ⊗ₖ (1 : Matrix (stringWire d W) (stringWire d W) ℂ)) := by
  set n := wordLen W with hn
  set ρ := realOfString J B with hρdef
  set F := hostInsReal B (realPow n) ρ with hF
  obtain ⟨hρ, hρu'⟩ := hJ.1.1 W B
  obtain ⟨κ, hκ, hρu⟩ := hρu' u hu
  haveI : Nonempty Gh := by
    obtain ⟨⟨g, t⟩, -⟩ : ∃ p, ((FPc [true, false]).seed : _ → ℂ) p ≠ 0 := by
      by_contra h; push_neg at h; exact (FPc [true, false]).seed_ne (funext h)
    exact ⟨(g, (t.2.1, ()))⟩
  -- the map is realisable
  have hFr := hostInsReal_realisable M xfer roots conj keep d sort positive hpc B (J W) hJr
  have hfF := lxfer.mem_lift hFr
  rw [show (fun i => liftCurrent (FramedCyclicPresentation.localPalette D period) hl hr
      ((stringWC M (d := d) W).current i)) = 0 from funext fun i => liftCurrent_zero _ hl hr] at hfF
  -- the two wires
  obtain ⟨hlf, hrf, hcent⟩ := isPlace_facts hpc
  let W₂ := (FPc (padded (realPow n))).toOn
    (kindList_returning_realisable M xfer roots conj keep sort positive hpc (padded (realPow n)))
    (returning_herm_of hpc _) (returning_idem_of hpc _)
    (fun η => returning_comm (shoreKindCharts M) sort pc _ hcent η)
  have hW₂ : ∀ b, finePassOfOn W₂ b = finePassOf (FPc (padded (realPow n))) b := by
    intro b; cases b <;> rfl
  have hc₁ : ∀ b, PassageOnRange (1 : Matrix (stringWire d W) (stringWire d W) ℂ) ((stringWireA d W).pass b) :=
    fun b => passageOnRange_one_of_blocks ((stringWireA d W).pass_blocks b)
  have hc₁r : ∀ b, (stringWireA d W).pass b ∈ M.X.palette.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => d.F.shore b) (stringWord d W))
      (Fin.append (stringWord d W) (fun _ : Fin 1 => d.F.shore b)) (Fin.append 0 0) (Fin.append 0 0)
      (orderedProductChart (d.F.chart b) (stringChart d W)) (orderedProductChart (stringChart d W) (d.F.chart b)) := by
    intro b
    rw [fin_append_zero_zero, fin_append_zero_zero]
    exact (stringWireA d W).pass_actual b
  -- the vector `𝟙` and its image `ρ⁺ 𝔱`
  have hFv := hostInsReal_one hpc B n ρ hu
  have hFv0 := hostInsReal_one_ne hpc B n ρ (ν W) hρ hu (stringOnes_ne d W)
  have hRF : returning (shoreKindCharts M) sort pc (padded (realPow n)) * F = F := hostInsReal_returning hpc B _ ρ
  have hRv : returning (shoreKindCharts M) sort pc (padded (realPow n)) *ᵥ secondSeed (pc := pc) B n ρ u =
      secondSeed (pc := pc) B n ρ u := by
    rw [← hFv, Matrix.mulVec_mulVec, hRF]
  have h7 : ∀ b, Transparent (finePassOf ((fun T => FPc (padded T)) []) b) (hostUnit M sort pc) := by
    intro b; cases b
    · exact hSH.2.2.2.2.1
    · exact hSH.2.2.2.2.2
  have hgr : ∀ η, ρ * u * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow n)) η * (ρ * u) := by
    intro η
    rw [Matrix.mul_assoc, (hu.1 η).2, ← Matrix.mul_assoc, (hρ.2.2.1 η).2, Matrix.mul_assoc]
  have hpassg : ∀ b, LiftPassesUnchanged (Ps b) (realPow n) (ρ * u) := by
    intro b
    have k := hunitP b
    unfold LiftPassesUnchanged at k ⊢
    rw [hρu, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, k, Matrix.smul_kronecker, Matrix.smul_mul,
      Matrix.smul_mul]
  have hseedeq : secondSeed (pc := pc) B n ρ u =
      padConc (shoreKindCharts M) sort (realPow n) *ᵥ
        ((((1 : Matrix Gm Gm ℂ) ⊗ₖ (ρ * u * (emptyIns (M := M) (sort := sort) (q := q))ᴴ)) ⊗ₖ
          (1 : Matrix Gh Gh ℂ)) *ᵥ ((padConc (shoreKindCharts M) sort [])ᴴ *ᵥ hostUnit M sort pc)) := by
    unfold secondSeed zSeed realPad
    simp only [Matrix.mulVec_mulVec]
    congr 1
    simp only [← Matrix.mul_assoc]
    congr 1
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  have hvt2 : ∀ b, Transparent (finePassOfOn W₂ b) (F *ᵥ fun _ => 1) := by
    intro b
    rw [hW₂, hFv]
    refine fine_transparent_of_cut (FP := fun T => FPc (padded T)) _ b _ hRv ?_
    rw [hseedeq]
    exact cutString_transparent_of_passes hpc (Ps b) _ _ hgr (hpassg b) (hR0 b)
      (cutLetter_host_transparent hpc b (h7 b))
  have hvt1 : ∀ b, Transparent ((stringWireA d W).pass b) (fun _ => 1) := stringWireA_ones d W
  have hF0 : F ≠ 0 := fun h0 => hFv0 (by rw [← hF, h0, Matrix.zero_mulVec])
  have hfQ : returning (shoreKindCharts M) sort pc (padded (realPow n)) * F * 1 = F := by rw [Matrix.mul_one, hRF]
  have hc₂ := finePassOfOn_onRange W₂
  have ht₁ := transparent_stringPass (d := d) (fun b => (hc₁ b).1) (Matrix.one_mulVec _) hvt1 L
  have hFv' : returning (shoreKindCharts M) sort pc (padded (realPow n)) *ᵥ (F *ᵥ fun _ => 1) = F *ᵥ fun _ => 1 := by
    rw [Matrix.mulVec_mulVec, hRF]
  have ht₂ := transparent_stringPass (d := d) (fun b => (hc₂ b).1) hFv' hvt2 L
  have hstr : stringCross d L W = stringPass d (stringWireA d W).pass L := rfl
  rw [hstr]
  have hW₂f : finePassOf (FPc (padded (realPow n))) = finePassOfOn W₂ := funext fun b => (hW₂ b).symm
  rw [hW₂f]
  cases L with
  | nil =>
      ext ⟨t, a⟩ ⟨x, t'⟩
      simp only [stringPass, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  | cons l L =>
      obtain ⟨V, hV⟩ := local_passesVectorOn_all d (stringChart_isometry d W)
        (listedChart (M := M) (sort := sort) (padded (realPow n))).iso (stringWire_one_mem d W)
        (lxfer.mem_lift W₂.Q_real) hc₁ hc₂ hc₁r (finePassOfOn_mem lxfer W₂) (Matrix.one_mulVec _) W₂.seed_mem
        (stringOnes_ne d W) W₂.seed_ne hvt1 (finePassOfOn_seed W₂) hfF hF0 hfQ
        ((stringWireA_bothSides d W).1 false true (by decide)) W₂.braid (l :: L) Pz
      have h := string_map_rule_range (Matrix.conjTranspose_one) (Matrix.one_mul 1) W₂.Q_herm W₂.Q_idem hc₁
        hc₂ l L F (Matrix.mul_one F) hRF Pz.P V hV
      have hVP := map_rule_unit_of_transparent _ _ F Pz.P V h (fun _ => 1) ht₁ ht₂ hFv0
      rw [hVP] at h
      exact h

end MapRule

end SymPlGH.Paper.Section15Steps

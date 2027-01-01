module

public import SymPlGH.Paper.Section15BundlesJointFamily
public import SymPlGH.Evaluation.Odd.Record.KeptLetters
public import SymPlGH.Evaluation.Odd.Record.FrobFusedTies
public import SymPlGH.Core.CarrierPassageUnitChart
public import SymPlGH.Core.DoubleHadamardChargedBlockLaws

/-!
# Section 15.11, Lemma 15.67: the bundles pass the carriers of the letters of charge `±1`

The bundles with their products (`bundleFamily`) pass every string of legs (`bundleLegCarrier`), with the half-braids
of the joint family (`jointLegCarrier`). For the leg `V = L_1` (`true`) and its dual `Vᵛ = L_{-1}` (`false`) this gives
the passages of the bundles through the carriers of the letters of charge `±1` (Section 15):

* the left carriers `W 1` and `W (N − 1)` of the grades `1` and `N − 1` are the legs `V` and `Vᵛ`
  (`shore_W_pass_kept`); the bundles pass them by `R̲_{X,V}` read on the coordinates of one leg (`bundlePassW`);
* the right carriers `V 1` and `V (N − 1)` are carried to the legs by the normalized source `H / √q` and its
  conjugate (`shore_V_hom_kept`, the source identification of Step 9); the bundles pass them by the passages through
  the legs carried back along the source (`bundlePassV`);
* the half-braids of an outer code and a bundle through these carriers (`bundle_braidV_on`, `bundle_braidV_no`,
  `bundle_braidW_on`, `bundle_braidW_no`).

`FrobCodeFamily.Carrier.transport`: a carrier of a family of codes read through a unitary change of its coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

section Transport

variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- The successive passage of two passages carried along a unitary is the carried successive passage. -/
theorem transportCodePassage_successiveCable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (U : Matrix Y' Y ℂ) (iso : Uᴴ * U = 1) (T₁ : Matrix (Y × A) (A × Y) ℂ) (T₂ : Matrix (Y × B) (B × Y) ℂ) :
    transportCodePassage U (successiveCablePassage T₁ T₂) =
      successiveCablePassage (transportCodePassage U T₁) (transportCodePassage U T₂) := by
  ext ⟨y, a, b⟩ ⟨⟨a', b'⟩, z⟩
  have h := congrFun (congrFun (transportCodePassage_block U (successiveCablePassage T₁ T₂) (a, b) (a', b')) y) z
  have h' : passageBlock (transportCodePassage U T₁) a a' * passageBlock (transportCodePassage U T₂) b b' =
      U * passageBlock (successiveCablePassage T₁ T₂) (a, b) (a', b') * Uᴴ := by
    rw [transportCodePassage_block, transportCodePassage_block, passageBlock_successiveCablePassage]
    calc U * passageBlock T₁ a a' * Uᴴ * (U * passageBlock T₂ b b' * Uᴴ)
        = U * passageBlock T₁ a a' * (Uᴴ * U) * passageBlock T₂ b b' * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [iso, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  exact h.trans (congrFun (congrFun h' y) z).symm

/-- **The passage laws of a code are kept by a unitary change of the coordinates of the carrier.** -/
theorem FrobPassLaws.transport {K : FrobCode} (U : Matrix Y' Y ℂ) (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1)
    {T : Matrix (Y × K.H) (K.H × Y) ℂ} (h : FrobPassLaws K T) : FrobPassLaws K (transportCodePassage U T) where
  iso := transportCodePassage_isometry U T iso coiso h.iso
  coiso := by
    have hL : (U ⊗ₖ (1 : Matrix K.H K.H ℂ)) * (U ⊗ₖ (1 : Matrix K.H K.H ℂ))ᴴ = 1 := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, coiso,
        Matrix.one_mul, Matrix.one_kronecker_one]
    have hR : ((1 : Matrix K.H K.H ℂ) ⊗ₖ Uᴴ) * ((1 : Matrix K.H K.H ℂ) ⊗ₖ Uᴴ)ᴴ = 1 := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
        ← Matrix.mul_kronecker_mul, iso, Matrix.one_mul, Matrix.one_kronecker_one]
    unfold transportCodePassage
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc (U ⊗ₖ (1 : Matrix K.H K.H ℂ)) * T * ((1 : Matrix K.H K.H ℂ) ⊗ₖ Uᴴ) *
          (((1 : Matrix K.H K.H ℂ) ⊗ₖ Uᴴ)ᴴ * (Tᴴ * (U ⊗ₖ (1 : Matrix K.H K.H ℂ))ᴴ))
        = (U ⊗ₖ (1 : Matrix K.H K.H ℂ)) * T * (((1 : Matrix K.H K.H ℂ) ⊗ₖ Uᴴ) *
          ((1 : Matrix K.H K.H ℂ) ⊗ₖ Uᴴ)ᴴ) * Tᴴ * (U ⊗ₖ (1 : Matrix K.H K.H ℂ))ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hR, Matrix.mul_one, Matrix.mul_assoc (U ⊗ₖ (1 : Matrix K.H K.H ℂ)), h.coiso, Matrix.mul_one, hL]
  support := MatrixPassNatural.transport_carrier_chart U h.support
  mul := by
    have k := MatrixPassNatural.transport_carrier_chart U h.mul
    rwa [transportCodePassage_successiveCable U iso] at k
  unit := by
    have k := MatrixPassNatural.transport_carrier_chart U h.unit
    rwa [transportCodePassage_empty U coiso] at k

namespace FrobCodeFamily

variable {τ : Type} [Fintype τ] [DecidableEq τ] {F : FrobCodeFamily τ}

/-- **A carrier read through a unitary change of its coordinates**: every code passes it by its passage carried
along the unitary, blocks `U B Uᴴ`. -/
def Carrier.transport (V : F.Carrier Y) (U : Matrix Y' Y ℂ) (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1) :
    F.Carrier Y' where
  pass s := transportCodePassage U (V.pass s)
  laws s := (V.laws s).transport U iso coiso
  braid s t := (V.braid s t).transportCarrier U iso coiso

/-- The blocks of a carrier read through a unitary are the conjugated blocks. -/
theorem Carrier.transport_block (V : F.Carrier Y) (U : Matrix Y' Y ℂ) (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1)
    (s : τ) (a b : (F.code s).H) :
    passageBlock ((V.transport U iso coiso).pass s) a b = U * passageBlock (V.pass s) a b * Uᴴ :=
  transportCodePassage_block U _ a b

end FrobCodeFamily

end Transport

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (FrobCode FrobPassLaws FrobCodeFamily FrobMixedCrossing)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)

section Legs

/-- The coordinates of one leg: `strType q [b] = Fin q × Unit`. -/
def legEquiv (b : Bool) : Fin q ≃ strType q [b] where
  toFun y := ⟨y, ⟨⟩⟩
  invFun p := p.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The passage of the coarse label wires through one leg**, read on the coordinates of the leg, is the passage
through the leg. -/
theorem strCarrier_single_pass (b s : Bool) :
    reindexCarrierPassage (legEquiv b) (((shoreKindCharts M).strCarrier [b]).pass s) =
      ((shoreKindCharts M).legCarrier b).pass s := by
  ext ⟨y, a⟩ ⟨a', y'⟩
  show successiveCarrierPassage (((shoreKindCharts M).legCarrier b).pass s)
      ((CodeFamily.Carrier.unitC (shoreFamily M)).pass s) ((y, ()), a) (a', (y', ())) = _
  rw [successiveCarrierPassage_apply, Finset.sum_eq_single a]
  · have e : (CodeFamily.Carrier.unitC (shoreFamily M)).pass s ((), a) (a, ()) = 1 := by
      simp [CodeFamily.Carrier.unitC, coordinateCodeExchange, Matrix.one_apply]
    rw [e, mul_one]
  · intro h _ hh
    have e : (CodeFamily.Carrier.unitC (shoreFamily M)).pass s ((), a) (h, ()) = 0 := by
      simp [CodeFamily.Carrier.unitC, coordinateCodeExchange, Prod.ext_iff, Ne.symm hh]
    rw [e, mul_zero]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- The leg carrying a kept grade: `V = L_1` (`true`) at the grade `1`, `Vᵛ` (`false`) at the grade `N − 1`. -/
def keptLeg (m : Charged.KeptGrade period) : Bool := !decide (m.1 = period - 1)

theorem keptLeg_true {m : Charged.KeptGrade period} (h : keptLeg m = true) : m.1 = 1 := by
  unfold keptLeg at h
  have hne : m.1 ≠ period - 1 := by simpa using h
  rcases m.2 with h1 | h1
  · rw [h1]
    have hp : period ≠ 1 := fun hp => hne (by rw [h1, hp])
    have hp0 : period ≠ 0 := NeZero.ne period
    exact Nat.mod_eq_of_lt (by omega)
  · exact absurd h1 hne

theorem keptLeg_false {m : Charged.KeptGrade period} (h : keptLeg m = false) : m.1 = period - 1 := by
  unfold keptLeg at h
  simpa using h

/-- **The left carriers of the kept grades are the legs** (Section 15): `W 1 = V` and `W (N − 1) = Vᵛ`, as passages
of the outer codes. -/
theorem shore_W_pass_kept (m : Charged.KeptGrade period) (s : Bool) :
    (S.W m.1).pass s = ((shoreKindCharts M).legCarrier (keptLeg m)).pass s := by
  cases hk : keptLeg m
  · rw [keptLeg_false hk]
    cases s
    · exact (S.passW _).2.trans M.Lv_false.symm
    · exact (S.passW _).1.trans M.Lv_true.symm
  · rw [keptLeg_true hk]
    cases s
    · exact (S.passW _).2.trans M.L1_false.symm
    · exact (S.passW _).1.trans M.L1_true.symm

/-- The right carriers of the mirror shore at a leg: `V_(R,-1)` (`true`) and `V_(R,1)` (`false`). -/
def rightLeg (b : Bool) : (shoreFamily M).Carrier (Fin q) := Bool.rec M.Rv M.R1 b

/-- **The right carriers of the kept grades are those of the mirror shore** (Section 15). -/
theorem shore_V_pass_kept (m : Charged.KeptGrade period) (s : Bool) :
    (S.V m.1).pass s = (rightLeg M (keptLeg m)).pass s := by
  cases hk : keptLeg m
  · rw [keptLeg_false hk]
    cases s
    · exact (S.passV _).2.trans M.Rv_false.symm
    · exact (S.passV _).1.trans M.Rv_true.symm
  · rw [keptLeg_true hk]
    cases s
    · exact (S.passV _).2.trans M.R1_false.symm
    · exact (S.passV _).1.trans M.R1_true.symm

/-- The normalized source at a leg: `H / √q` at `V` (`true`), its conjugate at `Vᵛ` (`false`). -/
def legSource (b : Bool) : Matrix (Fin q) (Fin q) ℂ :=
  Bool.rec (hadamardClassScale (Fin q) • (core D.presentation).map star)
    (hadamardClassScale (Fin q) • core D.presentation) b

include M in
theorem legSource_unitary (b : Bool) :
    (legSource (D := D) b)ᴴ * legSource (D := D) b = 1 ∧ legSource (D := D) b * (legSource (D := D) b)ᴴ = 1 := by
  have : Nonempty (Fin q) := ⟨(Classical.arbitrary pair.rightSupport).1⟩
  cases b
  · exact normalizedHadamard_unitary _ (hadamard_conjEntries M.hadamard)
  · exact normalizedHadamard_unitary _ M.hadamard

/-- **The source identification of Step 9**: the normalized source carries the right carrier of the mirror shore
to the leg, `V_(R,-1) → V` and `V_(R,1) → Vᵛ`. -/
theorem shore_V_hom_kept (b : Bool) :
    CodeFamily.Carrier.Hom (rightLeg M b) ((shoreKindCharts M).legCarrier b) (legSource (D := D) b) := by
  cases b
  · exact M.srcRv_hom.smul _
  · exact M.srcR1_hom.smul _

end Legs

section Kept

variable {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {xfer : FineToLocal D period M.X hl hr}
  {roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n}
  {conj : D.presentation.field.K →+* D.presentation.field.K}
  {keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)}
  {positive : 0 < q} {d : FineCodeData M.X S.charts.right S.charts.left}
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
  (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

/-- **The bundles pass one leg** read on its coordinates: `R̲_{X,V}` (`true`) and `R̲_{X,Vᵛ}` (`false`). -/
def bundleLegOne (b : Bool) : (bundleFamily lxfer W).Carrier (Fin q) :=
  (bundleLegCarrier lxfer W [b]).ofEquiv (legEquiv b)

/-- **The half-braid of an outer code and a bundle through one leg.** -/
theorem bundleLegOne_braid_on (b s : Bool) (t : ι) :
    ProbeHalfBraid ((bundleMixed lxfer W).mix s t) (((shoreKindCharts M).legCarrier b).pass s)
      ((bundleLegOne M lxfer W b).pass t) := by
  have h : ProbeHalfBraid ((bundleMixed lxfer W).mix s t) (((shoreKindCharts M).strCarrier [b]).pass s)
      ((bundleLegCarrier lxfer W [b]).pass t) :=
    probeHalfBraid_of_blocks _ _ _ fun a c =>
      bundlePass_hom M xfer roots conj keep positive d (W t).B [b] s a c
  have k := probeHalfBraid_reindexCarrier (legEquiv b) h
  rwa [strCarrier_single_pass] at k

/-- **The half-braid of a bundle and an outer code through one leg.** -/
theorem bundleLegOne_braid_no (b s : Bool) (t : ι) :
    ProbeHalfBraid ((bundleMixed lxfer W).mix s t)ᴴ ((bundleLegOne M lxfer W b).pass t)
      (((shoreKindCharts M).legCarrier b).pass s) := by
  have h : ProbeHalfBraid ((bundleMixed lxfer W).mix s t)ᴴ ((bundleLegCarrier lxfer W [b]).pass t)
      (((shoreKindCharts M).strCarrier [b]).pass s) :=
    (probeHalfBraid_of_blocks _ _ _ fun a c =>
      bundlePass_hom M xfer roots conj keep positive d (W t).B [b] s a c).reversed
        ((bundleCodeCarrier M xfer roots conj keep positive d (W t).B).unitary s).1
        ((bundleCodeCarrier M xfer roots conj keep positive d (W t).B).unitary s).2
  have k := probeHalfBraid_reindexCarrier (legEquiv b) h
  rwa [strCarrier_single_pass] at k

/-- **The bundles pass the left carriers of the kept grades** (Lemma 15.67): through `W 1 = V` and
`W (N − 1) = Vᵛ` by `R̲_{X,V}` and `R̲_{X,Vᵛ}`. -/
def bundlePassW (m : Charged.KeptGrade period) : (bundleFamily lxfer W).Carrier (Fin q) :=
  bundleLegOne M lxfer W (keptLeg m)

/-- **The bundles pass the right carriers of the kept grades** (Lemma 15.67): through `V 1` and `V (N − 1)` by the
passages through the legs carried back along the normalized source. -/
def bundlePassV (m : Charged.KeptGrade period) : (bundleFamily lxfer W).Carrier (Fin q) :=
  (bundleLegOne M lxfer W (keptLeg m)).transport (legSource (D := D) (keptLeg m))ᴴ
    (by rw [Matrix.conjTranspose_conjTranspose]; exact (legSource_unitary M (keptLeg m)).2)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact (legSource_unitary M (keptLeg m)).1)

/-- The passage of a bundle through the left carrier of a kept grade. -/
theorem bundlePassW_pass (m : Charged.KeptGrade period) (t : ι) :
    (bundlePassW M lxfer W m).pass t = (bundleLegOne M lxfer W (keptLeg m)).pass t := rfl

/-- The passage of a bundle through the right carrier of a kept grade. -/
theorem bundlePassV_pass (m : Charged.KeptGrade period) (t : ι) :
    (bundlePassV M lxfer W m).pass t =
      transportCodePassage (legSource (D := D) (keptLeg m))ᴴ ((bundleLegOne M lxfer W (keptLeg m)).pass t) := rfl

/-- **The half-braid of an outer code and a bundle through the left carrier of a kept grade** (Lemma 15.67). -/
theorem bundle_braidW_on (m : Charged.KeptGrade period) (s : Bool) (t : ι) :
    ProbeHalfBraid ((bundleMixed lxfer W).mix s t) ((S.W m.1).pass s) ((bundlePassW M lxfer W m).pass t) := by
  rw [shore_W_pass_kept M m s]
  exact bundleLegOne_braid_on M lxfer W _ s t

/-- **The half-braid of a bundle and an outer code through the left carrier of a kept grade** (Lemma 15.67). -/
theorem bundle_braidW_no (m : Charged.KeptGrade period) (s : Bool) (t : ι) :
    ProbeHalfBraid ((bundleMixed lxfer W).mix s t)ᴴ ((bundlePassW M lxfer W m).pass t) ((S.W m.1).pass s) := by
  rw [shore_W_pass_kept M m s]
  exact bundleLegOne_braid_no M lxfer W _ s t

/-- The passage of a bundle through the leg slides to its passage through the right carrier along the source. -/
theorem bundlePassV_slide (m : Charged.KeptGrade period) (t : ι) (a c : (W t).B.L) :
    passageBlock ((bundleLegOne M lxfer W (keptLeg m)).pass t) a c * legSource (D := D) (keptLeg m) =
      legSource (D := D) (keptLeg m) * passageBlock ((bundlePassV M lxfer W m).pass t) a c := by
  rw [bundlePassV_pass, transportCodePassage_block, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, (legSource_unitary M (keptLeg m)).2, Matrix.one_mul]

/-- **The half-braid of an outer code and a bundle through the right carrier of a kept grade** (Lemma 15.67). -/
theorem bundle_braidV_on (m : Charged.KeptGrade period) (s : Bool) (t : ι) :
    ProbeHalfBraid ((bundleMixed lxfer W).mix s t) ((S.V m.1).pass s) ((bundlePassV M lxfer W m).pass t) := by
  rw [shore_V_pass_kept M m s]
  exact (bundleLegOne_braid_on M lxfer W (keptLeg m) s t).restrict (legSource (D := D) (keptLeg m))
    (legSource_unitary M (keptLeg m)).1 (shore_V_hom_kept M (keptLeg m) s)
    (bundlePassV_slide M lxfer W m t)

/-- **The half-braid of a bundle and an outer code through the right carrier of a kept grade** (Lemma 15.67). -/
theorem bundle_braidV_no (m : Charged.KeptGrade period) (s : Bool) (t : ι) :
    ProbeHalfBraid ((bundleMixed lxfer W).mix s t)ᴴ ((bundlePassV M lxfer W m).pass t) ((S.V m.1).pass s) := by
  rw [shore_V_pass_kept M m s]
  exact (bundleLegOne_braid_no M lxfer W (keptLeg m) s t).restrict (legSource (D := D) (keptLeg m))
    (legSource_unitary M (keptLeg m)).1 (bundlePassV_slide M lxfer W m t)
    (shore_V_hom_kept M (keptLeg m) s)

end Kept

end SymPlGH.Paper.Section15Steps

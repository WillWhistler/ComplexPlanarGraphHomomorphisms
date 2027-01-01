module

public import SymPlGH.Paper.Section14StepsSystemHoldsWeights
public import SymPlGH.Paper.Section14StepsWeightLemmaWires
public import SymPlGH.Paper.Section14StepsSquareRangeFull
public import SymPlGH.Paper.Section14StepsRealisableAlgebra
public import SymPlGH.Paper.Section14StepsRealisableFamilies
public import SymPlGH.Paper.Section14StepsDecompositions
public import SymPlGH.Problem.RouteSAssembly

@[expose] public section

attribute [local simp] Function.swap

/-!
# The wire types of the system at the datum (Section 14.6, Lemma 14.19)

At an even datum of two-power period, the weights of the two sides are the nonzero fields; a weight at the degree
`2j` has the half-degree `j ∈ {1, …, h}`, `2h` the period, and its conjugate is the field of the mirror label.

* `WeightL`, `WeightR`, `halfL`, `halfR` : the weights of the two sides and their half-degrees;
* `grade_halfR`, `grade_conj_halfR` (and the left ones) : the degree laws of a weight and of its conjugate;
* `holdsWeights_datum_step4` (**Lemma 14.19**): the conclusion of `holdsWeights_datum`, with the class wires the
  strings of `j` copies of `ℚ'`, `ℚ`, the wires `ℕ_L`, `ℕ_R` the least algebras of the sides (Lemma 14.17) as
  displacement wires, and the displacement wires `D_L`, `D_R` of the system those of Step 4: each realisable on the
  matrices of its colour wire, and every realisable displacement wire of the side one of them up to its projection;
* `holdsWeights_datum` (**Lemma 14.19**): at finite type at the boundaries of Steps 1 to 5, the wire system of
  the two strings `𝕎^{(1)} ℕ_L`, `𝕎^{(1)} ℕ_R`, the class wires, the strings `𝕏_f` of the weights and the
  displacement wires of Step 4, with the listed readouts, satisfies (W1) to (W4) and holds the weights: its
  realisable vectors `s_j`, `w_f`, `e` satisfy the entrance identities.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSystemDatum

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsChannel
  SymPlGH.Paper.StepsCommutant SymPlGH.Paper.StepsOtherPassage SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsOtherColour SymPlGH.Paper.StepsWeight SymPlGH.Paper.StepsWireSystem
  SymPlGH.Paper.StepsSquareRange SymPlGH.Paper.StepsSystemHolds SymPlGH.TwoSorted
open scoped ComplexConjugate

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "C" => blockMatrix D
local notation "site[" s "]" => (fun _ : Fin 1 => s)

/-- **The weights of the right side**: the nonzero right fields. -/
def WeightR : Type := {m : Fin D.presentation.rightFields.length // D.presentation.rightFields.get m ≠ 0}

/-- **The weights of the left side**: the nonzero left fields. -/
def WeightL : Type := {m : Fin D.presentation.leftFields.length // D.presentation.leftFields.get m ≠ 0}

instance : Fintype (WeightR D) := by unfold WeightR; classical exact inferInstance
instance : Fintype (WeightL D) := by unfold WeightL; classical exact inferInstance

/-- The half-degree of a weight of the right side: half its grade, and `h` at the grade `0`. -/
def halfR (period : ℕ) (w : WeightR D) : ℕ :=
  if D.residuePalette.right_grade w.1 = 0 then period / 2 else D.residuePalette.right_grade w.1 / 2

/-- The half-degree of a weight of the left side. -/
def halfL (period : ℕ) (w : WeightL D) : ℕ :=
  if D.residuePalette.left_grade w.1 = 0 then period / 2 else D.residuePalette.left_grade w.1 / 2

variable {D}

theorem table_single {α K : Type} [Field K] (fields : List (α → K)) (m : Fin fields.length) :
    gradedProductTable fields [m] = fields.get m := by
  simp [gradedProductTable]

variable {period : ℕ} (even : FramedCyclicPresentation.IsEvenDatum D period)
  (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)

include even leftDivides rightDivides in
/-- **A weight of the right side has an even grade** (the datum is even). -/
theorem even_gradeR (w : WeightR D) : Even (D.residuePalette.right_grade w.1) := by
  have hloc : FramedCyclicPresentation.localPalette D period = D.residuePalette :=
    D.residuePalette.phaseLoosened_eq_of_orders_dvd leftDivides rightDivides
  have z := even.rightOddZero
  rw [hloc] at z
  by_contra h
  apply w.2
  rw [← table_single]
  exact z [w.1] (by simpa using Nat.not_even_iff_odd.mp h)

include even leftDivides rightDivides in
/-- **A weight of the left side has an even grade.** -/
theorem even_gradeL (w : WeightL D) : Even (D.residuePalette.left_grade w.1) := by
  have hloc : FramedCyclicPresentation.localPalette D period = D.residuePalette :=
    D.residuePalette.phaseLoosened_eq_of_orders_dvd leftDivides rightDivides
  have z := even.leftOddZero
  rw [hloc] at z
  by_contra h
  apply w.2
  rw [← table_single]
  exact z [w.1] (by simpa using Nat.not_even_iff_odd.mp h)

include even leftDivides rightDivides in
theorem two_le_period_even : 2 ≤ period ∧ Even period := by
  have hloc : FramedCyclicPresentation.localPalette D period = D.residuePalette :=
    D.residuePalette.phaseLoosened_eq_of_orders_dvd leftDivides rightDivides
  have hE := even.leftEven
  rw [hloc] at hE
  obtain ⟨k, hk⟩ := even.entryPower
  have pp : 0 < period := by rw [hk]; positivity
  have e2 : Even period := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hE).trans leftDivides)
  obtain ⟨c, hc⟩ := e2
  exact ⟨by omega, ⟨c, hc⟩⟩

include even leftDivides rightDivides in
theorem halfR_mem (w : WeightR D) : 1 ≤ halfR D period w ∧ halfR D period w ≤ period / 2 := by
  obtain ⟨wide, -⟩ := two_le_period_even even leftDivides rightDivides
  obtain ⟨g, hg⟩ := even_gradeR even leftDivides rightDivides w
  have lt := D.residuePalette.rightGrade_lt w.1
  have le := Nat.le_of_dvd (by omega) rightDivides
  unfold halfR
  split_ifs with h0 <;> omega

include even leftDivides rightDivides in
theorem halfL_mem (w : WeightL D) : 1 ≤ halfL D period w ∧ halfL D period w ≤ period / 2 := by
  obtain ⟨wide, -⟩ := two_le_period_even even leftDivides rightDivides
  obtain ⟨g, hg⟩ := even_gradeL even leftDivides rightDivides w
  have lt := D.residuePalette.leftGrade_lt w.1
  have le := Nat.le_of_dvd (by omega) leftDivides
  unfold halfL
  split_ifs with h0 <;> omega

include even leftDivides rightDivides in
/-- **The degree law of a weight of the right side**: its grade is `2j` modulo the order of the side. -/
theorem grade_halfR (w : WeightR D) :
    ((([w.1].map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
      ((2 * (halfR D period w : ℤ) : ℤ) : ZMod D.residuePalette.rightOrder) := by
  obtain ⟨-, e2⟩ := two_le_period_even even leftDivides rightDivides
  obtain ⟨g, hg⟩ := even_gradeR even leftDivides rightDivides w
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  unfold halfR
  split_ifs with h0
  · rw [h0]
    have : 2 * (period / 2) = period := Nat.mul_div_cancel' (even_iff_two_dvd.mp e2)
    have hz : ((period : ℕ) : ZMod D.residuePalette.rightOrder) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr rightDivides
    have e : ((2 * ((period / 2 : ℕ) : ℤ) : ℤ) : ZMod D.residuePalette.rightOrder) =
        ((2 * (period / 2) : ℕ) : ZMod D.residuePalette.rightOrder) := by
      simp only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat]
    rw [e, this, hz]
    simp
  · have : 2 * (D.residuePalette.right_grade w.1 / 2) = D.residuePalette.right_grade w.1 := by omega
    have e : ((2 * ((D.residuePalette.right_grade w.1 / 2 : ℕ) : ℤ) : ℤ) : ZMod D.residuePalette.rightOrder) =
        ((2 * (D.residuePalette.right_grade w.1 / 2) : ℕ) : ZMod D.residuePalette.rightOrder) := by
      simp only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat]
    rw [e, this]

include even leftDivides rightDivides in
theorem grade_halfL (w : WeightL D) :
    ((([w.1].map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) =
      ((2 * (halfL D period w : ℤ) : ℤ) : ZMod D.residuePalette.leftOrder) := by
  obtain ⟨-, e2⟩ := two_le_period_even even leftDivides rightDivides
  obtain ⟨g, hg⟩ := even_gradeL even leftDivides rightDivides w
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  unfold halfL
  split_ifs with h0
  · rw [h0]
    have : 2 * (period / 2) = period := Nat.mul_div_cancel' (even_iff_two_dvd.mp e2)
    have hz : ((period : ℕ) : ZMod D.residuePalette.leftOrder) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr leftDivides
    have e : ((2 * ((period / 2 : ℕ) : ℤ) : ℤ) : ZMod D.residuePalette.leftOrder) =
        ((2 * (period / 2) : ℕ) : ZMod D.residuePalette.leftOrder) := by
      simp only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat]
    rw [e, this, hz]
    simp
  · have : 2 * (D.residuePalette.left_grade w.1 / 2) = D.residuePalette.left_grade w.1 := by omega
    have e : ((2 * ((D.residuePalette.left_grade w.1 / 2 : ℕ) : ℤ) : ℤ) : ZMod D.residuePalette.leftOrder) =
        ((2 * (D.residuePalette.left_grade w.1 / 2) : ℕ) : ZMod D.residuePalette.leftOrder) := by
      simp only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat]
    rw [e, this]

include even leftDivides rightDivides in
/-- **The degree law of the conjugate of a weight of the right side**, the field of the mirror label. -/
theorem grade_conj_halfR (M : MarkedMirrorPlacement D.residuePalette) (w : WeightR D) :
    ((([M.rightLabel w.1].map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
      ((-(2 * (halfR D period w : ℤ)) : ℤ) : ZMod D.residuePalette.rightOrder) := by
  have h := grade_halfR even leftDivides rightDivides w
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [M.right_grade, h]
  push_cast; ring

include even leftDivides rightDivides in
theorem grade_conj_halfL (M : MarkedMirrorPlacement D.residuePalette) (w : WeightL D) :
    ((([M.leftLabel w.1].map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) =
      ((-(2 * (halfL D period w : ℤ)) : ℤ) : ZMod D.residuePalette.leftOrder) := by
  have h := grade_halfL even leftDivides rightDivides w
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
  rw [M.left_grade, h]
  push_cast; ring

theorem odd_coprime_pow {k : ℕ} {e : ℤ} (he : Odd e) : e.natAbs.Coprime (2 ^ k) := by
  have h2 : Odd e.natAbs := Int.natAbs_odd.mpr he
  refine Nat.Coprime.pow_right k (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_))
  rintro ⟨c, hc⟩
  obtain ⟨d, hd⟩ := h2
  omega

variable (D) in
/-- The passage of the right colour formed with `Cᵀ` is the passage of the left colour formed with `C` and the
opposite exponents: `P^{(a,b)}_{zx}[Cᵀ] = P'^{(-a,-b)}_{zx}[C]`. -/
theorem Pab_transpose_eq (had : (blockMatrix D).IsHadamard) (a b : ℤ) (z x : Fin q) :
    Pab Cᵀ a b z x = Pab' C (-a) (-b) z x := by
  have e : ∀ x z, rho Cᵀ a b x z = sigma C (-a) (-b) x z := fun x z => funext fun t => by
    simp only [rho, sigma, pw_transpose, Matrix.transpose_apply, StepsWeightRealisable.pw_neg D had, star_star]
  simp only [Pab, Pab', rankOne, e]

include even leftDivides rightDivides in
/-- **Lemma 14.19, the wire types of the system and the entrance** (Step 6), at the datum, with the wire types
named: at an even datum of
two-power period `2h`, at finite type at two neutral terminals of either side, at the five wires of the range of the
squares, at the four legs of each colour wire and at the neutral channel words of the two sides, there are the
square classes `Q` and the data of Lemmas 14.15, 14.17 and 14.18 for the weights of the two sides (the nonzero
fields, at their half-degrees), framed on the matrices of the colour wires: the wire system of the two strings
`𝕎^{(1)} ℕ_L` and `𝕎^{(1)} ℕ_R`, the class wires, the strings `𝕏_f` of the weights and the displacement wires of
Step 4 with their duals, whose listed readouts are the `k_f`, the diagonals and the unit readouts, satisfies (W1)
to (W4), has finitely many wire types, and its realisable vectors `s_j`, `w_f`, `e` satisfy the entrance identities. -/
theorem holdsWeights_datum_step4 (positive : 0 < q) (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (had : (blockMatrix D).IsHadamard)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    (finiteRays : ∀ side : Bool,
      (ResidueBoundaryGadget.rays D.residuePalette (fun _ : Fin 2 => side)).Finite)
    (finiteFive : FiniteAt D (fiveRailWord site[true] site[false] (Fin.append site[true] site[true])))
    (finiteL : FiniteAt D (controlWire D lc).matricesWord) (finiteR : FiniteAt D (controlWire D rc).matricesWord)
    (finiteNL : FiniteAt D (MarkedRectangularOperator.neutralChannelWord false))
    (finiteNR : FiniteAt D (MarkedRectangularOperator.neutralChannelWord true)) :
    ∃ (m : ℕ) (Q : SquareClasses C (Fin m)) (I : SystemInputs C Q (halfL D period) (halfR D period))
      (F : FrameInputs D I) (_ : WeightInputs F (period / 2))
      (H : HoldsWeights I.system (framing F) (period / 2) I.fL (halfL D period) I.fR (halfR D period)),
      Finite I.system.T ∧ (∀ w, I.fL w = fun x => emb (D.presentation.leftFields.get w.1 x)) ∧
      (∀ w, I.fR w = fun y => emb (D.presentation.rightFields.get w.1 y)) ∧
      -- the frame is that of the two colour wires
      F.lc = lc ∧ F.lcR = rc ∧
      -- the class wires of half-degree `j` are the strings of `j` equal wires: `ℚ = 𝕎^{(1)} ℕ_R` (the forms `v_{j,x}`)
      -- and `ℚ' = 𝕎^{(1)} ℕ_L` (the forms `v'_{j,y}`)
      (∀ j, H.classL j = List.replicate j (Sum.inl false, false)) ∧
      (∀ j, H.classR j = List.replicate j (Sum.inl true, true)) ∧
      -- `ℕ_L`, `ℕ_R` are the algebras of the sides as displacement wires, the least algebras of Step 4
      I.NL = StepsDecompositions.DisplacementWire.one I.AL ∧ I.NR = StepsDecompositions.DisplacementWire.one I.AR ∧
      (∀ (L : Type) [Fintype L] [DecidableEq L] (G : L → Matrix (Fin q) (Fin q) ℂ),
        IsMatrixChannel D (controlWire D lc) G → ∀ Y ∈ comm {X | psi G X = X}, ∃ cf, Y = comb I.AL cf) ∧
      (∀ (L : Type) [Fintype L] [DecidableEq L] (G : L → Matrix (Fin q) (Fin q) ℂ),
        IsMatrixChannel D (controlWire D rc) G → ∀ Y ∈ comm {X | psi G X = X}, ∃ cf, Y = comb I.AR cf) ∧
      -- `D_L`, `D_R` are the displacement wires of Step 4: realisable, and every realisable displacement wire of
      -- the side is one of them up to its projection
      (∀ i, RealisableOnMatrices (controlWire D lc) (sop (fun g => (I.DL i).W * I.AL.E g))) ∧
      (∀ M : DisplacementWire I.AL, RealisableOnMatrices (controlWire D lc) (sop (fun g => M.W * I.AL.E g)) →
        ∃ i, StepsDisplacementFrame.dispProj (I.DL i) = StepsDisplacementFrame.dispProj M) ∧
      (∀ i, RealisableOnMatrices (controlWire D rc) (sop (fun g => (I.DR i).W * I.AR.E g))) ∧
      (∀ M : DisplacementWire I.AR, RealisableOnMatrices (controlWire D rc) (sop (fun g => M.W * I.AR.E g)) →
        ∃ i, StepsDisplacementFrame.dispProj (I.DR i) = StepsDisplacementFrame.dispProj M) := by
  have hne : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  obtain ⟨wide, even2⟩ := two_le_period_even even leftDivides rightDivides
  obtain ⟨k, hk⟩ := even.entryPower
  have pp : 0 < period := by omega
  have roots : ∀ x y, blockMatrix D x y ^ period = 1 := fun x y => by
    simp only [blockMatrix, Matrix.of_apply]; rw [← map_pow, torsion, map_one]
  have cop : ∀ e : ℤ, Odd e → e.natAbs.Coprime period := fun e he => by rw [hk]; exact odd_coprime_pow he
  have hadW : ∀ e : ℤ, Odd e → (pw C e).IsHadamard := fun e he => pw_isHadamard had pp roots e (cop e he)
  have hadWT : ∀ e : ℤ, Odd e → (pw Cᵀ e).IsHadamard := fun e he => by
    rw [pw_transpose]; exact (hadW e he).transpose
  have o1 : Odd (1 : ℤ) := odd_one
  have om1 : Odd (-1 : ℤ) := ⟨-1, by norm_num⟩
  have oR : ∀ j : ℕ, Odd ((3 : ℤ) + 2 * (j : ℤ) - 2) := fun j => ⟨j, by ring⟩
  have oL : ∀ j : ℕ, Odd (2 * (j : ℤ) - 1) := fun j => ⟨(j : ℤ) - 1, by ring⟩
  have osub : ∀ e : ℤ, Odd e → Odd (e - 2) := fun e he => he.sub_even ⟨1, by norm_num⟩
  -- the square classes
  obtain ⟨m, Q, half, -, -, -, -, -, -, -, sqA⟩ := squareRange_wire_full D positive wide even2 pp dvd_rfl
    leftDivides rightDivides torsion torsion had lc rc finiteRays
  have five : FiniteAt D (fiveRailWord site[true] site[false] (squareWire D positive lc Q).matrices.word) := by
    have e : (squareWire D positive lc Q).matrices.word = Fin.append site[true] site[true] := by
      funext i; fin_cases i <;> rfl
    rw [e]; exact finiteFive
  -- the algebras of the sides
  obtain ⟨rL, dL, nzL, AL, ⟨EL, hEL, -, hsopL, -⟩, leastL⟩ :=
    exists_sideAlgebraM D lc period pp torsion finiteNL
  obtain ⟨rR, dR, nzR, AR, ⟨ER, hER, -, hsopR, -⟩, leastR⟩ :=
    exists_sideAlgebraM D rc period pp torsion finiteNR
  have chL : IsChannel D (controlWire D lc) AL.E := isChannel_sideE D lc finiteNL AL hEL hsopL
  have chR : IsChannel D (controlWire D rc) AR.E := isChannel_sideE D rc finiteNR AR hER hsopR
  have leastL' : ∀ (L : Type) [Fintype L] [DecidableEq L] (G : L → Matrix (Fin q) (Fin q) ℂ),
      IsMatrixChannel D (controlWire D lc) G → ∀ Y ∈ comm {X | psi G X = X}, ∃ cf, Y = comb AL cf :=
    fun L _ _ G h => leastL G h
  have leastR' : ∀ (L : Type) [Fintype L] [DecidableEq L] (G : L → Matrix (Fin q) (Fin q) ℂ),
      IsMatrixChannel D (controlWire D rc) G → ∀ Y ∈ comm {X | psi G X = X}, ∃ cf, Y = comb AR cf :=
    fun L _ _ G h => leastR G h
  -- the passage of the other colour through the wires of channels on the matrices (Step 4)
  have memL : ∀ (N : DisplacementWire AL), RealisableOnMatrices (controlWire D lc) (sop (fun g => N.W * AL.E g)) →
      ∀ (u u' : ℤ), Odd u → Odd u' → ∀ yh y g, kap C u u' yh y (basis N g) ∈ Submodule.span ℂ (Set.range (basis N)) :=
    fun N hN u u' hu hu' yh y g => by
      have hK := StepsDisplacementWires.isMatrixChannel_kapFamilyW_of_sop D pp torsion had positive lc rc pp dvd_rfl
        leftDivides rightDivides torsion (cop u hu) (cop u' hu') (hadW u hu) (hadW u' hu') N hN
      exact StepsOtherPassageChannel.kap_mem_of_normal N (hadW u hu) (hadW u' hu')
        (hK.finitePowerRays_psi period pp torsion finiteL) (leastL _ hK) yh y g
  have mem_r : ∀ (N : DisplacementWire AR), RealisableOnMatrices (controlWire D rc) (sop (fun g => N.W * AR.E g)) →
      ∀ (u u' : ℤ), Odd u → Odd u' → ∀ yh y g, kap Cᵀ u u' yh y (basis N g) ∈ Submodule.span ℂ (Set.range (basis N)) :=
    fun N hN u u' hu hu' yh y g => by
      have hK := StepsDisplacementWires.isMatrixChannel_kapFamilyW_of_sop_right D pp torsion had positive lc rc pp
        dvd_rfl leftDivides rightDivides torsion (cop u hu) (cop u' hu') (hadWT u hu) (hadWT u' hu') N hN
      exact StepsOtherPassageChannel.kap_mem_of_normal N (hadWT u hu) (hadWT u' hu')
        (hK.finitePowerRays_psi period pp torsion finiteR) (leastR _ hK) yh y g
  -- the algebras as displacement wires
  have sNL : RealisableOnMatrices (controlWire D lc)
      (sop (fun g => (StepsDecompositions.DisplacementWire.one AL).W * AL.E g)) := by
    have e : (fun g => (StepsDecompositions.DisplacementWire.one AL).W * AL.E g) = AL.E :=
      funext fun g => Matrix.one_mul _
    rw [e]; exact chL.realisableOnMatrices period pp torsion
  have sNR : RealisableOnMatrices (controlWire D rc)
      (sop (fun g => (StepsDecompositions.DisplacementWire.one AR).W * AR.E g)) := by
    have e : (fun g => (StepsDecompositions.DisplacementWire.one AR).W * AR.E g) = AR.E :=
      funext fun g => Matrix.one_mul _
    rw [e]; exact chR.realisableOnMatrices period pp torsion
  -- the displacement wires of Step 4
  obtain ⟨kL, DLw, hDL, cDL⟩ := StepsDisplacementWiresProj.exists_displacementWires D lc finiteL AL
  obtain ⟨kR, DRw, hDR, cDR⟩ := StepsDisplacementWiresProj.exists_displacementWires D rc finiteR AR
  -- the weights
  have fRne : ∀ w : WeightR D, (fun y => emb (D.presentation.rightFields.get w.1 y)) ≠ 0 := fun w h =>
    w.2 (funext fun y => (map_eq_zero emb).mp (congrFun h y))
  have fLne : ∀ w : WeightL D, (fun x => emb (D.presentation.leftFields.get w.1 x)) ≠ 0 := fun w h =>
    w.2 (funext fun x => (map_eq_zero emb).mp (congrFun h x))
  have wr := fun w : WeightR D => StepsWeightLemmaWires.weight_lemma_right D pp torsion had positive lc rc pp
    dvd_rfl leftDivides rightDivides torsion finiteL finiteNL (cop _ (oR (halfR D period w))) (cop 1 o1)
    (hadW _ (oR (halfR D period w))) (hadW 1 o1) (fRne w) [w.1] [lc.mirror.rightLabel w.1]
    (fun y => by rw [table_single]) (fun y => by rw [table_single]; exact lc.right w.1 y)
    (by rw [grade_halfR even leftDivides rightDivides w]; congr 1; ring)
    (by rw [grade_conj_halfR even leftDivides rightDivides lc.mirror w]; congr 1; ring) leastL' chL
  have wl := fun w : WeightL D => StepsWeightLemmaWires.weight_lemma_left D pp torsion had positive lc rc pp
    dvd_rfl leftDivides rightDivides torsion finiteR finiteNR (cop _ (oL (halfL D period w))) (cop (-1) om1)
    (hadWT _ (oL (halfL D period w))) (hadWT (-1) om1) (fLne w) [w.1] [lc.mirror.leftLabel w.1]
    (fun x => by rw [table_single]) (fun x => by rw [table_single]; exact lc.left w.1 x)
    (by rw [grade_halfL even leftDivides rightDivides w]; congr 1; ring)
    (by rw [grade_conj_halfL even leftDivides rightDivides lc.mirror w]; congr 1; ring) leastR' chR
  choose PYR MR JR sMR memMR projMR hPHR hPIR hPR cR hJR lR mR colR using wr
  choose PYL ML JL sML memML projML hPHL hPIL hPL cL hJL lL mL colL using wl
  have hjL : ∀ w : WeightL D, -(2 * (halfL D period w : ℤ) - 1) = 1 - 2 * (halfL D period w : ℤ) :=
    fun w => by ring
  let I : SystemInputs C Q (halfL D period) (halfR D period) :=
  { hne := hne
    hC := had
    h1 := hadW 1 o1
    hadW := hadW
    passW := fun e he => by
      obtain ⟨-, -, -, -, -, -, PL, PR, -⟩ := sqA pp e (cop e he) (cop _ (osub e he))
      exact ⟨PL, PR⟩
    runsW := fun e he => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, runs⟩ := sqA pp e (cop e he) (cop _ (osub e he))
      exact runs five
    commW := fun e he x z => by
      obtain ⟨rhoR, -⟩ := sqA pp e (cop e he) (cop _ (osub e he))
      simp only [Pab, rankOne, Matrix.mul_smul, Matrix.smul_mul]
      rw [commute_vecMulVec Q.eW Q.eW_iso _ (rhoR z x)]
    commW' := fun e he yh y => by
      obtain ⟨-, sigR, -⟩ := sqA pp e (cop e he) (cop _ (osub e he))
      simp only [Pab', rankOne, Matrix.mul_smul, Matrix.smul_mul, Q.T_proj]
      rw [commute_vecMulVec Q.eWL Q.eWL_iso _ (sigR y yh)]
    matchedR := fun e he y => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, mRs, -⟩ := sqA pp e (cop e he) (cop _ (osub e he))
      have h : phiR Q y = Q.qv y := by
        rw [Q.qv_eq]; funext J
        by_cases hJ : Q.clR y = J
        · subst hJ; simp [phiR]
        · simp [phiR, hJ, Pi.single_apply, Ne.symm hJ]
      rw [h]; exact mRs y
    matchedL := fun e he x => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, mLs, -⟩ := sqA pp e (cop e he) (cop _ (osub e he))
      exact mLs x
    rL := rL
    dL := dL
    rR := rR
    dR := dR
    nzL := nzL
    nzR := nzR
    AL := AL
    AR := AR
    NL := StepsDecompositions.DisplacementWire.one AL
    NR := StepsDecompositions.DisplacementWire.one AR
    passNL := dispType_isPassed _ (hadW (-1) om1) (hadW 1 o1) (memL _ sNL (-1) 1 om1 o1)
    runsNL := dispType_runsFrom _ (hadW (-1) om1) (hadW 1 o1) (memL _ sNL (-1) 1 om1 o1)
    passNR := dispTypeR_isPassed (hadWT 1 o1) (hadWT (-1) om1) (mem_r _ sNR 1 (-1) o1 om1)
    runsNR := dispTypeR_runsFrom had pp roots (cop 1 o1) (cop (-1) om1) (mem_r _ sNR 1 (-1) o1 om1)
    MR := MR
    JR := JR
    PYR := PYR
    passMR := fun w => dispType_isPassed _ (hadW _ (oR _)) (hadW 1 o1) (memMR w)
    memMR := memMR
    hPHR := hPHR
    hPIR := hPIR
    hJR := hJR
    commR := cR
    leftR := lR
    matchR := mR
    ML := ML
    JL := JL
    PYL := PYL
    passML := fun w => dispTypeR_isPassed (hadWT _ (oL _)) (hadWT (-1) om1) (memML w)
    memML := memML
    hadTL := fun w => ⟨hadWT _ (oL _), hadWT (-1) om1⟩
    runsML := fun w => by
      have h := dispTypeR_runsFrom had pp roots (cop _ (oL _)) (cop (-1) om1) (memML w)
      rwa [hjL w, neg_neg] at h
    hPHL := hPHL
    hPIL := hPIL
    hJL := hJL
    hermL := fun w yh y => (Pab'_passageArray (hadW _ ⟨-(halfL D period w : ℤ), by ring⟩) (hadW 1 o1)).herm yh y
    commL := fun w yh y => by
      have h := cL w yh y
      rwa [Pab_transpose_eq D had, hjL w, neg_neg] at h
    leftL := fun w yh y => by
      have h := lL w yh y
      rwa [Pab_transpose_eq D had, hjL w, neg_neg] at h
    matchL := mL
    runsMR := fun w => dispType_runsFrom _ (hadW _ (oR _)) (hadW 1 o1) (memMR w)
    kL := kL
    kR := kR
    DL := DLw
    DR := DRw
    memDL := fun i => memL (DLw i) (hDL i) 1 1 o1 o1
    memDR := fun i => mem_r (DRw i) (hDR i) (-1) (-1) om1 om1
    runsDR := fun i => by
      have h := dispTypeR_runsFrom had pp roots (cop (-1) om1) (cop (-1) om1) (mem_r (DRw i) (hDR i) (-1) (-1) om1 om1)
      rwa [neg_neg] at h
    memNL := memL _ sNL (-1) 1 om1 o1
    memNR := mem_r _ sNR 1 (-1) o1 om1
    fL := fun w x => emb (D.presentation.leftFields.get w.1 x)
    fR := fun w y => emb (D.presentation.rightFields.get w.1 y)
    hPL := hPL
    hPR := hPR
    colL := colL
    colR := colR }
  let F : FrameInputs D I :=
  { positive := positive
    lc := lc
    lcR := rc
    projNL := StepsDisplacementWiresProj.dispProj_of_sop D lc _ sNL
    projNR := StepsDisplacementWiresProj.dispProj_of_sop D rc _ sNR
    projMR := projMR
    projML := projML
    projDL := fun i => StepsDisplacementWiresProj.dispProj_of_sop D lc _ (hDL i)
    projDR := fun i => StepsDisplacementWiresProj.dispProj_of_sop D rc _ (hDR i) }
  have h2 : 2 * (period / 2) = period := Nat.mul_div_cancel' (even_iff_two_dvd.mp even2)
  let W : WeightInputs F (period / 2) :=
  { hh := half
    h_pos := by omega
    divL := by rw [h2]; exact leftDivides
    divR := by rw [h2]; exact rightDivides
    torsion := by rw [h2]; exact torsion
    jL_mem := halfL_mem even leftDivides rightDivides
    jR_mem := halfR_mem even leftDivides rightDivides
    marksL := fun w => [w.1]
    conjMarksL := fun w => [lc.mirror.leftLabel w.1]
    hfL := fun w x => congrArg emb (congrFun (table_single _ _) x)
    hfL' := fun w x => (congrArg emb (congrFun (table_single _ _) x)).trans (lc.left w.1 x)
    gradeL := grade_halfL even leftDivides rightDivides
    gradeL' := grade_conj_halfL even leftDivides rightDivides lc.mirror
    marksR := fun w => [w.1]
    conjMarksR := fun w => [lc.mirror.rightLabel w.1]
    hfR := fun w y => congrArg emb (congrFun (table_single _ _) y)
    hfR' := fun w y => (congrArg emb (congrFun (table_single _ _) y)).trans (lc.right w.1 y)
    gradeR := grade_halfR even leftDivides rightDivides
    gradeR' := grade_conj_halfR even leftDivides rightDivides lc.mirror }
  refine ⟨m, Q, I, F, W, holdsWeights F W, ?_, fun w => rfl, fun w => rfl, rfl, rfl, fun j => rfl, fun j => rfl,
    rfl, rfl, leastL', leastR', hDL, cDL, hDR, cDR⟩
  show Finite (Bool ⊕ (WeightL D ⊕ WeightR D) ⊕ (Fin kL ⊕ Fin kR))
  infer_instance

include even leftDivides rightDivides in
/-- **Lemma 14.19, the wire types of the system and the entrance** (Step 6), at the datum: at an even datum of
two-power period `2h`, at finite type at two neutral terminals of either side, at the five wires of the range of the
squares, at the four legs of each colour wire and at the neutral channel words of the two sides, there are the
square classes `Q` and the data of Lemmas 14.15, 14.17 and 14.18 for the weights of the two sides (the nonzero
fields, at their half-degrees), framed on the matrices of the colour wires: the wire system of the two strings
`𝕎^{(1)} ℕ_L` and `𝕎^{(1)} ℕ_R`, the class wires, the strings `𝕏_f` of the weights and the displacement wires of
Step 4 with their duals, whose listed readouts are the `k_f`, the diagonals and the unit readouts, satisfies (W1)
to (W4), has finitely many wire types, and its realisable vectors `s_j`, `w_f`, `e` satisfy the entrance identities. -/
theorem holdsWeights_datum (positive : 0 < q) (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (had : (blockMatrix D).IsHadamard)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    (finiteRays : ∀ side : Bool,
      (ResidueBoundaryGadget.rays D.residuePalette (fun _ : Fin 2 => side)).Finite)
    (finiteFive : FiniteAt D (fiveRailWord site[true] site[false] (Fin.append site[true] site[true])))
    (finiteL : FiniteAt D (controlWire D lc).matricesWord) (finiteR : FiniteAt D (controlWire D rc).matricesWord)
    (finiteNL : FiniteAt D (MarkedRectangularOperator.neutralChannelWord false))
    (finiteNR : FiniteAt D (MarkedRectangularOperator.neutralChannelWord true)) :
    ∃ (m : ℕ) (Q : SquareClasses C (Fin m)) (I : SystemInputs C Q (halfL D period) (halfR D period))
      (F : FrameInputs D I) (_ : WeightInputs F (period / 2)),
      Finite I.system.T ∧ (∀ w, I.fL w = fun x => emb (D.presentation.leftFields.get w.1 x)) ∧
      (∀ w, I.fR w = fun y => emb (D.presentation.rightFields.get w.1 y)) ∧
      Nonempty (HoldsWeights I.system (framing F) (period / 2) I.fL (halfL D period) I.fR (halfR D period)) := by
  obtain ⟨m, Q, I, F, W, H, fin, hL, hR, -⟩ := holdsWeights_datum_step4 even leftDivides rightDivides positive torsion
    had lc rc finiteRays finiteFive finiteL finiteR finiteNL finiteNR
  exact ⟨m, Q, I, F, W, fin, hL, hR, ⟨H⟩⟩

end SymPlGH.Paper.StepsSystemDatum

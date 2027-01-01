module

public import SymPlGH.Paper.Section14WireSystemBVFormSides
public import SymPlGH.Paper.Section14StepsSideAlgebraClauses

/-!
# Lemma 14.20 (a), (b): the base-vector form on the strings of the system, and law (B4)

For the wire system of Lemma 14.19 with the base vectors of Step 4 (`systemBase I`, framed by `framing F`), every box
on a string `𝕐` is one base-vector form `J(β_{𝕹'} ⊗ β_𝕹)` (`isForm_of_isBox`, Lemma 14.20 (a)): for a realisable
`ψ ≠ 0` the matrices of `ψ` lie in the dual of a displacement wire `𝕹 = 𝔻_i` of the left side, and
`j_ψ : 𝕹 → 𝕐` is realisable, sends `β_𝕹` to `ψ` and commutes with the passages of the left colour; the bent vector
`ψ^♭` on `𝕐 𝕹^∨` is transparent to the left colour, so the map `j_♭ : 𝕹' → 𝕐 𝕹^∨` of the right side, with
`𝕹' = 𝔻'_j`, commutes with the passages of both colours; and the unbent map `J : 𝕹' 𝕹 → 𝕐` is a map of the system
sending `β_{𝕹'} ⊗ β_𝕹` to `ψ`. Hence every box is a finite sum of base-vector forms (`formSums`, law (B4), and
Lemma 14.20 (b)).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.StepsSystemBV

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsWireSystem SymPlGH.Paper.StepsEntranceBoxes SymPlGH.Paper.StepsRuns
  SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsDisplacementFrame SymPlGH.Paper.StepsChannel
  SymPlGH.Paper.StepsChannelBridge SymPlGH.Paper.StepsBaseVectorMap SymPlGH.Paper.StepsSystemHolds
  SymPlGH.Paper.StepsSquareRange SymPlGH.Paper.StepsCommutant
open scoped Kronecker

variable {Y X Z : Type} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

theorem unbent_mulVec (j : Matrix (Y × X) Z ℂ) (a : Z → ℂ) (b : X → ℂ) :
    unbent j *ᵥ (fun p : Z × X => a p.1 * b p.2) = fun μ => ∑ g, b g * (j *ᵥ a) (μ, g) := by
  funext μ
  simp only [unbent, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem baseBendVec_mulVec_e₀ {r : ℕ} [NeZero r] (J : Matrix Y (Fin r) ℂ) (μ : Y) :
    ∑ g, StepsBaseVector.e₀ g * baseBendVec J (μ, g) = (J *ᵥ StepsBaseVector.e₀) μ := by
  simp only [baseBendVec, mulVec, dotProduct, StepsBaseVector.e₀]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

section System

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {Cl : Type} [Fintype Cl] [DecidableEq Cl] {Q : SquareClasses (blockMatrix D) Cl} {WL WR : Type}
  [Fintype WL] [Fintype WR] {jL : WL → ℕ} {jR : WR → ℕ} {I : SystemInputs (blockMatrix D) Q jL jR}
  (F : FrameInputs D I) {period : ℕ} (periodPositive : 0 < period)
  (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
  (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (had : (blockMatrix D).IsHadamard)
  (cop : ∀ e : ℤ, Odd e → e.natAbs.Coprime period)
  (finiteL : FiniteAt D (controlWire D F.lc).matricesWord) (finiteR : FiniteAt D (controlWire D F.lcR).matricesWord)
  (leastL : ∀ (L : Type) [Fintype L] [DecidableEq L] (G : L → Matrix (Fin q) (Fin q) ℂ),
    IsMatrixChannel D (controlWire D F.lc) G → ∀ Y ∈ comm {X | psi G X = X}, ∃ cf, Y = comb I.AL cf)
  (leastR : ∀ (L : Type) [Fintype L] [DecidableEq L] (G : L → Matrix (Fin q) (Fin q) ℂ),
    IsMatrixChannel D (controlWire D F.lcR) G → ∀ Y ∈ comm {X | psi G X = X}, ∃ cf, Y = comb I.AR cf)
  (complL : ∀ M : DisplacementWire I.AL, RealisableOnMatrices (controlWire D F.lc) (sop (fun g => M.W * I.AL.E g)) →
    ∃ i, dispProj (I.DL i) = dispProj M)
  (complR : ∀ M : DisplacementWire I.AR, RealisableOnMatrices (controlWire D F.lcR) (sop (fun g => M.W * I.AR.E g)) →
    ∃ i, dispProj (I.DR i) = dispProj M)
  (hNL : I.NL = StepsDecompositions.DisplacementWire.one I.AL)
  (hNR : I.NR = StepsDecompositions.DisplacementWire.one I.AR)

include periodPositive leftDivides rightDivides torsion had cop finiteL finiteR leastL leastR complL complR hNL hNR

/-- **Lemma 14.20 (a), the base-vector form, on the strings of the system**: every box on a string is one
base-vector form `J(β_{𝕹'} ⊗ β_𝕹)`, with a displacement wire `𝕹'` of the right side and `𝕹` of the left; the zero
vector is the form with `J = 0`. -/
theorem isForm_of_isBox [Nonempty (Fin q)] (s : Str I.system.T) (v : s.wt.X → ℂ)
    (hv : IsBox (framing F) F.lc s v) : (systemBase I).IsForm (framing F) F.lc s v := by
  by_cases h0 : v = 0
  · refine ⟨none, none, 0, ⟨Or.inl rfl, fun z x => by simp, fun yh y => by simp⟩, ?_⟩
    rw [h0, Matrix.zero_mulVec]
  have hv' : RealisableVector (Str.frame (framing F) F.lc s) v := hv.resolve_left h0
  have roots : ∀ x y, blockMatrix D x y ^ period = 1 := fun x y => by
    simp only [blockMatrix, Matrix.of_apply]; rw [← map_pow, torsion, map_one]
  have hEL : IsMatrixChannel D (controlWire D F.lc) I.AL.E :=
    isMatrixChannel_E F.lc (by rw [← hNL]; exact F.projNL)
  have hER : IsMatrixChannel D (controlWire D F.lcR) I.AR.E :=
    isMatrixChannel_E F.lcR (by rw [← hNR]; exact F.projNR)
  -- the left colour: `j_ψ : 𝕹 → 𝕐`
  have hfL := system_passL F periodPositive leftDivides rightDivides torsion had cop s
  obtain ⟨M, hMs, hMm⟩ := exists_wire_of_vectorC F.lc periodPositive torsion I.AL finiteL leastL hEL _ hfL
    (str_blocksL s) h0 hv'
  obtain ⟨i, hi⟩ := complL M hMs
  have hmemL : ∀ μ, vecMatrices s.wt.L v μ ∈ Submodule.span ℂ (Set.range (basis (dualWire (I.DL i)))) :=
    fun μ => mem_dual_of_adj (by rw [StepsSideAlgebraClauses.span_eq_of_dispProj_eq hi]; exact hMm μ)
  have baseL : jmap s.wt.L v (I.DL i) *ᵥ StepsBaseVector.e₀ = v := by
    have := jmap_base (dualWire (I.DL i)) (str_blocksL s) hmemL
    rwa [dualWire_dualWire] at this
  have commL : ∀ z x, s.wt.L z x * jmap s.wt.L v (I.DL i) =
      jmap s.wt.L v (I.DL i) * StepsDisplacement.pass (I.DL i) z x := fun z x => by
    have := jmap_comm (dualWire (I.DL i)) (str_blocksL s) hmemL z x
    rwa [dualWire_dualWire] at this
  obtain ⟨e, he, realL⟩ := jmap_scaledC F.lc _ hfL hv' (I.DL i) (F.projDL i)
  -- the bent vector on `𝕐 𝕹^∨`
  set s' : Str I.system.T := Str.cat s (Str.dual ((systemBase I).strL (some i)))
  have : Nonempty ((systemBase I).strL (some i)).wt.X := ⟨(0 : Fin I.rL)⟩
  have : Nonempty ((systemBase I).strL (some i)).dual.wt.X := ⟨(0 : Fin I.rL)⟩
  have hψ : RealisableVector (Str.frame (framing F) F.lc s') (baseBendVec (jmap s.wt.L v (I.DL i))) :=
    baseBendVec_realisable _ _ he realL
  have hψ0 : baseBendVec (jmap s.wt.L v (I.DL i)) ≠ 0 := by
    intro h
    apply h0
    rw [← baseL]
    funext μ
    rw [← baseBendVec_mulVec_e₀, h]
    simp
  have hBL : PassageArray (I.system.type ((systemBase I).dispL i)).L := (I.system.W2 _).1
  have transp : ∀ z x, s'.wt.L z x *ᵥ baseBendVec (jmap s.wt.L v (I.DL i)) =
      if z = x then baseBendVec (jmap s.wt.L v (I.DL i)) else 0 := baseBendVec_transparent hBL commL
  -- the right colour: `j_♭ : 𝕹' → 𝕐 𝕹^∨`
  have hfR := system_passR F periodPositive leftDivides rightDivides torsion had cop s'
  obtain ⟨M', hM's, hM'm⟩ := exists_wire_of_vectorC F.lcR periodPositive torsion I.AR finiteR leastR hER _ hfR
    (str_blocksR s') hψ0 hψ
  obtain ⟨j, hj⟩ := complR M' hM's
  have hmemR : ∀ μ, vecMatrices s'.wt.R (baseBendVec (jmap s.wt.L v (I.DL i))) μ ∈
      Submodule.span ℂ (Set.range (basis (dualWire (I.DR j)))) :=
    fun μ => mem_dual_of_adj (by rw [StepsSideAlgebraClauses.span_eq_of_dispProj_eq hj]; exact hM'm μ)
  have baseR : jmap s'.wt.R (baseBendVec (jmap s.wt.L v (I.DL i))) (I.DR j) *ᵥ StepsBaseVector.e₀ =
      baseBendVec (jmap s.wt.L v (I.DL i)) := by
    have := jmap_base (dualWire (I.DR j)) (str_blocksR s') hmemR
    rwa [dualWire_dualWire] at this
  have commR : ∀ yh y, s'.wt.R yh y * jmap s'.wt.R (baseBendVec (jmap s.wt.L v (I.DL i))) (I.DR j) =
      jmap s'.wt.R (baseBendVec (jmap s.wt.L v (I.DL i))) (I.DR j) * StepsDisplacement.pass (I.DR j) yh y :=
    fun yh y => by
      have := jmap_comm (dualWire (I.DR j)) (str_blocksR s') hmemR yh y
      rwa [dualWire_dualWire] at this
  have commRL : ∀ z x, s'.wt.L z x * jmap s'.wt.R (baseBendVec (jmap s.wt.L v (I.DL i))) (I.DR j) =
      jmap s'.wt.R (baseBendVec (jmap s.wt.L v (I.DL i))) (I.DR j) *
        StepsOtherPassage.compression (I.DR j) (blockMatrix D)ᵀ (-1) (-1) z x :=
    jmap_comm_other_right had periodPositive roots (str_runsFrom I.system s') transp (I.DR j) (I.memDR j)
  obtain ⟨e', he', realR⟩ := jmap_scaledC F.lcR _ hfR hψ (I.DR j) (F.projDR j)
  -- the unbent map `J : 𝕹' 𝕹 → 𝕐`
  refine ⟨some j, some i, unbent (jmap s'.wt.R (baseBendVec (jmap s.wt.L v (I.DL i))) (I.DR j)),
    ⟨Or.inr ⟨e', he', unbaseBendVec_realisable F.lc _ _ _ realR⟩, fun z x => unbent_comm hBL commRL z x,
      fun yh y => unbent_comm (I.system.W2 _).2 commR yh y⟩, ?_⟩
  have key := unbent_mulVec (jmap s'.wt.R (baseBendVec (jmap s.wt.L v (I.DL i))) (I.DR j)) StepsBaseVector.e₀
    StepsBaseVector.e₀
  refine Eq.trans ?_ key.symm
  rw [baseR]
  funext μ
  exact (congrFun baseL μ).symm.trans (baseBendVec_mulVec_e₀ _ μ).symm

/-- **Law (B4), Lemma 14.20 (b)**: every box on a string of the system is a finite sum of base-vector forms (one form
suffices). -/
theorem formSums [Nonempty (Fin q)] : (systemBase I).FormSums (framing F) F.lc := fun s v hv =>
  ⟨[v], fun φ hφ => by
    rw [List.mem_singleton] at hφ
    subst hφ
    exact isForm_of_isBox F periodPositive leftDivides rightDivides torsion had cop finiteL finiteR leastL leastR
      complL complR hNL hNR s φ hv, by simp⟩

end System

section Datum

open SymPlGH.Paper.StepsSystemDatum

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {period : ℕ} (even : FramedCyclicPresentation.IsEvenDatum D period)
  (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)

local notation "site[" s "]" => (fun _ : Fin 1 => s)

include even leftDivides rightDivides in
/-- **Law (B4) at the datum (Lemma 14.20 (a), (b))**: at an even datum of two-power period `2h`, at finite type at
the boundaries of Steps 1 to 5, the wire system of Lemma 14.19 that holds the weights, with the displacement wires of
Step 4 and their base vectors, has every box on every string equal to one base-vector form; in particular every box
is a finite sum of base-vector forms. -/
theorem formSums_datum [Nonempty (Fin q)] (positive : 0 < q)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (had : (blockMatrix D).IsHadamard)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩
      D.presentation.field.complexEmbedding)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q)
      D.presentation.field.complexEmbedding)
    (finiteRays : ∀ side : Bool,
      (ResidueBoundaryGadget.rays D.residuePalette (fun _ : Fin 2 => side)).Finite)
    (finiteFive : FiniteAt D (fiveRailWord site[true] site[false] (Fin.append site[true] site[true])))
    (finiteL : FiniteAt D (controlWire D lc).matricesWord) (finiteR : FiniteAt D (controlWire D rc).matricesWord)
    (finiteNL : FiniteAt D (MarkedRectangularOperator.neutralChannelWord false))
    (finiteNR : FiniteAt D (MarkedRectangularOperator.neutralChannelWord true)) :
    ∃ (m : ℕ) (Q : SquareClasses (blockMatrix D) (Fin m))
      (I : SystemInputs (blockMatrix D) Q (halfL D period) (halfR D period)) (F : FrameInputs D I)
      (_ : WeightInputs F (period / 2))
      (_ : HoldsWeights I.system (framing F) (period / 2) I.fL (halfL D period) I.fR (halfR D period)),
      F.lc = lc ∧ F.lcR = rc ∧
      (∀ (s : Str I.system.T) (v : s.wt.X → ℂ), IsBox (framing F) F.lc s v →
        (systemBase I).IsForm (framing F) F.lc s v) ∧
      (systemBase I).FormSums (framing F) F.lc := by
  obtain ⟨m, Q, I, F, W, H, -, -, -, hlc, hrc, -, -, hNL, hNR, leastL, leastR, -, complL, -, complR⟩ :=
    holdsWeights_datum_step4 even leftDivides rightDivides positive torsion had lc rc finiteRays finiteFive finiteL
      finiteR finiteNL finiteNR
  obtain ⟨wide, -⟩ := two_le_period_even even leftDivides rightDivides
  obtain ⟨k, hk⟩ := even.entryPower
  have pp : 0 < period := by omega
  have cop : ∀ e : ℤ, Odd e → e.natAbs.Coprime period := fun e he => by
    rw [hk]; exact odd_coprime_pow he
  subst hlc hrc
  exact ⟨m, Q, I, F, W, H, rfl, rfl,
    isForm_of_isBox F pp leftDivides rightDivides torsion had cop finiteL finiteR leastL leastR complL complR hNL hNR,
    formSums F pp leftDivides rightDivides torsion had cop finiteL finiteR leastL leastR complL complR hNL hNR⟩

end Datum

end SymPlGH.Paper.StepsSystemBV



module

public import SymPlGH.Paper.Section14WireSystemSystemReadouts
public import SymPlGH.Paper.Section14WireSystemPassages
public import SymPlGH.Paper.Section14WireSystemBoxes
public import SymPlGH.Paper.Section14StepsSystemDatum
public import SymPlGH.Paper.Section14WireSystemBVFormB4
public import SymPlGH.Paper.Section14WireSystemWeightReadouts

/-!
# Lemma 14.13: finite type provides a wire system with base vectors (Section 14.4)

The wire system of the datum (`SystemInputs.system`), framed on the range of the squares and the displacement wires
on the matrices of the colour wires (`framing`), with the base vectors `X_0` of the displacement wires of Step 4
(`systemBase`), satisfies the laws (B1)–(B6) (`systemBase_laws`):

* (B1), (B3): `systemBase_B1`, `systemBase_B3`;
* (B2): the diagonal block of the own colour sends `X_0` to `√d` times the diagonal readout on `𝕄^∨`
  (`systemBase_B2L_at`, `systemBase_B2R_at`);
* (B4): every box is a finite sum of base-vector forms;
* (B5): the emitted vectors of a base-vector form are boxes (`emittedL_isBox`, `emittedR_isBox`);
* (B6): the value of a closed tree is a box (`closedTree_isBox`): every string is nonempty (`str_nonempty`), the
  colours pass every string by realisable passages with hermitian blocks (`system_passL`, `system_passR`,
  `str_isPassed`), and the listed readouts are realisable (`systemReadL_scaled`, `systemReadR_scaled`, with
  `kfL_scaled`, `kfR_scaled` for the readouts of the weights).

`lemma_14_13`: at an even datum of two-power period, at finite type at the boundaries of Steps 1 to 5, the wire
system of the datum with these base vectors holds the weights and satisfies (B1)–(B6); its wire types are framed by
ranges of realisable projections, its class wires are strings of the wires `𝕎^{(1)} ℕ_R` and the duals of
`𝕎^{(1)} ℕ_L` (the range of the squares followed by a displacement wire), it has finitely many displacement wires on
each side, and its boxes and maps are the realisable vectors and maps (`IsBox`, `IsMap`) and the zeros.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSystemBV

open Matrix SymPlGH SymPlGH.TwoSorted SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsWireSystem
  SymPlGH.Paper.StepsSystemHolds SymPlGH.Paper.StepsSquareRange SymPlGH.Paper.StepsDisplacement
  SymPlGH.Paper.StepsRuns SymPlGH.Paper.LabelWiresFiveWires

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

section Strings

variable {S : WireSystem (blockMatrix D)}

/-- **Every string is nonempty** when every base wire type is. -/
theorem str_nonempty (h : ∀ t, Nonempty (S.type t).X) : ∀ s : Str S.T, Nonempty s.wt.X := by
  have hp : ∀ p : S.T × Bool, Nonempty (S.wt p).X := by
    rintro ⟨t, b⟩
    cases b
    · exact h t
    · exact h t
  have hl : ∀ l : List (S.T × Bool), Nonempty (S.wire l).X := by
    intro l
    induction l with
    | nil => exact ⟨()⟩
    | cons p ps ih =>
      cases ps with
      | nil => exact hp p
      | cons p' ps' =>
        obtain ⟨a⟩ := hp p
        obtain ⟨b⟩ := ih
        exact ⟨(a, b)⟩
  intro s
  induction s with
  | nil => exact ⟨()⟩
  | lst l => exact hl l
  | cat a b iha ihb =>
    obtain ⟨u⟩ := iha
    obtain ⟨v⟩ := ihb
    exact ⟨(u, v)⟩
  | dual a ih => exact ih

end Strings

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl] {Q : SquareClasses (blockMatrix D) Cl} {WL WR : Type}
  [Fintype WL] [Fintype WR] {jL : WL → ℕ} {jR : WR → ℕ}

theorem sqChain_nonemptyL [Nonempty Cl] {top : WireType (Fin q)} (ht : Nonempty top.X) :
    ∀ (e : ℤ) (k : ℕ), Nonempty (chainL Q e k top).X
  | _, 0 => ht
  | e, k + 1 => by
    obtain ⟨a⟩ := sqChain_nonemptyL ht (e - 2) k
    obtain ⟨c⟩ := (inferInstance : Nonempty Cl)
    exact ⟨(c, a)⟩

theorem sqChain_nonemptyR [Nonempty Cl] {top : WireType (Fin q)} (ht : Nonempty top.X) :
    ∀ (e : ℤ) (k : ℕ), Nonempty (chainR Q e k top).X
  | _, 0 => ht
  | e, k + 1 => by
    obtain ⟨a⟩ := sqChain_nonemptyR ht (e + 2) k
    obtain ⟨c⟩ := (inferInstance : Nonempty Cl)
    exact ⟨(c, a)⟩

/-- Every base wire type of the system is nonempty. -/
theorem system_type_nonempty [Nonempty Cl] (I : SystemInputs (blockMatrix D) Q jL jR) :
    ∀ t, Nonempty (I.system.type t).X := by
  obtain ⟨c⟩ := (inferInstance : Nonempty Cl)
  rintro (_ | _) <;> rename_i t
  · cases t
    · show Nonempty (Cl × Fin I.rR); exact ⟨(c, 0)⟩
    · show Nonempty (Cl × Fin I.rL); exact ⟨(c, 0)⟩
  · rcases t with (w | w) | (i | i)
    · exact sqChain_nonemptyL ⟨(0 : Fin I.rR)⟩ 1 (jL w)
    · exact sqChain_nonemptyR ⟨(0 : Fin I.rL)⟩ 3 (jR w)
    · show Nonempty (Fin I.rL); exact ⟨0⟩
    · show Nonempty (Fin I.rR); exact ⟨0⟩

/-- **(B2)** `P_{xx}[𝕄] β_𝕄 = √d k_x` for the diagonal readout `k` on `𝕄^∨`. -/
theorem pass_e₀_dualDiag {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}
    (N : DisplacementWire A) (x : ι) :
    StepsDisplacement.pass N x x *ᵥ StepsBaseVector.e₀ = sqd d • dualDiagForm N x := by
  exact StepsBaseVector.baseVector_readout N x

/-- **(B2) at the system, left side**: `P_{xx}[𝕄_i] X_0 = √d k_x` for the diagonal readout `k` on `𝕄_i^∨`. -/
theorem systemBase_B2L_at (I : SystemInputs (blockMatrix D) Q jL jR) (i : Fin I.kL) (x : Fin q) :
    (I.system.type ((systemBase I).dispL i)).L x x *ᵥ (systemBase I).baseL i =
      sqd I.dL • cast (congrArg (fun l => (I.system.wire l).X → ℂ)
        (rfl : I.system.stringL (some (Sum.inr (Sum.inr i))) = [((systemBase I).dispL i, true)]))
        (I.system.readL (some (Sum.inr (Sum.inr i))) x) :=
  pass_e₀_dualDiag (I.DL i) x

/-- **(B2) at the system, right side.** -/
theorem systemBase_B2R_at (I : SystemInputs (blockMatrix D) Q jL jR) (j : Fin I.kR) (y : Fin q) :
    (I.system.type ((systemBase I).dispR j)).R y y *ᵥ (systemBase I).baseR j =
      sqd I.dR • cast (congrArg (fun l => (I.system.wire l).X → ℂ)
        (rfl : I.system.stringR (some (Sum.inr (Sum.inr j))) = [((systemBase I).dispR j, true)]))
        (I.system.readR (some (Sum.inr (Sum.inr j))) y) :=
  pass_e₀_dualDiag (I.DR j) y

section Laws

variable {I : SystemInputs (blockMatrix D) Q jL jR} (F : FrameInputs D I) {period : ℕ} (periodPositive : 0 < period)
  (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
  (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (had : (blockMatrix D).IsHadamard)
  (cop : ∀ e : ℤ, Odd e → e.natAbs.Coprime period)

include periodPositive leftDivides rightDivides torsion had cop

/-- **The laws (B1)–(B6) of the system with its base vectors**, from (B4) and the realisability of the readouts
`k_f` of the weights. -/
theorem systemBase_laws_of [Nonempty (Fin q)]
    (hB4 : (systemBase I).FormSums (framing F) F.lc)
    (kfL : ∀ w, readMat (leftSide I.system) (some (Sum.inl w)) ∈ ScaledBank D.residuePalette
      (controlCWire D F.lc).word
      (Str.frame (framing F) F.lc (.dual (.lst ((leftSide I.system).str (some (Sum.inl w)))))).word
      (controlCWire D F.lc).cur
      (Str.frame (framing F) F.lc (.dual (.lst ((leftSide I.system).str (some (Sum.inl w)))))).cur
      (controlCWire D F.lc).chart
      (Str.frame (framing F) F.lc (.dual (.lst ((leftSide I.system).str (some (Sum.inl w)))))).chart)
    (kfR : ∀ w, readMat (rightSide I.system) (some (Sum.inl w)) ∈ ScaledBank D.residuePalette
      (controlCWire D F.lcR).word
      (Str.frame (framing F) F.lc (.dual (.lst ((rightSide I.system).str (some (Sum.inl w)))))).word
      (controlCWire D F.lcR).cur
      (Str.frame (framing F) F.lc (.dual (.lst ((rightSide I.system).str (some (Sum.inl w)))))).cur
      (controlCWire D F.lcR).chart
      (Str.frame (framing F) F.lc (.dual (.lst ((rightSide I.system).str (some (Sum.inl w)))))).chart) :
    (systemBase I).Laws (framing F) F.lc := by
  have : Nonempty Cl := ⟨Q.clL ⟨0, F.positive⟩⟩
  have hne := str_nonempty (system_type_nonempty I)
  have one : RealisableVector (Str.frame (framing F) F.lc (S := I.system) .nil) (fun _ => 1) :=
    (isBox_oneNil (framing F) F.lc).resolve_left fun h => by
      exact one_ne_zero (congrFun h ())
  have b3 := systemBase_B3 F
  have hRv : ∀ oR, RealisableVector (Str.frame (framing F) F.lc ((systemBase I).strR oR)) ((systemBase I).vecR oR)
    | none => one
    | some j => baseVector_realisableC F.lcR (I.DR j) (F.projDR j)
  have hLv : ∀ oL, RealisableVector (Str.frame (framing F) F.lc ((systemBase I).strL oL)) ((systemBase I).vecL oL)
    | none => one
    | some i => baseVector_realisableC F.lc (I.DL i) (F.projDL i)
  exact
  { B1L := (systemBase_B1 I).1
    B1R := (systemBase_B1 I).2
    B2L := fun i => ⟨some (Sum.inr (Sum.inr i)), rfl, sqd I.dL,
      StepsBaseVector.sqd_ne_zero I.AL (Classical.choice I.hne), systemBase_B2L_at I i⟩
    B2R := fun j => ⟨some (Sum.inr (Sum.inr j)), rfl, sqd I.dR,
      StepsBaseVector.sqd_ne_zero I.AR (Classical.choice I.hne), systemBase_B2R_at I j⟩
    B3L := b3.1
    B3R := b3.2
    B4 := hB4
    B5L := fun oR i s J hJ c => haveI := system_type_nonempty I ((systemBase I).dispL i); BaseVectors.emittedL_isBox (systemBase I) (framing F) F.lc oR i (hRv oR) s J hJ c
    B5R := fun j oL s J hJ c => haveI := system_type_nonempty I ((systemBase I).dispR j); BaseVectors.emittedR_isBox (systemBase I) (framing F) F.lc j oL (hLv oL) s J hJ c
    B6L := fun t => closedTree_isBox (framing F) F.lc F.lc (leftSide I.system) hne
      (system_passL F periodPositive leftDivides rightDivides torsion had cop)
      (fun s z x => (str_isPassed s).1.herm z x) (systemReadL_scaled F kfL) t
    B6R := fun t => closedTree_isBox (framing F) F.lc F.lcR (rightSide I.system) hne
      (system_passR F periodPositive leftDivides rightDivides torsion had cop)
      (fun s z x => (str_isPassed s).2.herm z x) (systemReadR_scaled F kfR) t }

end Laws

section Datum

open SymPlGH.Paper.StepsSystemDatum

variable {period : ℕ} (even : FramedCyclicPresentation.IsEvenDatum D period)
  (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)

local notation "site[" s "]" => (fun _ : Fin 1 => s)

include even leftDivides rightDivides in
/-- **Lemma 14.13 (finite type provides a wire system with base vectors).** At an even datum of two-power period
`2h`, at finite type at two neutral terminals of either side, at the five wires of the range of the squares, at the
four legs of each colour wire and at the neutral channel words of the two sides, the block matrix `C` has a wire
system with base vectors that holds the weights (the nonzero fields of the two sides at their half-degrees): the
system of the datum, framed at the colour wires `lc`, `rc`, with the base vectors `X_0` of its displacement wires,
satisfies (B1)–(B6). Its wire types are ranges of realisable projections (the frames); its class wires are the
strings of `j` copies of `𝕎^{(1)} ℕ_R`, respectively of the dual of `𝕎^{(1)} ℕ_L`, the range of the squares followed
by a displacement wire; it has finitely many wire types and finitely many displacement wires on each side; its
boxes are the realisable vectors on its strings and the zero vectors (`IsBox`), and its maps the realisable maps
between its strings that commute with the passages of both colours and the zero maps (`IsMap`). -/
theorem lemma_14_13 [Nonempty (Fin q)] (positive : 0 < q) (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (had : (blockMatrix D).IsHadamard)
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
      (H : HoldsWeights I.system (framing F) (period / 2) I.fL (halfL D period) I.fR (halfR D period)),
      (systemBase I).Laws (framing F) F.lc ∧
      F.lc = lc ∧ F.lcR = rc ∧
      (∀ w, I.fL w = fun x => D.presentation.field.complexEmbedding (D.presentation.leftFields.get w.1 x)) ∧
      (∀ w, I.fR w = fun y => D.presentation.field.complexEmbedding (D.presentation.rightFields.get w.1 y)) ∧
      (∀ j, H.classL j = List.replicate j (Sum.inl false, false)) ∧
      (∀ j, H.classR j = List.replicate j (Sum.inl true, true)) ∧
      I.system.type (Sum.inl false) = WireType.join (sqType Q 1) (dispTypeR I.NR (blockMatrix D) 1 (-1)) ∧
      I.system.type (Sum.inl true) = WireType.join (sqType Q 1) (dispType I.NL (blockMatrix D) (-1) 1) ∧
      (framing F).frame (Sum.inl false) = prodC F.FW F.FNR ∧ (framing F).frame (Sum.inl true) = prodC F.FW F.FNL ∧
      I.NL = StepsDecompositions.DisplacementWire.one I.AL ∧ I.NR = StepsDecompositions.DisplacementWire.one I.AR ∧
      Finite I.system.T ∧ Finite (systemBase I).KL ∧ Finite (systemBase I).KR := by
  obtain ⟨m, Q, I, F, W, H, fin, hfL, hfR, hlc, hrc, hcL, hcR, hNL, hNR, leastL, leastR, -, complL, -, complR⟩ :=
    holdsWeights_datum_step4 even leftDivides rightDivides positive torsion had lc rc finiteRays finiteFive finiteL
      finiteR finiteNL finiteNR
  obtain ⟨wide, -⟩ := two_le_period_even even leftDivides rightDivides
  obtain ⟨k, hk⟩ := even.entryPower
  have pp : 0 < period := by omega
  have cop : ∀ e : ℤ, Odd e → e.natAbs.Coprime period := fun e he => by
    rw [hk]; exact odd_coprime_pow he
  subst hlc hrc
  have hB4 := formSums F pp leftDivides rightDivides torsion had cop finiteL finiteR leastL leastR complL complR hNL hNR
  have laws := systemBase_laws_of F pp leftDivides rightDivides torsion had cop hB4 (kfL_scaled F W) (kfR_scaled F W)
  exact ⟨m, Q, I, F, W, H, laws, rfl, rfl, hfL, hfR, hcL, hcR, rfl, rfl, rfl, rfl, hNL, hNR, fin,
    inferInstanceAs (Finite (Fin I.kL)), inferInstanceAs (Finite (Fin I.kR))⟩

end Datum

end SymPlGH.Paper.StepsSystemBV

module

public import SymPlGH.Paper.Section17EntriesQArrays

/-!
# Lemma 17.27 for Clifford summands: one sum of a quadratic phase over an affine space

The number that the bit computation of a closed expression returns with the program of its entries is zero, or a fixed
fourth root of unity times one sum of `ι^{Q(x)}` over the solutions `x` of a system of linear equations over `𝔽₂`, with
`Q` a quadratic function with values in `ℤ/4` (`label_phase_sum`): when the offsets of the paths have a potential, the
bit system of the expression shifted by it has a print (`qSysPrintsShift`, from the data of the face label), and the
phase of the bit program at a print is the phase sum over the solutions of its rows (`qBitOfSystem_phaseSum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Ordinary.TypedRecord.Strand SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Ordinary SymPlGH.Complexity.Structured SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core (fourthPhase BooleanModFourQuadratic)
open LinearMap (BilinForm)

section Print

variable {n : ℕ} {nb : Fin n → ℕ} {A : Type} {inp out : A → List (Fin n)} {e : PExpr A inp out [] []}
  {T : QBitTable A} {Qg : (WireBit nb e → ZMod 2) → ZMod 4} {κ : POcc e → ZMod 4} {s : QSystem}

set_option maxHeartbeats 2000000 in
open Classical in
/-- **The phase of the bit program at a print is the phase sum over the solutions of its rows.** -/
theorem qBitOfSystem_phaseSum {q : ℕ} (P : SymPlGH.Statement.Presentation q) (ι : P.K) (hι : ι ^ 2 = -1) (H : QPrintsG nb e T Qg κ s) :
    ((qBitOfSystem P ι).run s).1 =
      ∑ x ∈ Finset.univ.filter (fun x => ∀ row ∈ s.1.1.2, RowHolds s.1.1.1 row x), fourthPhase ι (H.Q x) := by
  obtain ⟨⟨⟨w, rows⟩, packet⟩, atts⟩ := s
  rw [qBitOfSystem_run]
  dsimp only
  have hp : packet = (booleanMatrixOfFn H.matrix, List.ofFn H.phases) := H.hpacket
  exact (congrArg (fun p => (qPhaseProgram P ι).run ((w, rows), p)) hp).trans
    (qPhaseProgram_value P ι hι H.C H.Q H.matrix H.phases H.hmatrix H.hphases rows H.hw)

end Print

/-- The number of the bit computation when the offsets have a potential. -/
theorem qBitShiftRun_fst_of_some (L : PlanarCounting.Statement.ExactFieldPresentation) (ι : L.K) {Oc : Type}
    (offF : Oc → List (Option (Fin 2))) (pinF : Oc → Option (Fin 2)) (tab2 : Oc × Fin 2 → QLocal) (sk : QSkel Oc)
    {cs : List (Fin 2)} (h : potSolve offF pinF sk = some cs) :
    (qBitShiftRun L ι offF pinF tab2 sk).1 =
      (show L.K from ((qBitOfSystem L.toValueCodecPresentation ι).run (qSysOf tab2 (skelShift cs sk))).1) *
        fourthPhase ι (shiftPhaseExp cs ((qBitOfSystem L.toValueCodecPresentation ι).run
          (qSysOf tab2 (skelShift cs sk))).2) := by
  simp only [qBitShiftRun, h]

section LabelData

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {nb : Fin n → ℕ}
  {m R D nA nC nJ : ℕ} [NeZero R] [NeZero D] {codeLetter : Fin m → Fin 4 → Fin m}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {sd : ℕ} [NeZero sd] {par : Fin sd → ZMod 2}
  {Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K}
  {tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits)}
  {sc : Fin n → ℕ} {atomQ : A → List (RefEntryL m R nA nC × Bool)} {Oc : Type} {ocOf : A → Oc}
  {tabQ : Oc → QLocal} {offF : Oc → List (Option (Fin 2))} {pinF : Oc → Option (Fin 2)} {χF : Oc → List (ZMod 2)}
  {ι : L.K} {j : Fin nJ} {z : List (Fin D) × List (Fin D)} {e : PExpr A inp out [] []} {dim : Fin n → ℕ}
  {mat : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) L.K}
  (Dt : QLabelData nb codeLetter L par Tab tabP sc atomQ ocOf tabQ offF pinF χF ι j z e mat)

include Dt in
/-- **The bit computation of a closed expression returns one sum of a quadratic phase over an affine space**, with
the local tables of the data of the face label and any offsets and pins. -/
theorem label_phase_sum (hι : ι ^ 2 = -1) (offF' : Oc → List (Option (Fin 2))) (pinF' : Oc → Option (Fin 2)) :
    IsQPhaseSum ι (qBitShiftRun L ι offF' pinF' (effTab χF tabQ) (qSkelOf nb ocOf e)).1 := by
  have hA := qLocalAgrees_of (ocOf := fun a : AtomsOf e => ocOf a.1) (tab := tabQ) Dt.Bt Dt.hB
  have htab := qShiftAgrees_effTab χF hA
  have hsk : qSkelOf nb ocOf e = qSkelOf nb (fun a : AtomsOf e => ocOf a.1) (PExpr.liftAtoms e) :=
    (qSkelOf_liftIn (nb := nb) ocOf e (fun a h => h)).symm
  rw [hsk]
  cases hsol : potSolve offF' pinF' (qSkelOf nb (fun a : AtomsOf e => ocOf a.1) (PExpr.liftAtoms e)) with
  | none =>
    left
    simp only [qBitShiftRun, hsol]
  | some cs =>
    right
    rw [qBitShiftRun_fst_of_some L ι offF' pinF' _ _ hsol]
    let H := qSysPrintsShift (nb := nb) (cs := cs) htab
      (κShift (qBitTableOf tabQ fun a : AtomsOf e => ocOf a.1) (qLocalPhaseOf Dt.Bt Dt.hB).κ cs
        (fun k => χF (ocOf (PExpr.atomOf (PExpr.liftAtoms e) k).1)))
      (fun k => localKappa_effTab χF hA (PExpr.liftAtoms e) cs k)
    exact ⟨_, _, H.C, H.Q, _, by rw [qBitOfSystem_phaseSum L.toValueCodecPresentation ι hι H]; rfl⟩

end LabelData

end SymPlGH.Paper.Section17

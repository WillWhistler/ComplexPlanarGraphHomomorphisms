module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitTables
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitProgram

/-!
# Printed bit systems of closed expressions

See Lemma 17.27. A printed bit system (`QSystem`) is a print of the bit system of a
closed expression (`QPrints`) when its variables carry the bits of the wires through a linear map `Φ`, with one
variable pinned to one (which carries the constant of the phase) and a section `Ψ` on the solutions, its rows hold
exactly where the pinned variable is one and the bits read by `Φ` solve the bit system, its packet represents a
quadratic phase equal to the phase of the bit system there, and its attachment rows and exponents are, in the order of
an enumeration of the occurrences, the attachment forms and the fixed exponents of the occurrences.
Then the bit program returns the phase sum over the solutions of the bit system (`qBitOfSystem_phase`) and, for every
occurrence, the code `qCode` at a bit vector that solves the system whenever it is solvable (`qBitOfSystem_codes`):
exactly the data of `value_qCodes`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Core SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured SymPlGH.Statement
open LinearMap (BilinForm)
open scoped BigOperators

variable {n : ℕ} (nb : Fin n → ℕ) {A : Type} {inp out : A → List (Fin n)} (e : PExpr A inp out [] [])
  (T : QBitTable A) (Qg : (WireBit nb e → ZMod 2) → ZMod 4) (κ : POcc e → ZMod 4)

/-- **A print of the bit system of a closed expression with a phase `Qg`.** Its variables carry the bits of the wires
through a linear map `Φ`, with a section `Ψ` on the solutions, and one variable `pin` pinned to one; its printed phase
is `Qg` at the bits it carries. -/
structure QPrintsG (s : QSystem) where
  pin : Fin s.1.1.1
  Φ : (Fin s.1.1.1 → ZMod 2) →ₗ[ZMod 2] (WireBit nb e → ZMod 2)
  Ψ : (WireBit nb e → ZMod 2) → (Fin s.1.1.1 → ZMod 2)
  hΨpin : ∀ y, Ψ y pin = 1
  hΦΨ : ∀ y, globalMap nb e T y = globalTarget nb e T → Φ (Ψ y) = y
  hΨΦ : ∀ x, x pin = 1 → globalMap nb e T (Φ x) = globalTarget nb e T → Ψ (Φ x) = x
  hw : ∀ row ∈ s.1.1.2, row.1.length = s.1.1.1
  hrows : ∀ x : Fin s.1.1.1 → ZMod 2, (∀ row ∈ s.1.1.2, RowHolds s.1.1.1 row x) ↔
    x pin = 1 ∧ globalMap nb e T (Φ x) = globalTarget nb e T
  C : BilinForm (ZMod 2) (Fin s.1.1.1 → ZMod 2)
  Q : BooleanModFourQuadratic C
  matrix : Fin s.1.1.1 → Fin s.1.1.1 → Bool
  phases : Fin s.1.1.1 → Fin 4
  hpacket : s.1.2 = (Complexity.Structured.booleanMatrixOfFn matrix, List.ofFn phases)
  hmatrix : ∀ i j, boolToF2 (matrix i j) = C (Pi.single i 1) (Pi.single j 1)
  hphases : ∀ i, ((phases i).val : ZMod 4) = Q (Pi.single i 1)
  hQ : ∀ x : Fin s.1.1.1 → ZMod 2, x pin = 1 → Q x = Qg (Φ x)
  occ : Fin s.2.length ≃ POcc e
  hattLen : ∀ j, (s.2.get j).1.length = s.1.1.1
  hatt : ∀ j (x : Fin s.1.1.1 → ZMod 2), rowForm s.1.1.1 (s.2.get j).1 x =
    locForm nb e (T.attT (PExpr.atomOf e (occ j))) (portLocs nb e (occ j)) (Φ x)
  hκ : ∀ j, ((s.2.get j).2.val : ZMod 4) = κ (occ j)

variable {nb e T Qg κ} {s : QSystem}

open Classical in
/-- **The phase of the bit program is the phase sum over the solutions of the bit system.** -/
theorem qBitOfSystem_phase {q : ℕ} (P : Presentation q) (ι : P.K) (hι : ι ^ 2 = -1) (H : QPrintsG nb e T Qg κ s) :
    ((qBitOfSystem P ι).run s).1 = ∑ d ∈ Finset.univ.filter (fun d => globalMap nb e T d = globalTarget nb e T),
      fourthPhase ι (Qg d) := by
  obtain ⟨⟨⟨w, rows⟩, packet⟩, atts⟩ := s
  rw [qBitOfSystem_run]
  dsimp only
  have hp : packet = (Complexity.Structured.booleanMatrixOfFn H.matrix, List.ofFn H.phases) := H.hpacket
  rw [hp, qPhaseProgram_value P ι hι H.C H.Q H.matrix H.phases H.hmatrix H.hphases rows H.hw, Finset.sum_filter]
  have hl : ∀ x : Fin w → ZMod 2, (if ∀ row ∈ rows, RowHolds w row x then fourthPhase ι (H.Q x) else 0) =
      if x H.pin = 1 ∧ globalMap nb e T (H.Φ x) = globalTarget nb e T then
        fourthPhase ι (Qg (H.Φ x)) else 0 := by
    intro x
    split_ifs with h1 h2 h2
    · rw [H.hQ x h2.1]
    · exact absurd ((H.hrows x).1 h1) h2
    · exact absurd ((H.hrows x).2 h2) h1
    · rfl
  simp only [hl]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' H.Φ H.Ψ (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_) (fun y hy => ?_)
    (fun _ _ => rfl)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2.2⟩
  · have hy' := (Finset.mem_filter.1 hy).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, H.hΨpin y, by rw [H.hΦΨ y hy']; exact hy'⟩
  · exact H.hΨΦ x (Finset.mem_filter.1 hx).2.1 (Finset.mem_filter.1 hx).2.2
  · exact H.hΦΨ y (Finset.mem_filter.1 hy).2

/-- The solution returned by the solver of a printed system, as a vector. -/
def solverVec (s : QSystem) : Fin s.1.1.1 → ZMod 2 := bitVec s.1.1.1 ((qBitSolveProgram.run s.1.1).getD [])

/-- **The returned solution solves the bit system whenever it is solvable.** -/
theorem solverVec_solves (H : QPrintsG nb e T Qg κ s)
    (hex : ∃ y, globalMap nb e T y = globalTarget nb e T) :
    globalMap nb e T (H.Φ (solverVec s)) = globalTarget nb e T := by
  obtain ⟨y, hy⟩ := hex
  have hx : ∀ row ∈ s.1.1.2, RowHolds s.1.1.1 row (H.Ψ y) :=
    (H.hrows _).2 ⟨H.hΨpin y, by rw [H.hΦΨ y hy]; exact hy⟩
  exact ((H.hrows _).1 (qBitSolve_solves s.1.1.1 s.1.1.2 H.hw ⟨_, hx⟩)).2

/-- **The codes of the bit program are the codes `qCode` at the returned solution.** -/
theorem qBitOfSystem_codes (H : QPrintsG nb e T Qg κ s) (j : Fin s.2.length) :
    (((s.2.map (qCodeAt ((qBitSolveProgram.run s.1.1).getD []))).get (Fin.cast (by simp) j)).val : ZMod 4) =
      qCode (fun k => locForm nb e (T.attT (PExpr.atomOf e k)) (portLocs nb e k)) κ
        (H.Φ (solverVec s)) (H.occ j) := by
  rw [qCode, ← H.hatt j, ← H.hκ j, List.get_eq_getElem, List.getElem_map]
  change ((qCodeAt _ (s.2.get j)).val : ZMod 4) = _
  cases h : qBitSolveProgram.run s.1.1 with
  | some vals =>
    have hlen : vals.length = s.1.1.1 := (boolSolveRows_sound s.1.1.1 s.1.1.2 H.hw vals
      ((qBitSolveProgram_run s.1.1.1 s.1.1.2 H.hw).symm.trans h)).1
    rw [Option.getD_some, qCodeAt_eq s.1.1.1 vals hlen _ (H.hattLen j), solverVec, h, Option.getD_some]
  | none =>
    have hz : solverVec s = 0 := by
      funext i
      simp [solverVec, h, bitVec, boolToF2]
    rw [Option.getD_none, hz, map_zero, qCodeAt]
    simp [boolDot_nil_right]

/-- The code of an occurrence returned by the bit program, through the enumeration of the occurrences of a print. -/
def qPrintedCode {q : ℕ} (P : Presentation q) (ι : P.K) (H : QPrintsG nb e T Qg κ s) (k : POcc e) : ZMod 4 :=
  ((((qBitOfSystem P ι).run s).2.get (Fin.cast (by rw [qBitOfSystem_run]; simp) (H.occ.symm k))).val : ZMod 4)

/-- The printed code of a bit system is the code of its local forms. -/
theorem qPrintedCode_eq {q : ℕ} (P : Presentation q) (ι : P.K) (H : QPrintsG nb e T Qg κ s) :
    qPrintedCode P ι H = qCode (fun k => locForm nb e (T.attT (PExpr.atomOf e k)) (portLocs nb e k)) κ
      (H.Φ (solverVec s)) := by
  funext k
  have h := qBitOfSystem_codes H (H.occ.symm k)
  rw [Equiv.apply_symm_apply] at h
  rw [← h, qPrintedCode]
  congr 2

variable {μ : Fin n → ℕ} {bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2)} {dim dim₀ : Fin n → ℕ}

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

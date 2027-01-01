module

public import SymPlGH.Evaluation.Ordinary.ProbeKetBra
public import SymPlGH.Evaluation.Ordinary.ProbeOddRows
public import SymPlGH.Evaluation.Ordinary.ProbePinchNatural
public import SymPlGH.Evaluation.Ordinary.ProbePairTwoControl
public import SymPlGH.Evaluation.Ordinary.OddBentShift
public import SymPlGH.Evaluation.Ordinary.ProjPassesCalc

@[expose] public section

attribute [local simp] Function.swap

/-!
# A state of a word with blocks in the code is passed by the aggregate probe

Section 17, at the level of matrices for a state of any word. If the blocks of the
passage of the strand past a unit state `t` of a word lie in the code (`wordState_blocks`),
they commute with the atoms and their products lie in the code, so they satisfy the transport laws
(`krausProbeLaws_of_code`) and the transport of `t` is the identity on the aggregate probe
(`probeTransport_eq_self_of_code`); hence the aggregate probe passes `t` (`stateCode_pinchPasses`).
For the odd extras Lemma 17.7: the split tilde and the left action tilde are their left-bent
states on `Z5` followed by generated unbending maps (`splitTilde_bend`, `leftActDualTilde_bend`), and
the bent states have their blocks in the code (`splitLeftBentT_blocks`, `leftBentT_blocks`); so the
aggregate probe passes both tildes (`splitTilde_pinchPasses`, `leftActDualTilde_pinchPasses`). The
normalised odd field states of the pair are transparent (`pairState_transparent`), so they are
passed as well (`fieldT_pinchPasses`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Code

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : CodeAtoms ι}

/-- The code is closed under products. -/
theorem code_mul_mem {X Y : Matrix ι ι ℂ} (hX : X ∈ C.code) (hY : Y ∈ C.code) : X * Y ∈ C.code := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    induction hY using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      rw [C.atom_mul]
      split_ifs
      · exact C.atom_mem a
      · exact Submodule.zero_mem _
    | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [Matrix.mul_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ r hy
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ r hx

/-- The code is closed under adjoints. -/
theorem code_conjTranspose_mem {X : Matrix ι ι ℂ} (hX : X ∈ C.code) : Xᴴ ∈ C.code := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [C.herm]
    exact C.atom_mem a
  | zero => rw [Matrix.conjTranspose_zero]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [Matrix.conjTranspose_add]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx => rw [Matrix.conjTranspose_smul]; exact Submodule.smul_mem _ _ hx

end Code

variable {n : ℕ} {D : TriangleData n} {C : CodeAtoms (Fin n)}

/-- **A state whose passage blocks lie in the code has the transport laws.** -/
theorem krausProbeLaws_of_code {Y : Type} [Fintype Y] [DecidableEq Y] {c : Y × Fin n → Fin n × Y → ℂ}
    (h : CableLaws c) {t : Y → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hcode : ∀ y, cableBlock c t y ∈ C.code) : KrausProbeLaws C (cableBlock c t) :=
  cable_probe_laws h ht ⟨Equiv.refl _, fun y b => by
      rw [Equiv.refl_apply]
      exact probeComm_comm (X := C.P b) (fun a => by rw [C.atom_mul, C.atom_mul]; split_ifs <;> simp_all)
        (hcode y)⟩
    (fun y z => code_mul_mem (code_conjTranspose_mem (hcode y)) (hcode z))

/-- **(Section 17) for a state of a word, at the aggregate probe**: a unit state of a word whose
passage blocks lie in the code is passed by the aggregate probe. -/
theorem stateCode_pinchPasses (transpose : ∀ a, (C.P a)ᵀ ∈ C.code) {Z : Word Unit}
    {t : cI D (codePK C) Z → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hcode : ∀ y, cableBlock (wordCable D (codePK C) Z) t y ∈ C.code) :
    ProjPasses D (codePK C) (pinchChannel C) (X := .empty) (Y := Z) (Matrix.of fun z (_ : Unit) => t z) := by
  have hK := krausProbeLaws_of_code (wordCable_laws D (codePK C) Z) ht hcode
  exact projPasses_of_moves_id (pinchColumn_mem C) (probeMoves_of_laws transpose Z ht hK)
    (fun X hX => probeTransport_eq_self_of_code hK transpose hcode hX)

section Lift

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : OrdinaryFRT M)

include scale

/-- **The aggregate probe passes the split tilde** Lemma 17.7. -/
theorem splitTilde_pinchPasses {r : ℕ} (hr : Odd r) (hrh : r < L.period) {c : ℂ} (hc : c ≠ 0)
    (hW : ∃ a, liftMoment L a r ≠ 0) :
    ProjPasses (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (pinchChannel (liftAtoms L frt))
      (X := pair) (Y := .tensor pair (.letter ())) (splitTilde (triangleDataOfLift L hdiag) (liftPhi L r c)) := by
  have hs := stateCode_pinchPasses (D := triangleDataOfLift L hdiag) (Z := Z5)
    (t := splitLeftBentT L hdiag r c) (liftAtoms_transpose L frt) (splitLeftBentT_norm L hdiag hc hW) (splitLeftBentT_blocks L hdiag scale frt hr hrh hc hW)
  have hκ : ProjPasses (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (pinchChannel (liftAtoms L frt))
      (X := .tensor Z5 pair) (Y := .tensor pair (.letter ())) (splitUnbendMap L r c) :=
    projPasses_of_natural _ (lift_natR L hdiag scale frt
      (Submodule.smul_mem _ _ (splitUnbendClosed_mem _ _)))
  have hu : ProjPasses (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (pinchChannel (liftAtoms L frt))
      (X := pair) (Y := .tensor .empty pair) (ofEquiv (Equiv.uniqueProd (Fin L.order × Fin L.order) Unit))ᴴ :=
    projPasses_of_natural _ (lift_natR L hdiag scale frt
      ((codeAlphabet _ _).read_mem (.adjoint (.unitL pair))))
  refine (congrArg (ProjPasses (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
    (pinchChannel (liftAtoms L frt)) (X := pair) (Y := .tensor pair (.letter ())))
    (splitTilde_bend L hdiag hc hW)).mpr ?_
  exact (hu.comp (hs.tensor_right pair)).comp hκ

/-- **The aggregate probe passes the left action tilde** (for Lemma 17.16). -/
theorem leftActDualTilde_pinchPasses {r : ℕ} (hr : Odd r) (hrh : r < L.period) {c : ℂ} (hc : c ≠ 0)
    (hW : ∃ a, liftMoment L a r ≠ 0) :
    ProjPasses (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (pinchChannel (liftAtoms L frt))
      (X := .tensor (.letter ()) pair) (Y := pair)
      (leftActDualTilde (triangleDataOfLift L hdiag) (liftPhi L r c)) := by
  have hs := stateCode_pinchPasses (D := triangleDataOfLift L hdiag) (Z := Z5)
    (t := leftBentT L hdiag r c) (liftAtoms_transpose L frt) (leftBentT_norm L hdiag hc hW) (leftBentT_blocks L hdiag scale frt hr hrh hc hW)
  have hκ : ProjPasses (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (pinchChannel (liftAtoms L frt))
      (X := .tensor Z5 (.tensor (.letter ()) pair)) (Y := pair) (leftUnbendMap L r c) :=
    projPasses_of_natural _ (lift_natR L hdiag scale frt (leftUnbendMap_mem L hdiag frt r c))
  have hu : ProjPasses (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (pinchChannel (liftAtoms L frt))
      (X := .tensor (.letter ()) pair) (Y := .tensor .empty (.tensor (.letter ()) pair))
      (ofEquiv (Equiv.uniqueProd (Fin L.order × (Fin L.order × Fin L.order)) Unit))ᴴ :=
    projPasses_of_natural _ (lift_natR L hdiag scale frt
      ((codeAlphabet _ _).read_mem (.adjoint (.unitL _))))
  refine (congrArg (ProjPasses (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
    (pinchChannel (liftAtoms L frt)) (X := .tensor (.letter ()) pair) (Y := pair))
    (leftActDualTilde_bend L hdiag hc hW)).mpr ?_
  exact (hu.comp (hs.tensor_right _)).comp hκ

/-- **The aggregate probe passes the normalised odd field states** (Lemma 17.7 for a state of
the pair with nonzero sum). -/
theorem fieldT_pinchPasses {r : ℕ} (hr : Odd r) (hrh : r < L.period) (hW : ∃ a, liftMoment L a r ≠ 0) :
    ProjPasses (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (pinchChannel (liftAtoms L frt))
      (X := .empty) (Y := pair) (Matrix.of fun x (_ : Unit) => fieldT L r x) := by
  have ht := fieldT_norm L hW
  have hT := fieldT_placed L hdiag hr hrh hW
  have hK := pairState_probeLaws L hdiag scale frt ht hT
  exact projPasses_of_moves_id (pinchColumn_mem (liftAtoms L frt))
    (probeMoves_of_laws (D := triangleDataOfLift L hdiag) (PK := codePK (liftAtoms L frt))
      (liftAtoms_transpose L frt) pair ht hK)
    (fun X hX => pairState_transparent L hdiag scale frt ht (fieldT_sum_ne_zero L hW) hT hX)

end Lift

end SymPlGH.Evaluation.Ordinary

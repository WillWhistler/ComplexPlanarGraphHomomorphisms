module

public import SymPlGH.Paper.Section17NumberFieldSlotForm
public import SymPlGH.Evaluation.Ordinary.Record.Q.QLocalForms
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitSplit
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCupCodeKernels
public import SymPlGH.Evaluation.Ordinary.Record.FlattenStrands

/-!
# Lemma 17.29 (b): the local form on Clifford summands from the local tables

The array of an atom on Clifford summands is, summed over the twist, the split Kronecker product of its matrix part
and its bit part (`krW`), the bit part in the local phase form of the table of its code (`QLocalForm`): at the twist
`τ` its entry at the bits of the output and input words is zero off the local rows, and on them the fourth-root phase
of the local exponent plus `τ` times twice the attachment term plus the fixed exponent. When the matrix part at each
twist is the kernel of a program on the matrix slots, gated by a condition on the twist, the complex array has the
local form of Lemma 17.27 (`localBitPart`) at every entry (`map_sum_krW_localBitPart`): the equations of the bits are
the gate and the local rows (`qEqn`), the fixed factors are `i` to the phase exponents (`qFx`), read at the bits of
the output word followed by those of the input word, and the residual matrix is the singleton one.

The matrix parts of an unreflected code of a table of kinds are the gated kernels of the twisted moves
(`kernM₀Of_gate`): at one flagged entry the kernel of the moves at the twist, and otherwise the kernel at the twist
`0` and zero at the twist `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section17

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Ordinary.TypedRecord.Strand SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
open SymPlGH.Core SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon Matrix
open scoped BigOperators

section QForm

variable {n : ℕ} {dim μ : Fin n → ℕ} {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2) (sc : Fin n → ℕ)
  (sp : ∀ x, Fin (dim x) ≃ Fin (strandDim (d := sd) sc x) × Fin (μ x))
  (nb : Fin n → ℕ) (bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2))

/-- **The local coordinates of an index of a word**: the slot coordinates of its matrix part, and the index of its
bit part with the singleton residual index. -/
def qLocalIdx (w : List (Fin n)) (i : WordIdx dim w) : List (Fin sd) × (WordIdx μ w × Unit) :=
  (toListS sc w (splitW sp w i).1, ((splitW sp w i).2, ()))

open Classical in
/-- **The equations of the bits**: the gate of the twist and the local rows of the table at the bits of the output
word followed by those of the input word. -/
def qEqn {u v : List (Fin n)} (t : QLocal) (gate : Fin 2 → Prop) (τ : Fin 2) (p : WordIdx μ v × Unit)
    (q : WordIdx μ u × Unit) : Bool :=
  decide (gate τ ∧ LocalRowsOK t (bitWordList nb bx v p.1 ++ bitWordList nb bx u q.1))

/-- **The fixed exponents**: the local exponent plus `τ` times twice the attachment term plus the fixed exponent. -/
def qFx {u v : List (Fin n)} (t : QLocal) (τ : Fin 2) (p : WordIdx μ v × Unit) (q : WordIdx μ u × Unit) : ZMod 4 :=
  localExp t (bitWordList nb bx v p.1 ++ bitWordList nb bx u q.1) + (τ.val : ZMod 4) *
    (evenLift (localAtt t (bitWordList nb bx v p.1 ++ bitWordList nb bx u q.1)) + localKappa t)

variable {K : Type} [CommRing K] (f : K →+* ℂ) (ι : K) (hι : f ι = Complex.I)

open Classical in
include hι in
/-- **The array of a Clifford atom has the local form of Lemma 17.27**: if the array is the sum over the twist of the
split Kronecker products of the matrix parts and the bit parts, the bit parts in the local phase form of a table, and
the matrix part at each twist the kernel of a program gated by a condition on the twist, then every entry of the
complex array is the sum over the twist of the kernel of the complex program times the local bit part. -/
theorem map_sum_krW_localBitPart {u v : List (Fin n)}
    (M₀ : Fin 2 → Matrix (WordIdx (strandDim (d := sd) sc) v) (WordIdx (strandDim (d := sd) sc) u) K)
    (Bt : Fin 2 → Matrix (WordIdx μ v) (WordIdx μ u) K) (t : QLocal) (hB : QLocalForm nb bx ι Bt t)
    (gate : Fin 2 → Prop) (Pg : Fin 2 → List (Move K sd))
    (hM : ∀ τ y x, M₀ τ y x = if gate τ then kern par (Pg τ) (toListS sc v y) (toListS sc u x) else 0)
    (y : WordIdx dim v) (x : WordIdx dim u) :
    f ((∑ τ, krW sp (M₀ τ) (Bt τ)) y x) = ∑ τ : Fin 2,
      kern par ((Pg τ).map (moveMapEntries f)) (qLocalIdx sc sp v y).1 (qLocalIdx sc sp u x).1 *
        localBitPart (qEqn nb bx t gate τ) (qFx nb bx t τ) (1 : Matrix Unit Unit ℂ) (qLocalIdx sc sp v y).2
          (qLocalIdx sc sp u x).2 := by
  classical
  rw [Matrix.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [krW_apply, map_mul, hM, hB, kern_moveMapEntries]
  simp only [localBitPart, qEqn, qFx, qLocalIdx, Matrix.of_apply, Matrix.one_apply_eq, mul_one]
  by_cases hg : gate τ
  · by_cases hr : LocalRowsOK t (bitWordList nb bx v (splitW sp v y).2 ++ bitWordList nb bx u (splitW sp u x).2)
    · simp [hg, hr, fourthPhase, map_pow, hι]
    · simp [hg, hr]
  · simp [hg]

end QForm

section Kern

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L}
  (ρ : CompiledRoles Tb N W) {m R D : ℕ} [NeZero R] [NeZero D] {K : Type} [CommRing K] {sd : ℕ} [NeZero sd]
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) K) (TabS : Fin m → Fin 2 → Matrix (Fin sd) (Fin sd) K)
  (par : Fin sd → ZMod 2) (sc : Fin Tb.letters → ℕ)
  (tabL : Fin R → Fin ((withReaders Tb.signature).coupons + Tb.letters) → ConfigL D (1 + 2 * N) → Fin m × ZMod 2)
  (z : List (Fin D) × List (Fin D))

/-- **Whether a code has exactly one flagged entry**: then its matrix parts are the kernels at both twists. -/
def qFlagged (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (LocalEntry m R × Bool))
    (a : QCodeAtom (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) : Prop :=
  ((qAtomQC qT (false, a)).filter (fun tb => tb.2)).length = 1

open Classical in
/-- **The single-twist program of a code**: the twisted moves at the twist if one entry is flagged, and at the twist
`0` otherwise. -/
def qTwistProg (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (LocalEntry m R × Bool))
    (a : QCodeAtom (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) (τ : Fin 2) : List (Move K sd) :=
  secMoves Tab TabS tabL z (if qFlagged qT a then τ else 0) (qAtomQC qT (false, a))

open Classical in
/-- **The matrix parts of an unreflected code are gated kernels**: at the twist `τ` the kernel of the single-twist
program where one entry is flagged or `τ = 0`, and zero otherwise. -/
theorem kernM₀Of_gate (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (LocalEntry m R × Bool))
    (a : QCodeAtom (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) (τ : Fin 2) y x :
    kernM₀Of ρ Tab TabS par sc tabL z qT a τ y x =
      if qFlagged qT a ∨ τ = 0 then kern par (qTwistProg Tab TabS tabL z qT a τ) (toListS sc _ y) (toListS sc _ x)
      else 0 := by
  classical
  unfold kernM₀Of qTwistProg qFlagged
  by_cases h1 : ((qAtomQC qT (false, a)).filter (fun tb => tb.2)).length = 1
  · simp [h1]
  · by_cases h0 : τ = 0
    · subst h0
      simp [h1]
    · simp [h1, h0]

/-- **The twisted moves have the same skeleta at both twists.** -/
theorem secMoves_skel {nA nC : ℕ} (tabL' : Fin R → Fin nA → ConfigL D nC → Fin m × ZMod 2) (τ τ' : Fin 2)
    (L : List (RefEntryL m R nA nC × Bool)) :
    (secMoves Tab TabS tabL' z τ L).map moveSkel = (secMoves Tab TabS tabL' z τ' L).map moveSkel := by
  simp only [secMoves, List.map_map]
  refine List.map_congr_left fun tb _ => ?_
  simp only [Function.comp_apply]
  split_ifs
  · cases (instantiateRefL tabL' z tb.1).decode.1 <;> rfl
  · rfl

/-- The single-twist program has the skeleta of the twisted moves at the twist `0`. -/
theorem qTwistProg_skel (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (LocalEntry m R × Bool))
    (a : QCodeAtom (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) (τ : Fin 2) :
    (qTwistProg Tab TabS tabL z qT a τ).map moveSkel =
      (secMoves Tab TabS tabL z 0 (qAtomQC qT (false, a))).map moveSkel :=
  secMoves_skel Tab TabS z tabL _ _ _

end Kern

end SymPlGH.Paper.Section17

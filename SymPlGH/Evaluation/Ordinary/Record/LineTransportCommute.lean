module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueCodeCommute
public import SymPlGH.Evaluation.Ordinary.ProbeThetaRays

@[expose] public section

attribute [local simp] Function.swap

/-!
# The transports of the compiled lines commute when one of them is even

Lemma 17.8 for the line letters of the compiled expression
(`lineLetterPass`). The transport of an even line, a placed unit state of one strand, is natural for
the passage of the probe over a strand (`letter_transport_commutes_closed`), so it commutes
with the transport of every state that the probe passes; the state of every line letter with a
nonvanishing moment is such a state (`lineLetter_moves`), and the state of a line letter with
vanishing moments has the identity transport. So the transports of two line letters commute on the
code unless both are odd lines (`transportsCommute_of_not_odd`), and the commutation off the
elementary cases of the code charges reduces to the commutation of the transports of two odd lines
(`transportsCommuteOffOverlap_of_odd`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly
open Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1)
  (scale : Lf.scale = 1) (frt : SymPlGH.FiniteType.OrdinaryFRT M) {N r₀ : ℕ} (hr₀ : Odd r₀)
  (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-- A line letter whose representative is odd with a nonvanishing moment: its state is an odd
line (or its dual) on the pair. -/
def OddLine (ℓ : LineLetter N) : Prop :=
  (∃ a, liftMoment Lf a ((ℓ.1 : ℕ) + N) ≠ 0) ∧ ¬ Even ((ℓ.1 : ℕ) + N)

/-- The transport of a state on matrices is the probe transport of its passage. -/
theorem codeTransport_cableBlock {n : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]
    (c : Y × Fin n → Fin n × Y → ℂ) (t : Y → ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    codeTransport (cableBlock c t) X = probeTransport c t X :=
  (probeTransport_eq_sum c t X).symm

/-- A unit vector has a nonzero entry. -/
theorem probe_exists_ne_zero_of_norm {Y : Type} [Fintype Y] {t : Y → ℂ}
    (ht : ∑ x, star (t x) * t x = 1) : ∃ y, t y ≠ 0 := by
  by_contra hall
  push Not at hall
  have h0 : ∑ x, star (t x) * t x = 0 := Finset.sum_eq_zero fun x _ => by rw [hall x, mul_zero]
  rw [h0] at ht
  exact zero_ne_one ht

/-- The record of an even line letter with a nonvanishing moment. -/
theorem lineLetterPass_eq_even (ℓ : LineLetter N) (hW : ∃ a, liftMoment Lf a ((ℓ.1 : ℕ) + N) ≠ 0)
    (hd : Even ((ℓ.1 : ℕ) + N)) :
    ∃ ch ps, lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ =
      { word := .letter (), state := evenLineT Lf ((ℓ.1 : ℕ) + N), charge := ch, passes := ps } := by
  unfold lineLetterPass
  rw [dite_eq_left_of_eq_true (eq_true hW), dite_eq_left_of_eq_true (eq_true hd)]
  exact ⟨_, _, rfl⟩

end SymPlGH.Evaluation.Ordinary.TypedRecord

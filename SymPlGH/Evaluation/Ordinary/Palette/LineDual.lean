module

public import SymPlGH.Evaluation.Ordinary.Palette.LinePassage

/-!
# The dual line and the inverse charge

Lemma 17.8 (the restricted cup `R_w := (Q_w̄ ⊗ Q_w) Ω_V`, with `Ω_V` the COPY cup, equals `w̄ ⊗ w
/ ⟨w, w⟩`, so `R_w` is an actual unitary from the unit onto `L_w̄ ⊗ L_w`), Lemma 17.9 (the dual vector for a
dual line), and Theorem 17.23 (the dual uses the inverse permutation).

The cup partner of the line of a field state `w` is the line of its conjugate `w̄`. For the line
letters of the palette (`linePass`), the conjugate of the state of the letter `(r, o)` is the state
of the letter `(-r, !o)` read with its strands reversed: the moments at `-r + N` are the conjugate
moments (`liftMoment_neg`), and the dual odd line at the conjugate representative `dualRep` is the
conjugate of the odd line with the strands exchanged.

**The transport of a reflected state is the adjoint** (`transportMatrix_reflect`): when conjugation
of the cable exchanges the strand input and output and reverses the word (`star c(y, e')(e, x) =
c(ρ y, e)(e', ρ x)`; on a letter this is `four_conj_rot`, on the pair it reverses the pair), the
transport of `star ∘ t ∘ ρ⁻¹` is the adjoint of the transport of `t`. So the passage past the dual
line is the adjoint of the passage past the line (`lineCross_dual`), and on the code points the
charge of the dual line is the inverse charge (`lineCodePerm_dual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open PlanarHom SymPlGH SymPlGH.Assembly SymPlGH.FiniteType ChannelProjection
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter LetterPass lineLetterPass
  lineLetterPass_eq_even lineLetterPass_eq_odd lineLetterPass_eq_dual lineLetterPass_eq_vanish
  probeTransport_empty_one dualRep liftMoment_dualRep)
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Reflect

variable {n : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

end Reflect


section Cables

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

end Cables

section Moments

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- The representatives `-r + N` and `dualRep (r + N)` agree modulo the period. -/
theorem neg_add_period_mod (r : Fin L.period) :
    (((-r : Fin L.period) : ℕ) + L.period) % L.period = dualRep L ((r : ℕ) + L.period) % L.period := by
  have hpos := L.toPeriodicLift.period_pos
  rw [← ZMod.natCast_eq_natCast_iff', Fin.val_neg', dualRep]
  have h1 : (1 : ℕ) ≤ 2 * L.period := by omega
  push_cast [Nat.cast_sub r.isLt.le, Nat.cast_sub h1, ZMod.natCast_mod, ZMod.natCast_self]
  ring

/-- **The moments at `-r + N` are the conjugate moments at `r + N`.** -/
theorem liftMoment_neg (r : Fin L.period) (a : Fin L.order) :
    liftMoment L a (((-r : Fin L.period) : ℕ) + L.period) = star (liftMoment L a ((r : ℕ) + L.period)) := by
  rw [← liftMoment_dualRep L a, ← liftMoment_mod L (lift_rowPhase_pow_period L),
    ← liftMoment_mod L (lift_rowPhase_pow_period L) a (dualRep L _), neg_add_period_mod]

/-- The moments at the conjugate representative of `-r + N` are the moments at `r + N`. -/
theorem liftMoment_dualRep_neg (r : Fin L.period) (a : Fin L.order) :
    liftMoment L a (dualRep L (((-r : Fin L.period) : ℕ) + L.period)) = liftMoment L a ((r : ℕ) + L.period) := by
  rw [liftMoment_dualRep, liftMoment_neg, star_star]

/-- A residue `r` has a nonzero lift moment in degree `r + period` iff its negative does. -/
theorem live_neg_iff (r : Fin L.period) :
    (∃ a, liftMoment L a (((-r : Fin L.period) : ℕ) + L.period) ≠ 0) ↔
      ∃ a, liftMoment L a ((r : ℕ) + L.period) ≠ 0 := by
  simp only [liftMoment_neg, ne_eq, star_eq_zero]

/-- The degree `r + period` is even iff the degree of the negated residue is. -/
theorem even_neg_iff (r : Fin L.period) :
    Even (((-r : Fin L.period) : ℕ) + L.period) ↔ Even ((r : ℕ) + L.period) := by
  obtain ⟨m, hm⟩ := lift_period_even L
  have hlt := r.isLt
  rw [Fin.val_neg', Nat.even_iff, Nat.even_iff]
  by_cases h0 : (r : ℕ) = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega : L.period - r < L.period)]
    omega

/-- The odd line depends on its residue only through the moments. -/
theorem lineT_congr {r₀ r r' : ℕ} (h : ∀ a, liftMoment L a r = liftMoment L a r') :
    lineT L r₀ r = lineT L r₀ r' := by
  funext p
  simp only [lineT, lineNorm, lineG, h]

/-- The even line of conjugate moments is the conjugate line. -/
theorem evenLineT_conj {r r' : ℕ} (h : ∀ a, liftMoment L a r' = star (liftMoment L a r)) :
    evenLineT L r' = fun C => star (evenLineT L r C) := by
  funext C
  simp only [evenLineT, evenLineNorm, h, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal,
    Complex.normSq_conj]

end Moments

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)

/-- **The dual line letter** `(-r, !o)` of a line letter `(r, o)`: the line of the conjugate state
Lemma 17.9. -/
def dualLine (ℓ : LineLetter L.period) : LineLetter L.period := (-ℓ.1, !ℓ.2)

end SymPlGH.Evaluation.Ordinary.Palette

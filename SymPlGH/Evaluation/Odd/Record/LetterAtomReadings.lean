module

public import SymPlGH.Evaluation.Odd.Record.LetterAtoms
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomReadingExists

/-!
# Readings with one parity at all the atoms below an atom of the elements passing the letters

Lemma 15.16 (every simple component below an available projection carries the graded fibre
functor of Theorem 13.32; `dim S_Y = d_B`), Lemma 15.24 (the curl and the graded dimensions
of a letter).

`WholeLifts.exists_atomReading_belowOn`: below an atom `c` of an algebra of scalars passing the letters of a set that
contains the scalars passing every letter, inside the incidences of the types of the pieces, when the field splits the
scalar algebra, every atom of the whole lifts carries a reading with the parities of a reading given at one of them. A
reading exists at every atom inside the incidences (`WholeLifts.exists_atomReading`); its twists are the square roots
of the loop scalars, which are the same at all the atoms below `c` (`WholeLifts.loop_smul_belowOn`), and its parities
are fixed by its twists.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {ls : Set (Fin R.letters)}

/-- **A reading with the parities of the reading atom at every atom below an atom of an algebra of scalars passing
the letters of a set** (Section 15), when the algebra contains the scalars passing every letter. -/
theorem exists_atomReading_belowOn (hW : W.Laws) (hsplit : W.Split) {P : R.LetterAlgebra laws ls}
    (hPS : ∀ z, P.mem z → W.Scalar z) (hPloop : ∀ x, R.LetterCentral laws x → W.Scalar x → P.mem x)
    {c : R.Reg → L.K} (hc : P.IsAtom c) {p : ℕ} (ty : Fin p → W.T)
    (hinc : ∀ a, R.prod c (W.inc (ty a)) = c) {par : Fin p → ℕ → ZMod 2} {e₀ : W.Atom} (he₀ : R.prod e₀.1 c = e₀.1)
    (ρ₀ : W.AtomReading ty (W.dim ∘ ty) par e₀) (hρ₀ : ρ₀.Laws) (i : {e : W.Atom // R.prod e.1 c = e.1}) :
    ∃ ρ : W.AtomReading ty (W.dim ∘ ty) par i.1, ρ.Laws := by
  have hne : ∀ e : W.Atom, ocut R e.1 (oid laws []) ≠ 0 := by
    intro e h0
    apply e.2.2.2.2.1
    have h : toReg (atUnit (R.regAlgebra laws) (ocut R e.1 (oid laws []))) = R.leftMul e.1 := by
      rw [atUnit_ocut, oid_eq_leftExtend, atUnit_leftExtend, Matrix.mul_one]
      exact submatrix_kron_unique () (R.leftMul e.1)
    rw [h0] at h
    have h1 : toReg (atUnit (R.regAlgebra laws) (0 : R.OMap [] [])) = R.leftMul 0 := by
      rw [leftMul_zero]
      ext i j
      simp [toReg, atUnit]
    exact leftMul_injective laws (h.symm.trans h1)
  have hinc' : ∀ a, R.prod i.1.1 (W.inc (ty a)) = i.1.1 := fun a => by
    rw [← i.2, R.prod_assoc laws, hinc a]
  obtain ⟨par', ρ, hρ⟩ := exists_atomReading hW hsplit ty (W.dim ∘ ty) rfl i.1 hinc'
  -- the twists agree, both squaring to the common loop scalar
  have htw : ∀ a, ρ.twist a = ρ₀.twist a := by
    intro a
    obtain ⟨μ, hμ⟩ := loop_smul_belowOn hW hsplit hPS hPloop hc (ty a)
    have h1 := hρ.twist_sq a
    have h0 := hρ₀.twist_sq a
    rw [hμ i] at h1
    rw [hμ ⟨e₀, he₀⟩] at h0
    have e1 : μ = (ρ.twist a : L.K) ^ 2 := smul_left_injective L.K (hne i.1) h1
    have e0 : μ = (ρ₀.twist a : L.K) ^ 2 := smul_left_injective L.K (hne e₀) h0
    have e2 : ((ρ.twist a ^ 2 : ℕ) : L.K) = ((ρ₀.twist a ^ 2 : ℕ) : L.K) := by
      rw [Nat.cast_pow, Nat.cast_pow, ← e1, ← e0]
    have e3 : ((ρ.twist a ^ 2 : ℕ) : ℂ) = ((ρ₀.twist a ^ 2 : ℕ) : ℂ) := by
      have h := congrArg L.complexEmbedding e2
      rwa [map_natCast, map_natCast] at h
    exact Nat.pow_left_injective two_ne_zero (Nat.cast_injective e3)
  have hpar : par' = par := by
    funext a j
    rw [hρ.parity_eq a j, hρ₀.parity_eq a j, htw a]
  subst hpar
  exact ⟨ρ, hρ⟩

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Evaluation.Odd.Typed.Actual
public import SymPlGH.Problem.Cyclic.CyclicCheckerboardRawType
public import SymPlGH.Problem.Cyclic.CyclicCommonSquareWord

/-!
# Whole finite type of the typed actual class at a cyclic presentation

Lemma 15.6 (the palette has whole finite type at every typed boundary), with Section 15.

At a framed cyclic presentation with finite raw type, the typed actual class of its local
palette (`typedAlphabet` of `localPalette D period`, read by the complex embedding of the field)
has finitely many projective rays between any two typed words (`typedPaletteFiniteType`), and
the powers of every actual endomorphism lie on finitely many rays (`typedFinitePowerRays`).

The theta wires use the tag period, which every block entry, and both local residue moduli,
divide; the adjoint uses the mirror placement of the tag period, whose edge bundles and labels
read the complex conjugates (`exists_localComplexMirror`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Typed

open SymPlGH.TwoSorted SymPlGH.Decision.Spaces Word
open SymPlGH.TwoSorted.FramedCyclicPresentation (localPalette)

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {period : ℕ}

/-- The complex embedding of the field of a framed product. -/
abbrev frameEmb (D : FramedProductData P R) : D.presentation.field.K →+* ℂ :=
  D.presentation.field.complexEmbedding

/-- The mirror of the local palette at the tag period reads the complex conjugates. -/
theorem exists_localComplexMirror (C : FramedCyclicPresentation D period) :
    Nonempty (ComplexMirror (localPalette D period) (frameEmb D)) := by
  choose leftLabel left_grade leftRead using D.exists_leftFramedConjugate
  choose rightLabel right_grade rightRead using D.exists_rightFramedConjugate
  have reduce {m n a b : ℕ} (divides : m ∣ n) (opposite : (b : ZMod n) = -(a : ZMod n)) :
      ((b % m : ℕ) : ZMod m) = -((a % m : ℕ) : ZMod m) := by
    simpa only [ZMod.natCast_mod, map_natCast, map_neg]
      using congrArg (ZMod.castHom divides (ZMod m)) opposite
  let M : MarkedMirrorPlacement (localPalette D period) := {
    period := C.tagPeriod
    positive := C.tag_period_positive
    leftDivides := (Nat.gcd_dvd_left D.leftFramedOrder period).trans C.leftDivides
    rightDivides := (Nat.gcd_dvd_left D.rightFramedOrder period).trans C.rightDivides
    leftLabel
    rightLabel
    left_grade := fun i => reduce (Nat.gcd_dvd_left D.leftFramedOrder period) (left_grade i)
    right_grade := fun i => reduce (Nat.gcd_dvd_left D.rightFramedOrder period) (right_grade i) }
  refine ⟨⟨M, ?_, fun i x => leftRead i x, fun i y => rightRead i y⟩⟩
  intro x y
  rw [map_pow]
  apply (SymPlGH.GHStatement.finiteOrderPhase_conjugate_eq_power _ C.tagPeriod C.tag_period_positive ?_).symm
  rw [← map_pow, C.tagPeriod_block_pow, map_one]

/-- The theta data of a cyclic presentation with at least one colour. -/
def thetaData (C : FramedCyclicPresentation D period) (positive : 0 < q) :
    ThetaData (localPalette D period) (frameEmb D) where
  period := C.tagPeriod
  positive := C.tag_period_positive
  leftDiv := (Nat.gcd_dvd_left D.leftFramedOrder period).trans C.leftDivides
  rightDiv := (Nat.gcd_dvd_left D.rightFramedOrder period).trans C.rightDivides
  hadamard := C.local_isHadamard positive
  torsion x y := by rw [← map_pow, C.tagPeriod_block_pow, map_one]
  colours := positive

/-- With no colours every coordinate space of a word has at most one point. -/
theorem index_subsingleton_of_zero {R' : ResiduePalette P} (zero : q = 0) :
    ∀ W : Word (Letter R'), Subsingleton (Index (fun _ => q) W)
  | .empty => inferInstanceAs (Subsingleton Unit)
  | .letter _ => by subst zero; exact inferInstanceAs (Subsingleton (Fin 0))
  | .tensor X Y => by
    have := index_subsingleton_of_zero zero X
    have := index_subsingleton_of_zero zero Y
    exact inferInstanceAs (Subsingleton (_ × _))

/-- Matrices between spaces with at most one point lie on at most two rays. -/
theorem matrix_rays_finite_of_subsingleton {m n : Type} [Fintype m] [Fintype n] [Subsingleton m]
    [Subsingleton n] (S : Set (Matrix m n ℂ)) : (projectiveRay ℂ '' S).Finite := by
  classical
  apply (finite_projectiveRay_scalarLine ℂ (fun (_ : m) (_ : n) => (1 : ℂ))).subset
  rintro _ ⟨A, _, rfl⟩
  by_cases h : Nonempty (m × n)
  · obtain ⟨⟨i, j⟩⟩ := h
    refine ⟨A i j • fun _ _ => 1, ⟨A i j, rfl⟩, ?_⟩
    congr 1
    funext a b
    rw [Subsingleton.elim a i, Subsingleton.elim b j]
    simp
  · refine ⟨(0 : ℂ) • fun _ _ => 1, ⟨0, rfl⟩, ?_⟩
    congr 1
    funext a b
    exact (h ⟨(a, b)⟩).elim

/-- **Lemma 15.6, whole finite type at every typed boundary.** At a framed cyclic presentation
with finite raw type, the generated maps of the typed actual class of its local palette
between any two typed words lie on finitely many projective rays. -/
theorem typedPaletteFiniteType (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (X Y : Word (Letter (localPalette D period))) : (actualRays (frameEmb D) X Y).Finite := by
  rcases Nat.eq_zero_or_pos q with zero | positive
  · have := index_subsingleton_of_zero (R' := localPalette D period) zero X
    have := index_subsingleton_of_zero (R' := localPalette D period) zero Y
    exact matrix_rays_finite_of_subsingleton _
  · obtain ⟨M⟩ := exists_localComplexMirror C
    exact actualRays_finite (frameEmb D) (thetaData C positive) M
      (fun w => C.finite_markedRays_of_rawType finite w) X Y

end SymPlGH.Evaluation.Odd.Typed

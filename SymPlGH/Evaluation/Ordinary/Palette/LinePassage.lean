module

public import SymPlGH.Evaluation.Ordinary.Palette.LiftReps
public import SymPlGH.Evaluation.Ordinary.Record.LineProbeCharge
public import SymPlGH.Evaluation.Ordinary.ProbeStatePerm
public import SymPlGH.Evaluation.Ordinary.ProbeOrderLift

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passage of the code past a field line

Lemma 17.6 (every nonzero actual unary `w` has a code permutation `Pi_w`, `e_a ↦ e_(pi_w(a))`, with
`c(z ⊗ w) = w ⊗ Pi_w z`), Lemmas 17.8 and 17.16 and Theorem 17.23 (the dual uses the inverse permutation).

A field line of the palette is the line object `L_w` of the field state `w` of its letter
(`lineLetterPass`: the even line of an even residue, the odd line or its dual of an odd residue, the
empty state when all moments vanish). The passage of the code past it is the restricted passage
`c` on `K ⊗ L_w`; on the points of the code it is the charge permutation `Π_w`. Its host map is the
transport of the state (`lineCross`, the channel `X ↦ Σ_z W_z X W_z*` of the blocks of the passage
of `w`), which permutes the code basis `e_a = vec P_a / √d` by the charge `lineCodePerm`
(`lineCross_codeIso`) and is a multiple of the reading of a diagram of the class library
(`lineCross_rep`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open PlanarHom SymPlGH SymPlGH.Assembly SymPlGH.FiniteType ChannelProjection
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter LetterPass lineLetterPass
  lineLetter_laws lineLetterPass_eq_even lineLetterPass_eq_odd lineLetterPass_eq_dual
  lineLetterPass_eq_vanish probeTransport_empty_one odd_dualRep dualRep_live)
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)

/-- The field state of a line letter with its code charge Lemmas 17.8 and 17.9. -/
abbrev linePass (ℓ : LineLetter L.period) : LetterPass L P.hdiag P.frt :=
  lineLetterPass L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ ℓ

/-- The transport laws of the state of a line letter. -/
theorem linePass_laws (ℓ : LineLetter L.period) :
    KrausProbeLaws P.atoms (cableBlock (wordCable P.tri (codePK P.atoms) (linePass P ℓ).word)
      (linePass P ℓ).state) :=
  (lineLetter_laws L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ ℓ).1

/-- **The code charge of a line letter** `π_w` Lemma 17.6: `e_a ↦ e_(π_w a)`. -/
def lineCodePerm (ℓ : LineLetter L.period) : Equiv.Perm P.atoms.A :=
  statePerm (liftAtoms_transpose L P.frt) (linePass_laws P ℓ)

/-- **The host of the passage of the code past a line**: the transport of the field state. -/
def lineCross (ℓ : LineLetter L.period) : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ :=
  transportMatrix (wordCable P.tri (codePK P.atoms) (linePass P ℓ).word) (linePass P ℓ).state

/-- **The passage past a line permutes the code basis by the charge**: `T U = U Π_w`. -/
theorem lineCross_codeIso (ℓ : LineLetter L.period) :
    lineCross P ℓ * codeIso P.atoms = codeIso P.atoms * probePermMat P.atoms (lineCodePerm P ℓ) :=
  transport_codeIso (liftAtoms_transpose L P.frt) (linePass_laws P ℓ)

/-- **The passage past a line read on the code points is the charge permutation.** -/
theorem lineCross_compress (ℓ : LineLetter L.period) :
    (codeIso P.atoms)ᴴ * lineCross P ℓ * codeIso P.atoms = probePermMat P.atoms (lineCodePerm P ℓ) := by
  rw [Matrix.mul_assoc, lineCross_codeIso, ← Matrix.mul_assoc, codeIso_isometry, Matrix.one_mul]

/-- A transport matrix is the identity when the transport is. -/
theorem transportMatrix_eq_one_of {n : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]
    {c : Y × Fin n → Fin n × Y → ℂ} {t : Y → ℂ}
    (h : ∀ X : Matrix (Fin n) (Fin n) ℂ, probeTransport c t X = X) : transportMatrix c t = 1 := by
  ext p p'
  have e := congrFun (transportMatrix_mulVec c t (Matrix.of fun i j => if (i, j) = p' then 1 else 0)) p
  rw [h] at e
  have hs : entries (Matrix.of fun i j => if ((i, j) : Fin n × Fin n) = p' then (1 : ℂ) else 0) =
      Pi.single p' 1 := by
    funext x
    simp [entries, Pi.single_apply]
  rw [hs, Matrix.mulVec_single_one] at e
  rw [Matrix.one_apply]
  rw [Matrix.col_apply] at e
  rw [e, Pi.single_apply]

/-- The flat reading of a matrix on the pair is its reading on two flat ports. -/
theorem rectOf_pair {n : ℕ} (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    rectOf n (X := pair) (Y := pair) A = A.submatrix (finTwoArrowEquiv (Fin n)) (finTwoArrowEquiv (Fin n)) := by
  ext y x
  rfl

/-- The transport matrix of a placed channel is placed. -/
theorem transportMatrix_rep_of_channel {Y : Type} [Fintype Y] [DecidableEq Y]
    {c : Y × Fin L.order → Fin L.order × Y → ℂ} {t : Y → ℂ}
    (hP : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      ((cableChannel c t).submatrix (finTwoArrowEquiv (Fin L.order)) (finTwoArrowEquiv (Fin L.order))))) :
    LibRep (classLibrary L) (X := pair) (Y := pair) (transportMatrix c t) := by
  obtain ⟨Pc⟩ := hP
  refine LibRep.gen ⟨(reversePlace2 Pc).congr ?_⟩
  rw [rectOf_pair]
  ext y x
  rfl

/-- **The passage past a line is represented** in the class library. -/
theorem lineCross_rep (ℓ : LineLetter L.period) :
    LibRep (classLibrary L) (X := pair) (Y := pair) (lineCross P ℓ) := by
  unfold lineCross linePass
  by_cases hW : ∃ a, liftMoment L a ((ℓ.1 : ℕ) + L.period) ≠ 0
  · by_cases hd : Even ((ℓ.1 : ℕ) + L.period)
    · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_even L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ ℓ hW hd
      rw [e]
      exact transportMatrix_rep_of_channel
        (letterChannel_placed L P.hdiag P.scale (evenLineT_placed L P.hdiag hd (by omega) hW) _)
    · have ho : Odd ((ℓ.1 : ℕ) + L.period) := Nat.not_even_iff_odd.mp hd
      by_cases hb : ℓ.2 = true
      · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_dual L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ ℓ hW hd hb
        rw [e]
        exact transportMatrix_rep_of_channel (pairChannel_placed L P.hdiag P.scale
          (dualLineT_placed L P.hdiag P.scale P.odd₀ (odd_dualRep L ho) P.lt₀ P.live₀ (dualRep_live L hW)) _)
      · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_odd L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ ℓ hW hd
          (by simpa using hb)
        rw [e]
        exact transportMatrix_rep_of_channel (pairChannel_placed L P.hdiag P.scale
          (lineT_placed L P.hdiag P.odd₀ ho P.lt₀ P.live₀ hW) _)
  · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_vanish L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ ℓ hW
    rw [e]
    rw [transportMatrix_eq_one_of (probeTransport_empty_one _ _)]
    exact LibRep.one pair

end SymPlGH.Evaluation.Ordinary.Palette

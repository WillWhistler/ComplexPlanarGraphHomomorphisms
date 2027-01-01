module

public import SymPlGH.Evaluation.Ordinary.Palette.LineDual
public import SymPlGH.Evaluation.Ordinary.Palette.Alphabet
public import SymPlGH.Evaluation.Ordinary.Record.LineVacuumRays

@[expose] public section

attribute [local simp] Function.swap

/-!
# The palette with each line read on its line object

Lemma 17.9. The line object `L_w` of a field state `w` is
the range of the unit state `w` on its word. Here every line letter of the physical palette is read
on its line object: its word is the word of its state (`palLineWord`: the pair for an odd line or its
dual, one strand for an even line, the empty word when all moments vanish) and its chart is the
state itself (`palLineState`, an isometry from the one-dimensional letter, since the state is a unit
state). Every other letter keeps its chart.

The new charts are the old ones followed by the state of each line (`spreadW`, `lineChart_eq`), and
the state is a represented matrix of the class library (`palLineState_rep`). So every generator of the
palette is still a multiple of a compression of a diagram of the class library
(`linePaletteRealization`, `linePalette_realizes`); the reads of the palette are unchanged. On this
realization the code crosses a line by the cabled passage of the code pair past the state word, whose
compression is the charge of the line (Lemma 17.6: `c(z ⊗ w) = w ⊗ Π_w z`, `cpair_palLineState`).
The charge of the transport of a line and the charge of the passage of the transposed atoms agree
through the transposition of the atoms (`lineCodePerm_atomTranspose`), so the charges of the lines
commute on the code points (`lineCodePerm_commute`, Lemma 17.8).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open PlanarHom SymPlGH SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter lineLetter_laws
  lineLetterPass_eq_even lineLetterPass_eq_odd lineLetterPass_eq_dual lineLetterPass_eq_vanish
  odd_dualRep dualRep_live)
open SymPlGH.Evaluation.Odd (TypedRealization)
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- The word of the line object of a line letter: the word of its state. -/
abbrev palLineWord (ℓ : LineLetter L.period) : Word Unit := (linePass P ℓ).word

/-- The state of a line letter, as a column on the word of its line object. -/
def palLineState (ℓ : LineLetter L.period) :
    Matrix (Index (fun _ : Unit => L.order) (palLineWord P ℓ)) Unit ℂ :=
  fun x _ => (linePass P ℓ).state x

/-- Each line state of the palette is an isometry. -/
theorem palLineState_isometry (ℓ : LineLetter L.period) : (palLineState P ℓ)ᴴ * palLineState P ℓ = 1 := by
  ext u v
  have h := (lineLetter_laws L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ ℓ).2
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, palLineState, Matrix.one_apply_eq]
  exact h

/-- **The state of a line letter is represented** in the class library. -/
theorem palLineState_rep (ℓ : LineLetter L.period) :
    LibRep (classLibrary L) (X := .empty) (Y := palLineWord P ℓ) (palLineState P ℓ) := by
  unfold palLineState palLineWord linePass
  by_cases hW : ∃ a, liftMoment L a ((ℓ.1 : ℕ) + L.period) ≠ 0
  · by_cases hd : Even ((ℓ.1 : ℕ) + L.period)
    · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_even L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ ℓ hW hd
      rw [e]
      exact LibRep.gen (evenLineT_placed L P.hdiag hd (by omega) hW)
    · have ho : Odd ((ℓ.1 : ℕ) + L.period) := Nat.not_even_iff_odd.mp hd
      by_cases hb : ℓ.2 = true
      · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_dual L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ ℓ hW hd hb
        rw [e]
        exact LibRep.gen (dualLineT_placed L P.hdiag P.scale P.odd₀ (odd_dualRep L ho) P.lt₀ P.live₀
          (dualRep_live L hW))
      · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_odd L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ ℓ hW hd
          (by simpa using hb)
        rw [e]
        exact LibRep.gen (lineT_placed L P.hdiag P.odd₀ ho P.lt₀ P.live₀ hW)
  · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_vanish L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ ℓ hW
    rw [e]
    have h1 : (fun (_ : Unit) (_ : Unit) => (1 : ℂ)) = (1 : Matrix Unit Unit ℂ) := by
      ext u v; simp
    exact h1 ▸ LibRep.one .empty

/-- Sandwiching a scalar multiple is the scalar multiple of the sandwich. -/
theorem smul_sandwich {α β : Type} [Fintype α] [Fintype β] (S : Matrix α β ℂ) (R : Matrix β β ℂ) (c : ℂ) :
    S * (c • R) * Sᴴ = c • (S * R * Sᴴ) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- The word of a letter on its line object. -/
def letterWordL : PLetter L.period → Word Unit
  | some .even => .letter ()
  | some (.odd _) => .tensor (.letter ()) (.letter ())
  | some (.line r d) => palLineWord P (r, d)
  | none => .tensor (.letter ()) (.letter ())

/-- The spreading of a letter onto its line object: the state on a line, the identity otherwise. -/
def spreadL : ∀ a : PLetter L.period,
    Matrix (Index (fun _ : Unit => L.order) (letterWordL P a)) (Index (fun _ : Unit => L.order) (letterWord a)) ℂ
  | some .even => (1 : Matrix (Fin L.order) (Fin L.order) ℂ)
  | some (.odd _) => (1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ)
  | some (.line r d) => palLineState P (r, d)
  | none => (1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ)

/-- The spread of each letter is an isometry. -/
theorem spreadL_isometry : ∀ a, (spreadL P a)ᴴ * spreadL P a = 1
  | some .even => by
    change (1 : Matrix (Fin L.order) (Fin L.order) ℂ)ᴴ * (1 : Matrix (Fin L.order) (Fin L.order) ℂ) = 1
    simp
  | some (.odd _) => by
    change (1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ)ᴴ *
      (1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) = 1
    simp
  | some (.line r d) => palLineState_isometry P (r, d)
  | none => by
    change (1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ)ᴴ *
      (1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) = 1
    simp

/-- The spread of each letter is represented in the class library. -/
theorem spreadL_rep : ∀ a, LibRep (classLibrary L) (X := letterWord a) (Y := letterWordL P a) (spreadL P a)
  | some .even => LibRep.one (.letter ())
  | some (.odd _) => LibRep.one (.tensor (.letter ()) (.letter ()))
  | some (.line r d) => palLineState_rep P (r, d)
  | none => LibRep.one (.tensor (.letter ()) (.letter ()))

/-- **The charts of the letters, each line on its line object.** -/
def iotaL (a : PLetter L.period) :
    Matrix (Index (fun _ : Unit => L.order) (letterWordL P a)) (Fin (pdim P a)) ℂ :=
  spreadL P a * iota P a

/-- The chart of each letter with lines read on their line objects is an isometry. -/
theorem iotaL_iso (a : PLetter L.period) : (iotaL P a)ᴴ * iotaL P a = 1 := by
  rw [iotaL, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (spreadL P a)ᴴ,
    spreadL_isometry, Matrix.one_mul, iota_iso]

/-- The range projection of each such chart is a multiple of a library reading. -/
theorem iotaL_range (a : PLetter L.period) :
    ∃ (F : Diagram (libAlphabet (classLibrary L)).Gen (letterWordL P a) (letterWordL P a)) (c : ℂ),
      iotaL P a * (iotaL P a)ᴴ = c • (libAlphabet (classLibrary L)).read' F := by
  obtain ⟨F, c, h⟩ := iota_range P a
  have e : iotaL P a * (iotaL P a)ᴴ = spreadL P a * (iota P a * (iota P a)ᴴ) * (spreadL P a)ᴴ := by
    rw [iotaL, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  obtain ⟨d, c', h'⟩ := ((spreadL_rep P a).adj.comp ((LibRep.read (Lib := classLibrary L) F).comp
    (spreadL_rep P a)) : LibRep (classLibrary L) (spreadL P a * libRead (classLibrary L) F * (spreadL P a)ᴴ))
  refine ⟨d, c * c', ?_⟩
  rw [e, h]
  exact (smul_sandwich _ _ _).trans ((congrArg (c • ·) h').trans (smul_smul _ _ _))

/-- **The palette with each line on its line object**, as a typed realization in the class
library. -/
def linePaletteRealization : TypedRealization (palette P words) (libAlphabet (classLibrary L)) where
  letterWord := letterWordL P
  iota := iotaL P
  iso := iotaL_iso P
  range := iotaL_range P

/-- The charts of the realization with lines on the empty word, on the coordinates of the class
library. -/
abbrev chartE (X : Word (PLetter L.period)) :
    Matrix (Index (fun _ : Unit => L.order) ((paletteRealization P words).realize X))
      (Index (palette P words).dim X) ℂ :=
  (paletteRealization P words).chart X

/-- The charts of the realization with lines on their line objects. -/
abbrev chartL (X : Word (PLetter L.period)) :
    Matrix (Index (fun _ : Unit => L.order) ((linePaletteRealization P words).realize X))
      (Index (palette P words).dim X) ℂ :=
  (linePaletteRealization P words).chart X

/-- The spreading of a word: the states of its lines. -/
def spreadW : ∀ X : Word (PLetter L.period),
    Matrix (Index (fun _ : Unit => L.order) ((linePaletteRealization P words).realize X))
      (Index (fun _ : Unit => L.order) ((paletteRealization P words).realize X)) ℂ
  | .empty => (1 : Matrix Unit Unit ℂ)
  | .letter a => spreadL P a
  | .tensor X Y => spreadW X ⊗ₖ spreadW Y

/-- The spread map of each word is represented in the class library. -/
theorem spreadW_rep : ∀ X, LibRep (classLibrary L) (spreadW P words X)
  | .empty => LibRep.one .empty
  | .letter a => spreadL_rep P a
  | .tensor X Y => (spreadW_rep X).kron (spreadW_rep Y)

/-- **The new charts are the old charts followed by the states of the lines.** -/
theorem lineChart_eq : ∀ X : Word (PLetter L.period),
    chartL P words X = spreadW P words X * chartE P words X
  | .empty => by
    change (1 : Matrix Unit Unit ℂ) = (1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ)
    simp
  | .letter a => rfl
  | .tensor X Y => by
    change chartL P words X ⊗ₖ chartL P words Y =
      (spreadW P words X ⊗ₖ spreadW P words Y) * (chartE P words X ⊗ₖ chartE P words Y)
    rw [lineChart_eq X, lineChart_eq Y, mul_kronecker_mul]

/-! ## The charge of a line on the transposed atoms -/

/-- **The two charges of a line letter agree up to transposition of the atoms**: the charge of the
transport on the atoms `P_a` (`lineCodePerm`) is the charge of the passage of the transposed atoms
(`codeLineCharge`, the charge of `StatePasses`) read through `P_b ↦ P_bᵀ`. -/
theorem lineCodePerm_atomTranspose (ℓ : LineLetter L.period) (b : P.atoms.A) :
    lineCodePerm P ℓ (atomTranspose (liftAtoms_transpose L P.frt) b) =
      atomTranspose (liftAtoms_transpose L P.frt)
        (TypedRecord.codeLineCharge L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ ℓ b) := by
  apply atom_eq_of_P
  have h1 := probeTransport_atom_perm (liftAtoms_transpose L P.frt) (linePass_laws P ℓ)
    (atomTranspose (liftAtoms_transpose L P.frt) b)
  have h2 := TypedRecord.lineTransport_atom L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ ℓ b
  exact (h1.symm.trans ((congrArg (probeTransport (wordCable P.tri (codePK P.atoms) (linePass P ℓ).word)
    (linePass P ℓ).state) (atomTranspose_spec (liftAtoms_transpose L P.frt) b).symm).trans h2)).trans
    (atomTranspose_spec (liftAtoms_transpose L P.frt) _)

/-- **The code passes the line object with the charge of the line** (Lemma 17.6,
`c(e_a ⊗ w) = w ⊗ e_(π_w a)`): the cabled passage of the code pair past the word of the state of a
line letter sends `e_a ⊗ w` to `w ⊗ e_(lineCodePerm a)`. -/
theorem cpair_palLineState (ℓ : LineLetter L.period) (a : P.atoms.A)
    (y : cI P.tri (codePK P.atoms) (palLineWord P ℓ)) (x' : Fin L.order × Fin L.order) :
    ∑ k : Fin L.order × Fin L.order, ∑ y₀ : cI P.tri (codePK P.atoms) (palLineWord P ℓ),
        cpair P.tri (codePK P.atoms) (palLineWord P ℓ) (y, x') (k, y₀) * codeIso P.atoms k a *
          (linePass P ℓ).state y₀ =
      (linePass P ℓ).state y * codeIso P.atoms x' (lineCodePerm P ℓ a) := by
  have htr := liftAtoms_transpose L P.frt
  have hp := (linePass P ℓ).passes (atomTranspose htr a) y x'
  have e1 : ∀ k : Fin L.order × Fin L.order,
      (P.atoms.P (atomTranspose htr a))ᵀ k.1 k.2 = P.atoms.P a k.1 k.2 := fun k => by
    rw [← atom_eq_transpose htr a]
  have e2 : (P.atoms.P (TypedRecord.codeLineCharge L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ ℓ
      (atomTranspose htr a)))ᵀ = P.atoms.P (lineCodePerm P ℓ a) := by
    have := lineCodePerm_atomTranspose P ℓ (atomTranspose htr a)
    rw [atomTranspose_invol] at this
    rw [this, atomTranspose_spec]
  simp only [e1] at hp
  have hp' := hp.trans (congrArg (fun Z : Matrix (Fin L.order) (Fin L.order) ℂ =>
    (linePass P ℓ).state y * Z x'.1 x'.2) e2)
  calc _ = (∑ k : Fin L.order × Fin L.order, ∑ y₀ : cI P.tri (codePK P.atoms) (palLineWord P ℓ),
        cpair P.tri (codePK P.atoms) (palLineWord P ℓ) (y, x') (k, y₀) * P.atoms.P a k.1 k.2 *
          (linePass P ℓ).state y₀) / (Real.sqrt P.atoms.d : ℂ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun y₀ _ => ?_
        simp only [codeIso]
        ring
    _ = _ := by
        rw [hp']
        simp only [codeIso]
        ring

end SymPlGH.Evaluation.Ordinary.Palette

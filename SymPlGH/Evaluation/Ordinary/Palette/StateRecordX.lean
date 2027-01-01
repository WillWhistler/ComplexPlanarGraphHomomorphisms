module

public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordRays
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreTags
public import SymPlGH.Evaluation.Ordinary.Palette.StateXPairGen

@[expose] public section

attribute [local simp] Function.swap

/-!
# The record palette with the letter crossings, the strand algebra, a projection of the strand and the pair bends

Lemma 17.19 (the centre projection `P_Z := m_N c_(N,N) (θ_N ⊗ I) m_N^*`, built from the product of `N`, its
crossing and its curl, already a morphism of the opening), Lemma 17.7 (the odd strand presented on the even word
`A A`), Theorem 17.5 (the library has finite raw type at each typed boundary), Theorem 17.23 (the pair of
mutually dual fibre bases is identified by the standard pairing, the dual basis being the basis on a reversed
wire), Lemma 17.24. The centre code of Lemma 17.19 is built from the structural
crossing of the strand, the product and unit of the strand and the vacuum reader, and its range is cut out by a
projection `Π` of the strand. The record palette is therefore enlarged by the crossings of every two letters (the
cabled structural crossings of their realized words), the product and unit of the strand, and the projection
(`RecordGenX`, `recordPaletteX`). An odd letter is realized on the whole pair `A A`, and its reversed wire is bent by
the pure bend of the whole pair, the nested pair of structural cups in reverse-dual order `1 ↦ Σ (a, b) ⊗ (b, a)`
(`statePairCupMat`, `statePairCup`), which is a generator as well.

Every generator, expanded by the charts of the palette with field lines on states, is a multiple of the reading of a
diagram of the library alphabet of the class library (`recordGenX_compress`), the projection as soon as its expansion is
(the hypothesis `hPz`). Hence every diagram of the enlarged palette is a multiple of the compression of a diagram of the
library alphabet (`recordX_compress`), and at finite raw type its diagrams between any two words lie on finitely many
rays (`recordPaletteX_rays_finite`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Parity
open PlanarHom SymPlGH SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

/-- **The generators of the enlarged record palette**: the generators of the record palette, the crossing of every two
letters, the projection of the strand, the product and unit of the strand, the pure bend of the whole pair of each
odd letter, the read projections of each odd letter into its pair and back, and the left action of the strand on the
dual odd letter. -/
inductive RecordGenX (N : ℕ) {W : Type} (words : W → List (LineLetter N)) :
    Word (PLetter N) → Word (PLetter N) → Type
  | old {X Y : Word (PLetter N)} (g : RecordGen N words X Y) : RecordGenX N words X Y
  | cross (a b : PLetter N) :
      RecordGenX N words (.tensor (.letter a) (.letter b)) (.tensor (.letter b) (.letter a))
  | proj : RecordGenX N words (.letter (some .even)) (.letter (some .even))
  | mulA : RecordGenX N words (.tensor (.letter (some .even)) (.letter (some .even))) (.letter (some .even))
  | unitA : RecordGenX N words .empty (.letter (some .even))
  | pairCup (o : Bool) : RecordGenX N words .empty (roleWord [CompiledLetter.dualL (.odd o), .odd o])
  | pairOpen (o : Bool) :
      RecordGenX N words (.letter (some (.odd o))) (.tensor (.letter (some .even)) (.letter (some .even)))
  | pairClose (o : Bool) :
      RecordGenX N words (.tensor (.letter (some .even)) (.letter (some .even))) (.letter (some (.odd o)))
  | leftDual :
      RecordGenX N words (.tensor (.letter (some .even)) (.letter (some (.odd false)))) (.letter (some (.odd false)))

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- **The crossing of two letters** in the palette with field lines on states: the cabled structural crossing of their
realized words. -/
def stateLetterCross (a b : PLetter L.period) :
    (statePalette P words).homSpan (.tensor (.letter a) (.letter b)) (.tensor (.letter b) (.letter a)) :=
  ⟨(statePalette P words).read
      ⟨crossing (liftAlph L P.hdiag P.frt) (codeCross P.tri (codePK P.atoms)) (letterWordL P a) (letterWordL P b),
        code_mem_ext P words (crossing_mem (liftAlph L P.hdiag P.frt) (codeCross P.tri (codePK P.atoms))
          (fun ℓ ℓ' => structural_mem P.tri (codePK P.atoms) (structuralCross_mem P.tri ℓ ℓ'))
          (letterWordL P a) (letterWordL P b))⟩,
    (statePalette P words).gen_mem _⟩

local notation "Pr" => (Word.tensor (Word.letter ()) (Word.letter ()) : Word Unit)

/-- **The pure bend of the whole pair of an odd letter** on its realized word `(A A) (A A)`: the nested pair of
structural cups in reverse-dual order, `1 ↦ Σ (a, b) ⊗ (b, a)`. -/
def statePairCupMat (o : Bool) :
    Mat (lineExtAlph P words).dim (rL P words .empty) (rL P words (roleWord [CompiledLetter.dualL (.odd o), .odd o])) :=
  retype (X := .empty) (Y := .tensor Pr Pr) rfl rfl (nestedCupDual (n := L.order))

/-- The pure bend of the whole pair is generated. -/
theorem statePairCupMat_mem (o : Bool) :
    statePairCupMat P words o ∈ (lineExtAlph P words).homSpan (rL P words .empty)
      (rL P words (roleWord [CompiledLetter.dualL (.odd o), .odd o])) :=
  retype_memF (X' := rL P words .empty) (Y' := rL P words (roleWord [CompiledLetter.dualL (.odd o), .odd o]))
    (by rfl) (by rfl) (structural_mem_ext P words (nestedCupDual_mem P.tri))

/-- **The pure bend of the whole pair of an odd letter** in the palette with field lines on states (Lemma 17.27, the
cup of a reversed wire): the nested pair of structural cups read through the permutation charts of the pairs. -/
def statePairCup (o : Bool) :
    (statePalette P words).homSpan .empty (roleWord [CompiledLetter.dualL (.odd o), .odd o]) :=
  ⟨(statePalette P words).read ⟨statePairCupMat P words o, statePairCupMat_mem P words o⟩,
    (statePalette P words).gen_mem _⟩

/-- The maps of the generators of the enlarged record palette, for a map `Π` of the strand. -/
def recordGenMapX (Pz : (statePalette P words).homSpan αA αA) :
    ∀ {X Y : Word (PLetter L.period)}, RecordGenX L.period words X Y → (statePalette P words).homSpan X Y
  | _, _, .old g => recordGenMap P words g
  | _, _, .cross a b => stateLetterCross P words a b
  | _, _, .proj => Pz
  | _, _, .mulA => stateMulA P words
  | _, _, .unitA => stateUnitA P words
  | _, _, .pairCup o => statePairCup P words o
  | _, _, .pairOpen o => ⟨(statePalette P words).read (pairOpenG P words o), (statePalette P words).gen_mem _⟩
  | _, _, .pairClose o => ⟨(statePalette P words).read (pairCloseG P words o), (statePalette P words).gen_mem _⟩
  | _, _, .leftDual => ⟨(statePalette P words).read (leftActDualG P words), (statePalette P words).gen_mem _⟩

/-- **The enlarged record palette** (for Lemma 17.19): the palette with field lines on states generated
by the actual coupons of the record palette, the crossings of the letters, the product and unit of the strand, a
projection of the strand and the pure bends of the whole pairs. -/
abbrev recordPaletteX (Pz : (statePalette P words).homSpan αA αA) : Alphabet (PLetter L.period) :=
  subPalette (statePalette P words) (RecordGenX L.period words) (recordGenMapX P words Pz)

/-- The chart of a word of the enlarged record palette, in the coordinates of the class library. -/
abbrev libChartX (Pz : (statePalette P words).homSpan αA αA) (X : Word (PLetter L.period)) :
    Matrix (Index (fun _ : Unit => L.order) (rL P words X)) (Index (recordPaletteX P words Pz).dim X) ℂ :=
  stateChartL P words X

/-- The library chart with letter crossings of every word is an isometry. -/
theorem libChartX_isometry (Pz : (statePalette P words).homSpan αA αA) (X : Word (PLetter L.period)) :
    (libChartX P words Pz X)ᴴ * libChartX P words Pz X = 1 :=
  stateChartL_isometry P words X

/-- The range projection of each such chart is a multiple of a library reading. -/
theorem libChartX_libRange (Pz : (statePalette P words).homSpan αA αA) (X : Word (PLetter L.period)) :
    ∃ (F : Diagram (libAlphabet (classLibrary L)).Gen (rL P words X) (rL P words X)) (c : ℂ),
      libChartX P words Pz X * (libChartX P words Pz X)ᴴ = c • libRead (classLibrary L) F :=
  stateChartL_libRange P words X

/-- **Every generator of the enlarged record palette is a multiple of the compression of a diagram of the library**,
the projection as soon as its expansion is represented. -/
theorem recordGenX_compress (Pz : (statePalette P words).homSpan αA αA)
    (hPz : ∃ (F : Diagram (libAlphabet (classLibrary L)).Gen (rL P words αA) (rL P words αA)) (c : ℂ),
      Pz.1 = c • ((libChartX P words Pz αA)ᴴ * libRead (classLibrary L) F * libChartX P words Pz αA)) :
    ∀ {X Y : Word (PLetter L.period)} (g : RecordGenX L.period words X Y),
      ∃ (F : Diagram (libAlphabet (classLibrary L)).Gen (rL P words X) (rL P words Y)) (c : ℂ),
        (recordPaletteX P words Pz).read g =
          c • ((libChartX P words Pz Y)ᴴ * libRead (classLibrary L) F * libChartX P words Pz X)
  | _, _, .old g => by
    obtain ⟨F, c, h⟩ := recordGen_compress P words g
    exact ⟨F, c, h⟩
  | _, _, .cross a b => by
    obtain ⟨F, c, h⟩ := crossing_libRep (codePK P.atoms) P.ok (letterWordL P a) (letterWordL P b)
    exact ⟨F, c, compress_of_smul (libChartX P words Pz (.tensor (.letter b) (.letter a)))
      (libChartX P words Pz (.tensor (.letter a) (.letter b))) _ _ c h⟩
  | _, _, .proj => hPz
  | _, _, .mulA => by
    obtain ⟨F, c, h⟩ := (copy_rep P.ok).adj
    exact ⟨F, c, compress_of_smul (libChartX P words Pz αA) (libChartX P words Pz (.tensor αA αA)) _ _ c h⟩
  | _, _, .unitA => by
    obtain ⟨F, c, h⟩ := unit_rep P.ok
    exact ⟨F, c, compress_of_smul (libChartX P words Pz αA) (libChartX P words Pz .empty) _ _ c h⟩
  | _, _, .pairCup o => by
    obtain ⟨F, c, h⟩ := (nestedCupDual_rep P.ok).retype P.ok.toLibOK (X' := rL P words .empty)
      (Y' := rL P words (roleWord [CompiledLetter.dualL (.odd o), .odd o])) (by rfl) (by rfl)
    exact ⟨F, c, compress_of_smul (libChartX P words Pz (roleWord [CompiledLetter.dualL (.odd o), .odd o]))
      (libChartX P words Pz .empty) _ _ c h⟩
  | _, _, .pairOpen o => by
    obtain ⟨F, c, h⟩ := pairProj_rep P o
    exact ⟨F, c, compress_of_smul (libChartX P words Pz (.tensor αA αA))
      (libChartX P words Pz (.letter (some (CompiledLetter.odd o)))) _ _ c h⟩
  | _, _, .pairClose o => by
    obtain ⟨F, c, h⟩ := pairProj_rep P o
    exact ⟨F, c, compress_of_smul (libChartX P words Pz (.letter (some (CompiledLetter.odd o))))
      (libChartX P words Pz (.tensor αA αA)) _ _ c h⟩
  | _, _, .leftDual => by
    obtain ⟨F, c, h⟩ := leftActDual_rep P
    exact ⟨F, c, compress_of_smul (libChartX P words Pz (.letter (some (CompiledLetter.odd false))))
      (libChartX P words Pz (.tensor αA (.letter (some (CompiledLetter.odd false))))) _ _ c h⟩

/-- **Every diagram of the enlarged record palette reads as a multiple of the compression of a diagram of the
library.** -/
theorem recordX_compress (Pz : (statePalette P words).homSpan αA αA)
    (hPz : ∃ (F : Diagram (libAlphabet (classLibrary L)).Gen (rL P words αA) (rL P words αA)) (c : ℂ),
      Pz.1 = c • ((libChartX P words Pz αA)ᴴ * libRead (classLibrary L) F * libChartX P words Pz αA)) :
    ∀ {X Y : Word (PLetter L.period)} (Dg : Diagram (recordPaletteX P words Pz).Gen X Y),
      ∃ (F : Diagram (libAlphabet (classLibrary L)).Gen (rL P words X) (rL P words Y)) (c : ℂ),
        (recordPaletteX P words Pz).read' Dg =
          c • ((libChartX P words Pz Y)ᴴ * libRead (classLibrary L) F * libChartX P words Pz X)
  | _, _, .gen g => recordGenX_compress P words Pz hPz g
  | _, _, .id X => by
    obtain ⟨F, c, hF⟩ := libChartX_libRange P words Pz X
    refine ⟨F, c, ?_⟩
    change (1 : Matrix _ _ ℂ) = c • ((libChartX P words Pz X)ᴴ * libRead (classLibrary L) F * libChartX P words Pz X)
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hF,
      show (libChartX P words Pz X)ᴴ * (libChartX P words Pz X * (libChartX P words Pz X)ᴴ) * libChartX P words Pz X =
        ((libChartX P words Pz X)ᴴ * libChartX P words Pz X) * ((libChartX P words Pz X)ᴴ * libChartX P words Pz X) by
        simp only [Matrix.mul_assoc],
      libChartX_isometry P words Pz X, Matrix.one_mul]
  | _, _, .assoc X Y Z => ⟨.assoc _ _ _, 1, by
      simp only [libRead, Alphabet.read']
      exact SymPlGH.Evaluation.Odd.TypedRealization.compress_natural
        (stateChartL_isometry P words (.tensor X (.tensor Y Z)))
        (SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_assoc_kronecker (stateChartL P words X)
          (stateChartL P words Y) (stateChartL P words Z))⟩
  | _, _, .unitL X => ⟨.unitL _, 1, by
      simp only [libRead, Alphabet.read']
      exact SymPlGH.Evaluation.Odd.TypedRealization.compress_natural (stateChartL_isometry P words X)
        (SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_uniqueProd_kronecker (stateChartL P words X))⟩
  | _, _, .unitR X => ⟨.unitR _, 1, by
      simp only [libRead, Alphabet.read']
      exact SymPlGH.Evaluation.Odd.TypedRealization.compress_natural (stateChartL_isometry P words X)
        (SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_prodUnique_kronecker (stateChartL P words X))⟩
  | _, _, .comp (Y := Y) g h => by
    obtain ⟨Fg, c, hg⟩ := recordX_compress Pz hPz g
    obtain ⟨Fh, d, hh⟩ := recordX_compress Pz hPz h
    obtain ⟨Q, e, hQ⟩ := libChartX_libRange P words Pz Y
    refine ⟨.comp Fg (.comp Q Fh), d * c * e, ?_⟩
    change (recordPaletteX P words Pz).read' h * (recordPaletteX P words Pz).read' g = _
    rw [hg, hh]
    change (d • _) * (c • _) = (d * c * e) • (_ * (libRead (classLibrary L) Fh * libRead (classLibrary L) Q *
      libRead (classLibrary L) Fg) * _)
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_smul (d * c) e]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.smul_mul]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (libChartX P words Pz Y), hQ]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  | _, _, .tensor (X := X) (Y := Y) (Z := Z) (W := W') g h => by
    obtain ⟨Fg, c, hg⟩ := recordX_compress Pz hPz g
    obtain ⟨Fh, d, hh⟩ := recordX_compress Pz hPz h
    refine ⟨.tensor Fg Fh, c * d, ?_⟩
    change (recordPaletteX P words Pz).read' g ⊗ₖ (recordPaletteX P words Pz).read' h =
      (c * d) • ((libChartX P words Pz Y ⊗ₖ libChartX P words Pz W')ᴴ *
        (libRead (classLibrary L) Fg ⊗ₖ libRead (classLibrary L) Fh) *
          (libChartX P words Pz X ⊗ₖ libChartX P words Pz Z))
    rw [hg, hh, smul_kronecker, kronecker_smul, smul_smul, conjTranspose_kronecker,
      ← mul_kronecker_mul, ← mul_kronecker_mul]
  | X, Y, .adjoint g => by
    obtain ⟨F, c, hF⟩ := recordX_compress Pz hPz g
    refine ⟨.adjoint F, star c, ?_⟩
    change ((recordPaletteX P words Pz).read' g)ᴴ =
      star c • ((libChartX P words Pz Y)ᴴ * (libRead (classLibrary L) F)ᴴ * libChartX P words Pz X)
    rw [hF, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]

/-- **The enlarged record palette has finitely many rays at every typed boundary** (for Lemma 17.27):
at finite raw type of the class library, when the expansion of the projection of the strand is represented. -/
theorem recordPaletteX_rays_finite (Pz : (statePalette P words).homSpan αA αA)
    (hPz : ∃ (F : Diagram (libAlphabet (classLibrary L)).Gen (rL P words αA) (rL P words αA)) (c : ℂ),
      Pz.1 = c • ((libChartX P words Pz αA)ᴴ * libRead (classLibrary L) F * libChartX P words Pz αA))
    (X Y : Word (PLetter L.period)) :
    (projectiveRay ℂ '' Set.range
      ((recordPaletteX P words Pz).read' : Diagram (recordPaletteX P words Pz).Gen X Y → _)).Finite := by
  apply SymPlGH.Evaluation.Odd.rays_finite_of_compression (libChartX P words Pz Y) (libChartX P words Pz X)
    (classLibAlphabet_finiteType L P.scale P.frt (rL P words X) (rL P words Y))
  rintro _ ⟨Dg, rfl⟩
  obtain ⟨F, c, h⟩ := recordX_compress P words Pz hPz Dg
  exact ⟨_, ⟨F, rfl⟩, c, h⟩

end SymPlGH.Evaluation.Ordinary.Palette

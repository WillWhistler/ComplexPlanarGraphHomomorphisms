module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordInputs
public import SymPlGH.Evaluation.Ordinary.Record.Strands.TableFibreCups
public import SymPlGH.Evaluation.Ordinary.Record.Strands.RecordZRays
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CodeCup
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CodeOpsPins

/-!
# The generators and the standard cups of the palette of the assembly at the cut

Theorem 17.1 (the finitely many tables the evaluation and its tests read), Lemmas 17.27 and 17.16.
Every generator of the palette
of the assembly at the cut is a diagram or a ray-realized map of the record palette at refined tags, so with the
algebraic chart of the record code letter it is a nonzero multiple of an algebraic matrix (`cutGenRead_ray`);
rescaled, the finitely many generators have algebraic matrices and span every generated space (`cutFiniteGens`). The
cups of the letters are the cup generators of the dual letters, standard in the fibre of the inputs; the cup of the
code letter is the copy after the adjoint of the counit, standard at the opened points; so every word has a standard
cup that is a multiple of an algebraic matrix (`cutStdCups`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Odd.Record.AlgebraicReading
open SymPlGH.Decision.RealTest (AlgC mem_algC conj_mem_algC)
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity ZChart recordZPalette recordZCodeOps recordZLetterBends)
open Matrix
open scoped Matrix Kronecker

/-! ## Cups carried along an equality of words -/

section Cast

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab]

/-- A cup carried along an equality of its first word. -/
def castCup {X X' Y : Word L} (h : X = X') (ω : F.homSpan .empty (.tensor X Y)) : F.homSpan .empty (.tensor X' Y) :=
  h ▸ ω

/-- Casting a standard cup along an equality of words gives a standard cup. -/
theorem castCup_standard {R : RegularFibre F Lab} {X X' Y : Word L} (h : X = X') {ω : F.homSpan .empty (.tensor X Y)}
    (hω : CupStandard R ω) : CupStandard R (castCup h ω) := by
  subst h
  exact hω

/-- Casting a cup with an algebraic ray gives a cup with an algebraic ray. -/
theorem castCup_ray {X X' Y : Word L} (h : X = X') {ω : F.homSpan .empty (.tensor X Y)}
    (hω : ∃ (s : ℂ) (A : Mat F.dim .empty (.tensor X Y)), (∀ i j, IsAlgebraic ℚ (A i j)) ∧ ω.1 = s • A) :
    ∃ (s : ℂ) (A : Mat F.dim .empty (.tensor X' Y)), (∀ i j, IsAlgebraic ℚ (A i j)) ∧ (castCup h ω).1 = s • A := by
  subst h
  exact hω

end Cast

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}

/-! ## The generators -/

/-- **Every generator of the palette of the assembly at the cut is a nonzero multiple of an algebraic matrix.** -/
theorem cutGenRead_ray [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (g : CutGenIdx Lf hdiag scale frt hr₀ hrh₀ hW₀) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ i j, IsAlgebraic ℚ (κ * (cutGenRead pd g).1 i j) := by
  have hPz := pd.hPz
  have hR : ∀ {X Y : Word (PLetter Lf.period)} {Mx : Mat (cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ pd.Z).dim X Y},
      RReal (F := cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ pd.Z) Mx →
        ∃ κ : ℂ, κ ≠ 0 ∧ ∀ i j, IsAlgebraic ℚ (κ * Mx i j) :=
    fun h => Palette.recordZ_rReal_scaled scale pd.Z pd.hZalg hPz h
  have h0 : ∀ {X Y : Word (PLetter Lf.period)},
      ∃ κ : ℂ, κ ≠ 0 ∧ ∀ i j, IsAlgebraic ℚ (κ * (0 : Mat (cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ pd.Z).dim X Y) i j) :=
    ⟨1, one_ne_zero, fun i j => by
      rw [Matrix.zero_apply, mul_zero]
      exact isAlgebraic_zero⟩
  cases g with
  | coupon c =>
    by_cases h : RoleParity (cutRole Lf hdiag scale frt hr₀ hrh₀ hW₀ c)
    · rw [cutGenRead_coupon pd c h]
      exact hR (pd.hgRZf c h)
    · have e : (cutGenRead pd (.coupon c)).1 = 0 := by
        unfold cutGenRead
        simp only [h, dite_false]
        rfl
      rw [e]
      exact h0
  | cup x => exact hR ((recordZLetterBends (cutRoles₀ Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (compiledLetterIdx Lf.period).symm (fun x => (compiledLetterIdx Lf.period).symm_apply_apply x) pd.Z).cupF_real x)
  | copy => exact hR (recordZCodeOps (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) pd.Z pd.cCopy pd.cCounit).copy_real
  | counit => exact hR (recordZCodeOps (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) pd.Z pd.cCopy pd.cCounit).counit_real
  | crossKK => exact hR (recordZCodeOps (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) pd.Z pd.cCopy pd.cCounit).crossKK_real
  | crossKY y => exact hR ((recordZCodeOps (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) pd.Z pd.cCopy pd.cCounit).crossKY_real y)
  | reader x => exact hR (pd.h_rq x)
  | loop => exact hR pd.hω
  | zero y => exact h0
  | proj x => exact hR (pd.hRP x)

/-- Every generator at the cut has a nonzero multiple with algebraic entries. -/
theorem cutGen_ray [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    {X Y : Word (PLetter Lf.period)} (g : CutGen pd X Y) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ i j, IsAlgebraic ℚ (κ * (cutGen pd g).1 i j) := by
  obtain ⟨g, rfl, rfl⟩ := g
  exact cutGenRead_ray pd g

/-- The generators of the palette of the assembly between all pairs of words are finitely many. -/
theorem cutGen_finite [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀) :
    Finite (Σ X Y, CutGen pd X Y) := by
  refine Finite.of_injective (fun p : Σ X Y, CutGen pd X Y => p.2.2.1) ?_
  rintro ⟨X, Y, g, hX, hY⟩ ⟨X', Y', g', hX', hY'⟩ h
  change g = g' at h
  subst h hX hY hX' hY'
  rfl

/-- **The generators of the palette of the assembly at the cut, rescaled to algebraic matrices** (Lemma 17.26): finitely
many, spanning every generated space. -/
def cutFiniteGens [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀) : FiniteGens (cutPalB pd) :=
  FiniteGens.ofRays (CutGen pd) (cutGen_finite pd) (fun g => ⟨(cutPalB pd).read g, (cutPalB pd).gen_mem g⟩)
    (fun g => cutGen_ray pd g) (fun _ _ _ hx => hx)

/-! ## The standard cups -/

/-- The word paired with a letter by its cup: the code letter for the code letter, the word of the dual letter for a
compiled letter. -/
def cutDualL [NeZero Lf.period] : PLetter Lf.period → Word (PLetter Lf.period)
  | none => codeLetter
  | some c => .tensor (.letter (cutLt (compiledLetterIdx Lf.period (CompiledLetter.dualL c)))) .empty

/-- The cup word of a compiled letter at the cut. -/
theorem cutCup_word [NeZero Lf.period] (c : CompiledLetter Lf.period) :
    (Word.letter (cutLt (compiledLetterIdx Lf.period (CompiledLetter.dualL (CompiledLetter.dualL c)))) :
      Word (PLetter Lf.period)) = .letter (some c) := by
  simp only [cutLt, someL, Equiv.symm_apply_apply, CompiledLetter.dualL_dualL]

/-- **The cup of a letter of the palette of the assembly**: the cup generator of the dual letter for a compiled letter,
the copy after the adjoint of the counit for the code letter. -/
def cutCupL [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀) :
    ∀ y : PLetter Lf.period, (cutPalB pd).homSpan .empty (.tensor (.letter y) (cutDualL y))
  | none => codeLetterCup (cutOpsB pd)
  | some c => castCup (cutCup_word c)
      ⟨(cutPalB pd).read' (.gen ⟨.cup (CompiledLetter.dualL c), rfl, rfl⟩), (cutPalB pd).read_mem _⟩

/-- The cup of each letter at the cut has an algebraic ray. -/
theorem cutCupL_ray [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀) (y : PLetter Lf.period) :
    ∃ (s : ℂ) (A : Mat (cutPalB pd).dim .empty (.tensor (.letter y) (cutDualL y))), (∀ i j, IsAlgebraic ℚ (A i j)) ∧
      (cutCupL pd y).1 = s • A := by
  cases y with
  | none =>
    have r₁ : ∃ (s : ℂ) (A : Mat (cutPalB pd).dim codeLetter (.tensor codeLetter codeLetter)),
        (∀ i j, IsAlgebraic ℚ (A i j)) ∧ (cutOpsB pd).copy = s • A :=
      ray_of_scaled (cutGen_ray pd ⟨.copy, rfl, rfl⟩)
    have r₂ : ∃ (s : ℂ) (A : Mat (cutPalB pd).dim codeLetter .empty),
        (∀ i j, IsAlgebraic ℚ (A i j)) ∧ (cutOpsB pd).counit = s • A :=
      ray_of_scaled (cutGen_ray pd ⟨.counit, rfl, rfl⟩)
    obtain ⟨s₁, A₁, hA₁, e₁⟩ := r₁
    obtain ⟨s₂, A₂, hA₂, e₂⟩ := r₂
    refine ⟨s₁ * star s₂, A₁ * A₂ᴴ, isAlgebraic_of_algPolyMat ((algPolyMat_const _ hA₁).mul
      (algPolyMat_const _ hA₂).conjTranspose), ?_⟩
    change (cutOpsB pd).copy * ((cutOpsB pd).counit)ᴴ = _
    rw [e₁, e₂, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rfl
  | some c =>
    exact castCup_ray (cutCup_word c) (ray_of_scaled (cutGen_ray pd ⟨.cup (CompiledLetter.dualL c), rfl, rfl⟩))

/-- **Standard cups on every word of the palette of the assembly** in the fibre of the inputs at the cut: the letter
cups are standard by the inputs, the cup of the code letter at the literal opened points, and every cup is a multiple
of an algebraic matrix. -/
def cutStdCups [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T) :
    StdCups I.Rg :=
  StdCups.ofLetters I.Rg cutDualL (cutCupL I.toCutPalData)
    (fun y => match y with
      | none => codeLetterCup_standard I.C (cutOpsB I.toCutPalData) I.hO
      | some c => castCup_standard (cutCup_word c) (I.hcupStd (CompiledLetter.dualL c)))
    (cutCupL_ray I.toCutPalData)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

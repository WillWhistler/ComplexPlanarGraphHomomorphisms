module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordInputs
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutReadProj
public import SymPlGH.Evaluation.Ordinary.Record.StateRecordGens
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZReadLine

/-!
# The coupon maps at the cut are supported on the read projections of their words

See Lemma 17.27.

An expansion between the physical charts, compressed into the state palette, is absorbed by the read projections of
its words (`compressExpand_wordProj`), also when read along equalities of words (`compress_cast_wordProj`). A presented
role of correct parity is a multiple of the expansion of its palette generator (`presRole_expand`), so its map of the
state palette is supported on the read projections of its words (`physStateGen_wordProj`). On a compiled letter the
read projection at refined tags is the read projection in state coordinates (`cutReadProj_eq_stateLetterProj`: the
record chart is the identity reindexing and the split of an odd strand followed by its adjoint is the read projection
of the odd strand), and so on a word (`wordMapOf_cutReadProj`). Hence the coupon maps at refined tags are sandwiched by
the read projections of their words (`cutReadProj_gRZf`, the field `hgRP` of the maps read at the cut), and in every
regular fibre of the palette of the assembly the fibres of the read projections are idempotent
(`cutReadProj_fibre_idem`, the field `hRPidem`). The controlled projectors of the compiled letters are the grade reader
on `A`, the total grade readers on the typed `X` and its dual and the vacuum readers on the lines (`cutRQc`), all
ray-realized (`cutRQc_real`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PaletteData PLetter letterWordL rL roleWord wordPaletteIdx expandGen
  lineExtAlph PalGen RoleParity statePalette stateChartL chartS stateWordProj)
open Matrix
open scoped Matrix Kronecker

section Reindex

variable {α β γ δ : Type} [Fintype β] [Fintype δ] [DecidableEq β] [DecidableEq δ]

/-- A map absorbing a projection on its source still does so after reindexing along equivalences. -/
theorem submatrix_absorb_right (M : Matrix α β ℂ) (N : Matrix β β ℂ) (e₁ : γ ≃ α) (e₂ : δ ≃ β) (h : M * N = M) :
    M.submatrix e₁ e₂ * N.submatrix e₂ e₂ = M.submatrix e₁ e₂ := by
  rw [← Matrix.submatrix_mul _ _ _ _ _ e₂.bijective, h]

/-- A map absorbing a projection on its target still does so after reindexing along equivalences. -/
theorem submatrix_absorb_left [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ] (N : Matrix α α ℂ)
    (M : Matrix α β ℂ) (e₁ : γ ≃ α) (e₂ : δ ≃ β) (h : N * M = M) :
    N.submatrix e₁ e₁ * M.submatrix e₁ e₂ = M.submatrix e₁ e₂ := by
  rw [← Matrix.submatrix_mul _ _ _ _ _ e₁.bijective, h]

end Reindex

section Sandwich

variable {q' : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q') (Fin q') K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P' : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- **The compression into the state palette of an expansion between the physical charts.** -/
abbrev compressExpand {X Y : Word (PLetter L.period)}
    (H : Matrix (Index (Palette.palette P' words).dim Y) (Index (Palette.palette P' words).dim X) ℂ) :
    Mat (statePalette P' words).dim X Y :=
  (stateChartL P' words Y)ᴴ * (chartS P' words Y * H * (chartS P' words X)ᴴ) * stateChartL P' words X

/-- **An expansion between the physical charts, compressed into the state palette, is supported on the read
projections of its words.** -/
theorem compressExpand_wordProj {X Y : Word (PLetter L.period)}
    (H : Matrix (Index (Palette.palette P' words).dim Y) (Index (Palette.palette P' words).dim X) ℂ) :
    compressExpand P' words H * stateWordProj P' words X = compressExpand P' words H ∧
      stateWordProj P' words Y * compressExpand P' words H = compressExpand P' words H :=
  ⟨Palette.sandwich_absorb_right _ _ H _ _ (Palette.stateChartL_range_chartS P' words X)
      (Palette.chartS_isometry P' words X),
    Palette.sandwich_absorb_left _ _ H _ _ (Palette.stateChartL_range_chartS P' words Y)
      (Palette.chartS_isometry P' words Y)⟩

/-- **A map whose realized matrix is an expansion read along equalities of words** is supported on the read
projections of its words. -/
theorem compress_cast_wordProj {X Y X' Y' : Word (PLetter L.period)} (hX : X = X') (hY : Y = Y')
    (H : Matrix (Index (Palette.palette P' words).dim Y') (Index (Palette.palette P' words).dim X') ℂ)
    (G : Mat (statePalette P' words).dim X Y)
    (hG : G = (stateChartL P' words Y)ᴴ * (chartS P' words Y' * H * (chartS P' words X')ᴴ).submatrix
        (Equiv.cast (congrArg (Index (lineExtAlph P' words).dim) (congrArg (rL P' words) hY)))
        (Equiv.cast (congrArg (Index (lineExtAlph P' words).dim) (congrArg (rL P' words) hX))) *
      stateChartL P' words X) :
    G * stateWordProj P' words X = G ∧ stateWordProj P' words Y * G = G := by
  subst hX hY hG
  exact compressExpand_wordProj P' words H

end Sandwich

section Letters

open SymPlGH.Evaluation.Ordinary.Palette (ZChart recordZPalette recordPaletteX zChartL zIdxS cutReadProj
  recordZReadProjX stateLetterProj splitDiag)
open Ribbon (cutLt)

variable {q' : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q') (Fin q') K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P' : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- **The read projection of a compiled letter at refined tags is its read projection in state coordinates**: on a
compiled letter the record chart is the identity reindexing (`zChartL_compress_compiled`), and the split of an odd
strand followed by its adjoint is the read projection of the odd strand (`splitDiag_gram`). -/
theorem cutReadProj_eq_stateLetterProj (Z : ZChart P' words) :
    ∀ c : CompiledLetter L.period, cutReadProj Z c = stateLetterProj P' words (some c)
  | .odd o => by
    let A : Mat (statePalette P' words).dim (Palette.zRealize (.letter (some (CompiledLetter.odd o))))
        (Palette.zRealize (.letter (some (CompiledLetter.odd o)))) :=
      (recordPaletteX P' words Z.proj).read' (.comp (splitDiag L words o) (.adjoint (splitDiag L words o)))
    have hA : A = stateLetterProj P' words (some (CompiledLetter.odd o)) := Palette.splitDiag_gram P' words Z.proj o
    change (zChartL Z (.letter (some (CompiledLetter.odd o))))ᴴ * A * zChartL Z (.letter (some (CompiledLetter.odd o)))
      = _
    have hc : Palette.codeFree (Word.letter (some (CompiledLetter.odd o) : PLetter L.period)) := Option.some_ne_none _
    rw [Palette.zChartL_compress_compiled Z hc hc, hA]
    rfl
  | .even => (Palette.stateLetterProj_even P' words).symm
  | .line r b => (Palette.stateLetterProj_line P' words r b).symm

/-- **The read projections of the letters of a word at refined tags are the read projection of the word in state
coordinates**, reindexed by the identity reindexing of code-free words. -/
theorem wordMapOf_cutReadProj (Z : ZChart P' words) :
    ∀ u : List (Fin (Fintype.card (CompiledLetter L.period))),
      wordMapOf cutLt (fun x => cutReadProj Z ((compiledLetterIdx L.period).symm x)) u =
        (stateWordProj P' words (ofList cutLt u)).submatrix
          (zIdxS Z (ofList cutLt u) (Palette.codeFree_ofList (compiledLetterIdx L.period).symm u))
          (zIdxS Z (ofList cutLt u) (Palette.codeFree_ofList (compiledLetterIdx L.period).symm u))
  | [] => by
    ext i j
    simp [wordMapOf, Palette.stateWordProj_empty, zIdxS]
  | x :: w => by
    ext ⟨a, b⟩ ⟨a', b'⟩
    have ih := congrFun (congrFun (wordMapOf_cutReadProj Z w) b) b'
    have hl := congrFun (congrFun (cutReadProj_eq_stateLetterProj P' words Z ((compiledLetterIdx L.period).symm x))
      a) a'
    have hw := Palette.codeFree_ofList (compiledLetterIdx L.period).symm w
    calc wordMapOf cutLt (fun x => cutReadProj Z ((compiledLetterIdx L.period).symm x)) (x :: w) (a, b) (a', b')
        = cutReadProj Z ((compiledLetterIdx L.period).symm x) a a' *
            wordMapOf cutLt (fun x => cutReadProj Z ((compiledLetterIdx L.period).symm x)) w b b' := rfl
      _ = stateLetterProj P' words (some ((compiledLetterIdx L.period).symm x)) a a' *
            stateWordProj P' words (ofList cutLt w) (zIdxS Z (ofList cutLt w) hw b)
              (zIdxS Z (ofList cutLt w) hw b') := by rw [hl, ih]; rfl
      _ = _ := by
        change _ = stateWordProj P' words (.tensor (.letter (cutLt x)) (ofList cutLt w))
          (a, zIdxS Z (ofList cutLt w) hw b) (a', zIdxS Z (ofList cutLt w) hw b')
        rw [Palette.stateWordProj_tensor]
        rfl

/-- **The controlled projector of a compiled letter at refined tags** (Lemma 17.27): the grade reader of the strand on
`A`, the total grade reader of an odd strand on `X` and on its dual, the vacuum reader on a line, with their
normalizations. -/
def cutRQc (Z : ZChart P' words) (cA cX cV : ℂ) :
    ∀ c : CompiledLetter L.period,
      Mat (recordZPalette P' words Z).dim (.letter (some c)) (.tensor (.letter none) (.letter (some c)))
  | .even => Palette.recordZReadA P' words Z cA
  | .odd o => Palette.recordZReadX P' words Z o cX
  | .line r b => Palette.recordZReadVac P' words Z (.line r b) cV

/-- The controlled projectors are ray-realized in the record palette. -/
theorem cutRQc_real (Z : ZChart P' words) (cA cX cV : ℂ) :
    ∀ c : CompiledLetter L.period, RReal (F := recordZPalette P' words Z) (cutRQc P' words Z cA cX cV c)
  | .even => Palette.recordZReadA_real P' words Z cA
  | .odd o => Palette.recordZReadX_real P' words Z o cX
  | .line r b => Palette.recordZReadVac_real P' words Z (.line r b) cV

end Letters

section Roles

variable {q : ℕ} {P : Presentation q}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

/-- **The map of the state palette of a presented role of correct parity is supported on the read projections of its
words** (Lemma 17.27): it is a multiple of the compressed expansion of its palette generator (`presRole_expand`). -/
theorem physStateGen_wordProj (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hk : RoleParity k) :
    (stateGenMat (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (physσ Lf) (presDim Lf.period (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀))
        (physLetterIdx Lf hdiag scale frt hr₀ hrh₀ hW₀) (k.input.map (compiledLetterIdx Lf.period))
        ((k.output (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).map (compiledLetterIdx Lf.period))
        (physPres Lf hdiag scale frt hr₀ hrh₀ hW₀ k)).1 *
        stateWordProj (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (ofList (physσ Lf) (k.input.map (compiledLetterIdx Lf.period))) =
      (stateGenMat (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (physσ Lf) (presDim Lf.period (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀))
        (physLetterIdx Lf hdiag scale frt hr₀ hrh₀ hW₀) (k.input.map (compiledLetterIdx Lf.period))
        ((k.output (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).map (compiledLetterIdx Lf.period))
        (physPres Lf hdiag scale frt hr₀ hrh₀ hW₀ k)).1 ∧
    stateWordProj (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (ofList (physσ Lf) ((k.output (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).map (compiledLetterIdx Lf.period))) *
      (stateGenMat (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (physσ Lf) (presDim Lf.period (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀))
        (physLetterIdx Lf hdiag scale frt hr₀ hrh₀ hW₀) (k.input.map (compiledLetterIdx Lf.period))
        ((k.output (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).map (compiledLetterIdx Lf.period))
        (physPres Lf hdiag scale frt hr₀ hrh₀ hW₀ k)).1 =
      (stateGenMat (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (physσ Lf) (presDim Lf.period (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀))
        (physLetterIdx Lf hdiag scale frt hr₀ hrh₀ hW₀) (k.input.map (compiledLetterIdx Lf.period))
        ((k.output (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).map (compiledLetterIdx Lf.period))
        (physPres Lf hdiag scale frt hr₀ hrh₀ hW₀ k)).1 := by
  obtain ⟨s, h⟩ := Palette.presRole_expand (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) P.field k hk
  refine compress_cast_wordProj _ _ (ofList_physσ_map Lf k.input)
    (ofList_physσ_map Lf (k.output (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
    (s • (Palette.palette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).read (PalGen.role k hk)) _ ?_
  unfold stateGenMat
  rw [dite_eq_left (physPres_real_mem Lf hdiag scale frt hr₀ hrh₀ hW₀ k hk)]
  change _ * _ * _ = _
  congr 2
  rw [Matrix.mul_smul, Matrix.smul_mul]
  change _ = (s • expandGen (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) (PalGen.role k hk)).submatrix _ _
  rw [← h]
  ext y x
  simp only [Matrix.submatrix_apply]
  rw [stateRealIdx_physLetterIdx, stateRealIdx_physLetterIdx]
  exact congrArg₂ (fun a b => physPres Lf hdiag scale frt hr₀ hrh₀ hW₀ k a b)
    (wordTransport_symm Lf hdiag scale frt hr₀ hrh₀ hW₀ (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) _ y).symm
    (wordTransport_symm Lf hdiag scale frt hr₀ hrh₀ hW₀ (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) _ x).symm

end Roles

namespace Ribbon

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

/-- **The coupon maps at refined tags are supported on the read projections of their words** (Lemma 17.27: for a
role `h : S → T` the matrix `i_T h i_S^*` between the whole words is used, supported on `p_S, p_T`): the field `hgRP`
of the maps read at the cut, for the read projections `cutReadProj`. -/
theorem cutReadProj_gRZf
    (Z : Palette.ZChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (c : Fin (cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).coupons)
    (hc : RoleParity (cutRole Lf hdiag scale frt hr₀ hrh₀ hW₀ c)) :
    gRZf Lf hdiag scale frt hr₀ hrh₀ hW₀ Z c *
        wordMapOf cutLt (fun x => Palette.cutReadProj Z ((compiledLetterIdx Lf.period).symm x))
          ((cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).input c) =
      gRZf Lf hdiag scale frt hr₀ hrh₀ hW₀ Z c ∧
    wordMapOf cutLt (fun x => Palette.cutReadProj Z ((compiledLetterIdx Lf.period).symm x))
        ((cutSig₀ Lf hdiag scale frt hr₀ hrh₀ hW₀).output c) * gRZf Lf hdiag scale frt hr₀ hrh₀ hW₀ Z c =
      gRZf Lf hdiag scale frt hr₀ hrh₀ hW₀ Z c := by
  obtain ⟨h1, h2⟩ :=
    physStateGen_wordProj Lf hdiag scale frt hr₀ hrh₀ hW₀ (cutRole Lf hdiag scale frt hr₀ hrh₀ hW₀ c) hc
  rw [wordMapOf_cutReadProj, wordMapOf_cutReadProj]
  unfold gRZf
  refine ⟨?_, ?_⟩
  · exact submatrix_absorb_right _ _ _ _ h1
  · exact submatrix_absorb_left _ _ _ _ h2

/-- **The fibres of the read projections are idempotent** (the field `hRPidem`), in every regular fibre of the palette
of the assembly, when the read projections are `cutReadProj`. -/
theorem cutReadProj_fibre_idem [NeZero Lf.period] (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (Rg : RegularFibre (cutPalB pd) J₀)
    (x : Fin (Fintype.card (CompiledLetter Lf.period))) (b c : J₀) :
    Rg.map ⟨pd.RP x, pd.RP_memB x⟩ b c * Rg.map ⟨pd.RP x, pd.RP_memB x⟩ b c = Rg.map ⟨pd.RP x, pd.RP_memB x⟩ b c := by
  rw [← Rg.map_comp]
  congr 2
  change pd.RP x * pd.RP x = pd.RP x
  rw [hRP]
  exact Palette.cutReadProj_idem pd.Z _

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

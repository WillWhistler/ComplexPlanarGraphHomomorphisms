module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintFixed
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxPubData

/-!
# Corresponding starts of the readers inside the holes (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

A letter of the second filling is a corresponding start of a letter of the first filling when every variable read at
the first letter has its private copy read at the second (`readerStartCorr`). Every corresponding start of a reader
inside a hole is then a reader of the private copy (`hhole_readerStartCorr`, the hypothesis `hhole` of
`hpub_of_public`), and every letter of the second filling is a corresponding start of a letter of the first filling
reading no variable (`readerStartCorr_of_not_reader`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Start

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}

/-- **The corresponding starts of the readers**: every variable read at the first letter has its private copy read at
the second. -/
def readerStartCorr (K : SiteCtx R₀.signature) (srcs : List (Option ℕ)) (u u' : ℕ × ℕ) : Prop :=
  ∀ v, (u, v) ∈ varLetters K.fillL 0 0 → (u', Record.privVarOf srcs v) ∈ varLetters K.fillR 0 0

/-- **Every corresponding start of a reader inside a hole is a reader of the private copy** (the hypothesis `hhole`
of `hpub_of_public`). -/
theorem hhole_readerStartCorr (K : SiteCtx R₀.signature) (srcs : List (Option ℕ)) (ρ : H) :
    ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters K.fillL 0 0 →
      ∀ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
      CtxHole T X ws K 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE' → oE ≤ x₀.1 → x₀.1 < oE + leafCount e →
      ∀ u', readerStartCorr K srcs x₀ u' → (u', Record.privVarOf srcs v) ∈ varLetters K.fillR 0 0 :=
  fun _ v hv _ _ _ _ _ _ _ _ _ _ u' hu' => hu' v hv

/-- **Every letter of the second filling is a corresponding start of a letter reading no variable.** -/
theorem readerStartCorr_of_not_reader (K : SiteCtx R₀.signature) (srcs : List (Option ℕ)) {u : ℕ × ℕ}
    (hu : ∀ v, (u, v) ∉ varLetters K.fillL 0 0) (u' : ℕ × ℕ) : readerStartCorr K srcs u u' :=
  fun v hv => absurd hv (hu v)

end Start

end SymPlGH.Paper.Section14Record

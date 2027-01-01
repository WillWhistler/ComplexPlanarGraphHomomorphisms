module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedSlotRealizeAt
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaderCarried
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.FrobFusedRoot
public import SymPlGH.Evaluation.Odd.Record.WordCSingle
public import SymPlGH.Evaluation.Odd.Record.Fused.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The right cut traces of the readers of the fused letters (Lemma 15.17)

Lemmas 13.23 and 15.17 (the right-free
coordinates `F(Y) = Y ⊗ K` given by the passage of `K`).

On the fused datum `I` of charged data with readers `E` of the fused pairs, the right cut trace of a reader of a
fused letter by a central `k` with `L_k = ∑ c_α E_α` is `tr ((c Θ_i c^*) (∑ c_α 1 ⊗ E_α))` on the pair word
(`ResolvedChargedData.trace_rcut_pairPass`). For the action `J` of the comparison codes at the places of the frame,
with the carried form of its readers (`OpenedCompReaders.PairCarried`), this is
`tr ((∑_h' E'_h' ⊗ L(h_(i,h'))) (∑ c_α 1 ⊗ E_α))` (`OpenedCompReaders.trace_rcut_jpoints`):

* `letterRefPassC_fused`: the passage of the fused datum through a fused letter read in `ℂ` is the passage of the frame
  through its pair word, on the coordinates of the fused letter;
* `letterRefPassInvC_fused`: its inverse is the adjoint;
* `trace_rcut_pairPass`: the right cut trace as `tr ((c Θ_i c^*) (∑ c_α 1 ⊗ E_α))` on the pair word.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes
open ComplexRecordData (carriedFibre)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

section Generic

/-- The tensor with the identity of a factor read on new coordinates of that factor. -/
theorem sum_one_kronecker_submatrix {ι Y Y' G : Type} [Fintype ι] [Fintype Y] [DecidableEq Y] [Fintype Y']
    [DecidableEq Y'] [Fintype G] (e : Y' ≃ Y) (c : ι → ℂ) (M : ι → Matrix G G ℂ) :
    (∑ α, c α • ((1 : Matrix Y Y ℂ) ⊗ₖ M α)).submatrix (e.prodCongr (Equiv.refl G)) (e.prodCongr (Equiv.refl G)) =
      ∑ α, c α • ((1 : Matrix Y' Y' ℂ) ⊗ₖ M α) := by
  ext p q
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, e.injective.eq_iff]

/-- The passage of a datum through a letter read in `ℂ`, at the coordinates of the one-letter word. -/
theorem RecordDatum.letterRefPassC_apply {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
    (a : Fin R.letters) (y' : Fin (R.letterDim a)) (u' : Unit) (r r' : R.Reg) (y : Fin (R.letterDim a)) (u : Unit) :
    RecordDatum.letterRefPassC laws a ((y', u'), r) (r', (y, u)) =
      L.complexEmbedding (R.passage a (y', r) (r', y)) := by
  show L.complexEmbedding ((wordPassage (R.refPassage laws) [a]).c ((y', u'), r) (r', (y, u))) = _
  rw [wordPassage_c, wordC_single]
  rfl

end Generic

namespace ResolvedChargedData

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => q)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders)

open scoped Notation.I

/-- The coordinates `Y ⊗ R` of the opened fused letter as those of the opened pair word. -/
abbrev fusedFreeCoord (a : Fin 2) :
    WordIdx (I).datum.letterDim [a] × (I).datum.Reg ≃ WordIdx X.base.letterDim (X.pairOf a) × Fin X.base.rdim :=
  ((Equiv.prodPUnit _).trans (ResolvedChargedData.ExtendedReaders.cd (X := X) a)).prodCongr (Equiv.refl _)

/-- **The passage of the fused datum through a fused letter read in `ℂ` is that of the frame through its pair word.** -/
theorem letterRefPassC_fused (a : Fin 2) :
    RecordDatum.letterRefPassC (I).laws a =
      (X.pairPassB a).submatrix (X.fusedFreeCoord E a)
        (X.fusedPairCoord E a) := by
  ext ⟨⟨y', u'⟩, r⟩ ⟨r', ⟨y, u⟩⟩
  exact (RecordDatum.letterRefPassC_apply (I).laws a y' u' r r' y u).trans
    (ResolvedChargedData.fused_passage_embSys X E.srt E.rs E.readerL a y' r r' y)

/-- **The inverse passage of a fused letter read in `ℂ` is the adjoint of its passage.** -/
theorem letterRefPassInvC_fused (a : Fin 2) :
    RecordDatum.letterRefPassInvC (I).laws a = (RecordDatum.letterRefPassC (I).laws a)ᴴ := by
  ext p q
  show (I).L.complexEmbedding ((wordPassage ((I).datum.refPassage (I).laws) [a]).cinv p q) =
    star ((I).L.complexEmbedding ((wordPassage ((I).datum.refPassage (I).laws) [a]).c q p))
  rw [RecordDatum.wordPassage_cinv_eq_adj (I).laws [a]]
  simp only [RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply]
  exact (I).laws.conj_embedding _

/-- **The right cut trace of a reader of a fused letter in the coordinates of the pair word**
(Lemmas 15.17 and 13.23): when `L_k = ∑ c_α E_α` in `ℂ`,
`tr (rcut k Θ_i) = tr ((c Θ_i c^*) (∑ c_α 1 ⊗ E_α))`, `c` the passage
of the frame through the pair word and `Θ_i = ∑_λ R(img i λ) ⊗ act λ` the opened reader of the action; for the
action of `J` the carried form of `c Θ_i c^*` is `OpenedCompReaders.PairCarried`. -/
theorem trace_rcut_pairPass (a : Fin 2) (i : Fin ((I).datum.readerCount a)) {k : (I).datum.Reg → (I).L.K}
    (c : Fin X.refUnits.blocks → ℂ) (hk : (I).datum.leftMulC k = ∑ α, c α • X.blockE α) :
    (I).L.complexEmbedding (atUnit ((I).datum.regAlgebra (I).laws) (RecordDatum.rcut (I).laws k
        (RecordDatum.oreader (I).laws a i))).trace =
      ((X.pairPassB a * X.legPairReader E.srt E.rs E.img E.act a i *
          (X.pairPassB a)ᴴ) *
        ∑ α, c α • ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ)
          ⊗ₖ X.blockE α)).trace := by
  refine (RecordDatum.trace_rcut_oreader_blocks (I).laws X.blockE c hk a i).trans ?_
  set τ := X.fusedFreeCoord E a
  set Θ := X.legPairReader E.srt E.rs E.img E.act a i
  set A' : Matrix (WordIdx (I).datum.letterDim [a] × (I).datum.Reg) (WordIdx (I).datum.letterDim [a] × (I).datum.Reg)
      ℂ := ∑ α, c α • ((1 : Matrix (WordIdx (I).datum.letterDim [a]) (WordIdx (I).datum.letterDim [a]) ℂ) ⊗ₖ
        X.blockE α)
  set A : Matrix (WordIdx X.base.letterDim (X.pairOf a) × Fin X.base.rdim)
      (WordIdx X.base.letterDim (X.pairOf a) × Fin X.base.rdim) ℂ :=
    ∑ α, c α • ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ) ⊗ₖ
      X.blockE α)
  have hl : A' = A.submatrix τ τ :=
    (sum_one_kronecker_submatrix ((Equiv.prodPUnit _).trans (ResolvedChargedData.ExtendedReaders.cd (X := X) a))
      c X.blockE).symm
  have hc : RecordDatum.letterRefPassC (I).laws a * (I).datum.realReader a i *
      RecordDatum.letterRefPassInvC (I).laws a =
      (X.pairPassB a * Θ * (X.pairPassB a)ᴴ).submatrix τ τ := by
    rw [letterRefPassInvC_fused, letterRefPassC_fused, X.realReader_fused E a i, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  change (RecordDatum.letterRefPassC (I).laws a * (I).datum.realReader a i * RecordDatum.letterRefPassInvC (I).laws a *
    A').trace = (X.pairPassB a * Θ * (X.pairPassB a)ᴴ * A).trace
  rw [hc, hl, Matrix.submatrix_mul_equiv, trace_submatrix_equiv']

end ResolvedChargedData

namespace OpenedCompReaders

variable {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'} (J : OpenedCompReaders Dt L R')
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X ((openedNewCodes Dt L).letterSort a))) →
    Matrix (Fin k' × Fin q) (Fin k' × Fin q) ℂ}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort lrd)
  (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
    X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range)
  (hright : X.ActionReadersRight (ResolvedChargedData.srtJ (L := L)) (Λ := ResolvedChargedData.ΛJ (L := L)) X.imgJ
      (X.actJ J))

set_option hygiene false in
local notation "IJ" => X.fusedInputsSys (X.extendedReadersOfOpened J hmem hright).srt
  (X.extendedReadersOfOpened J hmem hright).rs (X.extendedReadersOfOpened J hmem hright).readerL
    (X.extendedReadersOfOpened J hmem hright).readerLaws

/-- **The right cut trace of a reader of a fused letter in the coordinates of `J`**
(Lemmas 15.17 and 13.23): when `L_k = ∑ c_α E_α` in `ℂ`,
`tr (rcut k Θ_i) = tr ((∑_h' E'_h' ⊗ L(h_(i,h'))) (∑ c_α 1 ⊗ E_α))`, with
the carried fibres `E'_h'` of the adjoint slices of the action of `J` through the passage of `J` through the carrier
of the pair, when the readers of `J` have the carried form (`PairCarried`). -/
theorem trace_rcut_jpoints (hJ : J.PairCarried) (a : Fin 2) (i : Fin ((IJ).datum.readerCount a))
    {z : (IJ).datum.Reg → (IJ).L.K} (c : Fin X.refUnits.blocks → ℂ)
    (hz : (IJ).datum.leftMulC z = ∑ α, c α • X.blockE α) :
    (IJ).L.complexEmbedding (atUnit ((IJ).datum.regAlgebra (IJ).laws) (RecordDatum.rcut (IJ).laws z
        (RecordDatum.oreader (IJ).laws a i))).trace =
      ((show Matrix (WordIdx X.base.letterDim (X.pairOf a) × Fin X.base.rdim)
          (WordIdx X.base.letterDim (X.pairOf a) × Fin X.base.rdim) ℂ from
          ∑ h', carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' a).pass
            ((ResolvedChargedData.srtJ (L := L)) a)) (X.actJ J a) h' ⊗ₖ
            leftMulM R'.toSlotFrame.mul (R'.copyImage ((ResolvedChargedData.srtJ (L := L)) a) i h')) *
        ∑ α, c α • ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ)
          ⊗ₖ X.blockE α)).trace := by
  rw [X.trace_rcut_pairPass (X.extendedReadersOfOpened J hmem hright) a i c hz]
  exact congrArg (fun M => (M * ∑ α, c α • ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf a))
    (WordIdx X.base.letterDim (X.pairOf a)) ℂ) ⊗ₖ X.blockE α)).trace) (hJ X a i)

end OpenedCompReaders

end SymPlGH.Evaluation.Odd.Record

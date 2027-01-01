module

public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedCapCompile

/-!
# The compilation capped by the genuine dualities at the fused datum with any reader system

See Section 15.

The compilation of the charged datum with its legs expanded, its pairs fused and its letter caps replaced by the
nested caps of the fused words (`ResolvedChargedData.fusedCapCompilationSys`) at the fused datum with any reader system
on the fused pairs (`ResolvedChargedData.fusedSys`): the expansion and the fusion do not involve the readers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Record.Bend
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Record.Legs

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P}

namespace ResolvedChargedData

variable {D : FramedProductData P Rp} {period : ℕ} [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ]
  {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd)
  (srt : Fin 2 → X.base.sorts)
  (rs : (k : Fin 2) → ReaderSystem X.base.slots (srt k))
  (reader : ∀ k, Fin (rs k).n →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K)

open ChargedInputData (shoreIdx shoreIdx_eq_one)

/-- **A letter and its dual expand to the same word of fused pairs**, its reversed dual (Lemma 15.17: the pairs
`V^v V` are self-dual and `l(s, −d)` has as many pairs as `l(s, d)`). -/
theorem fusedLegMap_word_dualSys (a : Fin (Charged.dLetters period)) :
    (X.fusedLegMapSys srt rs reader).word ((X.base.bendDatum X.base_dual_dual).dual a) =
      ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).revDual
        ((X.fusedLegMapSys srt rs reader).word a) := by
  have hd : Charged.dletterEquiv period (X.base.dual a) =
      ((Charged.dletterEquiv period a).1, -(Charged.dletterEquiv period a).2) := by
    show Charged.dletterEquiv period (Charged.ddual period a) = _
    unfold Charged.ddual
    rw [Charged.dletterEquiv_dletter]
  show List.replicate (ExpansionTable.legCount (Charged.dletterEquiv period (X.base.dual a)).2)
      (shoreIdx (Charged.dletterEquiv period (X.base.dual a)).1) =
    ((List.replicate (ExpansionTable.legCount (Charged.dletterEquiv period a).2)
      (shoreIdx (Charged.dletterEquiv period a).1)).map id).reverse
  rw [hd, ExpansionTable.legCount_neg, List.map_id, List.reverse_replicate]

/-- **The expansion by degrees followed by the fusion of the pairs has genuine duals** (Lemma 15.17): from the genuine
duals of the expansion by degrees (`legExpansion_genuineDual`). -/
theorem fusedLegMap_genuineDualSys :
    LegsX.GenuineDual (X.fusedLegMapSys srt rs reader) (X.fusedLegMap_word_dualSys srt rs reader) :=
  (X.pairGroupingSys srt rs reader).genuineDual_legMapTo (X.bendExpansion_isometric X.legExpansion_isometric)
    (X.pairGrouping_word_ne_nilSys srt rs reader) X.legExpansion_word_dual (fun a x' x => by
      refine Eq.trans ?_ (X.legExpansion_genuineDual a x' x)
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (RecordDatum.capMat_bendDatum X.base_dual_dual _ u v) rfl) rfl)
    (X.fusedLegMap_word_dualSys srt rs reader)

variable {ι : D.presentation.field.K →ₐ[ℚ] X.L.K} {root : X.L.K}

/-- **Compile on the charged datum, expand the legs, fuse the pairs, cap by the genuine dualities**
(for Lemma 15.23): every letter cap of the compilation is replaced by the nested caps of the fused word of its
letter. -/
def fusedCapCompilationSys
    (C : ReadRecordCompilationProgram (period := period) ι (X.base.bendDatum X.base_dual_dual) root)
    (hC : ∀ x, ∃ (w : List (Fin (X.base.bendDatum X.base_dual_dual).letters))
      (t : Expr (X.base.bendDatum X.base_dual_dual).signature [] w)
      (c : Expr (X.base.bendDatum X.base_dual_dual).signature w []),
      C.expr x = Expr.comp (readAll t) c ∧
        (X.base.bendDatum X.base_dual_dual).CapsUse (X.base.bendDatum X.base_dual_dual).IsLetterCap c) :
    ReadRecordCompilationProgram (period := period) ι
      ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)) root :=
  C.capReplaceLetterCaps (X.fusedLegMapSys srt rs reader) (X.fusedLegMap_word_dualSys srt rs reader)
    (X.fusedLegMap_genuineDualSys srt rs reader) (X.fusedWordTableSys srt rs reader)
    (X.fusedWordTable_specSys srt rs reader) hC

/-- **The expressions of the fused compilation capped by the genuine dualities** (for Lemma 15.23): an expanded read
tree state followed by a cap system of letter caps of the fused datum with rotations. -/
theorem fusedCapCompilation_exprSys
    (C : ReadRecordCompilationProgram (period := period) ι (X.base.bendDatum X.base_dual_dual) root)
    (hC : ∀ x, ∃ (w : List (Fin (X.base.bendDatum X.base_dual_dual).letters))
      (t : Expr (X.base.bendDatum X.base_dual_dual).signature [] w)
      (c : Expr (X.base.bendDatum X.base_dual_dual).signature w []),
      C.expr x = Expr.comp (readAll t) c ∧
        (X.base.bendDatum X.base_dual_dual).CapsUse (X.base.bendDatum X.base_dual_dual).IsLetterCap c)
    (x : OddContext D period ι) :
    ∃ (w : List (Fin (X.base.bendDatum X.base_dual_dual).letters))
      (t : Expr (X.base.bendDatum X.base_dual_dual).signature [] w)
      (c : Expr ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).signature
        (LegsX.flatWord (X.fusedLegMapSys srt rs reader).word w) []),
      (X.fusedCapCompilationSys srt rs reader C hC).expr x =
          Expr.comp (readAll (LegsX.expandT (X.fusedLegMapSys srt rs reader).sig t)) c ∧
        ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).CapsUse
          ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).IsLetterCap c :=
  C.capReplaceLetterCaps_expr _ _ _ _ _ hC x

/-- **The caps of the fused compilation capped by the genuine dualities are natural** (for Lemma 15.23). -/
theorem fusedCapCompilation_naturalSys
    (C : ReadRecordCompilationProgram (period := period) ι (X.base.bendDatum X.base_dual_dual) root)
    (hC : ∀ x, ∃ (w : List (Fin (X.base.bendDatum X.base_dual_dual).letters))
      (t : Expr (X.base.bendDatum X.base_dual_dual).signature [] w)
      (c : Expr (X.base.bendDatum X.base_dual_dual).signature w []),
      C.expr x = Expr.comp (readAll t) c ∧
        (X.base.bendDatum X.base_dual_dual).CapsUse (X.base.bendDatum X.base_dual_dual).IsLetterCap c)
    (laws' : ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).Laws)
    (x : OddContext D period ι) :
    ∃ (w : List (Fin ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).letters))
      (t : Expr ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).signature [] w)
      (c : Expr ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).signature w []),
      (X.fusedCapCompilationSys srt rs reader C hC).expr x = Expr.comp (readAll t) c ∧
        ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).CapsUse
          (((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)).NaturalCoupon laws') c :=
  C.capReplaceLetterCaps_natural _ _ _ _ _ hC laws' x

/-- **The fused table compilation capped by the genuine dualities** (for Lemma 15.23): the table compilation
along a plane tree program, its legs expanded by degrees, its pairs fused, its letter caps replaced by the nested caps
of the fused words. -/
def fusedTableCompilationSys
    (C : Geometry.PlaneTreeProgram (oddContextBits D period X.ι) (oddGraph (D := D) (period := period))) :
    ReadRecordCompilationProgram (period := period) X.ι
      ((X.fusedSys srt rs reader).bendDatum (X.fused_dual_dualSys srt rs reader)) X.root :=
  X.fusedCapCompilationSys srt rs reader (X.tableCompilation C) (X.tableCompilation_letterCaps C)

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Evaluation.Odd.Record.MergedRootPieces
public import SymPlGH.Evaluation.Odd.Record.HullTreeForm
public import SymPlGH.Evaluation.Odd.Record.HullCapForm
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellRule
public import SymPlGH.Evaluation.Odd.Record.BendingDensityRead
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowGlue

/-!
# The reader terms and their densities realized by members of the full frame (Section 15)

Lemma 15.17 (an opened map is actual when it is the restriction of an actual bimodule map, full powers being
used inside; the projection rule for the actual projections on `F_R(T)`; the density `P = u u^*` of the state of a bent
coupon resolved as in Section 15 and read by the readers; the readers of a word of pieces), Lemma 13.28 (the frame
realization of the record generators: slot products, units, adjoints and permutations on the full frame are actual),
Lemma 15.17 (the fused letters read on the wire words by unitaries).

At a placement of the member frame with an isometric opening `ι` and the realized pieces of the record terms
(`LinePlacement.RootPieces`):

* `LinePlacement.ORealized`: **an opened map realized by a member**, its value at the unit read in `ℂ` being realized;
* the realized opened maps contain the identities, the opened readers and the completions of realized maps between words
  (`ORealized.oid`, `ORealized.oreader`, `ORealized.ocomplete`) and are closed under composites, casts, adjoints and
  tensor products (`ORealized.ocomp`, `ORealized.ocast`, `ORealized.oadj`, `ORealized.otensor`); when the slot action
  is realized, also under the slot twists (`ORealized.otwist`), the slot action being realized at a merged frame by the
  compressed slot exchanges of the full frame (`LinePlacement.mergedRealized_slotAction`);
* every term of an expression at fixed labels is realized (`realized_termOf`), and with realized readers of the pieces
  so are the readers of a word of pieces, the reader terms of trees and the reader cups of cap systems
  (`realized_readerWord`, `realized_readerTerm`, `realized_readerCup`);
* with the letters read on words of wire letters by realized maps, the reading of a word and the maps carried to the
  words of wire letters are realized (`realized_flatMap`, `realized_flatConj`), and so are the densities of the reader
  terms and of the reader cups carried to the words of wire letters (`readerTerm_good`, `readerCup_good`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp)) (ι : Matrix T D.Reg ℂ) (laws : D.Laws)

/-- **An opened map realized by a member** (Lemma 15.17: actual, full powers being used inside; Section 13): its value
at the unit, read in `ℂ`, is realized at the placement. -/
def ORealized {u v : List (Fin D.letters)} (f : D.OMap u v) : Prop :=
  Lp.Realized ι (.prod .ref (.word u)) (.prod .ref (.word v))
    ((atUnit (D.regAlgebra laws) f).map L.complexEmbedding)

variable {Lp ι laws}

namespace ORealized

/-- **Composites of realized maps are realized.** -/
theorem ocomp {u v w : List (Fin D.letters)} {g : D.OMap v w} {f : D.OMap u v} (hg : Lp.ORealized ι laws g)
    (hf : Lp.ORealized ι laws f) : Lp.ORealized ι laws (RecordDatum.ocomp laws g f) := by
  unfold ORealized at *
  refine (hf.comp Lp ι hg).congr Lp ι ?_
  rw [RecordDatum.atUnit_ocomp, Matrix.map_mul]

/-- **The identities are realized.** -/
theorem oid (u : List (Fin D.letters)) : Lp.ORealized ι laws (RecordDatum.oid laws u) := by
  unfold ORealized
  refine (Realized.one Lp ι _).congr Lp ι ?_
  rw [RecordDatum.atUnit_oid, Matrix.map_one _ (map_zero _) (map_one _)]

/-- **Casts of realized maps along equalities of words are realized.** -/
theorem ocast {u v u' v' : List (Fin D.letters)} (hu : u = u') (hv : v = v') {f : D.OMap u v}
    (hf : Lp.ORealized ι laws f) : Lp.ORealized ι laws (D.ocast hu hv f) := by
  subst hu hv
  exact hf

/-- **The opened readers are realized**, by the realized readers of the pieces (Lemma 13.19). -/
theorem oreader (h : Lp.RootPieces ι laws) (a : Fin D.letters) (i : Fin (D.readerCount a)) :
    Lp.ORealized ι laws (RecordDatum.oreader laws a i) := by
  unfold ORealized
  refine (h.reader a i).congr Lp ι ?_
  rw [RecordDatum.atUnit_oreader]

/-- **The completion of a realized map between words is realized** (Lemma 13.25, the cofree completion), through the
realized passages of the reference through the two words. -/
theorem ocomplete (h : Lp.RootPieces ι laws) {u v : List (Fin D.letters)}
    (M : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim u) L.K)
    (hM : Lp.Realized ι (.word u) (.word v) (M.map L.complexEmbedding)) :
    Lp.ORealized ι laws (RecordDatum.ocomplete laws M) := by
  unfold ORealized
  refine (Lp.realized_conjugate ι laws (h.pass u) (h.passInv v) M hM).congr Lp ι ?_
  rw [RecordDatum.ocomplete, completion_eq_leftExtend, atUnit_leftExtend]

/-- **Adjoints of realized maps are realized**, when the palette is closed under adjoints. -/
theorem oadj (hι : ιᴴ * ι = 1) (adj : Rp.AdjointClosed) {u v : List (Fin D.letters)} {f : D.OMap u v}
    (hf : Lp.ORealized ι laws f) : Lp.ORealized ι laws (RecordDatum.oadj laws f) := by
  unfold ORealized at *
  refine (hf.adjoint Lp hι adj).congr Lp ι ?_
  rw [RecordDatum.atUnit_oadj, laws.map_adj]

/-- **Tensor products of realized maps are realized** (Lemma 13.25), through the realized passages of the reference
through the words. -/
theorem otensor (h : Lp.RootPieces ι laws) (hι : ιᴴ * ι = 1) (adj : Rp.AdjointClosed)
    {u v u' v' : List (Fin D.letters)} {f : D.OMap u v} {f' : D.OMap u' v'} (hf : Lp.ORealized ι laws f)
    (hf' : Lp.ORealized ι laws f') : Lp.ORealized ι laws (RecordDatum.otensor laws f f') := by
  unfold ORealized at *
  refine (Lp.realized_reindexAppend hι adj _ ((Lp.realized_loopMap ι laws (h.pass _) (h.passInv _) _ hf').comp Lp ι
    (Lp.realized_extendRight ι _ hf))).congr Lp ι ?_
  rw [RecordDatum.atUnit_otensor, RecordDatum.tensorConj_eq_loop, ← Matrix.submatrix_map, Matrix.map_mul]

/-- **The slot twists of realized maps are realized** (Lemma 13.27: the slot arrows; Lemma 13.27), when the slot action
of the datum is realized. -/
theorem otwist (hα : ∀ g : D.Perms, Lp.Realized ι .ref .ref ((D.slotAction g).map L.complexEmbedding))
    (g : D.Perms) {u v : List (Fin D.letters)} {f : D.OMap u v} (hf : Lp.ORealized ι laws f) :
    Lp.ORealized ι laws (RecordDatum.otwist laws g f) := by
  unfold ORealized at *
  refine (((hα g⁻¹).kron Lp ι (Realized.one Lp ι (.word u))).comp Lp ι
    (hf.comp Lp ι ((hα g).kron Lp ι (Realized.one Lp ι (.word v))))).congr Lp ι ?_
  rw [RecordDatum.atUnit_otwist, RecordDatum.slotTwist, Matrix.map_mul, Matrix.map_mul, kronOne_map, kronOne_map]

end ORealized

/-! ### The terms, the readers of the pieces and the reader terms -/

section Terms

variable (h : Lp.RootPieces ι laws) (hι : ιᴴ * ι = 1) (adj : Rp.AdjointClosed)

include h hι adj in
/-- **Every term of an expression at fixed labels is realized** (Section 13), from the realized pieces. -/
theorem realized_termOf {u v : List (Fin D.letters)} (e : Expr D.signature u v)
    (ℓ : Expr.Labels D.Perms D.readerCount e) : Lp.ORealized ι laws (termOf D laws e ℓ) :=
  h.realized_termX hι adj e ℓ

include h hι adj in
/-- **The readers of a word of pieces are realized** (Lemma 15.17), when the readers of the pieces are. -/
theorem realized_readerWord {p : ℕ} {base : Fin p → Fin D.letters} {rd : D.PieceReaders base}
    (hrd : ∀ a, Lp.ORealized ι laws (rd a)) :
    ∀ U : List (Fin p), Lp.ORealized ι laws (RecordDatum.readerWord laws rd U)
  | [] => ORealized.oid []
  | a :: U => ORealized.otensor h hι adj (hrd a) (realized_readerWord hrd U)

include h hι adj in
/-- **The reader term of a tree is realized** (Section 15): `Θ_U ∘ termOf t ℓ`. -/
theorem realized_readerTerm {p : ℕ} {base : Fin p → Fin D.letters} {rd : D.PieceReaders base}
    (hrd : ∀ a, Lp.ORealized ι laws (rd a)) (U : List (Fin p)) (t : Expr D.signature [] (U.map base))
    (ℓ : Expr.Labels D.Perms D.readerCount t) :
    Lp.ORealized ι laws (RecordDatum.WholeLifts.readerTerm laws rd U t ℓ) :=
  (realized_readerWord h hι adj hrd U).ocomp (realized_termOf h hι adj t ℓ)

include h hι adj in
/-- **The reader cup of a cap system is realized** (Section 15): `Θ_U ∘ C^*`. -/
theorem realized_readerCup {p : ℕ} {base : Fin p → Fin D.letters} {rd : D.PieceReaders base}
    (hrd : ∀ a, Lp.ORealized ι laws (rd a)) (U : List (Fin p)) (cs : Expr D.signature (U.map base) [])
    (ℓ : Expr.Labels D.Perms D.readerCount cs) :
    Lp.ORealized ι laws (RecordDatum.WholeLifts.readerCup laws rd U cs ℓ) :=
  (realized_readerWord h hι adj hrd U).ocomp ((realized_termOf h hι adj cs ℓ).oadj hι adj)

/-! ### Carried to the words of wire letters -/

include h hι adj in
/-- **The reading of a word on its word of wire letters is realized** (Lemma 15.17), when the readings of the
letters are. -/
theorem realized_flatMap {X : RecordDatum.RecordVacua laws} (F : X.FusedLetters)
    (hφ : ∀ c, Lp.ORealized ι laws (F.φ c)) : ∀ u : List (Fin D.letters), Lp.ORealized ι laws (F.flatMap u)
  | [] => ORealized.oid []
  | c :: u => ORealized.otensor h hι adj (hφ c) (realized_flatMap F hφ u)

include h hι adj in
/-- **A realized map carried to the words of wire letters is realized**: `Φ_u A Φ_u^*`. -/
theorem realized_flatConj {X : RecordDatum.RecordVacua laws} (F : X.FusedLetters)
    (hφ : ∀ c, Lp.ORealized ι laws (F.φ c)) {u : List (Fin D.letters)} {A : D.OMap u u}
    (hA : Lp.ORealized ι laws A) : Lp.ORealized ι laws (F.flatConj A) := by
  rw [RecordDatum.RecordVacua.FusedLetters.flatConj_def]
  exact (realized_flatMap h hι adj F hφ u).ocomp (hA.ocomp ((realized_flatMap h hι adj F hφ u).oadj hι adj))

include h hι adj in
/-- **The density of a reader term carried to the words of wire letters is realized** (Theorem 15.20: the density
`P = u u^*` of the state of a tree read by the readers of its word). -/
theorem readerTerm_good {X : RecordDatum.RecordVacua laws} (F : X.FusedLetters)
    (hφ : ∀ c, Lp.ORealized ι laws (F.φ c)) {p : ℕ} {base : Fin p → Fin D.letters} {rd : D.PieceReaders base}
    (hrd : ∀ a, Lp.ORealized ι laws (rd a)) (U : List (Fin p)) (t : Expr D.signature [] (U.map base))
    (ℓ : Expr.Labels D.Perms D.readerCount t) :
    Lp.ORealized ι laws (F.flatConj (RecordDatum.ocomp laws (RecordDatum.WholeLifts.readerTerm laws rd U t ℓ)
      (RecordDatum.oadj laws (RecordDatum.WholeLifts.readerTerm laws rd U t ℓ)))) :=
  realized_flatConj h hι adj F hφ ((realized_readerTerm h hι adj hrd U t ℓ).ocomp
    ((realized_readerTerm h hι adj hrd U t ℓ).oadj hι adj))

include h hι adj in
/-- **The density of a reader cup carried to the words of wire letters is realized** (Section 15). -/
theorem readerCup_good {X : RecordDatum.RecordVacua laws} (F : X.FusedLetters)
    (hφ : ∀ c, Lp.ORealized ι laws (F.φ c)) {p : ℕ} {base : Fin p → Fin D.letters} {rd : D.PieceReaders base}
    (hrd : ∀ a, Lp.ORealized ι laws (rd a)) (U : List (Fin p)) (cs : Expr D.signature (U.map base) [])
    (ℓ : Expr.Labels D.Perms D.readerCount cs) :
    Lp.ORealized ι laws (F.flatConj (RecordDatum.ocomp laws (RecordDatum.WholeLifts.readerCup laws rd U cs ℓ)
      (RecordDatum.oadj laws (RecordDatum.WholeLifts.readerCup laws rd U cs ℓ)))) :=
  realized_flatConj h hι adj F hφ ((realized_readerCup h hι adj hrd U cs ℓ).ocomp
    ((realized_readerCup h hι adj hrd U cs ℓ).oadj hι adj))

end Terms

end LinePlacement

/-! ### The slot action at a merged frame -/

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {slots : D.sorts → ℕ}
  {MF : MergedFrame D.sorts slots D.rdim} {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (Lp : LinePlacement D MF.sortP MF.T (Rp := Rp)) {slotOf : Fin D.slotWidth → MF.Q}

/-- **The slot action of the datum is realized at a merged frame** (Lemmas 13.27 and 13.28: the slot permutations
on the full frame are actual): by the compressed slot exchange of the full frame, when the slot action is tied to the
frame and the slot exchanges are members. -/
theorem mergedRealized_slotAction (hact : MergedActionTie D MF slotOf)
    (exchF : ∀ g : SlotPerm slots, MF.slotExch g ∈ Rp.currentCodeMapBank (shores Lp.frameWord)
      (shores Lp.frameWord) (currents Lp.frameWord) (currents Lp.frameWord) Lp.frameChart Lp.frameChart)
    (g : D.Perms) : Lp.Realized MF.ι .ref .ref ((D.slotAction g).map L.complexEmbedding) := by
  obtain ⟨g', -, hα⟩ := hact g
  refine ((Lp.realized_exchange MF.iso (MF.slotExch g') (exchF g') (MF.exch_regular g')).congr Lp MF.ι
    (MF.α_eq g').symm).congr Lp MF.ι ?_
  ext r r'
  rw [Matrix.map_apply, hα]

end LinePlacement

end SymPlGH.Evaluation.Odd.Record

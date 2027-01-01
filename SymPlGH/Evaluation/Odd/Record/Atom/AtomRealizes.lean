module

public import SymPlGH.Evaluation.Odd.Record.PhaseStepFour
public import SymPlGH.Evaluation.Odd.Record.ReaderLiveness
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeEncodingParts
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# The reader test at the member of an atom

See Section 15.

A program on the words of sites which, at the word of sites of the pair of a gated read shaped input, decides whether
the member cuts the readers of its word of pieces to zero gives the test of the readers on the tree inputs
(`PhaseComp.readerTestAt_of_program`): the word of sites is read off the tree input. At the member of an atom, the
sites being read back to the pieces, the reader automaton of the atom gives that program
(`WholeLifts.readerTestAt_atomMember`): a word succeeds from the atom exactly when the atom does not cut its readers
to zero.

The parts of Lemma 15.24 at one top label (`LabelPartsAt`): the tree format with `v′` is correct and valid on the read
inputs, its gated tree program is printed by the program of the product pairs of a realization of the spanning vectors,
and the program of Lemma 15.24 on the read inputs of the label is given (`PhaseComp.labelPartsAt_of_realizes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Phase (PhysTreeInput physTreeInputBits PhysPhaseProgram)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped Matrix BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

variable (R laws) in
/-- **The parts of Lemma 15.24 at one top label on a domain of shaped inputs** `D`: phase data whose domain contains
`D`, a tree format correct and valid on the read inputs of `D`, its gated tree program on the read records of `D`, and
the program of Lemma 15.24 on the read inputs of `D` of top label `g`. -/
def LabelPartsAtOn (D : ShapedInput R → Prop) {d : ℕ} (code : R.Perms ↪ Fin d) (g : R.Perms) : Prop :=
  ∃ (P : PhaseRecipe R laws) (E : TreeEncoding P), (∀ x, D x → P.dom x) ∧ E.CorrectReadOn D ∧
    PhaseTreesValidReadOn E D ∧ PhaseTreesGatedReadOn P code E D ∧
      Nonempty (PhysPhaseProgram (F := E.frame) E.T P.spinors P.conj' E.reading (E.AdmissibleReadAtOn D g))

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A} {P : PhaseRecipe R laws}
  {E : TreeEncoding P}

/-- **The test of the readers from a program on the words of sites** (Section 15): a program on the words
of sites deciding, at the word of sites of a gated read shaped input, whether the member cuts the readers of its word of
pieces to zero, read on the word of sites of the pair of the tree input. -/
theorem readerTestAt_of_program (Rl : C.Realizes P E)
    (prog : Program (List (Fin P.sites.types)) Bool (listBitEncoding (finBitEncoding P.sites.types))
      boolBitEncoding)
    (hprog : ∀ x : ShapedInput R, x.gate → x.IsRead →
      (prog.run ((Rl.pieceWord x).map Rl.siteOf) = false ↔
        ocut R C.comp (readerWord laws V.reader (Rl.pieceWord x)) ≠ 0)) :
    ReaderTestAt Rl := by
  let NodesE := listBitEncoding (finBitEncoding E.T.nodes)
  let BE := listBitEncoding (prodBitEncoding (finBitEncoding P.spinors.size) (listBitEncoding natBitEncoding))
  let WE := listBitEncoding (finBitEncoding P.sites.types)
  let PairE := SymPlGH.Evaluation.Odd.Overlap.rawProductPairBits P.sites P.spinors.size
  let pairP : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size)
      (SymPlGH.Evaluation.Odd.Overlap.RawProductPair P.sites P.spinors.size)
      (physTreeInputBits (F := E.frame) E.T P.spinors.size) PairE :=
    (projectSecond NodesE PairE).comp (projectSecond NodesE (prodBitEncoding NodesE PairE))
  let wordP := (projectFirst WE (prodBitEncoding BE BE)).comp pairP
  refine ⟨prog.comp wordP, fun x hx hr hdx => ?_⟩
  have hpair : pairP.run (E.raw x) = P.overlapInput x := E.raw_pair x
  change prog.run (pairP.run (E.raw x)).1 = false ↔ _
  rw [hpair, Rl.pair_word x hdx]
  exact hprog x hx hr

/-- **The entry vanishes at the inputs whose readers the member cuts to zero** (Section 15): at the
member with `ζ_α(α_g⁻¹ e) = 1`, when the projection onto the selected pieces fixes the cut tree state of every gated
read input of top label `g`, the compressed density of its tree vanishes with the cut readers, hence its entry. -/
theorem shapedReading_eq_zero_of_readers (Rl : C.Realizes P E) {a' : ℕ} {blockIdem : Fin (a' + 1) → R.Reg → L.K}
    (hb : PhaseMember.BlockIdems C.comp blockIdem) (g : R.Perms)
    (hread : ∑ i, R.reading i * (R.slotAction g⁻¹ *ᵥ C.comp) i = 1)
    (hsel : ∀ x : ShapedInput R, x.gate → x.IsRead → ∀ hdx : P.dom x, R.topLabel x.tree x.treeLabels = g →
      ocomp laws (pieceProj laws V.reader C.comp (Rl.pieceWord x))
          (ocut R C.comp (ocast R rfl (Rl.pieceWord_base x hdx).symm (termOf R laws x.tree x.treeLabels))) =
        ocut R C.comp (ocast R rfl (Rl.pieceWord_base x hdx).symm (termOf R laws x.tree x.treeLabels))) :
    ∀ x : ShapedInput R, x.gate → x.IsRead → P.dom x → R.topLabel x.tree x.treeLabels = g →
      ocut R C.comp (readerWord laws V.reader (Rl.pieceWord x)) = 0 →
        ∑ i, R.reading i * R.shapedCoeff laws x.tree x.caps x.treeLabels x.capLabels i = 0 := by
  intro x hx hr hdx htop h0
  subst htop
  exact shapedReading_eq_zero_of_density C x hx (Rl.pieceWord x) (Rl.pieceWord_base x hdx) hb hread
    (hsel x hx hr hdx rfl) (stateDensity_eq_zero_of_readers C _ _ h0)

/-- **The parts at a top label on the domain of the phase data from a realization of the spanning
vectors** (Lemma 15.24):
the tree format with `v′`, correct and valid on the read inputs of the domain, the gated tree program printed by the
program of the product pairs of the realization (correct on the gated inputs of the domain), and the program of
Lemma 15.24 on the read inputs of the domain of the label. -/
theorem labelPartsAtOn_of_realizes {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (g : R.Perms)
    (Rl : C.Realizes P (R.recordTreeEncodingV laws P code code.injective R.slotAct))
    (hphase : Nonempty (PhysPhaseProgram (F := (R.recordTreeEncodingV laws P code code.injective R.slotAct).frame)
      (R.recordTreeEncodingV laws P code code.injective R.slotAct).T P.spinors P.conj'
      (R.recordTreeEncodingV laws P code code.injective R.slotAct).reading
      ((R.recordTreeEncodingV laws P code code.injective R.slotAct).AdmissibleReadAtOn P.dom g))) :
    LabelPartsAtOn R laws P.dom code g :=
  ⟨P, _, fun _ h => h, recordTreeEncodingV_correctReadOn P code fun _ h => h,
    recordTreeEncodingV_validReadOn P code fun _ h => h,
    phaseTreesGatedReadOn_V P code hr P.dom (Rl.overlapProgram code) (Rl.overlapProgram_run code hr), hphase⟩

end PhaseComp

namespace RecordDatum.WholeLifts

variable {W : R.WholeLifts laws}

/-- **The test of the readers at the member of an atom** (Section 15): the charts being those of the
readers cut by the corner `c₀`, a central self-adjoint idempotent passing the readers, and the atom lying below `c₀`,
when the sites are read back to the pieces, the reader automaton of the atom for the cut readers
(`exists_readerProgram`), negated, read on the pieces of the word of sites, is the test of the readers: a word succeeds
from the atom exactly when the atom does not cut its readers to zero. -/
theorem readerTestAt_atomMember [Fintype W.Atom] (V : VerShared R laws) {rd₀ : R.PieceReaders V.base}
    (Ch : W.LocalCharts rd₀) {c₀ : R.Reg → L.K} (hW : W.Laws) (hsplit : W.Split) (e : W.Atom)
    (he : R.prod e.1 c₀ = e.1) (ρ : W.AtomReading Ch.ty V.spin V.parity e) (hρ : ρ.Laws) (hCh : Ch.Laws)
    (snake : R.Snake) (hrd : ∀ a, rd₀ a = ocut R c₀ (V.reader a)) (hR : W.ReaderLaws rd₀)
    (hrb : ∀ a, R.OBimod laws (V.reader a)) (hri : ∀ a, ocomp laws (V.reader a) (V.reader a) = V.reader a)
    (hra : ∀ a, oadj laws (V.reader a) = V.reader a) (hc₀ : R.IsCentral c₀) (hc₀i : R.prod c₀ c₀ = c₀)
    (hc₀s : R.star c₀ = c₀) (hpass : ∀ a, ocut R c₀ (V.reader a) = rcut laws c₀ (V.reader a))
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd₀ a) ≠ 0 → W.reach rd₀ a e ≠ none)
    {P : PhaseRecipe R laws} {E : TreeEncoding P} (Rl : (atomMember V Ch c₀ hW hsplit e he ρ hρ).Realizes P E)
    (piece : Fin P.sites.types → Fin V.pieces) (hpiece : ∀ a, piece (Rl.siteOf a) = a) :
    PhaseComp.ReaderTestAt Rl := by
  obtain rfl : rd₀ = cutReaders R c₀ V.reader := funext hrd
  obtain ⟨prog, hprog⟩ := exists_readerProgram (rd := cutReaders R c₀ V.reader) hCh hW snake hR
    (obimod_cutReaders hc₀ hrb) (cutReaders_idem hc₀ hc₀i hrb hri) (cutReaders_adj hc₀ hrb hc₀s hra) hreach e
  let pieceP : Program (List (Fin P.sites.types)) (List (Fin V.pieces))
      (listBitEncoding (finBitEncoding P.sites.types)) (listBitEncoding (finBitEncoding V.pieces)) :=
    mapFramedList (ofFiniteDomain (finBitEncoding P.sites.types) (finBitEncoding V.pieces) piece)
  let notP : Program Bool Bool boolBitEncoding boolBitEncoding := ofFiniteDomain _ _ fun b => !b
  refine PhaseComp.readerTestAt_of_program Rl (notP.comp (prog.comp pieceP)) fun x _ _ => ?_
  have hmap : ((Rl.pieceWord x).map Rl.siteOf).map piece = Rl.pieceWord x := by
    rw [List.map_map]
    exact (List.map_congr_left fun a _ => hpiece a).trans (List.map_id _)
  change (!prog.run (pieceP.run ((Rl.pieceWord x).map Rl.siteOf))) = false ↔ _
  rw [show pieceP.run ((Rl.pieceWord x).map Rl.siteOf) = ((Rl.pieceWord x).map Rl.siteOf).map piece from
    mapFramedList_run _ _, hmap, Bool.not_eq_false', ← Bool.not_eq_false, ne_eq]
  exact not_congr ((hprog (Rl.pieceWord x)).trans
    (by rw [ocut_readerWord_cutReaders hc₀ hc₀i hrb hpass he]; exact Iff.rfl))

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record

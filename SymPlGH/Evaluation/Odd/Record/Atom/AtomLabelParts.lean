module

public import SymPlGH.Evaluation.Odd.Record.ReaderCountBound
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomRealizes
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomRecipe
public import SymPlGH.Evaluation.Odd.Record.ReadingAtom
public import SymPlGH.Evaluation.Odd.Record.ActualTreesTest
public import SymPlGH.Evaluation.Odd.Record.InsertPass
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceUnitAct
public import SymPlGH.Evaluation.Odd.Record.BendingDensityRead

/-!
# The parts at the labels of the slot group, at the members of the slot atoms

Lemma 15.24 (the inputs of a top label at the member of the slot orbit it reaches; the bounded tensor trees
and the spanning vectors), Lemma 15.17 (the members at the atoms; the slot arrows act by bijections of the members).

* `WholeLifts.atomRealizes`: **The realization condition at the member of an atom** for the phase
  data at the atom (`atomRecipe`): a
  realization of the member, the word of pieces selected by the tree state, the sites read as the pieces, and, given,
  the inputs with their densities realized as scaled graded densities of the pair and the program of the pair.
* `WholeLifts.physPhaseProgram_atomMember`: **the program of Lemma 15.24 at the member of an atom**,
  from the spanning vectors there, the
  corner tables and the physical identities: the readers are tested by the reader automaton of the atom, and the entry
  vanishes where the atom cuts the readers to zero.
* `WholeLifts.prod_slotAtom_of_fix`: a slot move fixing the corner keeps the atom below it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix RawProductPair OverlapValid rawProductPairBits)
open SymPlGH.Evaluation.Odd.Phase (PhysPhaseProgram)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open RecordDatum
open scoped Matrix BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordDatum.WholeLifts

variable {W : R.WholeLifts laws} {S : VerShared R laws} {rd₀ : R.PieceReaders S.base} {Ch : W.LocalCharts rd₀}
  {c₀ : R.Reg → L.K}

variable (S Ch c₀) in
/-- **The spanning vectors at the member of an atom** (Lemma 15.24): for the phase data at the atom on a domain of
shaped inputs (`atomRecipe`), a realization of the member, a selection table of the pieces with its slot law, the word
of pieces selected by the tree state through the table lying over the word of every input of the domain, the sites
read as the pieces with their spin dimensions and parities (every piece read at an atom), the pair over the selected
word on the domain, and the given inputs, in the domain, with their tree and cap densities realized as scaled graded
densities of the pair, and the program of the pair on the domain. -/
def atomRealizes (hW : W.Laws) (hsplit : W.Split) (e : W.Atom) (he : R.prod e.1 c₀ = e.1)
    (ρ : W.AtomReading Ch.ty S.spin S.parity e) (hρ : ρ.Laws) (Γ : GenData Ch)
    (L' : ExactFieldPresentation) (ι : L.K →+* L'.K) (conj' : L'.K →+* L'.K)
    {rd : ∀ {U V : List (Fin S.pieces)}, Diag Γ.gens U V → SiteMatrix L'.K (pieceSites S.spin S.parity) U V}
    (hrd : DiagReading conj' rd)
    (hconj : ∀ c, L'.complexEmbedding (conj' c) = starRingEnd ℂ (L'.complexEmbedding c))
    (hfin : ∀ U V : List (Fin S.pieces), (SymPlGH.projectiveRay L'.K '' Set.range (rd (U := U) (V := V))).Finite)
    {n : ℕ} (sites : Fin n → List (Fin S.pieces)) (ψ : ∀ b, WordIdx S.spin (sites b) → L'.K)
    (dg : ∀ b, Diag Γ.gens [] (sites b)) (μ : Fin n → L'.K) (hμ : ∀ b, μ b ≠ 0)
    (hdg : ∀ b, rd (dg b) = μ b • gradedDensity conj' (sites b) (ψ b))
    (overlapInput : ShapedInput R → RawProductPair (pieceSites S.spin S.parity) n)
    (overlapValid : ∀ x, OverlapValid (spinorListOf (G := Γ.gens) L' sites ψ) (overlapInput x))
    (dom : ShapedInput R → Prop) (overlap_word : ∀ x, dom x → (overlapInput x).1.map S.base = x.word)
    {d : ℕ} (code : R.Perms ↪ Fin d)
    (Rz : (atomMember S Ch c₀ hW hsplit e he ρ hρ).Realization
      (atomRecipe S Γ L' ι conj' hrd hconj hfin sites ψ dg μ hμ hdg overlapInput overlapValid dom overlap_word))
    (sel : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin S.pieces)
    (sel_slot : ∀ a ∈ Set.range S.base, ∀ i, (S.slotOf (sel a (some i)) : ℕ) = i.val)
    (hbase : ∀ x, dom x → (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels).map S.base = x.word)
    (hpair : ∀ x, dom x → (overlapInput x).1 = treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels)
    (inputs : ShapedInput R → Prop) (inputs_dom : ∀ x, inputs x → dom x)
    (tree_spans : ∀ (x : ShapedInput R) (hx : inputs x),
      ∃ y ∈ Rz.dom [] (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels),
        (phaseAction S Ch c₀).act (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels) y =
          (atomMember S Ch c₀ hW hsplit e he ρ hρ).stateDensity
              (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels)
            (ocast R rfl (hbase x (inputs_dom x hx)).symm (termOf R laws x.tree x.treeLabels)) ∧
        ∃ c : L'.K, (c = 0 → (atomMember S Ch c₀ hW hsplit e he ρ hρ).stateDensity
            (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels)
            (ocast R rfl (hbase x (inputs_dom x hx)).symm (termOf R laws x.tree x.treeLabels)) = 0) ∧
          Rz.omega' [] (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels) y =
            c • gradedDensity conj' (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels) fun s =>
              listProductValue (spinorListOf (G := Γ.gens) L' sites ψ) (overlapInput x).1 (overlapInput x).2.1
                (wordIdxNats s))
    (cap_spans : ∀ (x : ShapedInput R) (hx : inputs x),
      ∃ y ∈ Rz.dom [] (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels),
        (phaseAction S Ch c₀).act (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels) y =
          (atomMember S Ch c₀ hW hsplit e he ρ hρ).costateDensity
              (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels)
            (ocast R (hbase x (inputs_dom x hx)).symm rfl (termOf R laws x.caps x.capLabels)) ∧
        ∃ c : L'.K, (c = 0 → (atomMember S Ch c₀ hW hsplit e he ρ hρ).costateDensity
            (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels)
            (ocast R (hbase x (inputs_dom x hx)).symm rfl (termOf R laws x.caps x.capLabels)) = 0) ∧
          Rz.omega' [] (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels) y =
            c • gradedDensity conj' (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels) fun s =>
              listProductValue (spinorListOf (G := Γ.gens) L' sites ψ) (overlapInput x).1 (overlapInput x).2.2
                (wordIdxNats s))
    (ov : ∀ {d : ℕ} (_code : R.Perms ↪ Fin d),
      Program (List ExprToken × List (Fin d)) (RawProductPair (pieceSites S.spin S.parity) n)
        (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
        (rawProductPairBits (pieceSites S.spin S.parity) n))
    (hov : ∀ {d : ℕ} (code : R.Perms ↪ Fin d), (∀ a, R.readerCount a ≤ d) →
      ∀ x : ShapedInput R, dom x → x.gate → ∀ z : Fin (Expr.arity x.expr) → Fin d,
        Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) →
          (ov code).run (x.expr.tokens, List.ofFn z) = overlapInput x) :
    (atomMember S Ch c₀ hW hsplit e he ρ hρ).Realizes
      (atomRecipe S Γ L' ι conj' hrd hconj hfin sites ψ dg μ hμ hdg overlapInput overlapValid dom overlap_word)
      (R.recordTreeEncodingV laws
        (atomRecipe S Γ L' ι conj' hrd hconj hfin sites ψ dg μ hμ hdg overlapInput overlapValid dom overlap_word)
        code code.injective R.slotAct) where
  realization := Rz
  pieceWord x := treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels
  pieceWord_base := hbase
  selAt := sel
  selAt_slot := sel_slot
  pieceWord_sel _ _ := rfl
  siteOf a := a
  spin_eq _ _ := rfl
  spin_dead _ h := (h trivial).elim
  parity_eq _ _ := rfl
  pair_word x hx := (hpair x hx).trans (List.map_id _).symm
  base_eq _ := rfl
  site_letter _ := rfl
  inputs := inputs
  inputs_dom := inputs_dom
  tree_spans := tree_spans
  cap_spans := cap_spans
  overlapProgram := ov
  overlapProgram_run := hov

variable (S Ch c₀) in
/-- **The program of Lemma 15.24 at the member of an atom** (Section 15): from the spanning vectors at the member,
the program on the read inputs of the domain of the phase data of the label `g`, the tree format being correct on
them (`recordTreeEncodingV_correctReadOn`), the live words tested by the spin dimensions (`PhaseComp.liveTestAt`), the
readers tested by the reader automaton of the atom (`readerTestAt_atomMember`), every word live at an atom, and the
entry vanishing where the atom cuts the readers to zero (`PhaseComp.shapedReading_eq_zero_of_readers`). The actual
trees are tested by the blank flag of the tree format (`RecordDatum.actualTreesTest_recordTreeEncodingV`); the
checking tuples, the coordinates of the two products and their overlap are computed from the pair
(`PhaseComp.tuplesProgramAt`, `PhaseComp.productValuesProgramAt`, `PhaseComp.overlapProgramAt`); the readers of the
pieces are self-adjoint idempotent bimodule maps and the spin dimensions positive by the shared data. The compression
given the tuples, the checking entries and the physical identities are given. -/
theorem physPhaseProgram_atomMember [Fintype W.Atom] (hW : W.Laws) (hsplit : W.Split) (e : W.Atom)
    (he : R.prod e.1 c₀ = e.1) (ρ : W.AtomReading Ch.ty S.spin S.parity e) (hρ : ρ.Laws) {P : PhaseRecipe R laws}
    {d : ℕ} (code : R.Perms ↪ Fin d)
    (Rl : (atomMember S Ch c₀ hW hsplit e he ρ hρ).Realizes P
      (R.recordTreeEncodingV laws P code code.injective R.slotAct))
    (ms : PhaseComp.CutMembersFn (atomMember S Ch c₀ hW hsplit e he ρ hρ))
    (hconj : ∀ c : L.K, P.conj' (P.ι (R.conj c)) = P.ι c) (hconj2 : ∀ c, P.conj' (P.conj' c) = c)
    {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K) (g : R.Perms)
    (hin : ∀ x : ShapedInput R, x.gate → x.IsRead → P.dom x → R.topLabel x.tree x.treeLabels = g → Rl.inputs x)
    -- the readers at the atom
    (hCh : Ch.Laws) (snake : R.Snake) (hrd : ∀ a, rd₀ a = ocut R c₀ (S.reader a)) (hR : W.ReaderLaws rd₀)
    (hc₀ : R.IsCentral c₀) (hc₀i : R.prod c₀ c₀ = c₀)
    (hc₀s : R.star c₀ = c₀) (hpass : ∀ a, ocut R c₀ (S.reader a) = rcut laws c₀ (S.reader a))
    (hreach : ∀ (a : Fin S.pieces) (e : W.Atom), ocut R e.1 (rd₀ a) ≠ 0 → W.reach rd₀ a e ≠ none)
    (piece : Fin P.sites.types → Fin S.pieces) (hpiece : ∀ a, piece (Rl.siteOf a) = a)
    -- the entry vanishing with the cut readers
    (hb : PhaseMember.BlockIdems e.1 blockIdem) (hread : ∑ i, R.reading i * (R.slotAction g⁻¹ *ᵥ e.1) i = 1)
    (hsel : ∀ x : ShapedInput R, x.gate → x.IsRead → ∀ hdx : P.dom x, R.topLabel x.tree x.treeLabels = g →
      ocomp laws (pieceProj laws S.reader e.1 (Rl.pieceWord x))
          (ocut R e.1 (ocast R rfl (Rl.pieceWord_base x hdx).symm (termOf R laws x.tree x.treeLabels))) =
        ocut R e.1 (ocast R rfl (Rl.pieceWord_base x hdx).symm (termOf R laws x.tree x.treeLabels)))
    -- the corner tables and the physical identities
    (htab : PhaseComp.CornerTablesFromTuples Rl ms blockIdem) (hchk : PhaseComp.CheckEntriesProgram Rl ms)
    (hmemF : ∀ (U : List (Fin S.pieces)) (cls : Fin U.length → S.Colour),
      (∀ i j, cls i = cls j → U.get i = U.get j) → (atomMember S Ch c₀ hW hsplit e he ρ hρ).LiveWord U →
      ∀ D : (atomMember S Ch c₀ hW hsplit e he ρ hρ).NMor [] U, D.ω = S.opCoords U (S.classAverageOp U cls) →
        ∀ m ∈ ms U cls D, PhaseComp.CornerState Rl.realization U D m)
    (hcutF : ∀ (U : List (Fin S.pieces)) (cls : Fin U.length → S.Colour),
      (∀ i j, cls i = cls j → U.get i = U.get j) → (atomMember S Ch c₀ hW hsplit e he ρ hρ).LiveWord U →
      ∀ D : (atomMember S Ch c₀ hW hsplit e he ρ hρ).NMor [] U, D.ω = S.opCoords U (S.classAverageOp U cls) →
        ∀ g : (atomMember S Ch c₀ hW hsplit e he ρ hρ).NMor [] U, g.1 ∈ Rl.realization.dom [] U →
          PhaseComp.CornerState Rl.realization U D (PhaseComp.cornerCut D g).1)
    (hspanF : ∀ (U : List (Fin S.pieces)) (cls : Fin U.length → S.Colour),
      (∀ i, S.colourLetter (cls i) = U.get i) → (atomMember S Ch c₀ hW hsplit e he ρ hρ).LiveWord U →
      ∀ D : (atomMember S Ch c₀ hW hsplit e he ρ hρ).NMor [] U, D.ω = S.opCoords U (S.classAverageOp U cls) →
        ∀ g : (atomMember S Ch c₀ hW hsplit e he ρ hρ).NMor [] U, g.1 ∈ Rl.realization.dom [] U →
          (PhaseComp.cornerCut D g).1 ∈
            Submodule.span L.K (Set.range fun j : Fin (ms U cls D).length => (ms U cls D)[j]))
    (hfixF : ∀ (U : List (Fin S.pieces)) (cls : Fin U.length → S.Colour),
      (∀ i j, cls i = cls j → U.get i = U.get j) → (atomMember S Ch c₀ hW hsplit e he ρ hρ).LiveWord U →
      ∀ s s' : WordIdx S.spin U,
      (∀ i j, cls i = cls j → (S.wordFun U s i).val = (S.wordFun U s j).val) →
      (∀ i j, cls i = cls j → (S.wordFun U s' i).val = (S.wordFun U s' j).val) →
      ∀ D : (atomMember S Ch c₀ hW hsplit e he ρ hρ).NMor [] U, D.ω = S.opCoords U (S.classAverageOp U cls) →
        ∀ g : (atomMember S Ch c₀ hW hsplit e he ρ hρ).NMor [] U, g.1 ∈ Rl.realization.dom [] U →
          chkAt s s' (Rl.realization.omega' [] U (PhaseComp.cornerCut D g).1) =
            chkAt s s' (Rl.realization.omega' [] U g.1))
    (hωmulF : ∀ (U : List (Fin S.pieces)), (atomMember S Ch c₀ hW hsplit e he ρ hρ).LiveWord U →
      ∀ p q : (atomMember S Ch c₀ hW hsplit e he ρ hρ).NMor [] U, p.1 ∈ Rl.realization.dom [] U →
        q.1 ∈ Rl.realization.dom [] U →
          opOfK (Rl.realization.omega' [] U (PhaseComp.wordProd p q).1) =
            opOfK (Rl.realization.omega' [] U p.1) * opOfK (Rl.realization.omega' [] U q.1))
    (hphys : ∀ x : ShapedInput R, x.gate → x.IsRead → R.topLabel x.tree x.treeLabels = g →
      (atomMember S Ch c₀ hW hsplit e he ρ hρ).LiveWord (Rl.pieceWord x) →
      ocut R e.1 (readerWord laws S.reader (Rl.pieceWord x)) ≠ 0 →
      ∀ (sx sy : WordIdx S.spin (Rl.pieceWord x))
        (Dst : (atomMember S Ch c₀ hW hsplit e he ρ hρ).NMor [] (Rl.pieceWord x)),
      Dst.ω = S.opCoords _ (S.classAverageOp _ (S.colourOf (Rl.pieceWord x) sx sy)) →
        ∀ hdx : P.dom x, PhaseComp.PhysicalPhaseAt Rl ms blockIdem x hdx sx sy Dst) :
    Nonempty (PhysPhaseProgram (F := (R.recordTreeEncodingV laws P code code.injective R.slotAct).frame)
      (R.recordTreeEncodingV laws P code code.injective R.slotAct).T P.spinors P.conj'
      (R.recordTreeEncodingV laws P code code.injective R.slotAct).reading
      ((R.recordTreeEncodingV laws P code code.injective R.slotAct).AdmissibleReadAtOn P.dom g)) :=
  PhaseComp.physPhaseProgram_of_cornerTables Rl ms (recordTreeEncodingV_correctReadOn P code fun _ h => h) hconj hconj2
    blockIdem g
    hin (R.actualTreesTest_recordTreeEncodingV laws P code code.injective R.slotAct)
    (PhaseComp.liveTestAt Rl S.spin_pos)
    (readerTestAt_atomMember S Ch hW hsplit e he ρ hρ hCh snake hrd hR S.obimod_reader S.reader_idem S.oadj_reader
      hc₀ hc₀i hc₀s hpass hreach Rl piece hpiece)
    (fun _ _ _ _ _ hl => (hl fun _ _ => trivial).elim)
    (PhaseComp.shapedReading_eq_zero_of_readers Rl hb g hread hsel)
    (PhaseComp.cornerTablesProgramL_of_tuples Rl ms blockIdem (PhaseComp.tuplesProgramAt Rl S.spin_pos) htab)
    (PhaseComp.productValuesProgramAt Rl) (PhaseComp.overlapProgramAt Rl) hchk hmemF hcutF hspanF hfixF hωmulF hphys

/-- **A slot move fixing the corner keeps the atom below it** (Lemma 15.17: the slot arrows are automorphisms of the
scalars): `α_g e₀ · c₀ = α_g e₀ · α_g c₀ = α_g (e₀ c₀) = α_g e₀` when `α_g c₀ = c₀` and `e₀ ≤ c₀`. -/
theorem prod_slotAtom_of_fix (hW : W.Laws) (e₀ : W.Atom) (he₀ : R.prod e₀.1 c₀ = e₀.1) {g : R.Perms}
    (hg : g ∈ W.slotGroup) (hc : R.slotAction g *ᵥ c₀ = c₀) :
    R.prod (slotAtom hW g hg e₀).1 c₀ = (slotAtom hW g hg e₀).1 := by
  change R.prod (R.slotAction g *ᵥ e₀.1) c₀ = R.slotAction g *ᵥ e₀.1
  calc R.prod (R.slotAction g *ᵥ e₀.1) c₀ = R.prod (R.slotAction g *ᵥ e₀.1) (R.slotAction g *ᵥ c₀) := by rw [hc]
    _ = R.slotAction g *ᵥ R.prod e₀.1 c₀ := (R.slotAction_prod laws g _ _).symm
    _ = R.slotAction g *ᵥ e₀.1 := by rw [he₀]

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record

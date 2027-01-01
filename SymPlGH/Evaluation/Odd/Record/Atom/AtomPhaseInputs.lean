module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomLabelParts
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomTraceSelect

/-!
# The phase inputs at the member of an atom

Lemmas 15.17 and 15.24 (the hypotheses and the steps of the computation) and Theorem 15.22.

The inputs of the parts at a top label `g`, at the member of an atom `e` of the whole lifts, on a domain `D` of shaped
inputs, in three groups:

* `WholeLifts.AtomRecipeData`: the phase data at the atom: the algebraic reading of the diagrams of the generating
  data over a field `L′` with the embedding of the record field, the block spinors with their graded densities, and
  the product pairs of the shaped inputs (`AtomRecipeData.recipe`, by `atomRecipe`).
* `WholeLifts.AtomH4`: the realization condition at the member for that data: a realization, a
  selection table of the pieces with its
  slot law, the pair word selected by the tree state through the table, the inputs with their densities realized by
  the pair, and the program of the pair (`AtomH4.realizes`, by `atomRealizes`).
* `WholeLifts.AtomStepInputs`: the inputs of Lemma 15.24 at a realization and a label: the cut members, the
  block idempotents, the compression of the corner tables given the tuples, the checking entries, the physical
  identities, and at the read inputs of the label their coverage and the physical phase.

The parts at `g` follow from phase data with the realization condition at the member (a realization
of the tree format), the sites read
back to the pieces and the inputs of Steps 1–5, with the readers at the atom, the atom reading the block after
`α_g⁻¹` (`WholeLifts.labelPartsAt_of_atomInputs`); at every label of a group of slot moves fixing the corner, at the
slot atom of the label (`WholeLifts.labelPartsAt_slotAtoms_of_inputs`), the parts holding on the domain. The first two
groups give such phase data and realization, with the sites the pieces. The selection of the pieces needs no further
input: the projection onto the pieces selected through the table of the realization by a read tree state fixes it
once cut by the atom (`VerShared.treeSelects_readAll_at`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix RawProductPair OverlapValid rawProductPairBits)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open RecordDatum
open scoped Matrix BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordDatum.WholeLifts

variable {W : R.WholeLifts laws} {S : VerShared R laws} {rd₀ : R.PieceReaders S.base} {Ch : W.LocalCharts rd₀}
  {c₀ : R.Reg → L.K}

variable (S Ch) in
/-- **The phase data at an atom on a domain of shaped inputs** `D` (Section 15): the
algebraic reading of the diagrams of
the generating data `Γ` over a field `L′`, with the embedding of the record field commuting with the conjugations and
an involutive conjugation of `L′` read as the complex conjugation, finitely many rays of the reading; the block
spinors, their graded densities read on diagrams up to nonzero scalars; and the product pair of each shaped input,
valid, and lying over its word on `D`. -/
structure AtomRecipeData (D : ShapedInput R → Prop) where
  /-- The generating data of the diagrams. -/
  Γ : GenData Ch
  /-- The field of the algebraic reading. -/
  L' : ExactFieldPresentation
  /-- The embedding of the record field. -/
  ι : L.K →+* L'.K
  /-- The conjugation of `L′`. -/
  conj' : L'.K →+* L'.K
  /-- The reading of the diagrams. -/
  rd : ∀ {U V : List (Fin S.pieces)}, Diag Γ.gens U V → SiteMatrix L'.K (pieceSites S.spin S.parity) U V
  hrd : DiagReading conj' rd
  hconj : ∀ c, L'.complexEmbedding (conj' c) = starRingEnd ℂ (L'.complexEmbedding c)
  hfin : ∀ U V : List (Fin S.pieces), (SymPlGH.projectiveRay L'.K '' Set.range (rd (U := U) (V := V))).Finite
  conj_ι : ∀ c : L.K, conj' (ι (R.conj c)) = ι c
  conj_conj : ∀ c, conj' (conj' c) = c
  /-- The number of block spinors. -/
  n : ℕ
  /-- The words of sites of the block spinors. -/
  sites : Fin n → List (Fin S.pieces)
  /-- The block spinors. -/
  ψ : ∀ b, WordIdx S.spin (sites b) → L'.K
  /-- The diagrams reading the graded densities of the block spinors. -/
  dg : ∀ b, Diag Γ.gens [] (sites b)
  /-- The scalars of the graded densities. -/
  μ : Fin n → L'.K
  hμ : ∀ b, μ b ≠ 0
  hdg : ∀ b, rd (dg b) = μ b • gradedDensity conj' (sites b) (ψ b)
  /-- The product pair of a shaped input. -/
  overlapInput : ShapedInput R → RawProductPair (pieceSites S.spin S.parity) n
  overlapValid : ∀ x, OverlapValid (spinorListOf (G := Γ.gens) L' sites ψ) (overlapInput x)
  overlap_word : ∀ x, D x → (overlapInput x).1.map S.base = x.word

/-- **The phase data of the recipe data** (`atomRecipe`). -/
def AtomRecipeData.recipe {D : ShapedInput R → Prop} (A : AtomRecipeData S Ch D) : PhaseRecipe R laws :=
  atomRecipe S A.Γ A.L' A.ι A.conj' A.hrd A.hconj A.hfin A.sites A.ψ A.dg A.μ A.hμ A.hdg A.overlapInput
    A.overlapValid D A.overlap_word

variable (S Ch c₀) in
/-- **The spanning vectors at the member of an atom** (Lemma 15.24) for the phase data `A` on a domain `D`: a
realization of the member, a selection table of the pieces with its slot law, the pair word of every shaped input of
`D` selected by its tree state through the table and lying over its word, inputs in `D` whose tree and cap densities
are realized as scaled graded densities of the pair, and the program of the pair on the token words and the labels of
the inputs of `D`. -/
structure AtomH4 (hW : W.Laws) (hsplit : W.Split) (e : W.Atom) (he : R.prod e.1 c₀ = e.1)
    (ρ : W.AtomReading Ch.ty S.spin S.parity e) (hρ : ρ.Laws) {D : ShapedInput R → Prop}
    (A : AtomRecipeData S Ch D) where
  /-- The realization of the member. -/
  Rz : (atomMember S Ch c₀ hW hsplit e he ρ hρ).Realization A.recipe
  /-- The selection table of the pieces. -/
  sel : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin S.pieces
  sel_slot : ∀ a ∈ Set.range S.base, ∀ i, (S.slotOf (sel a (some i)) : ℕ) = i.val
  hbase : ∀ x, D x → (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels).map S.base = x.word
  hpair : ∀ x, D x → (A.overlapInput x).1 = treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels
  /-- The inputs realized. -/
  inputs : ShapedInput R → Prop
  inputs_dom : ∀ x, inputs x → D x
  tree_spans : ∀ (x : ShapedInput R) (hx : inputs x),
    ∃ y ∈ Rz.dom [] (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels),
      (phaseAction S Ch c₀).act (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels) y =
        (atomMember S Ch c₀ hW hsplit e he ρ hρ).stateDensity
            (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels)
          (ocast R rfl (hbase x (inputs_dom x hx)).symm (termOf R laws x.tree x.treeLabels)) ∧
      ∃ c : A.L'.K, (c = 0 → (atomMember S Ch c₀ hW hsplit e he ρ hρ).stateDensity
          (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels)
          (ocast R rfl (hbase x (inputs_dom x hx)).symm (termOf R laws x.tree x.treeLabels)) = 0) ∧
        Rz.omega' [] (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels) y =
          c • gradedDensity A.conj' (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels) fun s =>
            listProductValue (spinorListOf (G := A.Γ.gens) A.L' A.sites A.ψ) (A.overlapInput x).1
              (A.overlapInput x).2.1 (wordIdxNats s)
  cap_spans : ∀ (x : ShapedInput R) (hx : inputs x),
    ∃ y ∈ Rz.dom [] (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels),
      (phaseAction S Ch c₀).act (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels) y =
        (atomMember S Ch c₀ hW hsplit e he ρ hρ).costateDensity
            (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels)
          (ocast R (hbase x (inputs_dom x hx)).symm rfl (termOf R laws x.caps x.capLabels)) ∧
      ∃ c : A.L'.K, (c = 0 → (atomMember S Ch c₀ hW hsplit e he ρ hρ).costateDensity
          (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels)
          (ocast R (hbase x (inputs_dom x hx)).symm rfl (termOf R laws x.caps x.capLabels)) = 0) ∧
        Rz.omega' [] (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels) y =
          c • gradedDensity A.conj' (treeSel R.slotAct (R.pieceOfTable sel) x.tree x.treeLabels) fun s =>
            listProductValue (spinorListOf (G := A.Γ.gens) A.L' A.sites A.ψ) (A.overlapInput x).1
              (A.overlapInput x).2.2 (wordIdxNats s)
  /-- The program of the pair. -/
  ov : ∀ {d : ℕ} (_code : R.Perms ↪ Fin d),
    Program (List ExprToken × List (Fin d)) (RawProductPair (pieceSites S.spin S.parity) A.n)
      (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
      (rawProductPairBits (pieceSites S.spin S.parity) A.n)
  hov : ∀ {d : ℕ} (code : R.Perms ↪ Fin d), (∀ a, R.readerCount a ≤ d) →
    ∀ x : ShapedInput R, D x → x.gate → ∀ z : Fin (Expr.arity x.expr) → Fin d,
      Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) →
        (ov code).run (x.expr.tokens, List.ofFn z) = A.overlapInput x

/-- **The realization of the realization condition at the member** (`atomRealizes`), for the tree
format with `v′` of a code. -/
def AtomH4.realizes {hW : W.Laws} {hsplit : W.Split} {e : W.Atom} {he : R.prod e.1 c₀ = e.1}
    {ρ : W.AtomReading Ch.ty S.spin S.parity e} {hρ : ρ.Laws} {D : ShapedInput R → Prop} {A : AtomRecipeData S Ch D}
    (H : AtomH4 S Ch c₀ hW hsplit e he ρ hρ A) {d : ℕ} (code : R.Perms ↪ Fin d) :
    (atomMember S Ch c₀ hW hsplit e he ρ hρ).Realizes A.recipe
      (R.recordTreeEncodingV laws A.recipe code code.injective R.slotAct) :=
  atomRealizes S Ch c₀ hW hsplit e he ρ hρ A.Γ A.L' A.ι A.conj' A.hrd A.hconj A.hfin A.sites A.ψ A.dg A.μ A.hμ A.hdg
    A.overlapInput A.overlapValid D A.overlap_word code H.Rz H.sel H.sel_slot H.hbase H.hpair H.inputs H.inputs_dom
    H.tree_spans H.cap_spans H.ov H.hov

variable (S Ch c₀) in
/-- **The inputs of Lemma 15.24 at a realization and a label** (Section 15): the cut
members, the block idempotents of the atom, the compression of the corner tables given the checking tuples, the
program of the checking entries, the facts of the cut members, of the corner cuts and of the products of the realized
readings, and at the gated read inputs of the label `g`: their coverage by the inputs of the realization and the
physical phase. -/
structure AtomStepInputs (hW : W.Laws) (hsplit : W.Split) (e : W.Atom) (he : R.prod e.1 c₀ = e.1)
    (ρ : W.AtomReading Ch.ty S.spin S.parity e) (hρ : ρ.Laws) {P : PhaseRecipe R laws} {d : ℕ}
    (code : R.Perms ↪ Fin d)
    (Rl : (atomMember S Ch c₀ hW hsplit e he ρ hρ).Realizes P
      (R.recordTreeEncodingV laws P code code.injective R.slotAct)) (g : R.Perms) where
  /-- The cut members. -/
  ms : PhaseComp.CutMembersFn (atomMember S Ch c₀ hW hsplit e he ρ hρ)
  /-- The number of block idempotents, less one. -/
  a' : ℕ
  /-- The block idempotents of the atom. -/
  blockIdem : Fin (a' + 1) → R.Reg → L.K
  hb : PhaseMember.BlockIdems e.1 blockIdem
  hin : ∀ x : ShapedInput R, x.gate → x.IsRead → P.dom x → R.topLabel x.tree x.treeLabels = g → Rl.inputs x
  htab : PhaseComp.CornerTablesFromTuples Rl ms blockIdem
  hchk : PhaseComp.CheckEntriesProgram Rl ms
  hmemF : ∀ (U : List (Fin S.pieces)) (cls : Fin U.length → S.Colour),
    (∀ i j, cls i = cls j → U.get i = U.get j) → (atomMember S Ch c₀ hW hsplit e he ρ hρ).LiveWord U →
    ∀ D : (atomMember S Ch c₀ hW hsplit e he ρ hρ).NMor [] U, D.ω = S.opCoords U (S.classAverageOp U cls) →
      ∀ m ∈ ms U cls D, PhaseComp.CornerState Rl.realization U D m
  hcutF : ∀ (U : List (Fin S.pieces)) (cls : Fin U.length → S.Colour),
    (∀ i j, cls i = cls j → U.get i = U.get j) → (atomMember S Ch c₀ hW hsplit e he ρ hρ).LiveWord U →
    ∀ D : (atomMember S Ch c₀ hW hsplit e he ρ hρ).NMor [] U, D.ω = S.opCoords U (S.classAverageOp U cls) →
      ∀ f : (atomMember S Ch c₀ hW hsplit e he ρ hρ).NMor [] U, f.1 ∈ Rl.realization.dom [] U →
        PhaseComp.CornerState Rl.realization U D (PhaseComp.cornerCut D f).1
  hspanF : ∀ (U : List (Fin S.pieces)) (cls : Fin U.length → S.Colour),
    (∀ i, S.colourLetter (cls i) = U.get i) → (atomMember S Ch c₀ hW hsplit e he ρ hρ).LiveWord U →
    ∀ D : (atomMember S Ch c₀ hW hsplit e he ρ hρ).NMor [] U, D.ω = S.opCoords U (S.classAverageOp U cls) →
      ∀ f : (atomMember S Ch c₀ hW hsplit e he ρ hρ).NMor [] U, f.1 ∈ Rl.realization.dom [] U →
        (PhaseComp.cornerCut D f).1 ∈
          Submodule.span L.K (Set.range fun j : Fin (ms U cls D).length => (ms U cls D)[j])
  hfixF : ∀ (U : List (Fin S.pieces)) (cls : Fin U.length → S.Colour),
    (∀ i j, cls i = cls j → U.get i = U.get j) → (atomMember S Ch c₀ hW hsplit e he ρ hρ).LiveWord U →
    ∀ s s' : WordIdx S.spin U,
    (∀ i j, cls i = cls j → (S.wordFun U s i).val = (S.wordFun U s j).val) →
    (∀ i j, cls i = cls j → (S.wordFun U s' i).val = (S.wordFun U s' j).val) →
    ∀ D : (atomMember S Ch c₀ hW hsplit e he ρ hρ).NMor [] U, D.ω = S.opCoords U (S.classAverageOp U cls) →
      ∀ f : (atomMember S Ch c₀ hW hsplit e he ρ hρ).NMor [] U, f.1 ∈ Rl.realization.dom [] U →
        chkAt s s' (Rl.realization.omega' [] U (PhaseComp.cornerCut D f).1) =
          chkAt s s' (Rl.realization.omega' [] U f.1)
  hωmulF : ∀ (U : List (Fin S.pieces)), (atomMember S Ch c₀ hW hsplit e he ρ hρ).LiveWord U →
    ∀ p q : (atomMember S Ch c₀ hW hsplit e he ρ hρ).NMor [] U, p.1 ∈ Rl.realization.dom [] U →
      q.1 ∈ Rl.realization.dom [] U →
        opOfK (Rl.realization.omega' [] U (PhaseComp.wordProd p q).1) =
          opOfK (Rl.realization.omega' [] U p.1) * opOfK (Rl.realization.omega' [] U q.1)
  hphys : ∀ x : ShapedInput R, x.gate → x.IsRead → R.topLabel x.tree x.treeLabels = g →
    (atomMember S Ch c₀ hW hsplit e he ρ hρ).LiveWord (Rl.pieceWord x) →
    ocut R e.1 (readerWord laws S.reader (Rl.pieceWord x)) ≠ 0 →
    ∀ (sx sy : WordIdx S.spin (Rl.pieceWord x))
      (Dst : (atomMember S Ch c₀ hW hsplit e he ρ hρ).NMor [] (Rl.pieceWord x)),
    Dst.ω = S.opCoords _ (S.classAverageOp _ (S.colourOf (Rl.pieceWord x) sx sy)) →
      ∀ hdx : P.dom x, PhaseComp.PhysicalPhaseAt Rl ms blockIdem x hdx sx sy Dst

variable (S Ch c₀) in
/-- **The parts at a top label at the member of an atom from its phase inputs** (Lemma 15.24): phase data `P`
whose conjugation is that of the record field, the spanning vectors at the member for `P` (a realization of the
tree format with `v′`), the sites read back to the pieces, the inputs of the computation at the label `g` and the
readers at the atom, the atom reading the block after `α_g⁻¹`. The projection onto the pieces
selected through the table of the
realization by a read tree state fixes it cut by the atom (`VerShared.treeSelects_readAll_at`). The parts hold on the
domain of `P`. -/
theorem labelPartsAt_of_atomInputs [Fintype W.Atom] (hW : W.Laws) (hsplit : W.Split) (e : W.Atom)
    (he : R.prod e.1 c₀ = e.1) (ρ : W.AtomReading Ch.ty S.spin S.parity e) (hρ : ρ.Laws) (P : PhaseRecipe R laws)
    (hconj : ∀ c : L.K, P.conj' (P.ι (R.conj c)) = P.ι c) (hconj2 : ∀ c, P.conj' (P.conj' c) = c) {d : ℕ}
    (code : R.Perms ↪ Fin d)
    (Rl : (atomMember S Ch c₀ hW hsplit e he ρ hρ).Realizes P
      (R.recordTreeEncodingV laws P code code.injective R.slotAct))
    (piece : Fin P.sites.types → Fin S.pieces) (hpiece : ∀ a, piece (Rl.siteOf a) = a) (g : R.Perms)
    (Q : AtomStepInputs S Ch c₀ hW hsplit e he ρ hρ code Rl g)
    (hCh : Ch.Laws) (snake : R.Snake) (hrd : ∀ a, rd₀ a = ocut R c₀ (S.reader a)) (hR : W.ReaderLaws rd₀)
    (hc₀ : R.IsCentral c₀) (hc₀i : R.prod c₀ c₀ = c₀)
    (hc₀s : R.star c₀ = c₀) (hpass : ∀ a, ocut R c₀ (S.reader a) = rcut laws c₀ (S.reader a))
    (hreach : ∀ (a : Fin S.pieces) (e : W.Atom), ocut R e.1 (rd₀ a) ≠ 0 → W.reach rd₀ a e ≠ none)
    (hread : ∑ i, R.reading i * (R.slotAction g⁻¹ *ᵥ e.1) i = 1) :
    LabelPartsAtOn R laws P.dom code g := by
  have hsel : ∀ x : ShapedInput R, x.gate → x.IsRead → ∀ hdx : P.dom x, R.topLabel x.tree x.treeLabels = g →
      ocomp laws (pieceProj laws S.reader e.1 (Rl.pieceWord x))
          (ocut R e.1 (ocast R rfl (Rl.pieceWord_base x hdx).symm (termOf R laws x.tree x.treeLabels))) =
        ocut R e.1 (ocast R rfl (Rl.pieceWord_base x hdx).symm (termOf R laws x.tree x.treeLabels)) := by
    intro x _ hr hdx _
    obtain ⟨t₀, ht₀, hx⟩ := hr
    exact S.treeSelects_readAll_at Rl.selAt Rl.selAt_slot e.2.1.1 e.2.2.2.1 (Rl.pieceWord x)
      (Rl.pieceWord_base x hdx) ht₀ x.tree hx x.treeLabels (Rl.pieceWord_sel x hdx)
  exact PhaseComp.labelPartsAtOn_of_realizes code (readerCount_le_of_code code) g Rl
    (physPhaseProgram_atomMember S Ch c₀ hW hsplit e he ρ hρ code Rl Q.ms hconj hconj2
      Q.blockIdem g Q.hin hCh snake hrd hR hc₀ hc₀i hc₀s hpass hreach piece hpiece Q.hb hread hsel
      Q.htab Q.hchk Q.hmemF Q.hcutF Q.hspanF Q.hfixF Q.hωmulF Q.hphys)

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record

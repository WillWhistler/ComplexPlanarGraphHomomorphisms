module

public import SymPlGH.Paper.Section15EntryForm
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomPhaseDataOf

/-!
# The form at every cut (Section 15, the step after Theorem 15.20)

For a labelling that passes the gate and every cut `e`, the projections of the tree map and of the
cap map, cut to their pieces, are read at `e` as scalars times the graded projections of two
products of listed vectors, printed in polynomial time. Here this is proved at every cut below the
cut of the base point: the cut `e₀ = h c₀`, for a scalar letter atom `c₀` read as one.

The inputs of the route at the class corners (`EntryRouteClassInputs`) cover every atom below
`e₀` by a class corner (`cls_cover_root`), with no renumbering of the root. At the class corner the
corner data give a table of stored blocks and the block densities at every atom below it, and from
these the phase data with a realization of the member of that atom whose inputs are all the gated
read inputs of the domain (`exists_atomPhaseData_table`, with no condition on the top label).

* `nonempty_entryRouteClassInputs_atFrames`: the inputs of the route at the class corners exist at
  every record frame of the codes of the verification component;
* `EntryRouteClassInputs.entryForm_atCut`: at every atom `e` below `h c₀` there are shared data, a
  corner passing the readers above `e`, a lawful reading of `e`, phase data on the domain and a
  realization of the member of `e` such that every input of the domain that passes the gate and
  is read has the form of one entry there (`EntryFormAt`);
* `entryForm_everyCut`: the same at every record frame, for every scalar letter atom read as one
  and every cut below it.

The vectors of the two products are those of the phase data at `e`, built from the blocks stored
at the class corner of `e`; there are finitely many cuts, so finitely many lists.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open SymPlGH.Evaluation.Odd.Record
open RecordDatum RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The inputs of the route at the class corners at every record frame of the codes of the
verification component**, with the snake identities and the standard bends of the fused datum. -/
theorem nonempty_entryRouteClassInputs_atFrames {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (N : FrobNewCodes S) (Np : N.Placement) (hN : RNatCodes cell Np)
    {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
    (E : X.ExtendedReaders) {q' : ℕ}
    (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
    (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q')
    (hF : RNatFrameFacts cell Np R' (cell.cellFrameSlot N Cd false cell.lastSlotL)
      (cell.cellFrameSlot N Cd true cell.lastSlotR) X E CL PF) :
    (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.Snake ∧
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.StandardBends ∧
      Nonempty (EntryRouteClassInputs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws) hF.atoms) := by
  obtain ⟨rd, hδ⟩ := hF.readers
  obtain ⟨B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, -⟩ :=
    rnatBentCellsMem C hs finite roots pair S cell N Np hN R' X E rd hδ hF.ownReaders hF.ranked hF.chain_overL
      hF.opening hF.resolution hF.centre hF.available hF.support
  have Bp := B.bentPremisesMem rd hδ hF.available hF.support hMb hV hT hcr hcl hcov hcovr hor hS hP
    (B.cornerDensitiesMem_of rd hδ hF.available hF.support hF.atoms hMb hV hT hcr hcl hS hw)
  exact ⟨X.fusedBend_snakeSys E.srt E.rs E.readerL, hF.bends,
    ⟨(Bp.bentRouteInputsMem rd hδ hF.available hF.support).entryRouteClassInputs rd hδ hF.available
      hF.support⟩⟩

section Cut

variable {p : ℕ} {Pp : Presentation p p} {Rp : ResiduePalette Pp} {D : FramedProductData Pp Rp} {period : ℕ}

/-- **The form of one entry at a cut below the cut of the base point**: for a scalar letter atom
`c₀` of the whole lifts of the cell, read as one, and an atom `e` below `h c₀`, there are shared
data `S`, a corner `K` passing the readers above `e`, a lawful reading of `e`, phase data `P` whose
domain is that of the route and a realization of the member of `e`, such that every input of the
domain that passes the gate and is read has the form of one entry through it. -/
theorem EntryRouteClassInputs.entryForm_atCut {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    {c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K}
    (hc₀ : ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) (e : (WireCell.lifts A.C).Atom)
    (he : (I.datum.adjoinWire A.W).prod e.1
      ((I.datum.adjoinWire A.W).prod (I.datum.adjoinWire A.W).root c₀) = e.1)
    {d : ℕ} (code : (I.datum.adjoinWire A.W).Perms ↪ Fin d) :
    ∃ (S : VerShared (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW))
      (K : (WireCell.lifts A.C).PassingCorner S) (hK : (I.datum.adjoinWire A.W).prod e.1 K.c = e.1)
      (ρ : (WireCell.lifts A.C).AtomReading K.Ch.ty S.spin S.parity e) (hρ : ρ.Laws)
      (P : PhaseRecipe (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW))
      (Rl : (atomMember S K.Ch K.c (WireCell.lifts_laws A.hC)
          ((WireCell.lifts A.C).split (WireCell.lifts_laws A.hC)
            fun a h => (wire_atom_split I A.W A.hW hatoms a h).1) e hK ρ hρ).Realizes P
        ((I.datum.adjoinWire A.W).recordTreeEncodingV (adjoinWire_laws I.laws A.hW) P code code.injective
          (I.datum.adjoinWire A.W).slotAct)),
      P.dom = wembLetterDom A.W I.laws ∧
        ∀ x : ShapedInput (I.datum.adjoinWire A.W), x.gate → x.IsRead → P.dom x → EntryFormAt Rl x := by
  classical
  have : Fintype (WireCell.lifts A.C).Atom := have := (WireCell.lifts A.C).finite_atom; Fintype.ofFinite _
  obtain ⟨c, hcls, hce⟩ := A.cls_cover_root c₀ hc₀ hζ e he
  let CD := (A.nonempty_cornerData hc₀ hζ hcls).some
  let K := (A.corner c₀ hc₀ hζ c hcls).cornerCell (A.cls_central hcls) (A.cls_idem hcls) (A.cls_star hcls)
    (A.cls_readers hcls) (A.cls_closed hcls) CD.par CD.ρT CD.hρT CD.T CD.hS e hce
  obtain ⟨P, Rl, -, h1, -, -, -, h5⟩ := exists_atomPhaseData_table K.hcl K.top K.finite K.hX K.hA
    (WireCell.lifts_laws A.hC)
    ((WireCell.lifts A.C).split (WireCell.lifts_laws A.hC) fun a h => (wire_atom_split I A.W A.hW hatoms a h).1)
    K.T K.hρT e K.hK (K.hFb e K.hK) (fun b _ => K.hTS b) K.ha (K.hden e K.hK) (fun _ => True) code
  exact ⟨K.S, K.K, K.hK, K.ρT e, K.hρT e (K.hFb e K.hK), P, Rl, h1,
    fun x hg hr hd => entryFormAt_of_inputs Rl x (h5 x hg hr (h1 ▸ hd) trivial)⟩

end Cut

/-- **The form at every cut** (Section 15, the step after Theorem 15.20): at every record frame of
the codes of the verification component, the fused record inputs `I` have inputs `A` of the route
at the class corners, there is a scalar letter atom of the whole lifts of their cell read as one,
and for every such atom `c₀` and every cut `e` below `h c₀` there are shared data, a corner passing
the readers above `e`, a lawful reading of `e`, phase data on the domain of the route and a
realization of the member of `e`, through which every gated read input of the domain has the form
of one entry. -/
theorem entryForm_everyCut {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (N : FrobNewCodes S) (Np : N.Placement) (hN : RNatCodes cell Np)
    {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
    (E : X.ExtendedReaders) {q' : ℕ}
    (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
    (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q')
    (hF : RNatFrameFacts cell Np R' (cell.cellFrameSlot N Cd false cell.lastSlotL)
      (cell.cellFrameSlot N Cd true cell.lastSlotR) X E CL PF) :
    let I := X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws
    ∃ A : EntryRouteClassInputs I hF.atoms,
      (∃ c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K,
        ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ ∧
          ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) ∧
      ∀ (c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K)
        (_ : ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
        (_ : ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) (e : (WireCell.lifts A.C).Atom)
        (_ : (I.datum.adjoinWire A.W).prod e.1
          ((I.datum.adjoinWire A.W).prod (I.datum.adjoinWire A.W).root c₀) = e.1)
        {d : ℕ} (code : (I.datum.adjoinWire A.W).Perms ↪ Fin d),
        ∃ (S : VerShared (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW))
          (K : (WireCell.lifts A.C).PassingCorner S) (hK : (I.datum.adjoinWire A.W).prod e.1 K.c = e.1)
          (ρ : (WireCell.lifts A.C).AtomReading K.Ch.ty S.spin S.parity e) (hρ : ρ.Laws)
          (P : PhaseRecipe (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW))
          (Rl : (atomMember S K.Ch K.c (WireCell.lifts_laws A.hC)
              ((WireCell.lifts A.C).split (WireCell.lifts_laws A.hC)
                fun a h => (wire_atom_split I A.W A.hW hF.atoms a h).1) e hK ρ hρ).Realizes P
            ((I.datum.adjoinWire A.W).recordTreeEncodingV (adjoinWire_laws I.laws A.hW) P code code.injective
              (I.datum.adjoinWire A.W).slotAct)),
          P.dom = wembLetterDom A.W I.laws ∧
            ∀ x : ShapedInput (I.datum.adjoinWire A.W), x.gate → x.IsRead → P.dom x → EntryFormAt Rl x := by
  intro I
  obtain ⟨-, -, ⟨A⟩⟩ := nonempty_entryRouteClassInputs_atFrames C hs finite roots pair S cell N Np hN R' X E CL PF hF
  exact ⟨A, exists_scalarLetterAtom_reads (W := WireCell.lifts A.C) (WireCell.lifts_laws A.hC) (Set.range wemb),
    fun c₀ hc₀ hζ e he _ code => EntryRouteClassInputs.entryForm_atCut A hc₀ hζ e he code⟩

end SymPlGH.Paper.EntryForm

module

public import SymPlGH.Paper.Section15EntryFormAllCuts
public import SymPlGH.Paper.Section15TwistTable
public import SymPlGH.Paper.Section15RelabelProgram
public import SymPlGH.Paper.Section15TwistDensity
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotPartsInput

/-!
# The form of one entry at every cut, in coordinates transported by a slot move

A cut `e ≤ h` that does not lie below the atom `c₀` read as one is the slot translate
`e = α_g e'` of an atom `e'` below `c₀` (`EntryRouteClassInputs.exists_slot_cut`). The slot move
`g⁻¹` carries every input to the input with its labels moved (`ShapedInput.moved`): the slot
labels conjugated, the reader slots moved. The moved input passes the gate, is read and lies in the
domain of the route when the input does, and its tree term and cap term are the moved terms
(`termOf_movedLabels`); a cut by `e'` is carried by `α_g` to the cut by `e`. So the projections of
the tree map and of the cap map, cut by `e`, are the moves by `α_g` of those of the moved input cut
by `e'`, where the form of one entry holds.

* `ocut_termOf_moved`, `ocut_oadj_termOf_moved`: the cut terms at `e = α_g e'` are the moved cut
  terms of the moved input at `e'`;
* `EntryRouteClassInputs.TransportedForm`, `EntryRouteClassInputs.entryForm_transported_oneList`: the
  form of one entry at every cut, with one finite list for all cuts;
* `entryForm_everyCut_transported`: the same at every record frame of the codes of the verification
  component.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record
open RecordDatum RecordDatum.WholeLifts VerificationInput
open PlanarCounting.Statement (ExactFieldPresentation)


section Terms

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The tree term cut by `α_g e'` is the move by `α_g` of the tree term of the input moved by
`g⁻¹`, cut by `e'`.** -/
theorem ocut_termOf_moved (g : R.Perms) (z : R.Reg → L.K) (x : ShapedInput R) :
    ocut R (R.slotAction g *ᵥ z) (Record.termOf R laws x.tree x.treeLabels) =
      R.moveRef g (ocut R z (Record.termOf R laws (x.moved g⁻¹).tree (x.moved g⁻¹).treeLabels)) := by
  show _ = R.moveRef g (ocut R z (Record.termOf R laws x.tree (movedLabels g⁻¹ x.tree x.treeLabels)))
  rw [moveRef_ocut laws, show Record.termOf R laws x.tree (movedLabels g⁻¹ x.tree x.treeLabels) =
      R.moveRef g⁻¹ (Record.termOf R laws x.tree x.treeLabels) from R.termOf_movedLabels laws g⁻¹ x.tree x.treeLabels,
    moveRef_moveRef laws, mul_inv_cancel, moveRef_one laws]

/-- **The adjoint of the cap term cut by `α_g e'` is the move by `α_g` of that of the input moved
by `g⁻¹`, cut by `e'`.** -/
theorem ocut_oadj_termOf_moved (g : R.Perms) (z : R.Reg → L.K) (x : ShapedInput R) :
    ocut R (R.slotAction g *ᵥ z) (oadj laws (Record.termOf R laws x.caps x.capLabels)) =
      R.moveRef g (ocut R z (oadj laws (Record.termOf R laws (x.moved g⁻¹).caps (x.moved g⁻¹).capLabels))) := by
  show _ = R.moveRef g (ocut R z (oadj laws (Record.termOf R laws x.caps (movedLabels g⁻¹ x.caps x.capLabels))))
  rw [moveRef_ocut laws, moveRef_oadj laws, show Record.termOf R laws x.caps (movedLabels g⁻¹ x.caps x.capLabels) =
      R.moveRef g⁻¹ (Record.termOf R laws x.caps x.capLabels) from R.termOf_movedLabels laws g⁻¹ x.caps x.capLabels,
    moveRef_moveRef laws, mul_inv_cancel,
    moveRef_one laws]

end Terms

variable {p : ℕ} {Pp : Presentation p p} {Rp : ResiduePalette Pp} {D : FramedProductData Pp Rp} {period : ℕ}

/-- **The form of one entry at every cut, in transported coordinates, with one finite list**
(Theorem 15.20), for inputs `A` of the route at the class corners, an atom `c₀` of the scalars
passing the embedded letters and codes of the slot permutations: there is one finite family `vec`
of vectors such that every atom `e` of the scalars, in particular every cut `e ≤ h`, is the slot
translate `e = α_g e'` of an atom `e'` below `c₀` read as one, at which there are shared data, a
corner passing the readers above `e'`, a lawful reading of `e'`, phase data on the domain of the
route, every vector of whose list is a member of the family, and a realization of the member of
`e'`, such that for every input `x` of the domain that passes the gate and is read:
* the input moved by `g⁻¹` has the form of one entry through the realization;
* its pair is printed from the token word and the codes of the labels of `x`, by the program moving
  the labels followed by the program of the realization;
* the tree term of `x` and the adjoint of its cap term, cut by `e`, are the slot twists by `g` of
  those of the moved input cut by `e'`;
* at the member of `e` over the shared data moved by `g`, for any charts, corner and lawful reading
  of `e`, the tree density and the cap density of `x` are the slot twists by `g` of those of the
  moved input at the member of `e'`.
So the signed coordinates at `e` are those at `e'` composed with the twist by `g⁻¹`: the reading at
`e` is the reading at `e'` after `α_g⁻¹`, and the coordinates at the cuts reached from `e` along the
pieces are those induced from `e`. -/
def EntryRouteClassInputs.TransportedForm {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    (c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K) {d : ℕ} (code : (I.datum.adjoinWire A.W).Perms ↪ Fin d) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (vec : ι → List ℕ → ℂ),
    ∀ e : (WireCell.lifts A.C).Atom,
      ∃ (g : (I.datum.adjoinWire A.W).Perms) (e' : (WireCell.lifts A.C).Atom),
        (I.datum.adjoinWire A.W).prod e'.1 c₀ = e'.1 ∧
        ∑ i, (I.datum.adjoinWire A.W).reading i * e'.1 i = 1 ∧
        e.1 = (I.datum.adjoinWire A.W).slotAction g *ᵥ e'.1 ∧
        ∃ (S : VerShared (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW))
          (K : (WireCell.lifts A.C).PassingCorner S) (hK : (I.datum.adjoinWire A.W).prod e'.1 K.c = e'.1)
          (ρ : (WireCell.lifts A.C).AtomReading K.Ch.ty S.spin S.parity e') (hρ : ρ.Laws)
          (P : PhaseRecipe (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW))
          (Rl : (atomMember S K.Ch K.c (WireCell.lifts_laws A.hC)
              ((WireCell.lifts A.C).split (WireCell.lifts_laws A.hC)
                fun a h => (wire_atom_split I A.W A.hW hatoms a h).1) e' hK ρ hρ).Realizes P
            ((I.datum.adjoinWire A.W).recordTreeEncodingV (adjoinWire_laws I.laws A.hW) P code code.injective
              (I.datum.adjoinWire A.W).slotAct)),
          P.dom = wembLetterDom A.W I.laws ∧
          (∀ i : Fin P.spinors.size, ∃ j : ι, ∀ l, P.L'.complexEmbedding (P.spinors.coeff i l) = vec j l) ∧
          ∀ x : ShapedInput (I.datum.adjoinWire A.W), x.gate → x.IsRead → P.dom x →
            EntryFormAt Rl (x.moved g⁻¹) ∧
            (∀ {d' : ℕ} (code' : (I.datum.adjoinWire A.W).Perms ↪ Fin d'),
              (∀ a, (I.datum.adjoinWire A.W).readerCount a ≤ d') →
              ∀ z : Fin (Expr.arity x.expr) → Fin d', Expr.decode code' x.expr (List.ofFn z) = some (x.labels, []) →
                ((Rl.overlapProgram code').comp (movedLabelsProgram code' g⁻¹)).run (x.expr.tokens, List.ofFn z) =
                  P.overlapInput (x.moved g⁻¹)) ∧
            ocut (I.datum.adjoinWire A.W) e.1 (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW)
                x.tree x.treeLabels) =
              otwist (adjoinWire_laws I.laws A.hW) g (ocut (I.datum.adjoinWire A.W) e'.1
                (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW)
                  (x.moved g⁻¹).tree (x.moved g⁻¹).treeLabels)) ∧
            ocut (I.datum.adjoinWire A.W) e.1 (oadj (adjoinWire_laws I.laws A.hW)
                (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.caps x.capLabels)) =
              otwist (adjoinWire_laws I.laws A.hW) g (ocut (I.datum.adjoinWire A.W) e'.1
                (oadj (adjoinWire_laws I.laws A.hW) (Record.termOf (I.datum.adjoinWire A.W)
                  (adjoinWire_laws I.laws A.hW) (x.moved g⁻¹).caps (x.moved g⁻¹).capLabels))) ∧
            ∀ {rd₁ : (I.datum.adjoinWire A.W).PieceReaders (S.slotTwist g).base}
              (Ch' : (WireCell.lifts A.C).LocalCharts rd₁) (c₁ : (I.datum.adjoinWire A.W).Reg → I.L.K)
              (he : (I.datum.adjoinWire A.W).prod e.1 c₁ = e.1)
              (ρe : (WireCell.lifts A.C).AtomReading Ch'.ty (S.slotTwist g).spin (S.slotTwist g).parity e)
              (hρe : ρe.Laws) (U : List (Fin S.pieces)) (hU : U.map S.base = x.word),
              (atomMember (S.slotTwist g) Ch' c₁ (WireCell.lifts_laws A.hC)
                  ((WireCell.lifts A.C).split (WireCell.lifts_laws A.hC)
                    fun a h => (wire_atom_split I A.W A.hW hatoms a h).1) e he ρe hρe).stateDensity U
                  (ocast (I.datum.adjoinWire A.W) rfl hU.symm (Record.termOf (I.datum.adjoinWire A.W)
                    (adjoinWire_laws I.laws A.hW) x.tree x.treeLabels)) =
                otwist (adjoinWire_laws I.laws A.hW) g ((atomMember S K.Ch K.c (WireCell.lifts_laws A.hC)
                  ((WireCell.lifts A.C).split (WireCell.lifts_laws A.hC)
                    fun a h => (wire_atom_split I A.W A.hW hatoms a h).1) e' hK ρ hρ).stateDensity U
                  (ocast (I.datum.adjoinWire A.W) rfl hU.symm (Record.termOf (I.datum.adjoinWire A.W)
                    (adjoinWire_laws I.laws A.hW) (x.moved g⁻¹).tree (x.moved g⁻¹).treeLabels))) ∧
              (atomMember (S.slotTwist g) Ch' c₁ (WireCell.lifts_laws A.hC)
                  ((WireCell.lifts A.C).split (WireCell.lifts_laws A.hC)
                    fun a h => (wire_atom_split I A.W A.hW hatoms a h).1) e he ρe hρe).costateDensity U
                  (ocast (I.datum.adjoinWire A.W) hU.symm rfl (Record.termOf (I.datum.adjoinWire A.W)
                    (adjoinWire_laws I.laws A.hW) x.caps x.capLabels)) =
                otwist (adjoinWire_laws I.laws A.hW) g ((atomMember S K.Ch K.c (WireCell.lifts_laws A.hC)
                  ((WireCell.lifts A.C).split (WireCell.lifts_laws A.hC)
                    fun a h => (wire_atom_split I A.W A.hW hatoms a h).1) e' hK ρ hρ).costateDensity U
                  (ocast (I.datum.adjoinWire A.W) hU.symm rfl (Record.termOf (I.datum.adjoinWire A.W)
                    (adjoinWire_laws I.laws A.hW) (x.moved g⁻¹).caps (x.moved g⁻¹).capLabels)))

/-- **The form of one entry at every cut, in transported coordinates, with one finite list**
(Theorem 15.20): `EntryRouteClassInputs.TransportedForm` holds at every atom `c₀` of the scalars
passing the embedded letters read as one. -/
theorem EntryRouteClassInputs.entryForm_transported_oneList {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    {c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K}
    (hc₀ : ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1)
    {d : ℕ} (code : (I.datum.adjoinWire A.W).Perms ↪ Fin d) : EntryRouteClassInputs.TransportedForm A c₀ code := by
  have h := fun e : AtomsBelow (WireCell.lifts A.C) c₀ =>
    EntryRouteClassInputs.entryForm_belowCorner A hc₀ hζ e.1 e.2 code
  choose S K hK ρ hρ P Rl hdom hform using h
  have : Finite (WireCell.lifts A.C).Atom := (WireCell.lifts A.C).finite_atom
  refine ⟨Σ e : AtomsBelow (WireCell.lifts A.C) c₀, Fin (P e).spinors.size, inferInstance,
    fun j l => (P j.1).L'.complexEmbedding ((P j.1).spinors.coeff j.2 l), fun e => ?_⟩
  obtain ⟨g, e', he'c, he'r, hee⟩ := EntryRouteClassInputs.exists_slot_cut A hc₀ hζ e
  let b : AtomsBelow (WireCell.lifts A.C) c₀ := ⟨e', he'c⟩
  refine ⟨g, e', he'c, he'r, hee, S b, K b, hK b, ρ b, hρ b, P b, Rl b, hdom b,
    fun i => ⟨⟨b, i⟩, fun _ => rfl⟩, fun x hg hr hd => ?_⟩
  have hgm := (ShapedInput.gate_moved g⁻¹ x).2 hg
  have hF : EntryFormAt (Rl b) (x.moved g⁻¹) := by
    refine hform b _ hgm ((ShapedInput.isRead_moved g⁻¹ x).2 hr) ?_
    rw [hdom b] at hd ⊢
    exact (wembLetterDom_moved I.laws g⁻¹ x).2 hd
  refine ⟨hF, fun code' hr' z hz => ?_, ?_, ?_, fun Ch' c₁ he ρe hρe U hU => ⟨?_, ?_⟩⟩
  · obtain ⟨z', hrun, hz'⟩ := movedLabelsProgram_input code' hr' g⁻¹ x z hz
    rw [Program.comp_run, hrun]
    exact hF.2.2.2 code' hr' hgm z' hz'
  · rw [hee]
    refine (ocut_termOf_moved (adjoinWire_laws I.laws A.hW) g e'.1 x).trans
      (otwist_eq_moveRef (adjoinWire_laws I.laws A.hW) g
        (leftLinear_ocut_central (adjoinWire_laws I.laws A.hW) e'.2.1.1 ?_)).symm
    exact (I.datum.adjoinWire A.W).term_leftLinear (adjoinWire_laws I.laws A.hW) (x.moved g⁻¹).tree
      (x.moved g⁻¹).treeLabels
  · rw [hee]
    exact (ocut_oadj_termOf_moved (adjoinWire_laws I.laws A.hW) g e'.1 x).trans
      (otwist_eq_moveRef (adjoinWire_laws I.laws A.hW) g (leftLinear_ocut_central (adjoinWire_laws I.laws A.hW)
        e'.2.1.1 (leftLinear_oadj (adjoinWire_laws I.laws A.hW) _))).symm
  · exact atomMember_stateDensity_moved _ _ (S b) g (K b).Ch Ch' (K b).c c₁ hee he (hK b) ρe hρe (ρ b) (hρ b) x U hU
  · exact atomMember_costateDensity_moved _ _ (S b) g (K b).Ch Ch' (K b).c c₁ hee he (hK b) ρe hρe (ρ b) (hρ b)
      x U hU

/-- **Theorem 15.20 at every cut, with one finite list**: at every record frame of the codes of the
verification component, the fused record inputs `I` have inputs `A` of the route at the class
corners and an atom `c₀` of the scalars passing the embedded letters read as one, and at every such
atom the form of one entry holds at every cut in transported coordinates, with one finite list
(`EntryRouteClassInputs.TransportedForm`). -/
theorem entryForm_everyCut_transported {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (N : FrobNewCodes S) (Np : N.Placement) (hN : RNatCodes cell Np)
    {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (SymPlGH.Even.Record.pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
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
      ∀ (c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K),
        ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ →
        ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1 →
        ∀ {d : ℕ} (code : (I.datum.adjoinWire A.W).Perms ↪ Fin d), EntryRouteClassInputs.TransportedForm A c₀ code := by
  intro I
  obtain ⟨-, -, ⟨A⟩⟩ := nonempty_entryRouteClassInputs_atFrames C hs finite roots pair S cell N Np hN R' X E CL PF hF
  exact ⟨A, exists_scalarLetterAtom_reads (W := WireCell.lifts A.C) (WireCell.lifts_laws A.hC) (Set.range wemb),
    fun c₀ hc₀ hζ _ code => EntryRouteClassInputs.entryForm_transported_oneList A hc₀ hζ code⟩

end SymPlGH.Paper.EntryForm

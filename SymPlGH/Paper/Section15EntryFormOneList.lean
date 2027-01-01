module

public import SymPlGH.Paper.Section15EntryFormEveryCut

/-!
# One finite list for all cuts, and the cuts below the base point

The form at every cut (`EntryRouteClassInputs.entryForm_atCut`) gives, at each cut `e` below
`h c₀`, phase data whose products are drawn from a list of block vectors of their own. There are
finitely many cuts, so the union of these lists is one finite list:

* `EntryRouteClassInputs.entryForm_oneList`: there is one finite family of vectors such that at
  every cut `e` below `h c₀` the form of one entry holds through phase data every vector of whose
  list is a member of the family (read in the complex numbers). The pair of an input is printed at
  `e` in the indices of the list of `e`, and the index `i` there is the member `(e, i)` of the
  family.

The cuts: an atom of the whole lifts is a minimal nonzero self-adjoint idempotent of the scalar
algebra, the central elements whose two actions agree on the lift of every whole type.

* `atom_below_rootCut_iff`: an atom lies below `h c₀` exactly when it lies below the root `h` and
  below `c₀`;
* `EntryRouteClassInputs.sum_atoms_rootCut`: finitely many of the atoms below `h c₀` sum to `h c₀`.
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
open RecordDatum RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

section Cuts

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {W : R.WholeLifts laws}

/-- **The atoms below `h c₀`** are the atoms below the root `h` and below `c₀`, for a central
idempotent `c₀`. -/
theorem atom_below_rootCut_iff {c₀ : R.Reg → L.K} (hcC : R.IsCentral c₀) (hcc : R.prod c₀ c₀ = c₀)
    (e : W.Atom) :
    R.prod e.1 (R.prod R.root c₀) = e.1 ↔ R.prod e.1 R.root = e.1 ∧ R.prod e.1 c₀ = e.1 := by
  constructor
  · intro h
    have hcr : R.prod (R.prod R.root c₀) R.root = R.prod R.root c₀ := by
      rw [R.prod_assoc laws, prod_comm_of_central hcC R.root, ← R.prod_assoc laws, laws.root_idem]
    have hc : R.prod (R.prod R.root c₀) c₀ = R.prod R.root c₀ := by
      rw [R.prod_assoc laws, hcc]
    constructor
    · calc R.prod e.1 R.root = R.prod (R.prod e.1 (R.prod R.root c₀)) R.root := by rw [h]
        _ = e.1 := by rw [R.prod_assoc laws, hcr, h]
    · calc R.prod e.1 c₀ = R.prod (R.prod e.1 (R.prod R.root c₀)) c₀ := by rw [h]
        _ = e.1 := by rw [R.prod_assoc laws, hc, h]
  · rintro ⟨h₁, h₂⟩
    rw [← R.prod_assoc laws, h₁, h₂]

end Cuts

variable {p : ℕ} {Pp : Presentation p p} {Rp : ResiduePalette Pp} {D : FramedProductData Pp Rp} {period : ℕ}

/-- **The atoms below `h c₀` sum to `h c₀`**: for a scalar letter atom `c₀` read as one, finitely
many atoms of the whole lifts of the cell below `h c₀` have the sum `h c₀`. -/
theorem EntryRouteClassInputs.sum_atoms_rootCut {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    {c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K}
    (hc₀ : ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
    (hS : (WireCell.lifts A.C).Scalar ((I.datum.adjoinWire A.W).prod (I.datum.adjoinWire A.W).root c₀)) :
    ∃ T : Finset {e : (WireCell.lifts A.C).Atom //
        (I.datum.adjoinWire A.W).prod e.1 ((I.datum.adjoinWire A.W).prod (I.datum.adjoinWire A.W).root c₀) = e.1},
      (I.datum.adjoinWire A.W).prod (I.datum.adjoinWire A.W).root c₀ = ∑ a ∈ T, a.1.1 := by
  have hcC : (I.datum.adjoinWire A.W).IsCentral c₀ := LetterAlgebra.IsAtom.isCentral hc₀
  have hcc : (I.datum.adjoinWire A.W).prod c₀ c₀ = c₀ := LetterAlgebra.IsAtom.idem hc₀
  obtain ⟨heC, hee, -⟩ := prod_root_cut (adjoinWire_laws I.laws A.hW) hcC hcc
  exact exists_sum_atomsBelow hS (star_eq_of_centralIdem (adjoinWire_laws I.laws A.hW) heC hee) hee

/-- **One finite list for all cuts** (the form at every cut, with one list): for a scalar letter
atom `c₀` read as one, there is one finite family `vec` of vectors such that at every cut `e`
below `h c₀` there are shared data, a corner passing the readers above `e`, a lawful reading of
`e`, phase data on the domain of the route and a realization of the member of `e` through which
every gated read input of the domain has the form of one entry, every vector of the list of the
phase data being a member of the family. -/
theorem EntryRouteClassInputs.entryForm_oneList {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    {c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K}
    (hc₀ : ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1)
    {d : ℕ} (code : (I.datum.adjoinWire A.W).Perms ↪ Fin d) :
    ∃ (ι : Type) (_ : Finite ι) (vec : ι → List ℕ → ℂ),
      ∀ (e : (WireCell.lifts A.C).Atom)
        (_he : (I.datum.adjoinWire A.W).prod e.1
          ((I.datum.adjoinWire A.W).prod (I.datum.adjoinWire A.W).root c₀) = e.1),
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
            (∀ x : ShapedInput (I.datum.adjoinWire A.W), x.gate → x.IsRead → P.dom x → EntryFormAt Rl x) ∧
            ∀ i : Fin P.spinors.size, ∃ j : ι, ∀ l, P.L'.complexEmbedding (P.spinors.coeff i l) = vec j l := by
  have h := fun e : AtomsBelow (WireCell.lifts A.C)
      ((I.datum.adjoinWire A.W).prod (I.datum.adjoinWire A.W).root c₀) =>
    EntryRouteClassInputs.entryForm_atCut A hc₀ hζ e.1 e.2 code
  choose S K hK ρ hρ P Rl hdom hform using h
  have : Finite (WireCell.lifts A.C).Atom := (WireCell.lifts A.C).finite_atom
  refine ⟨Σ e : AtomsBelow (WireCell.lifts A.C)
      ((I.datum.adjoinWire A.W).prod (I.datum.adjoinWire A.W).root c₀), Fin (P e).spinors.size,
    inferInstance, fun j l => (P j.1).L'.complexEmbedding ((P j.1).spinors.coeff j.2 l), fun e he => ?_⟩
  let e' : AtomsBelow (WireCell.lifts A.C) ((I.datum.adjoinWire A.W).prod (I.datum.adjoinWire A.W).root c₀) :=
    ⟨e, he⟩
  exact ⟨S e', K e', hK e', ρ e', hρ e', P e', Rl e', hdom e', hform e', fun i => ⟨⟨e', i⟩, fun _ => rfl⟩⟩

end SymPlGH.Paper.EntryForm

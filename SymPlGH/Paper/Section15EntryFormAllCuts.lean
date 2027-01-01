module

public import SymPlGH.Paper.Section15EntryFormBesideBase
public import SymPlGH.Paper.Section15SlotTransitive

/-!
# The form of one entry at every cut (Section 15, Theorem 15.20)

The slot moves are transitive on the atoms of the scalars of the whole lifts
(`WholeLifts.exists_slot_reads`). So:

* `EntryRouteClassInputs.entryForm_belowCorner`: at every atom `e` below the atom `c₀` read as one
  (not only below `h c₀`), the form of one entry holds through a realization of the member of `e`:
  `e` is covered by a class corner through the slot move carrying it to an atom read as one;
* `EntryRouteClassInputs.exists_slot_cut`: every atom `e` of the scalars, in particular every cut
  `e ≤ h`, is the slot translate `α_g e'` of an atom `e'` below `c₀` read as one, at which the form
  of one entry holds.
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

variable {p : ℕ} {Pp : Presentation p p} {Rp : ResiduePalette Pp} {D : FramedProductData Pp Rp} {period : ℕ}

/-- Every slot move lies in the slot group of the whole lifts of the cell of the route. -/
theorem EntryRouteClassInputs.mem_slotGroup {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    (g : (I.datum.adjoinWire A.W).Perms) : g ∈ (WireCell.lifts A.C).slotGroup := by
  show g ∈ A.C.slotGroup
  rw [A.hslot]
  exact Subgroup.mem_top g

/-- **The form of one entry at every atom below the atom `c₀` read as one**: for an atom `c₀` of the
scalars passing the embedded letters read as one and every atom `e` below it, there are shared data,
a corner passing the readers above `e`, a lawful reading of `e`, phase data on the domain of the
route and a realization of the member of `e`, through which every gated read input of the domain
has the form of one entry. -/
theorem EntryRouteClassInputs.entryForm_belowCorner {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    {c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K}
    (hc₀ : ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) (e : (WireCell.lifts A.C).Atom)
    (he : (I.datum.adjoinWire A.W).prod e.1 c₀ = e.1)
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
  obtain ⟨g, hg⟩ := EntryForm.WholeLifts.exists_slot_reads (WireCell.lifts_laws A.hC) (EntryRouteClassInputs.mem_slotGroup A) e
  have hg' : ∑ i, (I.datum.adjoinWire A.W).reading i *
      ((I.datum.adjoinWire A.W).slotAction g⁻¹⁻¹ *ᵥ e.1) i = 1 := by rw [inv_inv]; exact hg
  obtain ⟨c, hcls, hce⟩ := A.cls_cover c₀ hc₀ hζ e he g⁻¹ hg'
  let CD := (A.nonempty_cornerData hc₀ hζ hcls).some
  let K := (A.corner c₀ hc₀ hζ c hcls).cornerCell (A.cls_central hcls) (A.cls_idem hcls) (A.cls_star hcls)
    (A.cls_readers hcls) (A.cls_closed hcls) CD.par CD.ρT CD.hρT CD.T CD.hS e hce
  obtain ⟨P, Rl, -, h1, -, -, -, h5⟩ := exists_atomPhaseData_table K.hcl K.top K.finite K.hX K.hA
    (WireCell.lifts_laws A.hC)
    ((WireCell.lifts A.C).split (WireCell.lifts_laws A.hC) fun a h => (wire_atom_split I A.W A.hW hatoms a h).1)
    K.T K.hρT e K.hK (K.hFb e K.hK) (fun b _ => K.hTS b) K.ha (K.hden e K.hK) (fun _ => True) code
  exact ⟨K.S, K.K, K.hK, K.ρT e, K.hρT e (K.hFb e K.hK), P, Rl, h1,
    fun x hg hr hd => entryFormAt_of_inputs Rl x (h5 x hg hr (h1 ▸ hd) trivial)⟩

/-- **Every atom of the scalars is a slot translate of an atom below `c₀` read as one**, in
particular every cut `e ≤ h`: `e = α_g e'` with `e'` below the atom `c₀` read as one. -/
theorem EntryRouteClassInputs.exists_slot_cut {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    {c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K}
    (hc₀ : ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) (e : (WireCell.lifts A.C).Atom) :
    ∃ (g : (I.datum.adjoinWire A.W).Perms) (e' : (WireCell.lifts A.C).Atom),
      (I.datum.adjoinWire A.W).prod e'.1 c₀ = e'.1 ∧ ∑ i, (I.datum.adjoinWire A.W).reading i * e'.1 i = 1 ∧
        e.1 = (I.datum.adjoinWire A.W).slotAction g *ᵥ e'.1 :=
  EntryForm.WholeLifts.exists_slot_below (WireCell.lifts_laws A.hC) (EntryRouteClassInputs.mem_slotGroup A) hc₀ hζ e

end SymPlGH.Paper.EntryForm

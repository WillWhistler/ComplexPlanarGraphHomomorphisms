module

public import SymPlGH.Paper.Section15EntryFormEveryCut

/-!
# The form of one entry at every cut (Section 15, Theorem 15.20)

The inputs at an atom of the whole lifts of a cell (`EntryCornerCell`) give, at that atom, shared data, a corner
passing their readers above it, a lawful reading of the atom, phase data on the images of the shaped inputs with
natural letter caps and a realization of the member of the atom, through which every gated read input of the domain
has the form of one entry (`EntryCornerCell.exists_entryForm`).

At the inputs of the route at the class corners, the atom read as one below a scalar letter atom read as one carries
such inputs (`EntryRouteClassInputs.cellAtReads`): it lies below the class corner of its own class.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Odd.Record
open RecordDatum RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

section Cell

variable {p : ℕ} {Pp : Presentation p p} {Rp : ResiduePalette Pp} {D : FramedProductData Pp Rp} {period : ℕ}
  {I : OddRecordInputs D period} {W : I.datum.WireLetters} {hW : W.Laws}
  {C : WireCell (adjoinWire_laws I.laws hW)} {hC : C.Laws}
  {hmin : ∀ a, (I.datum.adjoinWire W).IsAtomIdem a →
    (I.datum.adjoinWire W).MinimalCentral a ∧ (I.datum.adjoinWire W).star a = a}

/-- **The form of one entry from the inputs at an atom**: shared data `S`, a corner `K` passing their readers above
the atom `e`, a lawful reading of `e`, phase data `P` on the images of the shaped inputs with natural letter caps and
a realization of the member of `e`, through which every gated read input of the domain has the form of one entry. -/
theorem EntryCornerCell.exists_entryForm {e : (WireCell.lifts C).Atom} (K : EntryCornerCell I W hW C hC hmin e)
    {d : ℕ} (code : (I.datum.adjoinWire W).Perms ↪ Fin d) :
    ∃ (S : VerShared (I.datum.adjoinWire W) (adjoinWire_laws I.laws hW))
      (K' : (WireCell.lifts C).PassingCorner S) (hK : (I.datum.adjoinWire W).prod e.1 K'.c = e.1)
      (ρ : (WireCell.lifts C).AtomReading K'.Ch.ty S.spin S.parity e) (hρ : ρ.Laws)
      (P : PhaseRecipe (I.datum.adjoinWire W) (adjoinWire_laws I.laws hW))
      (Rl : (atomMember S K'.Ch K'.c (WireCell.lifts_laws hC)
          ((WireCell.lifts C).split (WireCell.lifts_laws hC) fun a h => (hmin a h).1) e hK ρ hρ).Realizes P
        ((I.datum.adjoinWire W).recordTreeEncodingV (adjoinWire_laws I.laws hW) P code code.injective
          (I.datum.adjoinWire W).slotAct)),
      P.dom = wembLetterDom W I.laws ∧
        ∀ x : ShapedInput (I.datum.adjoinWire W), x.gate → x.IsRead → P.dom x → EntryFormAt Rl x := by
  classical
  obtain ⟨P, Rl, -, h1, -, -, -, h5⟩ := exists_atomPhaseData_table K.hcl K.top K.finite K.hX K.hA
    (WireCell.lifts_laws hC)
    ((WireCell.lifts C).split (WireCell.lifts_laws hC) fun a h => (hmin a h).1)
    K.T K.hρT e K.hK (K.hFb e K.hK) (fun b _ => K.hTS b) K.ha (K.hden e K.hK) (fun _ => True) code
  exact ⟨K.S, K.K, K.hK, K.ρT e, K.hρT e (K.hFb e K.hK), P, Rl, h1,
    fun x hg hr hd => entryFormAt_of_inputs Rl x (h5 x hg hr (h1 ▸ hd) trivial)⟩

end Cell

section Route

variable {p : ℕ} {Pp : Presentation p p} {Rp : ResiduePalette Pp} {D : FramedProductData Pp Rp} {period : ℕ}
  {I : OddRecordInputs D period} {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a}

/-- **The inputs at the atom read as one**: below a scalar letter atom `c₀` of the whole lifts of the cell read as
one, every atom `e` below `c₀` read as one lies below a class corner of `c₀`, which gives the inputs at `e`. -/
def EntryRouteClassInputs.cellAtReads (A : EntryRouteClassInputs I hatoms) {c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K}
    (hc₀ : ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) (e : (WireCell.lifts A.C).Atom)
    (he : (I.datum.adjoinWire A.W).prod e.1 c₀ = e.1)
    (hre : ∑ i, (I.datum.adjoinWire A.W).reading i * e.1 i = 1) :
    EntryCornerCell I A.W A.hW A.C A.hC (wire_atom_split I A.W A.hW hatoms) e :=
  have hcov := A.cls_cover c₀ hc₀ hζ e he 1 (by
    rw [inv_one, (adjoinWire_laws I.laws A.hW).slotAction_one, Matrix.one_mulVec]
    exact hre)
  have hcls := hcov.choose_spec.1
  let CD := (A.nonempty_cornerData hc₀ hζ hcls).some
  (A.corner c₀ hc₀ hζ _ hcls).cornerCell (A.cls_central hcls) (A.cls_idem hcls) (A.cls_star hcls)
    (A.cls_readers hcls) (A.cls_closed hcls) CD.par CD.ρT CD.hρT CD.T CD.hS e hcov.choose_spec.2

/-- The slot group of the whole lifts of the cell of the route is the group of all slot permutations. -/
theorem EntryRouteClassInputs.lifts_slotGroup (A : EntryRouteClassInputs I hatoms) :
    (WireCell.lifts A.C).slotGroup = ⊤ :=
  A.hslot

end Route

end SymPlGH.Paper.EntryForm

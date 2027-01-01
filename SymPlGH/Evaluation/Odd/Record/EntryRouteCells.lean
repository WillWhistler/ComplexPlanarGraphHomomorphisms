module

public import SymPlGH.Evaluation.Odd.Record.EntryRouteClass

/-!
# The route to the complete entries at the class corners

Section 15, Lemmas 15.16, 15.17 and 15.24, Theorem 15.20.

The proof selects a class at each top label once the translated reading is known.
It obtains the cell at that atom from the class and supplies the label inputs directly.
The shared data and parity can depend on the class.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

section Inputs

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}

/-- **The inputs at the cell from the inputs of the route at the class corners and the snake of the
datum** (Lemmas 15.17 and 15.24, Theorem 15.20): the corner atom read as `1`, the letter
atom below it read as `1` for all the letters, every slot permutation in the slot group of the cell, and at each
translated reading atom below the corner atom the inputs at the class corner covering it, with its own shared data and
parity. -/
theorem EntryRouteClassInputs.nonempty_entryAtomInputs {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    (hs : I.datum.Snake) (hb : I.datum.StandardBends) : Nonempty (EntryAtomInputs I) := by
  classical
  have hWh := WireCell.lifts_laws A.hC
  obtain ⟨c₀, hc₀, hζc₀⟩ := exists_scalarLetterAtom_reads (W := WireCell.lifts A.C) hWh (Set.range wemb)
  obtain ⟨c₁, hc₁, hζ₁, hc₁c₀, hc₁0⟩ := exists_letterAtom_of_corner A.hW hWh hc₀ hζc₀
  have hstab : ∀ g, (I.datum.adjoinWire A.W).slotAction g *ᵥ c₁ = c₁ → g ∈ (WireCell.lifts A.C).slotGroup :=
    fun g _ => by
      show g ∈ A.C.slotGroup
      rw [A.hslot]
      exact Subgroup.mem_top g
  have : Fintype (WireCell.lifts A.C).Atom := have := (WireCell.lifts A.C).finite_atom; Fintype.ofFinite _
  let hmin := wire_atom_split I A.W A.hW hatoms
  refine nonempty_entryAtomInputs_of_corner I A.W A.hW (adjoinWire_laws I.laws A.hW) A.b₀
    (WireCell.lifts A.C) hWh ((WireCell.lifts A.C).split hWh fun a h => (hmin a h).1)
    (Set.range wemb) c₀ hc₀ hζc₀ (adjoinWire_snake hs A.hW) hc₁ hζ₁
    (fun _ _ _ _ _ => Set.mem_univ _) hc₁c₀ hc₁0 hstab ?_
  intro e he g hread
  have hcov := A.cls_cover c₀ hc₀ hζc₀ e he g hread
  let K := (A.corner c₀ hc₀ hζc₀ _ hcov.choose_spec.1).cornerCell (A.cls_central hcov.choose_spec.1)
    (A.cls_idem hcov.choose_spec.1) (A.cls_star hcov.choose_spec.1) (A.cls_readers hcov.choose_spec.1)
    (A.cls_closed hcov.choose_spec.1) (A.nonempty_cornerData hc₀ hζc₀ hcov.choose_spec.1).some.par
    (A.nonempty_cornerData hc₀ hζc₀ hcov.choose_spec.1).some.ρT
    (A.nonempty_cornerData hc₀ hζc₀ hcov.choose_spec.1).some.hρT
    (A.nonempty_cornerData hc₀ hζc₀ hcov.choose_spec.1).some.T
    (A.nonempty_cornerData hc₀ hζc₀ hcov.choose_spec.1).some.hS e hcov.choose_spec.2
  exact (nonempty_labelInputs_of_cell I A.W A.hW A.C A.hC hs hb hmin K.K K.hclose
    K.hcl K.top K.finite K.hX K.hA K.T K.hρT K.hFb K.hTS K.ha K.hden e K.hK g hread).some

end Inputs

/-- **The route to the complete entries at the class corners** (Section 15,
Lemmas 15.16, 15.17 and 15.24, Theorem 15.20): the inputs of the route at the class corners at every
record frame of the codes of the verification
component give `RNatEntry`. -/
theorem rnatEntry_route_class
    (h : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (N : FrobNewCodes S) (Np : N.Placement), RNatCodes cell Np →
          ∀ {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
            (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
              (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
            (E : X.ExtendedReaders) {q' : ℕ}
            (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
              (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
            (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q'),
            ∀ hF : RNatFrameFacts cell Np R' (cell.cellFrameSlot N Cd false cell.lastSlotL)
                (cell.cellFrameSlot N Cd true cell.lastSlotR) X E CL PF,
              Nonempty (EntryRouteClassInputs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws) hF.atoms)) :
    RNatEntry := by
  refine rnatEntry_of_atomInputs ?_
  intro q P Rp D s C hs finite roots pair _ _ S cell N Np hN Cd k' R' X E q' CL PF hF
  exact (h C hs finite roots pair S cell N Np hN R' X E CL PF hF).some.nonempty_entryAtomInputs
    (X.fusedBend_snakeSys E.srt E.rs E.readerL) hF.bends

end SymPlGH.Evaluation.Odd.Record

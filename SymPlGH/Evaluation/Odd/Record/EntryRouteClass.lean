module

public import SymPlGH.Evaluation.Odd.Record.EntryRoute
public import SymPlGH.Evaluation.Odd.Record.ComponentTransport
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomReadingAlgebraic

/-!
# The route at the class corners below a reading atom

Lemma 15.24 (the type is fixed along live transport while the support moves with each
reader), Lemma 15.17 (central cuts; exactly one `k` has `eΘk = eΘ ≠ 0`), Theorem 15.20.

With the type of a piece fixed along live transport, the atoms below a reading atom `c₀` fall into classes closed
under the reach of the readers, with one type list each. The class corner `c_K = Σ_{e ∈ K} e` is a central
self-adjoint idempotent below `c₀` passing every reader, and the atoms below it are closed under the paths of the
readers. The inputs of the route at a corner (`EntryCornerInputs`) are generic in the corner; here they are taken at
every class corner (`EntryRouteClassInputs`), with lawful readings with one parity at the atoms below it
(`EntryCornerInputs.ReadingsAt`).

* A finite sum of central elements passing a map passes it (`RecordDatum.ocut_eq_rcut_finsum`); so a class corner
  passes the vacua when each of its members does.
* At any corner, readings with one parity at the atoms below it give the readings, the table of stored blocks over
  those atoms, the slot pieces with its fitted blocks as shared data with algebraic block coefficients, and the block
  densities at every atom below the corner (`EntryCornerInputs.nonempty_cornerData`).
* At a reading atom itself the readings exist (`EntryCornerInputs.readingsAt_of_isAtom`).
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

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

end RecordDatum

section Inputs

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  {I : OddRecordInputs D period} {W : I.datum.WireLetters} {hW : W.Laws}
  {C : WireCell (adjoinWire_laws I.laws hW)} {hC : C.Laws}
  {hmin : ∀ a, (I.datum.adjoinWire W).IsAtomIdem a →
    (I.datum.adjoinWire W).MinimalCentral a ∧ (I.datum.adjoinWire W).star a = a}
  {c : (I.datum.adjoinWire W).Reg → I.L.K}

/-- **Readings with one parity at the atoms below a corner** (Section 15): lawful readings of the types of the
charts at every atom below the corner, with one parity, reading the normalized projection states within the bound
with algebraic coordinates. -/
def EntryCornerInputs.ReadingsAt (K : EntryCornerInputs I W hW C hC hmin c) : Prop :=
  ∃ par : Fin I.datum.slotPieces → ℕ → ZMod 2,
    ∀ i : {e : (WireCell.lifts C).Atom // (I.datum.adjoinWire W).prod e.1 c = e.1},
      ∃ ρ : (WireCell.lifts C).AtomReading K.Ch.ty ((WireCell.lifts C).dim ∘ K.Ch.ty) par i.1,
        ρ.Laws ∧ ρ.ReadsAlgebraicWithin K.CL K.X K.Ch K.bound

set_option maxHeartbeats 400000
set_option genInjectivity false
set_option genSizeOfSpec false
/-- **The data of the route at a corner** (Section 15): readings with one
parity, lawful at the atoms below the corner and reading the normalized projection states within the bound
algebraically, the table of stored blocks over the atoms below the corner, the slot pieces with its fitted blocks as
shared data with algebraic block coefficients, and the block densities at every atom below the corner. -/
structure EntryCornerInputs.CornerData (K : EntryCornerInputs I W hW C hC hmin c) : Type 1 where
  par : Fin I.datum.slotPieces → ℕ → ZMod 2
  ρT : ∀ e : (WireCell.lifts C).Atom, (WireCell.lifts C).AtomReading K.Ch.ty ((WireCell.lifts C).dim ∘ K.Ch.ty) par e
  hρT : ∀ e : (WireCell.lifts C).Atom, (I.datum.adjoinWire W).prod e.1 c = e.1 → (ρT e).Laws
  halg : ∀ e : (WireCell.lifts C).Atom, (I.datum.adjoinWire W).prod e.1 c = e.1 →
    (ρT e).ReadsAlgebraicWithin K.CL K.X K.Ch K.bound
  T : (WireCell.lifts C).StoredTable K.CL K.X K.Ch ((WireCell.lifts C).dim ∘ K.Ch.ty) (fun _ => par) ρT K.bound
    fun e => (I.datum.adjoinWire W).prod e.1 c = e.1
  hS : (wireTableShared I W hW (WireCell.lifts_laws hC) par hρT T).BlockCoeffAlgebraic
  hden : ∀ (e : (WireCell.lifts C).Atom) (he : (I.datum.adjoinWire W).prod e.1 c = e.1),
    AtomDensityData (wireTableShared I W hW (WireCell.lifts_laws hC) par hρT T) K.Ch c (WireCell.lifts_laws hC)
      ((WireCell.lifts C).split (WireCell.lifts_laws hC) fun a h => (hmin a h).1) e he (ρT e) (hρT e he)
      (T.genDataAt e) (wembLetterDom W I.laws) (T.AtBlock e)

set_option genInjectivity true
set_option genSizeOfSpec true

/-- **The data of the route at a corner from readings at the atoms below it** (Section 15): zero
readings away from the corner, the table of stored blocks (`exists_storedTable`), its fitted blocks
algebraic (`StoredTable.fitCoeff_isAlgebraic_of_reads`), and the densities of the inputs at the corner. -/
theorem EntryCornerInputs.nonempty_cornerData (K : EntryCornerInputs I W hW C hC hmin c) (hread : K.ReadingsAt) :
    Nonempty K.CornerData := by
  classical
  have hWh := WireCell.lifts_laws hC
  obtain ⟨par, hread⟩ := hread
  let ρ0 : ∀ e : (WireCell.lifts C).Atom,
      (WireCell.lifts C).AtomReading K.Ch.ty ((WireCell.lifts C).dim ∘ K.Ch.ty) par e := fun _ =>
    ⟨fun _ => 0, fun _ _ => 0⟩
  let ρT : ∀ e : (WireCell.lifts C).Atom,
      (WireCell.lifts C).AtomReading K.Ch.ty ((WireCell.lifts C).dim ∘ K.Ch.ty) par e := fun e =>
    if h : (I.datum.adjoinWire W).prod e.1 c = e.1 then (hread ⟨e, h⟩).choose else ρ0 e
  have hρe : ∀ e (h : (I.datum.adjoinWire W).prod e.1 c = e.1), ρT e = (hread ⟨e, h⟩).choose :=
    fun e h => dite_eq_left h
  have hρT : ∀ e : (WireCell.lifts C).Atom, (I.datum.adjoinWire W).prod e.1 c = e.1 → (ρT e).Laws :=
    fun e h => by
      rw [hρe e h]
      exact (hread ⟨e, h⟩).choose_spec.1
  have halg : ∀ e : (WireCell.lifts C).Atom, (I.datum.adjoinWire W).prod e.1 c = e.1 →
      (ρT e).ReadsAlgebraicWithin K.CL K.X K.Ch K.bound :=
    fun e h => by
      rw [hρe e h]
      exact (hread ⟨e, h⟩).choose_spec.2
  obtain ⟨T⟩ := exists_storedTable K.hcl K.top K.finite K.hX hWh _ hρT K.bound
  have ha : (wireTableShared I W hW hWh par hρT T).BlockCoeffAlgebraic :=
    VerShared.blockCoeffAlgebraic_of_off _ (fun k l hl => T.fitCoeff_off k l hl)
      (fun k _ => T.fitCoeff_isAlgebraic_of_reads halg k _)
  exact ⟨⟨par, ρT, hρT, halg, T, ha, K.hden par ρT hρT T⟩⟩

set_option maxHeartbeats 200000

variable (I) in
/-- **The inputs of the route at the class corners** (Lemmas 15.17 and 15.24): wire letters with
their laws, an old letter, a lawful cell of the wire datum whose slot group is the group of all slot permutations; for
every atom `c₀` of the scalars of the whole lifts passing the embedded letters, read as `1`, a family of class corners
below it, each a central self-adjoint idempotent passing every slot reader, with the atoms below it closed under the
paths of the readers cut by it, covering each top label at its translated reading atom and every atom below the root
cut of `c₀`, distinct ones orthogonal, each a scalar of the whole lifts. Each class corner has the inputs
of the route there with readings with one parity at the atoms below it, and is the cut by its corner of a sum of
orthogonal central idempotents, scalars of the whole lifts whose cuts of the empty word are realized (`real`). -/
structure EntryRouteClassInputs (hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a) : Type 1 where
  W : I.datum.WireLetters
  hW : W.Laws
  b₀ : Fin I.datum.letters
  C : WireCell (adjoinWire_laws I.laws hW)
  hC : C.Laws
  hslot : C.slotGroup = ⊤
  cls : ((I.datum.adjoinWire W).Reg → I.L.K) → ((I.datum.adjoinWire W).Reg → I.L.K) → Prop
  cls_central : ∀ {c₀ c}, cls c₀ c → (I.datum.adjoinWire W).IsCentral c
  cls_idem : ∀ {c₀ c}, cls c₀ c → (I.datum.adjoinWire W).prod c c = c
  cls_star : ∀ {c₀ c}, cls c₀ c → (I.datum.adjoinWire W).star c = c
  cls_below : ∀ {c₀ c}, cls c₀ c → (I.datum.adjoinWire W).prod c c₀ = c
  cls_readers : ∀ {c₀ c}, cls c₀ c → ∀ a,
    ocut (I.datum.adjoinWire W) c (wireSlotReader W (adjoinWire_laws I.laws hW) a) =
      rcut (adjoinWire_laws I.laws hW) c (wireSlotReader W (adjoinWire_laws I.laws hW) a)
  cls_closed : ∀ {c₀ c}, cls c₀ c → ClosedBelow (WireCell.lifts C) (wireCornerReaders I W hW c) c
  cls_cover : ∀ c₀ : (I.datum.adjoinWire W).Reg → I.L.K,
    ((WireCell.lifts C).scalarLetterAlgebra (WireCell.lifts_laws hC) (Set.range wemb)).IsAtom c₀ →
      ∑ i, (I.datum.adjoinWire W).reading i * c₀ i = 1 → ∀ e : (WireCell.lifts C).Atom,
        (I.datum.adjoinWire W).prod e.1 c₀ = e.1 → ∀ g : I.datum.Perms,
          ∑ i, (I.datum.adjoinWire W).reading i * ((I.datum.adjoinWire W).slotAction g⁻¹ *ᵥ e.1) i = 1 →
            ∃ c, cls c₀ c ∧ (I.datum.adjoinWire W).prod e.1 c = e.1
  cls_cover_root : ∀ c₀ : (I.datum.adjoinWire W).Reg → I.L.K,
    ((WireCell.lifts C).scalarLetterAlgebra (WireCell.lifts_laws hC) (Set.range wemb)).IsAtom c₀ →
      ∑ i, (I.datum.adjoinWire W).reading i * c₀ i = 1 → ∀ e : (WireCell.lifts C).Atom,
        (I.datum.adjoinWire W).prod e.1 ((I.datum.adjoinWire W).prod (I.datum.adjoinWire W).root c₀) = e.1 →
          ∃ c, cls c₀ c ∧ (I.datum.adjoinWire W).prod e.1 c = e.1
  cls_orth : ∀ {c₀ c c'}, cls c₀ c → cls c₀ c' → c ≠ c' → (I.datum.adjoinWire W).prod c c' = 0
  cls_scalar : ∀ {c₀ c}, cls c₀ c → (WireCell.lifts C).Scalar c
  corner : ∀ c₀ : (I.datum.adjoinWire W).Reg → I.L.K,
    ((WireCell.lifts C).scalarLetterAlgebra (WireCell.lifts_laws hC) (Set.range wemb)).IsAtom c₀ →
      ∑ i, (I.datum.adjoinWire W).reading i * c₀ i = 1 → ∀ c, cls c₀ c →
        EntryCornerInputs I W hW C hC (wire_atom_split I W hW hatoms) c
  reads : ∀ c₀ hc₀ hζ c (h : cls c₀ c), (corner c₀ hc₀ hζ c h).ReadingsAt
  real : (I.datum.adjoinWire W).OMap [] [] → Prop
  cls_root : ∀ {c₀ c}, cls c₀ c → ∃ s : Finset ((I.datum.adjoinWire W).Reg → I.L.K),
    (∀ h ∈ s, (I.datum.adjoinWire W).IsCentral h ∧ (I.datum.adjoinWire W).prod h h = h ∧
      (WireCell.lifts C).Scalar h ∧ real (ocut (I.datum.adjoinWire W) h (oid (adjoinWire_laws I.laws hW) []))) ∧
    (∀ h ∈ s, ∀ h' ∈ s, h ≠ h' → (I.datum.adjoinWire W).prod h h' = 0) ∧
      c = ∑ h ∈ s, (I.datum.adjoinWire W).prod h c₀

/-- **The data of the route at every class corner** (Section 15). -/
theorem EntryRouteClassInputs.nonempty_cornerData {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a}
    (A : EntryRouteClassInputs I hatoms) {c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K}
    (hc₀ : ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) {c : (I.datum.adjoinWire A.W).Reg → I.L.K}
    (h : A.cls c₀ c) : Nonempty (A.corner c₀ hc₀ hζ c h).CornerData :=
  (A.corner c₀ hc₀ hζ c h).nonempty_cornerData (A.reads c₀ hc₀ hζ c h)

end Inputs

end SymPlGH.Evaluation.Odd.Record

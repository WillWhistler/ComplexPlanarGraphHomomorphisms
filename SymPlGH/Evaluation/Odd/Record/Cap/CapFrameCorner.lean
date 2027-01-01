module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapFrameParts
public import SymPlGH.Evaluation.Odd.Record.EntryRoute
public import SymPlGH.Evaluation.Odd.Record.Wire.WireSlotTable
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomLabelParts
public import SymPlGH.Evaluation.Odd.Record.Wire.WireSlotOrth
public import SymPlGH.Evaluation.Odd.Record.Cap.CapStoredShared
public import SymPlGH.Evaluation.Odd.Record.Cap.Notation

/-!
# The base data of the cap tests at a corner of the route

See Section 15.

At the inputs of the route (`EntryRouteInputs`), take the corner `c` (Section 15): an atom of the scalars of the
whole lifts of the cell passing the embedded letters, read as `1`
(`WholeLifts.exists_scalarLetterAtom_reads`). With lawful
readings at the atoms below `c` and a table of stored blocks over them, the shared data of the cap tests are the slot
pieces with the fitted blocks of the table (`wireTableShared`), the same as those of the entry; their readers are the
slot readers, orthogonal over each letter (`RecordDatum.wireSlotReader_orth`); the pieces of the letters of `R` are
the slot pieces (`RecordDatum.wirePieceAt`); the charts are those of the corner. When `e = h c` is a scalar of the
whole lifts, these are the base data of the cap tests (`EntryRouteInputs.capFrameBase`), and with the tests at them
the data of the cap tests follow (`EntryRouteInputs.nonempty_capFrameInputs`). The readings of the diagrams of the
stored blocks at an atom lie on finitely many rays (`EntryRouteInputs.rays_finite_capFrame`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

section Corner

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}

namespace EntryRouteInputs

variable {I : OddRecordInputs D period} {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a}
  (A : EntryRouteInputs I hatoms)

open scoped Notation.Wc_hWc

set_option hygiene false in
local notation "Kc" => A.corner c₀ hc₀ hζc₀

/-- **The base data of the cap tests at a corner of the route** (Section 15):
the whole lifts of the cell, the slot pieces with the fitted blocks of a table of stored blocks at the atoms below the
corner as shared data, the slot pieces at the letters of `R`, the corner `c` with `e = h c` a scalar of the whole
lifts, and the charts of the corner. -/
def capFrameBase {c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K}
    (hc₀ : ((Wc).scalarLetterAlgebra (hWc) (Set.range wemb)).IsAtom c₀)
    (hζc₀ : ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1)
    (heS : (Wc).Scalar (I.datum.prod I.datum.root c₀)) (par : Fin I.datum.slotPieces → ℕ → ZMod 2)
    {ρT : ∀ e : (Wc).Atom, (Wc).AtomReading (Kc).Ch.ty ((Wc).dim ∘ (Kc).Ch.ty) par e} {bound : ℕ}
    (hρT : ∀ e : (Wc).Atom, (I.datum.adjoinWire A.W).prod e.1 c₀ = e.1 → (ρT e).Laws)
    (T : (Wc).StoredTable (Kc).CL (Kc).X (Kc).Ch ((Wc).dim ∘ (Kc).Ch.ty) (fun _ => par) ρT bound
      fun e => (I.datum.adjoinWire A.W).prod e.1 c₀ = e.1)
    (ha : (wireTableShared I A.W A.hW (hWc) par hρT T).BlockCoeffAlgebraic) :
    CapFrameBase I A.W A.hW where
  Wh := Wc
  hW := hWc
  hsplit := (Wc).split (hWc) fun a h => (wire_atom_split I A.W A.hW hatoms a h).1
  V := wireTableShared I A.W A.hW (hWc) par hρT T
  ha := ha
  hemb := fun _ => ⟨_, rfl⟩
  horth := wireSlotReader_orth A.W (adjoinWire_laws I.laws A.hW)
  hr := readerCount_le_of_code (R := I.datum.adjoinWire A.W) I.code
  pieceAt := fun b o => I.datum.slotPieceAt b o
  hpb := fun b o => congrArg wemb (I.datum.slotPieceBase_pieceAt b o)
  pa := wirePieceAt A.W (I.datum.slotPieceAt A.b₀ none)
  hpa := fun _ _ => rfl
  c := c₀
  hc := hc₀
  hζc := hζc₀
  heS := heS
  Ch := (Kc).Ch
  hC := (Kc).hCh
  hRd := (Kc).hR

/-- **The readings of the diagrams of the stored blocks at an atom lie on finitely many rays**
(Lemma 17.24 and Theorem 15.22;
`StoredTable.rays_finite_genDataAt` at the physical frame of the corner). -/
theorem rays_finite_capFrame {c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K}
    (hc₀ : ((Wc).scalarLetterAlgebra (hWc) (Set.range wemb)).IsAtom c₀)
    (hζc₀ : ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) (par : Fin I.datum.slotPieces → ℕ → ZMod 2)
    {ρT : ∀ e : (Wc).Atom, (Wc).AtomReading (Kc).Ch.ty ((Wc).dim ∘ (Kc).Ch.ty) par e} {bound : ℕ}
    (hρT : ∀ e : (Wc).Atom, (I.datum.adjoinWire A.W).prod e.1 c₀ = e.1 → (ρT e).Laws)
    (T : (Wc).StoredTable (Kc).CL (Kc).X (Kc).Ch ((Wc).dim ∘ (Kc).Ch.ty) (fun _ => par) ρT bound
      fun e => (I.datum.adjoinWire A.W).prod e.1 c₀ = e.1)
    (e : (Wc).Atom) (U U' : List (Fin (wireTableShared I A.W A.hW (hWc) par hρT T).pieces)) :
    (projectiveRay ℂ '' (cplx '' Set.range
      (Diag.phys (G := (T.genDataAt (S := wireTableShared I A.W A.hW (hWc) par hρT T) e).gens) e.1
        (U := U) (V := U')))).Finite :=
  T.rays_finite_genDataAt (S := wireTableShared I A.W A.hW (hWc) par hρT T) (Kc).hcl (Kc).top (Kc).finite (Kc).hX
    (Kc).hA (hWc) hρT e U U'

/-- **The tests of the cap tests at the corners of the route** (Section 15): at every corner with
`e = h c` a scalar of the whole lifts, every parity, lawful readings at the atoms below the corner and table of stored
blocks over them with the arity bound of the coupons, with algebraic block coefficients, the tests of the cap tests at
the base data of the corner. -/
def CapCornerTests (hs : I.datum.Snake) (hb : I.datum.StandardBends) : Prop :=
  ∀ (c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K) (hc₀ : ((Wc).scalarLetterAlgebra (hWc) (Set.range wemb)).IsAtom c₀)
    (hζc₀ : ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1)
    (heS : (Wc).Scalar (I.datum.prod I.datum.root c₀)) (par : Fin I.datum.slotPieces → ℕ → ZMod 2)
    (ρT : ∀ e : (Wc).Atom, (Wc).AtomReading (Kc).Ch.ty ((Wc).dim ∘ (Kc).Ch.ty) par e)
    (hρT : ∀ e : (Wc).Atom, (I.datum.adjoinWire A.W).prod e.1 c₀ = e.1 → (ρT e).Laws)
    (T : (Wc).StoredTable (Kc).CL (Kc).X (Kc).Ch ((Wc).dim ∘ (Kc).Ch.ty) (fun _ => par) ρT
      (couponArityBound (I.datum.adjoinWire A.W).signature) fun e => (I.datum.adjoinWire A.W).prod e.1 c₀ = e.1)
    (ha : (wireTableShared I A.W A.hW (hWc) par hρT T).BlockCoeffAlgebraic),
    Nonempty (CapFrameTests (A.capFrameBase hc₀ hζc₀ heS par hρT T ha) hs hb)

set_option maxHeartbeats 400000 in
/-- **The data of the cap tests from the inputs of the route** (Section 15): the corner atom read as
`1` (`exists_scalarLetterAtom_reads`), with `e = h c` a scalar
since the root is one (`WholeLifts.scalar_prod`); readings with one parity at the atoms below it reading the normalized
projection states within the arity bound of the coupons algebraically (`exists_atomReadings_readsAlgebraicWithin`),
zero readings elsewhere; the table of stored blocks (`exists_storedTable`), whose fitted coefficients are algebraic
(`StoredTable.fitCoeff_isAlgebraic_of_reads`); and the tests at the base data of the corner. -/
theorem nonempty_capFrameInputs (hs : I.datum.Snake) (hb : I.datum.StandardBends)
    (hRS : I.datum.RootScalarAt I.laws) (hroot : (Wc).Scalar I.datum.root) (hT : A.CapCornerTests hs hb) :
    Nonempty (RNatCapFrameInputs I A.W A.hW) := by
  classical
  obtain ⟨c₀, hc₀, hζc₀⟩ := exists_scalarLetterAtom_reads (W := Wc) (hWc) (Set.range wemb)
  let K := A.corner c₀ hc₀ hζc₀
  have hsplit := (Wc).split (hWc) fun a h => (wire_atom_split I A.W A.hW hatoms a h).1
  obtain ⟨par, hread⟩ := exists_atomReadings_readsAlgebraicWithin K.hcl K.top K.finite K.hX (hWc) hsplit hc₀ K.hinc
    (couponArityBound (I.datum.adjoinWire A.W).signature)
  let ρ0 : ∀ e : (Wc).Atom, (Wc).AtomReading K.Ch.ty ((Wc).dim ∘ K.Ch.ty) par e := fun _ =>
    ⟨fun _ => 0, fun _ _ => 0⟩
  let ρT : ∀ e : (Wc).Atom, (Wc).AtomReading K.Ch.ty ((Wc).dim ∘ K.Ch.ty) par e := fun e =>
    if h : (I.datum.adjoinWire A.W).prod e.1 c₀ = e.1 then (hread ⟨e, h⟩).choose else ρ0 e
  have hρe : ∀ e (h : (I.datum.adjoinWire A.W).prod e.1 c₀ = e.1), ρT e = (hread ⟨e, h⟩).choose :=
    fun e h => dite_eq_left h
  have hρT : ∀ e : (Wc).Atom, (I.datum.adjoinWire A.W).prod e.1 c₀ = e.1 → (ρT e).Laws :=
    fun e h => by
      rw [hρe e h]
      exact (hread ⟨e, h⟩).choose_spec.1
  have halg : ∀ e : (Wc).Atom, (I.datum.adjoinWire A.W).prod e.1 c₀ = e.1 →
      (ρT e).ReadsAlgebraicWithin K.CL K.X K.Ch (couponArityBound (I.datum.adjoinWire A.W).signature) :=
    fun e h => by
      rw [hρe e h]
      exact (hread ⟨e, h⟩).choose_spec.2
  obtain ⟨T⟩ := exists_storedTable K.hcl K.top K.finite K.hX (hWc) _ hρT
    (couponArityBound (I.datum.adjoinWire A.W).signature)
  have ha : (wireTableShared I A.W A.hW (hWc) par hρT T).BlockCoeffAlgebraic :=
    VerShared.blockCoeffAlgebraic_of_off _ (fun k l hl => T.fitCoeff_off k l hl)
      (fun k _ => T.fitCoeff_isAlgebraic_of_reads halg k _)
  have heS : (Wc).Scalar (I.datum.prod I.datum.root c₀) := (Wc).scalar_prod hroot hc₀.1.2
  obtain ⟨Tt⟩ := hT c₀ hc₀ hζc₀ heS par ρT hρT T ha
  exact ⟨Tt.toInputs hRS⟩

end EntryRouteInputs

end Corner

end SymPlGH.Evaluation.Odd.Record

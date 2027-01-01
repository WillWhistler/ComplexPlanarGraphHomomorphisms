module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapFrameCorner
public import SymPlGH.Evaluation.Odd.Record.EntryRouteClass
public import SymPlGH.Evaluation.Odd.Record.R.RNatCapClassInputs
public import SymPlGH.Evaluation.Odd.Record.Cap.Notation

/-!
# The data of the cap tests at the class corners of the route

See Section 15.

At the inputs of the route at the class corners (`EntryRouteClassInputs`), take the corner atom `c₀` (Section 15),
read as `1`. At a class corner `c` below it, with lawful readings at the atoms below `c` and a table
of stored blocks over
them, the base data of the cap tests are the slot pieces with the fitted blocks of the table, the slot readers, the
pieces of the letters of `R` and the charts of the class corner, which passes the slot readers
(`EntryRouteClassInputs.capFrameBasePassAt`). With the tests at every class corner (`CapClassCornerTests`), each class
corner gives a class part of the data of the cap tests (`CapFrameTestsPass.toClassPart`); the cut `e = h c₀` is read
as `1` and its windows compare with those at the root, `c₀` passing every letter of `R`; and the class corners met by
the atoms below `e` are finitely many, pairwise orthogonal and cover them. So the data of the cap tests at the class
corners follow (`EntryRouteClassInputs.nonempty_capClassFrameInputs`).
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

/-- **A class part of the data of the cap tests from the base data and the tests at a corner**
(Section 15): the window laws, the left supports at the reached atoms, the readings below the corner and the letter
caps of `R⁺`. -/
def CapFrameTestsPass.toClassPart {I : OddRecordInputs D period} {W : I.datum.WireLetters} {hWl : W.Laws}
    {B : CapFrameBasePass I W hWl} {hs : I.datum.Snake} {hb : I.datum.StandardBends}
    (T : CapFrameTestsPass B hs hb) :
    RNatCapClassPart I W hWl B.Wh B.hW (I.datum.adjoinWire W).IsLetterCap where
  V := B.V
  ha := B.ha
  hr := B.hr
  pieceAt := B.pieceAt
  pa := B.pa
  hpa := B.hpa
  c := B.c
  hcS := B.hcS
  hcc := B.hcc
  Ch := B.Ch
  hC := B.hC
  hRd := B.hRd
  hlsupp := B.hlsupp hs
  hread := fun e he => ⟨T.ρ ⟨e, he⟩, T.hρ ⟨e, he⟩⟩
  data := T.data
  hL := B.hL hs hb
  ρ := T.ρ
  hρ := T.hρ
  pairAt := T.pairAt
  hst := T.hst
  qp := T.qp
  hqp := T.hqp

namespace EntryRouteClassInputs

variable {I : OddRecordInputs D period} {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a}
  (A : EntryRouteClassInputs I hatoms)

open scoped Notation.Wc_hWc

set_option hygiene false in
local notation "Kc" => A.corner c₀ hc₀ hζc₀ c h

/-- **The base data of the cap tests at a class corner** (Lemmas 15.17 and 15.23 and Theorem 15.20): the
whole lifts of the cell, the slot pieces with the fitted blocks of a table of stored blocks at the atoms below the
class corner as shared data, the slot pieces at the letters of `R`, the class corner, a scalar passing the slot
readers, and the charts of the class corner. -/
def capFrameBasePassAt {c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K}
    (hc₀ : ((Wc).scalarLetterAlgebra (hWc) (Set.range wemb)).IsAtom c₀)
    (hζc₀ : ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) {c : (I.datum.adjoinWire A.W).Reg → I.L.K}
    (h : A.cls c₀ c) (par : Fin I.datum.slotPieces → ℕ → ZMod 2)
    {ρT : ∀ e : (Wc).Atom, (Wc).AtomReading (Kc).Ch.ty ((Wc).dim ∘ (Kc).Ch.ty) par e} {bound : ℕ}
    (hρT : ∀ e : (Wc).Atom, (I.datum.adjoinWire A.W).prod e.1 c = e.1 → (ρT e).Laws)
    (T : (Wc).StoredTable (Kc).CL (Kc).X (Kc).Ch ((Wc).dim ∘ (Kc).Ch.ty) (fun _ => par) ρT bound
      fun e => (I.datum.adjoinWire A.W).prod e.1 c = e.1)
    (ha : (wireTableShared I A.W A.hW (hWc) par hρT T).BlockCoeffAlgebraic) :
    CapFrameBasePass I A.W A.hW where
  Wh := Wc
  hW := hWc
  hsplit := (Wc).split (hWc) fun a h => (wire_atom_split I A.W A.hW hatoms a h).1
  V := wireTableShared I A.W A.hW (hWc) par hρT T
  ha := ha
  horth := wireSlotReader_orth A.W (adjoinWire_laws I.laws A.hW)
  hr := readerCount_le_of_code (R := I.datum.adjoinWire A.W) I.code
  pieceAt := fun b o => I.datum.slotPieceAt b o
  hpb := fun b o => congrArg wemb (I.datum.slotPieceBase_pieceAt b o)
  pa := wirePieceAt A.W (I.datum.slotPieceAt A.b₀ none)
  hpa := fun _ _ => rfl
  c := c
  hcC := A.cls_central h
  hcc := A.cls_idem h
  hcs := A.cls_star h
  hcS := A.cls_scalar h
  hc_rd := A.cls_readers h
  Ch := (Kc).Ch
  hC := (Kc).hCh
  hRd := (Kc).hR

/-- **The tests of the cap tests at the class corners of the route** (Section 15): at
every class corner below the corner atom, every parity, lawful readings at the atoms below the class corner and table of
stored blocks over them with the arity bound of the coupons, with algebraic block coefficients, the tests of the cap
tests at the base data of the class corner. -/
def CapClassCornerTests (hs : I.datum.Snake) (hb : I.datum.StandardBends) : Prop :=
  ∀ (c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K) (hc₀ : ((Wc).scalarLetterAlgebra (hWc) (Set.range wemb)).IsAtom c₀)
    (hζc₀ : ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) (c : (I.datum.adjoinWire A.W).Reg → I.L.K)
    (h : A.cls c₀ c) (par : Fin I.datum.slotPieces → ℕ → ZMod 2)
    (ρT : ∀ e : (Wc).Atom, (Wc).AtomReading (Kc).Ch.ty ((Wc).dim ∘ (Kc).Ch.ty) par e)
    (hρT : ∀ e : (Wc).Atom, (I.datum.adjoinWire A.W).prod e.1 c = e.1 → (ρT e).Laws)
    (T : (Wc).StoredTable (Kc).CL (Kc).X (Kc).Ch ((Wc).dim ∘ (Kc).Ch.ty) (fun _ => par) ρT
      (couponArityBound (I.datum.adjoinWire A.W).signature) fun e => (I.datum.adjoinWire A.W).prod e.1 c = e.1)
    (ha : (wireTableShared I A.W A.hW (hWc) par hρT T).BlockCoeffAlgebraic),
    Nonempty (CapFrameTestsPass (A.capFrameBasePassAt hc₀ hζc₀ h par hρT T ha) hs hb)

set_option maxHeartbeats 450000 in
/-- **The data of the cap tests at the class corners from the inputs of the route** (Lemmas 15.17, 15.23 and 15.24 and
Theorem 15.20): the corner atom read as `1` (`exists_scalarLetterAtom_reads`), with `e = h c₀` a scalar since the root
is one, read as `1`, its windows comparing with those at the root (`trace_spineWin_cut_eq_wemb`, `c₀` passing every
letter of `R`); at every class corner met by an atom below `e`, readings with one parity at the atoms below it reading
the normalized projection states within the arity bound of the coupons algebraically
(`exists_atomReadings_readsAlgebraicWithin_le`), the table of stored blocks (`exists_storedTable`) with algebraic
fitted coefficients, and the tests at the base data of the class corner; these class corners are finitely many,
pairwise orthogonal (`cls_orth`) and cover the atoms below `e` (`cls_cover_root`). -/
theorem nonempty_capClassFrameInputs (hs : I.datum.Snake) (hb : I.datum.StandardBends)
    (hRS : I.datum.RootScalarAt I.laws) (hroot : (Wc).Scalar I.datum.root) (hT : A.CapClassCornerTests hs hb) :
    Nonempty (RNatCapClassFrameInputs I A.W A.hW) := by
  classical
  obtain ⟨c₀, hc₀, hζc₀⟩ := exists_scalarLetterAtom_reads (W := Wc) (hWc) (Set.range wemb)
  have hcR : I.datum.LetterCentral I.laws c₀ := letterCentral_of_range_wemb I.laws A.hW hc₀.1.1
  have hc₀c : I.datum.prod c₀ c₀ = c₀ := hc₀.2.2.1
  have hζc : ∑ i, I.datum.reading i * c₀ i = 1 := hζc₀
  have hsplit := (Wc).split (hWc) fun a h => (wire_atom_split I A.W A.hW hatoms a h).1
  have : Finite (Wc).Atom := (Wc).finite_atom
  let f : AtomsBelow (Wc) (rootCut I c₀) → (I.datum.adjoinWire A.W).Reg → I.L.K := fun a =>
    (A.cls_cover_root c₀ hc₀ hζc₀ a.1 a.2).choose
  have hf : ∀ a, A.cls c₀ (f a) ∧ (I.datum.adjoinWire A.W).prod a.1.1 (f a) = a.1.1 := fun a =>
    (A.cls_cover_root c₀ hc₀ hζc₀ a.1 a.2).choose_spec
  have hκ : ∀ K : Set.range f, A.cls c₀ K.1 := fun K => by
    obtain ⟨a, ha⟩ := K.2
    rw [← ha]
    exact (hf a).1
  have : Finite (Set.range f) := (Set.finite_range f).to_subtype
  have key : ∀ K : Set.range f, Nonempty {B : RNatCapClassPart I A.W A.hW (Wc) (hWc)
      (I.datum.adjoinWire A.W).IsLetterCap // B.c = K.1} := by
    intro K
    have h := hκ K
    let Kk := A.corner c₀ hc₀ hζc₀ K.1 h
    obtain ⟨par, hread⟩ := exists_atomReadings_readsAlgebraicWithin_le Kk.hcl Kk.top Kk.finite Kk.hX (hWc) hsplit
      hc₀ (A.cls_below h) Kk.hinc (couponArityBound (I.datum.adjoinWire A.W).signature)
    let ρ0 : ∀ e : (Wc).Atom, (Wc).AtomReading Kk.Ch.ty ((Wc).dim ∘ Kk.Ch.ty) par e := fun _ =>
      ⟨fun _ => 0, fun _ _ => 0⟩
    let ρT : ∀ e : (Wc).Atom, (Wc).AtomReading Kk.Ch.ty ((Wc).dim ∘ Kk.Ch.ty) par e := fun e =>
      if h' : (I.datum.adjoinWire A.W).prod e.1 K.1 = e.1 then (hread ⟨e, h'⟩).choose else ρ0 e
    have hρe : ∀ e (h' : (I.datum.adjoinWire A.W).prod e.1 K.1 = e.1), ρT e = (hread ⟨e, h'⟩).choose :=
      fun e h' => dite_eq_left h'
    have hρT : ∀ e : (Wc).Atom, (I.datum.adjoinWire A.W).prod e.1 K.1 = e.1 → (ρT e).Laws :=
      fun e h' => by
        rw [hρe e h']
        exact (hread ⟨e, h'⟩).choose_spec.1
    have halg : ∀ e : (Wc).Atom, (I.datum.adjoinWire A.W).prod e.1 K.1 = e.1 →
        (ρT e).ReadsAlgebraicWithin Kk.CL Kk.X Kk.Ch (couponArityBound (I.datum.adjoinWire A.W).signature) :=
      fun e h' => by
        rw [hρe e h']
        exact (hread ⟨e, h'⟩).choose_spec.2
    obtain ⟨T⟩ := exists_storedTable Kk.hcl Kk.top Kk.finite Kk.hX (hWc) _ hρT
      (couponArityBound (I.datum.adjoinWire A.W).signature)
    have ha : (wireTableShared I A.W A.hW (hWc) par hρT T).BlockCoeffAlgebraic :=
      VerShared.blockCoeffAlgebraic_of_off _ (fun k l hl => T.fitCoeff_off k l hl)
        (fun k _ => T.fitCoeff_isAlgebraic_of_reads halg k _)
    obtain ⟨Tt⟩ := hT c₀ hc₀ hζc₀ K.1 h par ρT hρT T ha
    exact ⟨⟨Tt.toClassPart, rfl⟩⟩
  let part : Set.range f → RNatCapClassPart I A.W A.hW (Wc) (hWc) (I.datum.adjoinWire A.W).IsLetterCap :=
    fun K => (Classical.choice (key K)).1
  have hpart : ∀ K, (part K).c = K.1 := fun K => (Classical.choice (key K)).2
  refine ⟨{
    Wh := Wc
    hW := hWc
    c₀ := c₀
    hc₀S := hc₀.1.2
    hc₀c := hc₀c
    heS := (Wc).scalar_prod hroot hc₀.1.2
    hζ := by
      show ∑ i, I.datum.reading i * I.datum.prod I.datum.root c₀ i = 1
      rw [I.laws.reading_mul _ _ I.laws.root_central hcR.1, I.laws.reading_root, one_mul, hζc]
    hwin := fun t c' hd ℓ ℓ' n h1 h2 =>
      trace_spineWin_cut_eq_wemb A.W I.laws A.hW hs hb hRS (star_root_of_laws I.laws) hcR hc₀c t c' hd ℓ ℓ' n h1 h2
    Q := (I.datum.adjoinWire A.W).IsLetterCap
    hPQ := fun _ hk => isLetterCap_wembCoupon A.W hk
    κ := Set.range f
    finκ := Fintype.ofFinite _
    part := part
    below := fun K => by
      rw [hpart K]
      exact A.cls_below (hκ K)
    orth := fun K K' hKK => by
      rw [hpart K, hpart K']
      exact A.cls_orth (hκ K) (hκ K') (fun e => hKK (Subtype.ext e))
    cover := fun e he => ⟨⟨f ⟨e, he⟩, ⟨e, he⟩, rfl⟩, by
      rw [hpart]
      exact (hf ⟨e, he⟩).2⟩ }⟩

end EntryRouteClassInputs

end Corner

end SymPlGH.Evaluation.Odd.Record

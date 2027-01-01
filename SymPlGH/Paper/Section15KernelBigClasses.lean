module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapFrameCornerClass
public import SymPlGH.Paper.Section15CapPairingAll
public import SymPlGH.Paper.Section15SlotTransitive

/-!
# Classes of cuts covering every atom below the corner

At the inputs of the route at the class corners (`EntryRouteClassInputs`), let `c₀` be the atom read
as one of the scalars passing the embedded letters. Every atom `e` below `c₀` is the slot translate of
an atom read as one (`EntryForm.WholeLifts.exists_slot_reads`), so it is covered by a class corner
(`EntryRouteClassInputs.cls_cover`), not only the atoms below `h c₀`. At every such class corner the
tests of the cap tests give a class part with its own shared data and readings, the window states at
every atom below it (`CapFrameTestsPass.toClassPart`). These class parts are finitely many, pairwise
orthogonal and cover every atom below `c₀` (`BigClasses`, `EntryRouteClassInputs.nonempty_bigClasses`).

With the root a scalar of the whole lifts, they are in particular data of the cap tests at the class
corners below `c₀` (`BigClasses.toFrameInputs`), whose prefix test at the atoms below `h c₀` is used
for the liveness of the prefixes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.SupportTest

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}

/-- **Class parts covering every atom below the corner atom**: the atom `c₀` read as one of the
scalars passing the embedded letters, and finitely many class parts at pairwise orthogonal class
corners below `c₀`, every atom below `c₀` lying below one of them. -/
structure BigClasses (I : OddRecordInputs D period) (W : I.datum.WireLetters) (hWl : W.Laws)
    (Wh : (I.datum.adjoinWire W).WholeLifts (adjoinWire_laws I.laws hWl)) (hW : Wh.Laws) : Type 1 where
  c₀ : (I.datum.adjoinWire W).Reg → I.L.K
  hc₀ : (Wh.scalarLetterAlgebra hW (Set.range wemb)).IsAtom c₀
  hζ : ∑ i, (I.datum.adjoinWire W).reading i * c₀ i = 1
  κ : Type
  [finκ : Fintype κ]
  part : κ → RNatCapClassPart I W hWl Wh hW (I.datum.adjoinWire W).IsLetterCap
  below : ∀ K, I.datum.prod (part K).c c₀ = (part K).c
  orth : ∀ K K', K ≠ K' → I.datum.prod (part K).c (part K').c = 0
  cover : ∀ e : Wh.Atom, I.datum.prod e.1 c₀ = e.1 → ∃ K, I.datum.prod e.1 (part K).c = e.1
  pairs : ∀ K, (part K).PairsAtAll

attribute [instance] BigClasses.finκ

namespace EntryRouteClassInputs

variable {I : OddRecordInputs D period} {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a}
  (A : EntryRouteClassInputs I hatoms)

set_option hygiene false in
local notation "Wc" => WireCell.lifts A.C

set_option hygiene false in
local notation "hWc" => WireCell.lifts_laws A.hC

set_option maxHeartbeats 450000 in
/-- **Class parts covering every atom below the corner atom** at the inputs of the route at the
class corners: every atom below `c₀` is covered by a class corner through the slot move carrying it
to an atom read as one; at every class corner met by an atom below `c₀`, readings with one parity at
the atoms below it, the table of stored blocks and the tests at the base data give a class part. -/
theorem nonempty_bigClasses (hs : I.datum.Snake) (hb : I.datum.StandardBends) (hT : A.CapClassCornerTestsAll hs hb) :
    Nonempty (BigClasses I A.W A.hW (Wc) (hWc)) := by
  classical
  obtain ⟨c₀, hc₀, hζc₀⟩ := exists_scalarLetterAtom_reads (W := Wc) (hWc) (Set.range wemb)
  have hsplit := (Wc).split (hWc) fun a h => (wire_atom_split I A.W A.hW hatoms a h).1
  have : Finite (Wc).Atom := (Wc).finite_atom
  have hcov : ∀ e : AtomsBelow (Wc) c₀, ∃ c, A.cls c₀ c ∧ (I.datum.adjoinWire A.W).prod e.1.1 c = e.1.1 := by
    intro e
    obtain ⟨g, hg⟩ := EntryForm.WholeLifts.exists_slot_reads (hWc) (fun g => by
      show g ∈ A.C.slotGroup
      rw [A.hslot]
      exact Subgroup.mem_top g)
      e.1
    have hg' : ∑ i, (I.datum.adjoinWire A.W).reading i *
        ((I.datum.adjoinWire A.W).slotAction g⁻¹⁻¹ *ᵥ e.1.1) i = 1 := by rw [inv_inv]; exact hg
    exact A.cls_cover c₀ hc₀ hζc₀ e.1 e.2 g⁻¹ hg'
  let f : AtomsBelow (Wc) c₀ → (I.datum.adjoinWire A.W).Reg → I.L.K := fun a => (hcov a).choose
  have hf : ∀ a, A.cls c₀ (f a) ∧ (I.datum.adjoinWire A.W).prod a.1.1 (f a) = a.1.1 := fun a => (hcov a).choose_spec
  have hκ : ∀ K : Set.range f, A.cls c₀ K.1 := fun K => by
    obtain ⟨a, ha⟩ := K.2
    rw [← ha]
    exact (hf a).1
  have : Finite (Set.range f) := (Set.finite_range f).to_subtype
  have key : ∀ K : Set.range f, Nonempty {B : RNatCapClassPart I A.W A.hW (Wc) (hWc)
      (I.datum.adjoinWire A.W).IsLetterCap // B.c = K.1 ∧ B.PairsAtAll} := by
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
    obtain ⟨Tt, hTt⟩ := hT c₀ hc₀ hζc₀ K.1 h par ρT hρT T ha
    exact ⟨⟨Tt.toClassPart, rfl, hTt⟩⟩
  let part : Set.range f → RNatCapClassPart I A.W A.hW (Wc) (hWc) (I.datum.adjoinWire A.W).IsLetterCap :=
    fun K => (Classical.choice (key K)).1
  have hpart : ∀ K, (part K).c = K.1 := fun K => (Classical.choice (key K)).2.1
  exact ⟨{
    c₀ := c₀
    hc₀ := hc₀
    hζ := hζc₀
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
      exact (hf ⟨e, he⟩).2⟩
    pairs := fun K => (Classical.choice (key K)).2.2 }⟩

end EntryRouteClassInputs

namespace BigClasses

variable {I : OddRecordInputs D period} {W : I.datum.WireLetters} {hWl : W.Laws}
  {Wh : (I.datum.adjoinWire W).WholeLifts (adjoinWire_laws I.laws hWl)} {hW : Wh.Laws}
  (B : BigClasses I W hWl Wh hW)

/-- The corner atom passes every letter of `R`. -/
theorem letterCentral_c₀ : I.datum.LetterCentral I.laws B.c₀ := letterCentral_of_range_wemb I.laws hWl B.hc₀.1.1

/-- **The class parts covering every atom below the corner are data of the cap tests at the class
corners below it**, when the root is a scalar of the whole lifts. -/
def toFrameInputs (hs : I.datum.Snake) (hb : I.datum.StandardBends) (hRS : I.datum.RootScalarAt I.laws)
    (hroot : Wh.Scalar I.datum.root) : RNatCapClassFrameInputs I W hWl where
  Wh := Wh
  hW := hW
  c₀ := B.c₀
  hc₀S := B.hc₀.1.2
  hc₀c := B.hc₀.2.2.1
  heS := Wh.scalar_prod hroot B.hc₀.1.2
  hζ := by
    show ∑ i, I.datum.reading i * I.datum.prod I.datum.root B.c₀ i = 1
    rw [I.laws.reading_mul _ _ I.laws.root_central B.letterCentral_c₀.1, I.laws.reading_root, one_mul]
    exact B.hζ
  hwin := fun t c' hd ℓ ℓ' n h1 h2 =>
    trace_spineWin_cut_eq_wemb W I.laws hWl hs hb hRS (star_root_of_laws I.laws) B.letterCentral_c₀
      B.hc₀.2.2.1 t c' hd ℓ ℓ' n h1 h2
  Q := (I.datum.adjoinWire W).IsLetterCap
  hPQ := fun _ hk => isLetterCap_wembCoupon W hk
  κ := B.κ
  part := B.part
  below := B.below
  orth := B.orth
  cover := fun e he => B.cover e (by
    have hcc : I.datum.prod B.c₀ B.c₀ = B.c₀ := B.hc₀.2.2.1
    calc I.datum.prod e.1 B.c₀ = I.datum.prod (I.datum.prod e.1 (rootCut I B.c₀)) B.c₀ := by rw [he]
      _ = I.datum.prod e.1 (rootCut I B.c₀) := by
          show I.datum.prod (I.datum.prod e.1 (I.datum.prod I.datum.root B.c₀)) B.c₀ =
            I.datum.prod e.1 (I.datum.prod I.datum.root B.c₀)
          rw [I.datum.prod_assoc I.laws, I.datum.prod_assoc I.laws, hcc]
      _ = e.1 := he)

end BigClasses

end SymPlGH.Paper.SupportTest

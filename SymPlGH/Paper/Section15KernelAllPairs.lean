module

public import SymPlGH.Paper.Section15KernelLive
public import SymPlGH.Paper.Section15KernelPairs

/-!
# The second test of Lemma 15.23 at all pairs of cuts below the root

At the inputs of the route at the class corners, with the root a scalar of the whole lifts and
pairing programs correct at every atom below each class corner, the kernel test at the root is
decided by one test at each pair of cuts `e, e' ≤ h` (`EntryRouteClassInputs.nonempty_kernelInputs_allPairs`):

* every cut `e ≤ h` is a slot translate `α_g b` of a cut `b ≤ h c₀` (`exists_slot_translate_below`);
  the second cut is carried by the same move, `e' = α_g a'`;
* if `a'` does not lie below the class corner of `b`, the trace of the two window operators at the
  pair vanishes (`trace_slotPair_eq_zero_of_not_below`, `trace_slotPair_eq_zero_of_classes`);
* otherwise the trace does not vanish exactly when the prefixes live at `e` and `e'`
  (`exists_liveProgram`), the moved left words reach one atom, the window pieces agree and the
  window densities of the class pair to a nonzero value (`trace_slotPair_ne_zero_iff_class`),
  which the programs of the class decide on the moved codes of the labels (`movePair`).

No cut is singled out and no comparison of window traces at different cuts is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.SupportTest

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts
open VerificationInput (movedLabels)
open Bend (IsFlatTreeState readAll)

local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "NB" => natBitEncoding
local notation "BB" => boolBitEncoding

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}

section Atoms

variable {I : OddRecordInputs D period} {W : I.datum.WireLetters} {hWl : W.Laws}

set_option hygiene false in
local notation "RW" => I.datum.adjoinWire W

/-- **An atom read as one lies below the root** when the root is a scalar of the whole lifts. -/
theorem prod_root_of_reads {Wh : (RW).WholeLifts (adjoinWire_laws I.laws hWl)} (hroot : Wh.Scalar (RW).root)
    (e : Wh.Atom) (he : ∑ i, (RW).reading i * e.1 i = 1) : (RW).prod e.1 (RW).root = e.1 := by
  have laws := adjoinWire_laws I.laws hWl
  rcases atom_prod_cases e hroot (star_root_of_laws laws) laws.root_idem with h | h
  · exact h
  · exfalso
    have hr := laws.reading_mul e.1 (RW).root e.2.1.1 laws.root_central
    rw [h, he, laws.reading_root, mul_one] at hr
    simp at hr

/-- **Every atom below the cut of the data at the class corners is one of its atoms.** -/
theorem mem_atoms (F : RNatCapClassFrameInputs I W hWl) (e : F.Wh.Atom)
    (he : (RW).prod e.1 (rootCut I F.c₀) = e.1) : (⟨e, he⟩ : AtomsBelow F.Wh (rootCut I F.c₀)) ∈ F.atoms := by
  classical
  by_contra hn
  apply e.2.2.2.2.1
  have hs : (RW).prod e.1 (rootCut I F.c₀) = ∑ a ∈ F.atoms, (RW).prod e.1 a.1.1 := by
    rw [← EntryForm.prod_finsum_right, ← F.sum_atoms]
  rw [he] at hs
  rw [hs]
  refine Finset.sum_eq_zero fun a ha => ?_
  rcases atom_eq_or_orth e a.1 with h | h
  · exfalso
    apply hn
    have : a = ⟨e, he⟩ := Subtype.ext h.symm
    rw [← this]
    exact ha
  · exact h

end Atoms

namespace EntryRouteClassInputs

variable {I : OddRecordInputs D period} {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a}
  (A : EntryRouteClassInputs I hatoms)

set_option hygiene false in
local notation "Wc" => WireCell.lifts A.C

set_option hygiene false in
local notation "hWc" => WireCell.lifts_laws A.hC

set_option hygiene false in
local notation "RW" => I.datum.adjoinWire A.W

set_option hygiene false in
local notation "LW" => adjoinWire_laws I.laws A.hW

theorem mem_slotGroup' (g : (RW).Perms) : g ∈ (Wc).slotGroup := by
  show g ∈ A.C.slotGroup
  rw [A.hslot]
  exact Subgroup.mem_top g

/-- **Every cut below the root is a slot translate of a cut below `h c₀`.** -/
theorem exists_slot_translate_below (Bg : BigClasses I A.W A.hW (Wc) (hWc)) (hs : I.datum.Snake)
    (hb : I.datum.StandardBends) (hRS : I.datum.RootScalarAt I.laws) (hroot : (Wc).Scalar I.datum.root)
    (e : (Bg.toFrameInputs hs hb hRS hroot).Wh.Atom) :
    ∃ (g : (RW).Perms) (b : (Bg.toFrameInputs hs hb hRS hroot).atoms), e.1 = (RW).slotAction g *ᵥ b.1.1.1 := by
  obtain ⟨g, e', he'c, he'r, hee⟩ := EntryForm.WholeLifts.exists_slot_below (hWc) ((mem_slotGroup' A)) Bg.hc₀ Bg.hζ e
  have hc₀c : I.datum.prod Bg.c₀ Bg.c₀ = Bg.c₀ := Bg.hc₀.2.2.1
  have he'h : (RW).prod e'.1 (RW).root = e'.1 := prod_root_of_reads (hWl := A.hW) hroot e' he'r
  have hcut : (RW).prod e'.1 (rootCut I Bg.c₀) = e'.1 := by
    show I.datum.prod e'.1 (I.datum.prod I.datum.root Bg.c₀) = e'.1
    rw [← I.datum.prod_assoc I.laws]
    have h1 : I.datum.prod e'.1 I.datum.root = e'.1 := he'h
    rw [h1]
    exact he'c
  exact ⟨g, ⟨⟨e', hcut⟩, mem_atoms (Bg.toFrameInputs hs hb hRS hroot) e' hcut⟩, hee⟩

/-- **The kernel test at the root at all pairs of cuts** (Lemma 15.23, the second test): at the
inputs of the route at the class corners, with the root a scalar of the whole lifts and the tests
of the cap tests at the class corners with pairing programs correct below each class corner, the
disjunction of one test at each pair of cuts `e, e' ≤ h` decides the kernel at the root. -/
theorem nonempty_kernelInputs_allPairs (hs : I.datum.Snake) (hb : I.datum.StandardBends)
    (hRS : I.datum.RootScalarAt I.laws) (hroot : (Wc).Scalar I.datum.root) (hT : A.CapClassCornerTestsAll hs hb)
    (hp : (RW).PivotalBends') : Nonempty (RootKernelWembInputs I) := by
  classical
  obtain ⟨Bg⟩ := nonempty_bigClasses A hs hb hT
  set F := Bg.toFrameInputs hs hb hRS hroot with hFdef
  have : Finite F.Wh.Atom := F.Wh.finite_atom
  let hfin : ∀ K, Fintype (F.reading K).Atom := fun K =>
    @Fintype.ofFinite (AtomsBelow F.Wh (F.part K).c) inferInstance
  have hr : ∀ a, (RW).readerCount a ≤ I.d := readerCount_le_of_code (R := RW) I.code
  have htr : ∀ e : F.Wh.Atom, (RW).prod e.1 (RW).root = e.1 →
      ∃ (g : (RW).Perms) (b : F.atoms), e.1 = (RW).slotAction g *ᵥ b.1.1.1 :=
    fun e _ => exists_slot_translate_below A Bg hs hb hRS hroot e
  obtain ⟨lv, hlv⟩ := exists_liveProgram F hs hb hp hr htr
  obtain ⟨S, hS⟩ := exists_sum_atomsBelow (W := Wc) hroot (star_root_of_laws (LW)) (LW).root_idem
  choose lp hlp using fun K => exists_leftPrinter_wemb A.W I.laws I.datum.IsLetterCap I.code hr (F.part K).pieceAt
  choose wp hwp using fun K => exists_windowPrinter_wemb A.W I.laws I.datum.IsLetterCap I.code hr
    (F.part K).pieceAt
  choose aut haut using fun K (a : (F.reading K).Atom) => (F.reading K).toWindowAtoms.exists_trmCodeProgram a
  -- the data of a cut below the root: the move, the cut below `h c₀`, its class
  have hbc₀ : ∀ b : F.atoms, (RW).prod b.1.1.1 Bg.c₀ = b.1.1.1 := fun b => F.cover b.1.1 b.1.2 |>.elim
    fun K hK0 => by
      have hK : (RW).prod b.1.1.1 (F.part K).c = b.1.1.1 := hK0
      have h1 := Bg.below K
      calc (RW).prod b.1.1.1 Bg.c₀ = (RW).prod ((RW).prod b.1.1.1 (F.part K).c) Bg.c₀ := by rw [hK]
        _ = (RW).prod b.1.1.1 ((RW).prod (F.part K).c Bg.c₀) := (RW).prod_assoc (LW) _ _ _
        _ = b.1.1.1 := by
          have h1' : (RW).prod (F.part K).c Bg.c₀ = (F.part K).c := h1
          rw [h1', hK]
  let gOf : F.Wh.Atom → (RW).Perms := fun e =>
    if he : (RW).prod e.1 (RW).root = e.1 then (htr e he).choose else 1
  let bOf : ∀ e : F.Wh.Atom, (RW).prod e.1 (RW).root = e.1 → F.atoms := fun e he => (htr e he).choose_spec.choose
  have hgb : ∀ e he, e.1 = (RW).slotAction (gOf e) *ᵥ (bOf e he).1.1.1 := fun e he => by
    show e.1 = (RW).slotAction (if he : (RW).prod e.1 (RW).root = e.1 then (htr e he).choose else 1) *ᵥ _
    rw [dite_eq_left he]
    exact (htr e he).choose_spec.choose_spec
  let KOf : F.atoms → F.κ := fun b => (Bg.cover b.1.1 (hbc₀ b)).choose
  have hKOf : ∀ b, (RW).prod b.1.1.1 (F.part (KOf b)).c = b.1.1.1 := fun b => (Bg.cover b.1.1 (hbc₀ b)).choose_spec
  let aOf : F.Wh.Atom → (RW).Perms → F.Wh.Atom := fun e' g => slotAtom (hWc) g⁻¹ ((mem_slotGroup' A) g⁻¹) e'
  have haOf : ∀ e' g, e'.1 = (RW).slotAction g *ᵥ (aOf e' g).1 := fun e' g => by
    show e'.1 = (RW).slotAction g *ᵥ ((RW).slotAction g⁻¹ *ᵥ e'.1)
    rw [Matrix.mulVec_mulVec, ← (LW).slotAction_mul, mul_inv_cancel, (LW).slotAction_one, Matrix.one_mulVec]
  -- the test at one pair
  let pp : AtomsBelow (Wc) (RW).root → AtomsBelow (Wc) (RW).root →
      Program ((ℕ × (List ExprToken × List (Fin I.d))) × List (Fin I.d)) Bool
        (prodBitEncoding (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding I.d))))
          (listBitEncoding (finBitEncoding I.d))) BB := fun e e' =>
    let b := bOf e.1 e.2
    let g := gOf e.1
    let K := KOf b
    let a' := aOf e'.1 g
    if ha' : (RW).prod a'.1 (F.part K).c = a'.1 then
      andBoolProgram.comp (((lv e.1).comp (projectFirst _ _)).fanout (andBoolProgram.comp
        (((lv e'.1).comp (VerShared.secondInput (d := I.d))).fanout
          (anyOfPrograms ((Finset.univ : Finset (F.reading K).Atom).toList.map fun k =>
            (VerShared.kpTriple (F.reading K) (constant _ BB true) (fun _ => 0)
              (fun a => (aut K a).comp (lp K)) (wp K) (F.part K).qp ⟨b.1.1, hKOf b⟩ ⟨a', ha'⟩ k).comp
              (movePair (R := RW) I.code g⁻¹))))))
    else constant _ BB false
  refine nonempty_kernelInputs_of_pairTests I A.W A.hW hr hs hb S (fun a => a.1.1) (fun a _ => a.1.2.2.1)
    (fun a _ => a.1.2.2.2.1) hS pp ?_
  intro w t c hd ℓ ℓ' j hj htop htop' hl hl' e _ e' _
  obtain ⟨ht, hc, hnat, hQc⟩ := shapes_of_wembDom A.W I.laws A.hW F.hPQ hd
  have hm := (topLabel_movedLabels_eq_one_iff (gOf e.1)⁻¹ _ ℓ).mpr htop
  have hm' := (topLabel_movedLabels_eq_one_iff (gOf e.1)⁻¹ _ ℓ').mpr htop'
  have hml := (lastLab_movedLabels_eq_one_iff (gOf e.1)⁻¹ _ ℓ (j + 1)).mpr hl
  have hml' := (lastLab_movedLabels_eq_one_iff (gOf e.1)⁻¹ _ ℓ' (j + 1)).mpr hl'
  have hj1 : j + 1 < (RW).capCount (Expr.comp (readAll t) c) := by simp only [RecordDatum.capCount]; omega
  have hdl : (RW).depthLab (Expr.comp (readAll t) c) ℓ (j + 1) = 1 :=
    ((RW).depthLab_eq_lastLab _ ℓ (j + 1) hj1).trans hl
  have hdl' : (RW).depthLab (Expr.comp (readAll t) c) ℓ' (j + 1) = 1 :=
    ((RW).depthLab_eq_lastLab _ ℓ' (j + 1) hj1).trans hl'
  set b := bOf e.1 e.2 with hbdef
  set g := gOf e.1 with hgdef
  set K := KOf b with hKdef
  set a' := aOf e'.1 g with ha'def
  have hze : e.1.1 = (RW).slotAction g *ᵥ b.1.1.1 := hgb e.1 e.2
  have hze' : e'.1.1 = (RW).slotAction g *ᵥ a'.1 := haOf e'.1 g
  by_cases ha' : (RW).prod a'.1 (F.part K).c = a'.1
  · have hpp : pp e e' = andBoolProgram.comp (((lv e.1).comp (projectFirst _ _)).fanout (andBoolProgram.comp
        (((lv e'.1).comp (VerShared.secondInput (d := I.d))).fanout
          (anyOfPrograms ((Finset.univ : Finset (F.reading K).Atom).toList.map fun k =>
            (VerShared.kpTriple (F.reading K) (constant _ BB true) (fun _ => 0)
              (fun a => (aut K a).comp (lp K)) (wp K) (F.part K).qp ⟨b.1.1, hKOf b⟩ ⟨a', ha'⟩ k).comp
              (movePair (R := RW) I.code g⁻¹)))))) := dite_eq_left ha'
    rw [hpp, Program.comp_run, Program.fanout_run, andBoolProgram_run, Bool.and_eq_true, Program.comp_run,
      projectFirst_run, Program.comp_run, Program.fanout_run, andBoolProgram_run, Bool.and_eq_true,
      Program.comp_run, VerShared.secondInput_run, anyOfPrograms_run,
      hlv e.1 e.2 t c hd ℓ j hj.le htop hl, hlv e'.1 e'.2 t c hd ℓ' j hj.le htop' hl',
      trace_slotPair_ne_zero_iff_class F t c hd ℓ ℓ' j hj htop htop' hl hl' g K ⟨b.1.1, hKOf b⟩ ⟨a', ha'⟩ hze hze']
    have hlive1 : (∃ s, (RW).spineNZ (LW) (Expr.comp (readAll t) c) ℓ ((RW).cutStart e.1.1 s) (j + 1)) ↔
        ∃ s, (RW).spineNZ (LW) (Expr.comp (readAll t) c) (movedLabels g⁻¹ _ ℓ)
          ((RW).cutStart ((F.reading K).cut ⟨b.1.1, hKOf b⟩) s) (j + 1) := by
      rw [hze]
      exact exists_spineNZ_cutStart_slot (LW) g b.1.1.1 _ ℓ (j + 1) hj1.le hdl
    have hlive2 : (∃ s, (RW).spineNZ (LW) (Expr.comp (readAll t) c) ℓ' ((RW).cutStart e'.1.1 s) (j + 1)) ↔
        ∃ s, (RW).spineNZ (LW) (Expr.comp (readAll t) c) (movedLabels g⁻¹ _ ℓ')
          ((RW).cutStart ((F.reading K).cut ⟨a', ha'⟩) s) (j + 1) := by
      rw [hze']
      exact exists_spineNZ_cutStart_slot (LW) g a'.1 _ ℓ' (j + 1) hj1.le hdl'
    rw [hlive1, hlive2]
    refine and_congr_right fun hl1 => and_congr_right fun hl2 => ?_
    have hrp : ∀ (m : Expr.Labels (RW).Perms (RW).readerCount (Expr.comp (readAll t) c)) (a k : (F.reading K).Atom),
        ((aut K a).comp (lp K)).run (j, ((Expr.comp (readAll t) c).tokens, Expr.encode I.code hr _ m)) =
          (F.reading K).toWindowAtoms.optCode (some k) ↔
        (F.reading K).trm a (leftOfSel (wembSel A.W (I.datum.pieceOfTable (F.part K).pieceAt))
          (Expr.comp (readAll t) c) m j) = some k := by
      intro m a k
      rw [Program.comp_run, hlp K t c hd m j, haut K a]
      exact (F.reading K).toWindowAtoms.optCode.injective.eq_iff
    constructor
    · rintro ⟨q, hq, hrun⟩
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hq
      rw [Program.comp_run, movePair_run (R := RW) I.code hr] at hrun
      obtain ⟨-, -, h3, h4, h5, h6⟩ := (VerShared.kpTriple_run (F.reading K) _ _ _ _ _ _ _ _ _).1 hrun
      have hk := (hrp _ _ k).mp h3
      have hk' := (hrp _ _ k).mp h4
      have hM : (F.part K).V.capWindowPiecesOf (wembSel A.W (I.datum.pieceOfTable (F.part K).pieceAt) (readAll t)
            (movedLabels g⁻¹ _ ℓ).2.1) (Expr.comp (readAll t) c) (movedLabels g⁻¹ _ ℓ) j =
          (F.part K).V.capWindowPiecesOf (wembSel A.W (I.datum.pieceOfTable (F.part K).pieceAt) (readAll t)
            (movedLabels g⁻¹ _ ℓ').2.1) (Expr.comp (readAll t) c) (movedLabels g⁻¹ _ ℓ') j := by
        exact (hwp K t c hd _ j).symm.trans (h5.trans (hwp K t c hd _ j))
      exact ⟨k, hk, hk', hM, (Bg.pairs K t c hd _ _ j hj hm hm' hml hml' ⟨b.1.1, hKOf b⟩ ⟨a', ha'⟩ k hl1 hl2 hk hk'
        hM).mp h6⟩
    · rintro ⟨k, hk, hk', hM, hpair⟩
      refine ⟨_, List.mem_map.mpr ⟨k, Finset.mem_toList.mpr (Finset.mem_univ k), rfl⟩, ?_⟩
      rw [Program.comp_run, movePair_run (R := RW) I.code hr]
      refine (VerShared.kpTriple_run (F.reading K) _ _ _ _ _ _ _ _ _).2 ⟨constant_run _ _ _ _, constant_run _ _ _ _, (hrp _ _ k).mpr hk, (hrp _ _ k).mpr hk', ?_,
        (Bg.pairs K t c hd _ _ j hj hm hm' hml hml' ⟨b.1.1, hKOf b⟩ ⟨a', ha'⟩ k hl1 hl2 hk hk' hM).mpr hpair⟩
      exact (hwp K t c hd _ j).trans (hM.trans (hwp K t c hd _ j).symm)
  · have hpp : pp e e' = constant _ BB false := dite_eq_right ha'
    rw [hpp, constant_run]
    simp only [Bool.false_eq_true, false_iff, ne_eq, not_not]
    by_cases hc₀ : (RW).prod a'.1 Bg.c₀ = a'.1
    · obtain ⟨K', hK'⟩ := Bg.cover a' hc₀
      have hKK : K ≠ K' := fun h => ha' (h ▸ hK')
      exact trace_slotPair_eq_zero_of_classes F t c hd ℓ ℓ' j hj htop htop' hl hl' g K K' hKK
        ⟨b.1.1, hKOf b⟩ ⟨a', hK'⟩ hze hze'
    · exact trace_slotPair_eq_zero_of_not_below (hWl := A.hW) Bg.hc₀ t c hd ℓ ℓ' j htop htop' g b.1.1 a' (hbc₀ b) hc₀ hze hze'

end EntryRouteClassInputs

end SymPlGH.Paper.SupportTest

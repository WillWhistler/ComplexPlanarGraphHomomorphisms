module

public import SymPlGH.Evaluation.Odd.Record.RefinedExtended
public import SymPlGH.Evaluation.Odd.Record.ReadImgAppend
public import SymPlGH.Evaluation.Odd.Record.FrobFusedFrame
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The readers of refined fused letters on the lines of the merged frame (Lemmas 15.17 and 13.19)

Lemmas 13.19, 13.27 and 15.17.

The refined readers `E′ = (E_c Θ_i)` of head cuts `E_c` read on their legs (`HeadCuts.refinedExtended`) are read along
the legs of `Θ_i` followed by the legs of the cut. Their coordinates are read by the lines of the merged frame reading
those of `Θ_i` and of the cut (`ResolvedChargedData.refinedReadImg`). On a line of a sort off the legs of the cut the
legs of the cut read nothing (`MergedFrame.wordLineReaders_append`), so the readers of `E′` are actual when those of
`Θ_i` are and the readers on the legs of the cut are (`CodeRanges.fusedReadersActual_refined`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.MergedFrame

open SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Record

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} {MF : MergedFrame σ slots k}
  {l1 l2 : List σ} {A : Fin l1.length → Type} {B : Fin l2.length → Type} [∀ t, Fintype (A t)]
  [∀ t, Fintype (B t)] {fA : ∀ t, Fin (slots (l1.get t)) → A t → Fin k → ℂ}
  {fB : ∀ t, Fin (slots (l2.get t)) → B t → Fin k → ℂ}

/-- A sum over the positions of a concatenation of lists: the positions of the first list, then those of the
second. -/
theorem sum_append_idx {M : Type} [AddCommMonoid M] (f : Fin (l1 ++ l2).length → M) :
    ∑ t, f t = ∑ u, f (ReaderSystem.leftIdx u) + ∑ u, f (ReaderSystem.rightIdx u) := by
  rw [← (finCongr (by simp : l1.length + l2.length = (l1 ++ l2).length)).sum_comp f, Fin.sum_univ_add]
  rfl

/-- **The line readers along a concatenation of lists, at a line of a sort off the second list**, are those of the
first list: the coordinates of the second list are carried by lines of its sorts. -/
theorem wordLineReaders_append {Y : Type} [Fintype Y] [DecidableEq Y] {β : Type} (aA : ∀ t, A t → β)
    (aB : ∀ t, B t → β) (φ : β → Matrix Y Y ℂ) (rdA : ∀ t, MF.ReadImg (l1.get t) (fA t))
    (rdB : ∀ t, MF.ReadImg (l2.get t) (fB t)) (c : MF.P) (hc : MF.sortP c ∉ l2) :
    MF.wordLineReaders (ReadImg.append rdA rdB) (fun t x => φ (ReaderSystem.appendAct aA aB t x)) c =
      MF.wordLineReaders rdA (fun t x => φ (aA t x)) c := by
  unfold wordLineReaders
  rw [sum_append_idx]
  have hr : ∑ u : Fin l2.length, MF.readLineReaders (ReadImg.append rdA rdB (ReaderSystem.rightIdx u))
      (fun x => φ (ReaderSystem.appendAct aA aB (ReaderSystem.rightIdx u) x)) c = 0 := by
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun x _ => ite_eq_right_iff.mpr fun e => (hc ?_).elim
    rw [e, (ReadImg.append rdA rdB (ReaderSystem.rightIdx u)).line_sort, ReaderSystem.get_rightIdx]
    exact List.mem_iff_get.mpr ⟨u, rfl⟩
  rw [hr, add_zero]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold readLineReaders
  refine Fintype.sum_equiv (Equiv.cast (ReaderSystem.appendTy_left u)) _ _ fun x => ?_
  rw [ReadImg.append_line_left]
  dsimp only
  rw [ReaderSystem.appendAct_left]
  rfl

end SymPlGH.Evaluation.Frames.MergedFrame

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word SymPlGH.Even.Record PhysicalFrame SymPlGH.Evaluation.Frames.CodeFamily
open ResolvedChargedData.ExtendedReaders
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period]

open scoped Notation.Lp Notation.cw

namespace ResolvedChargedData

section RefinedLines

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {Lt : ResolvedLetters R.toSlotFrame (2 * period) (fun _ => q)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
  (X : ResolvedChargedData D period R.toSlotFrame Lt letterSort lrd)
  {E : X.ExtendedReaders} {H : E.HeadCuts} {HL : H.Legs} (LR : H.LegReads HL)

/-- **The coordinates of the refined readers are read by the lines of the merged frame**: along the legs of `Θ_i` by
the lines reading `Θ_i`, along the legs of the cut by the lines reading the cut. -/
abbrev refinedReadImg (rd : ∀ j t, R.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (rdL : ∀ j t, R.toMergedFrameFull.ReadImg ((HL.w j).get t) (LR.img j t)) :
    ∀ j t, R.toMergedFrameFull.ReadImg (((H.refinedExtended HL LR).rs j).w.get t)
      ((H.refinedExtended HL LR).img j t) :=
  fun j => MergedFrame.ReadImg.append (rd j) (rdL j)

/-- **The line readers of the refined readers on a line of a sort off the legs of the cut** are those of `Θ_i`. -/
theorem fusedLineReaders_refined (rd : ∀ j t, R.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (rdL : ∀ j t, R.toMergedFrameFull.ReadImg ((HL.w j).get t) (LR.img j t)) (a : Fin 2)
    (c : R.toMergedFrameFull.P) (hc : R.toMergedFrameFull.sortP c ∉ HL.w a) :
    X.fusedLineReaders R (H.refinedExtended HL LR) (ResolvedChargedData.refinedReadImg R X LR rd rdL) a c =
      X.fusedLineReaders R E rd a c := by
  unfold ResolvedChargedData.fusedLineReaders
  exact MergedFrame.wordLineReaders_append (E.act a) (LR.act a)
    (fun M => M.submatrix (X.fusedCoord E a) (X.fusedCoord E a)) (rd a) (rdL a) c hc

end RefinedLines

end ResolvedChargedData

namespace CodeRanges

section Refined

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {V W : ℕ → F.Carrier (Fin q)}
  (Cr : CodeRanges D period F V W) (Cd : F.Coords) {k : ℕ} (R : Cd.FrameResolution k)
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort lrd)

/-- **A line reader of a fused letter is actual at a sort**: its coaction on the lines of the sort is a member from
the chart of the fused letter to the chart of the code of the sort and the chart of the fused letter. -/
def LineActual (E : X.ExtendedReaders) (a : Fin 2) (s : σ)
    (M : F.LineP → Matrix (Fin ((X.fusedDatum E).letterDim a)) (Fin ((X.fusedDatum E).letterDim a)) ℂ) : Prop :=
  (fun (cy : (F.code s).H × Fin ((X.fusedDatum E).letterDim a)) y => M (⟨s, cy.1⟩ : F.LineP) cy.2 y) ∈
    (Lp).currentCodeMapBank
    (shores (cw (X.pairOf a))) (Fin.append (shores (Cr.amb s)) (shores (cw (X.pairOf a))))
    (currents (cw (X.pairOf a))) (Fin.append (currents (Cr.amb s)) (currents (cw (X.pairOf a))))
    (X.fusedChart E a) (orderedProductChart (Cr.codeChart s) (X.fusedChart E a))

/-- **The reader of a fused letter is actual at a leg** of its reader system. -/
abbrev FusedLegActual (E : X.ExtendedReaders)
    (rd : ∀ j t, R.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t)) (a : Fin 2)
    (t : Fin (E.rs a).w.length) : Prop :=
  Cr.LineActual Cd R X E a ((E.rs a).w.get t) (X.fusedLineReaders R E rd a)

/-- The line condition respects pointwise equality. -/
theorem lineActual_congr {E : X.ExtendedReaders} {a : Fin 2} {s : σ}
    {M M' : F.LineP → Matrix (Fin ((X.fusedDatum E).letterDim a)) (Fin ((X.fusedDatum E).letterDim a)) ℂ}
    (h : ∀ x : (F.code s).H, M ⟨s, x⟩ = M' ⟨s, x⟩) (hM : Cr.LineActual Cd R X E a s M) :
    Cr.LineActual Cd R X E a s M' := by
  unfold LineActual at hM ⊢
  have e : (fun (cy : (F.code s).H × Fin ((X.fusedDatum E).letterDim a)) y => M (⟨s, cy.1⟩ : F.LineP) cy.2 y) =
      (fun (cy : (F.code s).H × Fin ((X.fusedDatum E).letterDim a)) y => M' (⟨s, cy.1⟩ : F.LineP) cy.2 y) := by
    funext cy y
    rw [h cy.1]
  exact e ▸ hM

/-- The line condition is invariant under an equality of sorts. -/
theorem lineActual_sort {E : X.ExtendedReaders} {a : Fin 2} {s s' : σ} (e : s = s')
    {M : F.LineP → Matrix (Fin ((X.fusedDatum E).letterDim a)) (Fin ((X.fusedDatum E).letterDim a)) ℂ}
    (hM : Cr.LineActual Cd R X E a s M) : Cr.LineActual Cd R X E a s' M := by
  subst e
  exact hM

variable {E : X.ExtendedReaders} {H : E.HeadCuts} {HL : H.Legs} (LR : H.LegReads HL)

/-- **The readers of the refined readers are actual** (Lemma 15.17: a reader and its adjoint are actual) when those
of `Θ_i` are and the readers on the legs of the cut are: on a line of the sort of a leg of `Θ_i`, distinct from the
sorts of the legs of the cut, the refined line readers are those of `Θ_i`. -/
theorem fusedReadersActual_refined (rd : ∀ j t, R.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (rdL : ∀ j t, R.toMergedFrameFull.ReadImg ((HL.w j).get t) (LR.img j t))
    (hnd : ∀ a, ((E.rs a).w ++ HL.w a).Nodup) (h0 : Cr.FusedReadersActual Cd R X E rd)
    (hcut : ∀ a (t : Fin (HL.w a).length),
      Cr.FusedLegActual Cd R X (H.refinedExtended HL LR) (ResolvedChargedData.refinedReadImg R X LR rd rdL) a
        (ReaderSystem.rightIdx t)) :
    Cr.FusedReadersActual Cd R X (H.refinedExtended HL LR) (ResolvedChargedData.refinedReadImg R X LR rd rdL) := by
  intro a t
  by_cases h : t.1 < (E.rs a).w.length
  · obtain ⟨u, rfl⟩ : ∃ u : Fin (E.rs a).w.length, t = ReaderSystem.leftIdx u := ⟨⟨t.1, h⟩, rfl⟩
    have es : (E.rs a).w.get u = ((E.rs a).w ++ HL.w a).get (ReaderSystem.leftIdx u) :=
      (ReaderSystem.get_append_lt (ReaderSystem.leftIdx u) u.2).symm
    have hnot : ((E.rs a).w ++ HL.w a).get (ReaderSystem.leftIdx u) ∉ HL.w a := by
      rw [← es]
      exact List.disjoint_of_nodup_append (hnd a) (List.mem_iff_get.mpr ⟨u, rfl⟩)
    have h1 : Cr.LineActual Cd R X E a (((E.rs a).w ++ HL.w a).get (ReaderSystem.leftIdx u))
        (X.fusedLineReaders R E rd a) :=
      Cr.lineActual_sort Cd R X es (h0 a u)
    exact Cr.lineActual_congr Cd R X
      (fun x => (ResolvedChargedData.fusedLineReaders_refined R X LR rd rdL a ⟨_, x⟩ hnot).symm) h1
  · obtain ⟨u, rfl⟩ : ∃ u : Fin (HL.w a).length, t = ReaderSystem.rightIdx u :=
      ⟨⟨t.1 - (E.rs a).w.length, ReaderSystem.lt_of_not_lt_append t h⟩,
        Fin.ext (by simp only [ReaderSystem.rightIdx]; omega)⟩
    exact hcut a u

end Refined

end CodeRanges

end SymPlGH.Evaluation.Odd.Record

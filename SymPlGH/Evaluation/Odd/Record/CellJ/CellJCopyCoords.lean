module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCopy
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsMidRecord
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The copy of a comparison code read on the opened word of the legs of a chart (Lemma 15.17)

See Lemma 15.17.

The letters of charge `±1` of a word in `W` and `Wᵛ` determine it (`W ↦ l(L, 1)`, `Wᵛ ↦ l(L, −1)` is injective), so
two words of the cell with the same opened word have the same realization word (`RNatCell.rword_eq_of_keptWord`) and
the same record word. Along that equality the coordinates of the record word read on the base word are those of the
opened word (`RNatCell.wireCoord_cast`). So at a comparison sort whose opened word is that of `H H`, the compressed
vector `Dm` of the copy of the comparison code read at a coordinate `w` of the record word of `H H` is the isometry
`emb Dm` of the sub-code at the coordinate of the opened word of `H H` (`RNatCell.jCopy_Dm_eq_emb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

namespace RNatCell

open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

open scoped Notation.LObjY Notation.YB Notation.AlphY Notation.Rn Notation.RLaws Notation.Cfc

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)


open scoped Notation.cw

/-- **A word in `W` and `Wᵛ` is determined by its letters of charge `±1`.** -/
theorem rword_eq_of_keptWord {U V : Detectors.Alpha.AWords (LObjY)} (h : keptWord Y U = keptWord Y V) :
    (AlphY).rword U = (AlphY).rword V := by
  have hne : (Degree.one : Degree period) ≠ Degree.negOne := fun e => by
    have h1 := congrArg (fun d : Degree period => (d.num : ℕ)) e
    have h2 := one_le_degreeBound period
    simp only [Degree.one, Degree.negOne] at h1
    omega
  have hinj : Function.Injective (shoreDLetter period ∘ SymPlGH.Evaluation.Odd.Record.wireLetter) := by
    intro a b hab
    cases a <;> cases b
    · rfl
    · exfalso
      have e := congrArg (Charged.dletterEquiv period) hab
      simp only [Function.comp, SymPlGH.Evaluation.Odd.Record.wireLetter, shoreDLetter, Charged.dletterEquiv_dletter,
        Prod.mk.injEq,
        true_and] at e
      exact hne e
    · exfalso
      have e := congrArg (Charged.dletterEquiv period) hab
      simp only [Function.comp, SymPlGH.Evaluation.Odd.Record.wireLetter, shoreDLetter, Charged.dletterEquiv_dletter,
        Prod.mk.injEq,
        true_and] at e
      exact hne e.symm
    · rfl
  have h' := h
  simp only [keptWord, wireKept, letterList_eq_map, List.map_map] at h'
  exact (List.map_injective_iff.2 hinj) h'

section Lists

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

/-- **Along an equality of lists, the coordinates of the record word read on the base word are those of the opened
word.** -/
theorem wireCoord_cast (l l' : List Bool) (h : l = l') (w : WordIdx (Rn).letterDim (l'.map (cw))) :
    wireCoordEquiv Y l (cast (congrArg (fun l => WordIdx (fun _ : Fin (Charged.dLetters period) => q)
        (wireKept period l)) h.symm) ((wireCoordEquiv Y l').symm (wireEquiv Y N R' X E l' w))) =
      wireEquiv Y N R' X E l (cast (congrArg (fun l => WordIdx (Rn).letterDim (l.map (cw))) h.symm) w) := by
  subst h
  simp

end Lists

open scoped Notation.DtD Notation.ND_cellJ

variable {hper : 2 < period} {sc : RNatSort → CellSortCode Y} {kc : Fin 2 → ℕ}
  {Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j)}

variable (L : CrossLaws (DtD)) {Cd : (ND).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((ND).letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (ND).charged) (ND).letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (j : Fin 2)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (ND).G (ND).mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

/-- The product of the matrix of the inverse of an equivalence with a matrix reads it at the image. -/
theorem ofEquiv_symm_mul_apply {A B C : Type} [DecidableEq A] [Fintype B] [DecidableEq B] (e : A ≃ B)
    (M : Matrix B C ℂ) (x : A) (c : C) : (OrderedCoordinateMatrix.ofEquiv e.symm * M) x c = M (e x) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e x)]
  · simp [OrderedCoordinateMatrix.ofEquiv_apply]
  · intro b _ hb
    have hx : ¬ x = e.symm b := fun h' => hb (by rw [h', Equiv.apply_symm_apply])
    simp [OrderedCoordinateMatrix.ofEquiv_apply, hx]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

/-- A pair of a pin and a coordinate cast along an equality of opened words. -/
theorem openedIdx_cast_pair {w w' : List (Fin (Charged.dLetters period))} (h : w = w') (p : openedIdx S w') :
    cast (congrArg (openedIdx S) h).symm p =
      (p.1, cast (congrArg (WordIdx (fun _ : Fin (Charged.dLetters period) => q)) h).symm p.2) := by
  subst h
  rfl

/-- **The compressed vectors of the copy of a comparison code read on the record word of `H H` are the isometry of the
sub-code at the opened word of `H H`** (Lemma 15.17). -/
theorem jCopy_Dm_eq_emb {H : Detectors.Alpha.AWords (LObjY)}
    (hw : ∀ j, ((DtD) (RNatSort.comp j)).word = keptWord Y (H ⊗ H))
    (hUW : cellWord Y (ND) R' X E (sc (.comp j)).U = cellWord Y (ND) R' X E (H ⊗ H))
    (t : oneSlotPt S) (h : (cellDiagCode (Dd j)).H) (w : WordIdx (Rn).letterDim (cellWord Y (ND) R' X E (H ⊗ H))) :
    (Dd j).Dm (cellPairEquiv Y t, wireEquiv Y (ND) R' X E ((AlphY).rword (sc (.comp j)).U)
        (cast (congrArg (WordIdx (Rn).letterDim) hUW.symm) w)) h =
      ((DtD) (RNatSort.comp j)).emb (cast (congrArg (openedIdx S) (hw j)).symm
        (t, (cellKeptEquiv Y (H ⊗ H)).symm (cellWordEquiv Y (ND) R' X E (H ⊗ H) w))) h := by
  have hl : (AlphY).rword (sc (.comp j)).U = (AlphY).rword (H ⊗ H) := rword_eq_of_keptWord Y (hw j)
  have e1 := congrFun (congrFun (sortsLeftD_emb_comp Y j (sc := sc) (kc := kc) (Dd := Dd) (hper := hper))
    (cast (congrArg (openedIdx S) (hw j)).symm
      (t, (cellKeptEquiv Y (H ⊗ H)).symm (cellWordEquiv Y (ND) R' X E (H ⊗ H) w)))) h
  have e2 := ofEquiv_symm_mul_apply (keptIdxEquiv Y (sc (.comp j)).U) (diagRho sc Dd j)
    (cast (congrArg (openedIdx S) (hw j)).symm
      (t, (cellKeptEquiv Y (H ⊗ H)).symm (cellWordEquiv Y (ND) R' X E (H ⊗ H) w))) h
  have e3 := congrArg (keptIdxEquiv Y (sc (.comp j)).U) (openedIdx_cast_pair (hw j)
    (t, (cellKeptEquiv Y (H ⊗ H)).symm (cellWordEquiv Y (ND) R' X E (H ⊗ H) w)))
  have e := wireCoord_cast Y (ND) R' X E _ _ hl w
  refine Eq.trans ?_ (e2.symm.trans e1)
  refine congrArg (fun v => (Dd j).Dm v h) (Eq.trans ?_ e3.symm)
  exact congrArg (fun v => (cellPairEquiv Y t, v)) e.symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record

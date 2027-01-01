module

public import SymPlGH.Evaluation.Odd.Record.FrobFramePlacement
public import SymPlGH.Evaluation.Odd.Codes.FrobCopyFrame
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The old slots of the frame word on the frame of the palette (Lemma 15.17 and Section 13)

Lemma 15.17 (`A` is presented by all the old slots), Section 13 (the frame on the
words of the codes).

Let a family of COPY codes `F` and a family of codes `G` with mixed crossings be placed by ranges (`CodeRanges`), and
let the codes of `F` also be placed on the palette (`Fine.PaletteFrameData`), the identity of every sort a member
between its two charts. Then the tuples of the old word of sorts `s` (`tupWord`) are a member between the chart of the
old word and the chart of the frame on the sorts `s` (`CodeRanges.tupWord_bank`): one slot is the identity of its
sort, recast; a further slot is the identity of the first sort beside the remaining slots.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Codes.CopyFrame (oldWord tupWord)
open SymPlGH.Record.Direct (frameCableWord frameCableChart shores_frameCableWord_succ currents_frameCableWord_succ)
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply ofEquiv_trans ofEquiv_prod ofEquiv_refl ofEquiv_mul)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period]

open scoped Notation.Lp

namespace CodeRanges

variable {F : CodeFamily Bool} {τ : Type} [Fintype τ] [DecidableEq τ] {G : FrobCodeFamily τ}
  {M : FrobMixedCrossing F.toFrob G} {V W : ℕ → (F.toFrob.sum G M).Carrier (Fin q)}
  (Cr : CodeRanges D period (F.toFrob.sum G M) V W)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)]
  (Dd : Fine.PaletteFrameData (Lp) F Yl)

/-- **The tuples of the old word of the sorts are a member** between the chart of the old word and the chart of the
frame on the palette, when the identity of every sort is a member between its two charts. -/
theorem tupWord_bank
    (hOld : ∀ s : Bool, (1 : Matrix (F.X s) (F.X s) ℂ) ∈ (Lp).currentCodeMapBank (shores (Cr.amb (Sum.inl s)))
      (shores (Dd.codeWord s)) (currents (Cr.amb (Sum.inl s))) (currents (Dd.codeWord s))
      (Cr.codeChart (Sum.inl s)) (Dd.codeChart s)) :
    ∀ {N : ℕ} (s : Fin (N + 1) → Bool),
      ofEquiv (tupWord F G M s) ∈ (Lp).currentCodeMapBank (shores (Cr.wordAmb (oldWord τ s)))
        (shores (frameCableWord fun i => Dd.codeWord (s i))) (currents (Cr.wordAmb (oldWord τ s)))
        (currents (frameCableWord fun i => Dd.codeWord (s i))) (Cr.wordChart (oldWord τ s))
        (frameCableChart (fun i => Dd.codeWord (s i)) (fun i => Dd.codeChart (s i)))
  | 0, s => by
    have hEq : tupWord F G M s = (Equiv.prodPUnit (F.X (s 0))).trans
        (SymPlGH.Record.Direct.oneSlotEquiv fun i => F.X (s i)).symm := by
      ext x i
      fin_cases i
      rfl
    have e : (1 : Matrix (F.X (s 0)) (F.X (s 0)) ℂ).submatrix (SymPlGH.Record.Direct.oneSlotEquiv fun i => F.X (s i))
        (Equiv.prodPUnit (F.X (s 0))) = ofEquiv ((Equiv.prodPUnit (F.X (s 0))).trans
          (SymPlGH.Record.Direct.oneSlotEquiv fun i => F.X (s i)).symm) := by
      ext t ⟨y, u⟩
      simp only [Matrix.submatrix_apply, Matrix.one_apply, ofEquiv_apply, Equiv.trans_apply,
        Equiv.prodPUnit_apply, Equiv.eq_symm_apply]
    have e' : ofEquiv (tupWord F G M s) = (1 : Matrix (F.X (s 0)) (F.X (s 0)) ℂ).submatrix
        (SymPlGH.Record.Direct.oneSlotEquiv fun i => F.X (s i)) (Equiv.prodPUnit (F.X (s 0))) :=
      (congrArg ofEquiv hEq).trans e.symm
    have h := (Lp).currentCodeMapBank_recastCuts (hOld (s 0)) rfl rfl
      (Cr.pins_single shores shores_tensor (Sum.inl (s 0)) rfl) rfl
      (Cr.pins_single currents currents_tensor (Sum.inl (s 0)) rfl) rfl
      (Equiv.prodPUnit (F.X (s 0))) (SymPlGH.Record.Direct.oneSlotEquiv fun i => F.X (s i))
      (Cr.wordChart_single (Sum.inl (s 0)) rfl) rfl
    rw [e']
    exact h
  | N + 1, s => by
    have pair := (Lp).currentCodeMapBank_parallel (hOld (s 0)) (tupWord_bank hOld fun i => s i.succ)
    have e : ofEquiv (tupWord F G M s) = ((1 : Matrix (F.X (s 0)) (F.X (s 0)) ℂ) ⊗ₖ
        ofEquiv (tupWord F G M fun i => s i.succ)).submatrix (Fin.consEquiv fun i => F.X (s i)).symm id := by
      have h₁ := ofEquiv_trans ((Equiv.refl (F.X (s 0))).prodCongr (tupWord F G M fun i => s i.succ))
        (Fin.consEquiv fun i => F.X (s i))
      rw [← ofEquiv_prod, ofEquiv_refl, ofEquiv_mul] at h₁
      exact h₁.symm
    rw [e]
    refine (Lp).currentCodeMapBank_recastCuts pair rfl rfl ?_ ?_ ?_ ?_ (Equiv.refl _)
      (Fin.consEquiv fun i => F.X (s i)).symm ?_ rfl
    · exact (shores_tensor (Cr.amb (Sum.inl (s 0))) (Cr.wordAmb (oldWord τ fun i => s i.succ))).symm
    · exact (shores_frameCableWord_succ fun i => Dd.codeWord (s i)).symm
    · exact (currents_tensor (Cr.amb (Sum.inl (s 0))) (Cr.wordAmb (oldWord τ fun i => s i.succ))).symm
    · exact (currents_frameCableWord_succ fun i => Dd.codeWord (s i)).symm
    · exact (Cr.wordChart_cons (Sum.inl (s 0)) (oldWord τ fun i => s i.succ)).symm

end CodeRanges

end SymPlGH.Evaluation.Odd.Record

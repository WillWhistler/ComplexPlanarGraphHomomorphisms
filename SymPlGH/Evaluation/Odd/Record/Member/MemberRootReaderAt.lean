module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootReader

/-!
# The line readers at a slot of any sort, realized with no leg

Lemmas 13.19 and 13.28.

At the placement of a code family, the line reader `Σ_c z_{c,j} ⊗ ρ_c` of a letter at a slot `j` of a sort `s` is
realized by the literal slot reader when the coaction of the points of `s` on the letter is a member
(`SlotPlacementData.realized_readerAt`); the readers on the legs of a reader word of several sorts are products of
these, realized when the factors are (`LinePlacement.realized_legProdS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine SymPlGH.CopyPartition
  SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp)) (ι : Matrix T D.Reg ℂ)

/-- **A product along a word of maps realized at the slots of legs is realized.** -/
theorem realized_legProdS (a : Fin D.letters)
    (f : ∀ s, Fin (D.slots s) → Matrix (D.Reg × WordIdx D.letterDim [a]) (D.Reg × WordIdx D.letterDim [a]) ℂ) :
    ∀ (w : List D.sorts) (l : (t : Fin w.length) → Fin (D.slots (w.get t))),
      (∀ t, Lp.Realized ι (.prod .ref (.word [a])) (.prod .ref (.word [a])) (f (w.get t) (l t))) →
        Lp.Realized ι (.prod .ref (.word [a])) (.prod .ref (.word [a])) (legProdS f w l)
  | [], _, _ => Realized.one Lp ι _
  | [_], _, h => h ⟨0, Nat.zero_lt_one⟩
  | _ :: s' :: w, l, h => (realized_legProdS a f (s' :: w) (fun t => l t.succ) fun t => h t.succ).comp Lp ι
      (h ⟨0, Nat.succ_pos _⟩)

end LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp)) (R : F.SlotResolution sort D.rdim)

variable (mul : ∀ s, copyProduct (F.X s) ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (shores (S.codeWord s))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s))) (currents (S.codeWord s))
    (orderedProductChart (S.codeChart s) (S.codeChart s)) (S.codeChart s))
  (cross : ∀ s t, F.cross s t ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord t)))
    (Fin.append (shores (S.codeWord t)) (shores (S.codeWord s)))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord t)))
    (Fin.append (currents (S.codeWord t)) (currents (S.codeWord s)))
    (orderedProductChart (S.codeChart s) (S.codeChart t)) (orderedProductChart (S.codeChart t) (S.codeChart s)))
  (unitC : ∀ s, unitColumn (F.X s) ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp)))
    (shores (S.codeWord s)) (currents (.empty : Word (Letter Rp))) (currents (S.codeWord s)) (emptyChart qP)
    (S.codeChart s))
  (sa : D.sorts) (a : Fin D.letters) (ρa : F.Pt → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
  (hδ : (fun (cy : F.X (sa) × Fin (D.letterDim a)) y => ρa ⟨sa, cy.1⟩ cy.2 y) ∈
    Rp.currentCodeMapBank (shores (S.letterWord a))
      (Fin.append (shores (S.codeWord (sa))) (shores (S.letterWord a))) (currents (S.letterWord a))
      (Fin.append (currents (S.codeWord (sa))) (currents (S.letterWord a))) (S.letterChart a)
      (orderedProductChart (S.codeChart (sa)) (S.letterChart a)))

/-- The action of the points of a sort on the coordinates of the one-letter word of a letter. -/
def letterActAt : F.X (sa) → Matrix (WordIdx D.letterDim [a]) (WordIdx D.letterDim [a]) ℂ :=
  fun x y' y => ρa ⟨sa, x⟩ y'.1 y.1

namespace SlotPlacementData

include hδ in
/-- **The coaction of the points of a sort on a one-letter word is a member.** -/
theorem word_ch_coact_at : coactionMatrix (letterActAt sa a ρa) ∈ Rp.currentCodeMapBank (shores (S.wordW [a]))
    (Fin.append (shores (S.codeWord (sa))) (shores (S.wordW [a]))) (currents (S.wordW [a]))
    (Fin.append (currents (S.codeWord (sa))) (currents (S.wordW [a]))) (S.wordCh [a])
    (orderedProductChart (S.codeChart (sa)) (S.wordCh [a])) :=
  S.toLines.wordChCoact a (sa) (letterActAt sa a ρa) hδ

include mul cross unitC hδ in
/-- **The line reader of a letter at a slot of a sort is realized** by the literal slot reader. -/
theorem realized_readerAt (j : Fin (n + 2)) (hs : sort j = sa)
    (Θ : Matrix (D.Reg × WordIdx D.letterDim [a]) (D.Reg × WordIdx D.letterDim [a]) ℂ)
    (hΘ : ∀ k' y' k y, Θ (k', y') (k, y) = ∑ c, R.slotRight c j k' k * ρa c y'.1 y.1) :
    S.Realized sort R (.prod .ref (.word [a])) (.prod .ref (.word [a])) Θ := by
  set Lit := F.literalSlotReader sort j (sa) (letterActAt sa a ρa) with hLit
  have mem := currentCodeMapBank_literalSlotReader F S.codeWord S.codeChart S.codeIso S.codeWire unitC mul cross
    sort j hs (letterActAt sa a ρa) (S.wordCh_iso [a]) (S.wordCh_wire [a]) (S.word_ch_coact_at sa a ρa hδ)
  have comm := F.literalSlotReader_regular R j (sa) (letterActAt sa a ρa)
  have hcomp : (R.ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim [a]) (WordIdx D.letterDim [a]) ℂ)) * Lit *
      (R.ι ⊗ₖ (1 : Matrix (WordIdx D.letterDim [a]) (WordIdx D.letterDim [a]) ℂ)) = Θ := by
    rw [hLit, ← F.compress_regularSlotReader R j (sa) (letterActAt sa a ρa)]
    unfold regularSlotReader
    rw [Matrix.mul_sum, Matrix.sum_mul]
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, compress_rightMulM]
    ext ⟨k', y'⟩ ⟨k, y⟩
    rw [hΘ, Matrix.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single (sa)]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.kroneckerMap_apply, Matrix.of_apply, slotRight_apply]
      rfl
    · intro s' _ hs'
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [R.slotRight_eq_zero (by rw [hs]; exact hs'), Matrix.zero_apply, zero_mul]
    · simp
  exact LinePlacement.Realized.congr (S.toLine sort) R.ι
    ((S.toLine sort).realized_refWord R.iso [a] Lit mem comm) hcomp

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QKindTables
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCmpTemplate
public import SymPlGH.Evaluation.Ordinary.Record.StrandMirror
public import SymPlGH.Evaluation.Ordinary.Record.Q.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The ribbon form of the kinds of type Q from that of the unreflected kinds

See Lemma 17.27.

The coded atoms of the table of the kinds (`qTM`) carry at a reflected code the mirrors of the entries of the plain
code, in reverse order (`qTM_true_place`). The program at a twist of a code is the list of the moves of its flagged
entries (`qSecProg_eq_secMoves`), so at a reflected code it is the mirror of the program of the plain code
(`secMoves_mirror`) and its kernel is the conjugate transpose (`kern_secMoves_mirror`) when the letters, their twisted
parts and the cells of the tables are closed under the adjoint and the conjugate. Hence the coded atoms are in ribbon
form with the weighted sums of their matrix parts (`atomForm_codes`, the hypothesis `hR` of `qLabelDataCodes`; for any
table of kinds with these mirror and flag properties, `atomForm_codesOf`) when
the flagged positions of the programs and of the cups are not crossings, the matrix parts of a reflected code are the
conjugate transposes of those of the plain code, and the matrix parts of the plain codes are the kernels of their
programs at the twists.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record LabelProp
open scoped BigOperators Matrix

namespace Ribbon

open Strand

section Comap

variable {n : ℕ} {A B : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K] {sd : ℕ} [NeZero sd]
  {par : Fin sd → ZMod 2} {s : Fin n → ℕ}
  {M : ∀ a, Matrix (WordIdx (strandDim (d := sd) s) (out a)) (WordIdx (strandDim (d := sd) s) (inp a)) K}
  {prog : A → List (Move K sd)}

/-- **The ribbon form along a map of the atoms**: atoms read through a map have the ribbon form of their images. -/
theorem AtomForm.comap (h : AtomForm par s M prog) (f : B → A) :
    AtomForm (inp := fun b => inp (f b)) (out := fun b => out (f b)) par s (fun b => M (f b))
      (fun b => prog (f b)) where
  inRange b := h.inRange (f b)
  widthOut b := h.widthOut (f b)
  mat_eq b := h.mat_eq (f b)

end Comap

section Codes

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L}
  (ρ : CompiledRoles Tb N W) {m R D : ℕ} [NeZero R] [NeZero D] {K : Type} [CommRing K] {sd : ℕ} [NeZero sd]
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) K) (TabS : Fin m → Fin 2 → Matrix (Fin sd) (Fin sd) K)
  (codeLetter : Fin m → Fin 4 → Fin m) (ι : K) (par : Fin sd → ZMod 2) (sc : Fin Tb.letters → ℕ)
  (tabL : Fin R → Fin ((withReaders Tb.signature).coupons + Tb.letters) → ConfigL D (1 + 2 * N) → Fin m × ZMod 2)
  (z : List (Fin D) × List (Fin D))
  (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R) (σ : K →+* K) (idL jL : Fin m)
  (progs : Fin (withReaders Tb.signature).coupons → List (LocalEntry m R))
  (xFlag : Fin (withReaders Tb.signature).coupons → Option ℕ) (sw : Fin Tb.letters → ℕ)
  (cupFlag : Fin Tb.letters → Option ℕ)
  (M₀C : ∀ o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N), Fin 2 →
    Matrix (WordIdx (strandDim (d := sd) sc) (qOutQ ρ o)) (WordIdx (strandDim (d := sd) sc) (qInpQ ρ o)) K)

open scoped Notation.QT Notation.QEntry_2

/-- Instantiating an entry preserves its kind. -/
theorem instantiateRefL_kind (e : RefEntryL m R ((withReaders Tb.signature).coupons + Tb.letters) (1 + 2 * N)) :
    (instantiateRefL tabL z e).1 = e.1.1 := by
  unfold instantiateRefL
  split_ifs <;> rfl

/-- A move code of nonzero kind is not a crossing. -/
theorem notCross_of_kind (μ : MoveCode m) (h : μ.1 ≠ 0) : μ.decode.1.NotCross := by
  obtain ⟨k, i, a, sh⟩ := μ
  simp only at h
  simp only [MoveCode.decode, h, ↓reduceIte]
  split_ifs <;> trivial

variable (hadj : ∀ a, Tab (adjLetter a) = ((Tab a).map σ)ᵀ) (hconj : ∀ a, Tab (conjLetter a) = (Tab a).map σ)
  (hadjS : ∀ a τ, TabS (adjLetter a) τ = ((TabS a τ).map σ)ᵀ)
  (hconjS : ∀ a τ, TabS (conjLetter a) τ = (TabS a τ).map σ)
  (hadjTab : ∀ κ k τ, tabL (adjTab κ) k τ = (adjLetter (tabL κ k τ).1, (tabL κ k τ).2))
  (hconjTab : ∀ κ k τ, tabL (conjTab κ) k τ = (conjLetter (tabL κ k τ).1, (tabL κ k τ).2))

include hadj hconj hadjS hconjS hadjTab hconjTab in
/-- **The ribbon form of the codes of type Q for a table of kinds** `qT` whose reflected codes carry the mirrors of the
entries of the plain codes in reverse order (`htrue`), with at most one flagged entry per code (`hle`), none a crossing
(`hkind`): the coded atoms are in ribbon form with the weighted sums of the matrix parts `M₀C` when the coded letters are the weighted sums of the twisted parts, the programs of the plain
codes have the widths of their words and their matrix parts are the kernels of their programs at the twists (for a code
without a flagged entry: the kernel at the twist `0` and zero at the twist `1`), the reflected codes carry the
conjugate transposed matrix parts, and the letters, their twisted parts and the cells are closed under the adjoint and
the conjugate. -/
theorem atomForm_codesOf (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) →
      List (LocalEntry m R × Bool))
    (htrue : ∀ a : QCodeAtom (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N), qAtomQC qT (true, a) =
      ((qAtomQC qT (false, a)).map fun tb => (mirrorEL adjLetter conjLetter adjTab conjTab tb.1, tb.2)).reverse)
    (hle : ∀ o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N),
      ((qAtomQC qT o).filter (fun tb : QEntry => tb.2)).length ≤ 1)
    (hkind : ∀ c, ∀ tb ∈ qT c, tb.2 = true → tb.1.1.1 ≠ 0)
    (hcode : ∀ (ℓ : Fin m) (c : Fin 4), Tab (codeLetter ℓ c) = ∑ τ, qWeight ι (c : ZMod 4) τ • TabS ℓ τ)
    (hrange : ∀ a, InRange (secMoves Tab TabS tabL z 0 (qAtomQC qT (false, a))) (strandLen sc (qInpQ ρ (false, a))))
    (hwidth : ∀ a, widthOut (secMoves Tab TabS tabL z 0 (qAtomQC qT (false, a))) (strandLen sc (qInpQ ρ (false, a))) =
      strandLen sc (qOutQ ρ (false, a)))
    (hM₀ : ∀ a τ y x, M₀C (false, a) τ y x =
      if ((qAtomQC qT (false, a)).filter (fun tb : QEntry => tb.2)).length = 1 then
        kern par (secMoves Tab TabS tabL z τ (qAtomQC qT (false, a))) (toListS sc _ y) (toListS sc _ x)
      else if τ = 0 then
        kern par (secMoves Tab TabS tabL z 0 (qAtomQC qT (false, a))) (toListS sc _ y) (toListS sc _ x)
      else 0)
    (hrefl : ∀ a τ, M₀C (true, a) τ = (M₀C (false, a) τ)ᵀ.map σ) :
    AtomForm (inp := fun aw : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N) × ZMod 4 =>
        qInpQ ρ aw.1) (out := fun aw => qOutQ ρ aw.1) par sc
      (fun aw => ∑ τ, qWeight ι aw.2 τ • M₀C aw.1 τ)
      (qAtomProg (qAtomQC qT) (instantiateRefL tabL z) codeLetter Tab) := by
  have hsec : ∀ a τ, secMoves Tab TabS tabL z τ (qAtomQC qT (true, a)) =
      mirror σ (secMoves Tab TabS tabL z τ (qAtomQC qT (false, a))) := fun a τ => by
    rw [htrue]
    exact secMoves_mirror Tab TabS tabL adjLetter conjLetter adjTab conjTab σ hadj hconj hadjS hconjS hadjTab hconjTab
      z τ _
  have hcount : ∀ a, ((qAtomQC qT (true, a)).filter (fun tb : QEntry => tb.2)).length =
      ((qAtomQC qT (false, a)).filter (fun tb : QEntry => tb.2)).length :=
    fun a => by
      rw [htrue, List.filter_reverse, List.length_reverse, List.filter_map, List.length_map]
      simp only [Function.comp_def]
  have hsame : ∀ o τ, List.Forall₂ SameSlot (secMoves Tab TabS tabL z τ (qAtomQC qT o))
      (secMoves Tab TabS tabL z 0 (qAtomQC qT o)) := fun o τ => by
    simp only [secMoves, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun tb _ => ?_
    by_cases hf : tb.2 = true
    · simp only [hf, ite_true]
      exact sameSlot_toMove _ _ _
    · simp only [hf, Bool.false_eq_true, ite_false]
      exact sameSlot_toMove _ _ _
  have hrangeτ : ∀ a τ, InRange (secMoves Tab TabS tabL z τ (qAtomQC qT (false, a)))
      (strandLen sc (qInpQ ρ (false, a))) ∧
      widthOut (secMoves Tab TabS tabL z τ (qAtomQC qT (false, a))) (strandLen sc (qInpQ ρ (false, a))) =
        strandLen sc (qOutQ ρ (false, a)) := fun a τ => by
    obtain ⟨h1, h2⟩ := inRange_widthOut_of_sameSlot _ _ (hsame (false, a) τ) (strandLen sc (qInpQ ρ (false, a)))
    exact ⟨h1.2 (hrange a), h2.trans (hwidth a)⟩
  refine atomForm_qAtomProg (qAtomQC qT) (instantiateRefL tabL z) codeLetter Tab TabS ι par sc M₀C
    hle ?_ ?_ ?_ ?_ ?_
  · rintro o tb htb hf
    apply notCross_of_kind
    rw [instantiateRefL_kind]
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 htb
    show (placeEntryL o.2 e.1).1.1 ≠ 0
    have h1 := hkind (o.1, o.2.1) e he hf
    unfold placeEntryL
    exact h1
  · intro o tb _ _ c
    exact hcode _ c
  · rintro ⟨_ | _, a⟩
    · exact hrange a
    · show InRange (secMoves Tab TabS tabL z 0 (qAtomQC qT (true, a))) _
      rw [hsec a 0]
      have := (inRange_mirror σ _ (hrange a)).1
      rwa [hwidth a] at this
  · rintro ⟨_ | _, a⟩
    · exact hwidth a
    · show widthOut (secMoves Tab TabS tabL z 0 (qAtomQC qT (true, a))) _ = _
      rw [hsec a 0]
      have := (inRange_mirror σ _ (hrange a)).2
      rw [hwidth a] at this
      exact this
  · rintro ⟨_ | _, a⟩ τ y x
    · exact hM₀ a τ y x
    · rw [hrefl]
      show σ (M₀C (false, a) τ x y) = _
      rw [hM₀ a τ x y, hcount]
      have hk : ∀ τ', kern par (secMoves Tab TabS tabL z τ' (qAtomQC qT (true, a)))
          (toListS sc _ y) (toListS sc _ x) =
          σ (kern par (secMoves Tab TabS tabL z τ' (qAtomQC qT (false, a))) (toListS sc _ x)
            (toListS sc _ y)) := fun τ' => by
        rw [hsec a τ']
        exact kern_mirror par σ _ (hrangeτ a τ').1 _ _ (length_toListS _ _ _)
          (by rw [length_toListS, (hrangeτ a τ').2]; rfl)
      split_ifs <;> first | exact (hk _).symm | exact map_zero σ

end Codes

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

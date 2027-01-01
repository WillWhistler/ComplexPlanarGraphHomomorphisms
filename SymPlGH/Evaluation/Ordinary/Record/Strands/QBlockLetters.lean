module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutSwapQ

/-!
# The letters of the collected blocks of type Q read off by keys

See Lemma 17.27.

The letters of a collected block read off by keys keep the transitions with the keyed letters of the union of its
matrix parts of each grade, after the strands of its lines (`qKeyPlainML_block`: the hypothesis `hPl` of
`qM₀TableK_block`); the grade readers of `A` read off by keys vanish off the transition of the tag
(`qKeyFrRL_grade_off`: the hypothesis `hRA`); the cup of a line read off by keys accepts only the strands of the line
at the label (`qKeyPlainML_lineCup`: the hypothesis `hcup`, with the strands `qKeyCL` of the index pair of the line).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section QBlockLetters

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {ρ : CompiledRoles T N W}
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G) {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  (trX : Bool → J₀ → Fin d → G) {dim₀ : Fin T.letters → ℕ} (κ : Lp.K →+* ℂ)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd) (par : Fin sd → ZMod 2)
  (K : QKeyBlocks ρ dim₀ (G := G) (n := n) (d := d) (J₀ := J₀))
  (str : ∀ w : List (Fin T.letters), WordIdx dim₀ w → List (Fin sd))

/-- **The strand code of a line at a label**: the coordinates of its index pair at the unit transition. -/
def qKeyCL (ℓ : LineLetter N) (l : J₀) : Fin (strandDim (d := sd) (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ))) :=
  trCoord crd 1 fun j : Fin (sOf ρ (ρ.letter (CompiledLetter.ofLine ℓ))) =>
    if j.val = 0 then (K.lineIdx ℓ l).1 else (K.lineIdx ℓ l).2

/-- The strands of a line at a label are the coordinates of its index pair at the unit transition. -/
theorem digits_qKeyCL (ℓ : LineLetter N) (l : J₀) :
    digits (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ)) (qKeyCL crd K ℓ l) =
      [crd (1, (K.lineIdx ℓ l).1), crd (1, (K.lineIdx ℓ l).2)] := by
  unfold qKeyCL
  rw [digits_trCoord]
  apply List.ext_getElem
  · rw [List.length_ofFn, sOf_ofLine]
    rfl
  · intro i h₁ h₂
    rw [List.getElem_ofFn]
    have hi : i < 2 := by simpa using h₂
    interval_cases i <;> simp

/-- **The cup of a line read off by keys accepts only the strands of the line at the label.** -/
theorem qKeyPlainML_lineCup [NeZero n] (ℓ : LineLetter N) (l : J₀) (y x : Fin sd)
    (h : qKeyPlainML κ crd par K str (.lineCup ℓ) l y x ≠ 0) :
    [x, y] = digits (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ)) (qKeyCL crd K ℓ l) := by
  rw [digits_qKeyCL]
  simp only [qKeyPlainML, Matrix.single_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
  obtain ⟨⟨rfl, rfl⟩, -⟩ := h
  rfl

/-- **The grade readers read off by keys vanish off the transition of the tag.** -/
theorem qKeyFrRL_grade_off [NeZero n] (a : Fin T.letters) (l : J₀) (j : Fin 4) (v : Fin d) (h : G)
    (hh : h ≠ tagTr v) : qKeyFrRL tagTr trX κ crd K str (.gradeReader a j) v h l = 0 := by
  simp only [qKeyFrRL, qKeyGradeReader]
  exact ite_eq_right hh

/-- **The letters of a collected block read off by keys** keep the transitions with the keyed letters of the union of
its matrix parts of each grade, after the strands of its lines. -/
theorem qKeyPlainML_block [NeZero n] (w : W) (l : J₀) (j : Fin 2) :
    qKeyPlainML κ crd par K str (.blockA (ρ.coupon (.block w)) j) l =
      gradedL crd (blockL id fun g => keyLetters κ (blockPos crd (2 * (ρ.words w).length)) 1
        (fun o i => K.block (ρ.coupon (.block w)) l g o i) (fun o => str _ o) (fun i => str _ i) j) := by
  simp only [qKeyPlainML]
  rw [ite_eq_left ⟨w, rfl⟩, block_offset]

end QBlockLetters

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

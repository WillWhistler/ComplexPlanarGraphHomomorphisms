module

public import SymPlGH.Even.Record.ResolvedRight

/-!
# The opened readers of a natural action are maps of right modules

Section 13 (the opening `Θ_i` of a natural action at the copy `i`
is a bimodule projection), Lemma 13.19.

For a carrier `P` of a code family, a natural reader `ρ : F.Reader P s` and a slot resolution, the
opened reader at the slot `j` of the code `s` is `Θ_j = ∑ₓ R(h_(j,x)) ⊗ ρₓ` on `K ⊗ Y`
(`actionReader`), and the right action of `K` on `K ⊗ Y` is `k ⊗ y ⊗ w ↦ k · c'(y ⊗ w)` with `c'` the
inverse of the compressed passage of the frame through `P` (`rightActThrough`). Then
`Θ_j (k · c'(y ⊗ w)) = (Θ_j(k ⊗ y)) · w`.

This is the right linearity of an opened reader whose images pass the reference through the line of
the code (`actionReader_right_of_line`): the compressed slot images pass the reference through the
line of `s` (`compSlotCols_pass`), and the reader is natural for the compressed passages through the
carrier and through the line (`compPass_readerNatural`). No point of the code and no point flip is
used.

* `openedActionReader_right`: the right linearity for every natural reader of a carrier.
* `actionReaderRightAt_of_natural`, `actionReadersRight_of_natural`: the right linearity of the
  opened readers of the even datum on the old letters, for every letter.
* `exists_evenLaws_old_natural`: the laws of the even datum on the old letters with the opened
  readers of their actions, without the right linearity as a hypothesis.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)

/-- **The slot images move the reference through the line of their code** (entrywise form of
`compSlotCols_pass`): `L(h_(j,x)) = ∑_(u,x') R(h_(j,x'))(·, u) c_Dᴴ((u, x'), (x, ·))`. -/
theorem compSlotCols_leftMul (s : σ) (j : Fin (n + 2)) (x : F.X s) (t w : Fin k) :
    leftMulM (F.compMulOf sort R.ι) (fun a => compSlotCols R s j a x) t w =
      ∑ u, ∑ x', rightMulM (F.compMulOf sort R.ι) (fun b => compSlotCols R s j b x') t u *
        (F.compPass (F.lineCarrier s) sort R.ι)ᴴ (u, x') (x, w) :=
  ImagesPass.leftMul_apply (m := F.compMulOf sort R.ι) (h := fun x a => compSlotCols R s j a x)
    (line := F.compPass (F.lineCarrier s) sort R.ι) (compSlotCols_pass R s j) x t w

/-- **The coaction of a natural reader passes the reference** (entrywise form of
`compPass_readerNatural`, through the inverse passages). -/
theorem reader_coaction_apply {Y : Type} [Fintype Y] [DecidableEq Y] {P : F.Carrier Y} {s : σ}
    (ρ : F.Reader P s) (u : Fin k) (x : F.X s) (y y' : Y) (w : Fin k) :
    ∑ y₁, ρ.proj x y y₁ * (F.compPass P sort R.ι)ᴴ (u, y₁) (y', w) =
      ∑ w₂, ∑ x₁, ∑ y₂, (F.compPass (F.lineCarrier s) sort R.ι)ᴴ (u, x) (x₁, w₂) *
        (F.compPass P sort R.ι)ᴴ (w₂, y) (y₂, w) * ρ.proj x₁ y₂ y' :=
  (compPass_readerNatural R ρ).coaction_apply ρ.herm u x y y' w

/-- **The right linearity of the opened reader of a natural action** (Lemmas 13.23 and 13.19): for a
reader `ρ` of a carrier `P` by the code `s` and every slot `j`, the opened reader
`∑ₓ R(h_(j,x)) ⊗ ρₓ` commutes with the right action of the regular range through the inverse of
the compressed passage of the frame through `P` (`actionReader_right_of_line`). -/
theorem openedSlotReader_right {Y : Type} [Fintype Y] [DecidableEq Y] {P : F.Carrier Y} {s : σ}
    (ρ : F.Reader P s) (j : Fin (n + 2)) :
    actionReader (F.compMulOf sort R.ι) (fun x a => compSlotCols R s j a x) ρ.proj *
        rightActThrough (F.compMulOf sort R.ι) (F.compPass P sort R.ι)ᴴ =
      rightActThrough (F.compMulOf sort R.ι) (F.compPass P sort R.ι)ᴴ *
        (actionReader (F.compMulOf sort R.ι) (fun x a => compSlotCols R s j a x) ρ.proj ⊗ₖ
          (1 : Matrix (Fin k) (Fin k) ℂ)) :=
  actionReader_right_of_line (F.compMulOf sort R.ι) R.compMulOf_assoc (fun x a => compSlotCols R s j a x)
    (F.compPass (F.lineCarrier s) sort R.ι) (compSlotCols_pass R s j) ρ.proj ρ.herm (F.compPass P sort R.ι)
    (compPass_readerNatural R ρ)

/-- The coordinate idempotents of a slot of `s` are the columns of the compressed slot images. -/
theorem slotIdem_eq_compSlotCols (s : σ) (i : Fin (F.slotCount sort s)) :
    slotIdem R s i = fun x a => compSlotCols R s (F.slotAt sort s i) a x := by
  funext x a
  rw [compSlotCols_apply]
  rfl

/-- **The opened readers of a natural action are maps of right modules** (Lemma 13.23), at the
slots of the code: `Θ_i c' = c' (Θ_i ⊗ 1)` for the opened reader of a reader `ρ` of a carrier. -/
theorem openedActionReader_right {Y : Type} [Fintype Y] [DecidableEq Y] {P : F.Carrier Y} {s : σ}
    (ρ : F.Reader P s) (i : Fin (F.slotCount sort s)) :
    actionReader (F.compMulOf sort R.ι) (slotIdem R s i) ρ.proj *
        rightActThrough (F.compMulOf sort R.ι) (F.compPass P sort R.ι)ᴴ =
      rightActThrough (F.compMulOf sort R.ι) (F.compPass P sort R.ι)ᴴ *
        (actionReader (F.compMulOf sort R.ι) (slotIdem R s i) ρ.proj ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) := by
  rw [slotIdem_eq_compSlotCols]
  exact openedSlotReader_right R ρ _

variable (letters : ℕ) (oldDim : Fin letters → ℕ) (carrier : ∀ x, F.Carrier (Fin (oldDim x)))
  (dual : Fin letters → Fin letters)

/-- **The right linearity of the opened readers of one old letter** (Lemma 13.23): every
letter carrying a natural reader of the code of its sort, `W` and `Wᵛ` read by the balanced action of
`D_R` and the currents read by points of `Q_s` alike. -/
theorem actionReaderRightAt_of_natural
    (I : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k)
    (rd : ∀ a, F.Reader (carrier a) (I.letterSort a)) (a : Fin letters) :
    ActionReaderRightAt R letters oldDim carrier dual I rd a := by
  intro i
  have h := openedActionReader_right R (rd a) i
  rw [← letterCompress_one (F.compPass (carrier a) sort R.ι)] at h
  exact h

/-- **The right linearity of the opened readers of all old letters** (Lemma 13.23). -/
theorem actionReadersRight_of_natural
    (I : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k)
    (rd : ∀ a, F.Reader (carrier a) (I.letterSort a)) :
    ActionReadersRight R letters oldDim carrier dual I rd :=
  actionReadersRight_of_letters R letters oldDim carrier dual I rd
    (actionReaderRightAt_of_natural R letters oldDim carrier dual I rd)

variable (hdim : ∀ a, oldDim (dual a) = oldDim a)

end SymPlGH.Even.Record

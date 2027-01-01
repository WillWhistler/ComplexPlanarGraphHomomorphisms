module

public import SymPlGH.Evaluation.Odd.Fine.PaletteFrameBank

@[expose] public section

attribute [local simp] Function.swap

/-!
# The frame matrices realized on the palette with a scalar of the field Lemma 15.16, Lemmas 13.19, 13.25 and 17.24

Lemma 15.16 (the actual maps of the palette at the physical boundary of the words; a supported
actual map is the restriction of an actual map to the ranges of actual orthogonal projections), Lemma 13.19
(crossings extend to words by cabling), Lemma 13.25 (the tensor rule), Lemma 17.24.

For codes and letters on a palette (`PaletteFrameData`), the frame matrices on `Tup ⊗ Y_u` that are members of the
code-map bank between the frame placed beside the words (`PaletteFrameData.bank`: a palette table reads a nonzero
multiple of the matrix by a scalar of the field of the palette) are closed under products, adjoints when the bank is
closed under adjoints, the right tensor rule, the left tensor rule through the passage of the frame when the passages
of the codes through the letters are members (`SlotPassesBank`), and the coherence maps; with finitely many rays at the
charts of the frame beside the words they form a `FrameBank` (`PaletteFrameData.bankFrameBank`). These are the members
that place codes on the palette (`ChargedCodePlacement`); `PaletteFrameData.mem` allows any nonzero complex multiple.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Opened SymPlGH.Decision.Spaces Word
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct
open scoped Kronecker

namespace PaletteFrameData

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr}
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
  (D : PaletteFrameData Pal F Y) {n : ℕ} (sort : Fin (n + 2) → σ)

/-- **The frame matrices realized on the palette with a scalar of the field**: the members of the code-map bank
between the frame placed beside two words. -/
abbrev bank (u v : Word L) : Set (Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ) :=
  Pal.currentCodeMapBank (D.fullShores sort u) (D.fullShores sort v) (D.fullCurrents sort u)
    (D.fullCurrents sort v) (D.fullChart sort u) (D.fullChart sort v)

/-- Identities belong to the exact frame bank. -/
theorem bank_id (u : Word L) :
    (1 : Matrix (F.Tup sort × wordTy Y u) (F.Tup sort × wordTy Y u) ℂ) ∈ D.bank sort u u := by
  have h := Pal.currentCodeMapBank_parallel (D.frame_wire sort) (D.pal_wire u)
  rwa [Matrix.one_kronecker_one] at h

/-- The bank of frame matrices between words is closed under composition. -/
theorem bank_comp {u v w : Word L} {M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ}
    {N : Matrix (F.Tup sort × wordTy Y w) (F.Tup sort × wordTy Y v) ℂ} (hM : M ∈ D.bank sort u v)
    (hN : N ∈ D.bank sort v w) : N * M ∈ D.bank sort u w :=
  Pal.currentCodeMapBank_series (by convert D.full_iso sort v) hM hN

/-- When the palette is closed under adjoints, the bank is closed under conjugate transpose. -/
theorem bank_adjoint (adj : Pal.AdjointClosed) {u v : Word L}
    {M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ} (hM : M ∈ D.bank sort u v) :
    Mᴴ ∈ D.bank sort v u :=
  adj hM

/-- The bank is closed under right tensoring by the identity on a word `w`. -/
theorem bank_rtensor {u v : Word L} (w : Word L)
    {M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ} (hM : M ∈ D.bank sort u v) :
    rtensorMat M (wordTy Y w) ∈ D.bank sort (.tensor u w) (.tensor v w) := by
  have key : rtensorMat M (wordTy Y w) =
      ((M ⊗ₖ (1 : Matrix (wordTy Y w) (wordTy Y w) ℂ)).submatrix id
        (Equiv.prodAssoc (F.Tup sort) (wordTy Y u) (wordTy Y w)).symm).submatrix
        (Equiv.prodAssoc (F.Tup sort) (wordTy Y v) (wordTy Y w)).symm id := by
    ext ⟨i, y', z'⟩ ⟨j, y, z⟩
    simp [rtensorMat, Matrix.kroneckerMap_apply]
  rw [key]
  exact Pal.currentCodeMapBank_assocOutputRight (Pal.currentCodeMapBank_assocInputRight
    (Pal.currentCodeMapBank_parallel hM (D.pal_wire w)))

variable (P : ∀ a, F.Carrier (Y a))

/-- **The passages of the codes through the letters are members** with a scalar of the field. -/
def SlotPassesBank : Prop :=
  ∀ a s, (P a).pass s ∈ Pal.currentCodeMapBank (Fin.append (shores (D.codeWord s)) (shores (D.letterWord a)))
    (Fin.append (shores (D.letterWord a)) (shores (D.codeWord s)))
    (Fin.append (currents (D.codeWord s)) (currents (D.letterWord a)))
    (Fin.append (currents (D.letterWord a)) (currents (D.codeWord s)))
    (orderedProductChart (D.codeChart s) (D.letterChart a))
    (orderedProductChart (D.letterChart a) (D.codeChart s))

variable {P}

/-- **The passage of a code through a word is a member**: the literal exchange through the empty word and the
successive passage through a product. -/
theorem slotWordPass_bank (hP : D.SlotPassesBank P) : ∀ (w : Word L) (s : σ),
    (wordCar P w).pass s ∈ Pal.currentCodeMapBank (Fin.append (shores (D.codeWord s)) (D.palShores w))
      (Fin.append (D.palShores w) (shores (D.codeWord s)))
      (Fin.append (currents (D.codeWord s)) (D.palCurrents w))
      (Fin.append (D.palCurrents w) (currents (D.codeWord s)))
      (orderedProductChart (D.codeChart s) (D.palChart w))
      (orderedProductChart (D.palChart w) (D.codeChart s))
  | .empty, s => bank_unitPass _ _ (D.codeWire s)
  | .letter a, s => hP a s
  | .tensor u v, s => Pal.currentCodeMapBank_successiveCarrierPassage (D.codeIso s) (D.pal_iso u) (D.pal_iso v)
      (slotWordPass_bank hP u s) (slotWordPass_bank hP v s) (D.pal_wire u) (D.pal_wire v)

/-- **The passage of the frame through a word is a member**: the cable of the passages of its slot codes. -/
theorem framePass_bank (hP : D.SlotPassesBank P) (w : Word L) :
    F.framePassage (wordCar P w) sort ∈ Pal.currentCodeMapBank (Fin.append (D.frameShores sort) (D.palShores w))
      (Fin.append (D.palShores w) (D.frameShores sort))
      (Fin.append (D.frameCurrents sort) (D.palCurrents w))
      (Fin.append (D.palCurrents w) (D.frameCurrents sort))
      (orderedProductChart (D.frameChart sort) (D.palChart w))
      (orderedProductChart (D.palChart w) (D.frameChart sort)) :=
  currentCodeMapBank_frameCable (D.pal_iso w) (D.pal_wire w) (fun i => D.codeWord (sort i))
    (fun i => D.codeChart (sort i)) (fun i => D.codeIso (sort i)) (fun i => D.codeWire (sort i))
    (fun i => (wordCar P w).pass (sort i)) (fun i => D.slotWordPass_bank hP w (sort i))

/-- When every slot passes through the bank, the pass-in matrix of the frame passage of a word lies
    in the current code map bank for the corresponding shores. -/
theorem passIn_bank (hP : D.SlotPassesBank P) (w u : Word L) :
    passInMat (F.framePassage (wordCar P w) sort) (wordTy Y u) ∈
      Pal.currentCodeMapBank (D.fullShores sort (.tensor w u)) (Fin.append (D.palShores w) (D.fullShores sort u))
        (D.fullCurrents sort (.tensor w u)) (Fin.append (D.palCurrents w) (D.fullCurrents sort u))
        (D.fullChart sort (.tensor w u)) (orderedProductChart (D.palChart w) (D.fullChart sort u)) := by
  have key : passInMat (F.framePassage (wordCar P w) sort) (wordTy Y u) =
      ((F.framePassage (wordCar P w) sort ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)).submatrix id
        (Equiv.prodAssoc (F.Tup sort) (wordTy Y w) (wordTy Y u)).symm).submatrix
        (Equiv.prodAssoc (wordTy Y w) (F.Tup sort) (wordTy Y u)).symm id := by
    ext ⟨z, t, y⟩ ⟨t', z', y'⟩
    simp [passInMat, Matrix.kroneckerMap_apply]
  rw [key]
  exact Pal.currentCodeMapBank_assocOutputRight (Pal.currentCodeMapBank_assocInputRight
    (Pal.currentCodeMapBank_parallel (D.framePass_bank sort hP w) (D.pal_wire u)))

/-- When the palette is closed under adjoints and every slot passes through the bank, the bank is
    closed under left tensoring by the frame passage of a word. -/
theorem bank_ltensor (adj : Pal.AdjointClosed) (hP : D.SlotPassesBank P) {u v : Word L} (w : Word L)
    {M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ} (hM : M ∈ D.bank sort u v) :
    ltensorMat (F.framePassage (wordCar P w) sort) M ∈ D.bank sort (.tensor w u) (.tensor w v) := by
  have mid := Pal.currentCodeMapBank_parallel (D.pal_wire w) hM
  have first := Pal.currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (D.pal_iso w) (D.full_iso sort u)) (D.passIn_bank sort hP w u) mid
  have last := adj (D.passIn_bank sort hP w v)
  have h := Pal.currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (D.pal_iso w) (D.full_iso sort v)) first last
  unfold ltensorMat
  rw [Matrix.mul_assoc]
  exact h

/-- The identity tensored with the adjoint associator matrix lies in the bank. -/
theorem bank_assoc (u v w : Word L) :
    ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ
      (CodeFamily.Carrier.assocMat (wordTy Y u) (wordTy Y v) (wordTy Y w))ᴴ :
      Matrix (F.Tup sort × wordTy Y (.tensor u (.tensor v w)))
        (F.Tup sort × wordTy Y (.tensor (.tensor u v) w)) ℂ) ∈
      D.bank sort (.tensor (.tensor u v) w) (.tensor u (.tensor v w)) := by
  have h1 := Pal.currentCodeMapBank_assocOutputRight (D.pal_wire (.tensor (.tensor u v) w))
  have h2 := Pal.currentCodeMapBank_parallel (D.frame_wire sort) h1
  have key : ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ
      (CodeFamily.Carrier.assocMat (wordTy Y u) (wordTy Y v) (wordTy Y w))ᴴ :
      Matrix (F.Tup sort × wordTy Y (.tensor u (.tensor v w)))
        (F.Tup sort × wordTy Y (.tensor (.tensor u v) w)) ℂ) =
      (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ
        (1 : Matrix ((wordTy Y u × wordTy Y v) × wordTy Y w) ((wordTy Y u × wordTy Y v) × wordTy Y w) ℂ).submatrix
          (Equiv.prodAssoc (wordTy Y u) (wordTy Y v) (wordTy Y w)).symm id := by
    ext ⟨t, x, y, z⟩ ⟨t', ⟨x', y'⟩, z'⟩
    change (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) t t' *
        star (CodeFamily.Carrier.assocMat (wordTy Y u) (wordTy Y v) (wordTy Y w) ((x', y'), z') (x, (y, z))) =
      (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) t t' *
        (1 : Matrix ((wordTy Y u × wordTy Y v) × wordTy Y w) ((wordTy Y u × wordTy Y v) × wordTy Y w) ℂ)
          ((x, y), z) ((x', y'), z')
    simp only [CodeFamily.Carrier.assocMat, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [key]
  exact h2

/-- The identity tensored with the left unitor matrix lies in the bank. -/
theorem bank_leftUnitor (u : Word L) :
    ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (CodeFamily.Carrier.leftUnitorMat (wordTy Y u) :
      Matrix (wordTy Y u) (wordTy Y (.tensor .empty u)) ℂ)) ∈ D.bank sort (.tensor .empty u) u := by
  have h1 := bank_emptyInputLeft (shores (.empty : Word (Letter Pal)))
    (currents (.empty : Word (Letter Pal))) (D.pal_wire u)
  have h2 := Pal.currentCodeMapBank_parallel (D.frame_wire sort) h1
  have e : (CodeFamily.Carrier.leftUnitorMat (wordTy Y u) :
      Matrix (wordTy Y u) (wordTy Y (.tensor .empty u)) ℂ) =
      (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ).submatrix id (Equiv.punitProd (wordTy Y u)) := by
    ext y ⟨⟨⟩, y'⟩
    simp [CodeFamily.Carrier.leftUnitorMat, Matrix.one_apply, eq_comm]
  rw [e]
  exact h2

/-- The identity tensored with the right unitor matrix lies in the bank. -/
theorem bank_rightUnitor (u : Word L) :
    ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (CodeFamily.Carrier.rightUnitorMat (wordTy Y u) :
      Matrix (wordTy Y u) (wordTy Y (.tensor u .empty)) ℂ)) ∈ D.bank sort (.tensor u .empty) u := by
  have h1 := bank_emptyInputRight (shores (.empty : Word (Letter Pal)))
    (currents (.empty : Word (Letter Pal))) (D.pal_wire u)
  have h2 := Pal.currentCodeMapBank_parallel (D.frame_wire sort) h1
  have e : (CodeFamily.Carrier.rightUnitorMat (wordTy Y u) :
      Matrix (wordTy Y u) (wordTy Y (.tensor u .empty)) ℂ) =
      (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ).submatrix id (Equiv.prodPUnit (wordTy Y u)) := by
    ext y ⟨y', ⟨⟩⟩
    simp [CodeFamily.Carrier.rightUnitorMat, Matrix.one_apply, eq_comm]
  rw [e]
  exact h2

/-- **The bank of frame matrices of the palette with scalars of the field** Lemma 15.16,
Lemma 17.24: the frame matrices on
`Tup ⊗ Y_u` that are members of the code-map bank between the frame placed beside the words, when the bank is closed
under adjoints, the passages of the codes through the letters are members, and the bank has finitely many rays at the
charts of the frame beside the words. -/
def bankFrameBank (adj : Pal.AdjointClosed) (hP : D.SlotPassesBank P) (fin : D.RaysFinite sort) :
    FrameBank (sort := sort) (Y := Y) P where
  mem := D.bank sort
  id_mem := D.bank_id sort
  comp_mem := D.bank_comp sort
  adjoint_mem := D.bank_adjoint sort adj
  rtensor_mem := D.bank_rtensor sort
  ltensor_mem := D.bank_ltensor sort adj hP
  assoc_mem := D.bank_assoc sort
  leftUnitor_mem := D.bank_leftUnitor sort
  rightUnitor_mem := D.bank_rightUnitor sort
  finite u v := fin u v

/-- **A member is a scaled member.** -/
theorem bank_subset_mem {u v : Word L} : D.bank sort u v ⊆ D.mem sort u v :=
  fun _ h => ResiduePalette.scaledMem_of_mem h

end PaletteFrameData

end SymPlGH.Evaluation.Odd.Fine

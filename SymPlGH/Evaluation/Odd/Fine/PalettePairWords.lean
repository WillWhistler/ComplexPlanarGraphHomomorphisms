module

public import SymPlGH.Evaluation.Odd.Fine.PaletteFrameExact
public import SymPlGH.Evaluation.Odd.BankTypedRealization
public import SymPlGH.Problem.CurrentCodeMapBankAssociator
public import SymPlGH.Core.AlgebraicMatrixEntries

/-!
# The palette word of a word in the letters Lemma 15.16, Lemma 17.24

Lemma 15.16 (the actual maps of the palette at the physical boundary of the words), Lemma 17.24,
Lemma 15.17 (the bundles placed on words of the
palette).

A `PaletteFrameData` reads a word `u` in the letters through the pins of its letters: the number of pins `palLen u`,
their shores and currents, and the chart `palChart u`. The palette word `palWord u` is the word of the palette made of
the words of the letters of `u`, concatenated; it has `palLen u` pins with the same shores and currents
(`len_palWord`, `shores_palWord`, `currents_palWord`), and the chart of `u` read on its pins (`palWordChart`) is an
isometry whose identity is a member, vanishing off the typed tuples and with algebraic entries when the charts of the
letters are (`palWordChart_iso`, `palWordChart_wire`, `palWordChart_typed`, `palWordChart_algebraic`). A member of the
bank of the frame beside two words is a member between the frame word beside their palette words (`bank_palWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct SymPlGH.Decision.Spaces Word
  SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

/-- **An ordered product with a recast second chart** is the recast ordered product. -/
theorem orderedProductChart_castRight {q n m m' : ℕ} {X Y : Type*} (hm : m = m')
    (A : Matrix (Fin n → Fin q ⊕ Fin q) X ℂ) (B : Matrix (Fin m → Fin q ⊕ Fin q) Y ℂ) :
    (orderedProductChart A B).submatrix (fun pins => pins ∘ Fin.cast (congrArg (n + ·) hm)) id =
      orderedProductChart A (B.submatrix (fun pins => pins ∘ Fin.cast hm) id) := by
  subst hm
  rfl

/-- **A concatenation recast on its second block.** -/
theorem append_comp_castRight {T : Type*} {n m m' : ℕ} (hm : m' = m) (x : Fin n → T) (y : Fin m → T) :
    Fin.append x y ∘ Fin.cast (congrArg (n + ·) hm) = Fin.append x (y ∘ Fin.cast hm) := by
  subst hm
  rfl

/-- **A concatenation recast on both blocks.** -/
theorem append_comp_cast {T : Type*} {n n' m m' : ℕ} (hn : n' = n) (hm : m' = m) (x : Fin n → T)
    (y : Fin m → T) :
    Fin.append x y ∘ Fin.cast (by rw [hn, hm] : n' + m' = n + m) = Fin.append (x ∘ Fin.cast hn) (y ∘ Fin.cast hm) := by
  subst hn hm
  rfl

namespace PaletteFrameData

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr} {σ : Type} [Fintype σ] [DecidableEq σ]
  {F : CodeFamily σ} {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
  (D : PaletteFrameData Pal F Y)

/-- **The palette word of a word in the letters**: the words of its letters, concatenated. -/
def palWord : Word L → Word (Letter Pal)
  | .empty => .empty
  | .letter a => D.letterWord a
  | .tensor u v => .tensor (palWord u) (palWord v)

/-- The palette word of a word has the pins of the word. -/
theorem len_palWord : ∀ u : Word L, len (D.palWord u) = D.palLen u
  | .empty => rfl
  | .letter _ => rfl
  | .tensor u v => by
    change len (D.palWord u) + len (D.palWord v) = D.palLen u + D.palLen v
    rw [len_palWord u, len_palWord v]

/-- **The shores of the palette word are those of the word.** -/
theorem shores_palWord : ∀ u : Word L, D.palShores u ∘ Fin.cast (D.len_palWord u) = shores (D.palWord u)
  | .empty => funext fun j => j.elim0
  | .letter _ => rfl
  | .tensor u v => by
    change Fin.append (D.palShores u) (D.palShores v) ∘ Fin.cast _ = shores (.tensor (D.palWord u) (D.palWord v))
    rw [shores_tensor, ← shores_palWord u, ← shores_palWord v]
    exact append_comp_cast (D.len_palWord u) (D.len_palWord v) _ _

/-- **The currents of the palette word are those of the word.** -/
theorem currents_palWord : ∀ u : Word L, D.palCurrents u ∘ Fin.cast (D.len_palWord u) = currents (D.palWord u)
  | .empty => funext fun j => j.elim0
  | .letter _ => rfl
  | .tensor u v => by
    change Fin.append (D.palCurrents u) (D.palCurrents v) ∘ Fin.cast _ =
      currents (.tensor (D.palWord u) (D.palWord v))
    rw [currents_tensor, ← currents_palWord u, ← currents_palWord v]
    exact append_comp_cast (D.len_palWord u) (D.len_palWord v) _ _

/-- **The chart of a word read on the pins of its palette word.** -/
def palWordChart (u : Word L) : Matrix (Fin (len (D.palWord u)) → Fin q ⊕ Fin q) (wordTy Y u) ℂ :=
  (D.palChart u).submatrix (fun pins => pins ∘ Fin.cast (D.len_palWord u).symm) id

/-- **The identity of a word is a member at the chart of its palette word.** -/
theorem palWordChart_wire (u : Word L) : (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ) ∈
    Pal.currentCodeMapBank (shores (D.palWord u)) (shores (D.palWord u)) (currents (D.palWord u))
      (currents (D.palWord u)) (D.palWordChart u) (D.palWordChart u) := by
  have h := Pal.currentCodeMapBank_recastCuts (D.pal_wire u) (D.len_palWord u) (D.len_palWord u)
    (D.shores_palWord u) (D.shores_palWord u) (D.currents_palWord u) (D.currents_palWord u) (Equiv.refl _)
    (Equiv.refl _) rfl rfl
  rwa [Matrix.submatrix_one_equiv] at h

variable {n : ℕ} (sort : Fin (n + 2) → σ)

/-- **A member of the bank of the frame beside two words is a member between the frame word beside their palette
words.** -/
theorem bank_palWord {u v : Word L} {M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ}
    (hM : M ∈ D.bank sort u v) :
    M ∈ Pal.currentCodeMapBank (shores (.tensor (frameCableWord fun i => D.codeWord (sort i)) (D.palWord u)))
      (shores (.tensor (frameCableWord fun i => D.codeWord (sort i)) (D.palWord v)))
      (currents (.tensor (frameCableWord fun i => D.codeWord (sort i)) (D.palWord u)))
      (currents (.tensor (frameCableWord fun i => D.codeWord (sort i)) (D.palWord v)))
      (orderedProductChart (D.frameChart sort) (D.palWordChart u))
      (orderedProductChart (D.frameChart sort) (D.palWordChart v)) := by
  have hs : ∀ w : Word L, D.fullShores sort w ∘
      Fin.cast (congrArg (len (frameCableWord fun i => D.codeWord (sort i)) + ·) (D.len_palWord w)) =
        shores (.tensor (frameCableWord fun i => D.codeWord (sort i)) (D.palWord w)) := by
    intro w
    rw [shores_tensor, ← D.shores_palWord w]
    exact append_comp_castRight _ _ _
  have hc : ∀ w : Word L, D.fullCurrents sort w ∘
      Fin.cast (congrArg (len (frameCableWord fun i => D.codeWord (sort i)) + ·) (D.len_palWord w)) =
        currents (.tensor (frameCableWord fun i => D.codeWord (sort i)) (D.palWord w)) := by
    intro w
    rw [currents_tensor, ← D.currents_palWord w]
    exact append_comp_castRight _ _ _
  have h := Pal.currentCodeMapBank_recastCuts hM
    (congrArg (len (frameCableWord fun i => D.codeWord (sort i)) + ·) (D.len_palWord u))
    (congrArg (len (frameCableWord fun i => D.codeWord (sort i)) + ·) (D.len_palWord v))
    (hs u) (hs v) (hc u) (hc v) (Equiv.refl _) (Equiv.refl _)
    (orderedProductChart_castRight (D.len_palWord u).symm _ _)
    (orderedProductChart_castRight (D.len_palWord v).symm _ _)
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id] at h
  exact h

end PaletteFrameData

end SymPlGH.Evaluation.Odd.Fine

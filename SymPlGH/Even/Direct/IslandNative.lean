module

public import SymPlGH.Problem.Native.NativeFilledReaderChannel
public import SymPlGH.Problem.Native.NativeNonzeroFilledCurrent
public import SymPlGH.Problem.Native.NativeDetachedBankChoice

/-!
# A placed response finds the bank current of the range of its state

Lemma 14.20 (the reader channel of a filled state is native, so its range lies
in a saturated current of the bank), Lemmas 14.20 and 14.22. When an
actual placed operator from a strand port to a physical word and the strand port reads the response of a nonzero
state `ψ` to a passage with checkerboard blocks, through an isometric chart of the word, the occupied projector of
some current of the bank fixes the filled reader map of `ψ` (`NativeBankShoreData.exists_label_of_response`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X Y : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X] [Fintype Y]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

/-- **The range of a placed response lies in a current of the bank** (Lemmas 14.20 and 14.22). -/
theorem exists_label_of_response {word : Fin n → Bool} {currents : Fin (n + 1) → R.PortCurrent}
    (aux : Y ↪ (Fin n → (Fin l ⊕ Fin r)))
    (complete : ∀ a, (∀ i, shoreSide (a i) = word i) → a ∈ Set.range aux)
    (G : MarkedRectangularOperator R (fun _ : Fin 1 => side) (Fin.snoc word side) 0 currents)
    (host : currents (Fin.last n) = 0)
    {pass : Matrix (X × I) (I × X) ℂ} (blocks : CheckerboardBlockProjections pass)
    (ψ : X → ℂ) (ψLive : ψ ≠ 0) (J : Matrix Y X ℂ) (iso : Jᴴ * J = 1)
    (read : (G.table.submatrix (fun p : Y × I => Fin.snoc (aux p.1) (colour p.2))
        (fun x : I => (fun _ : Fin 1 => colour x))).map embed =
      (J ⊗ₖ (1 : Matrix I I ℂ)) * filledReaderResponse pass ψ) :
    ∃ b : D.Label, b.selected.occupiedProjector * filledReaderMap pass ψ = filledReaderMap pass ψ := by
  have read' : (G.table.submatrix (fun p : Y × I => Fin.snoc (aux p.1) (colour p.2))
      (fun x : I => (fun _ : Fin 1 => colour x))).map embed =
      embed ((1 : P.field.Kˣ) : P.field.K) • ((J ⊗ₖ (1 : Matrix I I ℂ)) * filledReaderResponse pass ψ) := by
    rw [Units.val_one, map_one, one_smul]
    exact read
  have native := nativeChannels_of_markedFilledResponseWithCurrents colour aux complete embed D.control.mirror
    D.control.conjugate D.control.compatible D.control.edge D.control.left D.control.right G host blocks ψ ψLive
    J iso 1 read'
  obtain ⟨c, _, _, _, ⟨F⟩⟩ := D.exists_nonzeroFilledReaderCurrent blocks ψ ψLive native
  exact ⟨ActualCurrentBank.label F.placed,
    (FilledReaderCurrent.occupiedProjector_fixes_original_iff D c.ne_zero F _).mpr rfl⟩

end SymPlGH.TwoSorted.NativeBankShoreData

module

public import SymPlGH.Evaluation.Frames.PaletteFrameCorollaries
public import SymPlGH.Evaluation.Frames.GradedFrameComul

/-!
# The palette threaded frame operations as corollaries of the graded ones

See Lemmas 13.19 and 13.27.

Read at the palette bank through `toDiag` and `cableChart_sigma`, the graded statements give the palette
statements with the charts: the block crossing (`palette_blockCross`), the frame coproduct
(`palette_frameComul`) and the slot merge (`palette_slotMerge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct
open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Opened SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {σ : Type} [Fintype σ] [DecidableEq σ] (Fm : CodeFamily σ) (codeWord : σ → Word (Letter R))
  (codeChart : ∀ s, Matrix (Fin (len (codeWord s)) → Fin q ⊕ Fin q) (Fm.X s) ℂ)

/-- **The frame coproduct at the palette**, from the graded `frameComul_mem`. -/
theorem palette_frameComul (iso : ∀ s, (codeChart s)ᴴ * codeChart s = 1)
    (wire : ∀ s, (1 : Matrix (Fm.X s) (Fm.X s) ℂ) ∈ R.currentCodeMapBank (shores (codeWord s))
      (shores (codeWord s)) (currents (codeWord s)) (currents (codeWord s)) (codeChart s) (codeChart s))
    (comul : ∀ s, copyMatrix (Fm.X s) ∈ R.currentCodeMapBank (shores (codeWord s))
      (Fin.append (shores (codeWord s)) (shores (codeWord s))) (currents (codeWord s))
      (Fin.append (currents (codeWord s)) (currents (codeWord s)))
      (codeChart s) (orderedProductChart (codeChart s) (codeChart s)))
    (cross : ∀ s t, Fm.cross s t ∈ R.currentCodeMapBank
      (Fin.append (shores (codeWord s)) (shores (codeWord t))) (Fin.append (shores (codeWord t)) (shores (codeWord s)))
      (Fin.append (currents (codeWord s)) (currents (codeWord t)))
      (Fin.append (currents (codeWord t)) (currents (codeWord s)))
      (orderedProductChart (codeChart s) (codeChart t)) (orderedProductChart (codeChart t) (codeChart s)))
    {N : ℕ} (sort : Fin (N + 1) → σ) :
    (Fm.frameMul sort)ᴴ ∈ R.currentCodeMapBank (shores (frameCableWord (fun i => codeWord (sort i))))
      (Fin.append (shores (frameCableWord (fun i => codeWord (sort i))))
        (shores (frameCableWord (fun i => codeWord (sort i)))))
      (currents (frameCableWord (fun i => codeWord (sort i))))
      (Fin.append (currents (frameCableWord (fun i => codeWord (sort i))))
        (currents (frameCableWord (fun i => codeWord (sort i)))))
      (frameCableChart (fun i => codeWord (sort i)) (fun i => codeChart (sort i)))
      (orderedProductChart (frameCableChart (fun i => codeWord (sort i)) (fun i => codeChart (sort i)))
        (frameCableChart (fun i => codeWord (sort i)) (fun i => codeChart (sort i)))) := by
  have g := (paletteMonoidalBank R).frameComul_mem (fun _ => Fm) codeWord (fun s => toDiag (codeChart s))
    (fun s => iso_toDiag (iso s)) (fun s => (mem_paletteDMem_iff _ _ _).mpr (wire s))
    (fun s => (mem_paletteDMem_prod_right_iff _ _ _ _).mpr (comul s))
    (fun s t => (mem_paletteDMem_prod_prod_iff _ _ _ _ _).mpr (cross s t)) sort
  let Q : PChart q R ((dIdx fun _ : Unit => Fm.Tup sort).T () ()) → Prop := fun s =>
    (fun _ : Unit => (Fm.frameMul sort)ᴴ) ∈ (paletteMonoidalBank R).DMem (X := fun _ => Fm.Tup sort)
      (Y := fun _ => Fm.Tup sort × Fm.Tup sort) (u := s.1) (v := .tensor s.1 s.1) s.2
      ((paletteMonoidalBank R).dprod (X := fun _ => Fm.Tup sort) (Y := fun _ => Fm.Tup sort) (u := s.1) (v := s.1)
        s.2 s.2)
  have g' : Q ⟨(paletteMonoidalBank R).cableWord (fun i => codeWord (sort i)),
      (paletteMonoidalBank R).cableChart (C := fun i _ => Fm.X (sort i)) (fun i => codeWord (sort i))
        (fun i => toDiag (codeChart (sort i)))⟩ := g
  rw [cableChart_sigma] at g'
  exact (mem_paletteDMem_prod_right_iff _ _ _ _).mp g'


end SymPlGH.Evaluation.Frames

module

public import SymPlGH.Evaluation.Frames.PaletteFrameBridge
public import SymPlGH.Evaluation.Frames.GradedFrameSlot
public import SymPlGH.Evaluation.Frames.GradedFrameThreaded

/-!
# The palette frame theorems as corollaries of the graded ones

See Lemmas 13.19 and 13.27.

The frame theorems over a monoidal graded bank, read at the palette bank (`paletteMonoidalBank`) through
`toDiag` and `cableChart_sigma`, give the palette statements with the charts (`frameCableChart`,
`orderedProductChart`) and the bank `currentCodeMapBank`:
* `palette_frameUnit` (the statement of `currentCodeMapBank_frameUnit`),
* `palette_frameMul` (of `currentCodeMapBank_frameMul`),
* `palette_slotExchange` (of `slotExchange_mem`),
* `palette_frameCable` (of `currentCodeMapBank_frameCable`).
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

section Inputs

variable {X Y Z V : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype V] [DecidableEq V]

/-- An isometric ordinary chart gives an isometric diagonal chart of the palette monoidal bank. -/
theorem iso_toDiag {w : Word (Letter R)} {A : Matrix (Fin (len w) → Fin q ⊕ Fin q) X ℂ} (h : Aᴴ * A = 1) :
    (paletteMonoidalBank R).iso (I := dIdx fun _ : Unit => X) (w := w) (toDiag A) :=
  isometry_submatrix A (unitDiagEquiv X) h

/-- A matrix out of a product chart is a diagonal member of the palette bank iff it is a member for
    the product of the two charts. -/
theorem mem_paletteDMem_prod_left_iff {u v w : Word (Letter R)} (A : Matrix (Fin (len u) → Fin q ⊕ Fin q) X ℂ)
    (C : Matrix (Fin (len v) → Fin q ⊕ Fin q) Y ℂ) (D : Matrix (Fin (len w) → Fin q ⊕ Fin q) Z ℂ)
    (M : Matrix Z (X × Y) ℂ) :
    (fun _ : Unit => M) ∈ (paletteMonoidalBank R).DMem (X := fun _ => X × Y) (Y := fun _ => Z)
      ((paletteMonoidalBank R).dprod (X := fun _ => X) (Y := fun _ => Y) (u := u) (v := v) (toDiag A) (toDiag C))
      (toDiag D) ↔
      M ∈ R.currentCodeMapBank (Fin.append (shores u) (shores v)) (shores w)
        (Fin.append (currents u) (currents v)) (currents w) (orderedProductChart A C) D := by
  rw [dprod_toDiag]
  refine (mem_paletteDMem_iff (R := R) (u := .tensor u v) (v := w) (orderedProductChart A C) D M).trans ?_
  rw [shores_tensor, currents_tensor]
  exact Iff.rfl

/-- A matrix into a product chart is a diagonal member of the palette bank iff it is a member for
    the product of the two charts. -/
theorem mem_paletteDMem_prod_right_iff {u v w : Word (Letter R)} (D : Matrix (Fin (len w) → Fin q ⊕ Fin q) Z ℂ)
    (A : Matrix (Fin (len u) → Fin q ⊕ Fin q) X ℂ) (C : Matrix (Fin (len v) → Fin q ⊕ Fin q) Y ℂ)
    (M : Matrix (X × Y) Z ℂ) :
    (fun _ : Unit => M) ∈ (paletteMonoidalBank R).DMem (X := fun _ => Z) (Y := fun _ => X × Y) (toDiag D)
      ((paletteMonoidalBank R).dprod (X := fun _ => X) (Y := fun _ => Y) (u := u) (v := v) (toDiag A) (toDiag C)) ↔
      M ∈ R.currentCodeMapBank (shores w) (Fin.append (shores u) (shores v))
        (currents w) (Fin.append (currents u) (currents v)) D (orderedProductChart A C) := by
  rw [dprod_toDiag]
  refine (mem_paletteDMem_iff (R := R) (u := w) (v := .tensor u v) D (orderedProductChart A C) M).trans ?_
  rw [shores_tensor, currents_tensor]
  exact Iff.rfl

/-- A matrix between two product charts is a diagonal member of the palette bank iff it is a member
    for the two product charts. -/
theorem mem_paletteDMem_prod_prod_iff {u v u' v' : Word (Letter R)} (A : Matrix (Fin (len u) → Fin q ⊕ Fin q) X ℂ)
    (C : Matrix (Fin (len v) → Fin q ⊕ Fin q) Y ℂ) (A' : Matrix (Fin (len u') → Fin q ⊕ Fin q) Z ℂ)
    (C' : Matrix (Fin (len v') → Fin q ⊕ Fin q) V ℂ) (M : Matrix (Z × V) (X × Y) ℂ) :
    (fun _ : Unit => M) ∈ (paletteMonoidalBank R).DMem (X := fun _ => X × Y) (Y := fun _ => Z × V)
      ((paletteMonoidalBank R).dprod (X := fun _ => X) (Y := fun _ => Y) (u := u) (v := v) (toDiag A) (toDiag C))
      ((paletteMonoidalBank R).dprod (X := fun _ => Z) (Y := fun _ => V) (u := u') (v := v') (toDiag A') (toDiag C')) ↔
      M ∈ R.currentCodeMapBank (Fin.append (shores u) (shores v)) (Fin.append (shores u') (shores v'))
        (Fin.append (currents u) (currents v)) (Fin.append (currents u') (currents v'))
        (orderedProductChart A C) (orderedProductChart A' C') := by
  rw [dprod_toDiag, dprod_toDiag]
  refine (mem_paletteDMem_iff (R := R) (u := .tensor u v) (v := .tensor u' v') (orderedProductChart A C)
    (orderedProductChart A' C') M).trans ?_
  rw [shores_tensor, currents_tensor, shores_tensor, currents_tensor]
  exact Iff.rfl

/-- The COPY product is the adjoint of the copy map. -/
theorem copyProduct_eq_copyMatrix (X : Type) [Fintype X] [DecidableEq X] :
    copyProduct X = (copyMatrix X)ᴴ := by
  ext z ⟨x, y⟩
  simp only [copyProduct, copyMatrix, Matrix.conjTranspose_apply]
  split_ifs <;> simp

end Inputs

variable {σ : Type} [Fintype σ] [DecidableEq σ] (Fm : CodeFamily σ) (codeWord : σ → Word (Letter R))
  (codeChart : ∀ s, Matrix (Fin (len (codeWord s)) → Fin q ⊕ Fin q) (Fm.X s) ℂ)

/-- **The frame product at the palette** (Lemma 13.19), from the graded `frameMul_mem`. -/
alias palette_frameMul := SymPlGH.Record.Direct.currentCodeMapBank_frameMul


/-- **The frame unit at the palette** (Lemma 13.19), from the graded `cableChart_unit`. -/
theorem palette_frameUnit {N : ℕ} {C : Fin (N + 1) → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (W : Fin (N + 1) → Word (Letter R)) (χ : ∀ i, Matrix (Fin (len (W i)) → Fin q ⊕ Fin q) (C i) ℂ)
    (unit : ∀ i, unitColumn (C i) ∈ R.currentCodeMapBank (shores (.empty : Word (Letter R))) (shores (W i))
      (currents (.empty : Word (Letter R))) (currents (W i)) (emptyChart q) (χ i)) :
    unitColumn (∀ i, C i) ∈ R.currentCodeMapBank (shores (.empty : Word (Letter R)))
      (shores (frameCableWord W)) (currents (.empty : Word (Letter R))) (currents (frameCableWord W))
      (emptyChart q) (frameCableChart W χ) := by
  have g := (paletteMonoidalBank R).cableChart_unit (C := fun i _ => C i) W (fun i => toDiag (χ i))
    (fun i => (mem_paletteDMem_iff (u := .empty) (emptyChart q) (χ i) _).mpr (unit i))
  let Q : PChart q R ((dIdx fun _ : Unit => ∀ i, C i).T () ()) → Prop := fun s =>
    (fun _ : Unit => constCol (∀ i, C i)) ∈ (paletteMonoidalBank R).DMem (X := fun _ => Unit)
      (Y := fun _ => ∀ i, C i) (u := .empty) (v := s.1) (toDiag (emptyChart q)) s.2
  have g' : Q ⟨(paletteMonoidalBank R).cableWord W,
    (paletteMonoidalBank R).cableChart (C := fun i _ => C i) W (fun i => toDiag (χ i))⟩ := g
  rw [cableChart_sigma] at g'
  exact (mem_paletteDMem_iff (u := .empty) (emptyChart q) _ _).mp g'

/-- **The slot exchanges at the palette** (Lemmas 13.19 and 13.27), from the graded `slotExchange_mem`. -/
theorem palette_slotExchange (iso : ∀ s, (codeChart s)ᴴ * codeChart s = 1)
    (wire : ∀ s, (1 : Matrix (Fm.X s) (Fm.X s) ℂ) ∈ R.currentCodeMapBank (shores (codeWord s))
      (shores (codeWord s)) (currents (codeWord s)) (currents (codeWord s)) (codeChart s) (codeChart s))
    (cross : ∀ s t, Fm.cross s t ∈ R.currentCodeMapBank
      (Fin.append (shores (codeWord s)) (shores (codeWord t))) (Fin.append (shores (codeWord t)) (shores (codeWord s)))
      (Fin.append (currents (codeWord s)) (currents (codeWord t)))
      (Fin.append (currents (codeWord t)) (currents (codeWord s)))
      (orderedProductChart (codeChart s) (codeChart t)) (orderedProductChart (codeChart t) (codeChart s)))
    {m : ℕ} (sort : Fin (m + 2) → σ) (g : SlotPerm (slotCount sort)) :
    Fm.slotExchange sort g ∈ R.currentCodeMapBank (shores (frameCableWord fun i => codeWord (sort i)))
      (shores (frameCableWord fun i => codeWord (sort i))) (currents (frameCableWord fun i => codeWord (sort i)))
      (currents (frameCableWord fun i => codeWord (sort i)))
      (frameCableChart (fun i => codeWord (sort i)) (fun i => codeChart (sort i)))
      (frameCableChart (fun i => codeWord (sort i)) (fun i => codeChart (sort i))) := by
  have h := (paletteMonoidalBank R).slotExchange_mem (F := fun _ => Fm) (codeWord := codeWord)
    (codeChart := fun s => toDiag (codeChart s)) (fun s => iso_toDiag (iso s))
    (fun s => (mem_paletteDMem_iff _ _ _).mpr (wire s))
    (fun s t => (mem_paletteDMem_prod_prod_iff _ _ _ _ _).mpr (cross s t)) sort g
  let Q : PChart q R ((dIdx fun _ : Unit => Fm.Tup sort).T () ()) → Prop := fun s =>
    (fun _ : Unit => Fm.slotExchange sort g) ∈ (paletteMonoidalBank R).DMem (X := fun _ => Fm.Tup sort)
      (Y := fun _ => Fm.Tup sort) (u := s.1) (v := s.1) s.2 s.2
  have g' : Q ⟨(paletteMonoidalBank R).cableWord (fun i => codeWord (sort i)),
    (paletteMonoidalBank R).cableChart (C := fun i _ => Fm.X (sort i)) (fun i => codeWord (sort i))
      (fun i => toDiag (codeChart (sort i)))⟩ := h
  rw [cableChart_sigma] at g'
  exact (mem_paletteDMem_iff _ _ _).mp g'

/-- **The slot embedding at the palette** (Lemma 13.19), from the graded `slotEmbedding_mem`. -/
theorem palette_slotEmbedding {N : ℕ} {C : Fin (N + 1) → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (W : Fin (N + 1) → Word (Letter R)) (χ : ∀ i, Matrix (Fin (len (W i)) → Fin q ⊕ Fin q) (C i) ℂ)
    (wire : ∀ i, (1 : Matrix (C i) (C i) ℂ) ∈ R.currentCodeMapBank (shores (W i)) (shores (W i))
      (currents (W i)) (currents (W i)) (χ i) (χ i))
    (unit : ∀ i, unitColumn (C i) ∈ R.currentCodeMapBank (shores (.empty : Word (Letter R))) (shores (W i))
      (currents (.empty : Word (Letter R))) (currents (W i)) (emptyChart q) (χ i)) (j : Fin (N + 1)) :
    slotEmbedding (C := C) j ∈ R.currentCodeMapBank (shores (W j)) (shores (frameCableWord W))
      (currents (W j)) (currents (frameCableWord W)) (χ j) (frameCableChart W χ) := by
  have h := (paletteMonoidalBank R).slotEmbedding_mem (C := fun i _ => C i) W (fun i => toDiag (χ i))
    (fun i => (mem_paletteDMem_iff _ _ _).mpr (wire i))
    (fun i => (mem_paletteDMem_iff (u := .empty) (emptyChart q) (χ i) _).mpr (unit i)) j
  let Q : PChart q R ((dIdx fun _ : Unit => ∀ i, C i).T () ()) → Prop := fun s =>
    (fun _ : Unit => slotEmbedding (C := C) j) ∈ (paletteMonoidalBank R).DMem (X := fun _ => C j)
      (Y := fun _ => ∀ i, C i) (u := W j) (v := s.1) (toDiag (χ j)) s.2
  have g' : Q ⟨(paletteMonoidalBank R).cableWord W,
    (paletteMonoidalBank R).cableChart (C := fun i _ => C i) W (fun i => toDiag (χ i))⟩ := h
  rw [cableChart_sigma] at g'
  exact (mem_paletteDMem_iff _ _ _).mp g'

end SymPlGH.Evaluation.Frames

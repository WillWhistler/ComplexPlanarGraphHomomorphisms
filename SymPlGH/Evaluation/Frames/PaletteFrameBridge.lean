module

public import SymPlGH.Evaluation.Frames.PaletteMonoidalBank
public import SymPlGH.Evaluation.Frames.GradedFrameCable
public import SymPlGH.Even.Direct.Even.EvenRouteFrameCable

/-!
# Reading the palette bank's diagonal charts as ordinary charts

See Theorem 15.22 and Lemma 13.19.

At one point a diagonal family is a set read through the subtype `{x // () = ()}`. A palette chart `A` of a set
`X` is the diagonal chart `toDiag A` of `paletteMonoidalBank` (`toDiag`), and pointwise membership between such
charts is membership in `currentCodeMapBank` (`mem_paletteDMem_iff`). The diagonal tensor, relabelling and frame
cable of such charts are the ordered product chart, the reindexed chart and the frame cable chart
(`dprod_toDiag`, `drel_toDiag`, `cableChart_toDiag`); a diagonal chart next to an arbitrary chart is their
ordered product (`lprod_toDiag`, `rprod_toDiag`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct
open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- The coordinates of the diagonal family of a set at the single point are the set. -/
def unitDiagEquiv (X : Type) [Fintype X] [DecidableEq X] : (dIdx fun _ : Unit => X).T () () ≃ X :=
  Equiv.subtypeUnivEquiv (fun _ => rfl)

/-- **A palette chart as a diagonal chart** at the single point. -/
def toDiag {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] (A : Matrix (Fin n → Fin q ⊕ Fin q) X ℂ) :
    Matrix (Fin n → Fin q ⊕ Fin q) ((dIdx fun _ : Unit => X).T () ()) ℂ :=
  A.submatrix id (unitDiagEquiv X)

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Membership in the palette monoidal bank of ordinary charts. -/
theorem paletteMonoidalBank_mem {u v : Word (Letter R)} {I J : GIdx Unit}
    (A : Matrix (Fin (len u) → Fin q ⊕ Fin q) (I.T () ()) ℂ) (C : Matrix (Fin (len v) → Fin q ⊕ Fin q) (J.T () ()) ℂ)
    (M : GMat I J) :
    M ∈ (paletteMonoidalBank R).Mem (u := u) (v := v) A C ↔
      M () () ∈ R.currentCodeMapBank (shores u) (shores v) (currents u) (currents v) A C := Iff.rfl

/-- **Pointwise membership at the palette is membership in the bank.** -/
theorem mem_paletteDMem_iff {u v : Word (Letter R)} (A : Matrix (Fin (len u) → Fin q ⊕ Fin q) X ℂ)
    (C : Matrix (Fin (len v) → Fin q ⊕ Fin q) Y ℂ) (M : Matrix Y X ℂ) :
    (fun _ : Unit => M) ∈ (paletteMonoidalBank R).DMem (X := fun _ => X) (Y := fun _ => Y)
      (u := u) (v := v) (toDiag A) (toDiag C) ↔
      M ∈ R.currentCodeMapBank (shores u) (shores v) (currents u) (currents v) A C := by
  change dMat (fun _ : Unit => M) ∈ (paletteMonoidalBank R).Mem (u := u) (v := v) (toDiag A) (toDiag C) ↔ _
  rw [paletteMonoidalBank_mem]
  constructor
  · intro h
    have k := R.currentCodeMapBank_recastCuts (A' := A) (B' := C) h rfl rfl rfl rfl rfl rfl
      (unitDiagEquiv X).symm (unitDiagEquiv Y).symm
      (by ext z x; simp [toDiag]) (by ext z x; simp [toDiag])
    refine Set.mem_of_eq_of_mem ?_ k
    ext y x
    rfl
  · intro h
    have k := R.currentCodeMapBank_recastCuts (A' := toDiag A) (B' := toDiag C) h rfl rfl rfl rfl rfl rfl
      (unitDiagEquiv X) (unitDiagEquiv Y) (by ext z x; simp [toDiag]) (by ext z x; simp [toDiag])
    refine Set.mem_of_eq_of_mem ?_ k
    ext y x
    rfl

/-- The diagonal product in the palette monoidal bank of two ordinary charts, read back as an
    ordinary chart, is their product chart. -/
theorem dprod_toDiag {u v : Word (Letter R)} (A : Matrix (Fin (len u) → Fin q ⊕ Fin q) X ℂ)
    (C : Matrix (Fin (len v) → Fin q ⊕ Fin q) Y ℂ) :
    ((paletteMonoidalBank R).dprod (X := fun _ => X) (Y := fun _ => Y) (u := u) (v := v) (toDiag A) (toDiag C) :
      Matrix _ _ ℂ) = toDiag (orderedProductChart A C) := by
  funext z t
  obtain ⟨⟨x, y⟩, h⟩ := t
  rfl

/-- Relabelling an ordinary chart, read as a diagonal chart, along `e` gives the diagonal chart of
    `A` with its columns reindexed by `e`. -/
theorem drel_toDiag {w : Word (Letter R)} {X' : Type} [Fintype X'] [DecidableEq X']
    (A : Matrix (Fin (len w) → Fin q ⊕ Fin q) X ℂ) (e : X' ≃ X) :
    ((paletteMonoidalBank R).drel (X := fun _ => X) (X' := fun _ => X') (w := w) (toDiag A) (fun _ => e) :
      Matrix _ _ ℂ) = toDiag (A.submatrix id e) := by
  funext z t
  obtain ⟨x, h⟩ := t
  rfl

/-- A word of the palette with a chart of a set. -/
abbrev PChart (q : ℕ) {P : Presentation q q} (R : ResiduePalette P) (I : Type) : Type :=
  Σ w : Word (Letter R), Matrix (Fin (len w) → Fin q ⊕ Fin q) I ℂ

/-- **The diagonal frame cable at the palette is the frame cable**, as charted words. -/
theorem cableChart_sigma : ∀ {N : ℕ} {C : Fin (N + 1) → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (W : Fin (N + 1) → Word (Letter R)) (χ : ∀ i, Matrix (Fin (len (W i)) → Fin q ⊕ Fin q) (C i) ℂ),
    (⟨(paletteMonoidalBank R).cableWord W,
      (paletteMonoidalBank R).cableChart (C := fun i _ => C i) W (fun i => toDiag (χ i))⟩ :
        PChart q R ((dIdx fun _ : Unit => ∀ i, C i).T () ())) =
      ⟨frameCableWord W, toDiag (frameCableChart W χ)⟩
  | 0, C, _, _, W, χ => by
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact drel_toDiag (χ 0) (oneSlotEquiv C)
  | N + 1, C, _, _, W, χ => by
    let f : PChart q R ((dIdx fun _ : Unit => ∀ i : Fin (N + 1), C i.succ).T () ()) →
        PChart q R ((dIdx fun _ : Unit => ∀ i, C i).T () ()) := fun s =>
      ⟨.tensor (W 0) s.1, (paletteMonoidalBank R).drel (X := fun _ => C 0 × ∀ i : Fin (N + 1), C i.succ)
        (X' := fun _ => ∀ i, C i) (w := .tensor (W 0) s.1)
        ((paletteMonoidalBank R).dprod (X := fun _ => C 0) (Y := fun _ => ∀ i : Fin (N + 1), C i.succ)
          (u := W 0) (v := s.1) (toDiag (χ 0)) s.2) (fun _ => (Fin.consEquiv C).symm)⟩
    have IH := cableChart_sigma (fun i => W i.succ) (fun i => χ i.succ)
    calc (⟨(paletteMonoidalBank R).cableWord W,
          (paletteMonoidalBank R).cableChart (C := fun i _ => C i) W (fun i => toDiag (χ i))⟩ :
            PChart q R ((dIdx fun _ : Unit => ∀ i, C i).T () ()))
        = f ⟨(paletteMonoidalBank R).cableWord (fun i => W i.succ),
            (paletteMonoidalBank R).cableChart (C := fun i _ => C i.succ) (fun i => W i.succ)
              (fun i => toDiag (χ i.succ))⟩ := rfl
      _ = f ⟨frameCableWord (fun i => W i.succ), toDiag (frameCableChart (fun i => W i.succ) (fun i => χ i.succ))⟩ := by
          rw [IH]
      _ = ⟨frameCableWord W, toDiag (frameCableChart W χ)⟩ := by
          refine Sigma.ext rfl (heq_of_eq ?_)
          change ((paletteMonoidalBank R).drel _ _ : Matrix _ _ ℂ) = _
          rw [dprod_toDiag]
          exact drel_toDiag (R := R) (w := frameCableWord W)
            (orderedProductChart (χ 0) (frameCableChart (fun i => W i.succ) (fun i => χ i.succ)))
            (Fin.consEquiv C).symm

end SymPlGH.Evaluation.Frames

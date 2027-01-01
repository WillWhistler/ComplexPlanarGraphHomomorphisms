module

public import SymPlGH.Evaluation.Ordinary.Palette.LibRep
public import SymPlGH.Evaluation.Ordinary.ClassPinch

/-!
# Finite power rays of represented endomorphisms; the pinching is represented

Lemma 17.7 (finite raw type of the palette of tildes) and Lemma 13.1. The powers of a multiple of
the reading of a diagram of the library alphabet are multiples of
readings of the iterated diagram, so with finitely many rays of readings at a boundary they lie on
finitely many rays (`finitePowerRays_of_libRep`). The pinching onto the code atoms is placed
(`pinchPlace`), hence represented (`pinch_rep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open PlanarHom SymPlGH
open scoped Matrix Kronecker

variable {n : ℕ} {Lib : OrderedTensorLibrary (Fin n) ℂ}

/-- The `(k + 1)`-fold composite of a diagram with itself. -/
def iterLib {W : Word Unit} (d : Diagram (libAlphabet Lib).Gen W W) : ℕ → Diagram (libAlphabet Lib).Gen W W
  | 0 => d
  | k + 1 => .comp (iterLib d k) d

/-- The reading of the iterate `iterLib d k` is the `(k + 1)`-th power of the reading of `d`. -/
theorem libRead_iterLib {W : Word Unit} (d : Diagram (libAlphabet Lib).Gen W W) (k : ℕ) :
    libRead Lib (iterLib d k) = (libRead Lib d) ^ (k + 1) := by
  induction k with
  | zero => simp [iterLib]
  | succ k ih =>
    show libRead Lib d * libRead Lib (iterLib d k) = _
    rw [ih, pow_succ' _ (k + 1)]

/-- **A represented endomorphism has finitely many rays of positive powers** when the readings at
its boundary lie on finitely many rays. -/
theorem finitePowerRays_of_libRep {W : Word Unit}
    {N : Matrix (Index (fun _ : Unit => n) W) (Index (fun _ : Unit => n) W) ℂ}
    (hN : LibRep Lib N)
    (raw : (projectiveRay ℂ '' Set.range
      ((libAlphabet Lib).read' : Diagram (libAlphabet Lib).Gen W W → _)).Finite) :
    FinitePowerRays N := by
  obtain ⟨d, c, hd⟩ := hN
  unfold FinitePowerRays
  refine (raw.union (Set.finite_singleton ⊥)).subset ?_
  rintro _ ⟨k, rfl⟩
  dsimp only
  have e : N ^ (k + 1) = c ^ (k + 1) • libRead Lib (iterLib d k) := by
    rw [hd, smul_pow, libRead_iterLib]
  by_cases hc : c = 0
  · right
    rw [e, hc, zero_pow (Nat.succ_ne_zero k), zero_smul]
    simp [projectiveRay]
    rfl
  · left
    exact ⟨libRead Lib (iterLib d k), ⟨iterLib d k, rfl⟩,
      by rw [e, SymPlGH.projectiveRay_smul_nonzero ℂ _ (pow_ne_zero _ hc)]; rfl⟩

/-- **The pinching onto the code atoms is represented** when the code projection is placed. -/
theorem pinch_rep (C : CodeAtoms (Fin n))
    (F : PlacedRectangular Lib (RingHom.id ℂ) (rectOf n (X := pair) (Y := pair) (codePK C))) :
    LibRep Lib (X := pair) (Y := pair) (pinchChannel C) :=
  LibRep.gen ⟨(pinchPlace C F).congr (by ext y x; rfl)⟩

end SymPlGH.Evaluation.Ordinary.Palette

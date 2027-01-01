module

public import SymPlGH.Evaluation.Frames.MonoidalBank
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# The frame cable in a monoidal graded bank

See Lemma 13.19 (the full frame `A` takes `n_s` slots of each sort, and slot products, units, adjoints and
permutations on it are actual; the frame passes a carrier by successive passages, cabled) and Lemma 15.16 (the
cabled passage of a power of codes).

In a monoidal graded bank `B`, the frame on the slots `0, …, N` is placed on the concatenation of the words
of its slots (`cableWord`), charted on the diagonal family of the tuples, the pointwise product of the
slot charts read along `Fin.consEquiv` (`cableChart`). The chart is isometric (`iso_cableChart`), its
identity is a member (`cableChart_wire`) and the constant state, the unit of the frame, is a member
(`cableChart_unit`) when those of the slots are.

A carrier is an arbitrary charted word `H` with coordinates `J`; the passage of a diagonal code `C`
through it is a graded map from `lmix C J` (code at the first point, then the carrier) to `rmix J C`
(the carrier, then the code at the second point). The cabled passage of the frame (`gCablePass`) has as
blocks at `(α, γ)` the ordered products of the blocks of the slots (`gCableBlocks`); it is a member when
every slot passage is (`gCablePass_mem`): at `N + 2` slots it is the passage of the tail followed by the
passage of slot `0`, reassociated.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix
open scoped Kronecker

variable {G : Type} [Fintype G] [DecidableEq G]

/-- The tuples of one slot are its labels. -/
def slotOneEquiv (C : Fin 1 → Type) : (∀ i, C i) ≃ C 0 :=
  (Fin.consEquiv C).symm.trans (Equiv.prodUnique _ _)

/-- The constant column on a finite set. -/
abbrev constCol (X : Type) : Matrix X Unit ℂ := Matrix.of fun _ _ => 1

/-! ## Graded passages of diagonal codes through a carrier -/

section Passage

variable {J : GIdx G}

end Passage

namespace MonoidalBank

variable (B : MonoidalBank G)

/-! ## Charts next to a carrier: relabelling and reassociation -/

section Charts

variable {X X' Y : G → Type} [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Fintype (X' a)]
  [∀ a, DecidableEq (X' a)] [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {J : GIdx G}

end Charts

/-! ## The frame cable -/

/-- **The word of the frame on the slots `0, …, N`**: the slot words concatenated in slot order. -/
def cableWord : ∀ {N : ℕ}, (Fin (N + 1) → B.Wd) → B.Wd
  | 0, W => W 0
  | _ + 1, W => B.tensor (W 0) (cableWord (fun i => W i.succ))

/-- **The chart of the frame on the slots `0, …, N`**: the pointwise product of the slot charts, read on
the tuples. -/
def cableChart : ∀ {N : ℕ} {C : Fin (N + 1) → G → Type} [∀ i a, Fintype (C i a)] [∀ i a, DecidableEq (C i a)]
    (W : Fin (N + 1) → B.Wd), (∀ i, B.Chart (W i) (dIdx (C i))) →
    B.Chart (B.cableWord W) (dIdx fun a => ∀ i, C i a)
  | 0, C, _, _, _, χ => B.drel (χ 0) (fun a => slotOneEquiv (fun i => C i a))
  | _ + 1, C, _, _, W, χ => B.drel (B.dprod (χ 0) (cableChart (fun i => W i.succ) (fun i => χ i.succ)))
      (fun a => (Fin.consEquiv fun i => C i a).symm)

/-- **The chart of the frame is isometric** when the slot charts are. -/
theorem iso_cableChart : ∀ {N : ℕ} {C : Fin (N + 1) → G → Type} [∀ i a, Fintype (C i a)]
    [∀ i a, DecidableEq (C i a)] (W : Fin (N + 1) → B.Wd) (χ : ∀ i, B.Chart (W i) (dIdx (C i))),
    (∀ i, B.iso (χ i)) → B.iso (B.cableChart W χ)
  | 0, _, _, _, _, _, iso => B.iso_drel _ (iso 0)
  | _ + 1, _, _, _, W, χ, iso =>
    B.iso_drel _ (B.iso_dprod (iso 0) (iso_cableChart (fun i => W i.succ) (fun i => χ i.succ) (fun i => iso i.succ)))

/-- **The identity of the frame is a member** when those of the slots are. -/
theorem cableChart_wire : ∀ {N : ℕ} {C : Fin (N + 1) → G → Type} [∀ i a, Fintype (C i a)]
    [∀ i a, DecidableEq (C i a)] (W : Fin (N + 1) → B.Wd) (χ : ∀ i, B.Chart (W i) (dIdx (C i))),
    (∀ i, (fun a => (1 : Matrix (C i a) (C i a) ℂ)) ∈ B.DMem (χ i) (χ i)) →
    (fun a => (1 : Matrix (∀ i, C i a) (∀ i, C i a) ℂ)) ∈ B.DMem (B.cableChart W χ) (B.cableChart W χ)
  | 0, C, _, _, _, χ, wire => by
    have k := DMem.relabel B (fun a => slotOneEquiv (fun i => C i a)) (fun a => slotOneEquiv (fun i => C i a))
      (wire 0)
    refine Set.mem_of_eq_of_mem ?_ k
    funext a
    exact (Matrix.submatrix_one_equiv _).symm
  | _ + 1, C, _, _, W, χ, wire => by
    have p := DMem.parallel B (wire 0) (cableChart_wire (fun i => W i.succ) (fun i => χ i.succ) (fun i => wire i.succ))
    have k := DMem.relabel B (fun a => (Fin.consEquiv fun i => C i a).symm)
      (fun a => (Fin.consEquiv fun i => C i a).symm) p
    refine Set.mem_of_eq_of_mem ?_ k
    funext a
    rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- **The unit of the frame is a member** (Lemma 13.19) when the units of the slots are: the constant state
on the tuples. -/
theorem cableChart_unit : ∀ {N : ℕ} {C : Fin (N + 1) → G → Type} [∀ i a, Fintype (C i a)]
    [∀ i a, DecidableEq (C i a)] (W : Fin (N + 1) → B.Wd) (χ : ∀ i, B.Chart (W i) (dIdx (C i))),
    (∀ i, (fun a => constCol (C i a)) ∈ B.DMem B.unitChart (χ i)) →
    (fun a => constCol (∀ i, C i a)) ∈ B.DMem B.unitChart (B.cableChart W χ)
  | 0, C, _, _, _, χ, unit => by
    have k := (DMem.relabel_out_iff B B.unitChart (χ 0) _ (fun a => slotOneEquiv (fun i => C i a))).mpr (unit 0)
    refine Set.mem_of_eq_of_mem ?_ k
    funext a
    rfl
  | _ + 1, C, _, _, W, χ, unit => by
    have p := DMem.parallel B (unit 0) (cableChart_unit (fun i => W i.succ) (fun i => χ i.succ) (fun i => unit i.succ))
    have p' := (DMem.lunit_in B _ _ _).mp p
    have k := (DMem.relabel_out_iff B B.unitChart _ _ (fun a => (Fin.consEquiv fun i => C i a).symm)).mpr p'
    refine Set.mem_of_eq_of_mem ?_ k
    funext a
    ext x u
    simp

/-! ## The cabled passage of the frame through a carrier -/

end MonoidalBank

end SymPlGH.Evaluation.Frames

module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlindKeysLive

/-!
# The support of the sector-blind matrix part

See Lemma 17.27.

A nonzero entry of the sector-blind matrix part of an atom has a nonzero bit block, so a nonzero entry of the family at
the matrix parts with some bits (`blindM_ne_zero_entry`). So the sector-blind matrix part lives where the family does:
its nonzero entries fit the label paths that the nonzero entries of the family fit (`blindM_fits`), and they lie in the
sets of matrix parts of the coordinates in the sets the nonzero entries of the family lie in (`LiftSet₀`,
`blindM_ports`). Sets of coordinates restrict to the live coordinates (`LiveSet`, `wordIn₀_liveSet_iff`), and the sets
of the M route given on the coordinates of a labelled fibre are sets of this kind (`wordIn₀_iff_wordIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord Ribbon
open Matrix

/-! ## Sets of matrix parts -/

section Sets

variable {n : ℕ} {dim dim₀ μ : Fin n → ℕ} (sp : ∀ x, Fin (dim x) ≃ Fin (dim₀ x) × Fin (μ x))

/-- **The sets of the matrix parts of sets of coordinates**: a matrix part lies in the set at a position when one of
its coordinates does. -/
def LiftSet₀ (Q : ℕ → ∀ x : Fin n, Fin (dim x) → Prop) : ℕ → ∀ x : Fin n, Fin (dim₀ x) → Prop :=
  fun m x t₀ => ∃ b, Q m x ((sp x).symm (t₀, b))

/-- **The matrix parts of a coordinate tuple in sets lie in the sets of matrix parts.** -/
theorem wordIn₀_liftSet₀ : ∀ (Q : ℕ → ∀ x : Fin n, Fin (dim x) → Prop) (w : List (Fin n)) (s : WordIdx dim w),
    WordIn₀ Q w s → WordIn₀ (LiftSet₀ sp Q) w (splitW sp w s).1
  | _, [], _, _ => trivial
  | Q, x :: w, (t, s), ⟨h0, hs⟩ => by
    rw [splitW_cons]
    refine ⟨⟨(sp x t).2, ?_⟩, wordIn₀_liftSet₀ (fun m => Q (m + 1)) w s hs⟩
    rw [Prod.mk.eta, Equiv.symm_apply_apply]
    exact h0

end Sets

/-! ## The support of the sector-blind matrix part -/

section Supp

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {A : Type} {inp out : A → List (Fin n)}
  {K : KronCoords n J₀} (Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx K.dim (out k)) (WordIdx K.dim (inp k)) ℂ)
  {C : QCoordsK K} (Bt : ∀ k (_ _ : J₀), Fin 2 → Matrix (WordIdx C.μx (out k)) (WordIdx C.μx (inp k)) ℂ)
  (τOf : ∀ k (_ _ : J₀), WordIdx C.dim₀ (out k) → WordIdx C.dim₀ (inp k) → Fin 2)

/-- **A nonzero entry of the sector-blind matrix part is a nonzero entry of the family** at its matrix parts with some
bits. -/
theorem blindM_ne_zero_entry {k : A} {a c : J₀} {j : WordIdx C.dim₀ (out k)} {i : WordIdx C.dim₀ (inp k)}
    (h : blindM Ψk Bt τOf k a c j i ≠ 0) :
    ∃ b' b, Ψk k a c ((splitW C.sp (out k)).symm (j, b')) ((splitW C.sp (inp k)).symm (i, b)) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  have e : bitBlk C.sp (Ψk k a c) j i = 0 := by
    ext b' b
    exact hc b' b
  show bitCoef _ (bitBlk C.sp (Ψk k a c) j i) = 0
  rw [e, bitCoef_zero]

/-- **The nonzero entries of the sector-blind matrix part fit the label paths** that the nonzero entries of the family
at the outer labels fit. -/
theorem blindM_fits (k : A) (a c : J₀) (p : Path J₀ (inp k)) (q : Path J₀ (out k))
    (hsupp : ∀ j i, Ψk k a c j i ≠ 0 → Fits₀Of K.lab _ q j ∧ Fits₀Of K.lab _ p i)
    (j : WordIdx C.dim₀ (out k)) (i : WordIdx C.dim₀ (inp k)) (h : blindM Ψk Bt τOf k a c j i ≠ 0) :
    Fits₀Of C.lab₀ _ q j ∧ Fits₀Of C.lab₀ _ p i := by
  obtain ⟨b', b, hne⟩ := blindM_ne_zero_entry Ψk Bt τOf h
  obtain ⟨hq, hp⟩ := hsupp _ _ hne
  rw [C.fits_iff, Equiv.apply_symm_apply] at hq hp
  exact ⟨hq, hp⟩

/-- **The nonzero entries of the sector-blind matrix part lie in the sets of matrix parts** of sets the nonzero
entries of the family at the outer labels lie in. -/
theorem blindM_ports (k : A) (a c : J₀) (Qo Qi : ℕ → ∀ x : Fin n, Fin (K.dim x) → Prop)
    (hsupp : ∀ j i, Ψk k a c j i ≠ 0 → WordIn₀ Qo (out k) j ∧ WordIn₀ Qi (inp k) i)
    (j : WordIdx C.dim₀ (out k)) (i : WordIdx C.dim₀ (inp k)) (h : blindM Ψk Bt τOf k a c j i ≠ 0) :
    WordIn₀ (LiftSet₀ C.sp Qo) (out k) j ∧ WordIn₀ (LiftSet₀ C.sp Qi) (inp k) i := by
  obtain ⟨b', b, hne⟩ := blindM_ne_zero_entry Ψk Bt τOf h
  obtain ⟨ho, hi⟩ := hsupp _ _ hne
  have e1 := wordIn₀_liftSet₀ C.sp Qo (out k) _ ho
  have e2 := wordIn₀_liftSet₀ C.sp Qi (inp k) _ hi
  rw [Equiv.apply_symm_apply] at e1 e2
  exact ⟨e1, e2⟩

end Supp

/-! ## Sets on the live coordinates -/

section Live

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} (K : KronCoords n J₀) (live : ∀ x, Fin (K.dim x) → Prop)
  [∀ x, DecidablePred (live x)]

/-- **Sets of coordinates restricted to the live coordinates.** -/
def LiveSet (Q : ℕ → ∀ x : Fin n, Fin (K.dim x) → Prop) : ℕ → ∀ x : Fin n, Fin ((liveCoords K live).dim x) → Prop :=
  fun m x t => Q m x (liveEmb K live x t)

/-- **A live coordinate tuple lies in the restricted sets exactly when its coordinates lie in the sets.** -/
theorem wordIn₀_liveSet_iff : ∀ (Q : ℕ → ∀ x : Fin n, Fin (K.dim x) → Prop) (w : List (Fin n))
    (s : WordIdx (liveCoords K live).dim w),
    WordIn₀ (LiveSet K live Q) w s ↔ WordIn₀ Q w (embW (liveEmb K live) w s)
  | _, [], _ => Iff.rfl
  | Q, _ :: w, (_, s) => and_congr Iff.rfl (wordIn₀_liveSet_iff (fun m => Q (m + 1)) w s)

end Live

/-! ## The sets of a labelled fibre -/

section Fibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}

/-- **The sets of the coordinates of a labelled fibre by position are sets of coordinates.** -/
theorem wordIn₀_iff_wordIn : ∀ (Q : ℕ → ∀ x : Fin n, Fin (pdim Φ σ x) → Prop) (w : List (Fin n))
    (s : WordIdx (pdim Φ σ) w), WordIn₀ Q w s ↔ WordIn Q w s
  | _, [], _ => Iff.rfl
  | Q, _ :: w, (_, s) => and_congr Iff.rfl (wordIn₀_iff_wordIn (fun m => Q (m + 1)) w s)

end Fibre

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

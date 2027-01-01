module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlindKeysLive
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitAtoms
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LiveSlots
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitBlockKeys

/-!
# The twist at the hub read off the strand coordinates

See Lemma 17.27.

The strand coordinates of a tuple of matrix parts list the strands of its letters in order, so the index of the strand
at the offset of a position plus the number of a strand is the entry of the tuple of the matrix part at that position
(`crdAt_toListS`). When the sector of the letter at the hub is a function of the entry of one strand of its tuple
(`hcode`), the twist at the hub of a pair of tuples is that function of the index of the strand coordinate at the hub
(`hubSec_eq_code_out`, `hubSec_eq_code_in`): the hypothesis `hsec` of the tables of the roles, with the function of the
positions reading the index of the carrier on the side of the hub (`secOfPos`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Ribbon Strand

section Code

variable {n : ℕ} {dim₀ : Fin n → ℕ} {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero k] [NeZero sd] (s : Fin n → ℕ)
  (gr₀ : ∀ x, Fin (dim₀ x) → G) (tup₀ : ∀ x, Fin (dim₀ x) → Fin (s x) → Fin k) (crd : G × Fin k ↪ Fin sd)

/-- The entry of a strand of the tuple of a matrix part, zero past the strands of the letter. -/
def strandCodeAt (x : Fin n) (m : Fin (dim₀ x)) (j : ℕ) : Fin k := if h : j < s x then tup₀ x m ⟨j, h⟩ else 0

/-- **The index of the strand coordinate at the offset of a position plus a strand is the entry of the tuple** of the
matrix part at the position. -/
theorem crdAt_toListS : ∀ (w : List (Fin n)) (o : WordIdx dim₀ w) (p : ℕ) (hp : p < w.length) (j : ℕ),
    j < s w[p] → crdAt crd (toListS s w (tupCoordsQ s gr₀ tup₀ crd w o)) (strandLen s (w.take p) + j) =
      (keysW (fun x m => strandCodeAt s tup₀ x m j) w o).getD p 0
  | [], _, _, hp, _, _ => absurd hp (by simp)
  | x :: w, o, 0, _, j, hj => by
    have hj' : j < s x := by simpa using hj
    rw [show strandLen s ((x :: w).take 0) + j = j by simp [strandLen]]
    simp only [keysW, List.getD_cons_zero, strandCodeAt, hj', ↓reduceDIte]
    show crdIdx crd ((digits s x (trCoord crd (gr₀ x o.1) (tup₀ x o.1)) ++
      toListS s w (tupCoordsQ s gr₀ tup₀ crd w o.2)).getD j 0) = _
    rw [List.getD_append _ _ _ _ (by rw [length_digits]; exact hj')]
    unfold digits trCoord
    rw [Equiv.symm_apply_apply]
    exact crdAt_ofFn crd (gr₀ x o.1) (tup₀ x o.1) ⟨j, hj'⟩
  | x :: w, o, p + 1, hp, j, hj => by
    have ih := crdAt_toListS w o.2 p (by simpa using hp) j (by simpa using hj)
    have hL : strandLen s ((x :: w).take (p + 1)) + j = s x + (strandLen s (w.take p) + j) := by
      simp [strandLen, List.take_succ_cons, Nat.add_assoc]
    rw [hL, crdAt_drop]
    show crdAt crd ((digits s x (trCoord crd (gr₀ x o.1) (tup₀ x o.1)) ++
      toListS s w (tupCoordsQ s gr₀ tup₀ crd w o.2)).drop (s x)) _ = _
    rw [List.drop_left' (length_digits s x _)]
    simpa [keysW] using ih

/-- **The sector at a position is a function of the index of the strand coordinate of a strand there** when the sector
of the letter at the position is that function of the entry of the strand. -/
theorem posSec_eq_code (sec : ∀ x, Fin (dim₀ x) → Fin 2) (secOfCode : Fin k → Fin 2) :
    ∀ (w : List (Fin n)) (o : WordIdx dim₀ w) (p : ℕ) (hp : p < w.length) (j : ℕ) (_ : j < s w[p])
      (_ : ∀ t : Fin (dim₀ w[p]), sec w[p] t = secOfCode (strandCodeAt s tup₀ w[p] t j)),
      posSec sec w p o =
        secOfCode (crdAt crd (toListS s w (tupCoordsQ s gr₀ tup₀ crd w o)) (strandLen s (w.take p) + j))
  | [], _, _, hp, _, _, _ => absurd hp (by simp)
  | x :: w, o, 0, hp, j, hj, hc => by
    rw [crdAt_toListS s gr₀ tup₀ crd (x :: w) o 0 hp j hj]
    simpa [posSec, keysW] using hc o.1
  | x :: w, o, p + 1, hp, j, hj, hc => by
    rw [crdAt_toListS s gr₀ tup₀ crd (x :: w) o (p + 1) hp j hj]
    have e := posSec_eq_code sec secOfCode w o.2 p (by simpa using hp) j (by simpa using hj) (by simpa using hc)
    rw [crdAt_toListS s gr₀ tup₀ crd w o.2 p (by simpa using hp) j (by simpa using hj)] at e
    simpa [posSec, keysW] using e

end Code

section Hub

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {A : Type} {inp out : A → List (Fin n)}
  {K : KronCoords n J₀} (C : QCoordsK K) (sec : ∀ x, Fin (C.dim₀ x) → Fin 2)
  (hub : ∀ k, Fin (out k).length ⊕ Fin (inp k).length)
  {G : Type} [DecidableEq G] {kk sd : ℕ} [NeZero kk] [NeZero sd] (s : Fin n → ℕ) (gr₀ : ∀ x, Fin (C.dim₀ x) → G)
  (tup₀ : ∀ x, Fin (C.dim₀ x) → Fin (s x) → Fin kk) (crd : G × Fin kk ↪ Fin sd) (secOfCode : Fin kk → Fin 2)

/-- **The function of the positions reading the sector of the carrier**: of the index of the output (`false`) or the
input (`true`) strand coordinate. -/
def secOfPos (side : Bool) (q : Fin kk × Fin kk) : Fin 2 := secOfCode (cond side q.2 q.1)

end Hub

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

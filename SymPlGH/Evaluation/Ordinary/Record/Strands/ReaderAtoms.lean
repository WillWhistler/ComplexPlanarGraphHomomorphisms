module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderFrames

/-!
# The kernels of parallel letters

See Lemma 17.27. A program of one letter on each of the first `m` strands has as kernel the product of
the entries of the letters on the strands (`kern_parMats`); a reader program is of this form.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Strand

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)

/-- The matrix moves on `m + 1` positions. -/
theorem range_succ_mats (m : ℕ) (A : ℕ → Matrix (Fin d) (Fin d) K) :
    (List.range (m + 1)).map (fun j => Move.mat j (A j)) =
      [Move.mat 0 (A 0)] ++ ((List.range m).map fun j => Move.mat j (A (j + 1))).map (shiftMove 1) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.map_map]
  simp only [List.singleton_append, List.cons.injEq, true_and]
  apply List.map_congr_left
  intro j _
  simp [shiftMove, Nat.add_comm]

/-- **The kernel of parallel letters** on the first `m` strands is the product of their entries. -/
theorem kern_parMats : ∀ (m : ℕ) (A : ℕ → Matrix (Fin d) (Fin d) K) (y x : List (Fin d)),
    y.length = m → x.length = m →
      kern par ((List.range m).map fun j => Move.mat j (A j)) y x = ∏ t : Fin m, A t (at' y t) (at' x t)
  | 0, A, y, x, hy, hx => by
    obtain rfl := List.length_eq_zero_iff.mp hy
    obtain rfl := List.length_eq_zero_iff.mp hx
    simp [kern, run, delta]
  | m + 1, A, y₀ :: ys, x₀ :: xs, hy, hx => by
    have hys : ys.length = m := by simpa using hy
    have hxs : xs.length = m := by simpa using hx
    rw [range_succ_mats]
    have ht : kern par ([Move.mat 0 (A 0)] ++
        ((List.range m).map fun j => Move.mat j (A (j + 1))).map (shiftMove 1)) ([y₀] ++ ys) ([x₀] ++ xs) =
        kern par [Move.mat 0 (A 0)] [y₀] [x₀] * kern par ((List.range m).map fun j => Move.mat j (A (j + 1))) ys xs :=
      kern_tensor par [Move.mat 0 (A 0)] ((List.range m).map fun j => Move.mat j (A (j + 1)))
        [x₀] xs [y₀] ys (by simp [InRange, MoveInRange]) (by simp [widthOut, widthAfter])
    rw [show y₀ :: ys = [y₀] ++ ys from rfl, show x₀ :: xs = [x₀] ++ xs from rfl, ht,
      kern_parMats m (fun j => A (j + 1)) ys xs hys hxs, kern_mat, Fin.prod_univ_succ]
    simp

end Strand

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)

/-- The block of an atom on a word equal to `[x]`, read on the one-letter word. -/
def oneWordBlock (x : Fin n) : ∀ {wi wo : List (Fin n)}, wi = [x] → wo = [x] →
    (∀ b c, Matrix (Φ.Idx (ofList σ wo) b c) (Φ.Idx (ofList σ wi) b c) ℂ) →
      ∀ b c, Matrix (Φ.Idx (ofList σ [x]) b c) (Φ.Idx (ofList σ [x]) b c) ℂ
  | _, _, rfl, rfl, Ψk => Ψk

/-- **The block of a one-letter atom read on its letter**: through `oneIso` on both sides. -/
def letterBlock (x : Fin n) {wi wo : List (Fin n)} (hwi : wi = [x]) (hwo : wo = [x])
    (Ψk : ∀ b c, Matrix (Φ.Idx (ofList σ wo) b c) (Φ.Idx (ofList σ wi) b c) ℂ) (l l' : J₀) :
    Matrix (Φ.Idx (.letter (σ x)) l l') (Φ.Idx (.letter (σ x)) l l') ℂ :=
  (oneIso Φ σ x l l')ᴴ * oneWordBlock Φ σ x hwi hwo Ψk l l' * oneIso Φ σ x l l'

variable {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd) (s : Fin n → ℕ)
  (gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G)
  (B : ∀ x (l l' : J₀), Matrix (Fin (s x) → Fin k) (Φ.Idx (.letter (σ x)) l l') ℂ)

/-- The strand list of a one-letter index is its digit list. -/
theorem toListS_one (x : Fin n) (j : WordIdx (strandDim (d := sd) s) [x]) :
    toListS s [x] j = digits s x j.1 := by
  simp [toListS]

/-- The entries of the digit list of an index. -/
theorem at'_digits (x : Fin n) (c : Fin (strandDim (d := sd) s x)) (t : Fin (s x)) :
    at' (digits s x c) t = finFunctionFinEquiv.symm c t := by
  simp [at', digits]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

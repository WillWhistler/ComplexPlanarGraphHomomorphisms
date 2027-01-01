module

public import SymPlGH.Even.Direct.HostPassage

/-!
# The source cube of a word of letters along its source path

Lemma 14.7. A packet with source path `a → b`
satisfies the cube `(Q) s_a → s_b`; the word `X X'` of packets with paths `a → b` and `b → e` has the
cube `s_a → s_e`, and the genuine dual of a packet with path `a → b`, with the mate passages, has the
cube `s_b → s_a`. So a word whose letters chain from the source `src` to the source `1` has the cube
`s_src → s_1`, and a word based at one has the cube `s_1 → s_1` that the product law of the host
passage needs.

* `LetterCube`: the cube of one letter, in the blocks of the table.
* `wmul_cons`: the product of two word passages splits off the first letter.
* `WordCube.cons`: composition of cubes along a word (Lemma 14.7).
* `LetterCube.dual`: the cube of the dual letter with the mate blocks, for crossings with the
  symmetry `s(f, c; y, x) = s(x, y; c, f)` of the four-cycle (Theorem 14.1).
* `wordCube_nil`, `sum_swap_pairs`, `crossingEntry_symm`: the empty word, a reordering of sums, and
  the symmetry of the four-cycle coefficient.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition
open scoped BigOperators

variable {K : Type} [CommRing K] {dim : ℕ → ℕ} {q : ℕ}

variable (dim q) in
/-- **The source cube of one letter** (Theorem 14.1) in the blocks of the table, from the crossing `σa`
to the crossing `σb`: `Σ_{f,c} σa(f, c; y, x) (h_{k f} j_{l c})_{i j} = Σ_{v,k'} σb(k, l; v, k') (j_{v y} h_{k' x})_{i j}`. -/
def LetterCube (hL hR : Blocks K) (a : Letter) (σa σb : ℕ → ℕ → ℕ → ℕ → K) : Prop :=
  ∀ y x k l : Fin q, ∀ i j, i < dim a.1 → j < dim a.1 →
    ∑ f : Fin q, ∑ c : Fin q, σa f.val c.val y.val x.val *
        ∑ m : Fin (dim a.1), hL a k.val f.val i m.val * hR a l.val c.val m.val j =
      ∑ v : Fin q, ∑ k' : Fin q, σb k.val l.val v.val k'.val *
        ∑ m : Fin (dim a.1), hR a v.val y.val i m.val * hL a k'.val x.val m.val j

/-- **The product of two word passages splits off the first letter** (Theorem 14.1). -/
theorem wmul_cons (h₁ h₂ : Blocks K) (a : Letter) (W : Word) (z f w c : ℕ) (i j : ℕ) (t s : List ℕ) :
    wmul dim (a :: W) (wordBlock q h₁ (a :: W) z f) (wordBlock q h₂ (a :: W) w c) (i :: t) (j :: s) =
      ∑ k : Fin q, ∑ l : Fin q, (∑ m : Fin (dim a.1), h₁ a k.val f i m.val * h₂ a l.val c m.val j) *
        wmul dim W (wordBlock q h₁ W z k.val) (wordBlock q h₂ W w l.val) t s := by
  unfold wmul
  simp only [sumOver, wordBlock, Finset.sum_mul_sum, sumOver_finsetSum]
  simp only [Finset.sum_mul (ι := Fin (dim a.1))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
  rw [← sumOver_mul_left]
  exact sumOver_congr dim W fun r _ => by ring

/-- Exchanging two pairs of summations: `Σ_a Σ_b Σ_c Σ_d = Σ_c Σ_d Σ_a Σ_b`. -/
theorem sum_swap_pairs {M : Type} [AddCommMonoid M] {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (G : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, G a b c d = ∑ c, ∑ d, ∑ a, ∑ b, G a b c d := by
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- The cube of the empty word, from any crossing to itself. -/
theorem wordCube_nil (hL hR : Blocks K) (σ : ℕ → ℕ → ℕ → ℕ → K) : WordCube dim q hL hR [] σ σ := by
  intro y x z w t s vt vs
  cases vt
  cases vs
  simp [wmul, sumOver, wordBlock, Fin.val_inj, Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and]

/-- **Cubes compose along a word** (Lemma 14.7): a letter with the cube `σa → σb` followed by a word with
the cube `σb → σe` is a word with the cube `σa → σe`. -/
theorem WordCube.cons {hL hR : Blocks K} {a : Letter} {W : Word} {σa σb σe : ℕ → ℕ → ℕ → ℕ → K}
    (ha : LetterCube dim q hL hR a σa σb) (hW : WordCube dim q hL hR W σb σe) :
    WordCube dim q hL hR (a :: W) σa σe := by
  intro y x z w t s vt vs
  rcases vt with _ | ⟨hi, vt'⟩
  rcases vs with _ | ⟨hj, vs'⟩
  rename_i i t' j s'
  simp only [wmul_cons]
  calc
    _ = ∑ k : Fin q, ∑ l : Fin q, (∑ f : Fin q, ∑ c : Fin q, σa f.val c.val y.val x.val *
          ∑ m : Fin (dim a.1), hL a k.val f.val i m.val * hR a l.val c.val m.val j) *
          wmul dim W (wordBlock q hL W z.val k.val) (wordBlock q hR W w.val l.val) t' s' := by
      simp only [Finset.mul_sum (ι := Fin q), Finset.sum_mul (ι := Fin q)]
      rw [sum_swap_pairs]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun f _ =>
        Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ k : Fin q, ∑ l : Fin q, (∑ v : Fin q, ∑ k' : Fin q, σb k.val l.val v.val k'.val *
          ∑ m : Fin (dim a.1), hR a v.val y.val i m.val * hL a k'.val x.val m.val j) *
          wmul dim W (wordBlock q hL W z.val k.val) (wordBlock q hR W w.val l.val) t' s' := by
      simp only [ha y x _ _ i j hi hj]
    _ = ∑ v : Fin q, ∑ k' : Fin q, (∑ m : Fin (dim a.1), hR a v.val y.val i m.val * hL a k'.val x.val m.val j) *
          ∑ k : Fin q, ∑ l : Fin q, σb k.val l.val v.val k'.val *
            wmul dim W (wordBlock q hL W z.val k.val) (wordBlock q hR W w.val l.val) t' s' := by
      simp only [Finset.mul_sum (ι := Fin q), Finset.sum_mul (ι := Fin q)]
      rw [sum_swap_pairs]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ v : Fin q, ∑ k' : Fin q, (∑ m : Fin (dim a.1), hR a v.val y.val i m.val * hL a k'.val x.val m.val j) *
          ∑ v'' : Fin q, ∑ k'' : Fin q, σe z.val w.val v''.val k''.val *
            wmul dim W (wordBlock q hR W v''.val v.val) (wordBlock q hL W k''.val k'.val) t' s' := by
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k' _ => ?_
      rw [hW v k' z w t' s' vt' vs']
    _ = _ := by
      simp only [Finset.mul_sum (ι := Fin q), Finset.sum_mul (ι := Fin q)]
      rw [sum_swap_pairs]
      exact Finset.sum_congr rfl fun v'' _ => Finset.sum_congr rfl fun k'' _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun k' _ => by ring

/-- **The cube of the dual letter** (Theorem 14.1): if the blocks of the dual orientation are the mates
of those of the letter and both crossings have the symmetry `σ(f, c; y, x) = σ(x, y; c, f)` of the
four-cycle, the cube `σa → σb` of the letter gives the cube `σb → σa` of its dual. -/
theorem LetterCube.dual {hL hR : Blocks K} {n : ℕ} {σa σb : ℕ → ℕ → ℕ → ℕ → K}
    (h : LetterCube dim q hL hR (n, false) σa σb)
    (mateL : ∀ j i a b, hL (n, true) j i a b = hL (n, false) i j b a)
    (mateR : ∀ j i a b, hR (n, true) j i a b = hR (n, false) i j b a)
    (symmA : ∀ f c y x, σa f c y x = σa x y c f) (symmB : ∀ f c y x, σb f c y x = σb x y c f) :
    LetterCube dim q hL hR (n, true) σb σa := by
  intro y x k l i j hi hj
  simp only [mateL, mateR]
  have e := h l k x y j i hj hi
  calc
    _ = ∑ f : Fin q, ∑ c : Fin q, σb x.val y.val c.val f.val *
          ∑ m : Fin (dim n), hR (n, false) c.val l.val j m.val * hL (n, false) f.val k.val m.val i := by
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun c _ => ?_
      rw [symmB]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      exact Finset.sum_congr rfl fun m _ => by ring
    _ = ∑ f : Fin q, ∑ c : Fin q, σb x.val y.val f.val c.val *
          ∑ m : Fin (dim n), hR (n, false) f.val l.val j m.val * hL (n, false) c.val k.val m.val i := by
      rw [Finset.sum_comm]
    _ = ∑ f : Fin q, ∑ c : Fin q, σa f.val c.val l.val k.val *
          ∑ m : Fin (dim n), hL (n, false) x.val f.val j m.val * hR (n, false) y.val c.val m.val i := by
      exact (h l k x y j i hj hi).symm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k' _ => ?_
      rw [symmA k.val l.val v.val k'.val]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      exact Finset.sum_congr rfl fun m _ => by ring

/-- The four-cycle coefficient has the symmetry `s(f, c; y, x) = s(x, y; c, f)` (Theorem 14.1). -/
theorem crossingEntry_symm {K : Type} [Field K] [StarRing K] {q : ℕ} (H : Matrix (Fin q) (Fin q) K)
    (f c y x : ℕ) : crossingEntry H f c y x = crossingEntry H x y c f := by
  unfold crossingEntry
  ring

end SymPlGH.Record.Direct

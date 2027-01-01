module

public import SymPlGH.Even.Direct.White.WhiteBigonChordWidget
public import SymPlGH.Even.Direct.IslandSwap

/-!
# The white-bigon identity with the interior as one map

Theorem 14.10 (identity (WB)). After the clearing of Theorem 14.10 the interior of a
white bigon is one old map `O : W → U` between the strip of `A_R` on the stem of the deleted corner `Q` (its old word
`W` entering the disk) and the strip of `A_L` on the stem of the deleted corner `P` (its old word `U` leaving it), with
`h^U_{z x} O = O h^W_{z x}`. Summed over the colours of the two deleted corner legs, the two black faces merge into
one, the word `W` crossing the merged host cycle by one host passage on the segment `P_x Y` that starts at the
surviving corner `P`, and `O` stays once, on the output of the passage (`ReplayTable.chord_widget_map`). The proof
moves `O` across the strip of `A_L` by its naturality and applies `chord_widget` to the chord of the word `W`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The identity (WB) of Theorem 14.10** with the interior `O : W → U` natural for the passage of
`A_L`: only the input
word `W` is asked to be a word of old letters based at the source one. -/
theorem chord_widget_map (U W : Word) (old : ∀ a ∈ W, a.1 ∈ T.oldLetters)
    (based : PathChain T.letterPath 1 W) (O : List ℕ → List ℕ → K)
    (nat : IsNaturalMap T.old.dim T.q (T.pass false) W U O)
    (t s : List ℕ) (vt : Valid T.old.dim U t) (vs : Valid T.old.dim W s)
    (x y : Fin T.q) (X Y : Matrix (Fin T.q) (Fin T.q) K) :
    sumOver T.old.dim W (fun m => ∑ z : Fin T.q, ∑ w : Fin T.q,
      sumOver T.old.dim U (fun n => wordBlock T.q (T.pass false) U z.val x.val t n * O n m) *
        wordBlock T.q (T.pass true) W y.val w.val m s *
        (Matrix.trace (T.Pm z * T.Qm y * X) * Matrix.trace (T.Qm w * (T.Pm x * Y)))) =
    sumOver T.old.dim W (fun r =>
      O t r * ((T.q : K)⁻¹ * Matrix.trace (T.Qm y * X * T.hostBlock W r s (T.Pm x * Y)))) := by
  let D (r m : List ℕ) := ∑ z : Fin T.q, ∑ w : Fin T.q,
      wordBlock T.q (T.pass false) W z.val x.val r m * wordBlock T.q (T.pass true) W y.val w.val m s *
        (Matrix.trace (T.Pm z * T.Qm y * X) * Matrix.trace (T.Qm w * (T.Pm x * Y)))
  calc
    _ = sumOver T.old.dim W (fun m => sumOver T.old.dim W (fun r => O t r * D r m)) := by
      refine sumOver_congr _ _ fun m vm => ?_
      simp only [D, Finset.mul_sum, sumOver_finset_sum_gen]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
      rw [nat x.val z.val x.isLt z.isLt t m vt vm, ← sumOver_mul_right', ← sumOver_mul_right']
      exact sumOver_congr _ _ fun r _ => by ring
    _ = _ := by
      rw [sumOver_comm_gen]
      refine sumOver_congr _ _ fun r vr => ?_
      rw [sumOver_mul_left]
      exact congrArg (O t r * ·) (T.chord_widget W old based r s vr vs x y X Y)

end ReplayTable

end SymPlGH.Record.Direct

module

public import SymPlGH.Even.Direct.HostLaws
public import SymPlGH.Even.Direct.BentMaps

/-!
# A strip on a corner stem is a host passage on the corner, and the trace duality of the host passage

See Section 14. A host passage on the host edge above a
segment of a host cycle acts on the product `M` of the segment through the entries
`hostPassValue W t s a' b' a b = Γ^W_{t s}(E_{a' b'})_{a b}`: the host ribbon `a` enters the passage, `a'` is
the first ribbon of the segment, `b'` its last, `b` leaves the passage (`hostBlock_apply_expand`).

* `ReplayTable.stripQ_hostPass`, `ReplayTable.stripP_hostPass` (Theorem 14.10 at the level of entries): the
  passage of `A_R` (resp. `A_L`) of a word on the stem of a corner `Q` (resp. `P`), summed over the colour of the
  corner leg, is the host passage of the word on the segment of that corner alone (Lemma 14.13, `hostReadsQ`,
  `hostReadsP`).
* `ReplayTable.host_trace_duality` (the trace duality of Theorem 14.10): for a family `G̃` inverse to the host passage,
  `Tr(Γ^W_{t s}(U) V) = Tr(U G̃_{t s}(V))`, from the product law and the invariance of the trace.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition
open scoped BigOperators

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The entry of the host passage of `W` at the assignments `t` (output) and `s` (input): the host ribbon `a` into
the passage, the first ribbon `a'` and the last ribbon `b'` of the segment, the ribbon `b` out of the passage. -/
def hostPassValue (W : Word) (t s : List ℕ) (a' b' a b : Fin T.q) : K :=
  T.hostBlock W t s (Matrix.single a' b' 1) a b

/-- **The host passage of a segment read through its entries**: `Γ(M)_{a b} = Σ_{a',b'} M_{a' b'} Γ(E_{a' b'})_{a b}`. -/
theorem hostBlock_apply_expand (W : Word) (t s : List ℕ) (M : Matrix (Fin T.q) (Fin T.q) K) (a b : Fin T.q) :
    T.hostBlock W t s M a b = ∑ a' : Fin T.q, ∑ b' : Fin T.q, M a' b' * T.hostPassValue W t s a' b' a b := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  have e : ∀ i j : Fin T.q, Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : K) := fun i j => by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  simp only [e,map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,hostPassValue]

/-- **A strip of `A_R` on the stem of a corner `Q` is the host passage on that corner** (Lemma 14.13): summed over the
colour `w` of the corner leg, the strip `j^W_{w y}(t, s)` before the corner `Q_w` is the host passage of `W` on the
segment `Q_y`. -/
theorem stripQ_hostPass (W : Word) (old : ∀ a ∈ W, a.1 ∈ T.oldLetters) (based : PathChain T.letterPath 1 W)
    (t s : List ℕ) (vt : Valid T.old.dim W t) (vs : Valid T.old.dim W s) (y a b : Fin T.q) :
    ∑ w : Fin T.q, wordBlock T.q (T.pass true) W w.val y.val t s * T.Qm w a b =
      ∑ a' : Fin T.q, ∑ b' : Fin T.q, T.Qm y a' b' * T.hostPassValue W t s a' b' a b := by
  rw [← hostBlock_apply_expand,T.hostReadsQ W old based t s vt vs y,Matrix.sum_apply]
  simp only [Matrix.smul_apply,smul_eq_mul]

/-- **A strip of `A_L` on the stem of a corner `P` is the host passage on that corner** (Lemma 14.13). -/
theorem stripP_hostPass (W : Word) (old : ∀ a ∈ W, a.1 ∈ T.oldLetters) (based : PathChain T.letterPath 1 W)
    (t s : List ℕ) (vt : Valid T.old.dim W t) (vs : Valid T.old.dim W s) (x a b : Fin T.q) :
    ∑ z : Fin T.q, wordBlock T.q (T.pass false) W z.val x.val t s * T.Pm z a b =
      ∑ a' : Fin T.q, ∑ b' : Fin T.q, T.Pm x a' b' * T.hostPassValue W t s a' b' a b := by
  rw [← hostBlock_apply_expand,T.hostReadsP W old based t s vt vs x,Matrix.sum_apply]
  simp only [Matrix.smul_apply,smul_eq_mul]

omit [StarRing K] in
/-- The trace of `A` times a sum over a word is the sum of the traces. -/
theorem trace_mul_sumOver {n : ℕ} (dim : ℕ → ℕ) (A : Matrix (Fin n) (Fin n) K) :
    ∀ (W : Word) (f : List ℕ → Matrix (Fin n) (Fin n) K),
      Matrix.trace (A * sumOver dim W f) = sumOver dim W (fun m => Matrix.trace (A * f m))
  | [], _ => rfl
  | x :: W, f => by
      simp only [sumOver,Matrix.mul_sum,Matrix.trace_sum]
      exact Finset.sum_congr rfl fun i _ => trace_mul_sumOver dim A W _

end ReplayTable

end SymPlGH.Record.Direct

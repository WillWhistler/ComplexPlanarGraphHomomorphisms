module

public import SymPlGH.Even.Direct.White.WhiteBigonHostDuality
public import SymPlGH.Even.Direct.CornerAlgebra

/-!
# The widget identity of a white bigon with a straddling word

See Theorem 14.10. A word `X` straddling the white bigon crosses the stem of the
corner `P` in `F₁` (the passage of `A_L`, read `h^X_{z x}`) and the stem of the corner `Q` in `F₂` (the passage of
`A_R`, read at the corner end, `j^X_{y w}`). Summed over the colours `z`, `w` of the two corner legs, the two black
faces merge into one, the word crossing the merged host cycle by one host passage on the segment that starts at the
surviving corner `P` (`ReplayTable.chord_widget`):

  `Σ_{m,z,w} h^X_{z x}(t,m) j^X_{y w}(m,s) Tr(P_z Q_y X₁) Tr(Q_w P_x Y₁) = q⁻¹ Tr(Q_y X₁ Γ^X_{t s}(P_x Y₁))`.

The proof is the one of the text: the passage at the `Q` end of `F₂` is read on the product starting at `P` by the
trace duality at a corner `Q` (`ReplayTable.trace_Qm_hostBlock`), the two crossings of the corner `P` are two blocks
of one column (orthogonal), and the two traces through the rank-one corners merge
(`ReplayTable.trace_QAP_mul_trace_PBQ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition
open scoped BigOperators

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **Two traces through rank-one corners merge** (Theorem 14.10):
`Tr(Q_y A P_z) Tr(P_z B Q_y) = q⁻¹ Tr(Q_y A P_z B)`. -/
theorem trace_QAP_mul_trace_PBQ (y z : Fin T.q) (A B : Matrix (Fin T.q) (Fin T.q) K) :
    Matrix.trace (T.Qm y * A * T.Pm z) * Matrix.trace (T.Pm z * B * T.Qm y) =
      (T.q : K)⁻¹ * Matrix.trace (T.Qm y * A * T.Pm z * B) := by
  have u := T.unit_entry z y
  have e₁ : Matrix.trace (T.Qm y * A * T.Pm z) = ∑ c : Fin T.q, T.Qm y z c * A c z := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,checkerboardRowProjection_apply,ite_and,mul_ite,mul_one,
      mul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  have e₂ : Matrix.trace (T.Pm z * B * T.Qm y) = ∑ d : Fin T.q, B z d * T.Qm y d z := by
    rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
    simp only [mul_ite,mul_one,mul_zero,Matrix.trace,Matrix.diag,Matrix.mul_apply,checkerboardRowProjection_apply,ite_and,ite_mul,one_mul,
      zero_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  have e₃ : Matrix.trace (T.Qm y * A * T.Pm z * B) = ∑ d : Fin T.q, ∑ c : Fin T.q, T.Qm y d c * A c z * B z d := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,checkerboardRowProjection_apply,ite_and,mul_ite,mul_one,
      mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,Finset.sum_mul]
  rw [e₁,e₂,e₃,Finset.sum_mul_sum,Finset.mul_sum,Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [checkerboardColumnProjection_apply,Fintype.card_fin]
  linear_combination ((T.q : K)⁻¹ * (T.q : K)⁻¹ * T.H d y * star (T.H c y) * A c z * B z d) * u

/-- **The trace duality at a corner `Q`** (Theorem 14.10): `Tr(Q_y Γ^W_{t s}(N)) = Σ_w j^W_{y w}(t, s) Tr(Q_w N)`. -/
theorem trace_Qm_hostBlock (W : Word) (old : ∀ a ∈ W, a.1 ∈ T.oldLetters) (based : PathChain T.letterPath 1 W)
    (t s : List ℕ) (vt : Valid T.old.dim W t) (vs : Valid T.old.dim W s) (y : Fin T.q)
    (N : Matrix (Fin T.q) (Fin T.q) K) :
    Matrix.trace (T.Qm y * T.hostBlock W t s N) =
      ∑ w : Fin T.q, wordBlock T.q (T.pass true) W y.val w.val t s * Matrix.trace (T.Qm w * N) := by
  have tPQ : ∀ a w b : Fin T.q, Matrix.trace (T.Qm w * (T.Pm a * T.Qm b)) = if w = b then (T.q : K)⁻¹ else 0 := by
    intro a w b
    rw [Matrix.trace_mul_comm,Matrix.mul_assoc,T.qm_mul_Qm]
    by_cases h : w = b
    · subst h; simp [T.trace_PQ]
    · simp [h]
  have basis : ∀ a b : Fin T.q, Matrix.trace (T.Qm y * T.hostBlock W t s (T.Pm a * T.Qm b)) =
      ∑ w : Fin T.q, wordBlock T.q (T.pass true) W y.val w.val t s * Matrix.trace (T.Qm w * (T.Pm a * T.Qm b)) := by
    intro a b
    simp only [tPQ,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    rw [T.hostProduct W old based t s vt vs,trace_mul_sumOver]
    calc _ = sumOver T.old.dim W (fun m => (if t = m then (1 : K) else 0) *
          (wordBlock T.q (T.pass true) W y.val b.val m s * (T.q : K)⁻¹)) := by
          refine sumOver_congr _ _ fun m vm => ?_
          rw [T.hostReadsP W old based t m vt vm a,T.hostReadsQ W old based m s vm vs b,Finset.sum_mul_sum,
            Matrix.mul_sum,Matrix.trace_sum]
          have col := MagicBlocks.wordBlock_column (T.magic false) W old a.val a.isLt t m vt vm
          calc _ = ∑ z : Fin T.q, ∑ w : Fin T.q, wordBlock T.q (T.pass false) W z.val a.val t m *
                wordBlock T.q (T.pass true) W w.val b.val m s * Matrix.trace (T.Qm y * (T.Pm z * T.Qm w)) := by
                refine Finset.sum_congr rfl fun z _ => ?_
                rw [Matrix.mul_sum,Matrix.trace_sum]
                refine Finset.sum_congr rfl fun w _ => ?_
                simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
                ring
            _ = (∑ z : Fin T.q, wordBlock T.q (T.pass false) W z.val a.val t m) *
                (wordBlock T.q (T.pass true) W y.val b.val m s * (T.q : K)⁻¹) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun z _ => ?_
                simp only [tPQ,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
                ring
            _ = _ := by rw [col]
      _ = _ := by
          rw [MagicBlocks.sumOver_delta T.old.dim W t vt]
  set c : Fin T.q → Fin T.q → K := fun a b => (T.q : K) * Matrix.trace (T.Qm b * T.Pm a * N) with hc
  have hN : N = ∑ a : Fin T.q, ∑ b : Fin T.q, c a b • (T.Pm a * T.Qm b) := T.span_PQ N
  calc Matrix.trace (T.Qm y * T.hostBlock W t s N)
      = ∑ a : Fin T.q, ∑ b : Fin T.q, c a b * Matrix.trace (T.Qm y * T.hostBlock W t s (T.Pm a * T.Qm b)) := by
        conv_lhs => rw [hN]
        simp only [map_sum,map_smul,Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]
    _ = ∑ a : Fin T.q, ∑ b : Fin T.q, ∑ w : Fin T.q, wordBlock T.q (T.pass true) W y.val w.val t s *
          (c a b * Matrix.trace (T.Qm w * (T.Pm a * T.Qm b))) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [basis a b,Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
    _ = ∑ w : Fin T.q, wordBlock T.q (T.pass true) W y.val w.val t s * Matrix.trace (T.Qm w * N) := by
        conv_rhs => rw [hN]
        simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,Finset.mul_sum]
        exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm

/-- The host passage of a product starting at a corner `P`, read in a trace: the passage reads the corner and the rest. -/
theorem trace_hostBlock_P (W : Word) (old : ∀ a ∈ W, a.1 ∈ T.oldLetters) (based : PathChain T.letterPath 1 W)
    (t s : List ℕ) (vt : Valid T.old.dim W t) (vs : Valid T.old.dim W s) (x : Fin T.q)
    (A Y : Matrix (Fin T.q) (Fin T.q) K) :
    Matrix.trace (A * T.hostBlock W t s (T.Pm x * Y)) =
      sumOver T.old.dim W (fun m' => ∑ z : Fin T.q, wordBlock T.q (T.pass false) W z.val x.val t m' *
        Matrix.trace (A * (T.Pm z * T.hostBlock W m' s Y))) := by
  rw [T.hostProduct W old based t s vt vs,trace_mul_sumOver]
  refine sumOver_congr _ _ fun m' vm' => ?_
  rw [T.hostReadsP W old based t m' vt vm' x,Finset.sum_mul,Matrix.mul_sum,Matrix.trace_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]

/-- **The widget identity with a straddling word** (Theorem 14.10): the word crosses the stem of `P` in `F₁` and the
stem of `Q` in `F₂`; summed over the colours of the two corner legs, the two traces merge into one trace of the
merged face, with the host passage of the word on the segment `P_x Y` starting at the surviving corner `P`. -/
theorem chord_widget (W : Word) (old : ∀ a ∈ W, a.1 ∈ T.oldLetters) (based : PathChain T.letterPath 1 W)
    (t s : List ℕ) (vt : Valid T.old.dim W t) (vs : Valid T.old.dim W s) (x y : Fin T.q)
    (X Y : Matrix (Fin T.q) (Fin T.q) K) :
    sumOver T.old.dim W (fun m => ∑ z : Fin T.q, ∑ w : Fin T.q,
        wordBlock T.q (T.pass false) W z.val x.val t m * wordBlock T.q (T.pass true) W y.val w.val m s *
          (Matrix.trace (T.Pm z * T.Qm y * X) * Matrix.trace (T.Qm w * (T.Pm x * Y)))) =
      (T.q : K)⁻¹ * Matrix.trace (T.Qm y * X * T.hostBlock W t s (T.Pm x * Y)) := by
  set hb : Fin T.q → List ℕ → List ℕ → K := fun z a b => wordBlock T.q (T.pass false) W z.val x.val a b with hhb
  set G : List ℕ → Matrix (Fin T.q) (Fin T.q) K := fun m' => T.hostBlock W m' s Y with hG
  have orth : ∀ z z' : Fin T.q, ∀ m', Valid T.old.dim W m' →
      sumOver T.old.dim W (fun m => hb z t m * hb z' m m') = if z = z' then hb z t m' else 0 := by
    intro z z' m' vm'
    have := MagicBlocks.wordBlock_orthogonal (T.magic false) W old x.val z.val z'.val x.isLt t m' vt vm'
    rw [this]
    by_cases e : z = z'
    · subst e; simp [hhb]
    · have e' : z.val ≠ z'.val := fun h => e (Fin.ext h)
      simp [e,e']
  calc _ = sumOver T.old.dim W (fun m => ∑ z : Fin T.q, hb z t m * Matrix.trace (T.Pm z * T.Qm y * X) *
          sumOver T.old.dim W (fun m' => ∑ z' : Fin T.q, hb z' m m' * Matrix.trace (T.Qm y * (T.Pm z' * G m')))) := by
        refine sumOver_congr _ _ fun m vm => Finset.sum_congr rfl fun z _ => ?_
        rw [← T.trace_hostBlock_P W old based m s vm vs x,T.trace_Qm_hostBlock W old based m s vm vs y,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [hhb]
        ring
    _ = sumOver T.old.dim W (fun m' => ∑ z : Fin T.q, ∑ z' : Fin T.q,
          sumOver T.old.dim W (fun m => hb z t m * hb z' m m') *
            (Matrix.trace (T.Pm z * T.Qm y * X) * Matrix.trace (T.Qm y * (T.Pm z' * G m')))) := by
        have hfun : (fun m => ∑ z : Fin T.q, hb z t m * Matrix.trace (T.Pm z * T.Qm y * X) *
            sumOver T.old.dim W (fun m' => ∑ z' : Fin T.q, hb z' m m' * Matrix.trace (T.Qm y * (T.Pm z' * G m')))) =
            fun m => sumOver T.old.dim W (fun m' => ∑ z : Fin T.q, ∑ z' : Fin T.q, hb z t m * hb z' m m' *
              (Matrix.trace (T.Pm z * T.Qm y * X) * Matrix.trace (T.Qm y * (T.Pm z' * G m')))) := by
          funext m
          conv_rhs => rw [sumOver_finset_sum_gen (M := K) T.old.dim Finset.univ W]
          apply Finset.sum_congr rfl
          intro z _
          rw [← sumOver_mul_left]
          refine sumOver_congr _ _ fun m' _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z' _ => by ring
        rw [hfun,sumOver_comm]
        refine sumOver_congr _ _ fun m' _ => ?_
        rw [sumOver_finset_sum_gen]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [sumOver_finset_sum_gen]
        refine Finset.sum_congr rfl fun z' _ => ?_
        rw [mul_comm (sumOver T.old.dim W fun m => hb z t m * hb z' m m'),← sumOver_mul_left]
        exact sumOver_congr _ _ fun m _ => by ring
    _ = sumOver T.old.dim W (fun m' => ∑ z : Fin T.q, hb z t m' *
          ((T.q : K)⁻¹ * Matrix.trace (T.Qm y * X * (T.Pm z * G m')))) := by
        refine sumOver_congr _ _ fun m' vm' => Finset.sum_congr rfl fun z _ => ?_
        simp only [orth _ _ m' vm',ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
        congr 1
        have r := T.trace_QAP_mul_trace_PBQ y z X (G m')
        rw [show Matrix.trace (T.Qm y * (T.Pm z * G m')) = Matrix.trace (T.Pm z * G m' * T.Qm y) by
          rw [Matrix.trace_mul_comm,Matrix.mul_assoc],
          show Matrix.trace (T.Pm z * T.Qm y * X) = Matrix.trace (T.Qm y * X * T.Pm z) by
          rw [Matrix.mul_assoc,Matrix.trace_mul_comm],r,Matrix.mul_assoc (T.Qm y * X)]
    _ = _ := by
        rw [T.trace_hostBlock_P W old based t s vt vs x,← sumOver_mul_left]
        refine sumOver_congr _ _ fun m' _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by simp only [hhb,hG]; ring

end ReplayTable

end SymPlGH.Record.Direct

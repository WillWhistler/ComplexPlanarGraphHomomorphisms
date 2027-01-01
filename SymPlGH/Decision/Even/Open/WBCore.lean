module

public import SymPlGH.Decision.Even.Open.KitLaws
public import SymPlGH.Decision.Even.Open.BlackFace
public import SymPlGH.Even.Direct.HostChain
public import SymPlGH.Even.Direct.White.WhiteBigonHostDuality
public import SymPlGH.Even.Direct.Leaf.LeafLaw
public import SymPlGH.Even.Direct.IslandSwap

/-!
# The identity of the white bigon on the host

Theorem 14.10, equation (WB): for an old map `O : W → U` natural for the passage of `A_L`, the
two deleted corners `P_z` (in the host of `F₂`, read after the passage `h^U_{z x}`) and `Q_w` (in the host of `F₁`, read
after `j^W_{y w}`), summed over their colours, merge the two host traces into one, with the scalar `q⁻¹` and the host
passage of `W` on the segment `P_x Y` that starts at the surviving corner `P`:

  `Σ_{z,w} h^U_{z x} O j^W_{y w} Tr(P_z Q_y X) Tr(Q_w P_x Y) = q⁻¹ O Tr_C(Q_y X Γ_W(P_x Y))`.

The identity is that of `ReplayTable.chord_widget` (Even/Direct/WhiteBigonChordWidget) and of `chord_widget_map`,
`bare_pair`, here read on the data of a kit: the host passage of a word is
`hostPassage` of the two strands, natural for the host product by the source cube of the word (`KitLaws.cube`), which
reads the corners by the magic laws. No path labels enter: the cube is given for every word of the listed letters.

* `trace_QAP_mul_trace_PBQ`: `Tr(Q_y A P_z) Tr(P_z B Q_y) = q⁻¹ Tr(Q_y A P_z B)`;
* `span_PQ`: the products `P_x Q_y` span the host algebra;
* `trace_Qc_hostPassage`: the trace duality at a corner `Q`;
* `trace_hostPassage_Pc`: the host passage of a product starting at a corner `P`, read in a trace;
* `chord_widget`, `chord_widget_map`: the identity (WB), without and with the old map;
* `bare_pair`: two crossings of one bare COPY by the same word (Theorem 14.10, (B)).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition
open scoped BigOperators

section Corners

variable {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHadamard) (hn : (n : ℂ) ≠ 0)
include hH

/-- **Two traces through rank-one corners merge** (Theorem 14.10):
`Tr(Q_y A P_z) Tr(P_z B Q_y) = q⁻¹ Tr(Q_y A P_z B)`. -/
theorem trace_QAP_mul_trace_PBQ (y z : Fin n) (A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (Qc H y * A * Pc z) * Matrix.trace (Pc z * B * Qc H y) =
      (n : ℂ)⁻¹ * Matrix.trace (Qc H y * A * Pc z * B) := by
  have u := had_unit hH z y
  have e₁ : Matrix.trace (Qc H y * A * Pc z) = ∑ c : Fin n, Qc H y z c * A c z := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Pc, checkerboardRowProjection_apply, ite_and, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have e₂ : Matrix.trace (Pc z * B * Qc H y) = ∑ d : Fin n, B z d * Qc H y d z := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [mul_ite, mul_one, mul_zero, Matrix.trace, Matrix.diag, Matrix.mul_apply, Pc,
      checkerboardRowProjection_apply, ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have e₃ : Matrix.trace (Qc H y * A * Pc z * B) = ∑ d : Fin n, ∑ c : Fin n, Qc H y d c * A c z * B z d := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Pc, checkerboardRowProjection_apply, ite_and, mul_ite,
      mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_mul]
  rw [e₁, e₂, e₃, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Qc, checkerboardColumnProjection_apply, Fintype.card_fin]
  linear_combination ((n : ℂ)⁻¹ * (n : ℂ)⁻¹ * H d y * star (H c y) * A c z * B z d) * u

/-- The entries of `P_x Q_y` are `n⁻¹ H_xy H̄_by` in row `x` and `0` elsewhere. -/
theorem PQ_apply (x y a b : Fin n) :
    (Pc x * Qc H y) a b = if a = x then (n : ℂ)⁻¹ * (H x y * star (H b y)) else 0 := by
  simp only [Matrix.mul_apply, Pc, Qc, checkerboardRowProjection_apply, checkerboardColumnProjection_apply,
    Fintype.card_fin]
  by_cases h : a = x
  · subst h
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hc; simp [hc]
    · simp
  · simp [h]

/-- The trace of `Q_y P_x M` is the sum over `c` of `n⁻¹ H_cy H̄_xy M_xc`. -/
theorem trace_QPM (x y : Fin n) (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (Qc H y * Pc x * M) = ∑ c : Fin n, (n : ℂ)⁻¹ * (H c y * star (H x y)) * M x c := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x]
    · simp [Pc, Qc, checkerboardRowProjection_apply, checkerboardColumnProjection_apply]
    · intro d _ hd; simp [Pc, checkerboardRowProjection_apply, hd]
    · simp
  · intro d _ hd
    rw [Finset.sum_eq_zero]
    · simp
    · intro e _; simp [Pc, checkerboardRowProjection_apply, hd]
  · simp

include hn in
/-- **The products `P_x Q_y` span the host algebra**: `M = Σ_{x,y} q Tr(Q_y P_x M) P_x Q_y`. -/
theorem span_PQ (M : Matrix (Fin n) (Fin n) ℂ) :
    M = ∑ x : Fin n, ∑ y : Fin n, ((n : ℂ) * Matrix.trace (Qc H y * Pc x * M)) • (Pc x * Qc H y) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, PQ_apply hH, trace_QPM hH, mul_ite, mul_zero]
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte]
    calc M a b = ∑ c : Fin n, M a c * ((n : ℂ)⁻¹ * if c = b then (n : ℂ) else 0) := by
          rw [Finset.sum_eq_single b]
          · simp [hn]
          · intro c _ hc; simp [hc]
          · simp
      _ = ∑ c : Fin n, M a c * ((n : ℂ)⁻¹ * ∑ y : Fin n, H c y * star (H b y)) := by
          simp only [had_row hH]
      _ = _ := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun c _ => ?_
          have u := had_unit hH a y
          field_simp
          linear_combination (-(M a c * H c y * star (H b y))) * u
  · intro x _ hx; simp [Ne.symm hx]
  · simp

end Corners

section Host

variable {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHadamard) (hn : (n : ℂ) ≠ 0) {dim : ℕ → ℕ}
  {letters : List ℕ} {hL hR : Blocks ℂ} (ML : MagicBlocks dim letters n hL) (MR : MagicBlocks dim letters n hR)
include hH hn ML MR

/-- **The trace duality at a corner `Q`** (Theorem 14.10): `Tr(Q_y Γ^W_{t s}(N)) = Σ_w j^W_{y w}(t, s) Tr(Q_w N)`. -/
theorem trace_Qc_hostPassage (W : Word) (old : MagicBlocks.OnWord letters W)
    (cube : WordCube dim n hL hR W (crossingEntry H) (crossingEntry H))
    (t s : List ℕ) (vt : Valid dim W t) (vs : Valid dim W s) (y : Fin n) (N : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (Qc H y * hostPassage dim H hL hR W t s N) =
      ∑ w : Fin n, wordBlock n hR W y.val w.val t s * Matrix.trace (Qc H w * N) := by
  have tPQ : ∀ a w b : Fin n, Matrix.trace (Qc H w * (Pc a * Qc H b)) = if w = b then (n : ℂ)⁻¹ else 0 := by
    intro a w b
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Qc_mul_Qc hH hn]
    by_cases h : w = b
    · subst h; simp [trace_Pc_Qc hH hn]
    · simp [h]
  have basis : ∀ a b : Fin n, Matrix.trace (Qc H y * hostPassage dim H hL hR W t s (Pc a * Qc H b)) =
      ∑ w : Fin n, wordBlock n hR W y.val w.val t s * Matrix.trace (Qc H w * (Pc a * Qc H b)) := by
    intro a b
    simp only [tPQ, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hostPassage_mul hH hn ML MR old cube t s vt vs, ReplayTable.trace_mul_sumOver]
    calc _ = sumOver dim W (fun m => (if t = m then (1 : ℂ) else 0) *
          (wordBlock n hR W y.val b.val m s * (n : ℂ)⁻¹)) := by
          refine sumOver_congr _ _ fun m vm => ?_
          rw [hostPassage_rowProjection hH hn MR old t m vm a,
            hostPassage_columnProjection hH hn ML old m s vm b, Finset.sum_mul_sum, Matrix.mul_sum,
            Matrix.trace_sum]
          have col := MagicBlocks.wordBlock_column ML W old a.val a.isLt t m vt vm
          calc _ = ∑ z : Fin n, ∑ w : Fin n, wordBlock n hL W z.val a.val t m *
                wordBlock n hR W w.val b.val m s * Matrix.trace (Qc H y * (Pc z * Qc H w)) := by
                refine Finset.sum_congr rfl fun z _ => ?_
                rw [Matrix.mul_sum, Matrix.trace_sum]
                refine Finset.sum_congr rfl fun w _ => ?_
                simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
                ring
            _ = (∑ z : Fin n, wordBlock n hL W z.val a.val t m) *
                (wordBlock n hR W y.val b.val m s * (n : ℂ)⁻¹) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun z _ => ?_
                simp only [tPQ, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
                ring
            _ = _ := by rw [col]
      _ = _ := by
          rw [MagicBlocks.sumOver_delta dim W t vt]
  set c : Fin n → Fin n → ℂ := fun a b => (n : ℂ) * Matrix.trace (Qc H b * Pc a * N) with hc
  have hN : N = ∑ a : Fin n, ∑ b : Fin n, c a b • (Pc a * Qc H b) := span_PQ hH hn N
  calc Matrix.trace (Qc H y * hostPassage dim H hL hR W t s N)
      = ∑ a : Fin n, ∑ b : Fin n, c a b * Matrix.trace (Qc H y * hostPassage dim H hL hR W t s (Pc a * Qc H b)) := by
        conv_lhs => rw [hN]
        simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
          smul_eq_mul]
    _ = ∑ a : Fin n, ∑ b : Fin n, ∑ w : Fin n, wordBlock n hR W y.val w.val t s *
          (c a b * Matrix.trace (Qc H w * (Pc a * Qc H b))) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [basis a b, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
    _ = ∑ w : Fin n, wordBlock n hR W y.val w.val t s * Matrix.trace (Qc H w * N) := by
        conv_rhs => rw [hN]
        simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
          Finset.mul_sum]
        exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm

/-- The host passage of a product starting at a corner `P`, read in a trace: the passage reads the corner and the
rest. -/
theorem trace_hostPassage_Pc (W : Word) (old : MagicBlocks.OnWord letters W)
    (cube : WordCube dim n hL hR W (crossingEntry H) (crossingEntry H))
    (t s : List ℕ) (vt : Valid dim W t) (vs : Valid dim W s) (x : Fin n) (A Y : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (A * hostPassage dim H hL hR W t s (Pc x * Y)) =
      sumOver dim W (fun m' => ∑ z : Fin n, wordBlock n hL W z.val x.val t m' *
        Matrix.trace (A * (Pc z * hostPassage dim H hL hR W m' s Y))) := by
  rw [hostPassage_mul hH hn ML MR old cube t s vt vs, ReplayTable.trace_mul_sumOver]
  refine sumOver_congr _ _ fun m' vm' => ?_
  rw [hostPassage_rowProjection hH hn MR old t m' vm' x, Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- **The identity of the white bigon with a straddling word** (Theorem 14.10): the word crosses the
stem of `P` in `F₂` and
the stem of `Q` in `F₁`; summed over the colours of the two corner legs, the two traces merge into one trace of the
merged face, with the host passage of the word on the segment `P_x Y` starting at the surviving corner `P`. -/
theorem chord_widget (W : Word) (old : MagicBlocks.OnWord letters W)
    (cube : WordCube dim n hL hR W (crossingEntry H) (crossingEntry H))
    (t s : List ℕ) (vt : Valid dim W t) (vs : Valid dim W s) (x y : Fin n) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    sumOver dim W (fun m => ∑ z : Fin n, ∑ w : Fin n,
        wordBlock n hL W z.val x.val t m * wordBlock n hR W y.val w.val m s *
          (Matrix.trace (Pc z * Qc H y * X) * Matrix.trace (Qc H w * (Pc x * Y)))) =
      (n : ℂ)⁻¹ * Matrix.trace (Qc H y * X * hostPassage dim H hL hR W t s (Pc x * Y)) := by
  set hb : Fin n → List ℕ → List ℕ → ℂ := fun z a b => wordBlock n hL W z.val x.val a b with hhb
  set G : List ℕ → Matrix (Fin n) (Fin n) ℂ := fun m' => hostPassage dim H hL hR W m' s Y with hG
  have orth : ∀ z z' : Fin n, ∀ m', Valid dim W m' →
      sumOver dim W (fun m => hb z t m * hb z' m m') = if z = z' then hb z t m' else 0 := by
    intro z z' m' vm'
    have := MagicBlocks.wordBlock_orthogonal ML W old x.val z.val z'.val x.isLt t m' vt vm'
    rw [this]
    by_cases e : z = z'
    · subst e; simp [hhb]
    · have e' : z.val ≠ z'.val := fun h => e (Fin.ext h)
      simp [e, e']
  calc _ = sumOver dim W (fun m => ∑ z : Fin n, hb z t m * Matrix.trace (Pc z * Qc H y * X) *
          sumOver dim W (fun m' => ∑ z' : Fin n, hb z' m m' * Matrix.trace (Qc H y * (Pc z' * G m')))) := by
        refine sumOver_congr _ _ fun m vm => Finset.sum_congr rfl fun z _ => ?_
        rw [← trace_hostPassage_Pc hH hn ML MR W old cube m s vm vs x,
          trace_Qc_hostPassage hH hn ML MR W old cube m s vm vs y, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [hhb]
        ring
    _ = sumOver dim W (fun m' => ∑ z : Fin n, ∑ z' : Fin n,
          sumOver dim W (fun m => hb z t m * hb z' m m') *
            (Matrix.trace (Pc z * Qc H y * X) * Matrix.trace (Qc H y * (Pc z' * G m')))) := by
        have hfun : (fun m => ∑ z : Fin n, hb z t m * Matrix.trace (Pc z * Qc H y * X) *
            sumOver dim W (fun m' => ∑ z' : Fin n, hb z' m m' * Matrix.trace (Qc H y * (Pc z' * G m')))) =
            fun m => sumOver dim W (fun m' => ∑ z : Fin n, ∑ z' : Fin n, hb z t m * hb z' m m' *
              (Matrix.trace (Pc z * Qc H y * X) * Matrix.trace (Qc H y * (Pc z' * G m')))) := by
          funext m
          conv_rhs => rw [sumOver_finset_sum_gen (M := ℂ) dim Finset.univ W]
          apply Finset.sum_congr rfl
          intro z _
          rw [← sumOver_mul_left]
          refine sumOver_congr _ _ fun m' _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z' _ => by ring
        rw [hfun, sumOver_comm]
        refine sumOver_congr _ _ fun m' _ => ?_
        rw [sumOver_finset_sum_gen]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [sumOver_finset_sum_gen]
        refine Finset.sum_congr rfl fun z' _ => ?_
        rw [mul_comm (sumOver dim W fun m => hb z t m * hb z' m m'), ← sumOver_mul_left]
        exact sumOver_congr _ _ fun m _ => by ring
    _ = sumOver dim W (fun m' => ∑ z : Fin n, hb z t m' *
          ((n : ℂ)⁻¹ * Matrix.trace (Qc H y * X * (Pc z * G m')))) := by
        refine sumOver_congr _ _ fun m' vm' => Finset.sum_congr rfl fun z _ => ?_
        simp only [orth _ _ m' vm', ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        congr 1
        have r := trace_QAP_mul_trace_PBQ hH y z X (G m')
        rw [show Matrix.trace (Qc H y * (Pc z * G m')) = Matrix.trace (Pc z * G m' * Qc H y) by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc],
          show Matrix.trace (Pc z * Qc H y * X) = Matrix.trace (Qc H y * X * Pc z) by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm], r, Matrix.mul_assoc (Qc H y * X)]
    _ = _ := by
        rw [trace_hostPassage_Pc hH hn ML MR W old cube t s vt vs x, ← sumOver_mul_left]
        refine sumOver_congr _ _ fun m' _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by simp only [hhb, hG]; ring

/-- **The identity of the white bigon with the old map** (Theorem 14.10, (WB), `chord_widget_map`):
with an old map `O : W → U` natural for the passage of `A_L`, the passage `h^U` read through `O`
crosses the deleted `P`, the passage `j^W` the deleted `Q`, and the two traces merge with `O` after the whole operation.
Only the word `W` needs the cube. -/
theorem chord_widget_map (U W : Word) (old : MagicBlocks.OnWord letters W)
    (cube : WordCube dim n hL hR W (crossingEntry H) (crossingEntry H)) (O : List ℕ → List ℕ → ℂ)
    (nat : IsNaturalMap dim n hL W U O) (t s : List ℕ) (vt : Valid dim U t) (vs : Valid dim W s) (x y : Fin n)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    sumOver dim W (fun m => ∑ z : Fin n, ∑ w : Fin n,
      sumOver dim U (fun n' => wordBlock n hL U z.val x.val t n' * O n' m) *
        wordBlock n hR W y.val w.val m s *
        (Matrix.trace (Pc z * Qc H y * X) * Matrix.trace (Qc H w * (Pc x * Y)))) =
    sumOver dim W (fun r =>
      O t r * ((n : ℂ)⁻¹ * Matrix.trace (Qc H y * X * hostPassage dim H hL hR W r s (Pc x * Y)))) := by
  let Dd (r m : List ℕ) := ∑ z : Fin n, ∑ w : Fin n,
      wordBlock n hL W z.val x.val r m * wordBlock n hR W y.val w.val m s *
        (Matrix.trace (Pc z * Qc H y * X) * Matrix.trace (Qc H w * (Pc x * Y)))
  calc
    _ = sumOver dim W (fun m => sumOver dim W (fun r => O t r * Dd r m)) := by
      refine sumOver_congr _ _ fun m vm => ?_
      simp only [Dd, Finset.mul_sum, sumOver_finset_sum_gen]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
      rw [nat x.val z.val x.isLt z.isLt t m vt vm, ← sumOver_mul_right', ← sumOver_mul_right']
      exact sumOver_congr _ _ fun r _ => by ring
    _ = _ := by
      rw [sumOver_comm_gen]
      refine sumOver_congr _ _ fun r vr => ?_
      rw [sumOver_mul_left]
      exact congrArg (O t r * ·) (chord_widget hH hn ML MR W old cube r s vr vs x y X Y)

end Host

end SymPlGH.Decision.Even.Open

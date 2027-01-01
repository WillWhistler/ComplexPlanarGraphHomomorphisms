module

public import SymPlGH.Paper.PumpType
public import SymPlGH.FiniteType.OrdinaryConnect
public import SymPlGH.Hardness.Ordinary.ChartInterface

/-!
# A pump of `H₄(ζ₈)` (Section 32.8)

The matrix `H₄(ζ₈)`, with rows `(1, 1, 1, 1)`, `(1, ζ₈, -1, -ζ₈)`, `(1, -1, 1, -1)` and
`(1, -ζ₈, -1, ζ₈)`, has the pump `48 (W(1/3) ⊗ I₂)` (Section 32.8 of the paper, the example after
Lemma 32.7). The gadget: an edge from the first terminal to a new vertex `y`, which carries the
unary `u` and its conjugate through two pendant bundles, and a conjugate edge (`h - 1` parallel
edges) from `y` to the second terminal; in parallel with it, a path from the first terminal to the
second through a new vertex `x`, with a conjugate edge at the first terminal, an edge at the second
and one pendant edge at `x`. For every `h` divisible by `8` both terminals have degree `h`, the
gadget is connected and plane with its terminals on the outer face, and its value is `4 P`, where
`P = 48 (W(1/3) ⊗ I₂)` has the entry `48` on the diagonal, `16` between `0` and `2` and between
`1` and `3`, and `0` elsewhere.

* `pumpGadget_value`, `pumpGadget_deg`, `pumpGadget_conn`: the value, the degrees and
  connectivity of the gadget.
* `isPump_pumpMatrix`: `P` is real, nonnegative, positive semidefinite, with the two positive
  eigenvalues `64` and `32` (it is not a multiple of an idempotent).
* `hasPump_hadamardFour`: `P` is a pump of `H₄(ζ₈)` at every period divisible by `8`;
  `hasPump_hadamardFour_period`: at the period of every ordinary lift of `H₄(ζ₈)`;
  `not_ordinaryFRT_hadamardFour`: so `H₄(ζ₈)` does not have finite type.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.HadamardFourPump

open SymPlGH.FiniteType SymPlGH.Assembly SymPlGH.Paper.PumpType PlanarHom SymPlGH Matrix
open SymPlGH.Algorithm.Pfaffian
open scoped Kronecker

/-! ### The matrix -/

/-- `ζ₈ = e^{2πi/8}`. -/
def zeta8 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)

theorem zeta8_isPrimitiveRoot : IsPrimitiveRoot zeta8 8 :=
  Complex.isPrimitiveRoot_exp 8 (by norm_num)

theorem zeta8_pow_four : zeta8 ^ 4 = -1 := by
  rw [zeta8, ← Complex.exp_nat_mul]
  have : ((4 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 8) = Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

/-- The matrix `H₄(ζ₈)`. -/
def hadamardFour : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 1, 1, 1; 1, zeta8, -1, -zeta8; 1, -1, 1, -1; 1, -zeta8, -1, zeta8]

/-- The Ising matrix `W(x)` with diagonal `1` and off-diagonal entry `x`. -/
def isingW (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, x; x, 1]

/-- The pump `48 (W(1/3) ⊗ I₂)`, the index `2 s + b` standing for the pair `(s, b)`. -/
def pumpMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  (48 : ℝ) • reindex finProdFinEquiv finProdFinEquiv
    (isingW (1 / 3) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))

theorem pumpMatrix_eq :
    pumpMatrix = !![48, 0, 16, 0; 0, 48, 0, 16; 16, 0, 48, 0; 0, 16, 0, 48] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pumpMatrix, isingW, kroneckerMap_apply, finProdFinEquiv, Fin.divNat, Fin.modNat,
      one_apply] <;> norm_num

theorem hadamardFour_pow_eight (i j : Fin 4) : hadamardFour i j ^ 8 = 1 := by
  have hz := zeta8_pow_four
  fin_cases i <;> fin_cases j <;> simp [hadamardFour] <;>
    first
    | ring1
    | linear_combination (zeta8 ^ 4 - 1) * hz

theorem hadamardFour_pow_pred {h : ℕ} (h8 : 8 ∣ h) (hpos : 0 < h) (i j : Fin 4) :
    hadamardFour i j ^ (h - 1) = hadamardFour i j ^ 7 := by
  obtain ⟨k, rfl⟩ := h8
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [show 8 * (k + 1) - 1 = 8 * k + 7 by omega, pow_add, pow_mul, hadamardFour_pow_eight,
    one_pow, one_mul]

theorem hadamardFour_pow_two_pred {h : ℕ} (h8 : 8 ∣ h) (hpos : 0 < h) (i j : Fin 4) :
    hadamardFour i j ^ (2 * (h - 1)) = hadamardFour i j ^ 6 := by
  obtain ⟨k, rfl⟩ := h8
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (8 * (k + 1) - 1) = 8 * (2 * k + 1) + 6 by omega, pow_add, pow_mul,
    hadamardFour_pow_eight, one_pow, one_mul]

/-- The unary `u(y) = ∑_w H(w, y)²` times its conjugate `∑_w H(w, y)⁶`: `(16, 8, 16, 8)`. -/
theorem unary_mul_conj (y : Fin 4) :
    (∑ m, hadamardFour m y ^ 2) * (∑ m, hadamardFour m y ^ 6) = ![16, 8, 16, 8] y := by
  have hz := zeta8_pow_four
  fin_cases y <;> simp [hadamardFour, Fin.sum_univ_four] <;>
    first
    | ring1
    | linear_combination (4 * zeta8 ^ 4 + 4 * zeta8 ^ 2 - 4) * hz

theorem column_sum (x : Fin 4) : ∑ m, hadamardFour m x = ![4, 0, 0, 0] x := by
  fin_cases x <;> norm_num [hadamardFour, Fin.sum_univ_four]

theorem first_part_value (a b : Fin 4) :
    ∑ y, ![(16 : ℂ), 8, 16, 8] y * hadamardFour a y * hadamardFour y b ^ 7 =
      ((!![48, 0, 16, 0; 0, 48, 0, 16; 16, 0, 48, 0; 0, 16, 0, 48] : Matrix (Fin 4) (Fin 4) ℝ) a b
        : ℂ) := by
  have hz := zeta8_pow_four
  fin_cases a <;> fin_cases b <;> simp [hadamardFour, Fin.sum_univ_four] <;>
    first
    | ring1
    | linear_combination (16 * zeta8 ^ 4 - 16) * hz
    | linear_combination (16 - 16 * zeta8 ^ 4) * hz

/-! ### The gadget -/

namespace Gad

/-- `k` edges from a new vertex to the second terminal; the first terminal is untouched. -/
def pendant (k : ℕ) : SymPlGH.FiniteType.Gad :=
  (SymPlGH.FiniteType.Gad.edges 0).series (SymPlGH.FiniteType.Gad.edges k)

theorem sig_pendant {C K : Type} [Fintype C] [CommSemiring K] (M : Matrix C C K) (k : ℕ)
    (i j : C) : (pendant k).sig M i j = ∑ m, M m j ^ k := by
  simp [pendant, SymPlGH.FiniteType.Gad.sig_series, SymPlGH.FiniteType.Gad.sig_edges]

theorem deg_pendant_false (k : ℕ) : (pendant k).deg false = 0 := by
  rw [pendant, SymPlGH.FiniteType.Gad.deg_series_false, SymPlGH.FiniteType.Gad.deg_edges]

theorem deg_pendant_true (k : ℕ) : (pendant k).deg true = k := by
  rw [pendant, SymPlGH.FiniteType.Gad.deg_series_true, SymPlGH.FiniteType.Gad.deg_edges]

/-- A series composition of a rooted gadget and a connected one is rooted. -/
theorem rooted_series {A B : SymPlGH.FiniteType.Gad} (hA : A.Rooted) (hB : B.Conn) :
    (A.series B).Rooted := by
  have mapL {u v : Bool ⊕ A.I} (h : Relation.EqvGen (EndpointStep A.G.src A.G.dst) u v) :
      Relation.EqvGen (EndpointStep (A.series B).G.src (A.series B).G.dst)
        (TwoTerminal.seriesLeft (J := B.I) u) (TwoTerminal.seriesLeft (J := B.I) v) :=
    eqvGen_map A.G (A.series B).G (TwoTerminal.seriesLeft (J := B.I)) Sum.inl (fun _ => rfl)
      (fun _ => rfl) h
  have mapR {u v : Bool ⊕ B.I} (h : Relation.EqvGen (EndpointStep B.G.src B.G.dst) u v) :
      Relation.EqvGen (EndpointStep (A.series B).G.src (A.series B).G.dst)
        (TwoTerminal.seriesRight (I := A.I) u) (TwoTerminal.seriesRight (I := A.I) v) :=
    eqvGen_map B.G (A.series B).G (TwoTerminal.seriesRight (I := A.I)) Sum.inr (fun _ => rfl)
      (fun _ => rfl) h
  have link : Relation.EqvGen (EndpointStep (A.series B).G.src (A.series B).G.dst)
      (.inl true) (.inr (.inl PUnit.unit)) :=
    Relation.EqvGen.symm _ _ (mapR (hB (.inl true)))
  have fromTrue (v : Bool ⊕ B.I) : Relation.EqvGen (EndpointStep (A.series B).G.src
      (A.series B).G.dst) (.inl true) (TwoTerminal.seriesRight (I := A.I) v) :=
    link.trans _ _ _ (mapR (hB v))
  rintro ((_ | _) | (_ | (x | y)))
  · exact .inl (Relation.EqvGen.refl _)
  · exact .inr (Relation.EqvGen.refl _)
  · exact .inr link
  · rcases hA (.inr x) with h | h
    · exact .inl (mapL h)
    · exact .inr (link.trans _ _ _ (mapL h))
  · exact .inr (fromTrue (.inr y))

theorem rooted_edges_zero : (SymPlGH.FiniteType.Gad.edges 0).Rooted := by
  rintro ((_ | _) | v)
  · exact .inl (Relation.EqvGen.refl _)
  · exact .inr (Relation.EqvGen.refl _)
  · exact v.elim

theorem rooted_pendant {k : ℕ} (hk : 0 < k) : (pendant k).Rooted :=
  rooted_series rooted_edges_zero (SymPlGH.FiniteType.Gad.conn_edges hk)

end Gad

open SymPlGH.FiniteType.Gad in
/-- The gadget of the pump of `H₄(ζ₈)` at the degree `h`: an edge from the first terminal to a
new vertex `y` with `2` and `2 (h - 1)` pendant edges, followed by `h - 1` edges from `y` to the
second terminal; in parallel, `h - 1` edges from the first terminal to a new vertex `x` with one
pendant edge, followed by one edge from `x` to the second terminal. -/
def pumpGadget (h : ℕ) : SymPlGH.FiniteType.Gad :=
  ((((Gad.pendant 2).parallel ((Gad.pendant (2 * (h - 1))).parallel (edges 1))).series
      (edges (h - 1)))).parallel
    (((Gad.pendant 1).parallel (edges (h - 1))).series (edges 1))

open SymPlGH.FiniteType.Gad in
theorem pumpGadget_deg {h : ℕ} (hpos : 0 < h) (b : Bool) : (pumpGadget h).deg b = h := by
  cases b
  · simp only [pumpGadget, deg_parallel, deg_series_false, Gad.deg_pendant_false, deg_edges]
    omega
  · simp only [pumpGadget, deg_parallel, deg_series_true, deg_edges]
    omega

open SymPlGH.FiniteType.Gad in
theorem pumpGadget_conn {h : ℕ} (h2 : 2 ≤ h) : (pumpGadget h).Conn := by
  have e1 : (edges 1).Conn := conn_edges one_pos
  have eh : (edges (h - 1)).Conn := conn_edges (by omega)
  refine conn_parallel (Conn.rooted (conn_series ?_ eh)) (conn_series ?_ e1)
  · exact conn_parallel (Gad.rooted_pendant two_pos)
      (conn_parallel (Gad.rooted_pendant (by omega)) e1)
  · exact conn_parallel (Gad.rooted_pendant one_pos) eh

open SymPlGH.FiniteType.Gad in
/-- **The value of the gadget**: `4 P`. -/
theorem pumpGadget_value {h : ℕ} (h8 : 8 ∣ h) (hpos : 0 < h) (a b : Fin 4) :
    (pumpGadget h).sig hadamardFour a b = 4 * (pumpMatrix a b : ℂ) := by
  simp only [pumpGadget, sig_parallel, sig_series, sig_edges, Gad.sig_pendant,
    hadamardFour_pow_pred h8 hpos, hadamardFour_pow_two_pred h8 hpos, pow_one]
  have first : ∑ y, (∑ m, hadamardFour m y ^ 2) * ((∑ m, hadamardFour m y ^ 6) *
      hadamardFour a y) * hadamardFour y b ^ 7 = (pumpMatrix a b : ℂ) := by
    rw [pumpMatrix_eq, ← first_part_value]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← unary_mul_conj]
    ring
  have second : ∑ x, (∑ m, hadamardFour m x) * hadamardFour a x ^ 7 * hadamardFour x b = 4 := by
    have hc0 (i : Fin 4) : hadamardFour i 0 = 1 := by fin_cases i <;> simp [hadamardFour]
    have hr0 (j : Fin 4) : hadamardFour 0 j = 1 := by fin_cases j <;> simp [hadamardFour]
    simp only [column_sum]
    simp only [Fin.sum_univ_four, hc0, hr0]
    norm_num
  rw [first, second, mul_comm]

/-! ### The pump -/

theorem pumpMatrix_nonneg (i j : Fin 4) : 0 ≤ pumpMatrix i j := by
  rw [pumpMatrix_eq]
  fin_cases i <;> fin_cases j <;> simp

/-- A factor `B` with `Bᵀ B = P`. -/
def pumpFactor : Matrix (Fin 10) (Fin 4) ℝ :=
  !![4, 0, 4, 0; 0, 4, 0, 4; 4, 0, 0, 0; 4, 0, 0, 0; 0, 4, 0, 0; 0, 4, 0, 0; 0, 0, 4, 0;
    0, 0, 4, 0; 0, 0, 0, 4; 0, 0, 0, 4]

theorem pumpFactor_mul : pumpFactorᴴ * pumpFactor = pumpMatrix := by
  rw [pumpMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pumpFactor, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

theorem pumpMatrix_posSemidef : pumpMatrix.PosSemidef := by
  rw [← pumpFactor_mul]
  exact posSemidef_conjTranspose_mul_self pumpFactor

/-- **`P` is a pump**: real, nonnegative, positive semidefinite, and not a multiple of an
idempotent, so it has two distinct positive eigenvalues (they are `64` and `32`). -/
theorem isPump_pumpMatrix : IsPump pumpMatrix := by
  rw [SymPlGH.Hardness.Ordinary.isPump_iff pumpMatrix_nonneg pumpMatrix_posSemidef]
  rintro ⟨s, hs⟩
  have e00 := congrFun (congrFun hs 0) 0
  have e02 := congrFun (congrFun hs 0) 2
  rw [pumpMatrix_eq] at e00 e02
  simp [Matrix.mul_apply, Fin.sum_univ_four] at e00 e02
  linarith

/-- The table of the gadget lies among the connected two-terminal tables of `H₄(ζ₈)` at two
distinct terminals of degree `h`. -/
theorem pumpGadget_mem {h : ℕ} (h8 : 8 ∣ h) (hpos : 0 < h) :
    (Matrix.of fun x y => boundaryGraphValue (pumpGadget h).toGraph (fun _ => hadamardFour)
      (fun _ => 1) ![x, y]) ∈ ordinaryExactTables hadamardFour h := by
  refine ⟨(pumpGadget h).I, (pumpGadget h).E, inferInstance, inferInstance, (pumpGadget h).toGraph,
    (pumpGadget h).toGraph_drawing, (pumpGadget h).toGraph_connected ?_, fun i => ?_, rfl⟩
  · obtain ⟨k, rfl⟩ := h8
    exact pumpGadget_conn (by omega)
  · rw [SymPlGH.FiniteType.Gad.toGraph_degree]
    exact pumpGadget_deg hpos _

/-- **`48 (W(1/3) ⊗ I₂)` is a pump of `H₄(ζ₈)`** at every degree `h` divisible by `8`: the table
of `pumpGadget h` is `4` times it. -/
theorem hasPump_hadamardFour {h : ℕ} (h8 : 8 ∣ h) (hpos : 0 < h) :
    HasPump (RingHom.id ℂ) (ordinaryExactTables hadamardFour h) := by
  refine ⟨_, pumpGadget_mem h8 hpos, pumpMatrix, 4, by norm_num, isPump_pumpMatrix, ?_⟩
  ext x y
  simp only [Matrix.map_apply, Matrix.of_apply, RingHom.id_apply, Matrix.smul_apply, smul_eq_mul,
    SymPlGH.FiniteType.Gad.toGraph_value, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact pumpGadget_value h8 hpos x y

/-- The period of every ordinary lift of `H₄(ζ₈)` is divisible by `8`. -/
theorem eight_dvd_period (L : OrdinaryLift fun x y => (RingHom.id ℂ) (hadamardFour x y)) :
    8 ∣ L.period := by
  have h00 := L.entry_pow_period (M := hadamardFour) 0 0
  have h11 := L.entry_pow_period (M := hadamardFour) 1 1
  simp only [RingHom.id_apply] at h00 h11
  rw [show hadamardFour 0 0 = 1 by simp [hadamardFour], one_pow] at h00
  rw [show hadamardFour 1 1 = zeta8 by simp [hadamardFour], ← h00] at h11
  exact zeta8_isPrimitiveRoot.pow_eq_one_iff_dvd _ |>.mp h11

/-- **`48 (W(1/3) ⊗ I₂)` is a pump of `H₄(ζ₈)`** at the period of every ordinary lift. -/
theorem hasPump_hadamardFour_period
    (L : OrdinaryLift fun x y => (RingHom.id ℂ) (hadamardFour x y)) :
    HasPump (RingHom.id ℂ) (ordinaryExactTables hadamardFour L.period) :=
  hasPump_hadamardFour (eight_dvd_period L) L.period_pos

theorem conj_zeta8 : starRingEnd ℂ zeta8 = zeta8 ^ 7 := by
  have h8 : zeta8 ^ 8 = 1 := zeta8_isPrimitiveRoot.pow_eq_one
  have hinv : (zeta8)⁻¹ = zeta8 ^ 7 :=
    (eq_inv_of_mul_eq_one_left (by rw [← pow_succ, h8])).symm
  rw [← hinv, zeta8, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

/-- `H₄(ζ₈)` as an ordinary lift: one twin in each class, scalar and phases `1`. -/
def hadamardFourLift : OrdinaryLift fun x y => (RingHom.id ℂ) (hadamardFour x y) where
  order := 4
  order_pos := by norm_num
  rowClass := id
  colClass := id
  rowSize := 1
  colSize := 1
  rowSize_pos := one_pos
  colSize_pos := one_pos
  row_card a := by simp
  col_card b := by simp
  scale := 1
  scale_ne_zero := one_ne_zero
  rowPhase := fun _ => 1
  colPhase := fun _ => 1
  core := hadamardFour
  rowPhase_torsion := fun _ => ⟨1, one_pos, one_pow _⟩
  colPhase_torsion := fun _ => ⟨1, one_pos, one_pow _⟩
  core_torsion a b := ⟨8, by norm_num, hadamardFour_pow_eight a b⟩
  hadamard := by
    have hz := zeta8_pow_four
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamardFour, Matrix.mul_apply, Fin.sum_univ_four, conj_zeta8] <;>
      first
      | ring1
      | linear_combination (2 * zeta8 ^ 4 - 2) * hz
      | linear_combination (2 - 2 * zeta8 ^ 4) * hz
  entry x y := by simp
  class_eq := rfl
  phase_eq := rfl
  core_symmetric := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hadamardFour]

/-- Hence `H₄(ζ₈)` does not have finite type. -/
theorem not_ordinaryFRT_hadamardFour : ¬ OrdinaryFRT hadamardFour :=
  ordinary_not_frt_of_hasPump hadamardFourLift (hasPump_hadamardFour_period hadamardFourLift)

end SymPlGH.Paper.HadamardFourPump

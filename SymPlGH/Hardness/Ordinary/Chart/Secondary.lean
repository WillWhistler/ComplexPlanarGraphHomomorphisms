module

public import SymPlGH.Hardness.Ordinary.Chart.EndpointPump
public import SymPlGH.Hardness.Ordinary.Chart.Lattice

/-!
# The secondary maximum

See Lemma 34.4: with `E`, `F` the twin and
support relations of the selected pump `N`, `N₀ := N ∘ Δ̂(N)` is an actual
parallel composition, nonnegative and positive semidefinite; the twin relation of `N₀` is
`E ∩ D(F)` and its support relation `F ∩ D(E)`. By the lattice identities
`|F₀| / |E₀| = m`, while the rank `q / |E₀|` is at least `q / t`. So `N₀` is
a full-row pump of ratio `m`, the secondary maximum forces `E₀ = E` and
then `F₀ = F`, and `E` is in `D(F)` and `F` in `D(E)`.

* `secondary_le_of_endpoints` (matrix form): from the saturation data at
  `N`, a nonnegative endpoint of `N ∘ Δ(N)`, the lattice widths of the pairs
  `(E, D(F))` and `(D(E), F)`, and the rank comparison at equal ratio;
* `secondaryMaximum` (at the selected pump).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators Matrix

section Generic

variable {C : Type} [Fintype C] [DecidableEq C] (H : Matrix C C ℂ) (hadamard : H.IsHadamard)

/-- A product of two numbers in `[0, x₀]`, `[0, y₀]` with `x₀, y₀ > 0`
reaches `x₀ y₀` exactly when both factors are maximal. -/
theorem mul_eq_mul_iff_of_le {x y x₀ y₀ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx₀ : x ≤ x₀)
    (hy₀ : y ≤ y₀) (px : 0 < x₀) (py : 0 < y₀) : x * y = x₀ * y₀ ↔ x = x₀ ∧ y = y₀ := by
  constructor
  · intro h
    constructor
    · by_contra hne
      have hlt : x < x₀ := lt_of_le_of_ne hx₀ hne
      have : x * y < x₀ * y₀ :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy₀ hx) (mul_lt_mul_of_pos_right hlt py)
      linarith
    · by_contra hne
      have hlt : y < y₀ := lt_of_le_of_ne hy₀ hne
      have : x * y < x₀ * y₀ :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hx₀ hy) (mul_lt_mul_of_pos_left hlt px)
      linarith
  · rintro ⟨rfl, rfl⟩; rfl

omit [DecidableEq C] in
/-- A class of the twin relation is the set of colours with the same row. -/
theorem card_class_twinSetoid (N : Matrix C C ℝ) (a : C) :
    (matrixAverageClass (twinSetoid N) a).card = Nat.card {b // N a = N b} := by
  rw [card_matrixAverageClass]; rfl

/-- **(Lemma 34.4)**, matrix form. -/
theorem secondary_le_of_endpoints [Nonempty C] (symmetric : ∀ a b, H a b = H b a)
    {N : Matrix C C ℝ} (psd : N.PosSemidef) (nn : ∀ a b, 0 ≤ N a b)
    (psdD : (realOppositeDiamond H N).PosSemidef) (nnD : ∀ a b, 0 ≤ realOppositeDiamond H N a b)
    (S : SelectedSaturation H hadamard N)
    (E₀ : NonnegEndpoint (N ⊙ realOppositeDiamond H N))
    (latE : LatticeWidths (twinSetoid N) (hadamardColumnDual H hadamard S.endN.supp))
    (latD : LatticeWidths (hadamardColumnDual H hadamard (twinSetoid N))
      (hadamardColumnDual H hadamard (hadamardColumnDual H hadamard S.endN.supp)))
    (hpump : IsPump N)
    (rank : IsPump (N ⊙ realOppositeDiamond H N) →
      pumpRatio (N ⊙ realOppositeDiamond H N) = pumpRatio N →
      (N ⊙ realOppositeDiamond H N).rank ≤ N.rank) :
    twinSetoid N ≤ hadamardColumnDual H hadamard S.endN.supp ∧
      S.endN.supp ≤ hadamardColumnDual H hadamard (twinSetoid N) := by
  obtain ⟨i0⟩ := ‹Nonempty C›
  set E := twinSetoid N
  set F := S.endN.supp
  set DE := hadamardColumnDual H hadamard E
  set DF := hadamardColumnDual H hadamard F
  set N₀ := N ⊙ (realOppositeDiamond H N)
  set n := Fintype.card C
  set t := S.endN.t
  set e := S.endN.e
  have ht : 0 < t := S.endN.t_pos
  -- twins and supports of `N₀`
  have hdiag₀ : ∀ a, N₀ a a = S.endN.c * S.endD.c := fun a => by
    simp only [N₀, Matrix.hadamard_apply, S.endN.diag, S.endD.diag]
  have psd₀ : N₀.PosSemidef := psd.hadamard psdD
  have hleN : ∀ a b, N a b ≤ S.endN.c :=
    psd_entry_le psd S.endN.c_pos.le (fun a => Or.inr (S.endN.diag a))
  have hleD : ∀ a b, (realOppositeDiamond H N) a b ≤ S.endD.c :=
    psd_entry_le psdD S.endD.c_pos.le (fun a => Or.inr (S.endD.diag a))
  have twin₀ : twinSetoid N₀ = E ⊓ DF := by
    ext a b
    change N₀ a = N₀ b ↔ E a b ∧ DF a b
    rw [sameRow_iff_entry_eq psd₀ hdiag₀ a b]
    simp only [N₀, Matrix.hadamard_apply]
    rw [mul_eq_mul_iff_of_le (nn a b) (nnD a b) (hleN a b) (hleD a b) S.endN.c_pos S.endD.c_pos,
      ← sameRow_iff_entry_eq psd S.endN.diag, ← sameRow_iff_entry_eq psdD S.endD.diag,
      S.diam_twin]
    rfl
  have supp₀ : ∀ a b, N₀ a b ≠ 0 ↔ (F ⊓ DE).r a b := by
    intro a b
    change _ ↔ F a b ∧ DE a b
    simp only [N₀, Matrix.hadamard_apply, ne_eq, mul_eq_zero, not_or]
    rw [← ne_eq, ← ne_eq, S.endN.supp_iff, S.diam_supp]
  -- widths
  have wE : ClassAverageWidth E t := S.twin_sat.1
  have wF : ClassAverageWidth F (t * 2 ^ e) := S.supp_sat.1
  have hsizes : (t * 2 ^ e) * S.endD.t = n := by rw [mul_comm]; exact S.sizes
  have satDF : IsSaturated H hadamard DF S.endD.t :=
    isSaturated_dual H hadamard symmetric (by positivity) S.supp_sat hsizes
  have w₀ : ClassAverageWidth (E ⊓ DF) E₀.t := fun a => by
    rw [← twin₀, card_class_twinSetoid]; exact E₀.twin_width a
  have wF₀ : ClassAverageWidth (F ⊓ DE) (E₀.t * 2 ^ E₀.e) := fun a => by
    rw [← E₀.supp_width a, card_matrixAverageClass]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun b => (supp₀ a b).symm)
  -- the join `E ⊔ (realOppositeDiamond H N)(F)` is saturated, with dual `(realOppositeDiamond H N)(E) ⊓ F`
  have hDDF : hadamardColumnDual H hadamard DF = F := S.dual_supp
  obtain ⟨-, -, ⟨d, satJ⟩⟩ := dual_inf_of_saturated H hadamard S.twin_sat satDF latE latD
  have hDJ : hadamardColumnDual H hadamard (E ⊔ DF) = F ⊓ DE := by
    rw [dual_sup_eq, hDDF, inf_comm]
  obtain ⟨a1, b1, c1, d1, wX, wY, wM, wJ, hdc⟩ := latE
  have ha1 : a1 = t := (wX i0).symm.trans (wE i0)
  have hb1 : b1 = S.endD.t := (wY i0).symm.trans (satDF.1 i0)
  have hc1 : c1 = E₀.t := (wM i0).symm.trans (w₀ i0)
  have hd1 : d1 = d := (wJ i0).symm.trans (satJ.1 i0)
  subst ha1 hb1 hc1 hd1
  have hJn : (E₀.t * 2 ^ E₀.e) * d1 = n := by
    have := satJ.2 i0
    rw [hDJ, wF₀ i0] at this
    exact this
  -- `2^{e₀} = 2^e`
  have hpow : 2 ^ E₀.e = 2 ^ e := by
    have h1 : (d1 * E₀.t) * 2 ^ E₀.e = (t * S.endD.t) * 2 ^ E₀.e := by rw [hdc]
    have h2 : (t * S.endD.t) * 2 ^ E₀.e = (t * S.endD.t) * 2 ^ e := by
      calc (t * S.endD.t) * 2 ^ E₀.e = (d1 * E₀.t) * 2 ^ E₀.e := h1.symm
        _ = n := by rw [← hJn]; ring
        _ = (t * S.endD.t) * 2 ^ e := by rw [← hsizes]; ring
    have hpos : 0 < t * S.endD.t := Nat.mul_pos ht S.endD.t_pos
    exact Nat.eq_of_mul_eq_mul_left hpos h2
  have hratio : pumpRatio N₀ = pumpRatio N := by
    rw [E₀.ratio, S.endN.ratio]; exact_mod_cast hpow
  -- the rank comparison gives `E₀.t ≥ t`
  have he1 : 1 ≤ E₀.e := by
    have h1 := S.endN.one_le_e nn psd hpump
    have : E₀.e = e := Nat.pow_right_injective le_rfl hpow
    omega
  have nn₀ : ∀ a b, 0 ≤ N₀ a b := fun a b => mul_nonneg (nn a b) (nnD a b)
  have hrk := rank (E₀.isPump nn₀ psd₀ he1) hratio
  have htt : t ≤ E₀.t := by
    have h1 := E₀.rank_mul
    have h2 := S.endN.rank_mul
    have hpos : 0 < N.rank := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_mul] at h2; exact Fintype.card_ne_zero h2.symm
    by_contra hlt
    push Not at hlt
    nlinarith
  have hE : E ⊓ DF = E :=
    setoid_eq_of_le_of_card inf_le_left fun a => by rw [wE a, w₀ a]; exact htt
  have hle1 : E ≤ DF := by rw [← hE]; exact inf_le_right
  -- then `F ⊓ (realOppositeDiamond H N)(E) = F`
  have ht0 : E₀.t = t := by
    have := w₀ i0; rw [hE, wE i0] at this; exact this.symm
  have hF : F ⊓ DE = F :=
    setoid_eq_of_le_of_card inf_le_left fun a => by
      rw [wF a, wF₀ a, ht0, hpow]
  have hle2 : F ≤ DE := by rw [← hF]; exact inf_le_right
  exact ⟨hle1, hle2⟩

end Generic

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- Parallel composition of class actual binaries is class actual. -/
theorem ClassActual.hadamard {X Y : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : ClassActual P L X)
    (hY : ClassActual P L Y) : ClassActual P L (X ⊙ Y) := by
  obtain ⟨T, hT, c, hc, hTX⟩ := hX
  obtain ⟨U, hU, d, hd, hUY⟩ := hY
  refine ⟨Matrix.of fun i j => T i j * U i j, lib_hadamard hT hU, c * d, mul_ne_zero hc hd, ?_⟩
  ext a b
  have e1 := congrFun (congrFun hTX a) b
  have e2 := congrFun (congrFun hUY a) b
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe] at e1 e2
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe,
    res_hadamard, Matrix.of_apply, map_mul, Matrix.hadamard_apply, e1, e2]
  ring

/-- **(Lemma 34.4)** at the selected pump: `E ≤ D(F)` and `F ≤ D(E)`, given the
lattice widths of `(E, D(F))` and `(D(E), D(D(F)))`. -/
theorem secondaryMaximum (I1 : ActualNonnegativeClassTheorem) (hdiag : ∀ a, L.core a a = 1)
    (nh : ¬ IsTuringHard P) {N : Matrix (Fin L.order) (Fin L.order) ℝ} (hN : IsExtremalPump P L N)
    (S : SelectedSaturation L.core core_isHadamard N)
    (latE : LatticeWidths (twinSetoid N) (hadamardColumnDual L.core core_isHadamard S.endN.supp))
    (latD : LatticeWidths (hadamardColumnDual L.core core_isHadamard (twinSetoid N))
      (hadamardColumnDual L.core core_isHadamard
        (hadamardColumnDual L.core core_isHadamard S.endN.supp))) :
    twinSetoid N ≤ hadamardColumnDual L.core core_isHadamard S.endN.supp ∧
      S.endN.supp ≤ hadamardColumnDual L.core core_isHadamard (twinSetoid N) := by
  obtain ⟨hpump, hfull, hmax⟩ := hN
  have nn := hpump.1.1
  have psd := hpump.1.2.1
  obtain ⟨hD, hDfull⟩ := classActualPump_realDiam nh hpump
  rw [realDiam_eq_realOppositeDiamond] at hD hDfull
  have nnD := hD.1.1
  have psdD := hD.1.2.1
  have : Nonempty (Fin L.order) := ⟨⟨0, L.order_pos⟩⟩
  set N₀ := N ⊙ realOppositeDiamond L.core N
  have hact : ClassActual P L N₀ := hpump.classActual.hadamard hD.classActual
  have nn₀ : ∀ a b, 0 ≤ N₀ a b := fun a b => mul_nonneg (nn a b) (nnD a b)
  have psd₀ : N₀.PosSemidef := psd.hadamard psdD
  have full₀ : FullRow N₀ := by
    intro a
    refine ⟨a, ?_⟩
    simp only [N₀, Matrix.hadamard_apply, S.endN.diag, S.endD.diag]
    exact mul_ne_zero S.endN.c_pos.ne' S.endD.c_pos.ne'
  obtain ⟨E₀⟩ := nonnegEndpoint_of_classActual I1 hdiag nh hact nn₀ psd₀ full₀
  refine secondary_le_of_endpoints L.core core_isHadamard core_symm_apply psd nn psdD nnD S E₀
    latE latD hpump.1 fun hp hr => ?_
  rcases hmax N₀ ⟨hp, hact⟩ full₀ with h | ⟨-, h⟩
  · exact absurd hr h.ne
  · exact h

end SymPlGH.Hardness.Ordinary

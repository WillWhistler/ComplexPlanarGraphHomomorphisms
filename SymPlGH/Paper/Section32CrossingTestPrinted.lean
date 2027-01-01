module

public import SymPlGH.Paper.Section32CrossingTestPrintedAlgebra
public import SymPlGH.Paper.Section32CrossingTestPrintedGadgets
public import SymPlGH.Paper.Section32CrossingTestPrintedRestrict
public import SymPlGH.Paper.Section32CrossingTestPrintedCSP
public import SymPlGH.Paper.Section32CrossingTestInsertable
public import SymPlGH.Problem.CablePairCofacial
public import SymPlGH.Problem.PairGlue
public import SymPlGH.Hardness.Ordinary.Channel.UniversalBase
public import SymPlGH.Hardness.Ordinary.Chart.ChartNested

/-!
# The crossing test (Lemma 32.5), the printed proof

The quotient wire of `ann(X)` has a crossing, `Y` is an insertable symmetric matrix with
nonnegative entries and `Λ = 1_{ann X} Y 1_{ann X}` is the matrix `L` of its sums over the pairs
of parts, read on indices (`lam`).

* `false_of_component`: if `Y` is positive semidefinite and a component of `Λ` has the form
  `c T ⊗ J_h` with an Ising product `T` with `e ≥ 1` bits (`ComponentForm`), the problem is
  `#P`-hard. The functions `T` and `f` of four bit vectors (equation (32.f)) are obtained from
  the insertable list by pinning at the roots of a cable of width two: `T` by an edge `Λ`, `f` by
  the four-cycle of the Hadamard factor with a spoke `Λ` at each corner and the rim of four edges
  `Λ` (the cube, equation (32.corners), by Lemma 32.4), `eq₃` and the identity by the
  indicator of equal rows of `Λ`. Their planar #CSP has access to the host
  (`atomAccess_of_liftedRow`), and Theorem 27.1 (`prodMG_of_atomAccess`) would make `f`
  a tied product of transformed matchgates, which it is not (`not_prodMG_fTensor`).
* `rankOne_psd`: for positive semidefinite `Y`, `L(k, l)² = L(k, k) L(l, l)` at every nonzero
  entry of `L`.
* `crossingTest_insertable_printed`: **Lemma 32.5**, both clauses; the clause without positive
  semidefiniteness from the case of `Y 1_{ann X} Y`, whose matrix of sums is `L²`
  (`nonPSD_of_square`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.CrossingTestPrinted

open PlanarHom.Boolean (W tensor)
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Outer SymPlGH.Hardness.Ordinary.Moments
open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles
open SymPlGH.TwoSorted SymPlGH.Drawn SymPlGH.Cable SymPlGH.Statement SymPlGH.Core SymPlGH.Hardness.Ordinary.NoPump
open SymPlGH.Paper.CrossingTestNonPSD SymPlGH.Paper.CrossingTestInsertable SymPlGH.Problem.GraphMatrix
open SymPlGH.GHStatement (IsTuringHard)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Matrix ComplexConjugate Classical

local notation "Cube" => PlanarHom.Boolean.Cube

set_option backward.isDefEq.respectTransparency false

/-! ### The cube gadget -/

section Spokes

variable {ι : Type} [Fintype ι]

/-- **The corners of the cube summed** (equation (32.corners)): with the projected square
`K [c₀ ~ c₂][c₁ ~ c₃]` at the corners and spokes `Λ`, the sum over the corners is
`K (ew Λ²(x₀, x₂)) (ew Λ²(x₁, x₃))` when `Λ` is symmetric and constant on the parts of `E`, of
`ew` indices each. -/
theorem corners_sum (E : Setoid ι) [DecidableRel E.r] (ew : ℕ)
    (wE : ∀ i, (Finset.univ.filter (E.r i)).card = ew) (Λ : Matrix ι ι ℝ)
    (symm : ∀ a b, Λ a b = Λ b a) (cong : ∀ u v v', E.r v v' → Λ u v = Λ u v') (K : ℂ)
    (x : Fin 4 → ι) :
    (∑ c₃ : ι, (∑ c₂ : ι, (∑ c₁ : ι, (∑ c₀ : ι,
        (if E.r c₀ c₂ ∧ E.r c₁ c₃ then K else 0) * (Λ (x 0) c₀ : ℂ)) *
          (Λ (x 1) c₁ : ℂ)) * (Λ (x 2) c₂ : ℂ)) * (Λ (x 3) c₃ : ℂ)) =
      K * ((ew : ℂ) * ∑ y, ((Λ (x 0) y : ℂ) * (Λ y (x 2) : ℂ))) *
        ((ew : ℂ) * ∑ y, ((Λ (x 1) y : ℂ) * (Λ y (x 3) : ℂ))) := by
  classical
  let Pp : ι → ι → ℂ := fun c₀ c₂ => if E.r c₀ c₂ then (Λ (x 0) c₀ : ℂ) * Λ (x 2) c₂ else 0
  let Qq : ι → ι → ℂ := fun c₁ c₃ => if E.r c₁ c₃ then (Λ (x 1) c₁ : ℂ) * Λ (x 3) c₃ else 0
  have key : ∀ c₀ c₁ c₂ c₃ : ι,
      (if E.r c₀ c₂ ∧ E.r c₁ c₃ then K else 0) * (Λ (x 0) c₀ : ℂ) * (Λ (x 1) c₁ : ℂ) *
          (Λ (x 2) c₂ : ℂ) * (Λ (x 3) c₃ : ℂ) = K * (Pp c₀ c₂ * Qq c₁ c₃) := by
    intro c₀ c₁ c₂ c₃
    simp only [Pp, Qq]
    by_cases h1 : E.r c₀ c₂ <;> by_cases h2 : E.r c₁ c₃ <;> simp [h1, h2] <;> ring
  have lhs : (∑ c₃ : ι, (∑ c₂ : ι, (∑ c₁ : ι, (∑ c₀ : ι,
        (if E.r c₀ c₂ ∧ E.r c₁ c₃ then K else 0) * (Λ (x 0) c₀ : ℂ)) *
          (Λ (x 1) c₁ : ℂ)) * (Λ (x 2) c₂ : ℂ)) * (Λ (x 3) c₃ : ℂ)) =
      ∑ c₃ : ι, ∑ c₂ : ι, ∑ c₁ : ι, ∑ c₀ : ι, K * (Pp c₀ c₂ * Qq c₁ c₃) := by
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c₃ _ => Finset.sum_congr rfl fun c₂ _ =>
      Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₀ _ => key c₀ c₁ c₂ c₃
  rw [lhs, sum_four_perm (fun c₀ c₁ c₂ c₃ => K * (Pp c₀ c₂ * Qq c₁ c₃))]
  have half : ∀ (u v : ι), (∑ c₀ : ι, ∑ c₂ : ι,
      (if E.r c₀ c₂ then (Λ u c₀ : ℂ) * Λ v c₂ else 0)) = (ew : ℂ) * ∑ y, ((Λ u y : ℂ) * (Λ y v : ℂ)) := by
    intro u v
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₀ _ => ?_
    have inner : (∑ c₂ : ι, (if E.r c₀ c₂ then (Λ u c₀ : ℂ) * Λ v c₂ else 0)) =
        ∑ c₂ ∈ Finset.univ.filter (E.r c₀), (Λ u c₀ : ℂ) * Λ v c₀ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun c₂ _ => ?_
      split_ifs with h
      · rw [cong v c₀ c₂ h]
      · rfl
    rw [inner, Finset.sum_const, wE c₀, nsmul_eq_mul, symm v c₀]
  rw [half (x 0) (x 2) |>.symm, half (x 1) (x 3) |>.symm]
  symm
  calc K * (∑ c₀ : ι, ∑ c₂ : ι, Pp c₀ c₂) * (∑ c₁ : ι, ∑ c₃ : ι, Qq c₁ c₃)
      = ∑ c₀ : ι, ∑ c₂ : ι, K * (Pp c₀ c₂ * ∑ c₁ : ι, ∑ c₃ : ι, Qq c₁ c₃) := by
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c₀ _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ c₀ : ι, ∑ c₂ : ι, ∑ c₁ : ι, ∑ c₃ : ι, K * (Pp c₀ c₂ * Qq c₁ c₃) := by
        refine Finset.sum_congr rfl fun c₀ _ => Finset.sum_congr rfl fun c₂ _ => ?_
        simp only [Finset.mul_sum]

end Spokes

/-! ### Lifted atoms from drawn gadgets -/

section Lift

variable {h e : ℕ} {host : SymPlGH.GHStatement.Presentation h} {F : ExactFieldPresentation}

/-- A drawn gadget with `2n` ports, linked and tallied zero, whose value vanishes off the blocks and
reads `w⁻ⁿ f(κ ·)` on the coloured pairs of the cable, is a lifted atom of `f`. -/
theorem liftedAtomRow_of_gadget (S : CableSettingRow host F e) {n N : ℕ} (hn : n * 2 = N + 1)
    (f : Cycles.Tensor e) (g : Gadget S.nb (N + 1)) (hlink : Linked g)
    (htal : Tallied g S.charge fun _ => 0) (htie : S.charge S.tie = 0)
    (loc₀ : ∀ x : Fin n → Fin S.D, (∃ p p', S.blockOf₀ (S.colour (x p) 0) ≠ S.blockOf₀ (S.colour (x p') 0)) →
      g.value S.M (fun q => strandPins S.colour false x (Fin.cast hn.symm q)) = 0)
    (loc₁ : ∀ x : Fin n → Fin S.D, (∃ p p', S.blockOf₁ (S.colour (x p) 1) ≠ S.blockOf₁ (S.colour (x p') 1)) →
      g.value S.M (fun q => strandPins S.colour false x (Fin.cast hn.symm q)) = 0)
    (res : ∀ y : Fin n → Fin S.d', F.complexEmbedding (g.value S.M
        (fun q => strandPins S.colour false (fun j => (S.emb (y j)).val) (Fin.cast hn.symm q))) =
      ((S.w : ℂ)⁻¹) ^ n * f (List.ofFn fun j => S.κ (y j))) :
    Nonempty (LiftedAtomRow S n f) :=
  ⟨{ table := fun x => g.value S.M (fun q => strandPins S.colour false x (Fin.cast hn.symm q))
     draw := g.toCable (ι := RingHom.id F.K) (M := S.M) (colour := S.colour) false _ hn (fun _ => rfl)
     conn := toCable_conn _ _ _ hn (fun _ => rfl) (drawingConn_of_linked g hlink)
     bal := toCable_balanced _ _ _ hn (fun _ => rfl) S.charge (S.charge S.tie)
       (htal.congr S.charge (by funext p; rw [htie, neg_zero]))
     local₀ := loc₀
     local₁ := loc₁
     restrict := res }⟩

/-- The same for the identity on the right. -/
theorem liftedIdentityRow_of_gadget (S : CableSettingRow host F e) (g : Gadget S.nb (3 + 1))
    (hlink : Linked g) (htal : Tallied g S.charge fun _ => 0) (htie : S.charge S.tie = 0)
    (loc₀ : ∀ x : Fin 2 → Fin S.D, (∃ p p', S.blockOf₀ (S.colour (x p) 0) ≠ S.blockOf₀ (S.colour (x p') 0)) →
      g.value S.M (fun q => strandPins S.colour true x (Fin.cast (by norm_num) q)) = 0)
    (loc₁ : ∀ x : Fin 2 → Fin S.D, (∃ p p', S.blockOf₁ (S.colour (x p) 1) ≠ S.blockOf₁ (S.colour (x p') 1)) →
      g.value S.M (fun q => strandPins S.colour true x (Fin.cast (by norm_num) q)) = 0)
    (res : ∀ y : Fin 2 → Fin S.d', g.value S.M
        (fun q => strandPins S.colour true (fun j => (S.emb (y j)).val) (Fin.cast (by norm_num) q)) =
      if S.κ (y 0) = S.κ (y 1) then 1 else 0) :
    Nonempty (LiftedIdentityRow S) :=
  ⟨{ table := fun x => g.value S.M (fun q => strandPins S.colour true x (Fin.cast (by norm_num) q))
     draw := g.toCable (ι := RingHom.id F.K) (M := S.M) (colour := S.colour) true ⟨2, _⟩ (by norm_num)
       (fun _ => rfl)
     conn := toCable_conn _ _ _ (by norm_num) (fun _ => rfl) (drawingConn_of_linked g hlink)
     bal := toCable_balanced _ _ _ (by norm_num) (fun _ => rfl) S.charge (S.charge S.tie)
       (htal.congr S.charge (by funext p; rw [htie, neg_zero]))
     local₀ := loc₀
     local₁ := loc₁
     restrict := res }⟩

end Lift

/-! ### Hardness on a component with at least one bit -/

section Hard

variable {q : ℕ} {P : SymPlGH.GHStatement.Presentation q}

theorem det_bound {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ} (hM : M.PosSemidef)
    (y z : n) : M y z * M y z ≤ M y y * M z z := by
  let r : Fin 2 → n := fun i => if i.val = 0 then y else z
  have hN : (M.submatrix r r).PosSemidef := hM.submatrix r
  have hdet : 0 ≤ (M.submatrix r r).det := hN.det_nonneg
  have hsym : M z y = M y z := by simpa using hM.isHermitian.apply y z
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.submatrix_apply, r, Fin.isValue, Fin.val_zero, Fin.val_one, ite_true,
    one_ne_zero, ite_false] at hdet
  rw [hsym] at hdet
  linarith

/-- **A component with at least one bit gives hardness** (Lemma 32.5, the case `e ≥ 1`). -/
theorem false_of_component (nonhard : ¬ IsTuringHard P) (L : OrdLift P)
    (X : Setoid (Fin L.order)) (a ew : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual L.core (core_isHadamard (L := L)) X) ew)
    (sat : a * ew = L.order) (incl : X ≤ hadamardColumnDual L.core (core_isHadamard (L := L)) X)
    (indX : ExactAdjoinable L (fun u v : Fin L.order => if X.r u v then (1 : ℝ) else 0))
    (Y : Matrix (Fin L.order) (Fin L.order) ℝ) (avY : ExactAdjoinable L Y) (symmY : Y.IsSymm)
    (nnY : ∀ u v, 0 ≤ Y u v) (psdY : Y.PosSemidef) (c₀ : Fin L.order)
    (CF : ComponentForm (lam (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y) c₀)
    (he : 0 < CF.e) : False := by
  classical
  revert CF
  have hH := core_isHadamard (L := L)
  set E := hadamardColumnDual L.core hH X with hEdef
  set Λ := lam E Y with hΛdef
  have u₀ : Fin L.order := ⟨0, L.order_pos⟩
  have ha : a ≠ 0 := width_ne_zero X a wX u₀
  have hew : ew ≠ 0 := width_ne_zero _ ew wE u₀
  -- the insertable matrices
  have indE := exactAdjoinable_annihilatorIndicator X a wX indX
  have avX := exactAdjoinable_classAverage X a wX indX
  have avE := exactAdjoinable_classAverage _ ew wE indE
  have scaled : ∀ (S : Setoid (Fin L.order)) (w : ℕ), ClassAverageWidth S w → w ≠ 0 →
      (w : ℝ) • matrixClassAverage S = fun u v : Fin L.order => if S.r u v then (1 : ℝ) else 0 := by
    intro S w wS hw
    have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast hw
    ext u v
    rw [Matrix.smul_apply, smul_eq_mul, congrFun (congrFun (matrixClassAverage_eq S w wS) u) v,
      ← mul_assoc, mul_inv_cancel₀ hw', one_mul]
  have avXa : ExactAdjoinable L ((a : ℝ) • matrixClassAverage X) := by
    rw [scaled X a wX ha]; exact indX
  have avEe : ExactAdjoinable L ((ew : ℝ) • matrixClassAverage E) := by
    rw [scaled E ew wE hew]; exact indE
  have hΛ : ExactAdjoinable L Λ := by
    rw [hΛdef, lam_eq_mul]
    exact (indE.mul avY).mul indE
  have symΛ : ∀ u v, Λ u v = Λ v u := lam_symm E symmY
  have nnΛ : ∀ u v, 0 ≤ Λ u v := lam_nonneg E nnY
  have psdΛ : Λ.PosSemidef := lam_posSemidef E psdY
  have congΛ : ∀ u v v', E.r v v' → Λ u v = Λ u v' := fun u v v' h => lam_congr_right E Y h
  intro CF he
  -- the constants
  have hc₀ : Λ c₀ c₀ ≠ 0 := by
    intro h0
    have hrow : ∀ b, Λ c₀ b = 0 := fun b => psd_eq_zero_of_diag psdΛ h0 b
    have hcard := CF.fibre (fun _ => false)
    have hempty : IsEmpty {a // Λ c₀ a ≠ 0 ∧ CF.φ a = fun _ => false} :=
      ⟨fun x => x.2.1 (hrow x.1)⟩
    rw [Fintype.card_eq_zero] at hcard
    exact CF.t_pos.ne' hcard.symm
  -- the constants
  set c : ℝ := CF.c with hcdef
  have hcpos : 0 < c := CF.c_pos
  have hcc : Λ c₀ c₀ = c := by
    rw [CF.form c₀ c₀ hc₀ hc₀, PlanarHom.Boolean.tensor_diag, mul_one]
  have diag_le : ∀ u, Λ u u ≤ c := by
    intro u
    by_cases hu : Λ u u = 0
    · rw [hu]; exact hcpos.le
    · rw [SymPlGH.Paper.IsingTest.realAdjoinable_diag_eq nonhard hΛ.real_adjoinable
        (fun a => nnΛ a a) hu hc₀, hcc]
  have le_c : ∀ u v, Λ u v ≤ c := by
    intro u v
    have hd := det_bound psdΛ u v
    have h1 := diag_le u
    have h2 := diag_le v
    have h3 := nnΛ u v
    have h4 := nnΛ u u
    have h5 := nnΛ v v
    nlinarith
  set t : ℕ := CF.t with htdef
  set w : ℕ := t * L.order with hwdef
  have htpos : 0 < t := CF.t_pos
  have hmpos : 0 < L.order := L.order_pos
  have hwpos : 0 < w := Nat.mul_pos htpos hmpos
  -- an algebraic number for `c`
  obtain ⟨Rc, -, readRc⟩ := hΛ
  have hγc : SymPlGH.Bridge.qbarComplexEmbedding (Rc c₀ c₀) = ((c : ℝ) : ℂ) := by
    rw [readRc, hcc]
  set sT : ℝ := (c * w ^ 2)⁻¹ with hsT
  set sF : ℝ := ((w : ℝ) ^ 4 * a * ew ^ 5 * c ^ 8 * t ^ 2)⁻¹ with hsF
  set s3 : ℝ := ((w : ℝ) ^ 3)⁻¹ with hs3
  have gT : SymPlGH.Bridge.qbarComplexEmbedding ((Rc c₀ c₀ * w ^ 2)⁻¹) = ((sT : ℝ) : ℂ) := by
    rw [map_inv₀, map_mul, hγc, map_pow, map_natCast, hsT]; push_cast; ring
  have gF : SymPlGH.Bridge.qbarComplexEmbedding (((w : Qbar) ^ 4 * a * ew ^ 5 * Rc c₀ c₀ ^ 8 * t ^ 2)⁻¹) =
      ((sF : ℝ) : ℂ) := by
    rw [map_inv₀, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, hγc,
      map_natCast, map_natCast, map_natCast, map_natCast, hsF]
    push_cast; ring
  have g3 : SymPlGH.Bridge.qbarComplexEmbedding (((w : Qbar) ^ 3)⁻¹) = ((s3 : ℝ) : ℂ) := by
    rw [map_inv₀, map_pow, map_natCast, hs3]; push_cast; ring
  have gc : SymPlGH.Bridge.qbarComplexEmbedding (Rc c₀ c₀)⁻¹ = ((c⁻¹ : ℝ) : ℂ) := by
    rw [map_inv₀, hγc]; push_cast; ring
  -- the insertable list
  let Kd : Matrix (Fin L.order) (Fin L.order) ℝ := fun u v => if Λ u v ≠ 0 then 1 else 0
  let Tw : Matrix (Fin L.order) (Fin L.order) ℝ := fun u v => if c⁻¹ * Λ u v = 1 then 1 else 0
  let J : Matrix (Fin L.order) (Fin L.order) ℝ :=
    fun u v => if realDiam L.core (1 : Matrix (Fin L.order) (Fin L.order) ℝ) u v ≠ 0 then 1 else 0
  let I₁ : Matrix (Fin L.order) (Fin L.order) ℝ := 1
  let Ts : Fin 8 → Matrix (Fin L.order) (Fin L.order) ℝ :=
    ![Λ, Kd, Tw, J, fun u v => sT * I₁ u v, fun u v => sF * I₁ u v, fun u v => s3 * I₁ u v,
      fun u v => 0 * I₁ u v]
  have hΛ' : ExactAdjoinable L Λ := by
    rw [hΛdef, lam_eq_mul]
    exact (indE.mul avY).mul indE
  have hJval : ∀ u v, J u v = 1 := by
    intro u v
    simp only [J]
    rw [if_pos]
    rw [Chart.realDiam_one_apply, Fintype.card_fin]
    exact_mod_cast L.order_pos.ne'
  have avT : ∀ i, ExactAdjoinable L (Ts i) := by
    intro i
    fin_cases i
    · exact hΛ'
    · exact hΛ'.supp
    · exact (hΛ'.smul _ c⁻¹ gc).twin (fun u v => mul_nonneg (inv_nonneg.mpr hcpos.le) (nnΛ u v))
        (fun u v => by rw [inv_mul_le_iff₀ hcpos, mul_one]; exact le_c u v)
    · exact ((classIdentity_exact (L := L)).diam (fun u v => by
        rw [Matrix.one_apply, Matrix.one_apply]; simp only [eq_comm])).supp
    · exact (classIdentity_exact (L := L)).smul _ sT gT
    · exact (classIdentity_exact (L := L)).smul _ sF gF
    · exact (classIdentity_exact (L := L)).smul _ s3 g3
    · exact (classIdentity_exact (L := L)).smul 0 0 (by simp)
  obtain ⟨F₀, b, M₀, charge, k, acc₀, reads₀, chg⟩ :=
    exists_labelKit P L.core hH (ExactAdjoinable L) (levelAccess_exactAdjoinable L) X a ew wX wE ha
      hew avX avE avXa avEe Ts avT
  -- the conjugation-closed field
  let F := F₀.conjugateExtension
  let φ := F₀.conjugateExtensionMap
  have hφ : ∀ z, F.complexEmbedding (φ z) = F₀.complexEmbedding z :=
    Channel.conjugateExtensionMap_complex F₀
  let M : Fin b → Matrix (Fin L.order) (Fin L.order) F.K := fun l u v => φ (M₀ l u v)
  have acc : BinaryPaletteAccessU P F M charge := by
    obtain ⟨query⟩ := acc₀
    exact ⟨query.comp (PlanarHom.Complexity.MixedCode.promiseFieldMapStructuredFiniteQuery
      undirectedPromise F₀.planarHomBasis F.planarHomBasis φ M₀ charge)⟩
  have reads : k.Reads F.complexEmbedding L.core X E Ts M :=
    { one := fun u v => by simp only [M, reads₀.one u v]; split_ifs <;> simp
      hp := fun u v => by simp only [M, hφ]; exact reads₀.hp u v
      hm := fun u v => by simp only [M, hφ]; exact reads₀.hm u v
      avX := fun u v => by simp only [M, hφ]; exact reads₀.avX u v
      avE := fun u v => by simp only [M, hφ]; exact reads₀.avE u v
      indX := fun u v => by simp only [M, hφ]; exact reads₀.indX u v
      indE := fun u v => by simp only [M, hφ]; exact reads₀.indE u v
      lab := fun i u v => by simp only [M, hφ]; exact reads₀.lab i u v }
  have hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F := Channel.conj_mem_coeffField_conjugateExtension F₀
  have ceInj : Function.Injective F.complexEmbedding := F.complexEmbedding.injective
  have rd : ∀ i u v, F.complexEmbedding (M (k.lab i) u v) = ((Ts i u v : ℝ) : ℂ) := reads.lab
  -- the exact labels
  have labK : ∀ u v, M (k.lab 1) u v = if Λ u v ≠ 0 then 1 else 0 := by
    intro u v
    apply ceInj
    rw [rd 1 u v]
    simp only [Ts, Kd, Matrix.cons_val_one, Matrix.head_cons]
    by_cases h : Λ u v = 0 <;> simp [h]
  have labTw : ∀ u v, M (k.lab 2) u v = if c⁻¹ * Λ u v = 1 then 1 else 0 := by
    intro u v
    apply ceInj
    rw [rd 2 u v]
    simp only [Ts, Tw, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    split_ifs <;> simp
  have labJ : ∀ u v, M (k.lab 3) u v = 1 := by
    intro u v
    apply ceInj
    rw [rd 3 u v, map_one]
    simp only [Ts, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, hJval]
    simp
  have labZ : ∀ u v, M (k.lab 7) u v = 0 := by
    intro u v
    apply ceInj
    rw [rd 7 u v, map_zero]
    simp [Ts]
  have ceΛ : ∀ u v, F.complexEmbedding (M (k.lab 0) u v) = ((Λ u v : ℝ) : ℂ) := by
    intro u v
    rw [rd 0 u v]
    simp [Ts]
  have ceT : ∀ u, F.complexEmbedding (M (k.lab 4) u u) = ((sT : ℝ) : ℂ) := by
    intro u
    rw [rd 4 u u]
    simp [Ts, I₁]
  have ceF : ∀ u, F.complexEmbedding (M (k.lab 5) u u) = ((sF : ℝ) : ℂ) := by
    intro u
    rw [rd 5 u u]
    simp [Ts, I₁]
  have ce3 : ∀ u, F.complexEmbedding (M (k.lab 6) u u) = ((s3 : ℝ) : ℂ) := by
    intro u
    rw [rd 6 u u]
    simp [Ts, I₁]
  -- the blocks
  let blk : Fin L.order → Bool := fun y => decide (Λ c₀ y ≠ 0)
  have blk_iff : ∀ y, blk y = true ↔ Λ c₀ y ≠ 0 := fun y => by simp [blk]
  have blkc₀ : blk c₀ = true := (blk_iff c₀).mpr hc₀
  have zeroΛ : ∀ u v, blk u ≠ blk v → Λ u v = 0 := by
    intro u v huv
    refine lam_eq_zero_of_block CF symΛ fun heq => huv ?_
    simp only [blk]
    rw [decide_eq_decide]
    exact Iff.of_eq heq
  have zeroM : ∀ u v, blk u ≠ blk v → M (k.lab 0) u v = 0 := by
    intro u v huv
    apply ceInj
    rw [ceΛ, zeroΛ u v huv, map_zero, Complex.ofReal_zero]
  have zeroTw : ∀ u v, blk u ≠ blk v → M (k.lab 2) u v = 0 := by
    intro u v huv
    rw [labTw, zeroΛ u v huv, mul_zero, if_neg zero_ne_one]
  -- the cable setting
  let colour : Fin (Fintype.card (Fin 2 → Fin L.order)) ≃ (Fin 2 → Fin L.order) :=
    (Fintype.equivFin _).symm
  let Sub := {x : Fin (Fintype.card (Fin 2 → Fin L.order)) //
    (fun y : Bool × Unit => y) ((fun x => (blk (colour x 0), (fun _ : Fin L.order => ()) (colour x 1))) x) =
      (blk c₀, (fun _ : Fin L.order => ()) c₀)}
  have memSub : ∀ s : Sub, Λ c₀ (colour s.1 0) ≠ 0 := by
    intro s
    have h : blk (colour s.1 0) = blk c₀ := congrArg Prod.fst s.2
    exact (blk_iff _).mp (h.trans blkc₀)
  have fib : ∀ z, Fintype.card {i : Fin (Fintype.card Sub) //
      CF.φ (colour ((Fintype.equivFin Sub).symm i).1 0) = z} = w := by
    intro z
    have e1 : {i : Fin (Fintype.card Sub) // CF.φ (colour ((Fintype.equivFin Sub).symm i).1 0) = z} ≃
        {s : Sub // CF.φ (colour s.1 0) = z} :=
      Equiv.subtypeEquiv (Fintype.equivFin Sub).symm (fun i => Iff.rfl)
    have e2 : {s : Sub // CF.φ (colour s.1 0) = z} ≃
        {a // Λ c₀ a ≠ 0 ∧ CF.φ a = z} × Fin L.order :=
      { toFun := fun s => (⟨colour s.1.1 0, memSub s.1, s.2⟩, colour s.1.1 1)
        invFun := fun p => ⟨⟨colour.symm ![p.1.1, p.2], by
            simp only [Equiv.apply_symm_apply, Matrix.cons_val_zero, Prod.mk.injEq, and_true, blkc₀]
            exact (blk_iff _).mpr p.1.2.1⟩, by
            simp only [Equiv.apply_symm_apply, Matrix.cons_val_zero]
            exact p.1.2.2⟩
        left_inv := fun s => by
          apply Subtype.ext; apply Subtype.ext
          apply colour.injective
          rw [Equiv.apply_symm_apply]
          funext i; fin_cases i <;> rfl
        right_inv := fun p => by
          simp only [Equiv.apply_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons] }
    rw [Fintype.card_congr e1, Fintype.card_congr e2, Fintype.card_prod, CF.fibre z,
      Fintype.card_fin]
  let S : CableSettingRow P F CF.e :=
    { C := Fin L.order
      B₀ := Bool
      B₁ := Unit
      nb := b
      M := M
      charge := charge
      access := acc
      tie := k.one
      bt₀ := k.lab 1
      bt₁ := k.lab 3
      bridge := k.one
      blockOf₀ := blk
      blockOf₁ := fun _ => ()
      tieId := by
        ext u v
        rw [reads.one u v]
        by_cases h : u = v
        · subst h
          simp
        · rw [if_neg h]; simp [Matrix.one_apply, h]
      bridgeRead := fun x y => by
        rw [reads.one x y]
        by_cases h : x = y <;> simp [h]
      zero₀ := chg.lab 1
      zero₁ := chg.lab 3
      bridgeZero := chg.one
      c₀ := c₀
      c₁ := c₀
      hbt₀ := fun y => by
        rw [labK, blkc₀]
        by_cases hy : Λ c₀ y ≠ 0
        · rw [if_pos hy, if_pos ((blk_iff y).mpr hy).symm]
        · rw [if_neg hy, if_neg]
          intro h
          exact hy ((blk_iff y).mp h.symm)
      hbt₁ := fun y => by rw [labJ, if_pos rfl]
      D := Fintype.card (Fin 2 → Fin L.order)
      colour := colour
      d' := Fintype.card Sub
      emb := (Fintype.equivFin Sub).symm
      κ := fun i => CF.φ (colour ((Fintype.equivFin Sub).symm i).1 0)
      w := w
      fib := fib
      hw := by
        have : (w : F.K) = algebraMap ℚ F.K (w : ℚ) := by simp
        rw [this]
        exact (map_ne_zero _).mpr (by exact_mod_cast hwpos.ne') }
  -- facts on the component
  have memEmb : ∀ i : Fin S.d', Λ c₀ (colour (S.emb i).val 0) ≠ 0 := fun i => memSub _
  have twComp : ∀ u v, Λ c₀ u ≠ 0 → Λ c₀ v ≠ 0 → (c⁻¹ * Λ u v = 1 ↔ CF.φ u = CF.φ v) := by
    intro u v hu hv
    rw [CF.form u v hu hv, ← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
    exact isingTensor_eq_one_iff CF.ρ_pos CF.ρ_lt_one _ _
  have getD_ofFn : ∀ {n : ℕ} (f : Fin n → Cube CF.e) (j : Fin n),
      (List.ofFn f).getD j cube0 = f j := by
    intro n f j
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp
  have ceTw : ∀ u v, F.complexEmbedding (M (k.lab 2) u v) = if c⁻¹ * Λ u v = 1 then 1 else 0 := by
    intro u v
    rw [labTw]
    split_ifs <;> simp
  -- the atoms
  let TT : Cycles.Tensor CF.e := fun l =>
    if l.length = 2 then ((tensor CF.ρ (l.getD 0 cube0) (l.getD 1 cube0) : ℝ) : ℂ) else 0
  let fT : Cycles.Tensor CF.e := fTensor CF.ρ
  let pal : ℕ → Set (Cycles.Tensor CF.e) := fun n => if n = 2 then {TT} else if n = 4 then {fT} else ∅
  have liftT : Nonempty (LiftedAtomRow S 2 TT) := by
    let gT := widen2 (k.lab 3) (loop (edge (k.lab 0)) 0 (k.lab 4))
    have valT : ∀ x : Fin 2 → Fin S.D,
        gT.value S.M (fun q => strandPins S.colour false x (Fin.cast (show 2 * 2 = 3 + 1 by norm_num).symm q)) =
          M (k.lab 0) (colour (x 0) 0) (colour (x 1) 0) * M (k.lab 4) (colour (x 0) 0) (colour (x 0) 0) := by
      intro x
      rw [widen2_value S.M labJ, loop_value, edge_value]
      rfl
    refine liftedAtomRow_of_gadget S (show 2 * 2 = 3 + 1 by norm_num) TT gT
      (widen2_linked _ _ (loop_linked _ _ _ (edge_linked _)))
      (widen2_tallied S.charge (chg.lab 3) _ (loop_tallied_zero S.charge (chg.lab 4) _ _
        (edge_tallied_zero S.charge (chg.lab 0)))) chg.one ?_ ?_ ?_
    · rintro x ⟨p, p', hp⟩
      rw [valT]
      have hd : blk (colour (x 0) 0) ≠ blk (colour (x 1) 0) := by
        fin_cases p <;> fin_cases p' <;> first | exact absurd rfl hp | exact hp | exact Ne.symm hp
      rw [zeroM _ _ hd, zero_mul]
    · rintro x ⟨p, p', hp⟩
      exact absurd rfl hp
    · intro y
      rw [valT, map_mul, ceΛ, ceT, CF.form _ _ (memEmb (y 0)) (memEmb (y 1))]
      simp only [TT, List.length_ofFn, if_true, getD_ofFn]
      change _ = ((w : ℂ)⁻¹) ^ 2 * ((tensor CF.ρ (CF.φ (colour (S.emb (y 0)).val 0))
        (CF.φ (colour (S.emb (y 1)).val 0)) : ℝ) : ℂ)
      rw [hsT]
      have hw0 : (w : ℝ) ≠ 0 := by exact_mod_cast hwpos.ne'
      push_cast
      field_simp
      exact mul_comm _ _
  have lift3 : Nonempty (LiftedAtomRow S 3 eq3) := by
    let g3 := widen3 (k.lab 3) (loop (eqPath (k.lab 2)) 0 (k.lab 6))
    have val3 : ∀ x : Fin 3 → Fin S.D,
        g3.value S.M (fun q => strandPins S.colour false x (Fin.cast (show 3 * 2 = 5 + 1 by norm_num).symm q)) =
          M (k.lab 2) (colour (x 1) 0) (colour (x 2) 0) * M (k.lab 2) (colour (x 0) 0) (colour (x 1) 0) *
            M (k.lab 6) (colour (x 0) 0) (colour (x 0) 0) := by
      intro x
      rw [widen3_value S.M labJ, loop_value, eqPath_value]
      rfl
    refine liftedAtomRow_of_gadget S (show 3 * 2 = 5 + 1 by norm_num) eq3 g3
      (widen3_linked _ _ (loop_linked _ _ _ (eqPath_linked _)))
      (widen3_tallied S.charge (chg.lab 3) _ (loop_tallied_zero S.charge (chg.lab 6) _ _
        (eqPath_tallied S.charge (chg.lab 2)))) chg.one ?_ ?_ ?_
    · rintro x ⟨p, p', hp⟩
      rw [val3]
      by_cases h01 : blk (colour (x 0) 0) = blk (colour (x 1) 0)
      · have h12 : blk (colour (x 1) 0) ≠ blk (colour (x 2) 0) := by
          intro h12
          have e : ∀ i : Fin 3, blk (colour (x i) 0) = blk (colour (x 0) 0) := by
            intro i
            fin_cases i
            · rfl
            · exact h01.symm
            · exact (h01.trans h12).symm
          exact hp ((e p).trans (e p').symm)
        rw [zeroTw _ _ h12, zero_mul, zero_mul]
      · rw [zeroTw _ _ h01, mul_zero, zero_mul]
    · rintro x ⟨p, p', hp⟩
      exact absurd rfl hp
    · intro y
      rw [val3, map_mul, map_mul, ceTw, ceTw, ce3]
      simp only [twComp _ _ (memEmb (y 1)) (memEmb (y 2)), twComp _ _ (memEmb (y 0)) (memEmb (y 1))]
      simp only [eq3, getD_ofFn]
      change _ = ((w : ℂ)⁻¹) ^ 3 * (if CF.φ (colour (S.emb (y 0)).val 0) = CF.φ (colour (S.emb (y 1)).val 0) ∧
        CF.φ (colour (S.emb (y 1)).val 0) = CF.φ (colour (S.emb (y 2)).val 0) then 1 else 0)
      rw [hs3]
      push_cast
      by_cases h1 : CF.φ (colour (S.emb (y 0)).val 0) = CF.φ (colour (S.emb (y 1)).val 0)
      · by_cases h2 : CF.φ (colour (S.emb (y 1)).val 0) = CF.φ (colour (S.emb (y 2)).val 0)
        · rw [if_pos h2, if_pos h1, if_pos ⟨h1, h2⟩]
          ring
        · rw [if_neg h2, if_neg (not_and_of_not_right _ h2)]
          ring
      · rw [if_neg h1, if_neg (not_and_of_not_left _ h1)]
        ring
  have liftZ : Nonempty (LiftedAtomRow S 2 (fun _ => 0)) := by
    let gZ := widen2 (k.lab 3) (edge (k.lab 7))
    have valZ : ∀ x : Fin 2 → Fin S.D,
        gZ.value S.M (fun q => strandPins S.colour false x (Fin.cast (show 2 * 2 = 3 + 1 by norm_num).symm q)) =
          0 := by
      intro x
      rw [widen2_value S.M labJ, edge_value]
      exact labZ _ _
    refine liftedAtomRow_of_gadget S (show 2 * 2 = 3 + 1 by norm_num) (fun _ => 0) gZ
      (widen2_linked _ _ (edge_linked _))
      (widen2_tallied S.charge (chg.lab 3) _ (edge_tallied_zero S.charge (chg.lab 7))) chg.one ?_ ?_ ?_
    · intro x _
      exact valZ x
    · intro x _
      exact valZ x
    · intro y
      rw [valZ, map_zero, mul_zero]
  have liftI : Nonempty (LiftedIdentityRow S) := by
    let gI := rot (widen2 (k.lab 3) (edge (k.lab 2)))
    have valI : ∀ x : Fin 2 → Fin S.D,
        gI.value S.M (fun q => strandPins S.colour true x (Fin.cast (show 2 * 2 = 3 + 1 by norm_num) q)) =
          M (k.lab 2) (colour (x 0) 0) (colour (x 1) 0) := by
      intro x
      rw [rot_widen2_value S.M labJ, edge_value]
      rfl
    refine liftedIdentityRow_of_gadget S gI (rot_linked _ (widen2_linked _ _ (edge_linked _)))
      (rot_tallied_zero S.charge _ (widen2_tallied S.charge (chg.lab 3) _
        (edge_tallied_zero S.charge (chg.lab 2)))) chg.one ?_ ?_ ?_
    · rintro x ⟨p, p', hp⟩
      rw [valI]
      have hd : blk (colour (x 0) 0) ≠ blk (colour (x 1) 0) := by
        fin_cases p <;> fin_cases p' <;> first | exact absurd rfl hp | exact hp | exact Ne.symm hp
      exact zeroTw _ _ hd
    · rintro x ⟨p, p', hp⟩
      exact absurd rfl hp
    · intro y
      rw [valI, labTw]
      have := twComp _ _ (memEmb (y 0)) (memEmb (y 1))
      change _ = if CF.φ (colour (S.emb (y 0)).val 0) = CF.φ (colour (S.emb (y 1)).val 0) then 1 else 0
      by_cases h : CF.φ (colour (S.emb (y 0)).val 0) = CF.φ (colour (S.emb (y 1)).val 0)
      · rw [if_pos (this.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (this.mp h')), if_neg h]
  have sat' : a * ew = Fintype.card (Fin L.order) := by rw [Fintype.card_fin]; exact sat
  have wE' : ∀ i, (Finset.univ.filter (E.r i)).card = ew := fun i => by
    have := wE i
    simpa [matrixAverageClass] using this
  set K : ℂ := (ew : ℂ) ^ 2 * a * ew with hK
  have ceSpokes : ∀ z : Fin 4 → Fin L.order,
      F.complexEmbedding ((spokes4 (fun _ => k.lab 0) (crossCore k)).value M z) =
        K * ((ew : ℂ) * ∑ y, ((Λ (z 0) y : ℂ) * (Λ y (z 2) : ℂ))) *
          ((ew : ℂ) * ∑ y, ((Λ (z 1) y : ℂ) * (Λ y (z 3) : ℂ))) := by
    intro z
    rw [spokes4_value]
    simp only [map_sum, map_mul, ceΛ, crossCore_value hH X F.complexEmbedding core_symm_apply Ts M k reads,
      projectedSquare_eq hH X a ew wX wE sat' incl, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    exact corners_sum E ew wE' Λ symΛ congΛ K z
  have liftF : Nonempty (LiftedAtomRow S 4 fT) := by
    let gF := widen4 (k.lab 3) (loop (rim (k.lab 0) (spokes4 (fun _ => k.lab 0) (crossCore k))) 0 (k.lab 5))
    have valF : ∀ x : Fin 4 → Fin S.D,
        gF.value S.M (fun q => strandPins S.colour false x (Fin.cast (show 4 * 2 = 7 + 1 by norm_num).symm q)) =
          (spokes4 (fun _ => k.lab 0) (crossCore k)).value M
              ![colour (x 0) 0, colour (x 1) 0, colour (x 2) 0, colour (x 3) 0] *
            M (k.lab 0) (colour (x 0) 0) (colour (x 1) 0) * M (k.lab 0) (colour (x 1) 0) (colour (x 2) 0) *
            M (k.lab 0) (colour (x 2) 0) (colour (x 3) 0) * M (k.lab 0) (colour (x 3) 0) (colour (x 0) 0) *
            M (k.lab 5) (colour (x 0) 0) (colour (x 0) 0) := by
      intro x
      rw [widen4_value S.M labJ, loop_value, rim_value]
      rfl
    refine liftedAtomRow_of_gadget S (show 4 * 2 = 7 + 1 by norm_num) fT gF
      (widen4_linked _ _ (loop_linked _ _ _ (rim_linked _ _ (spokes4_linked _ _
        (squareGadget_linked _ _ _ _ _)))))
      (widen4_tallied S.charge (chg.lab 3) _ (loop_tallied_zero S.charge (chg.lab 5) _ _
        (rim_tallied S.charge (chg.lab 0) _ (spokes4_tallied S.charge _ _
          (crossCore_tallied S.charge k chg) (fun _ => chg.lab 0))))) chg.one ?_ ?_ ?_
    · rintro x ⟨p, p', hp⟩
      rw [valF]
      by_cases h01 : blk (colour (x 0) 0) = blk (colour (x 1) 0)
      · by_cases h12 : blk (colour (x 1) 0) = blk (colour (x 2) 0)
        · have h23 : blk (colour (x 2) 0) ≠ blk (colour (x 3) 0) := by
            intro h23
            have e : ∀ i : Fin 4, blk (colour (x i) 0) = blk (colour (x 0) 0) := by
              intro i
              fin_cases i
              · rfl
              · exact h01.symm
              · exact (h01.trans h12).symm
              · exact ((h01.trans h12).trans h23).symm
            exact hp ((e p).trans (e p').symm)
          rw [zeroM _ _ h23]
          ring
        · rw [zeroM _ _ h12]
          ring
      · rw [zeroM _ _ h01]
        ring
    · rintro x ⟨p, p', hp⟩
      exact absurd rfl hp
    · intro y
      have hu : ∀ j, Λ c₀ (colour (S.emb (y j)).val 0) ≠ 0 := fun j => memEmb (y j)
      rw [valF]
      simp only [map_mul, ceSpokes, ceΛ, ceF, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      have sq02 := square_component CF (hu 0) (hu 2) symΛ
      have sq13 := square_component CF (hu 1) (hu 3) symΛ
      have cast02 : ∑ y', ((Λ (colour (S.emb (y 0)).val 0) y' : ℂ) * (Λ y' (colour (S.emb (y 2)).val 0) : ℂ)) =
          ((CF.c ^ 2 * CF.t * T2 CF.ρ (CF.φ (colour (S.emb (y 0)).val 0))
            (CF.φ (colour (S.emb (y 2)).val 0)) : ℝ) : ℂ) := by
        rw [← sq02]; push_cast; rfl
      have cast13 : ∑ y', ((Λ (colour (S.emb (y 1)).val 0) y' : ℂ) * (Λ y' (colour (S.emb (y 3)).val 0) : ℂ)) =
          ((CF.c ^ 2 * CF.t * T2 CF.ρ (CF.φ (colour (S.emb (y 1)).val 0))
            (CF.φ (colour (S.emb (y 3)).val 0)) : ℝ) : ℂ) := by
        rw [← sq13]; push_cast; rfl
      rw [cast02, cast13, CF.form _ _ (hu 0) (hu 1), CF.form _ _ (hu 1) (hu 2), CF.form _ _ (hu 2) (hu 3),
        CF.form _ _ (hu 3) (hu 0)]
      simp only [fT, fTensor, List.length_ofFn, if_true, getD_ofFn, fCube]
      change _ = ((w : ℂ)⁻¹) ^ 4 * (((T2 CF.ρ (CF.φ (colour (S.emb (y 0)).val 0)) (CF.φ (colour (S.emb (y 2)).val 0)) *
        T2 CF.ρ (CF.φ (colour (S.emb (y 1)).val 0)) (CF.φ (colour (S.emb (y 3)).val 0)) *
        tensor CF.ρ (CF.φ (colour (S.emb (y 0)).val 0)) (CF.φ (colour (S.emb (y 1)).val 0)) *
        tensor CF.ρ (CF.φ (colour (S.emb (y 1)).val 0)) (CF.φ (colour (S.emb (y 2)).val 0)) *
        tensor CF.ρ (CF.φ (colour (S.emb (y 2)).val 0)) (CF.φ (colour (S.emb (y 3)).val 0)) *
        tensor CF.ρ (CF.φ (colour (S.emb (y 3)).val 0)) (CF.φ (colour (S.emb (y 0)).val 0)) : ℝ) : ℂ))
      rw [hsF, hK]
      have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast hwpos.ne'
      have hc0 : (CF.c : ℂ) ≠ 0 := by exact_mod_cast CF.c_pos.ne'
      have ht0 : (CF.t : ℂ) ≠ 0 := by exact_mod_cast CF.t_pos.ne'
      have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha
      have he0 : (ew : ℂ) ≠ 0 := by exact_mod_cast hew
      push_cast
      field_simp
      ring
  -- the mirror images
  have T2_symm : ∀ x y : Cube CF.e, T2 CF.ρ x y = T2 CF.ρ y x := by
    intro x y
    unfold T2
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [PlanarHom.Boolean.tensor_symm CF.ρ x z, PlanarHom.Boolean.tensor_symm CF.ρ z y, mul_comm]
  have mirrorTT : (fun l => conj (TT l.reverse)) = TT := by
    funext l
    simp only [TT, List.length_reverse]
    split_ifs with hl
    · match l, hl with
      | [x, y], _ =>
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.getD_cons_zero, List.getD_cons_succ, Complex.conj_ofReal]
        rw [PlanarHom.Boolean.tensor_symm]
    · simp
  have hget : ∀ a₀ a₁ a₂ a₃ : Cube CF.e,
      (fun j : Fin 4 => [a₀, a₁, a₂, a₃].getD j cube0) = ![a₀, a₁, a₂, a₃] := by
    intro a₀ a₁ a₂ a₃
    funext j
    fin_cases j <;> rfl
  have mirrorfT : (fun l => conj (fT l.reverse)) = fT := by
    funext l
    simp only [fT, fTensor, List.length_reverse]
    split_ifs with hl
    · match l, hl with
      | [x₀, x₁, x₂, x₃], _ =>
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.singleton_append, Complex.conj_ofReal]
        rw [hget, hget]
        simp only [fCube, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        congr 1
        rw [T2_symm x₃ x₁, T2_symm x₂ x₀, PlanarHom.Boolean.tensor_symm CF.ρ x₃ x₂,
          PlanarHom.Boolean.tensor_symm CF.ρ x₂ x₁, PlanarHom.Boolean.tensor_symm CF.ρ x₁ x₀,
          PlanarHom.Boolean.tensor_symm CF.ρ x₀ x₃]
        ring
    · simp
  have atomsN : ∀ {n : ℕ} {f : Cycles.Tensor CF.e}, AtomTensor pal n f → Nonempty (LiftedAtomRow S n f) := by
    intro n f hf
    rcases hf with hmem | ⟨f₀, hf₀, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases h2 : n = 2
      · subst h2
        have : f = TT := by simpa [pal] using hmem
        subst this
        exact liftT
      · by_cases h4 : n = 4
        · subst h4
          have : f = fT := by simpa [pal] using hmem
          subst this
          exact liftF
        · simp [pal, h2, h4] at hmem
    · by_cases h2 : n = 2
      · subst h2
        have : f₀ = TT := by simpa [pal] using hf₀
        subst this
        rw [mirrorTT]
        exact liftT
      · by_cases h4 : n = 4
        · subst h4
          have : f₀ = fT := by simpa [pal] using hf₀
          subst this
          rw [mirrorfT]
          exact liftF
        · simp [pal, h2, h4] at hf₀
    · exact lift3
    · exact liftZ
  have access : AtomAccess P F pal (Fintype.equivFin (Cube CF.e)).symm :=
    atomAccess_of_liftedRow SymPlGH.MixedRootedPair.pair_cable_cofacial
      SymPlGH.MixedRootedPair.pair_glue_cofacial S pal
      (fun hf => Classical.choice (atomsN hf)) (Classical.choice liftI) _
  -- the values lie in the coefficient field
  have tensor_mem : ∀ x y : Cube CF.e, ((tensor CF.ρ x y : ℝ) : ℂ) ∈ coeffField F := by
    intro x y
    have pick : ∀ z : Cube CF.e, ∃ u, Λ c₀ u ≠ 0 ∧ CF.φ u = z := by
      intro z
      have hpos : 0 < Fintype.card {a // Λ c₀ a ≠ 0 ∧ CF.φ a = z} := by rw [CF.fibre z]; exact CF.t_pos
      obtain ⟨⟨u, hu⟩⟩ := Fintype.card_pos_iff.mp hpos
      exact ⟨u, hu⟩
    obtain ⟨u, hu, rfl⟩ := pick x
    obtain ⟨v, hv, rfl⟩ := pick y
    refine ⟨M (k.lab 0) u v / M (k.lab 0) c₀ c₀, ?_⟩
    rw [map_div₀, ceΛ, ceΛ, CF.form u v hu hv, hcc]
    push_cast
    field_simp
    simp only [hcdef]
    ring
  have hpal : ∀ {n : ℕ} {f : Cycles.Tensor CF.e}, f ∈ pal n → ∀ l : List (Cube CF.e), l.length = n →
      f l ∈ coeffField F := by
    intro n f hf l hl
    by_cases h2 : n = 2
    · subst h2
      have : f = TT := by simpa [pal] using hf
      subst this
      simp only [TT, hl, if_true]
      exact tensor_mem _ _
    · by_cases h4 : n = 4
      · subst h4
        have : f = fT := by simpa [pal] using hf
        subst this
        simp only [fT, fTensor, hl, if_true, fCube, T2]
        push_cast
        refine Subfield.mul_mem _ (Subfield.mul_mem _ (Subfield.mul_mem _ (Subfield.mul_mem _
          (Subfield.mul_mem _ ?_ ?_) (tensor_mem _ _)) (tensor_mem _ _)) (tensor_mem _ _)) (tensor_mem _ _)
        · exact Subfield.sum_mem _ fun z _ => Subfield.mul_mem _ (tensor_mem _ _) (tensor_mem _ _)
        · exact Subfield.sum_mem _ fun z _ => Subfield.mul_mem _ (tensor_mem _ _) (tensor_mem _ _)
      · simp [pal, h2, h4] at hf
  -- the strict Ising interaction
  choose A hA using fun x y => tensor_mem x y
  have hTT : TT ∈ pal 2 := by simp [pal]
  have member : (Matrix.of fun x y => A x y) ∈ frameZero F pal :=
    mem_frameZero_of_genPal (GenPal.atom hTT) fun x y => by
      simp only [TT, Matrix.of_apply, hA]
      simp
  obtain ⟨m', grp, hmg⟩ := prodMG_of_atomAccess nonhard he F hS pal _ access hpal _ member CF.ρ
    (fun i => ⟨CF.ρ_pos i, CF.ρ_lt_one i⟩) (fun x y => by rw [Matrix.of_apply, hA])
  have hfT : fT ∈ pal (3 + 1) := by simp [pal]
  have hnz : ∃ x : Fin (3 + 1) → Cube CF.e, fT (List.ofFn x) ≠ 0 := by
    refine ⟨fun _ => cube0, ?_⟩
    simp only [fT, fTensor, List.length_ofFn, if_true, ne_eq, Complex.ofReal_eq_zero]
    unfold fCube T2
    have hp : ∀ x y : Cube CF.e, 0 < tensor CF.ρ x y := fun x y =>
      PlanarHom.Boolean.tensor_pos CF.ρ_pos x y
    have hs : ∀ x y : Cube CF.e, 0 < ∑ z, tensor CF.ρ x z * tensor CF.ρ z y := fun x y =>
      Finset.sum_pos (fun z _ => mul_pos (hp _ _) (hp _ _)) Finset.univ_nonempty
    exact (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (hs _ _) (hs _ _)) (hp _ _)) (hp _ _)) (hp _ _))
      (hp _ _)).ne'
  exact not_prodMG_fTensor he CF.ρ (fun i => ⟨CF.ρ_pos i, CF.ρ_lt_one i⟩) grp (hmg hfT hnz)

/-- **The crossing test for positive semidefinite `Y`** (Lemma 32.5, first clause): every
component of `L` has rank at most one, that is, `L(k, l)² = L(k, k) L(l, l)` at every nonzero
entry of `L`. -/
theorem rankOne_psd (nonhard : ¬ IsTuringHard P) (L : OrdLift P)
    (X : Setoid (Fin L.order)) (a e : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual L.core (core_isHadamard (L := L)) X) e)
    (sat : a * e = L.order) (incl : X ≤ hadamardColumnDual L.core (core_isHadamard (L := L)) X)
    (indX : ExactAdjoinable L (fun u v : Fin L.order => if X.r u v then (1 : ℝ) else 0))
    (Y : Matrix (Fin L.order) (Fin L.order) ℝ) (avY : ExactAdjoinable L Y) (symmY : Y.IsSymm)
    (nnY : ∀ u v, 0 ≤ Y u v) (psd : Y.PosSemidef) :
    ∀ z z', outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z z' ≠ 0 →
      outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z z' *
          outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z' z =
        outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z z *
          outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z' z' := by
  intro z z' hzz'
  have hH := core_isHadamard (L := L)
  let E := hadamardColumnDual L.core hH X
  let Λ := lam E Y
  change Λ z z' ≠ 0 at hzz'
  change Λ z z' * Λ z' z = Λ z z * Λ z' z'
  have indE := exactAdjoinable_annihilatorIndicator X a wX indX
  have hΛ : ExactAdjoinable L Λ := by
    show ExactAdjoinable L (lam E Y)
    rw [lam_eq_mul]
    exact (indE.mul avY).mul indE
  have psdΛ : Λ.PosSemidef := lam_posSemidef E psd
  have nnΛ : ∀ u v, 0 ≤ Λ u v := lam_nonneg E nnY
  have symΛ : ∀ u v, Λ u v = Λ v u := lam_symm E symmY
  have hzz : Λ z z ≠ 0 := fun h0 => hzz' (psd_eq_zero_of_diag psdΛ h0 z')
  obtain ⟨CF⟩ := componentForm_of_exactAdjoinable nonhard hΛ nnΛ psdΛ z hzz
  rcases Nat.eq_zero_or_pos CF.e with he | he
  · have hz' : Λ z z' ≠ 0 := hzz'
    have hz'z' : Λ z' z' ≠ 0 := by
      intro h0
      exact hzz' ((symΛ z z').trans (psd_eq_zero_of_diag psdΛ h0 z))
    have one : ∀ x y : Cube CF.e, tensor CF.ρ x y = 1 := by
      intro x y
      haveI : IsEmpty (Fin CF.e) := by rw [he]; infer_instance
      simp [PlanarHom.Boolean.tensor]
    rw [CF.form z z' hzz hz', CF.form z' z hz' hzz, CF.form z z hzz hzz, CF.form z' z' hz' hz', one, one,
      one, one]
  · exact (false_of_component nonhard L X a e wX wE sat incl indX Y avY symmY nnY psd z CF he).elim

/-- **Lemma 32.5 (the crossing test)**, printed proof. Suppose that the problem of `P` is not
#P-hard and that the quotient wire of `ann(X)` has a crossing: `X` is a saturated partition of the
indices (parts of `a` indices, the parts of `ann(X)` of `e` indices, `a e = m`) that refines
`ann(X)`, and the indicator of `X` is insertable. Let `Y` be an insertable symmetric matrix on
indices with nonnegative entries, and let `A(k, l) = ∑_{a ∈ k} ∑_{a' ∈ l} Y(a, a')` on the parts of
`ann(X)`. Then every component of `A` whose support is not bipartite has rank at most one; and if
`Y` is positive semidefinite, every component of `A` has rank at most one, that is,
`A(k, l)² = A(k, k) A(l, l)` at every nonzero entry of `A`. -/
theorem crossingTest_insertable_printed_core (P : SymPlGH.GHStatement.Presentation q)
    (nonhard : ¬ IsTuringHard P) (L : OrdLift P)
    (X : Setoid (Fin L.order)) (a e : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual L.core (core_isHadamard (L := L)) X) e)
    (sat : a * e = L.order) (incl : X ≤ hadamardColumnDual L.core (core_isHadamard (L := L)) X)
    (indX : ExactAdjoinable L (fun u v : Fin L.order => if X.r u v then (1 : ℝ) else 0))
    (Y : Matrix (Fin L.order) (Fin L.order) ℝ) (avY : ExactAdjoinable L Y) (symmY : Y.IsSymm)
    (nnY : ∀ u v, 0 ≤ Y u v) :
    (∀ root, ¬ IsBipartiteSymmetricSupportComponent
        (partSums (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y) root →
      (symmetricPrincipalSupportMatrix
        (partSums (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y) root).rank ≤ 1) ∧
    (Y.PosSemidef → ∀ z z',
      outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z z' ≠ 0 →
      outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z z' *
          outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z' z =
        outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z z *
          outerSumR (hadamardColumnDual L.core (core_isHadamard (L := L)) X) Y z' z') := by
  have hH := core_isHadamard (L := L)
  let E := hadamardColumnDual L.core hH X
  have indE := exactAdjoinable_annihilatorIndicator X a wX indX
  have indE' : ExactAdjoinable L (annInd E) := indE
  refine ⟨fun root nonbip => ?_, fun psd => rankOne_psd nonhard L X a e wX wE sat incl indX Y avY
    symmY nnY psd⟩
  refine nonPSD_of_square E Y symmY nnY ?_ root nonbip
  exact rankOne_psd nonhard L X a e wX wE sat incl indX (Y * annInd E * Y) ((avY.mul indE').mul avY)
    (square_isSymm E Y symmY) (square_nonneg E Y nnY) (square_posSemidef E Y symmY)

end Hard

end SymPlGH.Paper.CrossingTestPrinted

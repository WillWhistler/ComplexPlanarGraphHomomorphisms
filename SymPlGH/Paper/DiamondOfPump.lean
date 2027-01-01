module

public import SymPlGH.Paper.IsingTestAdjoinable
public import SymPlGH.Hardness.Ordinary.Chart.Saturation
public import SymPlGH.Hardness.Ordinary.Chart.Relations

/-!
# The diamond of a pump

At a sheet that is not hard, the diamond `◇(X)` of a pump `X` (a class actual
pump, `ClassActualPump`) is again a pump, and it has no zero row
(`diamond_isPump`). If `X` has no zero row, write `R` for the partition of the
indices into the classes of equal rows of `X` (`twinSetoid X`) and `C` for the
partition into the components of `X` (`supportRel X`, the components of the
graph of the nonzero entries); the annihilator of a partition is
`hadamardColumnDual` of the Hadamard factor `L.core`. Then:

* the classes of equal rows of `◇(X)` are the parts of the annihilator of `C`
  (`diamond_rowClasses`);
* if `R` is saturated, the components of `◇(X)` are the parts of the
  annihilator of `R` (`diamond_components`).

The second item rests on the Ising test for insertable matrices: the entries
of `X` are positive inside its components and zero between them. The third
compares kernels: an entry of the diamond of a positive semidefinite matrix
vanishes exactly when the corresponding ratio vector is in the kernel, the
kernel of `X` consists of the vectors whose sums over the row classes vanish,
which is the kernel of the averaging projection `P_R`; and at a saturated `R`
the diamond of `P_R` is `m` times the indicator of the annihilator of `R`
(`diamond_ne_zero_iff_dual_of_saturated`, a statement about any positive
semidefinite matrix with an invertible quotient by its row classes).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.FourCycle

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH SymPlGH.TwoSorted
  SymPlGH.Core SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart SymPlGH.Paper.IsingTest
open scoped BigOperators Matrix

section Generic

variable {C : Type} [Fintype C] [DecidableEq C]

omit [Fintype C] [DecidableEq C] in
/-- If the nonzero entries of a matrix are exactly the pairs related by an
equivalence `S`, then the components of the matrix are the classes of `S`. -/
theorem supportRel_eq_of_iff {R : Type} [Zero R] {M : Matrix C C R} (S : Setoid C)
    (h : ∀ a b, M a b ≠ 0 ↔ S.r a b) : supportRel M = S := by
  classical
  apply Setoid.ext
  intro a b
  change (SimpleGraph.fromRel fun a b => M a b ≠ 0).Reachable a b ↔ S.r a b
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact S.refl _
    | cons hadj _ ih =>
      rw [SimpleGraph.fromRel_adj] at hadj
      rcases hadj.2 with h1 | h1
      · exact S.trans ((h _ _).mp h1) ih
      · exact S.trans (S.symm ((h _ _).mp h1)) ih
  · intro hab
    by_cases hne : a = b
    · subst hne; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable
        ((SimpleGraph.fromRel_adj _ a b).mpr ⟨hne, Or.inl ((h a b).mpr hab)⟩)

variable (H : Matrix C C ℂ) (hadamard : H.IsHadamard)

/-- **The support of the diamond at a saturated partition of row classes.**
Let `S` be a positive semidefinite real matrix that factors as
`S = Q(part ·, part ·)` through an invertible `Q`, and let the partition by
the fibres of `part` (the classes of equal rows of `S`) be saturated. Then the
nonzero entries of the diamond of `S` are exactly the pairs related by the
annihilator of that partition. -/
theorem diamond_ne_zero_iff_dual_of_saturated {B : Type} [Fintype B] [DecidableEq B]
    (S : Matrix C C ℝ) (positive : S.PosSemidef)
    (Q : Matrix B B ℝ) (invertible : IsUnit Q) (part : C → B) (onto : Function.Surjective part)
    (pullback : S = Q.submatrix part part) {a : ℕ}
    (sat : IsSaturated H hadamard (Setoid.ker part) a) (i j : C) :
    realOppositeDiamond H S i j ≠ 0 ↔ (hadamardColumnDual H hadamard (Setoid.ker part)).r i j := by
  classical
  set R := Setoid.ker part with hR
  have a_pos : 0 < a := by rw [← sat.1 i]; exact card_class_pos R i
  have hclass : ∀ x, matrixAverageClass R x = Finset.univ.filter (fun y => part y = part x) := by
    intro x
    ext y
    simp only [mem_matrixAverageClass, Finset.mem_filter, Finset.mem_univ, true_and, hR,
      Setoid.ker]
    exact eq_comm
  constructor
  · intro live
    by_contra absent
    -- the dual has one width `b`, with `a * b = m`
    set b := (matrixAverageClass (hadamardColumnDual H hadamard R) i).card
    have widthY : ClassAverageWidth (hadamardColumnDual H hadamard R) b := fun k =>
      Nat.eq_of_mul_eq_mul_right a_pos ((sat.2 k).trans (sat.2 i).symm)
    have size : a * b = Fintype.card C := by rw [mul_comm]; exact sat.2 i
    -- the diamond of the averaging projection vanishes at `(i, j)`
    have hP := (dual_eq_of_available_uniform_widths H hadamard R
      (hadamardColumnDual H hadamard R) a b a_pos sat.1 widthY le_rfl size).2 i j
    rw [ite_eq_right absent] at hP
    have psdP := classAverage_posSemidef_of_width R a sat.1
    have kerP := (realOppositeDiamond_eq_zero_iff_mulVec H (matrixClassAverage R) psdP i j).mp hP
    -- so the sums over the row classes of the ratio vector vanish
    let w : C → ℂ := fun y => star (H y i) * H y j
    have sums : ∀ x, ∑ y ∈ Finset.univ.filter (fun y => part y = part x), w y = 0 := by
      intro x
      have e := congrFun kerP x
      have cast : (matrixClassAverage R).map Complex.ofRealHom =
          (matrixClassAverage R).map (algebraMap ℝ ℂ) := rfl
      rw [cast, matrixClassAverage_map_mulVec] at e
      have hcard : ((matrixAverageClass R x).card : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (card_class_pos R x).ne'
      have e' := (mul_eq_zero.mp e).resolve_left (inv_ne_zero hcard)
      rw [hclass x] at e'
      exact e'
    -- hence the ratio vector is in the kernel of `S`
    apply live
    rw [realOppositeDiamond_eq_zero_iff_mulVec H S positive i j]
    funext x
    rw [pullback, complex_twinQuotient_cap Q part w x]
    have hW : (fun β => ∑ y ∈ Finset.univ.filter (fun y => part y = β), w y) = 0 := by
      funext β
      obtain ⟨x0, rfl⟩ := onto β
      exact sums x0
    rw [hW, Matrix.mulVec_zero]
    rfl
  · intro constant vanish
    have zero : ∀ x, (∑ y ∈ Finset.univ.filter (fun y => part y = part x),
        diamondColumnPhase H j i y) = 0 := by
      intro x
      simpa only [diamondColumnPhase, mul_comm] using
        restrictedColumnCorrelation_eq_zero_of_diamond_zero H S positive Q invertible part onto
          pullback i j vanish (part x)
    let T₀ := Finset.univ.filter (fun y => part y = part i)
    have i_in : i ∈ T₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have count_nz : (T₀.card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i, i_in⟩).ne'
    have phase_nz : diamondColumnPhase H j i i ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_diamondColumnPhase H hadamard]; exact one_ne_zero)
    have value : ∑ y ∈ T₀, diamondColumnPhase H j i y =
        (T₀.card : ℂ) * diamondColumnPhase H j i i := by
      calc ∑ y ∈ T₀, diamondColumnPhase H j i y = ∑ _y ∈ T₀, diamondColumnPhase H j i i :=
            Finset.sum_congr rfl fun y hy => constant y i (Finset.mem_filter.mp hy).2
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
    exact (mul_ne_zero count_nz phase_nz) (value ▸ zero i)

/-- At a nonnegative endpoint (the conclusion of the Ising test) the components
of the matrix are the classes of its support relation. -/
theorem supportRel_eq_supp {N : Matrix C C ℝ} (E : NonnegEndpoint N) : supportRel N = E.supp :=
  supportRel_eq_of_iff E.supp E.supp_iff

/-- **The diamond of a nonnegative endpoint, in matrix form.** For a
nonnegative positive semidefinite `N` that is a nonnegative endpoint, with row
classes `R` and components `C`: the row classes of the diamond are the parts of
the annihilator of `C`; and if `R` is saturated, the nonzero entries of the
diamond are the pairs in one part of the annihilator of `R`, which are then its
components. -/
theorem diamond_of_endpoint {N : Matrix C C ℝ} (psd : N.PosSemidef) (nn : ∀ a b, 0 ≤ N a b)
    (E : NonnegEndpoint N) :
    twinSetoid (realOppositeDiamond H N) = hadamardColumnDual H hadamard (supportRel N) ∧
      ∀ a, IsSaturated H hadamard (twinSetoid N) a →
        (∀ i j, realOppositeDiamond H N i j ≠ 0 ↔
          (hadamardColumnDual H hadamard (twinSetoid N)).r i j) ∧
        supportRel (realOppositeDiamond H N) = hadamardColumnDual H hadamard (twinSetoid N) := by
  classical
  rw [supportRel_eq_supp E]
  refine ⟨Setoid.ext fun i j => diam_sameRow_iff_dual H hadamard N psd nn E.supp E.supp_iff i j,
    fun a sat => ?_⟩
  obtain ⟨B, _, Q, part, onto, hQ, pull⟩ := E.quotient
  have hker : Setoid.ker part = twinSetoid N :=
    Setoid.ext fun x y => (quotient_row_eq_iff onto hQ pull x y).symm
  rw [← hker] at sat ⊢
  have key := diamond_ne_zero_iff_dual_of_saturated H hadamard N psd Q hQ.isUnit part onto pull sat
  exact ⟨key, supportRel_eq_of_iff _ key⟩

end Generic

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- **The diamond of a pump is a pump without zero row**: at a sheet that is
not hard, the diamond of a pump is a pump, and no row of it is zero. -/
theorem diamond_isPump (nh : ¬ IsTuringHard P) {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hX : ClassActualPump P L X) :
    ClassActualPump P L (realDiam L.core X) ∧ FullRow (realDiam L.core X) :=
  classActualPump_realDiam nh hX

/-- The Ising test at a pump with no zero row. -/
theorem nonnegEndpoint_of_pump (nh : ¬ IsTuringHard P) {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hX : ClassActualPump P L X) (full : FullRow X) : Nonempty (NonnegEndpoint X) :=
  nonnegEndpoint_of_realAdjoinable_fullRow nh (realAdjoinable_of_classActual hX.2 hX.1.1) hX.1.1
    hX.1.2.1 full

/-- **The row classes of the diamond of a pump**: at a sheet that is not hard,
for a pump `X` with no zero row, two rows of `◇(X)` are equal exactly when
their indices lie in one part of the annihilator of the partition into the
components of `X`. -/
theorem diamond_rowClasses (nh : ¬ IsTuringHard P) {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hX : ClassActualPump P L X) (full : FullRow X) :
    twinSetoid (realDiam L.core X) = hadamardColumnDual L.core core_isHadamard (supportRel X) := by
  obtain ⟨E⟩ := nonnegEndpoint_of_pump nh hX full
  rw [realDiam_eq_realOppositeDiamond]
  exact (diamond_of_endpoint L.core core_isHadamard hX.1.2.1 hX.1.1 E).1

/-- **The components of the diamond of a pump**: at a sheet that is not hard,
for a pump `X` with no zero row whose partition into row classes is saturated,
the components of `◇(X)` are the parts of the annihilator of that partition;
indeed an entry of `◇(X)` is nonzero exactly when its two indices lie in one
such part. -/
theorem diamond_components (nh : ¬ IsTuringHard P) {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hX : ClassActualPump P L X) (full : FullRow X) {a : ℕ}
    (sat : IsSaturated L.core core_isHadamard (twinSetoid X) a) :
    (∀ i j, realDiam L.core X i j ≠ 0 ↔
      (hadamardColumnDual L.core core_isHadamard (twinSetoid X)).r i j) ∧
    supportRel (realDiam L.core X) = hadamardColumnDual L.core core_isHadamard (twinSetoid X) := by
  obtain ⟨E⟩ := nonnegEndpoint_of_pump nh hX full
  rw [realDiam_eq_realOppositeDiamond]
  exact (diamond_of_endpoint L.core core_isHadamard hX.1.2.1 hX.1.1 E).2 a sat

/-- **The diamond of a pump**, all three clauses: at a sheet that is not hard,
the diamond of a pump `X` is a pump without zero row; if `X` has no zero row,
the row classes of `◇(X)` are the parts of the annihilator of the partition
into the components of `X`; and if moreover the partition into the row classes
of `X` is saturated, the components of `◇(X)` are the parts of its
annihilator. -/
theorem diamond_of_pump (nh : ¬ IsTuringHard P) {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hX : ClassActualPump P L X) :
    (ClassActualPump P L (realDiam L.core X) ∧ FullRow (realDiam L.core X)) ∧
      (FullRow X →
        twinSetoid (realDiam L.core X) =
            hadamardColumnDual L.core core_isHadamard (supportRel X) ∧
          ∀ a, IsSaturated L.core core_isHadamard (twinSetoid X) a →
            supportRel (realDiam L.core X) =
              hadamardColumnDual L.core core_isHadamard (twinSetoid X)) :=
  ⟨diamond_isPump nh hX, fun full =>
    ⟨diamond_rowClasses nh hX full, fun _ sat => (diamond_components nh hX full sat).2⟩⟩

end SymPlGH.Paper.FourCycle

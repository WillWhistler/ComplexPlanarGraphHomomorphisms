module

public import SymPlGH.Problem.Ising.IsingTwoLabelAlgorithm
public import PlanarHom.MixedColorReindex

/-!
# Planar Ising sums with finitely many labelled edge weights

Theorem 5.1. A mixed code with `k` binary labels and no unary
occurrences carries the Ising interaction of weight `w l` on every edge of
label `l`: the edge contributes `1` when its two spins agree and `w l`
otherwise.

For every fixed exact number field and every fixed weight vector
`w : Fin k → K` this sum has a polynomial-time algorithm on planar inputs
(`fp_labelIsingValue`, `labelIsing_inFP`). The proof interpolates one label
at a time. With the labels from `m` on at weight two, the value is a
polynomial of degree at most the edge count in the weight of label `m`;
thickening that label into `i` parallel copies samples it at `2 ^ i`, and the
Fisher/FKT evaluation at the rational weight two supplies the case where every
label has weight two.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity
open PairProjectionMachines

/-! ### The value and its polynomial in one weight -/

section Value

variable {K : Type} [Field K] {k : ℕ}

/-- The Ising interaction of label `l`: `1` on agreeing spins and `w l` on
disagreeing ones. -/
def labelIsingMatrix {R : Type} [CommRing R] (w : Fin k → R) (l : Fin k) :
    Matrix (Fin 2) (Fin 2) R :=
  fun i j => if i = j then 1 else w l

/-- The planar Ising sum of a mixed code with `k` labels and no unary
occurrences, label `l` carrying the weight `w l`. -/
def labelIsingValue (w : Fin k → K) (g : MixedCode) (hg : g.Valid k 0) : K :=
  g.evaluate hg (labelIsingMatrix w) (fun u : Fin 0 => Fin.elim0 u) (fun _ => 1)

/-- The same sum with the weight of label `m` replaced by the variable. -/
def labelIsingPoly (w : Fin k → K) (m : Fin k) (g : MixedCode) (hg : g.Valid k 0) :
    Polynomial K :=
  g.evaluate hg
    (labelIsingMatrix (fun l => if l = m then Polynomial.X else Polynomial.C (w l)))
    (fun u : Fin 0 => Fin.elim0 u) (fun _ => 1)

theorem labelIsingPoly_eval (w : Fin k → K) (m : Fin k) (g : MixedCode) (hg : g.Valid k 0)
    (z : K) :
    (labelIsingPoly w m g hg).eval z = labelIsingValue (Function.update w m z) g hg := by
  unfold labelIsingPoly labelIsingValue
  rw [← Polynomial.coe_evalRingHom, MixedCode.map_evaluate]
  congr 1
  · funext l i j
    by_cases hl : l = m
    · subst hl
      by_cases hij : i = j <;> simp [labelIsingMatrix, hij]
    · by_cases hij : i = j <;> simp [labelIsingMatrix, hij, hl]
  · funext l
    exact l.elim0
  · funext i
    simp

theorem labelIsingPoly_natDegree_le (w : Fin k → K) (m : Fin k) (g : MixedCode)
    (hg : g.Valid k 0) :
    (labelIsingPoly w m g hg).natDegree ≤ g.edges.length := by
  have hun : g.unaries = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun u hu => Nat.not_lt_zero _ (hg.2 u hu).2
  unfold labelIsingPoly MixedCode.evaluate
  rw [hun]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  simp only [List.map_nil, List.prod_nil, mul_one, Finset.prod_const_one, one_mul]
  refine (Polynomial.natDegree_list_prod_le _).trans ?_
  rw [List.map_map]
  have hle : ∀ x ∈ g.edges.map (Polynomial.natDegree ∘
      MixedCode.binaryValue g.vertices k
        (labelIsingMatrix (fun l => if l = m then Polynomial.X else Polynomial.C (w l))) σ),
      x ≤ 1 := by
    intro x hx
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
    simp only [Function.comp_apply, MixedCode.binaryValue, labelIsingMatrix]
    split_ifs <;> simp
  calc _ ≤ (g.edges.map (Polynomial.natDegree ∘
      MixedCode.binaryValue g.vertices k
        (labelIsingMatrix (fun l => if l = m then Polynomial.X else Polynomial.C (w l))) σ)).length
        • 1 := List.sum_le_length_nsmul _ _ hle
    _ = g.edges.length := by simp

theorem labelIsingPoly_degree_lt (w : Fin k → K) (m : Fin k) (g : MixedCode)
    (hg : g.Valid k 0) :
    (labelIsingPoly w m g hg).degree < (g.edges.length + 1 : ℕ) :=
  lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le (labelIsingPoly_natDegree_le w m g hg))
    (by exact_mod_cast Nat.lt_succ_self _)

/-- Thickening label `m` into `s` parallel copies raises its weight to the
power `s`. -/
theorem labelIsingValue_parallelLabel (w : Fin k → K) (m : Fin k) (s : ℕ) (g : MixedCode)
    (hg : g.Valid k 0) (hg' : (g.parallelLabel m.val s).Valid k 0) :
    labelIsingValue w (g.parallelLabel m.val s) hg' =
      labelIsingValue (Function.update w m (w m ^ s)) g hg := by
  unfold labelIsingValue
  rw [MixedCode.evaluate_parallelLabel g hg m.val s]
  congr 1
  funext l i j
  by_cases hl : l = m
  · subst hl
    by_cases hij : i = j <;> simp [labelIsingMatrix, hij]
  · have hv : l.val ≠ m.val := fun h => hl (Fin.ext h)
    simp [labelIsingMatrix, hl, hv]

end Value

/-! ### Every label at weight two: the Fisher/FKT evaluation -/

/-- The rational Fisher/FKT value at weight two, read in the field, is the
labelled Ising sum with every weight equal to two. -/
theorem labelIsingValue_two (field : ExactFieldPresentation) {k : ℕ} (g : MixedCode)
    (hg : g.PlanarValid k 0) :
    (algebraMap ℚ field.K) (PlanarHom.FKTIsingMachines.value (2 : ℚ) g) =
      labelIsingValue (fun _ : Fin k => (2 : field.K)) g hg.1 := by
  have hnonzero : (1 : ℝ) + (algebraMap ℚ ℝ) (2 : ℚ) ≠ 0 := by norm_num
  rw [PlanarHom.FKTIsingMachines.value_eq_partition
      PlanarHom.ProperColoringPottsReduction.rationalBasis (algebraMap ℚ ℝ) hg (2 : ℚ) hnonzero,
    ← MixedCode.evaluate_uniform_no_unaries g hg.1 (PlanarHom.FKTIsingMachines.matrix (2 : ℚ)),
    MixedCode.map_evaluate, ← MixedCode.evaluate_colorReindex finTwoEquiv g hg.1]
  unfold labelIsingValue
  congr 1
  · funext l i j
    by_cases hij : i = j
    · subst hij
      simp [labelIsingMatrix, PlanarHom.FKTIsingMachines.matrix]
    · have hne : finTwoEquiv i ≠ finTwoEquiv j := fun h => hij (finTwoEquiv.injective h)
      simp [labelIsingMatrix, PlanarHom.FKTIsingMachines.matrix, hij, hne]
  · funext l
    exact l.elim0
  · funext i
    simp

/-! ### One interpolation step -/

section Machine

local instance (K : Type) : DecidableEq K := Classical.decEq K

private abbrev baseContext :=
  BitEncoding.unaryNat.prod MixedCode.encoding

/-- The interpolation table of label `m` for an evaluator `F`: the node `2 ^ i`
with the value of `F` on the code with label `m` thickened `i` times, for
`i = 0, …, |E|`. -/
def labelTable (field : ExactFieldPresentation) (m : ℕ) (F : MixedCode → field.K)
    (g : MixedCode) : List (field.K × field.K) :=
  (List.range (g.edges.length + 1)).map fun i =>
    ((2 : field.K) ^ i, F (g.parallelLabel m i))

theorem fp_labelTable (field : ExactFieldPresentation) (m : ℕ) (F : MixedCode → field.K)
    (hF : FP MixedCode.encoding (numberFieldEncoding field.planarHomBasis) F) :
    FP MixedCode.encoding
      ((numberFieldEncoding field.planarHomBasis).prod
        (numberFieldEncoding field.planarHomBasis)).list
      (labelTable field m F) := by
  let row : (ℕ × MixedCode) × ℕ → field.K × field.K := fun p =>
    ((2 : field.K) ^ min p.1.1 p.2, F (p.1.2.parallelLabel m (min p.1.1 p.2)))
  have hrow : FP (baseContext.prod BitEncoding.nat)
      ((numberFieldEncoding field.planarHomBasis).prod
        (numberFieldEncoding field.planarHomBasis)) row := by
    have hb : FP (baseContext.prod BitEncoding.nat) baseContext Prod.fst :=
      fp_fst baseContext BitEncoding.nat
    have hn : FP (baseContext.prod BitEncoding.nat) BitEncoding.unaryNat
        (fun p => p.1.1) :=
      hb.comp (fp_fst BitEncoding.unaryNat MixedCode.encoding)
    have hg : FP (baseContext.prod BitEncoding.nat) MixedCode.encoding
        (fun p => p.1.2) :=
      hb.comp (fp_snd BitEncoding.unaryNat MixedCode.encoding)
    have hi : FP (baseContext.prod BitEncoding.nat) BitEncoding.nat Prod.snd :=
      fp_snd baseContext BitEncoding.nat
    have hmin : FP (baseContext.prod BitEncoding.nat) BitEncoding.unaryNat
        (fun p => min p.1.1 p.2) :=
      (hn.pair hi).comp ⟨PlanarHom.BoundedUnaryMachines.computer⟩
    have hnode : FP (baseContext.prod BitEncoding.nat)
        (numberFieldEncoding field.planarHomBasis)
        (fun p => (2 : field.K) ^ min p.1.1 p.2) :=
      hmin.comp (PlanarHom.FixedPowerMachines.fp_power field.planarHomBasis (2 : field.K))
    have hq : FP (baseContext.prod BitEncoding.nat) MixedCode.encoding
        (fun p => p.1.2.parallelLabel m (min p.1.1 p.2)) :=
      (hmin.pair hg).comp (PlanarHom.MixedParallelMachines.fp_parallelLabel m)
    exact (hnode.pair (hq.comp hF)).congr fun _ => rfl
  let edge := BitEncoding.nat.prod (BitEncoding.nat.prod BitEncoding.nat)
  have hcount : FP MixedCode.encoding BitEncoding.unaryNat
      (fun g => g.edges.length + 1) :=
    ((MixedCode.fp_edges.comp
      (PlanarHom.ListUnaryLengthMachine.fp_length edge)).comp
      PlanarHom.UnaryArithmeticMachines.fp_succ)
  have hcontext : FP MixedCode.encoding baseContext
      (fun g => (g.edges.length + 1, g)) :=
    hcount.pair (fp_id MixedCode.encoding)
  have hrange : FP MixedCode.encoding BitEncoding.nat.list
      (fun g => List.range (g.edges.length + 1)) :=
    hcount.comp PlanarHom.UnaryArithmeticMachines.fp_range
  have htable := (hcontext.pair hrange).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext baseContext BitEncoding.nat
      ((numberFieldEncoding field.planarHomBasis).prod
        (numberFieldEncoding field.planarHomBasis)) row hrow)
  refine htable.congr fun g => ?_
  change (List.range (g.edges.length + 1)).map (fun i => row ((g.edges.length + 1, g), i)) = _
  unfold labelTable
  apply List.map_congr_left
  intro i hi
  have hmin : min (g.edges.length + 1) i = i :=
    min_eq_right (Nat.le_of_lt (List.mem_range.mp hi))
  simp only [row, hmin]

/-- Lagrange recovery from the table of label `m` evaluates the weight of that
label, if the evaluator is correct at weight two on label `m`. -/
theorem labelIsing_step (field : ExactFieldPresentation) {k : ℕ} (w : Fin k → field.K)
    (m : Fin k) (F : MixedCode → field.K)
    (hF : ∀ g (hg : g.PlanarValid k 0),
      F g = labelIsingValue (Function.update w m 2) g hg.1)
    (g : MixedCode) (hg : g.PlanarValid k 0) :
    PlanarHom.MaterializedPolynomialInterpolationMachines.recover (w m)
        (labelTable field m.val F g) =
      labelIsingValue w g hg.1 := by
  have htable : labelTable field m.val F g =
      List.ofFn (fun i : Fin (g.edges.length + 1) =>
        (isingParallelNode field i.val,
          (labelIsingPoly w m g hg.1).eval (isingParallelNode field i.val))) := by
    unfold labelTable
    rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    apply List.map_congr_left
    intro i _
    have hnode : (2 : field.K) ^ (i : ℕ) = isingParallelNode field i := by
      simp [isingParallelNode, map_pow]
    have hv := labelIsingValue_parallelLabel (Function.update w m 2) m i g hg.1
      (hg.parallelLabel m.val i).1
    simp only [Function.update_self, Function.update_idem] at hv
    simp only [Function.comp_apply]
    rw [hF _ (hg.parallelLabel m.val i), hv, labelIsingPoly_eval, hnode]
  have hnodes : Function.Injective
      (fun i : Fin (g.edges.length + 1) => isingParallelNode field i.val) :=
    (isingParallelNode_injective field).comp Fin.val_injective
  rw [htable, PlanarHom.MaterializedPolynomialInterpolationMachines.recover_ofFn_eq_eval (w m)
      _ _ hnodes (labelIsingPoly w m g hg.1) (labelIsingPoly_degree_lt w m g hg.1)
      (fun _ => rfl),
    labelIsingPoly_eval, Function.update_eq_self]

/-- With the weights of the labels from `m` on equal to two, the labelled
Ising sum has a total polynomial-time evaluator that is correct on every
planar code. -/
theorem exists_fp_labelIsing (field : ExactFieldPresentation) (k m : ℕ) :
    ∀ w : Fin k → field.K, (∀ j : Fin k, m ≤ j.val → w j = 2) →
      ∃ F : MixedCode → field.K,
        FP MixedCode.encoding (numberFieldEncoding field.planarHomBasis) F ∧
          ∀ g (hg : g.PlanarValid k 0), F g = labelIsingValue w g hg.1 := by
  induction m with
  | zero =>
    intro w hw
    have hw' : w = fun _ => 2 := funext fun j => hw j (Nat.zero_le _)
    subst hw'
    refine ⟨fun g => (algebraMap ℚ field.K) (PlanarHom.FKTIsingMachines.value (2 : ℚ) g), ?_,
      fun g hg => labelIsingValue_two field g hg⟩
    exact (fp_rationalIsingTwo_raw.comp
      (PlanarHom.FixedFieldPolynomialMachines.fp_ratCast field.planarHomBasis)).congr
        fun _ => rfl
  | succ m ih =>
    intro w hw
    by_cases hm : m < k
    · let mm : Fin k := ⟨m, hm⟩
      obtain ⟨F, hF, hcorrect⟩ := ih (Function.update w mm 2) (by
        intro j hj
        by_cases hjm : j = mm
        · subst hjm
          simp
        · have hlt : m + 1 ≤ j.val := by
            have hne : j.val ≠ m := fun h => hjm (Fin.ext h)
            omega
          simp only [Function.update_apply, hjm, ite_false]
          exact hw j hlt)
      refine ⟨fun g => PlanarHom.MaterializedPolynomialInterpolationMachines.recover (w mm)
          (labelTable field m F g), ?_, fun g hg => labelIsing_step field w mm F hcorrect g hg⟩
      exact (fp_labelTable field m F hF).comp
        (PlanarHom.MaterializedPolynomialInterpolationMachines.fp_recover
          field.planarHomBasis (w mm))
    · exact ih w fun j hj => absurd (lt_of_le_of_lt hj j.isLt) hm

end Machine

/-- **Planar Ising sums with `k` labelled weights** (Theorem 5.1): for a
fixed exact number field and fixed weights `w : Fin k → K`, the Ising sum of a
planar mixed code whose edges of label `l` carry the weight `w l` is computed
in polynomial time. -/
theorem fp_labelIsingValue (field : ExactFieldPresentation) {k : ℕ} (w : Fin k → field.K) :
    FP (MixedCode.encoding.restrict (MixedCode.PlanarValid k 0))
      (numberFieldEncoding field.planarHomBasis)
      (fun g => labelIsingValue w g.val g.property.1) := by
  obtain ⟨F, hF, hc⟩ := exists_fp_labelIsing field k k w
    (fun j hj => absurd j.isLt (not_lt.mpr hj))
  exact (hF.transportInput (ea := MixedCode.encoding.restrict (MixedCode.PlanarValid k 0))
    Subtype.val (fun _ => rfl)).congr fun g => hc g.val g.property

/-- The labelled Ising evaluation problem on planar mixed codes is in FP. -/
theorem labelIsing_inFP (field : ExactFieldPresentation) {k : ℕ} (w : Fin k → field.K) :
    (MixedCode.evaluationProblem field.planarHomBasis (labelIsingMatrix w)
      (fun u : Fin 0 => Fin.elim0 u) (fun _ => 1)).InFP :=
  (MixedCode.evaluation_inFP_iff field.planarHomBasis _ _ _).mpr (fp_labelIsingValue field w)

end SymPlGH.Paper.Witnesses

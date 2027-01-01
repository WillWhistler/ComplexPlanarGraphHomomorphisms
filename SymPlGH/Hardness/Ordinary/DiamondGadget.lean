module

public import SymPlGH.Hardness.Ordinary.DiamondPump
public import SymPlGH.Problem.PhysicalOppositeDiamond
public import SymPlGH.Problem.Ordered.OrderedCopyGathering
public import SymPlGH.Structure.Rectangular.OrdinaryUnaryTest

/-!
# Diamond completion

Lemmas 31.1 and 34.1, with
Lemma 34.1.

* `coloredSignature_expandedOppositeDiamond`: the value of the four-cycle
  with arms of `1, h-1, h-1, 1` edges and a gadget on the chord.
* `actual_physDiamond`, `physDiamond_mem_lib`: the physical diamond of an
  actual binary is an even actual binary.
* `res_physDiamond`: its class matrix is `t² c^{2h}` times the class
  diamond `Σ X(c, d) v_{cd} v_{cd}^*` of the core.
* `classPump_diag_const`: by the unary test, the nonzero diagonal entries
  of a pump on classes are one number Lemma 31.1.
* `diamondCompletion`: `DiamondCompletion`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  PlanarHom PlanarHom.TwoTerminal SymPlGH.TwoSorted SymPlGH
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

/-! ### The value of the diamond gadget -/

/-- The signature of the expanded opposite diamond at `i, j` is the sum over `a, b` of the inner
    signature at `a, b` times `M a i · M b i ^ (p - 1) · M a j ^ (p - 1) · M b j`. -/
theorem coloredSignature_expandedOppositeDiamond {I E C K : Type} [Fintype I] [Fintype E]
    [Fintype C] [CommSemiring K] (period : ℕ) (G : TwoTerminal I E) (M : Matrix C C K)
    (W : E → Matrix C C K) (i j : C) :
    coloredSignature (expandedOppositeDiamond period G) (Sum.elim (fun _ => M) W) (fun _ => 1) i j =
      ∑ a, ∑ b, coloredSignature G W (fun _ => 1) a b *
        (M a i * M b i ^ (period - 1) * M a j ^ (period - 1) * M b j) := by
  classical
  unfold coloredSignature
  rw [sum_colorings_sum, sum_colorings_bool]
  have attachment (a b : C) (η : I → C) (v : Bool ⊕ I) :
      extend i j (Sum.elim (fun t => cond t b a) η) (oppositeDiamondChordVertex v) =
        extend a b η v := by
    rcases v with (t | v)
    · cases t <;> rfl
    · rfl
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [Finset.prod_const_one, one_mul, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  have arms : (∏ e : (Σ k : Fin 4, Fin (oppositeDiamondCopies period k)),
      M (extend i j (Sum.elim (fun t => cond t b a) η)
          ((expandedOppositeDiamond period G).src (.inl e)))
        (extend i j (Sum.elim (fun t => cond t b a) η)
          ((expandedOppositeDiamond period G).dst (.inl e)))) =
      M a i * M b i ^ (period - 1) * M a j ^ (period - 1) * M b j := by
    rw [Fintype.prod_sigma]
    simp only [expandedOppositeDiamond, extend, Sum.elim_inr, Sum.elim_inl]
    simp [Fin.prod_univ_succ, oppositeDiamondCopies]
    change M a i ^ Fintype.card (Fin 1) * (M b i ^ Fintype.card (Fin (period - 1)) *
      (M a j ^ Fintype.card (Fin (period - 1)) * M b j ^ Fintype.card (Fin 1))) = _
    simp only [Fintype.card_fin, pow_one]
    ring
  rw [arms]
  simp only [expandedOppositeDiamond, attachment]
  ring

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

attribute [local instance] field_charZero

variable (P L) in
/-- The physical diamond: the four-cycle with arms `1, h-1, h-1, 1` and
`T` on the chord. -/
def physDiamond (T : Matrix (Fin q) (Fin q) P.field.K) : Matrix (Fin q) (Fin q) P.field.K :=
  fun i j => ∑ a, ∑ b, T a b *
    (edge P a i * edge P b i ^ (L.period - 1) * edge P a j ^ (L.period - 1) * edge P b j)

/-- The physical diamond of an actual binary is actual. -/
theorem actual_physDiamond {T : Matrix (Fin q) (Fin q) P.field.K} (hT : Actual P T) :
    Actual P (physDiamond P L T) := by
  obtain ⟨V, E, _, _, G, plane, W, hW, u, rfl⟩ := hT
  refine ⟨Bool ⊕ V, OppositeDiamondEdges L.period E, inferInstance, inferInstance,
    expandedOppositeDiamond L.period G, expandedOppositeDiamond_planarEdgeGadget L.period G plane,
    Sum.elim (fun _ => edge P) W, ?_, u, ?_⟩
  · rintro (e | e)
    · rfl
    · exact hW e
  · ext i j
    simp only [physDiamond, Matrix.smul_apply, smul_eq_mul]
    rw [coloredSignature_expandedOppositeDiamond, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring

/-- The arm product of the diamond depends only on classes. -/
theorem arm_image (a b x y : Fin q) :
    P.field.complexEmbedding (edge P a x * edge P b x ^ (L.period - 1) *
      edge P a y ^ (L.period - 1) * edge P b y) =
      L.scale ^ (2 * L.period) *
        (L.core (L.rowClass a) (L.rowClass x) * conj (L.core (L.rowClass b) (L.rowClass x)) *
          conj (L.core (L.rowClass a) (L.rowClass y)) * L.core (L.rowClass b) (L.rowClass y)) := by
  have hp := L.period_pos
  have hstar : ∀ z : ℂ, z ^ L.period = 1 → z ^ (L.period - 1) = conj z := fun z hz =>
    (star_eq_pow_pred_of_torsion hp hz).symm
  have hph : ∀ w : Fin q, L.rowPhase w * L.rowPhase w ^ (L.period - 1) = 1 := fun w => by
    rw [← pow_succ', Nat.sub_add_cancel hp, phase_pow_period]
  simp only [map_mul, map_pow, edge_entry P L, mul_pow,
    hstar _ (OrdinaryLift.core_torsion' (M := edge P) L _ _)]
  have hs : L.scale ^ (2 * L.period) = (L.scale * L.scale ^ (L.period - 1)) ^ 2 := by
    rw [← pow_succ', Nat.sub_add_cancel hp]; ring
  rw [hs]
  set K := (L.scale * L.scale ^ (L.period - 1)) ^ 2 *
      (L.core (L.rowClass a) (L.rowClass x) * conj (L.core (L.rowClass b) (L.rowClass x)) *
        conj (L.core (L.rowClass a) (L.rowClass y)) * L.core (L.rowClass b) (L.rowClass y))
  set pa := L.rowPhase a * L.rowPhase a ^ (L.period - 1)
  set pb := L.rowPhase b * L.rowPhase b ^ (L.period - 1)
  set px := L.rowPhase x * L.rowPhase x ^ (L.period - 1)
  set py := L.rowPhase y * L.rowPhase y ^ (L.period - 1)
  linear_combination K * (pb * px * py * hph a + px * py * hph b + py * hph x + hph y)

/-- The kernel of the class diamond on the core. -/
theorem physDiamond_image (T : Matrix (Fin q) (Fin q) P.field.K) (x y : Fin q) :
    P.field.complexEmbedding (physDiamond P L T x y) =
      ∑ a, ∑ b, P.field.complexEmbedding (T a b) * (L.scale ^ (2 * L.period) *
        (diamW L.core (L.rowClass x) (L.rowClass y) (L.rowClass a) *
          conj (diamW L.core (L.rowClass x) (L.rowClass y) (L.rowClass b)))) := by
  simp only [physDiamond, map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, arm_image]
  congr 2
  simp only [diamW, map_mul, Complex.conj_conj]
  ring

/-- The physical diamond of an actual binary lies in the even library. -/
theorem physDiamond_mem_lib {T : Matrix (Fin q) (Fin q) P.field.K} (hT : Actual P T) :
    physDiamond P L T ∈ Lib P L 0 0 := by
  refine ⟨actual_physDiamond hT, ?_, ?_⟩
  · intro x x' z hx
    simp only [pow_zero, mul_one]
    rw [physDiamond_image, physDiamond_image, hx]
  · intro z y y' hy
    simp only [pow_zero, mul_one]
    rw [physDiamond_image, physDiamond_image, hy]

/-- **The class diamond**: the class matrix of the physical diamond of an
even binary is `t² c^{2h}` times `Σ X(c, d) v_{cd} v_{cd}^*` on the core. -/
theorem res_physDiamond_image {T : Matrix (Fin q) (Fin q) P.field.K} (hT : T ∈ Lib P L 0 0)
    (i j : Fin L.order) :
    P.field.complexEmbedding (res P L (physDiamond P L T) i j) =
      (L.rowSize : ℂ) ^ 2 * L.scale ^ (2 * L.period) *
        ∑ c, ∑ d, P.field.complexEmbedding (res P L T c d) *
          (diamW L.core i j c * conj (diamW L.core i j d)) := by
  have e1 := physDiamond_image (L := L) T (classRep P L i) (classRep P L j)
  rw [classRep_spec, classRep_spec] at e1
  change P.field.complexEmbedding (physDiamond P L T (classRep P L i) (classRep P L j)) = _
  rw [e1]
  have hTe : ∀ a b, P.field.complexEmbedding (T a b) =
      P.field.complexEmbedding (res P L T (L.rowClass a) (L.rowClass b)) := fun a b => by
    rw [eq_res_of_even hT.2.1 hT.2.2 a b]
  simp_rw [hTe]
  have hsum : ∀ (F : Fin L.order → ℂ), ∑ a, F (L.rowClass a) = (L.rowSize : ℂ) * ∑ c, F c :=
    fun F => by rw [L.toPeriodicLift.sum_rowClass F, nsmul_eq_mul]
  have inner : ∀ a, ∑ b, P.field.complexEmbedding (res P L T (L.rowClass a) (L.rowClass b)) *
      (L.scale ^ (2 * L.period) * (diamW L.core i j (L.rowClass a) *
        conj (diamW L.core i j (L.rowClass b)))) =
      (L.rowSize : ℂ) * ∑ d, P.field.complexEmbedding (res P L T (L.rowClass a) d) *
      (L.scale ^ (2 * L.period) * (diamW L.core i j (L.rowClass a) * conj (diamW L.core i j d))) :=
    fun a => hsum (fun d => P.field.complexEmbedding (res P L T (L.rowClass a) d) *
      (L.scale ^ (2 * L.period) * (diamW L.core i j (L.rowClass a) * conj (diamW L.core i j d))))
  simp_rw [inner]
  rw [hsum (fun c => (L.rowSize : ℂ) * ∑ d, P.field.complexEmbedding (res P L T c d) *
      (L.scale ^ (2 * L.period) * (diamW L.core i j c * conj (diamW L.core i j d))))]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

/-- For a real symmetric `X` the complex diamond is real. -/
theorem complex_diam_eq_real {n : Type} [Fintype n] (H : Matrix n n ℂ) {X : Matrix n n ℝ}
    (hXs : ∀ c d, X d c = X c d) (i j : n) :
    ∑ c, ∑ d, (X c d : ℂ) * (diamW H i j c * conj (diamW H i j d)) = (realDiam H X i j : ℂ) := by
  set S := ∑ c, ∑ d, (X c d : ℂ) * (diamW H i j c * conj (diamW H i j d))
  have hconj : conj S = S := by
    simp only [S, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [hXs]; ring
  have hre : S = (S.re : ℂ) := (Complex.conj_eq_iff_re.mp hconj).symm
  rw [hre]
  congr 1
  simp only [S, Complex.re_sum, realDiam]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [Complex.re_ofReal_mul]

/-! ### The core is Hadamard -/

/-- The core of the lift has unimodular entries. -/
theorem core_unimodular : Unimodular L.core := fun c i => by
  have := star_mul_self_of_torsion L.period_pos (OrdinaryLift.core_torsion' (M := edge P) L c i)
  exact this

/-- The core of the lift has orthogonal rows. -/
theorem core_rowOrth : RowOrth L.core := fun c d => by
  have := L.toPeriodicLift.core_orthogonal c d
  simp only [Fintype.card_fin]
  exact this

/-- The core of the lift has orthogonal columns. -/
theorem core_colOrth : ColOrth L.core := fun i j => by
  have := L.toPeriodicLift.core_orthogonal_col j i
  simp only [Fintype.card_fin]
  convert this using 1
  · exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · simp only [eq_comm]

/-! ### The diagonal of a pump on classes -/

/-- Identifying the two marks of an ordered binary gives an ordered unary. -/
theorem diag_mem_marked {f : (Fin 2 → Fin q) → P.field.K}
    (hf : f ∈ ordinaryMarkedTensors (edge P) 2) :
    (fun v : Fin 1 → Fin q => f ![v 0, v 0]) ∈ ordinaryMarkedTensors (edge P) 1 := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, W, hW, rfl⟩ := hf
  let G' : PlanarHom.MultiGraph (Fin (0 + (1 + 1)) ⊕ V) E := G
  let D' : OrderedBoundaryDrawing G' := D
  refine ⟨V, E, inferInstance, inferInstance, copyGatherGraph G', ⟨D'.gatherCopyTail⟩, W, hW, ?_⟩
  funext v
  unfold boundaryGraphValue
  refine Finset.sum_congr rfl fun col _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  have key : ∀ u : Fin (0 + (1 + 1)) ⊕ V,
      Sum.elim v col (copyGatherVertex u) = Sum.elim ![v 0, v 0] col u := by
    rintro (i | u)
    · have h1 : ∀ k : Fin 1, v k = v 0 := fun k => by rw [Subsingleton.elim k 0]
      simp only [copyGatherVertex, Sum.elim_inl, h1]
      fin_cases i <;> rfl
    · rfl
  simp only [copyGatherGraph, Function.comp_apply, key]
  rfl

/-- **(Lemma 31.1)**: the nonzero diagonal entries of a pump on classes are one
number, by the unary test. -/
theorem classPump_diag_eq (nh : ¬ IsTuringHard P) {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hX : ClassActualPump P L X) (nn : ∀ a b, 0 ≤ X a b) {a b : Fin L.order} (ha : X a a ≠ 0)
    (hb : X b b ≠ 0) : X a a = X b b := by
  obtain ⟨-, T, hT, c, hc, hTX⟩ := hX
  obtain ⟨f, hf, u, hfu⟩ := actual_marked hT.1
  have hg := Structure.Rectangular.ordinary_unaryTest P L nh _ (diag_mem_marked hf)
  have hXa : ∀ k, (X k k : ℂ) = c⁻¹ * (P.field.complexEmbedding (u : P.field.K) *
      P.field.complexEmbedding (f ![classRep P L k, classRep P L k])) := by
    intro k
    have := congrFun (congrFun hTX k) k
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe,
      res] at this
    rw [hfu, map_mul] at this
    rw [this]; field_simp
  have hfa : f ![classRep P L a, classRep P L a] ≠ 0 := by
    intro h0; apply ha; exact_mod_cast (by rw [hXa, h0]; simp : (X a a : ℂ) = 0)
  have hfb : f ![classRep P L b, classRep P L b] ≠ 0 := by
    intro h0; apply hb; exact_mod_cast (by rw [hXa, h0]; simp : (X b b : ℂ) = 0)
  have htor := hg (fun _ => classRep P L a) (fun _ => classRep P L b) hfa hfb
  have hratio : ((X a a / X b b : ℝ) : ℂ) = P.field.complexEmbedding
      (f ![classRep P L a, classRep P L a] / f ![classRep P L b, classRep P L b]) := by
    have hu : P.field.complexEmbedding (u : P.field.K) ≠ 0 :=
      (map_ne_zero _).mpr u.ne_zero
    have hfb' : P.field.complexEmbedding (f ![classRep P L b, classRep P L b]) ≠ 0 :=
      (map_ne_zero _).mpr hfb
    push_cast
    rw [hXa, hXa, map_div₀]
    field_simp
  have hfin : IsOfFinOrder ((X a a / X b b : ℝ) : ℂ) := by
    rw [hratio]; exact P.field.complexEmbedding.toMonoidHom.isOfFinOrder htor
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hpos : 0 < X a a / X b b :=
    div_pos (lt_of_le_of_ne (nn a a) (Ne.symm ha)) (lt_of_le_of_ne (nn b b) (Ne.symm hb))
  have hpow' : (X a a / X b b) ^ m = 1 := by exact_mod_cast hpow
  have h1 := (pow_eq_one_iff_of_nonneg hpos.le hm.ne').mp hpow'
  field_simp at h1
  linarith

/-! ### Diamond completion -/

/-- **(Lemma 34.1)** (`DiamondCompletion`): the diamond of an actual pump on
classes is an actual full-row pump on classes. -/
theorem diamondCompletion : DiamondCompletion := by
  intro q P L _ nh X hX
  obtain ⟨hpump, T, hT, c, hc, hTX⟩ := hX
  have nnX := hpump.1
  obtain ⟨psdX, -⟩ := hpump.2
  -- a nonzero diagonal entry
  have hex : ∃ a0, X a0 a0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hX0 : X * X = (0 : ℝ) • X := by
      ext a b
      simp [Matrix.mul_apply, psd_eq_zero_of_diag psdX (hall a)]
    exact (isPump_iff nnX psdX).mp hpump ⟨0, hX0⟩
  obtain ⟨a0, ha0⟩ := hex
  have hcd : ∀ a, X a a = 0 ∨ X a a = X a0 a0 := by
    intro a
    by_cases ha : X a a = 0
    · exact Or.inl ha
    · exact Or.inr (classPump_diag_eq nh ⟨hpump, T, hT, c, hc, hTX⟩ nnX ha ha0)
  have hc0 : 0 < X a0 a0 := lt_of_le_of_ne (nnX a0 a0) (Ne.symm ha0)
  set Y := realDiam L.core X
  have nnY : ∀ i j, 0 ≤ Y i j := fun i j => diam_nonneg psdX i j
  have psdY : Y.PosSemidef := diam_posSemidef nnX
  have hσ : 0 < ∑ c, ∑ d, X c d := by
    have h1 : X a0 a0 ≤ ∑ d, X a0 d :=
      Finset.single_le_sum (fun d _ => nnX a0 d) (Finset.mem_univ a0)
    have h2 : ∑ d, X a0 d ≤ ∑ c, ∑ d, X c d :=
      Finset.single_le_sum (f := fun c => ∑ d, X c d)
        (fun c _ => Finset.sum_nonneg fun d _ => nnX c d) (Finset.mem_univ a0)
    linarith
  refine ⟨Y, ⟨(isPump_iff nnY psdY).mpr ?_, physDiamond P L T, physDiamond_mem_lib hT.1,
    c * ((L.rowSize : ℂ) ^ 2 * L.scale ^ (2 * L.period)), ?_, ?_⟩, ?_⟩
  · rintro ⟨lam, hlam⟩
    exact (isPump_iff nnX psdX).mp hpump
      (flat_of_diam_flat core_unimodular core_rowOrth core_colOrth psdX nnX hc0 hcd ha0 hlam)
  · refine mul_ne_zero hc (mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ L.scale_ne_zero))
    exact_mod_cast L.rowSize_pos.ne'
  · ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe]
    rw [res_physDiamond_image hT i j]
    have hTe : ∀ c' d, P.field.complexEmbedding (res P L T c' d) = c * (X c' d : ℂ) := by
      intro c' d
      have := congrFun (congrFun hTX c') d
      simpa only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe]
        using this
    simp_rw [hTe]
    rw [← complex_diam_eq_real L.core (fun c' d => psd_symm psdX c' d) i j]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  · intro i
    refine ⟨i, ?_⟩
    rw [show Y i i = ∑ c, ∑ d, X c d from diam_diag core_unimodular X i]
    exact hσ.ne'

end SymPlGH.Hardness.Ordinary

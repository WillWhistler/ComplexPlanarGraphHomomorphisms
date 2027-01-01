module

public import SymPlGH.Paper.Section15GradeZeroBentPassesGen
public import SymPlGH.Paper.Section15StepsGradesCurrents
public import SymPlGH.Problem.Paid.PaidSuccessiveCarrierPassage

@[expose] public section

attribute [local simp] Function.swap

/-!
# (15.reader) at a wire with currents, for any realisable passages

Let `T` be a wire of the fine palette whose boundary carries currents `p` (an isometric chart `K` on a word, its
identity realisable at the currents `p`), and `c_b` a realisable passage of the fine classes of the side `b`
through `T` whose mate is realisable through `T̄`. For a realisable nonzero vector `v` of `T`,
`R (x ⊗ E_v) = Σ_γ Z_γ ⊗ P_γ x` with `Z_0 = E_v` (`bend_readerC`), `R = (1 ⊗ c̄_b)(c_b ⊗ 1)` the passage through
`T ⊗ T̄`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Classical Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]

/-- A passage whose rows sum to `1` carries `𝟙` across. -/
theorem passage_unit (P : Matrix (Y × U) (U × Y) ℂ) (row : ∀ a, ∑ x, passageBlock P a x = 1) (C : Y → ℂ) :
    P *ᵥ (fun r => C r.2) = fun p => C p.1 := by
  funext ⟨y, a⟩
  have h := fun t => congrFun (congrFun (row a) y) t
  simp only [Matrix.sum_apply, passageBlock, Matrix.one_apply] at h
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The pair of a passage and its mate carries the cup across. -/
theorem cupRel_mate {c : Matrix (Y × U) (U × Y) ℂ} (hc : SymPlGH.Paper.StepsDualYB.IsPassage c) :
    CupRel c (SymPlGH.Paper.StepsDualYB.mate c) := by
  have bl := SymPlGH.Paper.StepsDualYB.blocks_of_isPassage hc
  intro a b
  simp only [SymPlGH.Paper.StepsDualYB.passageBlock_mate_of_hermitian c bl.hermitian, Matrix.transpose_transpose]
  rw [Finset.sum_congr rfl fun h _ => bl.rowProduct h b a]
  by_cases hab : a = b
  · subst hab; simp only [if_true]; exact bl.columnSum a
  · rw [if_neg hab]; simp [Ne.symm hab]

end Generic

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  {Tw : Type} [Fintype Tw] [DecidableEq Tw]

/-- The column of a vector. -/
abbrev vcolG (v : Tw → ℂ) : Matrix Tw Unit ℂ := Matrix.of fun t (_ : Unit) => v t

/-- **The projection `E_v = v v^* / ‖v‖²`.** -/
def lineProjG (v : Tw → ℂ) : Matrix Tw Tw ℂ :=
  (∑ t, star (v t) * v t)⁻¹ • (vcolG v * (vcolG v)ᴴ)

theorem norm_sq_ne_zeroG {v : Tw → ℂ} (hv : v ≠ 0) : (∑ t, star (v t) * v t) ≠ 0 := by
  have h : (∑ t, star (v t) * v t) = ((∑ t, Complex.normSq (v t) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]
    rfl
  rw [h, Complex.ofReal_ne_zero]
  intro h0
  apply hv
  funext t
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => Complex.normSq_nonneg (v t))).mp h0 t
    (Finset.mem_univ _)
  simpa using this

theorem lineProjG_herm (v : Tw → ℂ) : (lineProjG v)ᴴ = lineProjG v := by
  have hr : star (∑ t, star (v t) * v t) = ∑ t, star (v t) * v t := by
    simp only [star_sum, star_mul', star_star, mul_comm]
  rw [lineProjG, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    star_inv₀, hr]

theorem lineProjG_idem {v : Tw → ℂ} (hv : v ≠ 0) : lineProjG v * lineProjG v = lineProjG v := by
  have hn := norm_sq_ne_zeroG hv
  have inner : (vcolG v)ᴴ * vcolG v = Matrix.of fun _ _ => ∑ t, star (v t) * v t := by
    ext u u'
    simp [Matrix.mul_apply]
  rw [lineProjG, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (vcolG v)ᴴ,
    inner]
  have e : vcolG v * ((Matrix.of fun _ _ => ∑ t, star (v t) * v t : Matrix Unit Unit ℂ) * (vcolG v)ᴴ) =
      (∑ t, star (v t) * v t) • (vcolG v * (vcolG v)ᴴ) := by
    ext a c
    simp [Matrix.mul_apply, Fintype.sum_unique]
    ring
  rw [e, smul_smul]
  congr 1
  field_simp

theorem lineProjG_ne {v : Tw → ℂ} (hv : v ≠ 0) : lineProjG v ≠ 0 := by
  intro h0
  have hn := norm_sq_ne_zeroG hv
  apply hn
  have : (lineProjG v).trace = 1 := by
    rw [lineProjG, Matrix.trace_smul, Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_unique, smul_eq_mul]
    exact inv_mul_cancel₀ hn
  rw [h0, Matrix.trace_zero] at this
  exact (zero_ne_one this).elim


/-- **`E_v` is realisable** at the currents of the wire. -/
theorem lineProjG_actual {k : ℕ} {wT : Fin k → Bool} {pT : Fin k → X.palette.PortCurrent}
    {K : Matrix (Fin k → Fin q ⊕ Fin q) Tw ℂ} (isoK : Kᴴ * K = 1) {v : Tw → ℂ} (hv : v ≠ 0)
    (real : vcolG v ∈ X.palette.currentCodeMapBank Fin.elim0 wT Fin.elim0 pT emptyPacketChart K) :
    lineProjG v ∈ X.palette.currentCodeMapBank wT wT pT pT K K := by
  have adj := X.palette.currentCodeMapBank_adjoint X.mirror X.edge X.left X.right X.conj X.keep real
  have emptyIso : (emptyPacketChart : Matrix (Fin 0 → (Fin q ⊕ Fin q)) Unit ℂ)ᴴ * emptyPacketChart = 1 := by
    ext u u'
    simp [emptyPacketChart, Matrix.mul_apply]
  have h := X.palette.currentCodeMapBank_series (by convert emptyIso) adj real
  refine X.palette.currentCodeMapBank_of_scaled_idem isoK ?_ (lineProjG_idem hv) (lineProjG_ne hv)
  refine ⟨∑ t, star (v t) * v t, norm_sq_ne_zeroG hv, ?_⟩
  rw [lineProjG, smul_smul, mul_inv_cancel₀ (norm_sq_ne_zeroG hv), one_smul]
  exact h

/-- The right multiplication by `E_v` on `T ⊗ Tᵛ`. -/
def rightLineG (v : Tw → ℂ) : Matrix (Tw × Tw) (Tw × Tw) ℂ :=
  (1 : Matrix Tw Tw ℂ) ⊗ₖ (lineProjG v)ᵀ

theorem rightLineG_actual {k : ℕ} {wT : Fin k → Bool} {pT : Fin k → X.palette.PortCurrent}
    {K : Matrix (Fin k → Fin q ⊕ Fin q) Tw ℂ} (isoK : Kᴴ * K = 1)
    (wire : (1 : Matrix Tw Tw ℂ) ∈ X.palette.currentCodeMapBank wT wT pT pT K K) {v : Tw → ℂ} (hv : v ≠ 0)
    (real : vcolG v ∈ X.palette.currentCodeMapBank Fin.elim0 wT Fin.elim0 pT emptyPacketChart K) :
    rightLineG v ∈ X.palette.currentCodeMapBank (Fin.append wT (wT ∘ Fin.rev)) (Fin.append wT (wT ∘ Fin.rev))
      (Fin.append pT (fun i => -pT i.rev)) (Fin.append pT (fun i => -pT i.rev))
      (orderedProductChart K (reverseDualProbeChart K)) (orderedProductChart K (reverseDualProbeChart K)) := by
  have t := X.palette.currentCodeMapBank_dualTranspose (lineProjG_actual isoK hv real)
  exact X.palette.currentCodeMapBank_parallel wire t

theorem rightLineG_herm (v : Tw → ℂ) : (rightLineG v)ᴴ = rightLineG v := by
  have e : ((lineProjG v)ᵀ)ᴴ = ((lineProjG v)ᴴ)ᵀ := by
    ext i j
    simp
  rw [rightLineG, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, e, lineProjG_herm]

theorem rightLineG_idem {v : Tw → ℂ} (hv : v ≠ 0) : rightLineG v * rightLineG v = rightLineG v := by
  rw [rightLineG, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.transpose_mul, lineProjG_idem hv]

theorem rightLineG_ne {v : Tw → ℂ} (hv : v ≠ 0) : rightLineG v ≠ 0 := by
  intro h0
  apply lineProjG_ne hv
  obtain ⟨t⟩ : Nonempty Tw := by
    by_contra hn
    apply hv
    funext t
    exact absurd ⟨t⟩ hn
  ext a c
  have := congrFun (congrFun h0 (t, c)) (t, a)
  simpa [rightLineG, Matrix.kroneckerMap_apply] using this


theorem nonempty_of_neG {v : Tw → ℂ} (hv : v ≠ 0) : Nonempty Tw := by
  by_contra hn
  apply hv
  funext t
  exact absurd ⟨t⟩ hn

theorem rightLineG_cup (v : Tw → ℂ) :
    rightLineG v *ᵥ (fun p : Tw × Tw => if p.1 = p.2 then 1 else 0) = fun p => lineProjG v p.1 p.2 := by
  funext ⟨s, t⟩
  simp only [rightLineG, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.transpose_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']


variable (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ)
  (hc : ∀ b, SymPlGH.Paper.StepsDualYB.IsPassage (c b)) (b : Bool)
  {k : ℕ} (wT : Fin k → Bool) (pT : Fin k → X.palette.PortCurrent) (K : Matrix (Fin k → Fin q ⊕ Fin q) Tw ℂ)
  (isoK : Kᴴ * K = 1) (wire : (1 : Matrix Tw Tw ℂ) ∈ X.palette.currentCodeMapBank wT wT pT pT K K)
  (hpass : c b ∈ X.palette.currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore b) wT)
    (Fin.append wT (fun _ : Fin 1 => d.F.shore b)) (Fin.append 0 pT) (Fin.append pT 0)
    (orderedProductChart (d.F.chart b) K) (orderedProductChart K (d.F.chart b)))
  (hmate : SymPlGH.Paper.StepsDualYB.mate (c b) ∈ X.palette.currentCodeMapBank
    (Fin.append (fun _ : Fin 1 => d.F.shore b) (wT ∘ Fin.rev)) (Fin.append (wT ∘ Fin.rev) (fun _ : Fin 1 => d.F.shore b))
    (Fin.append 0 (fun i => -pT i.rev)) (Fin.append (fun i => -pT i.rev) 0)
    (orderedProductChart (d.F.chart b) (reverseDualProbeChart K)) (orderedProductChart (reverseDualProbeChart K) (d.F.chart b)))

include hc in
theorem bendPass_unitary : (bendPass c b)ᴴ * bendPass c b = 1 ∧ bendPass c b * (bendPass c b)ᴴ = 1 :=
  ⟨(bendPass_isPassage c hc b).1, (bendPass_isPassage c hc b).2.1⟩

include hc in
theorem bendPass_unit (C : Tw × Tw → ℂ) : bendPass c b *ᵥ (fun r => C r.2) = fun p => C p.1 :=
  passage_unit _ (bendPass_isPassage c hc b).2.2.2 C

include hc in
theorem bendPass_cup (x : fineWire d b → ℂ) :
    bendPass c b *ᵥ (fun r => x r.1 * (if r.2.1 = r.2.2 then 1 else 0)) =
      fun p => (if p.1.1 = p.1.2 then 1 else 0) * x p.2 := by
  have h := passesVector_wireCup_of_cupRel (cupRel_mate (hc b))
  rw [objectPassPair_eq] at h
  funext ⟨w, x'⟩
  have h' : ∀ x₀, ∑ s, bendPass c b (w, x') (x₀, s) * (if s.1 = s.2 then (1 : ℂ) else 0) =
      (if w.1 = w.2 then 1 else 0) * (1 : Matrix (fineWire d b) (fineWire d b) ℂ) x' x₀ := fun x₀ => h w x' x₀
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  calc ∑ x₀, ∑ s : Tw × Tw, bendPass c b (w, x') (x₀, s) * (x x₀ * if s.1 = s.2 then 1 else 0)
      = ∑ x₀, x x₀ * ∑ s : Tw × Tw, bendPass c b (w, x') (x₀, s) * (if s.1 = s.2 then 1 else 0) := by
        refine Finset.sum_congr rfl fun x₀ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ x₀, x x₀ * ((if w.1 = w.2 then 1 else 0) * (1 : Matrix (fineWire d b) (fineWire d b) ℂ) x' x₀) := by
        simp only [h']
    _ = _ := by
        simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        split_ifs <;> simp

include hc hpass hmate wire isoK in
theorem bendPass_actual : bendPass c b ∈ X.palette.currentCodeMapBank
    (Fin.append (fun _ : Fin 1 => d.F.shore b) (Fin.append wT (wT ∘ Fin.rev)))
    (Fin.append (Fin.append wT (wT ∘ Fin.rev)) (fun _ : Fin 1 => d.F.shore b))
    (Fin.append 0 (Fin.append pT (fun i => -pT i.rev))) (Fin.append (Fin.append pT (fun i => -pT i.rev)) 0)
    (orderedProductChart (d.F.chart b) (orderedProductChart K (reverseDualProbeChart K)))
    (orderedProductChart (orderedProductChart K (reverseDualProbeChart K)) (d.F.chart b)) := by
  have dualWire := X.palette.currentCodeMapBank_dualWire wire
  exact X.palette.currentCodeMapBank_successiveCarrierPassage (d.F.isometry b) isoK
    (reverseDualProbeChart_isometry K isoK) hpass hmate wire dualWire

include hc hpass hmate wire isoK in
/-- **`R (1 ⊗ q) R^* = Σ_γ W_γ ⊗ P_γ`, `W_0 = q`**, at a wire with currents. -/
theorem bend_decompositionC {v : Tw → ℂ} (hv : v ≠ 0)
    (real : vcolG v ∈ X.palette.currentCodeMapBank Fin.elim0 wT Fin.elim0 pT emptyPacketChart K) :
    ∃ Wc : Fin (fineCount d b) → Matrix (Tw × Tw) (Tw × Tw) ℂ,
      bendPass c b * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ rightLineG v) * (bendPass c b)ᴴ =
        ∑ γ, Wc γ ⊗ₖ fineLabel d b γ ∧ Wc (fineZero d b) = rightLineG v := by
  have := nonempty_of_neG hv
  have wireD := X.palette.currentCodeMapBank_dualWire wire
  have wireK := X.palette.currentCodeMapBank_parallel wire wireD
  rw [Matrix.one_kronecker_one] at wireK
  have coeff := fine_transportedProjectionC d b (Fin.append wT (wT ∘ Fin.rev)) (Fin.append pT (fun i => -pT i.rev))
    (orderedProductChart K (reverseDualProbeChart K))
    (orderedProductChart_isometry _ _ isoK (reverseDualProbeChart_isometry K isoK)) wireK
    (bendPass_actual c hc b wT pT K isoK wire hpass hmate) (bendPass_unitary c hc b).1 (bendPass_unitary c hc b).2
    (bendPass_unit c hc b) (rightLineG_actual isoK wire hv real) (rightLineG_herm v) (rightLineG_idem hv)
    (rightLineG_ne hv)
  have span := fun s t => (fineAlgebra_eq_span d b _).mp (coeff s t)
  choose cc hcc using span
  set Q := bendPass c b * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ rightLineG v) * (bendPass c b)ᴴ
    with hQ
  have dec : Q = ∑ γ, (Matrix.of fun s t => cc s t γ) ⊗ₖ fineLabel d b γ := by
    ext ⟨s, x⟩ ⟨t, y⟩
    have h := congrFun (congrFun (hcc s t) x) y
    simp only [Matrix.of_apply] at h
    rw [h, Matrix.sum_apply, Matrix.sum_apply]
    simp [Matrix.kroneckerMap_apply, Matrix.smul_apply]
  refine ⟨fun γ => Matrix.of fun s t => cc s t γ, dec, ?_⟩
  -- `W_0 = q`: both sides on `Y ⊗ 𝟙`
  have back : ∀ Y : Tw × Tw → ℂ, (bendPass c b)ᴴ *ᵥ (fun p => Y p.1) = fun p => Y p.2 := by
    intro Y
    calc (bendPass c b)ᴴ *ᵥ (fun p => Y p.1) = (bendPass c b)ᴴ *ᵥ (bendPass c b *ᵥ fun p => Y p.2) := by
          rw [bendPass_unit c hc b]
      _ = _ := by rw [Matrix.mulVec_mulVec, (bendPass_unitary c hc b).1, Matrix.one_mulVec]
  have lhs : ∀ Y : Tw × Tw → ℂ, Q *ᵥ (fun p => Y p.1) = fun p => (rightLineG v *ᵥ Y) p.1 := by
    intro Y
    rw [hQ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, back]
    have e : ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ rightLineG v) *ᵥ (fun p => Y p.2) =
        fun p => (rightLineG v *ᵥ Y) p.2 := by
      have := kron_mulVec_prod (1 : Matrix (fineWire d b) (fineWire d b) ℂ) (rightLineG v)
        (fun _ => (1 : ℂ)) Y
      simp only [one_mul, Matrix.one_mulVec] at this
      exact this
    rw [e, bendPass_unit c hc b]
  have ones : ∀ γ, fineLabel d b γ *ᵥ (fun _ => (1 : ℂ)) =
      if γ = fineZero d b then (fun _ => (1 : ℂ)) else (0 : fineWire d b → ℂ) :=
    fun γ => d.line b γ
  have rhs : ∀ Y : Tw × Tw → ℂ, Q *ᵥ (fun p => Y p.1) =
      fun p => ((Matrix.of fun s t => cc s t (fineZero d b)) *ᵥ Y) p.1 := by
    intro Y
    rw [dec, Matrix.sum_mulVec]
    funext p
    rw [Finset.sum_apply]
    have e : ∀ γ, ((Matrix.of fun s t => cc s t γ) ⊗ₖ fineLabel d b γ) *ᵥ (fun p => Y p.1) =
        fun p => ((Matrix.of fun s t => cc s t γ) *ᵥ Y) p.1 * (fineLabel d b γ *ᵥ fun _ => 1) p.2 := by
      intro γ
      have := kron_mulVec_prod (Matrix.of fun s t => cc s t γ) (fineLabel d b γ) Y (fun _ => (1 : ℂ))
      simp only [mul_one] at this
      exact this
    simp only [e, ones]
    rw [Finset.sum_eq_single (fineZero d b)]
    · simp
    · intro γ _ hγ
      simp [hγ]
    · simp
  have := d.nonempty b
  ext s t
  have := congrFun ((lhs fun p => if p = t then 1 else 0).symm.trans
    (rhs fun p => if p = t then 1 else 0)) (s, Classical.arbitrary _)
  simpa [Matrix.mulVec, dotProduct] using this.symm


include hc hpass hmate wire isoK in
/-- **(15.reader) at a wire with currents**: `R (x ⊗ E_v) = Σ_γ Z_γ ⊗ P_γ x` for every `x`, with `Z_0 = E_v`. -/
theorem bend_readerC {v : Tw → ℂ} (hv : v ≠ 0)
    (real : vcolG v ∈ X.palette.currentCodeMapBank Fin.elim0 wT Fin.elim0 pT emptyPacketChart K) :
    ∃ Z : Fin (fineCount d b) → (Tw × Tw → ℂ), Z (fineZero d b) = (fun p => lineProjG v p.1 p.2) ∧
      ∀ x : fineWire d b → ℂ, bendPass c b *ᵥ (fun r => x r.1 * lineProjG v r.2.1 r.2.2) =
        fun p => ∑ γ, Z γ p.1 * (fineLabel d b γ *ᵥ x) p.2 := by
  obtain ⟨Wc, dec, zero⟩ := bend_decompositionC c hc b wT pT K isoK wire hpass hmate hv real
  set Ω : Tw × Tw → ℂ := fun p => if p.1 = p.2 then 1 else 0 with hΩ
  refine ⟨fun γ => Wc γ *ᵥ Ω, by simp only []; rw [zero, hΩ, rightLineG_cup], fun x => ?_⟩
  have back : (bendPass c b)ᴴ *ᵥ (fun p => Ω p.1 * x p.2) = fun r => x r.1 * Ω r.2 := by
    have h := bendPass_cup c hc b x
    calc (bendPass c b)ᴴ *ᵥ (fun p => Ω p.1 * x p.2)
        = (bendPass c b)ᴴ *ᵥ (bendPass c b *ᵥ fun r => x r.1 * Ω r.2) := by rw [hΩ, h]
      _ = _ := by rw [Matrix.mulVec_mulVec, (bendPass_unitary c hc b).1, Matrix.one_mulVec]
  have mid : ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ rightLineG v) *ᵥ (fun r => x r.1 * Ω r.2) =
      fun r => x r.1 * lineProjG v r.2.1 r.2.2 := by
    rw [kron_mulVec_prod, Matrix.one_mulVec, hΩ, rightLineG_cup]
  have key := congrArg (fun M => M *ᵥ (fun p => Ω p.1 * x p.2)) dec
  simp only at key
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, back, mid] at key
  rw [key, Matrix.sum_mulVec]
  funext p
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [kron_mulVec_prod]


end SymPlGH.Paper.Section15Steps

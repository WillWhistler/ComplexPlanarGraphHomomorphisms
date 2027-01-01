module

public import SymPlGH.Paper.Section15StepsNeutral
public import SymPlGH.Paper.Section15StepsLiftsBase
public import SymPlGH.Paper.Section13StepsDualYB

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.30, first part: the passage through the matrices and the reader (15.reader)

Let `T` be a wire that the fine classes of a side pass (`FinePassedWire`).

* `FinePassedWire.pass_isPassage`: the passage of the fine classes through `T` is a passage in the
  sense of Section 13 (unitary, natural for the product, rows of its array summing to `1`);
* `FinePassedWire.mate_eq`, `FinePassedWire.mate_passage`: the realisable passage through the dual wire for which the pair passes
  the cup of `T` is the mate of the passage; so it is a passage of the dual wire;
* `FinePassedWire.matPass`: the passage `R : D ⊗ End(T) → End(T) ⊗ D` through the matrices of `T`,
  made of the passage and its mate; it is realisable and unitary, carries `𝟙` across and carries
  the identity matrix across;
* `FinePassedWire.matPass_decomposition`: for a realisable unit vector `v` of `T` and `q` the right
  multiplication by `E_v = v v^*`, `R (1 ⊗ q) R^* = Σ_γ W_γ ⊗ P_γ` with `W_0 = q`;
* `FinePassedWire.fine_reader`: **(15.reader)**, `R (x ⊗ E_v) = Σ_γ Z_γ ⊗ P_γ x` for every `x`, with
  `Z_0 = E_v`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Classical Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  {d : FineCodeData X CR CL}

namespace FineSidesWire

variable {B : Bool → Prop} (W : FineSidesWire d B) (b : Bool)

/-- The rows of the array of the passage sum to `1`: the passage carries `𝟙` across. -/
theorem pass_rowSum (hb : B b) (a : fineWire d b) : ∑ x, passageBlock (W.pass b) a x = 1 := by
  ext u t
  have h := congrFun (W.pass_unit b hb (fun t' => if t' = t then 1 else 0)) (u, a)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [Matrix.sum_apply, Matrix.one_apply]
  simpa [passageBlock] using h

/-- **The passage of the fine classes through `T` is a passage** in the sense of Section 13. -/
theorem pass_isPassage (hb : B b) : SymPlGH.Paper.StepsDualYB.IsPassage (W.pass b) :=
  ⟨(W.pass_unitary b hb).1, (W.pass_unitary b hb).2, W.pass_mul b hb, W.pass_rowSum b hb⟩

/-- **The passage through the dual wire is the mate** of the passage, by the cup of `T`. -/
theorem mate_eq (hb : B b) : W.mate b = SymPlGH.Paper.StepsDualYB.mate (W.pass b) := by
  refine mate_of_cup (SymPlGH.Paper.StepsDualYB.blocks_of_isPassage (W.pass_isPassage b hb)) ?_
  intro a a'
  ext u1 u2
  have h := congrFun (W.mate_cup b hb (fun y => if y = a' then 1 else 0)) ((u1, u2), a)
  simp only [successiveCarrierPassage, successiveCablePassage, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, passageBlock, Matrix.mul_apply] at h
  simp only [star_sum, star_mul', star_star, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero] at h
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, passageBlock]
  have e : (if a = a' then (1 : Matrix W.Tw W.Tw ℂ) else 0) u1 u2 =
      if a = a' then (if u1 = u2 then 1 else 0) else 0 := by
    by_cases h1 : a = a' <;> by_cases h2 : u1 = u2 <;> simp [h1, h2, Matrix.one_apply]
  rw [e, ← h, Finset.sum_comm]

/-- **The mate is a passage** of the dual wire; in particular it is unitary. -/
theorem mate_passage (hb : B b) : SymPlGH.Paper.StepsDualYB.IsPassage (W.mate b) := by
  rw [W.mate_eq b hb]
  exact SymPlGH.Paper.StepsDualYB.mate_isPassage (W.pass_isPassage b hb)

/-- **The passage `R` of the fine classes through the matrices `End(T) = T ⊗ Tᵛ`**, made of the
passage and its mate. -/
def matPass : Matrix ((W.Tw × W.Tw) × fineWire d b) (fineWire d b × (W.Tw × W.Tw)) ℂ :=
  successiveCarrierPassage (W.pass b) (W.mate b)

theorem matPass_unitary (hb : B b) : (W.matPass b)ᴴ * W.matPass b = 1 ∧ W.matPass b * (W.matPass b)ᴴ = 1 :=
  successiveCarrierPassage_unitary (W.pass b) (W.mate b) (W.pass_unitary b hb).1 (W.pass_unitary b hb).2
    (W.mate_passage b hb).1 (W.mate_passage b hb).2.1

theorem matPass_apply (u1 u2 : W.Tw) (x x' : fineWire d b) (t1 t2 : W.Tw) :
    W.matPass b ((u1, u2), x) (x', (t1, t2)) = ∑ e, W.pass b (u1, e) (x', t1) * W.mate b (u2, x) (e, t2) := by
  simp only [matPass, successiveCarrierPassage, successiveCablePassage, Matrix.conjTranspose_apply,
    passageBlock, Matrix.mul_apply, star_sum, star_mul', star_star]

/-- **`R` carries `𝟙` across**: `R (𝟙 ⊗ c) = c ⊗ 𝟙` for every matrix `c` of `T`. -/
theorem matPass_unit (hb : B b) (c : W.Tw × W.Tw → ℂ) :
    W.matPass b *ᵥ (fun r => c r.2) = fun p => c p.1 := by
  funext ⟨⟨u1, u2⟩, x⟩
  have r1 : ∀ e t1, ∑ x', W.pass b (u1, e) (x', t1) = if u1 = t1 then 1 else 0 := by
    intro e t1
    have h := congrFun (congrFun (W.pass_rowSum b hb e) u1) t1
    simpa [Matrix.sum_apply, passageBlock, Matrix.one_apply] using h
  have r2 : ∀ t2, ∑ e, W.mate b (u2, x) (e, t2) = if u2 = t2 then 1 else 0 := by
    intro t2
    have h := congrFun (congrFun ((W.mate_passage b hb).2.2.2 x) u2) t2
    simpa [Matrix.sum_apply, passageBlock, Matrix.one_apply] using h
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, matPass_apply, Finset.sum_mul]
  calc ∑ x', ∑ t1, ∑ t2, ∑ e, W.pass b (u1, e) (x', t1) * W.mate b (u2, x) (e, t2) * c (t1, t2)
      = ∑ t1, ∑ t2, ∑ e, (∑ x', W.pass b (u1, e) (x', t1)) * W.mate b (u2, x) (e, t2) * c (t1, t2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t2 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ t1, (if u1 = t1 then 1 else 0) * ∑ t2, ∑ e, W.mate b (u2, x) (e, t2) * c (t1, t2) := by
        refine Finset.sum_congr rfl fun t1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t2 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [r1]
        ring
    _ = ∑ t2, (∑ e, W.mate b (u2, x) (e, t2)) * c (u1, t2) := by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
    _ = c (u1, u2) := by
        simp only [r2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **`R` carries the identity matrix across**: the pair passes the cup of `T`. -/
theorem matPass_cup (hb : B b) (x : fineWire d b → ℂ) :
    W.matPass b *ᵥ (fun r => x r.1 * (if r.2.1 = r.2.2 then 1 else 0)) =
      fun p => (if p.1.1 = p.1.2 then 1 else 0) * x p.2 :=
  W.mate_cup b hb x

/-- **`R` is realisable.** -/
theorem matPass_actual (hb : B b) : W.matPass b ∈ X.palette.currentCodeMapBank
    (Fin.append (fun _ : Fin 1 => d.F.shore b) (Fin.append W.word (W.word ∘ Fin.rev)))
    (Fin.append (Fin.append W.word (W.word ∘ Fin.rev)) (fun _ : Fin 1 => d.F.shore b)) 0 0
    (orderedProductChart (d.F.chart b) (orderedProductChart W.chart (reverseDualProbeChart W.chart)))
    (orderedProductChart (orderedProductChart W.chart (reverseDualProbeChart W.chart)) (d.F.chart b)) := by
  have first := W.pass_actual b hb
  have second := W.mate_actual b hb
  have dualWire := X.palette.currentCodeMapBank_dualWire W.wire
  rw [neg_rev_zero] at dualWire
  rw [← append_zero_zero (a := 1) (b := W.len), ← append_zero_zero (a := W.len) (b := 1)] at first
  rw [← append_zero_zero (a := 1) (b := W.len), ← append_zero_zero (a := W.len) (b := 1)] at second
  have h := X.palette.currentCodeMapBank_successiveCarrierPassage (d.F.isometry b) W.iso
    (reverseDualProbeChart_isometry W.chart W.iso) first second W.wire dualWire
  simp only [append_zero_zero] at h
  exact h



end FineSidesWire

namespace FinePassedWire

variable (W : FinePassedWire d) (b : Bool)

/-- The rows of the array of the passage sum to `1`: the passage carries `𝟙` across. -/
theorem pass_rowSum (a : fineWire d b) : ∑ x, passageBlock (W.pass b) a x = 1 :=
  FineSidesWire.pass_rowSum W.toSides b trivial a

/-- **The passage of the fine classes through `T` is a passage** in the sense of Section 13. -/
theorem pass_isPassage : SymPlGH.Paper.StepsDualYB.IsPassage (W.pass b) :=
  FineSidesWire.pass_isPassage W.toSides b trivial

/-- **The passage through the dual wire is the mate** of the passage, by the cup of `T`. -/
theorem mate_eq : W.mate b = SymPlGH.Paper.StepsDualYB.mate (W.pass b) :=
  FineSidesWire.mate_eq W.toSides b trivial

/-- **The mate is a passage** of the dual wire; in particular it is unitary. -/
theorem mate_passage : SymPlGH.Paper.StepsDualYB.IsPassage (W.mate b) :=
  FineSidesWire.mate_passage W.toSides b trivial

/-- **The passage `R` of the fine classes through the matrices `End(T) = T ⊗ Tᵛ`**, made of the
passage and its mate. -/
def matPass : Matrix ((W.Tw × W.Tw) × fineWire d b) (fineWire d b × (W.Tw × W.Tw)) ℂ :=
  successiveCarrierPassage (W.pass b) (W.mate b)

theorem matPass_unitary : (W.matPass b)ᴴ * W.matPass b = 1 ∧ W.matPass b * (W.matPass b)ᴴ = 1 :=
  FineSidesWire.matPass_unitary W.toSides b trivial

theorem matPass_apply (u1 u2 : W.Tw) (x x' : fineWire d b) (t1 t2 : W.Tw) :
    W.matPass b ((u1, u2), x) (x', (t1, t2)) = ∑ e, W.pass b (u1, e) (x', t1) * W.mate b (u2, x) (e, t2) :=
  FineSidesWire.matPass_apply W.toSides b u1 u2 x x' t1 t2

/-- **`R` carries `𝟙` across**: `R (𝟙 ⊗ c) = c ⊗ 𝟙` for every matrix `c` of `T`. -/
theorem matPass_unit (c : W.Tw × W.Tw → ℂ) :
    W.matPass b *ᵥ (fun r => c r.2) = fun p => c p.1 :=
  FineSidesWire.matPass_unit W.toSides b trivial c

/-- **`R` carries the identity matrix across**: the pair passes the cup of `T`. -/
theorem matPass_cup (x : fineWire d b → ℂ) :
    W.matPass b *ᵥ (fun r => x r.1 * (if r.2.1 = r.2.2 then 1 else 0)) =
      fun p => (if p.1.1 = p.1.2 then 1 else 0) * x p.2 :=
  FineSidesWire.matPass_cup W.toSides b trivial x

/-- **`R` is realisable.** -/
theorem matPass_actual : W.matPass b ∈ X.palette.currentCodeMapBank
    (Fin.append (fun _ : Fin 1 => d.F.shore b) (Fin.append W.word (W.word ∘ Fin.rev)))
    (Fin.append (Fin.append W.word (W.word ∘ Fin.rev)) (fun _ : Fin 1 => d.F.shore b)) 0 0
    (orderedProductChart (d.F.chart b) (orderedProductChart W.chart (reverseDualProbeChart W.chart)))
    (orderedProductChart (orderedProductChart W.chart (reverseDualProbeChart W.chart)) (d.F.chart b)) :=
  FineSidesWire.matPass_actual W.toSides b trivial


end FinePassedWire

/-- The Kronecker product acts on product vectors factor by factor. -/
theorem kron_mulVec_prod {A B C E : Type} [Fintype B] [Fintype E] (M : Matrix A B ℂ) (N : Matrix C E ℂ)
    (f : B → ℂ) (g : E → ℂ) :
    (M ⊗ₖ N) *ᵥ (fun p : B × E => f p.1 * g p.2) = fun p : A × C => (M *ᵥ f) p.1 * (N *ᵥ g) p.2 := by
  funext ⟨a, c⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

namespace FineSidesWire

variable {B : Bool → Prop} (W : FineSidesWire d B) (b : Bool)

/-- The column of a vector of `T`. -/
abbrev vcol (v : W.Tw → ℂ) : Matrix W.Tw Unit ℂ := Matrix.of fun t (_ : Unit) => v t

/-- **The projection `E_v = v v^* / ‖v‖²`** onto the line of a nonzero vector. -/
def lineProj (v : W.Tw → ℂ) : Matrix W.Tw W.Tw ℂ :=
  (∑ t, star (v t) * v t)⁻¹ • (W.vcol v * (W.vcol v)ᴴ)

theorem norm_sq_ne_zero {v : W.Tw → ℂ} (hv : v ≠ 0) : (∑ t, star (v t) * v t) ≠ 0 := by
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

theorem lineProj_herm (v : W.Tw → ℂ) : (W.lineProj v)ᴴ = W.lineProj v := by
  have hr : star (∑ t, star (v t) * v t) = ∑ t, star (v t) * v t := by
    simp only [star_sum, star_mul', star_star, mul_comm]
  rw [lineProj, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    star_inv₀, hr]

theorem lineProj_idem {v : W.Tw → ℂ} (hv : v ≠ 0) : W.lineProj v * W.lineProj v = W.lineProj v := by
  have hn := W.norm_sq_ne_zero hv
  have inner : (W.vcol v)ᴴ * W.vcol v = Matrix.of fun _ _ => ∑ t, star (v t) * v t := by
    ext u u'
    simp [Matrix.mul_apply]
  rw [lineProj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (W.vcol v)ᴴ,
    inner]
  have e : W.vcol v * ((Matrix.of fun _ _ => ∑ t, star (v t) * v t : Matrix Unit Unit ℂ) * (W.vcol v)ᴴ) =
      (∑ t, star (v t) * v t) • (W.vcol v * (W.vcol v)ᴴ) := by
    ext a c
    simp [Matrix.mul_apply, Fintype.sum_unique]
    ring
  rw [e, smul_smul]
  congr 1
  field_simp

theorem lineProj_ne {v : W.Tw → ℂ} (hv : v ≠ 0) : W.lineProj v ≠ 0 := by
  intro h0
  have hn := W.norm_sq_ne_zero hv
  apply hn
  have : (W.lineProj v).trace = 1 := by
    rw [lineProj, Matrix.trace_smul, Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_unique, smul_eq_mul]
    exact inv_mul_cancel₀ hn
  rw [h0, Matrix.trace_zero] at this
  exact (zero_ne_one this).elim

/-- **`E_v` is realisable** for a realisable nonzero vector `v`. -/
theorem lineProj_actual {v : W.Tw → ℂ} (hv : v ≠ 0)
    (real : W.vcol v ∈ X.palette.currentCodeMapBank Fin.elim0 W.word 0 0 emptyPacketChart W.chart) :
    W.lineProj v ∈ X.palette.currentCodeMapBank W.word W.word 0 0 W.chart W.chart := by
  have adj := X.palette.currentCodeMapBank_adjoint X.mirror X.edge X.left X.right X.conj X.keep real
  have emptyIso : (emptyPacketChart : Matrix (Fin 0 → (Fin q ⊕ Fin q)) Unit ℂ)ᴴ * emptyPacketChart = 1 := by
    ext u u'
    simp [emptyPacketChart, Matrix.mul_apply]
  have h := X.palette.currentCodeMapBank_series (by convert emptyIso) adj real
  refine X.palette.currentCodeMapBank_of_scaled_idem W.iso ?_ (W.lineProj_idem hv) (W.lineProj_ne hv)
  refine ⟨∑ t, star (v t) * v t, W.norm_sq_ne_zero hv, ?_⟩
  rw [lineProj, smul_smul, mul_inv_cancel₀ (W.norm_sq_ne_zero hv), one_smul]
  exact h

/-- The right multiplication by `E_v` on the matrices `T ⊗ Tᵛ`: `1 ⊗ E_vᵀ`. -/
def rightLine (v : W.Tw → ℂ) : Matrix (W.Tw × W.Tw) (W.Tw × W.Tw) ℂ :=
  (1 : Matrix W.Tw W.Tw ℂ) ⊗ₖ (W.lineProj v)ᵀ

theorem rightLine_actual {v : W.Tw → ℂ} (hv : v ≠ 0)
    (real : W.vcol v ∈ X.palette.currentCodeMapBank Fin.elim0 W.word 0 0 emptyPacketChart W.chart) :
    W.rightLine v ∈ X.palette.currentCodeMapBank (Fin.append W.word (W.word ∘ Fin.rev))
      (Fin.append W.word (W.word ∘ Fin.rev)) 0 0 (orderedProductChart W.chart (reverseDualProbeChart W.chart))
      (orderedProductChart W.chart (reverseDualProbeChart W.chart)) := by
  have t := X.palette.currentCodeMapBank_dualTranspose (W.lineProj_actual hv real)
  rw [neg_rev_zero] at t
  have h := X.palette.currentCodeMapBank_parallel W.wire t
  rw [append_zero_zero] at h
  exact h

theorem rightLine_herm (v : W.Tw → ℂ) : (W.rightLine v)ᴴ = W.rightLine v := by
  have e : ((W.lineProj v)ᵀ)ᴴ = ((W.lineProj v)ᴴ)ᵀ := by
    ext i j
    simp
  rw [rightLine, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, e, W.lineProj_herm]

theorem rightLine_idem {v : W.Tw → ℂ} (hv : v ≠ 0) : W.rightLine v * W.rightLine v = W.rightLine v := by
  rw [rightLine, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.transpose_mul, W.lineProj_idem hv]

theorem rightLine_ne {v : W.Tw → ℂ} (hv : v ≠ 0) : W.rightLine v ≠ 0 := by
  intro h0
  apply W.lineProj_ne hv
  obtain ⟨t⟩ : Nonempty W.Tw := by
    by_contra hn
    apply hv
    funext t
    exact absurd ⟨t⟩ hn
  ext a c
  have := congrFun (congrFun h0 (t, c)) (t, a)
  simpa [rightLine, Matrix.kroneckerMap_apply] using this

theorem nonempty_of_ne {v : W.Tw → ℂ} (hv : v ≠ 0) : Nonempty W.Tw := by
  by_contra hn
  apply hv
  funext t
  exact absurd ⟨t⟩ hn

/-- **`R (1 ⊗ q) R^* = Σ_γ W_γ ⊗ P_γ`** (Lemma 15.27(ii) at `U = End(T)`), `q` the right
multiplication by `E_v`; and `W_0 = q`. -/
theorem matPass_decomposition (hb : B b) {v : W.Tw → ℂ} (hv : v ≠ 0)
    (real : W.vcol v ∈ X.palette.currentCodeMapBank Fin.elim0 W.word 0 0 emptyPacketChart W.chart) :
    ∃ Wc : Fin (fineCount d b) → Matrix (W.Tw × W.Tw) (W.Tw × W.Tw) ℂ,
      W.matPass b * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ W.rightLine v) * (W.matPass b)ᴴ =
        ∑ γ, Wc γ ⊗ₖ fineLabel d b γ ∧ Wc (fineZero d b) = W.rightLine v := by
  have := W.nonempty_of_ne hv
  have wireD := X.palette.currentCodeMapBank_dualWire W.wire
  rw [neg_rev_zero] at wireD
  have wireK := X.palette.currentCodeMapBank_parallel W.wire wireD
  rw [append_zero_zero, Matrix.one_kronecker_one] at wireK
  have coeff := fine_transportedProjection d b (Fin.append W.word (W.word ∘ Fin.rev))
    (orderedProductChart W.chart (reverseDualProbeChart W.chart))
    (orderedProductChart_isometry _ _ W.iso (reverseDualProbeChart_isometry W.chart W.iso)) wireK
    (W.matPass_actual b hb) (W.matPass_unitary b hb).1 (W.matPass_unitary b hb).2 (W.matPass_unit b hb)
    (W.rightLine_actual hv real) (W.rightLine_herm v) (W.rightLine_idem hv) (W.rightLine_ne hv)
  have span := fun s t => (fineAlgebra_eq_span d b _).mp (coeff s t)
  choose c hc using span
  set Q := W.matPass b * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ W.rightLine v) * (W.matPass b)ᴴ
    with hQ
  have dec : Q = ∑ γ, (Matrix.of fun s t => c s t γ) ⊗ₖ fineLabel d b γ := by
    ext ⟨s, x⟩ ⟨t, y⟩
    have h := congrFun (congrFun (hc s t) x) y
    simp only [Matrix.of_apply] at h
    rw [h, Matrix.sum_apply, Matrix.sum_apply]
    simp [Matrix.kroneckerMap_apply, Matrix.smul_apply]
  refine ⟨fun γ => Matrix.of fun s t => c s t γ, dec, ?_⟩
  -- `W_0 = q`: both sides on `Y ⊗ 𝟙`
  have back : ∀ Y : W.Tw × W.Tw → ℂ, (W.matPass b)ᴴ *ᵥ (fun p => Y p.1) = fun p => Y p.2 := by
    intro Y
    calc (W.matPass b)ᴴ *ᵥ (fun p => Y p.1) = (W.matPass b)ᴴ *ᵥ (W.matPass b *ᵥ fun p => Y p.2) := by
          rw [W.matPass_unit b hb]
      _ = _ := by rw [Matrix.mulVec_mulVec, (W.matPass_unitary b hb).1, Matrix.one_mulVec]
  have lhs : ∀ Y : W.Tw × W.Tw → ℂ, Q *ᵥ (fun p => Y p.1) = fun p => (W.rightLine v *ᵥ Y) p.1 := by
    intro Y
    rw [hQ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, back]
    have e : ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ W.rightLine v) *ᵥ (fun p => Y p.2) =
        fun p => (W.rightLine v *ᵥ Y) p.2 := by
      have := kron_mulVec_prod (1 : Matrix (fineWire d b) (fineWire d b) ℂ) (W.rightLine v)
        (fun _ => (1 : ℂ)) Y
      simp only [one_mul, Matrix.one_mulVec] at this
      exact this
    rw [e, W.matPass_unit b hb]
  have ones : ∀ γ, fineLabel d b γ *ᵥ (fun _ => (1 : ℂ)) =
      if γ = fineZero d b then (fun _ => (1 : ℂ)) else (0 : fineWire d b → ℂ) :=
    fun γ => d.line b γ
  have rhs : ∀ Y : W.Tw × W.Tw → ℂ, Q *ᵥ (fun p => Y p.1) =
      fun p => ((Matrix.of fun s t => c s t (fineZero d b)) *ᵥ Y) p.1 := by
    intro Y
    rw [dec, Matrix.sum_mulVec]
    funext p
    rw [Finset.sum_apply]
    have e : ∀ γ, ((Matrix.of fun s t => c s t γ) ⊗ₖ fineLabel d b γ) *ᵥ (fun p => Y p.1) =
        fun p => ((Matrix.of fun s t => c s t γ) *ᵥ Y) p.1 * (fineLabel d b γ *ᵥ fun _ => 1) p.2 := by
      intro γ
      have := kron_mulVec_prod (Matrix.of fun s t => c s t γ) (fineLabel d b γ) Y (fun _ => (1 : ℂ))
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

theorem rightLine_cup (v : W.Tw → ℂ) :
    W.rightLine v *ᵥ (fun p : W.Tw × W.Tw => if p.1 = p.2 then 1 else 0) = fun p => W.lineProj v p.1 p.2 := by
  funext ⟨s, t⟩
  simp only [rightLine, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.transpose_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']

/-- **(15.reader)**: for a realisable nonzero vector `v` of `T`, `R (x ⊗ E_v) = Σ_γ Z_γ ⊗ P_γ x` for
every vector `x` of the fine wire, with `Z_0 = E_v`. -/
theorem fine_reader (hb : B b) {v : W.Tw → ℂ} (hv : v ≠ 0)
    (real : W.vcol v ∈ X.palette.currentCodeMapBank Fin.elim0 W.word 0 0 emptyPacketChart W.chart) :
    ∃ Z : Fin (fineCount d b) → (W.Tw × W.Tw → ℂ), Z (fineZero d b) = (fun p => W.lineProj v p.1 p.2) ∧
      ∀ x : fineWire d b → ℂ, W.matPass b *ᵥ (fun r => x r.1 * W.lineProj v r.2.1 r.2.2) =
        fun p => ∑ γ, Z γ p.1 * (fineLabel d b γ *ᵥ x) p.2 := by
  obtain ⟨Wc, dec, zero⟩ := W.matPass_decomposition b hb hv real
  set Ω : W.Tw × W.Tw → ℂ := fun p => if p.1 = p.2 then 1 else 0 with hΩ
  refine ⟨fun γ => Wc γ *ᵥ Ω, by simp only []; rw [zero, hΩ, W.rightLine_cup], fun x => ?_⟩
  have back : (W.matPass b)ᴴ *ᵥ (fun p => Ω p.1 * x p.2) = fun r => x r.1 * Ω r.2 := by
    have h := W.matPass_cup b hb x
    calc (W.matPass b)ᴴ *ᵥ (fun p => Ω p.1 * x p.2)
        = (W.matPass b)ᴴ *ᵥ (W.matPass b *ᵥ fun r => x r.1 * Ω r.2) := by rw [hΩ, h]
      _ = _ := by rw [Matrix.mulVec_mulVec, (W.matPass_unitary b hb).1, Matrix.one_mulVec]
  have mid : ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ W.rightLine v) *ᵥ (fun r => x r.1 * Ω r.2) =
      fun r => x r.1 * W.lineProj v r.2.1 r.2.2 := by
    rw [kron_mulVec_prod, Matrix.one_mulVec, hΩ, W.rightLine_cup]
  have key := congrArg (fun M => M *ᵥ (fun p => Ω p.1 * x p.2)) dec
  simp only at key
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, back, mid] at key
  rw [key, Matrix.sum_mulVec]
  funext p
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [kron_mulVec_prod]



end FineSidesWire

namespace FinePassedWire

variable (W : FinePassedWire d) (b : Bool)

/-- The column of a vector of `T`. -/
abbrev vcol (v : W.Tw → ℂ) : Matrix W.Tw Unit ℂ := Matrix.of fun t (_ : Unit) => v t

/-- **The projection `E_v = v v^* / ‖v‖²`** onto the line of a nonzero vector. -/
def lineProj (v : W.Tw → ℂ) : Matrix W.Tw W.Tw ℂ :=
  (∑ t, star (v t) * v t)⁻¹ • (W.vcol v * (W.vcol v)ᴴ)

theorem norm_sq_ne_zero {v : W.Tw → ℂ} (hv : v ≠ 0) : (∑ t, star (v t) * v t) ≠ 0 :=
  FineSidesWire.norm_sq_ne_zero W.toSides hv

theorem lineProj_herm (v : W.Tw → ℂ) : (W.lineProj v)ᴴ = W.lineProj v :=
  FineSidesWire.lineProj_herm W.toSides v

theorem lineProj_idem {v : W.Tw → ℂ} (hv : v ≠ 0) : W.lineProj v * W.lineProj v = W.lineProj v :=
  FineSidesWire.lineProj_idem W.toSides hv

theorem lineProj_ne {v : W.Tw → ℂ} (hv : v ≠ 0) : W.lineProj v ≠ 0 :=
  FineSidesWire.lineProj_ne W.toSides hv

/-- **`E_v` is realisable** for a realisable nonzero vector `v`. -/
theorem lineProj_actual {v : W.Tw → ℂ} (hv : v ≠ 0)
    (real : W.vcol v ∈ X.palette.currentCodeMapBank Fin.elim0 W.word 0 0 emptyPacketChart W.chart) :
    W.lineProj v ∈ X.palette.currentCodeMapBank W.word W.word 0 0 W.chart W.chart :=
  FineSidesWire.lineProj_actual W.toSides hv real

/-- The right multiplication by `E_v` on the matrices `T ⊗ Tᵛ`: `1 ⊗ E_vᵀ`. -/
def rightLine (v : W.Tw → ℂ) : Matrix (W.Tw × W.Tw) (W.Tw × W.Tw) ℂ :=
  (1 : Matrix W.Tw W.Tw ℂ) ⊗ₖ (W.lineProj v)ᵀ

theorem rightLine_actual {v : W.Tw → ℂ} (hv : v ≠ 0)
    (real : W.vcol v ∈ X.palette.currentCodeMapBank Fin.elim0 W.word 0 0 emptyPacketChart W.chart) :
    W.rightLine v ∈ X.palette.currentCodeMapBank (Fin.append W.word (W.word ∘ Fin.rev))
      (Fin.append W.word (W.word ∘ Fin.rev)) 0 0 (orderedProductChart W.chart (reverseDualProbeChart W.chart))
      (orderedProductChart W.chart (reverseDualProbeChart W.chart)) :=
  FineSidesWire.rightLine_actual W.toSides hv real

theorem rightLine_herm (v : W.Tw → ℂ) : (W.rightLine v)ᴴ = W.rightLine v :=
  FineSidesWire.rightLine_herm W.toSides v

theorem rightLine_idem {v : W.Tw → ℂ} (hv : v ≠ 0) : W.rightLine v * W.rightLine v = W.rightLine v :=
  FineSidesWire.rightLine_idem W.toSides hv

theorem rightLine_ne {v : W.Tw → ℂ} (hv : v ≠ 0) : W.rightLine v ≠ 0 :=
  FineSidesWire.rightLine_ne W.toSides hv

theorem nonempty_of_ne {v : W.Tw → ℂ} (hv : v ≠ 0) : Nonempty W.Tw :=
  FineSidesWire.nonempty_of_ne W.toSides hv

/-- **`R (1 ⊗ q) R^* = Σ_γ W_γ ⊗ P_γ`** (Lemma 15.27(ii) at `U = End(T)`), `q` the right
multiplication by `E_v`; and `W_0 = q`. -/
theorem matPass_decomposition {v : W.Tw → ℂ} (hv : v ≠ 0)
    (real : W.vcol v ∈ X.palette.currentCodeMapBank Fin.elim0 W.word 0 0 emptyPacketChart W.chart) :
    ∃ Wc : Fin (fineCount d b) → Matrix (W.Tw × W.Tw) (W.Tw × W.Tw) ℂ,
      W.matPass b * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ W.rightLine v) * (W.matPass b)ᴴ =
        ∑ γ, Wc γ ⊗ₖ fineLabel d b γ ∧ Wc (fineZero d b) = W.rightLine v :=
  FineSidesWire.matPass_decomposition W.toSides b trivial hv real

theorem rightLine_cup (v : W.Tw → ℂ) :
    W.rightLine v *ᵥ (fun p : W.Tw × W.Tw => if p.1 = p.2 then 1 else 0) = fun p => W.lineProj v p.1 p.2 :=
  FineSidesWire.rightLine_cup W.toSides v

/-- **(15.reader)**: for a realisable nonzero vector `v` of `T`, `R (x ⊗ E_v) = Σ_γ Z_γ ⊗ P_γ x` for
every vector `x` of the fine wire, with `Z_0 = E_v`. -/
theorem fine_reader {v : W.Tw → ℂ} (hv : v ≠ 0)
    (real : W.vcol v ∈ X.palette.currentCodeMapBank Fin.elim0 W.word 0 0 emptyPacketChart W.chart) :
    ∃ Z : Fin (fineCount d b) → (W.Tw × W.Tw → ℂ), Z (fineZero d b) = (fun p => W.lineProj v p.1 p.2) ∧
      ∀ x : fineWire d b → ℂ, W.matPass b *ᵥ (fun r => x r.1 * W.lineProj v r.2.1 r.2.2) =
        fun p => ∑ γ, Z γ p.1 * (fineLabel d b γ *ᵥ x) p.2 :=
  FineSidesWire.fine_reader W.toSides b trivial hv real


end FinePassedWire

end SymPlGH.Paper.Section15Steps

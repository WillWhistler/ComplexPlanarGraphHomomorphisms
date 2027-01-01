module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCode
public import SymPlGH.Evaluation.Odd.Structure.AlgebraChartR
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreMirrorMembers
public import SymPlGH.Core.RestrictedProbePassageLaw
public import SymPlGH.Core.RestrictedProbePassageUnitary
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.Opened.Notation

/-!
# The right letters of a new code by transport along the source

Section 15 (`W := F(V)`, identified with `F(V_(R,-1))` through the opening of the source `U`, and
`W^v := F(V^v)`; the bundles have actual half-passages through `V` and `V^v`, with the source identification; the
source identification of the mirror shore), Lemma 15.17 (the readers on the opened pair are actual), Lemma 13.19.

The left letter `l(L, u)` of charge `±1` is carried at the grade of `u`, the right letter `l(R, u)` at the grade of
`−u`, and the two letters of one kept grade are identified by the unitary of the grade (`srcMat`): the normalized source
`U = H / √q` at the grade `1` (`W = F(V)` is `F(V_(R,-1))` read along `U`) and its conjugate `Ū` at the grade `N − 1`.
It is unitary (`srcMat_unitary`, `srcMat_iso`) and a map of the outer carriers of its grade (`srcMat_hom`, from the
source identification of the matrices of the shores), and the unitary of the dual grade is the conjugate unitary
(`srcMat_dual`). Up to the period two the two kept grades agree and the core is real, its entries being `N`-th roots of
unity (`core_star_of_le_two`), so this holds at every period.

A new code given at the left letters (`LeftOpenedCode`: the data of `OpenedCode` at the letters `W = W_1` and
`Wᵛ = W_(N−1)`, with the reading of `W` by `O_R` along the source, `readerNewR`) is a new code
(`LeftOpenedCode.toOpenedCode`): the half-passage through the right carrier of a grade is the one through the left
carrier read along the unitary of the grade (`toOpenedCode_passV`), and so is the half-passage at the opened word at a
right letter (`toOpenedCode_passA_right`, `toOpenedCode_passA_transport`). Reading the letter along a unitary keeps the
passage laws, the mates, the ranges, the compressions and old naturality (`passLaws_restrictProbePassage`,
`restrictProbePassage_mate`, `restrictProbePassage_range`, `compress_restrictProbePassage`,
`hom_restrictProbePassage`); the core intertwines a passage with its reading along `U` (`source_restrictProbePassage`);
a reader natural for the transported reader is natural for the transported passage (`reader_restrictProbePassage`);
and the member of the half-passage at a right letter is the series of the source turn `H` and its adjoint, each beside
the identity of the opened word, around the member at the left letter (at the grade `N − 1` their conjugates, through
the conjugation of the local palette), the scale entering as the rational `1 / q` (`passA_right_mem`). Conversely a new
code whose right data are read along the source is given by its left letters (`LeftOpenedCode.ofOpenedCode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces Word
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}

/-! ## The unitaries of the letters of the kept grades -/

section Source

variable (D) in
/-- **The unitary of the letters of a kept grade** (for Lemma 15.17): the normalized source
`U = H / √q` at the grade `1`
(`W = F(V)` is identified with `F(V_(R,-1))` through the opening of `U`) and its conjugate at the grade `N − 1`
(`Wᵛ = F(Vᵛ)` with `F(V_(R,1))`). -/
def srcMat (m : Charged.KeptGrade period) : Matrix (Fin q) (Fin q) ℂ :=
  if m.1 = 1 % period then OddSupportPair.ShoreMatrices.srcU D else (OddSupportPair.ShoreMatrices.srcU D).map star

/-- **The core and its conjugate as the source of a kept grade**: the source of the grade `1` is `H` and that of the
grade `N − 1` is `H̄`, before the normalization by `1 / √q`. -/
def srcCore (D : FramedProductData P R₀) (m : Charged.KeptGrade period) : Matrix (Fin q) (Fin q) ℂ :=
  if m.1 = 1 % period then core D.presentation else (core D.presentation).map star

/-- The unitary of a kept grade is its source scaled by `1 / √q`. -/
theorem srcMat_eq_smul (m : Charged.KeptGrade period) : srcMat D m = hadamardClassScale (Fin q) • srcCore D m := by
  unfold srcMat srcCore
  split
  · rfl
  · ext i j
    show star (hadamardClassScale (Fin q) * core D.presentation i j) = hadamardClassScale (Fin q) *
      star (core D.presentation i j)
    rw [star_mul', hadamardClassScale_adjoint, mul_comm]

/-- At a grade other than `1 % N` the kept grade is `N − 1` and `N ≥ 3`. -/
theorem keptGrade_ne_one {m : Charged.KeptGrade period} (h : m.1 ≠ 1 % period) : m.1 = period - 1 ∧ 3 ≤ period := by
  rcases m.2 with h' | h'
  · exact absurd h' h
  · refine ⟨h', ?_⟩
    by_contra hlt
    have hN := Nat.pos_of_ne_zero (NeZero.ne period)
    interval_cases period
    · exact h (h'.trans rfl)
    · exact h (h'.trans rfl)

/-- Up to two the kept grades agree: `1 % N = N − 1`. -/
theorem kept_one_eq_last_of_le_two (h : period ≤ 2) : 1 % period = period - 1 := by
  have hN := Nat.pos_of_ne_zero (NeZero.ne period)
  interval_cases period <;> rfl

/-- **The unitary of a kept grade is unitary** (`H / √q` is unitary for the Hadamard core). -/
theorem srcMat_unitary {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
    {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport} [Nonempty pair.rightSupport]
    (M : pair.ShoreMatrices C finite charts) (m : Charged.KeptGrade period) :
    srcMat D m * (srcMat D m)ᴴ = 1 := by
  unfold srcMat
  split
  · exact M.srcU_unitary.2
  · exact M.srcUbar_unitary.2

/-- The unitary of a kept grade is an isometry. -/
theorem srcMat_iso {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
    {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport} [Nonempty pair.rightSupport]
    (M : pair.ShoreMatrices C finite charts) (m : Charged.KeptGrade period) :
    (srcMat D m)ᴴ * srcMat D m = 1 := by
  unfold srcMat
  split
  · exact M.srcU_unitary.1
  · exact M.srcUbar_unitary.1

/-- **Up to the period two the core is real**: its entries are `N`-th roots of unity (the entry period of the cyclic
presentation), hence `±1`. -/
theorem core_star_of_le_two (C : FramedCyclicPresentation D period) (h : period ≤ 2) (i j : Fin q) :
    star (core D.presentation i j) = core D.presentation i j := by
  have e : core D.presentation i j ^ period = 1 := by
    show D.presentation.field.complexEmbedding (D.presentation.block i j) ^ period = 1
    rw [← map_pow, C.entryPeriodic i j, map_one]
  have hN := Nat.pos_of_ne_zero (NeZero.ne period)
  interval_cases period
  · rw [pow_one] at e
    rw [e, star_one]
  · have e2 : core D.presentation i j * core D.presentation i j = 1 := by rw [← pow_two]; exact e
    rcases mul_self_eq_one_iff.mp e2 with h1 | h1 <;> rw [h1] <;> simp

/-- Up to the period two the source is real. -/
theorem srcU_map_star_of_le_two (C : FramedCyclicPresentation D period) (h : period ≤ 2) :
    (OddSupportPair.ShoreMatrices.srcU D).map star = OddSupportPair.ShoreMatrices.srcU D := by
  ext i j
  show star (hadamardClassScale (Fin q) * core D.presentation i j) = hadamardClassScale (Fin q) *
    core D.presentation i j
  rw [star_mul', hadamardClassScale_adjoint, core_star_of_le_two C h, mul_comm]

/-- At the grade `N − 1` the unitary is the conjugate source, also up to the period two. -/
theorem srcMat_of_sub_one (C : FramedCyclicPresentation D period) {m : Charged.KeptGrade period}
    (h : m.1 = period - 1) : srcMat D m = (OddSupportPair.ShoreMatrices.srcU D).map star := by
  unfold srcMat
  split
  · next h' =>
    have hle : period ≤ 2 := by
      by_contra hlt
      have h1 : 1 % period = 1 := Nat.mod_eq_of_lt (by omega)
      omega
    exact (srcU_map_star_of_le_two C hle).symm
  · rfl

/-- **The unitary of the dual kept grade is the conjugate unitary** (the mates of Section 15). Above the period two
the source and its conjugate are exchanged; up to it the two kept grades agree and the source is real. -/
theorem srcMat_dual (C : FramedCyclicPresentation D period) (m : Charged.KeptGrade period) :
    srcMat D (Charged.KeptGrade.dual period m) = (srcMat D m).map star := by
  have hN := Nat.pos_of_ne_zero (NeZero.ne period)
  by_cases hle : period ≤ 2
  · have hm : m.1 = 1 % period := by
      rcases m.2 with h' | h'
      · exact h'
      · exact h'.trans (kept_one_eq_last_of_le_two hle).symm
    have hd : (Charged.KeptGrade.dual period m).1 = 1 % period := by
      rw [Charged.KeptGrade.dual_val, hm]
      interval_cases period <;> rfl
    unfold srcMat
    rw [ite_eq_left hd, ite_eq_left hm, srcU_map_star_of_le_two C hle]
  · by_cases hm : m.1 = 1 % period
    · have h1 : 1 % period = 1 := Nat.mod_eq_of_lt (by omega)
      have hd : (Charged.KeptGrade.dual period m).1 = period - 1 := by
        rw [Charged.KeptGrade.dual_val, hm, h1]
        exact Nat.mod_eq_of_lt (by omega)
      rw [srcMat_of_sub_one C hd]
      unfold srcMat
      rw [ite_eq_left hm]
    · obtain ⟨hm', -⟩ := keptGrade_ne_one hm
      have hd : (Charged.KeptGrade.dual period m).1 = 1 % period := by
        rw [Charged.KeptGrade.dual_val, hm', show period - (period - 1) = 1 by omega]
      unfold srcMat
      rw [ite_eq_left hd, ite_eq_right hm, Matrix.map_map]
      ext i j
      simp

/-- The conjugate source is the conjugate core scaled by `1 / √q`. -/
theorem srcU_map_star_eq :
    (OddSupportPair.ShoreMatrices.srcU D).map star = hadamardClassScale (Fin q) • (core D.presentation).map star := by
  ext i j
  show star (hadamardClassScale (Fin q) * core D.presentation i j) = hadamardClassScale (Fin q) *
    star (core D.presentation i j)
  rw [star_mul', hadamardClassScale_adjoint, mul_comm]

/-- **The unitary of a kept grade is a map of the outer carriers of that grade** (Section 15, the source
identification of the matrices of the shores, Section 15): `H : V_(R,-1) → V` at the grade `1` and
`H̄ : V_(R,1) → Vᵛ` at the grade
`N − 1`, scaled by `1 / √q`. -/
theorem srcMat_hom {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
    {S : ChargedSupportInputs D period pair} (M : pair.ShoreMatrices C finite S.charts)
    (m : Charged.KeptGrade period) : Carrier.Hom (S.V m.1) (S.W m.1) (srcMat D m) := by
  by_cases h : m.1 = period - 1
  · rw [srcMat_of_sub_one C h, srcU_map_star_eq, h]
    have hv := M.srcRv_hom
    rw [rightRv_eq M, leftLv_eq M] at hv
    exact hv.smul _
  · have hm : m.1 = 1 % period := m.2.resolve_right h
    have h1 : m.1 = 1 := by
      have hN := Nat.pos_of_ne_zero (NeZero.ne period)
      rcases Nat.lt_or_ge 2 period with h2 | h2
      · exact hm.trans (Nat.mod_eq_of_lt (by omega))
      · exact absurd (hm.trans (kept_one_eq_last_of_le_two h2)) h
    unfold srcMat
    rw [ite_eq_left hm, h1]
    have hv := M.srcR1_hom
    rw [rightR1_eq M, leftL1_eq M] at hv
    exact hv.smul _

end Source

/-! ## Passages read along a unitary of the letter -/

section Transport

variable {Y H O : Type} [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O]

/-- The passage across the empty cable is kept by reading the letter along an isometry. -/
theorem restrictProbePassage_unitCarrier (u : Matrix Y Y ℂ) (hu : uᴴ * u = 1) :
    restrictProbePassage u (unitCarrierPassage (H := Y)) = unitCarrierPassage (H := Y) := by
  ext ⟨y, ⟨⟩⟩ ⟨⟨⟩, y'⟩
  have hb : passageBlock (unitCarrierPassage (H := Y)) () () = 1 := by
    ext a b
    simp [passageBlock, unitCarrierPassage, Matrix.one_apply]
  change (uᴴ * passageBlock (unitCarrierPassage (H := Y)) () () * u) y y' = _
  rw [hb, Matrix.mul_one, hu]
  simp [unitCarrierPassage, Matrix.one_apply]

/-- A coisometric letter keeps every vector of its range: the condition of the restriction of a passage to a host. -/
theorem keeps_of_coisometry (u : Matrix Y Y ℂ) (hu : u * uᴴ = 1) (T : Matrix (Y × H) (H × Y) ℂ) :
    ∀ a b (v : Y → ℂ), ∃ w : Y → ℂ, passageBlock T a b *ᵥ (u *ᵥ v) = u *ᵥ w := fun a b v =>
  ⟨uᴴ *ᵥ (passageBlock T a b *ᵥ (u *ᵥ v)), by rw [Matrix.mulVec_mulVec _ u uᴴ, hu, Matrix.one_mulVec]⟩

/-- **The passage laws of a code are kept by reading the letter along a unitary** (Section 15: the half-passages
through the right carriers are those through the left carriers read along the source). -/
theorem passLaws_restrictProbePassage {K : FrobCode} {T : Matrix (Y × K.H) (K.H × Y) ℂ} (h : FrobPassLaws K T)
    (u : Matrix Y Y ℂ) (hu : u * uᴴ = 1) (hu' : uᴴ * u = 1) : FrobPassLaws K (restrictProbePassage u T) where
  iso := (restrictProbePassage_unitary u hu' T h.iso (keeps_of_coisometry u hu T)).1
  coiso := (restrictProbePassage_unitary u hu' T h.iso (keeps_of_coisometry u hu T)).2
  support := MatrixPassNatural.restrictProbe (R := T) (S := T) (M := K.P) h.support u
  mul := h.mul.restrict_probe_product u hu' (keeps_of_coisometry u hu T)
  unit := by
    have n := MatrixPassNatural.restrictProbe (R := unitCarrierPassage (H := Y)) (S := T) (M := K.η) h.unit u
    rwa [restrictProbePassage_unitCarrier u hu'] at n

/-- **Mates are kept by reading the letters along a unitary and its conjugate** (Section 15): if the passage `W'` is
the mate of `W`, the passage `W'` read along `ū` is the mate of `W` read along `u`. -/
theorem restrictProbePassage_mate (u : Matrix Y Y ℂ) {W W' : Matrix (Y × H) (H × Y) ℂ}
    (hW : ∀ (y₂ : Y) (h' h : H) (y : Y), W' (y₂, h') (h, y) = starRingEnd ℂ (W (y₂, h) (h', y)))
    (y₂ : Y) (h' h : H) (y : Y) :
    restrictProbePassage (u.map star) W' (y₂, h') (h, y) =
      starRingEnd ℂ (restrictProbePassage u W (y₂, h) (h', y)) := by
  simp only [restrictProbePassage, Matrix.of_apply, Matrix.mul_apply, passageBlock, Matrix.conjTranspose_apply,
    Matrix.map_apply, hW, map_sum, map_mul, starRingEnd_apply, star_star]

/-- **A reader natural for a passage read along a unitary** (Lemma 15.17, the readers of the right charges): the
naturality of the reader `u R uᴴ` for a passage `W` gives that of the reader `R` for `W` read along `u`. -/
theorem reader_restrictProbePassage (u : Matrix Y Y ℂ) (hu : uᴴ * u = 1) (W : Matrix (Y × H) (H × Y) ℂ)
    (Rd : O → Matrix Y Y ℂ) (coef : H → O → ℂ) (b d : H) (y : O)
    (h : passageBlock W b d * (u * Rd y * uᴴ) = ∑ b', ∑ y', coef b' y' • ((u * Rd y' * uᴴ) * passageBlock W b b')) :
    passageBlock (restrictProbePassage u W) b d * Rd y =
      ∑ b', ∑ y', coef b' y' • (Rd y' * passageBlock (restrictProbePassage u W) b b') := by
  simp only [restrictProbePassage_block]
  calc uᴴ * passageBlock W b d * u * Rd y = uᴴ * (passageBlock W b d * (u * Rd y * uᴴ)) * u := by
        simp only [Matrix.mul_assoc, hu, Matrix.mul_one]
    _ = uᴴ * (∑ b', ∑ y', coef b' y' • ((u * Rd y' * uᴴ) * passageBlock W b b')) * u := by rw [h]
    _ = ∑ b', ∑ y', coef b' y' • (Rd y' * (uᴴ * passageBlock W b b' * u)) := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc uᴴ u, hu, Matrix.one_mul]

/-- **A carrier map natural for a unitary of the letter carries the naturality of a passage** (Lemma 15.17, old
naturality at the right letters): if `u : V → W` is a map of carriers and `T` passes `W` naturally, `T` read along `u`
passes `V` naturally. -/
theorem hom_restrictProbePassage {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (Pold : F.Carrier O)
    {Vc Wc : F.Carrier Y} {u : Matrix Y Y ℂ} (hu : Carrier.Hom Vc Wc u) {T : Matrix (Y × O) (O × Y) ℂ}
    (hT : Carrier.Hom (Pold.tensor Wc) (Wc.tensor Pold) T) :
    Carrier.Hom (Pold.tensor Vc) (Vc.tensor Pold) (restrictProbePassage u T) := by
  rw [restrictProbePassage_eq_kron, Matrix.mul_assoc]
  exact ((Carrier.Hom.kron (Carrier.Hom.id Pold) hu).comp hT).comp (Carrier.Hom.kron hu.adjoint (Carrier.Hom.id Pold))

/-- **A half-passage read along a unitary of the letter keeps a range** on the passing object. -/
theorem restrictProbePassage_range (u : Matrix Y Y ℂ) {T : Matrix (Y × O) (O × Y) ℂ} {E : Matrix O O ℂ}
    (h : T * (E ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ E) * T) :
    restrictProbePassage u T * (E ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ E) * restrictProbePassage u T := by
  rw [restrictProbePassage_eq_kron]
  have e1 : ((1 : Matrix O O ℂ) ⊗ₖ u) * (E ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (E ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix O O ℂ) ⊗ₖ u) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  have e2 : ((1 : Matrix Y Y ℂ) ⊗ₖ E) * (uᴴ ⊗ₖ (1 : Matrix O O ℂ)) =
      (uᴴ ⊗ₖ (1 : Matrix O O ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ E) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ T, h, ← Matrix.mul_assoc, ← e2]
  simp only [Matrix.mul_assoc]

/-- **The compression of a half-passage read along a unitary is the compressed half-passage read along it**: reading
the letter commutes with the isometry of the code. -/
theorem compress_restrictProbePassage (u : Matrix Y Y ℂ) {T : Matrix (Y × O) (O × Y) ℂ} (emb : Matrix O H ℂ) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ emb)ᴴ * restrictProbePassage u T * (emb ⊗ₖ (1 : Matrix Y Y ℂ)) =
      restrictProbePassage u (((1 : Matrix Y Y ℂ) ⊗ₖ emb)ᴴ * T * (emb ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  rw [restrictProbePassage_eq_kron, restrictProbePassage_eq_kron]
  have e1 : ((1 : Matrix O O ℂ) ⊗ₖ u) * (emb ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (emb ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix H H ℂ) ⊗ₖ u) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  have e2 : ((1 : Matrix Y Y ℂ) ⊗ₖ emb)ᴴ * (uᴴ ⊗ₖ (1 : Matrix O O ℂ)) =
      (uᴴ ⊗ₖ (1 : Matrix H H ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ emb)ᴴ := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  calc ((1 : Matrix Y Y ℂ) ⊗ₖ emb)ᴴ * ((uᴴ ⊗ₖ (1 : Matrix O O ℂ)) * T * ((1 : Matrix O O ℂ) ⊗ₖ u)) *
        (emb ⊗ₖ (1 : Matrix Y Y ℂ))
      = (((1 : Matrix Y Y ℂ) ⊗ₖ emb)ᴴ * (uᴴ ⊗ₖ (1 : Matrix O O ℂ))) * T *
          (((1 : Matrix O O ℂ) ⊗ₖ u) * (emb ⊗ₖ (1 : Matrix Y Y ℂ))) := by simp only [Matrix.mul_assoc]
    _ = ((uᴴ ⊗ₖ (1 : Matrix H H ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ emb)ᴴ) * T *
          ((emb ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix H H ℂ) ⊗ₖ u)) := by rw [e1, e2]
    _ = _ := by simp only [Matrix.mul_assoc]

end Transport

/-! ## The source identification and the letters of the kept grades -/

section Letters

open scoped Notation.Lp Notation.chL

set_option hygiene false in
local notation "chC" => chargeCurrent (FramedCyclicPresentation.localPalette D period) period
  (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)

/-- **The source identification for a passage read along the source** (Section 15): the core `H`
intertwines a passage through the left carrier of grade one with the same passage read along `U = H / √q`, as `U` is
unitary. -/
theorem source_restrictProbePassage {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
    {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport} [Nonempty pair.rightSupport]
    (M : pair.ShoreMatrices C finite charts) {K : Type} [Fintype K] [DecidableEq K]
    (W : Matrix (Fin q × K) (K × Fin q) ℂ) (b b' : K) :
    passageBlock W b b' * core D.presentation =
      core D.presentation * passageBlock (restrictProbePassage (OddSupportPair.ShoreMatrices.srcU D) W) b b' := by
  rw [restrictProbePassage_block]
  have hU := M.srcU_unitary.2
  have e : OddSupportPair.ShoreMatrices.srcU D = hadamardClassScale (Fin q) • core D.presentation := rfl
  rw [e] at hU ⊢
  generalize passageBlock W b b' = B
  generalize core D.presentation = Hc at hU ⊢
  generalize hadamardClassScale (Fin q) = s at hU ⊢
  calc B * Hc = (s • Hc) * (s • Hc)ᴴ * B * Hc := by rw [hU, Matrix.one_mul]
    _ = Hc * ((s • Hc)ᴴ * B * (s • Hc)) := by simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- The grade of a charge determines the charge. -/
theorem chargedGrade_injective : Function.Injective (Charged.grade period) := fun _ _ h =>
  neg_injective (ZMod.val_injective period h)

/-- **A right letter of charge `±1` has the charge of the right letter of its kept grade**: `l(R, u)` is carried at
the grade of `−u`, which determines `u`. -/
theorem chargeOf_right_eq {a : Fin (Charged.dLetters period)} (ha : Charged.IsKeptD period a)
    (h : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = true) :
    Charged.chargeOf period a = Charged.chargeOf period
      (Charged.keptDLetter period true (Charged.keptGradeOf period (Charged.chargeOf period a) ha)) := by
  apply (Charged.letterEquiv period).injective
  rw [Charged.letterEquiv_keptDLetter]
  refine Prod.ext h (chargedGrade_injective ?_)
  rw [Charged.grade_keptDeg, Charged.keptGradeOf_val, ite_eq_left h]

/-- The typed letter of a degree letter is read off its charged letter. -/
theorem chargeLetter_eq_letterEquiv (a : Fin (Charged.dLetters period)) :
    chL a = ((Charged.letterEquiv period (Charged.chargeOf period a)).1,
      chC (Charged.letterEquiv period (Charged.chargeOf period a)).1
        (Charged.letterEquiv period (Charged.chargeOf period a)).2) := by
  unfold chargeLetter Charged.chargeOf Charged.letter
  rw [Equiv.apply_symm_apply]

/-- Degree letters with one charged letter have one typed letter. -/
theorem chargeLetter_congr {a b : Fin (Charged.dLetters period)}
    (h : Charged.chargeOf period a = Charged.chargeOf period b) : chL a = chL b := by
  rw [chargeLetter_eq_letterEquiv, chargeLetter_eq_letterEquiv, h]

/-- The carrier of a right letter of charge `±1` is the right carrier of its kept grade. -/
theorem chargedDCarrier_right {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
    (V W : ℕ → F.Carrier (Fin q)) {a : Fin (Charged.dLetters period)} (ha : Charged.IsKeptD period a)
    (h : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = true) :
    chargedDCarrier period V W a = V (Charged.keptGradeOf period (Charged.chargeOf period a) ha).1 := by
  have e := chargeOf_right_eq ha h
  have e2 : chargedDCarrier period V W a = chargedDCarrier period V W
      (Charged.keptDLetter period true (Charged.keptGradeOf period (Charged.chargeOf period a) ha)) := by
    unfold chargedDCarrier
    rw [← e]
  rw [e2]
  unfold chargedDCarrier chargedCarrier
  rw [Charged.letterEquiv_keptDLetter]
  simp only [↓reduceIte]
  rw [Charged.grade_keptDeg]

variable (D period) in
/-- **The source of a kept grade is a member** at the pin charts of the right and the left letters of the grade
(Section 15): the source turn `H` from `V_(R,-1)` to `V` at the grade `1`, and its conjugate from
`V_(R,1)` to `Vᵛ` at the grade `N − 1`, through the conjugation of the local palette. -/
theorem srcCore_mem (C : FramedCyclicPresentation D period)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (m : Charged.KeptGrade period) :
    srcCore D m ∈ (Lp).currentCodeMapBank
      (shores (chargedLetterWord D period (Charged.keptDLetter period true m)))
      (shores (chargedLetterWord D period (Charged.keptDLetter period false m)))
      (currents (chargedLetterWord D period (Charged.keptDLetter period true m)))
      (currents (chargedLetterWord D period (Charged.keptDLetter period false m)))
      (wordPinChart (chargedLetterWord D period (Charged.keptDLetter period true m)))
      (wordPinChart (chargedLetterWord D period (Charged.keptDLetter period false m))) := by
  have hu : (chC true (-1)).2 = -1 := by
    show ZMod.castHom (localPalette_rightOrder_dvd D period) (ZMod (Lp).rightOrder) (-1) = -1
    rw [map_neg, map_one]
  have ho : (chC false 1).1 = 1 := by
    show ZMod.castHom (localPalette_leftOrder_dvd D period) (ZMod (Lp).leftOrder) 1 = 1
    exact map_one _
  unfold srcCore
  split
  · next hm =>
    have e1 : chL (Charged.keptDLetter period true m) = (true, chC true (-1)) := by
      simp only [Charged.keptDLetter, chargeLetter_letter, Charged.keptDeg, hm, ↓reduceIte, Degree.charge_negOne]
    have e2 : chL (Charged.keptDLetter period false m) = (false, chC false 1) := by
      simp only [Charged.keptDLetter, chargeLetter_letter, Charged.keptDeg, hm, ↓reduceIte, Degree.charge_one]
    show core D.presentation ∈ (Lp).currentCodeMapBank
      (shores (.letter (chL (Charged.keptDLetter period true m))))
      (shores (.letter (chL (Charged.keptDLetter period false m))))
      (currents (.letter (chL (Charged.keptDLetter period true m))))
      (currents (.letter (chL (Charged.keptDLetter period false m))))
      (wordPinChart (.letter (chL (Charged.keptDLetter period true m))))
      (wordPinChart (.letter (chL (Charged.keptDLetter period false m))))
    rw [e1, e2]
    exact sourceTurn_mem_pin hu ho
  · next hm =>
    have e1 : chL (Charged.keptDLetter period true m) = (true, chC true 1) := by
      simp only [Charged.keptDLetter, chargeLetter_letter, Charged.keptDeg, hm, ↓reduceIte, Degree.charge_one]
    have e2 : chL (Charged.keptDLetter period false m) = (false, chC false (-1)) := by
      simp only [Charged.keptDLetter, chargeLetter_letter, Charged.keptDeg, hm, ↓reduceIte, Degree.charge_negOne]
    show (core D.presentation).map star ∈ (Lp).currentCodeMapBank
      (shores (.letter (chL (Charged.keptDLetter period true m))))
      (shores (.letter (chL (Charged.keptDLetter period false m))))
      (currents (.letter (chL (Charged.keptDLetter period true m))))
      (currents (.letter (chL (Charged.keptDLetter period false m))))
      (wordPinChart (.letter (chL (Charged.keptDLetter period true m))))
      (wordPinChart (.letter (chL (Charged.keptDLetter period false m))))
    rw [e1, e2]
    have h := local_conjugate C conj keep (sourceTurn_mem_pin (R := Lp) hu ho)
    rw [wordPinChart_letter_real, wordPinChart_letter_real] at h
    have hc1 : -(currents (.letter ((true, chC true (-1)) : Letter Lp) : Word (Letter Lp))) =
        currents (.letter ((true, chC true 1) : Letter Lp) : Word (Letter Lp)) := by
      funext j
      show -(chC true (-1)) = chC true 1
      rw [← chargeCurrent_neg, neg_neg]
    have hc2 : -(currents (.letter ((false, chC false 1) : Letter Lp) : Word (Letter Lp))) =
        currents (.letter ((false, chC false (-1)) : Letter Lp) : Word (Letter Lp)) := by
      funext j
      show -(chC false 1) = chC false (-1)
      rw [← chargeCurrent_neg]
    rw [hc1, hc2] at h
    exact h

/-- **A passage read along a member of the letter is a member** (Lemma 13.19, the passage of an object through a
word): if `T` passes the letter `c'` as a member at the charts of an object and of the letter, and `B : c → c'` and
`Bᴴ` are members, then `(Bᴴ ⊗ 1) T (1 ⊗ B)` passes the letter `c` as a member. -/
theorem passTransport_mem {K : Type} [Fintype K] [DecidableEq K] {U : Word (Letter Lp)}
    {F : Matrix (Fin (len U) → Fin q ⊕ Fin q) K ℂ} (fIso : Fᴴ * F = 1)
    (fWire : (1 : Matrix K K ℂ) ∈ (Lp).currentCodeMapBank (shores U) (shores U) (currents U) (currents U) F F)
    {c c' : Letter Lp} {B : Matrix (Fin q) (Fin q) ℂ}
    (hB : B ∈ (Lp).currentCodeMapBank (shores (.letter c : Word (Letter Lp))) (shores (.letter c' : Word (Letter Lp)))
      (currents (.letter c : Word (Letter Lp))) (currents (.letter c' : Word (Letter Lp)))
      (wordPinChart (.letter c : Word (Letter Lp))) (wordPinChart (.letter c' : Word (Letter Lp))))
    (hB' : Bᴴ ∈ (Lp).currentCodeMapBank (shores (.letter c' : Word (Letter Lp))) (shores (.letter c : Word (Letter Lp)))
      (currents (.letter c' : Word (Letter Lp))) (currents (.letter c : Word (Letter Lp)))
      (wordPinChart (.letter c' : Word (Letter Lp))) (wordPinChart (.letter c : Word (Letter Lp))))
    {T : Matrix (Fin q × K) (K × Fin q) ℂ}
    (hT : T ∈ (Lp).currentCodeMapBank (Fin.append (shores U) (shores (.letter c' : Word (Letter Lp))))
      (Fin.append (shores (.letter c' : Word (Letter Lp))) (shores U))
      (Fin.append (currents U) (currents (.letter c' : Word (Letter Lp))))
      (Fin.append (currents (.letter c' : Word (Letter Lp))) (currents U))
      (orderedProductChart F (wordPinChart (.letter c' : Word (Letter Lp))))
      (orderedProductChart (wordPinChart (.letter c' : Word (Letter Lp))) F)) :
    (Bᴴ ⊗ₖ (1 : Matrix K K ℂ)) * T * ((1 : Matrix K K ℂ) ⊗ₖ B) ∈ (Lp).currentCodeMapBank
      (Fin.append (shores U) (shores (.letter c : Word (Letter Lp))))
      (Fin.append (shores (.letter c : Word (Letter Lp))) (shores U))
      (Fin.append (currents U) (currents (.letter c : Word (Letter Lp))))
      (Fin.append (currents (.letter c : Word (Letter Lp))) (currents U))
      (orderedProductChart F (wordPinChart (.letter c : Word (Letter Lp))))
      (orderedProductChart (wordPinChart (.letter c : Word (Letter Lp))) F) := by
  have h1 := (Lp).currentCodeMapBank_parallel fWire hB
  have h2 := (Lp).currentCodeMapBank_parallel hB' fWire
  have iso1 := orderedProductChart_isometry F (wordPinChart (.letter c' : Word (Letter Lp))) fIso (wordPinChart_iso _)
  have iso2 := orderedProductChart_isometry (wordPinChart (.letter c' : Word (Letter Lp))) F (wordPinChart_iso _) fIso
  have h3 := (Lp).currentCodeMapBank_series (by convert iso1) h1 hT
  have h4 := (Lp).currentCodeMapBank_series (by convert iso2) h3 h2
  rw [Matrix.mul_assoc]
  exact h4

/-- **The half-passage at a right letter read along the unitary of its grade is a member** (Lemma 13.19 and Section
15): the half-passage of an object at the left letter of the grade, read along `U = H / √q` (or `Ū`), passes the right
letter as a member. The scale `1 / √q` enters twice, as the rational `1 / q`. -/
theorem passA_right_mem (C : FramedCyclicPresentation D period)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (positive : 0 < q) {K : Type} [Fintype K] [DecidableEq K] {U : Word (Letter Lp)}
    {F : Matrix (Fin (len U) → Fin q ⊕ Fin q) K ℂ} (fIso : Fᴴ * F = 1)
    (fWire : (1 : Matrix K K ℂ) ∈ (Lp).currentCodeMapBank (shores U) (shores U) (currents U) (currents U) F F)
    {a : Fin (Charged.dLetters period)} (ha : Charged.IsKeptD period a)
    (h : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = true) {T : Matrix (Fin q × K) (K × Fin q) ℂ}
    (hT : T ∈ (Lp).currentCodeMapBank
      (Fin.append (shores U) (shores (chargedLetterWord D period
        (Charged.keptDLetter period false (Charged.keptGradeOf period (Charged.chargeOf period a) ha)))))
      (Fin.append (shores (chargedLetterWord D period
        (Charged.keptDLetter period false (Charged.keptGradeOf period (Charged.chargeOf period a) ha)))) (shores U))
      (Fin.append (currents U) (currents (chargedLetterWord D period
        (Charged.keptDLetter period false (Charged.keptGradeOf period (Charged.chargeOf period a) ha)))))
      (Fin.append (currents (chargedLetterWord D period
        (Charged.keptDLetter period false (Charged.keptGradeOf period (Charged.chargeOf period a) ha)))) (currents U))
      (orderedProductChart F (wordPinChart (chargedLetterWord D period
        (Charged.keptDLetter period false (Charged.keptGradeOf period (Charged.chargeOf period a) ha)))))
      (orderedProductChart (wordPinChart (chargedLetterWord D period
        (Charged.keptDLetter period false (Charged.keptGradeOf period (Charged.chargeOf period a) ha)))) F)) :
    restrictProbePassage (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period a) ha)) T ∈
      (Lp).currentCodeMapBank
        (Fin.append (shores U) (shores (chargedLetterWord D period a)))
        (Fin.append (shores (chargedLetterWord D period a)) (shores U))
        (Fin.append (currents U) (currents (chargedLetterWord D period a)))
        (Fin.append (currents (chargedLetterWord D period a)) (currents U))
        (orderedProductChart F (wordPinChart (chargedLetterWord D period a)))
        (orderedProductChart (wordPinChart (chargedLetterWord D period a)) F) := by
  have hB := srcCore_mem D period C conj keep (Charged.keptGradeOf period (Charged.chargeOf period a) ha)
  have hB' := local_adjoint C conj keep hB
  have hc : chL a = chL (Charged.keptDLetter period true (Charged.keptGradeOf period (Charged.chargeOf period a) ha)) :=
    chargeLetter_congr (chargeOf_right_eq ha h)
  have hB2 : srcCore D (Charged.keptGradeOf period (Charged.chargeOf period a) ha) ∈ (Lp).currentCodeMapBank
      (shores (.letter (chL a) : Word (Letter Lp)))
      (shores (chargedLetterWord D period
        (Charged.keptDLetter period false (Charged.keptGradeOf period (Charged.chargeOf period a) ha))))
      (currents (.letter (chL a) : Word (Letter Lp)))
      (currents (chargedLetterWord D period
        (Charged.keptDLetter period false (Charged.keptGradeOf period (Charged.chargeOf period a) ha))))
      (wordPinChart (.letter (chL a) : Word (Letter Lp)))
      (wordPinChart (chargedLetterWord D period
        (Charged.keptDLetter period false (Charged.keptGradeOf period (Charged.chargeOf period a) ha)))) := by
    rw [hc]
    exact hB
  have hB2' : (srcCore D (Charged.keptGradeOf period (Charged.chargeOf period a) ha))ᴴ ∈ (Lp).currentCodeMapBank
      (shores (chargedLetterWord D period
        (Charged.keptDLetter period false (Charged.keptGradeOf period (Charged.chargeOf period a) ha))))
      (shores (.letter (chL a) : Word (Letter Lp)))
      (currents (chargedLetterWord D period
        (Charged.keptDLetter period false (Charged.keptGradeOf period (Charged.chargeOf period a) ha))))
      (currents (.letter (chL a) : Word (Letter Lp)))
      (wordPinChart (chargedLetterWord D period
        (Charged.keptDLetter period false (Charged.keptGradeOf period (Charged.chargeOf period a) ha))))
      (wordPinChart (.letter (chL a) : Word (Letter Lp))) := by
    rw [hc]
    exact hB'
  have key := passTransport_mem fIso fWire hB2 hB2' hT
  have hq : (q : D.presentation.field.K) ≠ 0 := by
    intro h0
    have h1 := congrArg D.presentation.field.complexEmbedding h0
    rw [map_natCast, map_zero] at h1
    exact (Nat.cast_ne_zero.mpr positive.ne') h1
  have key2 := currentCodeMapBank_read_smul (inv_ne_zero hq) key
  convert key2 using 1
  rw [restrictProbePassage_eq_kron, srcMat_eq_smul, map_inv₀, map_natCast, Matrix.conjTranspose_smul,
    hadamardClassScale_adjoint, Matrix.smul_kronecker, Matrix.kronecker_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hadamardClassScale_mul_self, Fintype.card_fin]

/-- The unitary of a kept grade has algebraic entries (Section 15). -/
theorem srcMat_algebraic (m : Charged.KeptGrade period) : ∀ i j, IsAlgebraic ℚ (srcMat D m i j) := by
  intro i j
  unfold srcMat
  split
  · exact normalizedSource_algebraic presentationCore_algebraic i j
  · exact SymPlGH.AlgEntries.star (normalizedSource_algebraic presentationCore_algebraic i j)

end Letters

/-! ## A new code given at the left letters -/

open scoped Notation.Lp

variable (S : ChargedSupportInputs D period pair)

/-- **A new code realized in an opened word, given at the left letters** (for Lemma 15.17): the data
of `OpenedCode` without the half-passages through the right carriers, their laws, mates and
algebraic entries and the source identification. The half-passages at the opened word, their members, compressions,
ranges and old naturality are given at the letters of the left shore (`W = W_1` and `Wᵛ = W_(N−1)`); the readers of
the left charges are natural for the half-passages through the left carriers; and at a right charge the reader of
`O_R`, transported along the unitary of the grade, is natural for the half-passage through the left carrier of the
grade (`readerNewR`: the reading of `W` by `O_R`). The right letters are obtained by transport along the source
(`LeftOpenedCode.toOpenedCode`). -/
structure LeftOpenedCode where
  /-- The code. -/
  code : FrobCode
  /-- The letters of the word in which the code is realized. -/
  word : List (Fin (Charged.dLetters period))
  /-- The letters have charge `±1` (for Lemma 15.17). -/
  kept : ∀ a ∈ word, Charged.IsKeptD period a
  /-- The isometry of the code into the coordinates of the opened word. -/
  emb : Matrix (openedIdx S word) code.H ℂ
  embIso : embᴴ * emb = 1
  embAlgebraic : ∀ i x, IsAlgebraic ℚ (emb i x)
  /-- The identity of the range of the code is a member. -/
  full : emb * embᴴ ∈ (Lp).currentCodeMapBank (shores (openedKeptWord D period word))
    (shores (openedKeptWord D period word)) (currents (openedKeptWord D period word))
    (currents (openedKeptWord D period word)) (openedKeptChart S word) (openedKeptChart S word)
  /-- The projection of the code is a member. -/
  proj : emb * code.P * embᴴ ∈ (Lp).currentCodeMapBank (shores (openedKeptWord D period word))
    (shores (openedKeptWord D period word)) (currents (openedKeptWord D period word))
    (currents (openedKeptWord D period word)) (openedKeptChart S word) (openedKeptChart S word)
  /-- The unit at the opened word. -/
  unitW : Matrix (openedIdx S word) Unit ℂ
  unitMem : unitW ∈ (Lp).currentCodeMapBank (shores (.empty : Word (Letter Lp)))
    (shores (openedKeptWord D period word)) (currents (.empty : Word (Letter Lp)))
    (currents (openedKeptWord D period word)) (SymPlGH.Record.Direct.emptyChart q) (openedKeptChart S word)
  unitEq : embᴴ * unitW = code.η
  /-- The product at the opened word. -/
  mulW : Matrix (openedIdx S word) (openedIdx S word × openedIdx S word) ℂ
  mulMem : mulW ∈ (Lp).currentCodeMapBank
    (Fin.append (shores (openedKeptWord D period word)) (shores (openedKeptWord D period word)))
    (shores (openedKeptWord D period word))
    (Fin.append (currents (openedKeptWord D period word)) (currents (openedKeptWord D period word)))
    (currents (openedKeptWord D period word))
    (orderedProductChart (openedKeptChart S word) (openedKeptChart S word)) (openedKeptChart S word)
  mulEq : embᴴ * mulW * (emb ⊗ₖ emb) = code.m
  /-- The half-passages through the left carriers of the kept grades (Lemma 15.17). -/
  passW : Charged.KeptGrade period → Matrix (Fin q × code.H) (code.H × Fin q) ℂ
  passW_laws : ∀ m, FrobPassLaws code (passW m)
  /-- The half-passages at the opened word through the left letters of charge `±1`. -/
  passA : ∀ a, Charged.IsKeptD period a → (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false →
    Matrix (Fin q × openedIdx S word) (openedIdx S word × Fin q) ℂ
  passMem : ∀ a ha h, passA a ha h ∈ (Lp).currentCodeMapBank
    (Fin.append (shores (openedKeptWord D period word)) (shores (chargedLetterWord D period a)))
    (Fin.append (shores (chargedLetterWord D period a)) (shores (openedKeptWord D period word)))
    (Fin.append (currents (openedKeptWord D period word)) (currents (chargedLetterWord D period a)))
    (Fin.append (currents (chargedLetterWord D period a)) (currents (openedKeptWord D period word)))
    (orderedProductChart (openedKeptChart S word) (wordPinChart (chargedLetterWord D period a)))
    (orderedProductChart (wordPinChart (chargedLetterWord D period a)) (openedKeptChart S word))
  passEq : ∀ a ha h, ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ emb)ᴴ * passA a ha h *
      (emb ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) = passW (Charged.keptGradeOf period (Charged.chargeOf period a) ha)
  /-- The half-passages at the opened word keep the range of the code. -/
  passRange : ∀ a ha h, passA a ha h * ((emb * embᴴ) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
    ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (emb * embᴴ)) * passA a ha h
  /-- The passages at dual grades are mates (for Lemma 15.17). -/
  mateW : ∀ m (y₂ : Fin q) (h' h : code.H) (y : Fin q),
    passW (Charged.KeptGrade.dual period m) (y₂, h') (h, y) = starRingEnd ℂ (passW m (y₂, h) (h', y))
  /-- The readers of the left charges of charge `±1` are natural for the half-passages Lemmas 15.17 and 13.19. -/
  readerNew : ∀ (x : Fin (2 * period)) (hx : Charged.IsKept period x), chargedShore period x = false →
    ∀ (b d : code.H) (y : S.outer.X (chargedShore period x)),
      passageBlock (passW (Charged.keptGradeOf period x hx)) b d * (S.rd x).proj y =
        ∑ b', ∑ y', passageBlock (oldMix S code word emb (chargedShore period x))ᴴ b' d y' y •
          ((S.rd x).proj y' * passageBlock (passW (Charged.keptGradeOf period x hx)) b b')
  /-- **The reading of `W` by `O_R`** (for Lemma 15.17): at a right charge of charge `±1`, the reader transported
  along the unitary of its kept grade is natural for the half-passage through the left carrier of the grade. -/
  readerNewR : ∀ (x : Fin (2 * period)) (hx : Charged.IsKept period x), chargedShore period x = true →
    ∀ (b d : code.H) (y : S.outer.X (chargedShore period x)),
      passageBlock (passW (Charged.keptGradeOf period x hx)) b d *
          (srcMat D (Charged.keptGradeOf period x hx) * (S.rd x).proj y *
            (srcMat D (Charged.keptGradeOf period x hx))ᴴ) =
        ∑ b', ∑ y', passageBlock (oldMix S code word emb (chargedShore period x))ᴴ b' d y' y •
          ((srcMat D (Charged.keptGradeOf period x hx) * (S.rd x).proj y' *
            (srcMat D (Charged.keptGradeOf period x hx))ᴴ) *
            passageBlock (passW (Charged.keptGradeOf period x hx)) b b')
  /-- **Old naturality** (Lemma 15.17): the range, the projection, the product, the unit and the half-passages at the
  opened word are natural for the outer codes. -/
  oldE : CodeFamily.Carrier.Hom (oldCarrier S word) (oldCarrier S word) (emb * embᴴ)
  oldP : CodeFamily.Carrier.Hom (oldCarrier S word) (oldCarrier S word) (emb * code.P * embᴴ)
  oldMul : CodeFamily.Carrier.Hom ((oldCarrier S word).tensor (oldCarrier S word)) (oldCarrier S word) mulW
  oldUnit : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC S.outer) (oldCarrier S word) unitW
  oldPass : ∀ a ha h, CodeFamily.Carrier.Hom ((oldCarrier S word).tensor (chargedDCarrier period S.V S.W a))
    ((chargedDCarrier period S.V S.W a).tensor (oldCarrier S word)) (passA a ha h)
  /-- Algebraic entries (for Lemma 15.17). -/
  P_algebraic : ∀ a b, IsAlgebraic ℚ (code.P a b)
  m_algebraic : ∀ a p, IsAlgebraic ℚ (code.m a p)
  η_algebraic : ∀ a u, IsAlgebraic ℚ (code.η a u)
  passW_algebraic : ∀ m p r, IsAlgebraic ℚ (passW m p r)
  /-- **The mixed point flips** (for Lemma 15.17): the reference points of the outer codes cross the code
  literally. -/
  flipL : oldMix S code word emb false *
      (Matrix.single (id S.charts.left.referenceClass : S.outer.X false) () (1 : ℂ) ⊗ₖ code.P) =
    (code.P ⊗ₖ Matrix.single (id S.charts.left.referenceClass : S.outer.X false) () (1 : ℂ)).submatrix id
      (Equiv.prodComm _ _)
  flipR : oldMix S code word emb true *
      (Matrix.single (id S.charts.right.referenceClass : S.outer.X true) () (1 : ℂ) ⊗ₖ code.P) =
    (code.P ⊗ₖ Matrix.single (id S.charts.right.referenceClass : S.outer.X true) () (1 : ℂ)).submatrix id
      (Equiv.prodComm _ _)

namespace LeftOpenedCode

variable {S} (L : LeftOpenedCode S)

/-- The left letter of a kept grade lies on the left shore. -/
theorem keptDLetter_false_left (m : Charged.KeptGrade period) :
    (Charged.letterEquiv period (Charged.chargeOf period (Charged.keptDLetter period false m))).1 = false := by
  rw [Charged.letterEquiv_keptDLetter]

/-- **The half-passages at the opened word at every letter of charge `±1`** (Section 15): the given ones at the left
letters, and at a right letter the one at the left letter of its kept grade read along the unitary of the grade. -/
def passAt (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a) :
    Matrix (Fin q × openedIdx S L.word) (openedIdx S L.word × Fin q) ℂ :=
  if h : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false then L.passA a ha h
  else restrictProbePassage (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period a) ha))
    (L.passA (Charged.keptDLetter period false (Charged.keptGradeOf period (Charged.chargeOf period a) ha))
      (Charged.isKeptD_keptDLetter period false _) (keptDLetter_false_left _))

/-- At a kept letter on the left shore, the passage of the code is its left letter passage. -/
theorem passAt_left (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a)
    (h : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false) : L.passAt a ha = L.passA a ha h :=
  dite_eq_left h

/-- At a kept letter on the right shore, the passage of the code is its right letter passage,
transported from the source. -/
theorem passAt_right (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a)
    (h : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = true) :
    L.passAt a ha = restrictProbePassage (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period a) ha))
      (L.passA (Charged.keptDLetter period false (Charged.keptGradeOf period (Charged.chargeOf period a) ha))
        (Charged.isKeptD_keptDLetter period false _) (keptDLetter_false_left _)) :=
  dite_eq_right (by rw [h]; decide)

/-- The colours are positive: the right support is a nonempty set of colours. -/
theorem OpenedSource.colours_pos [Nonempty pair.rightSupport] : 0 < q := by
  obtain ⟨x⟩ := (inferInstance : Nonempty pair.rightSupport)
  exact Fin.pos x.1
open OpenedSource

/-- **A new code given at the left letters is a new code** (Section 15: `W = F(V)` is identified with `F(V_(R,-1))`
through the opening of the source `U`; Lemma 15.17: half-passages through V and V^v, with the source
identification). The half-passage through the right carrier of a kept grade is the one through the left carrier of
the grade read along the unitary of the grade (`U = H / √q` at the grade `1`, `Ū` at the grade `N − 1`), and so is the
half-passage at the opened word at a right letter. Their laws, mates, members, compressions, ranges, old naturality and
algebraic entries, the source identification and the naturality of the readers of the right charges follow from those
at the left letters, from the unitarity of `U`, from the source turn and its conjugate as members of the local palette,
and from the source identification of the matrices of the shores for the outer codes. -/
def toOpenedCode {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport]
    (M : pair.ShoreMatrices C finite S.charts) (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
    {hl : (Lp).leftOrder ∣ X.palette.leftOrder} {hr : (Lp).rightOrder ∣ X.palette.rightOrder}
    (xfer : FineToLocal D period X hl hr) : OpenedCode S where
  code := L.code
  word := L.word
  kept := L.kept
  emb := L.emb
  embIso := L.embIso
  embAlgebraic := L.embAlgebraic
  full := L.full
  proj := L.proj
  unitW := L.unitW
  unitMem := L.unitMem
  unitEq := L.unitEq
  mulW := L.mulW
  mulMem := L.mulMem
  mulEq := L.mulEq
  passV m := restrictProbePassage (srcMat D m) (L.passW m)
  passW := L.passW
  passV_laws m := passLaws_restrictProbePassage (L.passW_laws m) _ (srcMat_unitary M m) (srcMat_iso M m)
  passW_laws := L.passW_laws
  passA := L.passAt
  passMem a ha := by
    by_cases h : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false
    · rw [L.passAt_left a ha h]
      exact L.passMem a ha h
    · have h' : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = true := by simpa using h
      rw [L.passAt_right a ha h']
      exact passA_right_mem C conj keep (colours_pos (pair := pair)) (openedKeptChart_iso S L.word)
        (opened_wire xfer (chargedWordChart_wire C (colours_pos (pair := pair)) L.word)) ha h' (L.passMem _ _ _)
  passEq a ha := by
    by_cases h : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false
    · rw [L.passAt_left a ha h, L.passEq a ha h]
      simp only [Charged.keptSel, h, Bool.false_eq_true, ↓reduceIte]
    · have h' : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = true := by simpa using h
      rw [L.passAt_right a ha h', compress_restrictProbePassage, L.passEq, Charged.keptGradeOf_keptDLetter]
      simp only [Charged.keptSel, h', ↓reduceIte]
  passRange a ha := by
    by_cases h : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false
    · rw [L.passAt_left a ha h]
      exact L.passRange a ha h
    · have h' : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = true := by simpa using h
      rw [L.passAt_right a ha h']
      exact restrictProbePassage_range _ (L.passRange _ _ _)
  mateV m y₂ h' h y := by
    show restrictProbePassage (srcMat D (Charged.KeptGrade.dual period m)) (L.passW (Charged.KeptGrade.dual period m))
        (y₂, h') (h, y) = starRingEnd ℂ (restrictProbePassage (srcMat D m) (L.passW m) (y₂, h) (h', y))
    rw [srcMat_dual C m]
    exact restrictProbePassage_mate _ (L.mateW m) y₂ h' h y
  mateW := L.mateW
  source b b' := by
    show passageBlock (L.passW (Charged.KeptGrade.one period)) b b' * core D.presentation =
      core D.presentation * passageBlock (restrictProbePassage (srcMat D (Charged.KeptGrade.one period))
        (L.passW (Charged.KeptGrade.one period))) b b'
    have e : srcMat D (Charged.KeptGrade.one period) = OddSupportPair.ShoreMatrices.srcU D := by
      unfold srcMat
      exact ite_eq_left rfl
    rw [e]
    exact source_restrictProbePassage M _ b b'
  readerNew x hx b d y := by
    by_cases h : chargedShore period x = false
    · have e : Charged.keptSel period (fun m => restrictProbePassage (srcMat D m) (L.passW m)) L.passW x hx =
          L.passW (Charged.keptGradeOf period x hx) := by
        have h0 : (Charged.letterEquiv period x).1 = false := h
        simp only [Charged.keptSel, h0, Bool.false_eq_true, ↓reduceIte]
      rw [e]
      exact L.readerNew x hx h b d y
    · have h' : chargedShore period x = true := by simpa using h
      have e : Charged.keptSel period (fun m => restrictProbePassage (srcMat D m) (L.passW m)) L.passW x hx =
          restrictProbePassage (srcMat D (Charged.keptGradeOf period x hx))
            (L.passW (Charged.keptGradeOf period x hx)) := by
        have h0 : (Charged.letterEquiv period x).1 = true := h'
        simp only [Charged.keptSel, h0, ↓reduceIte]
      rw [e]
      exact reader_restrictProbePassage _ (srcMat_iso M _) _ (fun y => (S.rd x).proj y)
        (fun b' y' => passageBlock (oldMix S L.code L.word L.emb (chargedShore period x))ᴴ b' d y' y) b d y
        (L.readerNewR x hx h' b d y)
  oldE := L.oldE
  oldP := L.oldP
  oldMul := L.oldMul
  oldUnit := L.oldUnit
  oldPass a ha := by
    by_cases h : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false
    · rw [L.passAt_left a ha h]
      exact L.oldPass a ha h
    · have h' : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = true := by simpa using h
      rw [L.passAt_right a ha h', chargedDCarrier_right S.V S.W ha h']
      have hp := L.oldPass _ (Charged.isKeptD_keptDLetter period false
        (Charged.keptGradeOf period (Charged.chargeOf period a) ha)) (keptDLetter_false_left _)
      rw [chargedDCarrier_keptDLetter] at hp
      simp only [Bool.false_eq_true, ↓reduceIte] at hp
      exact hom_restrictProbePassage (oldCarrier S L.word) (srcMat_hom M _) hp
  P_algebraic := L.P_algebraic
  m_algebraic := L.m_algebraic
  η_algebraic := L.η_algebraic
  passV_algebraic m p r := by
    show IsAlgebraic ℚ (restrictProbePassage (srcMat D m) (L.passW m) p r)
    rw [restrictProbePassage_eq_kron]
    exact SymPlGH.AlgEntries.mul (SymPlGH.AlgEntries.mul (SymPlGH.AlgEntries.kronecker
      (SymPlGH.AlgEntries.conjTranspose (srcMat_algebraic m)) SymPlGH.AlgEntries.one) (L.passW_algebraic m))
      (SymPlGH.AlgEntries.kronecker SymPlGH.AlgEntries.one (srcMat_algebraic m)) p r
  passW_algebraic := L.passW_algebraic
  flipL := L.flipL
  flipR := L.flipR

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport]
  (M : pair.ShoreMatrices C finite S.charts) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (Lp).leftOrder ∣ X.palette.leftOrder} {hr : (Lp).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr)

/-- **The half-passage through the right carrier of a kept grade is the one through the left carrier read along the
unitary of the grade** (Section 15). -/
theorem toOpenedCode_passV (m : Charged.KeptGrade period) :
    (L.toOpenedCode M conj keep xfer).passV m = restrictProbePassage (srcMat D m) (L.passW m) := rfl

/-- At a left letter the half-passage at the opened word is the given one. -/
theorem toOpenedCode_passA_left (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a)
    (h : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false) :
    (L.toOpenedCode M conj keep xfer).passA a ha = L.passA a ha h :=
  L.passAt_left a ha h

/-- **At a right letter the half-passage at the opened word is the one at the left letter of its kept grade read
along the unitary of the grade** (Section 15). -/
theorem toOpenedCode_passA_right (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a)
    (h : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = true) :
    (L.toOpenedCode M conj keep xfer).passA a ha =
      restrictProbePassage (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period a) ha))
        (L.passA (Charged.keptDLetter period false (Charged.keptGradeOf period (Charged.chargeOf period a) ha))
          (Charged.isKeptD_keptDLetter period false _) (keptDLetter_false_left _)) :=
  L.passAt_right a ha h

/-- The same, with the half-passage at the left letter read off the new code itself. -/
theorem toOpenedCode_passA_transport (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a)
    (h : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = true) :
    (L.toOpenedCode M conj keep xfer).passA a ha =
      restrictProbePassage (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period a) ha))
        ((L.toOpenedCode M conj keep xfer).passA
          (Charged.keptDLetter period false (Charged.keptGradeOf period (Charged.chargeOf period a) ha))
          (Charged.isKeptD_keptDLetter period false _)) := by
  rw [L.toOpenedCode_passA_right M conj keep xfer a ha h,
    L.toOpenedCode_passA_left M conj keep xfer _ _ (keptDLetter_false_left _)]
  rfl

end LeftOpenedCode

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Paper.Section13CoordinatesTrace
public import SymPlGH.Paper.Section13CoordinatesExchange

@[expose] public section

attribute [local simp] Function.swap

/-!
# The coordinate rule (Theorem 13.16)

`diagrams I S j k` are the diagrams of the label set `I` with `j` inputs and `k` outputs: the linear
combinations of the values, with the exchange `σ₀`, of the formal diagrams in the copying tensor,
the vector `1`, their adjoints, the exchange, and the basis vectors of the labels in `S` with their
adjoints. For a map `P` with `IsSymmetry S P` (a self-passage that fixes the copying tensor and for
which the basis vectors of the labels in `S` are transparent), `rule S hP` is the linear map that
sends the value with the exchange of a formal diagram to its value with `P`.

It is well defined, injective and preserves `tr (f^* g)`, because a linear combination of formal
diagrams has the same squared norm in both senses (`comb_trace`, `comb_eq_zero_iff`); it respects
composition, juxtaposition and adjoints and carries the generators to themselves and `σ₀` to `P`
(`rule_isRule`), and it is the only linear map with these properties (`IsRule.eq_rule`). Its values
are linear combinations of realisable maps when the generators and `P` are realisable
(`rule_mem_span`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Coordinates

open Equiv
open scoped Matrix ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]

section Comb

variable (S : Set I)

/-- The value of a linear combination of formal diagrams, with `s` for the exchange. -/
def comb (s : Mat I 2 2) (j k : ℕ) : (Diagram S j k →₀ ℂ) →ₗ[ℂ] Mat I k j :=
  Finsupp.linearCombination ℂ fun t : Diagram S j k => t.eval s

variable (I) in
/-- **The diagrams of the label set `I`** with `j` inputs and `k` outputs: the linear
combinations of the values of the formal diagrams with the exchange. -/
def diagrams (j k : ℕ) : Submodule ℂ (Mat I k j) :=
  Submodule.span ℂ (Set.range fun t : Diagram S j k => t.eval (exchM I))

variable {S}

theorem diagrams_eq_range (j k : ℕ) :
    diagrams I S j k = LinearMap.range (comb S (exchM I) j k) :=
  (Finsupp.range_linearCombination ℂ).symm

theorem eval_mem_diagrams {j k : ℕ} (t : Diagram S j k) : t.eval (exchM I) ∈ diagrams I S j k :=
  Submodule.subset_span ⟨t, rfl⟩

theorem comb_mem_diagrams {j k : ℕ} (c : Diagram S j k →₀ ℂ) :
    comb S (exchM I) j k c ∈ diagrams I S j k := by
  rw [diagrams_eq_range]; exact ⟨c, rfl⟩

theorem exists_comb {j k : ℕ} {A : Mat I k j} (hA : A ∈ diagrams I S j k) :
    ∃ c, comb S (exchM I) j k c = A := by
  rw [diagrams_eq_range] at hA; exact hA

theorem comb_apply (s : Mat I 2 2) {j k : ℕ} (c : Diagram S j k →₀ ℂ) :
    comb S s j k c = ∑ t ∈ c.support, c t • t.eval s := by
  simp [comb, Finsupp.linearCombination_apply, Finsupp.sum]

/-- **The squared norms agree**: the trace form of two linear combinations of formal diagrams is
the same for every map `s` with `IsSymmetry S s`. -/
theorem comb_trace {s s' : Mat I 2 2} (hs : IsSymmetry S s) (hs' : IsSymmetry S s') {j k : ℕ}
    (c d : Diagram S j k →₀ ℂ) :
    ((comb S s j k c)ᴴ * comb S s j k d).trace = ((comb S s' j k c)ᴴ * comb S s' j k d).trace := by
  simp only [comb_apply, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [Diagram.trace_eq t' t hs hs']

theorem comb_eq_zero_iff {s s' : Mat I 2 2} (hs : IsSymmetry S s) (hs' : IsSymmetry S s') {j k : ℕ}
    (c : Diagram S j k →₀ ℂ) : comb S s j k c = 0 ↔ comb S s' j k c = 0 := by
  rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, comb_trace hs hs',
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff]

theorem ker_comb {s s' : Mat I 2 2} (hs : IsSymmetry S s) (hs' : IsSymmetry S s') (j k : ℕ) :
    LinearMap.ker (comb S s j k) = LinearMap.ker (comb S s' j k) := by
  ext c; simp only [LinearMap.mem_ker]; exact comb_eq_zero_iff hs hs' c

end Comb

section Rule

variable {S : Set I} {P : Mat I 2 2}

/-- **The coordinate rule**: the linear map from the diagrams of the label set that sends the value
with the exchange of a formal diagram to its value with `P`. -/
def rule (hP : IsSymmetry S P) (j k : ℕ) : diagrams I S j k →ₗ[ℂ] Mat I k j :=
  ((LinearMap.ker (comb S (exchM I) j k)).liftQ (comb S P j k)
      (ker_comb (isSymmetry_exchM S) hP j k).le) ∘ₗ
    (comb S (exchM I) j k).quotKerEquivRange.symm.toLinearMap ∘ₗ
      (LinearEquiv.ofEq _ _ (diagrams_eq_range j k)).toLinearMap

theorem rule_comb (hP : IsSymmetry S P) {j k : ℕ} (c : Diagram S j k →₀ ℂ) :
    rule hP j k ⟨comb S (exchM I) j k c, comb_mem_diagrams c⟩ = comb S P j k c := by
  simp only [rule, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [show (LinearEquiv.ofEq _ _ (diagrams_eq_range j k)) ⟨comb S (exchM I) j k c, comb_mem_diagrams c⟩ =
      ⟨comb S (exchM I) j k c, LinearMap.mem_range_self _ c⟩ from rfl,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]

theorem comb_single (s : Mat I 2 2) {j k : ℕ} (t : Diagram S j k) :
    comb S s j k (Finsupp.single t 1) = t.eval s := by
  simp [comb]

theorem rule_eval (hP : IsSymmetry S P) {j k : ℕ} (t : Diagram S j k) :
    rule hP j k ⟨t.eval (exchM I), eval_mem_diagrams t⟩ = t.eval P := by
  have := rule_comb hP (Finsupp.single t 1)
  simp only [comb_single] at this
  exact this

end Rule

section Algebra

variable {S : Set I}

theorem juxt_sum_left {ι : Type} (u : Finset ι) {k j k' j' : ℕ} (A : ι → Mat I k j) (B : Mat I k' j') :
    juxt (∑ i ∈ u, A i) B = ∑ i ∈ u, juxt (A i) B := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := juxt_smul_left (0 : ℂ) (0 : Mat I k j) B
    simpa using this
  | insert i u hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, juxt_add_left, ih]

theorem juxt_sum_right {ι : Type} (u : Finset ι) {k j k' j' : ℕ} (A : Mat I k j) (B : ι → Mat I k' j') :
    juxt A (∑ i ∈ u, B i) = ∑ i ∈ u, juxt A (B i) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := juxt_smul_right (0 : ℂ) A (0 : Mat I k' j')
    simpa using this
  | insert i u hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, juxt_add_right, ih]

/-- The linear combination of the composites. -/
def combMul {j k l : ℕ} (c : Diagram S k l →₀ ℂ) (d : Diagram S j k →₀ ℂ) : Diagram S j l →₀ ℂ :=
  c.sum fun t a => d.sum fun t' b => Finsupp.single (Diagram.comp t' t) (a * b)

/-- The linear combination of the juxtapositions. -/
def combJuxt {j k j' k' : ℕ} (c : Diagram S j k →₀ ℂ) (d : Diagram S j' k' →₀ ℂ) :
    Diagram S (j + j') (k + k') →₀ ℂ :=
  c.sum fun t a => d.sum fun t' b => Finsupp.single (Diagram.tensor t t') (a * b)

/-- The linear combination of the adjoints. -/
def combAdj {j k : ℕ} (c : Diagram S j k →₀ ℂ) : Diagram S k j →₀ ℂ :=
  c.sum fun t a => Finsupp.single t.adj (star a)

theorem comb_single' (s : Mat I 2 2) {j k : ℕ} (t : Diagram S j k) (a : ℂ) :
    comb S s j k (Finsupp.single t a) = a • t.eval s := by
  simp [comb]

theorem comb_combMul (s : Mat I 2 2) {j k l : ℕ} (c : Diagram S k l →₀ ℂ) (d : Diagram S j k →₀ ℂ) :
    comb S s j l (combMul c d) = comb S s k l c * comb S s j k d := by
  simp only [combMul, map_finsuppSum, comb_single', Diagram.eval]
  rw [comb_apply s c, comb_apply s d]
  simp only [Finsupp.sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
  rw [mul_comm]

theorem comb_combJuxt (s : Mat I 2 2) {j k j' k' : ℕ} (c : Diagram S j k →₀ ℂ)
    (d : Diagram S j' k' →₀ ℂ) :
    comb S s (j + j') (k + k') (combJuxt c d) = juxt (comb S s j k c) (comb S s j' k' d) := by
  simp only [combJuxt, map_finsuppSum, comb_single', Diagram.eval]
  rw [comb_apply s c, comb_apply s d, juxt_sum_left]
  simp only [Finsupp.sum, juxt_sum_right, juxt_smul_left, juxt_smul_right, smul_smul]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
  rw [mul_comm]

theorem comb_combAdj {s : Mat I 2 2} (hs : sᴴ = s) {j k : ℕ} (c : Diagram S j k →₀ ℂ) :
    comb S s k j (combAdj c) = (comb S s j k c)ᴴ := by
  simp only [combAdj, map_finsuppSum, comb_single', Diagram.eval_adj hs]
  rw [comb_apply s c, Matrix.conjTranspose_sum]
  simp only [Finsupp.sum, Matrix.conjTranspose_smul]

theorem mul_mem_diagrams {j k l : ℕ} {A : Mat I l k} {B : Mat I k j} (hA : A ∈ diagrams I S k l)
    (hB : B ∈ diagrams I S j k) : A * B ∈ diagrams I S j l := by
  obtain ⟨c, rfl⟩ := exists_comb hA
  obtain ⟨d, rfl⟩ := exists_comb hB
  rw [← comb_combMul]; exact comb_mem_diagrams _

theorem juxt_mem_diagrams {j k j' k' : ℕ} {A : Mat I k j} {B : Mat I k' j'} (hA : A ∈ diagrams I S j k)
    (hB : B ∈ diagrams I S j' k') : juxt A B ∈ diagrams I S (j + j') (k + k') := by
  obtain ⟨c, rfl⟩ := exists_comb hA
  obtain ⟨d, rfl⟩ := exists_comb hB
  rw [← comb_combJuxt]; exact comb_mem_diagrams _

theorem adjoint_mem_diagrams {j k : ℕ} {A : Mat I k j} (hA : A ∈ diagrams I S j k) :
    Aᴴ ∈ diagrams I S k j := by
  obtain ⟨c, rfl⟩ := exists_comb hA
  rw [← comb_combAdj (isSymmetry_exchM S).selfAdjoint]; exact comb_mem_diagrams _

theorem one_mem_diagrams (n : ℕ) : (1 : Mat I n n) ∈ diagrams I S n n :=
  eval_mem_diagrams (Diagram.id n)

theorem gen_mem_diagrams {j k : ℕ} (g : Gen S j k) : genVal (exchM I) g ∈ diagrams I S j k :=
  eval_mem_diagrams (Diagram.gen g)

end Algebra

section IsRule

variable (S : Set I) (P : Mat I 2 2)

/-- The properties of the coordinate rule: a linear map from the diagrams of the label set that
respects composition (and identities), juxtaposition and adjoints, and carries `cp₀` to `cp`, `1₀`
to `1`, the exchange `σ₀` to `P`, and the basis vectors of the labels in `S` to themselves. -/
structure IsRule (Φ : ∀ j k : ℕ, diagrams I S j k →ₗ[ℂ] Mat I k j) : Prop where
  one : ∀ n, Φ n n ⟨1, one_mem_diagrams n⟩ = 1
  mul : ∀ {j k l : ℕ} (A : diagrams I S k l) (B : diagrams I S j k),
    Φ j l ⟨A.1 * B.1, mul_mem_diagrams A.2 B.2⟩ = Φ k l A * Φ j k B
  juxt : ∀ {j k j' k' : ℕ} (A : diagrams I S j k) (B : diagrams I S j' k'),
    Φ (j + j') (k + k') ⟨juxt A.1 B.1, juxt_mem_diagrams A.2 B.2⟩ = juxt (Φ j k A) (Φ j' k' B)
  adjoint : ∀ {j k : ℕ} (A : diagrams I S j k), Φ k j ⟨A.1ᴴ, adjoint_mem_diagrams A.2⟩ = (Φ j k A)ᴴ
  copy : Φ 1 2 ⟨cpM I, gen_mem_diagrams Gen.cp⟩ = cpM I
  ones : Φ 0 1 ⟨onesM I, gen_mem_diagrams Gen.ones⟩ = onesM I
  exchange : Φ 2 2 ⟨exchM I, gen_mem_diagrams Gen.swap⟩ = P
  basis : ∀ (a : I) (ha : a ∈ S), Φ 0 1 ⟨basisM I a, gen_mem_diagrams (Gen.basis a ha)⟩ = basisM I a

variable {S P}

theorem rule_isRule (hP : IsSymmetry S P) : IsRule S P (rule hP) := by
  have key : ∀ {j k : ℕ} (A : diagrams I S j k), ∃ c, A = ⟨comb S (exchM I) j k c, comb_mem_diagrams c⟩ :=
    fun A => by obtain ⟨c, hc⟩ := exists_comb A.2; exact ⟨c, Subtype.ext hc.symm⟩
  refine ⟨fun n => ?_, fun A B => ?_, fun A B => ?_, fun A => ?_, ?_, ?_, ?_, fun a ha => ?_⟩
  · exact rule_eval hP (Diagram.id n)
  · obtain ⟨c, rfl⟩ := key A
    obtain ⟨d, rfl⟩ := key B
    calc _ = rule hP _ _ ⟨comb S (exchM I) _ _ (combMul c d), comb_mem_diagrams _⟩ :=
          congrArg _ (Subtype.ext (comb_combMul _ c d).symm)
      _ = _ := by rw [rule_comb, rule_comb, rule_comb, comb_combMul]
  · obtain ⟨c, rfl⟩ := key A
    obtain ⟨d, rfl⟩ := key B
    calc _ = rule hP _ _ ⟨comb S (exchM I) _ _ (combJuxt c d), comb_mem_diagrams _⟩ :=
          congrArg _ (Subtype.ext (comb_combJuxt _ c d).symm)
      _ = _ := by rw [rule_comb, rule_comb, rule_comb, comb_combJuxt]
  · obtain ⟨c, rfl⟩ := key A
    calc _ = rule hP _ _ ⟨comb S (exchM I) _ _ (combAdj c), comb_mem_diagrams _⟩ :=
          congrArg _ (Subtype.ext (comb_combAdj (isSymmetry_exchM S).selfAdjoint c).symm)
      _ = _ := by rw [rule_comb, rule_comb, comb_combAdj hP.selfAdjoint]
  · exact rule_eval hP (Diagram.gen Gen.cp)
  · exact rule_eval hP (Diagram.gen Gen.ones)
  · exact rule_eval hP (Diagram.gen Gen.swap)
  · exact rule_eval hP (Diagram.gen (Gen.basis a ha))

theorem IsRule.eval_eq {Ψ : ∀ j k : ℕ, diagrams I S j k →ₗ[ℂ] Mat I k j} (hΨ : IsRule S P Ψ) :
    ∀ {j k : ℕ} (t : Diagram S j k), Ψ j k ⟨t.eval (exchM I), eval_mem_diagrams t⟩ = t.eval P
  | _, _, .id n => hΨ.one n
  | _, _, .gen g => by
    cases g with
    | cp => exact hΨ.copy
    | ones => exact hΨ.ones
    | swap => exact hΨ.exchange
    | basis a ha => exact hΨ.basis a ha
    | cpAdj =>
      have := hΨ.adjoint ⟨cpM I, gen_mem_diagrams Gen.cp⟩
      rw [hΨ.copy] at this; exact this
    | onesAdj =>
      have := hΨ.adjoint ⟨onesM I, gen_mem_diagrams Gen.ones⟩
      rw [hΨ.ones] at this; exact this
    | basisAdj a ha =>
      have := hΨ.adjoint ⟨basisM I a, gen_mem_diagrams (Gen.basis a ha)⟩
      rw [hΨ.basis a ha] at this; exact this
  | _, _, .comp f g => by
    have := hΨ.mul ⟨g.eval (exchM I), eval_mem_diagrams g⟩ ⟨f.eval (exchM I), eval_mem_diagrams f⟩
    rw [IsRule.eval_eq hΨ g, IsRule.eval_eq hΨ f] at this
    exact this
  | _, _, .tensor f g => by
    have := hΨ.juxt ⟨f.eval (exchM I), eval_mem_diagrams f⟩ ⟨g.eval (exchM I), eval_mem_diagrams g⟩
    rw [IsRule.eval_eq hΨ f, IsRule.eval_eq hΨ g] at this
    exact this

/-- **Uniqueness**: a linear map with the properties of the coordinate rule is the coordinate
rule. -/
theorem IsRule.eq_rule (hP : IsSymmetry S P) {Ψ : ∀ j k : ℕ, diagrams I S j k →ₗ[ℂ] Mat I k j}
    (hΨ : IsRule S P Ψ) : Ψ = rule hP := by
  funext j k
  refine LinearMap.ext fun A => ?_
  obtain ⟨c, hc⟩ := exists_comb A.2
  have hA : A = ∑ t ∈ c.support, c t • (⟨t.eval (exchM I), eval_mem_diagrams t⟩ : diagrams I S j k) := by
    apply Subtype.ext
    rw [← hc, comb_apply, Submodule.coe_sum]
    simp
  have hA' : A = ⟨comb S (exchM I) j k c, comb_mem_diagrams c⟩ := Subtype.ext hc.symm
  rw [hA', rule_comb, ← hA', hA, map_sum, comb_apply]
  simp only [map_smul, IsRule.eval_eq hΨ]

end IsRule

section Properties

variable {S : Set I} {P : Mat I 2 2}

theorem rule_injective (hP : IsSymmetry S P) (j k : ℕ) : Function.Injective (rule hP j k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro A hA
  obtain ⟨c, hc⟩ := exists_comb A.2
  have hA' : A = ⟨comb S (exchM I) j k c, comb_mem_diagrams c⟩ := Subtype.ext hc.symm
  rw [hA', rule_comb] at hA
  rw [hA']
  exact Subtype.ext ((comb_eq_zero_iff (isSymmetry_exchM S) hP c).mpr hA)

/-- **The coordinate rule preserves `tr (f^* g)`.** -/
theorem rule_trace (hP : IsSymmetry S P) {j k : ℕ} (A B : diagrams I S j k) :
    ((rule hP j k A)ᴴ * rule hP j k B).trace = ((A : Mat I k j)ᴴ * (B : Mat I k j)).trace := by
  obtain ⟨c, hc⟩ := exists_comb A.2
  obtain ⟨d, hd⟩ := exists_comb B.2
  have hA' : A = ⟨comb S (exchM I) j k c, comb_mem_diagrams c⟩ := Subtype.ext hc.symm
  have hB' : B = ⟨comb S (exchM I) j k d, comb_mem_diagrams d⟩ := Subtype.ext hd.symm
  rw [hA', hB', rule_comb, rule_comb]
  exact comb_trace hP (isSymmetry_exchM S) c d

/-- **A linear relation holds among diagrams iff it holds among their images.** -/
theorem rule_relation_iff (hP : IsSymmetry S P) {j k : ℕ} {ι : Type} (u : Finset ι) (c : ι → ℂ)
    (A : ι → diagrams I S j k) :
    ∑ i ∈ u, c i • (A i : Mat I k j) = 0 ↔ ∑ i ∈ u, c i • rule hP j k (A i) = 0 := by
  have e : ∑ i ∈ u, c i • rule hP j k (A i) = rule hP j k (∑ i ∈ u, c i • A i) := by
    rw [map_sum]; simp only [map_smul]
  rw [e, ← map_zero (rule hP j k), (rule_injective hP j k).eq_iff, Subtype.ext_iff,
    Submodule.coe_sum]
  simp

/-- Maps between strings of a label wire that are closed under composition, juxtaposition and
adjoints and contain the identities: the realisable maps. -/
structure RealisableMaps (I : Type) [Fintype I] [DecidableEq I] where
  mem : ∀ {k j : ℕ}, Mat I k j → Prop
  one_mem : ∀ n, mem (1 : Mat I n n)
  mul_mem : ∀ {j k l : ℕ} {A : Mat I l k} {B : Mat I k j}, mem A → mem B → mem (A * B)
  juxt_mem : ∀ {j k j' k' : ℕ} {A : Mat I k j} {B : Mat I k' j'}, mem A → mem B → mem (juxt A B)
  adjoint_mem : ∀ {j k : ℕ} {A : Mat I k j}, mem A → mem Aᴴ

theorem RealisableMaps.eval_mem (R : RealisableMaps I) (hcp : R.mem (cpM I))
    (hones : R.mem (onesM I)) (hP : R.mem P) (hbasis : ∀ a ∈ S, R.mem (basisM I a)) :
    ∀ {j k : ℕ} (t : Diagram S j k), R.mem (t.eval P)
  | _, _, .id n => R.one_mem n
  | _, _, .gen g => by
    cases g with
    | cp => exact hcp
    | cpAdj => exact R.adjoint_mem hcp
    | ones => exact hones
    | onesAdj => exact R.adjoint_mem hones
    | swap => exact hP
    | basis a ha => exact hbasis a ha
    | basisAdj a ha => exact R.adjoint_mem (hbasis a ha)
  | _, _, .comp f g => R.mul_mem (RealisableMaps.eval_mem R hcp hones hP hbasis g)
      (RealisableMaps.eval_mem R hcp hones hP hbasis f)
  | _, _, .tensor f g => R.juxt_mem (RealisableMaps.eval_mem R hcp hones hP hbasis f)
      (RealisableMaps.eval_mem R hcp hones hP hbasis g)

/-- **The values of the coordinate rule are linear combinations of realisable maps** if the
copying tensor, the vector `1`, the self-passage and the basis vectors among the generators are
realisable. -/
theorem rule_mem_span (hP : IsSymmetry S P) (R : RealisableMaps I) (hcp : R.mem (cpM I))
    (hones : R.mem (onesM I)) (hPR : R.mem P) (hbasis : ∀ a ∈ S, R.mem (basisM I a)) {j k : ℕ}
    (A : diagrams I S j k) : rule hP j k A ∈ Submodule.span ℂ {M : Mat I k j | R.mem M} := by
  obtain ⟨c, hc⟩ := exists_comb A.2
  have hA' : A = ⟨comb S (exchM I) j k c, comb_mem_diagrams c⟩ := Subtype.ext hc.symm
  rw [hA', rule_comb, comb_apply]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
    (Submodule.subset_span (R.eval_mem hcp hones hPR hbasis t))

end Properties

end SymPlGH.Paper.Coordinates

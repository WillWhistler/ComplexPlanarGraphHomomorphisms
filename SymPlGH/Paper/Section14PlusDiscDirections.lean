module

public import SymPlGH.Paper.PrintedFirstA2S12
public import SymPlGH.Core.ProjectiveFrame
public import SymPlGH.Core.MalTsevQuotientLabels

/-!
# The direction classes of a disc (Lemmas 14.36, 14.55 and 14.56)

For a disc `Δ` and a station `ω`, with the operators `𝔓_{Δ,ω}(z)` on the preserved set `Inv` of Lemma 14.36, the ring
of four discs (Lemma 14.55) gives a table `Υ`, zero or a nonzero multiple of a member of the family, with nonnegative
entries, and a map `ρ` on `Inv × Inv` commuting with the operation, with `tr(𝔓(z) 𝔓(z')) = Υ(ρ(z, z'))`. Its
consequences (Section 14.10, after Lemma 14.55):

* `ring_oneNonzeroValue`: the nonzero values of `tr(𝔓(z) 𝔓(z'))` on `Inv` are one number (the nonzero entries of a
  member differ by roots of unity, Lemma 12.1 (a), and the entries of `Υ` are nonnegative);
* `ring_trace_ne_zero_iff`: `tr(𝔓(z) 𝔓(z')) ≠ 0` exactly when `Υ(ρ(z, z')) ≠ 0`;
* `discSupport_preserved`: the set `R_{Δ,ω}` of the `z ∈ Inv` with `𝔓(z) ≠ 0` (`discSupport`) is preserved;
* `discP_eq_of_ray_eq`: on `R_{Δ,ω}` two operators on one line are equal;
* `directionLabel`, `directionLabel_congruence`: the direction of `z ∈ R_{Δ,ω}`, the code of the line of `𝔓(z)` in a
  set of lines on which the code is injective (finitely many by Lemma 14.56), is a label congruence of `R_{Δ,ω}`: the
  relation 'same value' is preserved (Lemma 12.7 (b));
* `DirectionClass`, `directionClass_eq`, `directionClass_preserved`: the direction classes of `Δ` at `ω`, the sets of
  `R_{Δ,ω}` of one direction, are the sets on which `𝔓_{Δ,ω}` is a given nonzero operator, and they are preserved;
* `exists_direction_code`: a finite set of lines has an injective code into `Fin r`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Core SymPlGH.Statement SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Overlap (IsGram OneNonzeroValue)
open SymPlGH.Paper.PositiveTests
open scoped ComplexOrder

section Directions

variable {d : ℕ} {P : Presentation d} (family : ClosedRecordFamily P) {op : Fin d → Fin d → Fin d → Fin d}
  {n : ℕ} {ι : Type} [Fintype ι] (Inv : (Fin n → Fin d) → Prop) (𝔓 : (Fin n → Fin d) → Matrix ι ι ℂ)
  (e : P.K →+* ℂ)

/-- **The hypotheses of the ring of four discs** (Lemma 14.55) at a disc and a station: the operators are positive,
and their traces of products are the entries of a table `Υ`, zero or a nonzero multiple of a member of the family,
with nonnegative entries, at a map `ρ` on pairs commuting with the operation. -/
structure RingData (m : ℕ) where
  Υ : (Fin m → Fin d) → P.K
  ρ : (Fin n → Fin d) → (Fin n → Fin d) → Fin m → Fin d
  mem : Υ = 0 ∨ Υ ∈ family.scaled.functions m
  nonneg : ∀ t, 0 ≤ e (Υ t)
  comm : ∀ w₁ w₂ w₃ w₁' w₂' w₃', Inv w₁ → Inv w₂ → Inv w₃ → Inv w₁' → Inv w₂' → Inv w₃' →
    ρ (combineTuple op w₁ w₂ w₃) (combineTuple op w₁' w₂' w₃') = combineTuple op (ρ w₁ w₁') (ρ w₂ w₂') (ρ w₃ w₃')
  trace : ∀ z z', Inv z → Inv z' → (𝔓 z * 𝔓 z').trace = e (Υ (ρ z z'))

variable {family Inv 𝔓 e}

/-- A positive real number with a power equal to one is one. -/
theorem complex_eq_one_of_pos_of_pow {x : ℂ} (hx : 0 < x) {k : ℕ} (hk : 0 < k) (h : x ^ k = 1) : x = 1 := by
  obtain ⟨hre, him⟩ := Complex.pos_iff.mp hx
  have hx' : x = (x.re : ℂ) := Complex.ext rfl (by simp [him.symm])
  rw [hx'] at h ⊢
  have h' : x.re ^ k = 1 := by exact_mod_cast h
  have : x.re = 1 := (pow_eq_one_iff_of_nonneg hre.le hk.ne').mp h'
  rw [this, Complex.ofReal_one]

/-- **The nonzero values of the traces are one number** (Section 14.10, after Lemma 14.55): the nonzero entries of
`Υ` are one number, their ratios being roots of unity (Lemma 12.1 (a)) that are positive. -/
theorem ring_oneNonzeroValue (finite : (projectiveRay P.K '' family.functions (d * d)).Finite) {m : ℕ}
    (Rg : RingData family (op := op) Inv 𝔓 e m) :
    OneNonzeroValue fun (z w : {z // Inv z}) => (𝔓 z.1 * 𝔓 w.1).trace := by
  classical
  by_cases h : ∃ a : Fin m → Fin d, Rg.Υ a ≠ 0
  · obtain ⟨a, ha⟩ := h
    refine ⟨e (Rg.Υ a), fun z w hzw => ?_⟩
    dsimp only at hzw ⊢
    rw [Rg.trace z.1 w.1 z.2 w.2] at hzw ⊢
    set b := Rg.ρ z.1 w.1
    have hb : Rg.Υ b ≠ 0 := fun h0 => hzw (by rw [h0, map_zero])
    rcases Rg.mem with h0 | hmem
    · exact absurd (by rw [h0]; rfl) ha
    obtain ⟨k, hk, hpow⟩ :=
      SymPlGH.Evaluation.Ordinary.TypedRecord.ratio_pow_eq_one_scaled family finite hmem hb ha
    have heb : e (Rg.Υ b) ≠ 0 := (map_ne_zero e).mpr hb
    have hea : e (Rg.Υ a) ≠ 0 := (map_ne_zero e).mpr ha
    have hpos : 0 < e (Rg.Υ b) / e (Rg.Υ a) :=
      div_pos (lt_of_le_of_ne (Rg.nonneg b) (Ne.symm heb)) (lt_of_le_of_ne (Rg.nonneg a) (Ne.symm hea))
    have hp : (e (Rg.Υ b) / e (Rg.Υ a)) ^ k = 1 := by
      rw [← map_div₀, ← map_pow, hpow, map_one]
    have h1 := complex_eq_one_of_pos_of_pow hpos hk hp
    exact (div_eq_one_iff_eq hea).mp h1
  · have h0 : ∀ a, Rg.Υ a = 0 := fun a => by
      by_contra hc
      exact h ⟨a, hc⟩
    refine ⟨0, fun z w hzw => absurd ?_ hzw⟩
    dsimp only
    rw [Rg.trace z.1 w.1 z.2 w.2, h0, map_zero]

/-- **The trace test through the ring** (Lemma 14.55): `tr(𝔓(z) 𝔓(z')) ≠ 0` exactly when `Υ(ρ(z, z')) ≠ 0`. -/
theorem ring_trace_ne_zero_iff {m : ℕ} (Rg : RingData family (op := op) Inv 𝔓 e m) (z z' : Fin n → Fin d)
    (hz : Inv z) (hz' : Inv z') : (𝔓 z * 𝔓 z').trace ≠ 0 ↔ Rg.Υ (Rg.ρ z z') ≠ 0 := by
  rw [Rg.trace z z' hz hz', ne_eq, ne_eq, map_eq_zero_iff e e.injective]

variable (Inv 𝔓) in
/-- **The set `R_{Δ,ω}`** (Lemma 14.36): the tuples of `Inv` at which the operator of the disc at the station, and
so its value, is nonzero. -/
def discSupport (z : Fin n → Fin d) : Prop := Inv z ∧ 𝔓 z ≠ 0

/-- **The set `R_{Δ,ω}` is preserved** (Section 14.10, after Lemma 14.55; Lemma 12.7 (b) on the diagonal). -/
theorem discSupport_preserved (finite : (projectiveRay P.K '' family.functions (d * d)).Finite)
    (hfam : ∀ m (f : (Fin m → Fin d) → P.K), f ∈ family.functions m → PreservesRelation op (fun a => f a ≠ 0))
    (hInv : PreservesRelation op Inv) (pos : ∀ z, Inv z → IsGram (𝔓 z)) {m : ℕ}
    (Rg : RingData family (op := op) Inv 𝔓 e m) : PreservesRelation op (discSupport Inv 𝔓) := by
  rintro z₁ z₂ z₃ ⟨a₁, n₁⟩ ⟨a₂, n₂⟩ ⟨a₃, n₃⟩
  have h := positiveTest_pair_preserved family hfam Inv hInv 𝔓 pos (ring_oneNonzeroValue finite Rg) Rg.mem Rg.ρ
    Rg.comm (ring_trace_ne_zero_iff Rg) (z₁' := z₁) (z₂' := z₂) (z₃' := z₃) ⟨a₁, a₁, n₁, rfl⟩ ⟨a₂, a₂, n₂, rfl⟩
    ⟨a₃, a₃, n₃, rfl⟩
  exact ⟨h.1, h.2.2.1⟩

/-- **On `R_{Δ,ω}` two operators on one line are equal**: they have one nonzero value of the trace of a product. -/
theorem discP_eq_of_ray_eq (finite : (projectiveRay P.K '' family.functions (d * d)).Finite)
    (pos : ∀ z, Inv z → IsGram (𝔓 z)) {m : ℕ} (Rg : RingData family (op := op) Inv 𝔓 e m)
    {z z' : Fin n → Fin d} (hz : discSupport Inv 𝔓 z) (hz' : discSupport Inv 𝔓 z')
    (h : projectiveRay ℂ (𝔓 z) = projectiveRay ℂ (𝔓 z')) : 𝔓 z = 𝔓 z' := by
  obtain ⟨c, hc⟩ := (projectiveRay_eq_iff ℂ _ _).mp h
  have hne : (𝔓 z * 𝔓 z').trace ≠ 0 := by
    rw [← hc, Matrix.mul_smul, Matrix.trace_smul, Units.smul_def, smul_eq_mul]
    exact mul_ne_zero c.ne_zero ((pos z hz.1).trace_mul_self_ne_zero hz.2)
  exact ((trace_ne_zero_iff_nonzero_eq Inv 𝔓 pos (ring_oneNonzeroValue finite Rg) hz.1 hz'.1).mp hne).2

variable (𝔓) in
/-- **The direction of a tuple** at a disc and a station: the code of the line of the operator `𝔓_{Δ,ω}(z)`, which is
the line of the value `val_Δ(z, ω)` read through its operator of rank one. -/
def directionLabel {r : ℕ} (code : Submodule ℂ (Matrix ι ι ℂ) → Fin r) (z : Fin n → Fin d) : Fin r :=
  code (projectiveRay ℂ (𝔓 z))

variable (Inv 𝔓) in
/-- The code is injective on the lines of the operators on `R_{Δ,ω}` (as it is on the finite sets of lines of
Lemma 14.56). -/
def DirectionCodeInj {r : ℕ} (code : Submodule ℂ (Matrix ι ι ℂ) → Fin r) : Prop :=
  ∀ z z', discSupport Inv 𝔓 z → discSupport Inv 𝔓 z' → code (projectiveRay ℂ (𝔓 z)) = code (projectiveRay ℂ (𝔓 z')) →
    projectiveRay ℂ (𝔓 z) = projectiveRay ℂ (𝔓 z')

/-- **Two tuples of `R_{Δ,ω}` have the same direction if and only if they have the same operator.** -/
theorem directionLabel_eq_iff (finite : (projectiveRay P.K '' family.functions (d * d)).Finite)
    (pos : ∀ z, Inv z → IsGram (𝔓 z)) {m : ℕ} (Rg : RingData family (op := op) Inv 𝔓 e m) {r : ℕ}
    {code : Submodule ℂ (Matrix ι ι ℂ) → Fin r} (hcode : DirectionCodeInj Inv 𝔓 code) {z z' : Fin n → Fin d}
    (hz : discSupport Inv 𝔓 z) (hz' : discSupport Inv 𝔓 z') :
    directionLabel 𝔓 code z = directionLabel 𝔓 code z' ↔ 𝔓 z = 𝔓 z' :=
  ⟨fun h => discP_eq_of_ray_eq finite pos Rg hz hz' (hcode z z' hz hz' h),
    fun h => by simp only [directionLabel, h]⟩

/-- **The direction is a label congruence of `R_{Δ,ω}`** (Lemma 14.36, 'the relation same value is preserved'; Lemma
12.7 (b)). -/
theorem directionLabel_congruence (finite : (projectiveRay P.K '' family.functions (d * d)).Finite)
    (hfam : ∀ m (f : (Fin m → Fin d) → P.K), f ∈ family.functions m → PreservesRelation op (fun a => f a ≠ 0))
    (hInv : PreservesRelation op Inv) (pos : ∀ z, Inv z → IsGram (𝔓 z)) {m : ℕ}
    (Rg : RingData family (op := op) Inv 𝔓 e m) {r : ℕ} {code : Submodule ℂ (Matrix ι ι ℂ) → Fin r}
    (hcode : DirectionCodeInj Inv 𝔓 code) :
    LabelCongruence op (discSupport Inv 𝔓) (directionLabel 𝔓 code) := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  have p₁ := (directionLabel_eq_iff finite pos Rg hcode ha ha').mp e₁
  have p₂ := (directionLabel_eq_iff finite pos Rg hcode hb hb').mp e₂
  have p₃ := (directionLabel_eq_iff finite pos Rg hcode hc hc').mp e₃
  have h := positiveTest_pair_preserved family hfam Inv hInv 𝔓 pos (ring_oneNonzeroValue finite Rg) Rg.mem Rg.ρ
    Rg.comm (ring_trace_ne_zero_iff Rg) ⟨ha.1, ha'.1, ha.2, p₁⟩ ⟨hb.1, hb'.1, hb.2, p₂⟩ ⟨hc.1, hc'.1, hc.2, p₃⟩
  simp only [directionLabel]
  change directionLabel 𝔓 code (combineTuple op a b c) = directionLabel 𝔓 code (combineTuple op a' b' c')
  simp only [directionLabel, h.2.2.2]

variable (Inv 𝔓) in
/-- **The direction class** of a disc at a station with the direction `k`: the tuples of `R_{Δ,ω}` of direction `k`. -/
def DirectionClass {r : ℕ} (code : Submodule ℂ (Matrix ι ι ℂ) → Fin r) (k : Fin r) (z : Fin n → Fin d) : Prop :=
  discSupport Inv 𝔓 z ∧ directionLabel 𝔓 code z = k

/-- **A direction class is the set on which the operator is a given nonzero operator** (Section 14.10, after Lemma
14.55). -/
theorem directionClass_eq (finite : (projectiveRay P.K '' family.functions (d * d)).Finite)
    (pos : ∀ z, Inv z → IsGram (𝔓 z)) {m : ℕ} (Rg : RingData family (op := op) Inv 𝔓 e m) {r : ℕ}
    {code : Submodule ℂ (Matrix ι ι ℂ) → Fin r} (hcode : DirectionCodeInj Inv 𝔓 code) {k : Fin r}
    {z₀ : Fin n → Fin d} (h₀ : DirectionClass Inv 𝔓 code k z₀) :
    DirectionClass Inv 𝔓 code k = fun z => Inv z ∧ 𝔓 z = 𝔓 z₀ := by
  funext z
  apply propext
  constructor
  · rintro ⟨hz, hk⟩
    exact ⟨hz.1, (directionLabel_eq_iff finite pos Rg hcode hz h₀.1).mp (hk.trans h₀.2.symm)⟩
  · rintro ⟨hz, e'⟩
    have hs : discSupport Inv 𝔓 z := ⟨hz, e' ▸ h₀.1.2⟩
    exact ⟨hs, ((directionLabel_eq_iff finite pos Rg hcode hs h₀.1).mpr e').trans h₀.2⟩

/-- **The direction classes are preserved** (Section 14.10, after Lemma 14.55; Lemma 12.7 (b)). -/
theorem directionClass_preserved (finite : (projectiveRay P.K '' family.functions (d * d)).Finite)
    (hfam : ∀ m (f : (Fin m → Fin d) → P.K), f ∈ family.functions m → PreservesRelation op (fun a => f a ≠ 0))
    (malTsev : IsMalTsev op) (hInv : PreservesRelation op Inv) (pos : ∀ z, Inv z → IsGram (𝔓 z)) {m : ℕ}
    (Rg : RingData family (op := op) Inv 𝔓 e m) {r : ℕ} {code : Submodule ℂ (Matrix ι ι ℂ) → Fin r}
    (hcode : DirectionCodeInj Inv 𝔓 code) (k : Fin r) :
    PreservesRelation op (DirectionClass Inv 𝔓 code k) := by
  by_cases h : ∃ z₀, DirectionClass Inv 𝔓 code k z₀
  · obtain ⟨z₀, h₀⟩ := h
    rw [directionClass_eq finite pos Rg hcode h₀]
    exact positiveTest_class_preserved family hfam malTsev Inv hInv 𝔓 pos (ring_oneNonzeroValue finite Rg) Rg.mem
      Rg.ρ Rg.comm (ring_trace_ne_zero_iff Rg) h₀.1.1 h₀.1.2
  · simp only [not_exists] at h
    intro a _ _ ha
    exact absurd ha (h a)

/-- **A finite set of lines has an injective code** into some `Fin r` (the directions of Lemma 14.56). -/
theorem exists_direction_code {V : Type} [AddCommGroup V] [Module ℂ V] {S : Set (Submodule ℂ V)} (hS : S.Finite) :
    ∃ (r : ℕ) (code : Submodule ℂ V → Fin r), Set.InjOn code S := by
  classical
  obtain ⟨r, ⟨eq⟩⟩ := hS.exists_equiv_fin
  refine ⟨r + 1, fun s => if h : s ∈ S then (eq ⟨s, h⟩).castSucc else Fin.last r, ?_⟩
  intro s hs t ht hst
  simp only [hs, ht, dite_true] at hst
  exact congrArg Subtype.val (eq.injective (Fin.castSucc_injective _ hst))

omit [Fintype ι] in
/-- **A code injective on the lines of the operators on `R_{Δ,ω}` is a direction code.** -/
theorem directionCodeInj_of_injOn {r : ℕ} {code : Submodule ℂ (Matrix ι ι ℂ) → Fin r}
    {S : Set (Submodule ℂ (Matrix ι ι ℂ))} (hinj : Set.InjOn code S)
    (hS : ∀ z, discSupport Inv 𝔓 z → projectiveRay ℂ (𝔓 z) ∈ S) : DirectionCodeInj Inv 𝔓 code :=
  fun z z' hz hz' h => hinj (hS z hz) (hS z' hz') h

end Directions

/-! ## The directions of the values -/

section Values

attribute [local instance] Classical.propDecidable

variable (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V]

/-- **The direction of a value** (Section 14.10, after Lemma 14.56: one vector fixed in each line): a nonzero vector
of the line of `x`, and `0` at `0`. It depends on the line of `x` only. -/
def lineDir (x : V) : V :=
  if h : ∃ v : V, v ≠ 0 ∧ projectiveRay K v = projectiveRay K x then h.choose else 0

variable {K}

theorem lineDir_of_ne_zero {x : V} (hx : x ≠ 0) :
    lineDir K x ≠ 0 ∧ projectiveRay K (lineDir K x) = projectiveRay K x := by
  have h : ∃ v : V, v ≠ 0 ∧ projectiveRay K v = projectiveRay K x := ⟨x, hx, rfl⟩
  simp only [lineDir, h, dite_true]
  exact h.choose_spec

theorem lineDir_zero : lineDir K (0 : V) = 0 := by
  have h : ¬ ∃ v : V, v ≠ 0 ∧ projectiveRay K v = projectiveRay K (0 : V) := by
    rintro ⟨v, hv, e⟩
    rw [projectiveRay_zero, projectiveRay_eq_bot_iff] at e
    exact hv e
  simp only [lineDir, h, dite_false]

/-- **A nonzero value is a nonzero multiple of its direction.** -/
theorem lineDir_spec {x : V} (hx : x ≠ 0) : ∃ c : K, c ≠ 0 ∧ x = c • lineDir K x := by
  obtain ⟨-, e⟩ := lineDir_of_ne_zero (K := K) hx
  obtain ⟨c, hc⟩ := (projectiveRay_eq_iff K _ _).mp e
  exact ⟨c, c.ne_zero, hc.symm⟩

/-- **Two values have the same direction if and only if they span the same line** (zero being its own line). -/
theorem lineDir_eq_iff (x y : V) : lineDir K x = lineDir K y ↔ projectiveRay K x = projectiveRay K y := by
  constructor
  · intro h
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · rw [hx, hy]
      · exact absurd (h.symm.trans (by rw [hx, lineDir_zero])) (lineDir_of_ne_zero hy).1
    · by_cases hy : y = 0
      · exact absurd (h.trans (by rw [hy, lineDir_zero])) (lineDir_of_ne_zero hx).1
      · rw [← (lineDir_of_ne_zero (K := K) hx).2, ← (lineDir_of_ne_zero (K := K) hy).2, h]
  · intro h
    simp only [lineDir, h]

variable {d n : ℕ} {ι : Type} [Fintype ι] {op : Fin d → Fin d → Fin d → Fin d}

variable (K) in
/-- **The direction class of a disc at a station with the direction `ϱ`, on the values**: the tuples of `Inv` at which
the value is nonzero and has the direction `ϱ`. -/
def ValDirClass (Inv : (Fin n → Fin d) → Prop) (val : (Fin n → Fin d) → V) (ϱ : V) (z : Fin n → Fin d) : Prop :=
  Inv z ∧ val z ≠ 0 ∧ lineDir K (val z) = ϱ

/-- **The values and the operators**: on `R_{Δ,ω}` the line of the value and the operator determine each other when
the operator of a value on a line is on one line (`fwd`), and equal operators come from values on one line (`bwd`, the
operators having rank one on the multiplicity space). -/
structure ValOpLink (Inv : (Fin n → Fin d) → Prop) (val : (Fin n → Fin d) → V)
    (𝔓 : (Fin n → Fin d) → Matrix ι ι ℂ) : Prop where
  ne : ∀ z, Inv z → (val z ≠ 0 ↔ 𝔓 z ≠ 0)
  fwd : ∀ z z', discSupport Inv 𝔓 z → discSupport Inv 𝔓 z' →
    projectiveRay K (val z) = projectiveRay K (val z') → projectiveRay ℂ (𝔓 z) = projectiveRay ℂ (𝔓 z')
  bwd : ∀ z z', discSupport Inv 𝔓 z → discSupport Inv 𝔓 z' → 𝔓 z = 𝔓 z' →
    projectiveRay K (val z) = projectiveRay K (val z')

variable {P : Presentation d} {family : ClosedRecordFamily P} {Inv : (Fin n → Fin d) → Prop}
  {𝔓 : (Fin n → Fin d) → Matrix ι ι ℂ} {e : P.K →+* ℂ} {val : (Fin n → Fin d) → V}

/-- **On `R_{Δ,ω}` two tuples have the same direction of the value if and only if they have the same operator.** -/
theorem lineDir_val_eq_iff (finite : (projectiveRay P.K '' family.functions (d * d)).Finite)
    (pos : ∀ z, Inv z → IsGram (𝔓 z)) {m : ℕ} (Rg : RingData family (op := op) Inv 𝔓 e m)
    (hL : ValOpLink (K := K) Inv val 𝔓) {z z' : Fin n → Fin d} (hz : discSupport Inv 𝔓 z)
    (hz' : discSupport Inv 𝔓 z') : lineDir K (val z) = lineDir K (val z') ↔ 𝔓 z = 𝔓 z' := by
  rw [lineDir_eq_iff]
  exact ⟨fun h => discP_eq_of_ray_eq finite pos Rg hz hz' (hL.fwd z z' hz hz' h), hL.bwd z z' hz hz'⟩

omit [Fintype ι] in
/-- **The set of the nonzero values is `R_{Δ,ω}`.** -/
theorem valSupport_eq (hL : ValOpLink (K := K) Inv val 𝔓) :
    (fun z => Inv z ∧ val z ≠ 0) = discSupport Inv 𝔓 := by
  funext z
  exact propext ⟨fun h => ⟨h.1, (hL.ne z h.1).mp h.2⟩, fun h => ⟨h.1, (hL.ne z h.1).mpr h.2⟩⟩

/-- **The direction of the value is a label congruence of `R_{Δ,ω}`** (Lemma 14.36, 'same value' preserved). -/
theorem lineDir_val_congruence (finite : (projectiveRay P.K '' family.functions (d * d)).Finite)
    (hfam : ∀ m (f : (Fin m → Fin d) → P.K), f ∈ family.functions m → PreservesRelation op (fun a => f a ≠ 0))
    (hInv : PreservesRelation op Inv) (pos : ∀ z, Inv z → IsGram (𝔓 z)) {m : ℕ}
    (Rg : RingData family (op := op) Inv 𝔓 e m) (hL : ValOpLink (K := K) Inv val 𝔓) :
    LabelCongruence op (fun z => Inv z ∧ val z ≠ 0) (fun z => lineDir K (val z)) := by
  rw [valSupport_eq hL]
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  have p₁ := (lineDir_val_eq_iff finite pos Rg hL ha ha').mp e₁
  have p₂ := (lineDir_val_eq_iff finite pos Rg hL hb hb').mp e₂
  have p₃ := (lineDir_val_eq_iff finite pos Rg hL hc hc').mp e₃
  have h := positiveTest_pair_preserved family hfam Inv hInv 𝔓 pos (ring_oneNonzeroValue finite Rg) Rg.mem Rg.ρ
    Rg.comm (ring_trace_ne_zero_iff Rg) ⟨ha.1, ha'.1, ha.2, p₁⟩ ⟨hb.1, hb'.1, hb.2, p₂⟩ ⟨hc.1, hc'.1, hc.2, p₃⟩
  exact (lineDir_val_eq_iff finite pos Rg hL ⟨h.1, h.2.2.1⟩ ⟨h.2.1, h.2.2.2 ▸ h.2.2.1⟩).mpr h.2.2.2

/-- **A direction class on the values is the set on which the operator is a given nonzero operator.** -/
theorem valDirClass_eq (finite : (projectiveRay P.K '' family.functions (d * d)).Finite)
    (pos : ∀ z, Inv z → IsGram (𝔓 z)) {m : ℕ} (Rg : RingData family (op := op) Inv 𝔓 e m)
    (hL : ValOpLink (K := K) Inv val 𝔓) {ϱ : V} {z₀ : Fin n → Fin d} (h₀ : ValDirClass K Inv val ϱ z₀) :
    ValDirClass K Inv val ϱ = fun z => Inv z ∧ 𝔓 z = 𝔓 z₀ := by
  have s₀ : discSupport Inv 𝔓 z₀ := ⟨h₀.1, (hL.ne z₀ h₀.1).mp h₀.2.1⟩
  funext z
  apply propext
  constructor
  · rintro ⟨hz, hv, hk⟩
    have sz : discSupport Inv 𝔓 z := ⟨hz, (hL.ne z hz).mp hv⟩
    exact ⟨hz, (lineDir_val_eq_iff finite pos Rg hL sz s₀).mp (hk.trans h₀.2.2.symm)⟩
  · rintro ⟨hz, e'⟩
    have sz : discSupport Inv 𝔓 z := ⟨hz, e' ▸ s₀.2⟩
    exact ⟨hz, (hL.ne z hz).mpr sz.2, ((lineDir_val_eq_iff finite pos Rg hL sz s₀).mpr e').trans h₀.2.2⟩

/-- **The direction classes on the values are preserved** (Section 14.10, after Lemma 14.55; Lemma 12.7 (b)). -/
theorem valDirClass_preserved (finite : (projectiveRay P.K '' family.functions (d * d)).Finite)
    (hfam : ∀ m (f : (Fin m → Fin d) → P.K), f ∈ family.functions m → PreservesRelation op (fun a => f a ≠ 0))
    (malTsev : IsMalTsev op) (hInv : PreservesRelation op Inv) (pos : ∀ z, Inv z → IsGram (𝔓 z)) {m : ℕ}
    (Rg : RingData family (op := op) Inv 𝔓 e m) (hL : ValOpLink (K := K) Inv val 𝔓) (ϱ : V) :
    PreservesRelation op (ValDirClass K Inv val ϱ) := by
  by_cases h : ∃ z₀, ValDirClass K Inv val ϱ z₀
  · obtain ⟨z₀, h₀⟩ := h
    rw [valDirClass_eq finite pos Rg hL h₀]
    exact positiveTest_class_preserved family hfam malTsev Inv hInv 𝔓 pos (ring_oneNonzeroValue finite Rg) Rg.mem
      Rg.ρ Rg.comm (ring_trace_ne_zero_iff Rg) h₀.1 ((hL.ne z₀ h₀.1).mp h₀.2.1)
  · intro a _ _ ha
    exact absurd ⟨a, ha⟩ h

end Values

/-! ## Values that are rows -/

section Rows

variable {K : Type} [Field K] (eK : K →+* ℂ) {ι : Type} [Fintype ι] {d n : ℕ}

/-- The operator of a row: `x^* x` of its image in `ℂ`. -/
abbrev rowOp (v : Matrix (Fin 1) ι K) : Matrix ι ι ℂ := (v.map eK)ᴴ * v.map eK

omit [Fintype ι] in
theorem rowOp_ne_zero_iff (v : Matrix (Fin 1) ι K) : rowOp eK v ≠ 0 ↔ v ≠ 0 := by
  rw [ne_eq, ne_eq, not_iff_not, rowOp, Matrix.conjTranspose_mul_self_eq_zero]
  constructor
  · intro h
    ext i j
    have := congrFun (congrFun h i) j
    simpa [Matrix.map_apply] using this
  · rintro rfl
    ext i j
    simp

omit [Fintype ι] in
theorem rowOp_smul (c : K) (v : Matrix (Fin 1) ι K) :
    rowOp eK (c • v) = (star (eK c) * eK c) • rowOp eK v := by
  have h : (c • v).map eK = eK c • v.map eK := by
    ext i j
    simp [Matrix.map_apply]
  rw [rowOp, rowOp, h, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

omit [Fintype ι] in
/-- **Rows on one line have operators on one line.** -/
theorem rowOp_ray_eq {v w : Matrix (Fin 1) ι K} (h : projectiveRay K v = projectiveRay K w) :
    projectiveRay ℂ (rowOp eK v) = projectiveRay ℂ (rowOp eK w) := by
  obtain ⟨c, hc⟩ := (projectiveRay_eq_iff K _ _).mp h
  rw [← hc, Units.smul_def, rowOp_smul]
  have hne : star (eK c) * eK c ≠ 0 :=
    mul_ne_zero (star_ne_zero.mpr ((map_ne_zero eK).mpr c.ne_zero)) ((map_ne_zero eK).mpr c.ne_zero)
  exact (projectiveRay_smul_nonzero ℂ _ hne (rowOp eK v)).symm

/-- **Rows with one nonzero operator lie on one line** (an operator of rank one determines the line of its vector). -/
theorem ray_eq_of_rowOp_eq {v w : Matrix (Fin 1) ι K} (hv : v ≠ 0) (h : rowOp eK v = rowOp eK w) :
    projectiveRay K v = projectiveRay K w := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, v 0 i ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hv (by ext a i; rw [Subsingleton.elim a 0, hall i]; rfl)
  have entry : ∀ i j, star (eK (v 0 i)) * eK (v 0 j) = star (eK (w 0 i)) * eK (w 0 j) := by
    intro i j
    have := congrFun (congrFun h i) j
    simpa [rowOp, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply] using this
  have ex₀ : eK (v 0 i₀) ≠ 0 := (map_ne_zero eK).mpr hi₀
  have hw₀ : w 0 i₀ ≠ 0 := by
    intro h0
    have := entry i₀ i₀
    rw [h0, map_zero, mul_zero] at this
    exact mul_ne_zero (star_ne_zero.mpr ex₀) ex₀ this
  have ey₀ : eK (w 0 i₀) ≠ 0 := (map_ne_zero eK).mpr hw₀
  set c : K := w 0 i₀ / v 0 i₀
  have hc : c ≠ 0 := div_ne_zero hw₀ hi₀
  have key : ∀ j, w 0 j = c * v 0 j := by
    intro j
    apply eK.injective
    have e1 := entry i₀ j
    have e2 := entry i₀ i₀
    have sw : star (eK (w 0 i₀)) ≠ 0 := star_ne_zero.mpr ey₀
    rw [map_mul, map_div₀, div_mul_eq_mul_div, eq_div_iff ex₀]
    have h3 : eK (w 0 j) * eK (v 0 i₀) * star (eK (w 0 i₀)) =
        eK (w 0 i₀) * eK (v 0 j) * star (eK (w 0 i₀)) := by
      calc eK (w 0 j) * eK (v 0 i₀) * star (eK (w 0 i₀))
          = (star (eK (w 0 i₀)) * eK (w 0 j)) * eK (v 0 i₀) := by ring
        _ = (star (eK (v 0 i₀)) * eK (v 0 i₀)) * eK (v 0 j) := by rw [← e1]; ring
        _ = (star (eK (w 0 i₀)) * eK (w 0 i₀)) * eK (v 0 j) := by rw [e2]
        _ = eK (w 0 i₀) * eK (v 0 j) * star (eK (w 0 i₀)) := by ring
    exact mul_right_cancel₀ sw h3
  refine (projectiveRay_eq_iff K _ _).mpr ⟨Units.mk0 c hc, ?_⟩
  ext a j
  rw [Subsingleton.elim a 0, Units.smul_def, Units.val_mk0, Matrix.smul_apply, smul_eq_mul, key j]

/-- **The link of rows and their operators** on a set `Inv`: the values are rows and the operators are their
operators `x^* x`. -/
theorem valOpLink_rows {Inv : (Fin n → Fin d) → Prop} (val : (Fin n → Fin d) → Matrix (Fin 1) ι K) :
    ValOpLink (K := K) Inv val (fun z => rowOp eK (val z)) where
  ne z _ := (rowOp_ne_zero_iff eK (val z)).symm
  fwd _ _ _ _ h := rowOp_ray_eq eK h
  bwd z _ hz _ h := ray_eq_of_rowOp_eq eK ((rowOp_ne_zero_iff eK (val z)).mp hz.2) h

omit [Fintype ι] in
/-- The operators of rows are positive. -/
theorem isGram_rowOp (v : Matrix (Fin 1) ι K) : IsGram (rowOp eK v) := ⟨1, v.map eK, rfl⟩

end Rows

end SymPlGH.Paper.Section14Record

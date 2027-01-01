module

public import SymPlGH.Algebra.Super.PairSplit

/-!
# The pair claim from its inputs

See Lemma 15.21.

For a graded factorization of `End(ℂ^n)`, a vector `ψ ≠ 0` and a set of labelled factors, the inputs
of the claim (`PairInputs`) are: `ρ = ψ ψ^*` is even; the one-factor marginals are scalar; every
marginal is a multiple of a projection (Lemma 15.21); the flattenings of a factor are of unit type
or isometric (Lemma 15.21 and the minimality of the factors for projections); an inclusion-minimal
non-scalar marginal on at least three factors has only labelled factors (Lemma 15.21); and an
unlabelled set with scalar marginal whose flattening from a labelled set is onto cannot exist
(Lemma 15.21, the line codes of the labelled factors). From these the unlabelled factors pair
off, each pair with an even projection, minimal in the pair algebra, fixing `ψ`
(`pairConclusion`).

The induction follows Lemma 15.21: an inclusion-minimal non-scalar marginal inside the unpaired
unlabelled factors has two factors (`exists_pair_in`), giving a pair projection
(`pairProp_of_nonscalar`); when the marginal of the unpaired unlabelled factors is scalar, the
flattening from the labelled factors onto them is onto (`flat_surjective`: the pairs split off the
density, `trace_pair_split`, and a vector orthogonal to the orbit of `ψ` under the algebra of the
other factors vanishes by the positivity of the expectation), and the last input excludes them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.Super

open Matrix
open scoped BigOperators ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n] {par : n → ZMod 2}

/-- Sandwiching a matrix between two copies of the rank-one density of `ψ` gives the density scaled
    by the trace of `dens ψ * a`. -/
theorem dens_mul_dens (ψ : n → ℂ) (a : Matrix n n ℂ) :
    dens ψ * a * dens ψ = (dens ψ * a).trace • dens ψ := by
  rw [dens, vecMulVec_mul, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_comm ψ]
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

/-- The trace of `dens ψ * a * dens ψ * b` factors as the product of the traces of `dens ψ * a` and
    `dens ψ * b`. -/
theorem dens_mul_dens_trace (ψ : n → ℂ) (a b : Matrix n n ℂ) :
    (dens ψ * a * dens ψ * b).trace = (dens ψ * a).trace * (dens ψ * b).trace := by
  rw [dens_mul_dens, Matrix.smul_mul, trace_smul, smul_eq_mul]

/-- A Hermitian matrix `P` fixing `ψ` is absorbed by the density of `ψ` on both sides: `P * dens ψ
    = dens ψ` and `dens ψ * P = dens ψ`. -/
theorem dens_fix {ψ : n → ℂ} {P : Matrix n n ℂ} (hPh : Pᴴ = P) (hfix : P *ᵥ ψ = ψ) :
    P * dens ψ = dens ψ ∧ dens ψ * P = dens ψ := by
  refine ⟨by rw [dens, mul_vecMulVec, hfix], ?_⟩
  rw [dens, vecMulVec_mul]
  congr 1
  have := congrArg star hfix
  rw [star_mulVec, hPh] at this
  exact this

namespace Factorization

variable (F : Factorization par) [Nonempty n]

/-- The marginal of `ψ` on no factors is a scalar. -/
theorem scalar_marg_empty (ψ : n → ℂ) : IsScalar (F.marg ψ ∅) := by
  have hm := F.expect_mem ∅ (dens ψ)
  have hbot : F.alg ∅ = ⊥ := by simp [alg]
  rw [hbot, Algebra.mem_bot] at hm
  obtain ⟨c, hc⟩ := hm
  exact ⟨c, by rw [marg, ← hc, Algebra.algebraMap_eq_smul_one]⟩

/-- **The inputs of the pair claim.** -/
structure PairInputs (ψ : n → ℂ) (lab : Fin F.m → Prop) : Prop where
  hom : IsHom par 0 (dens ψ)
  one : ∀ i, IsScalar (F.marg ψ {i})
  r1 : ∀ T, ∃ l : ℂ, F.marg ψ T * F.marg ψ T = l • F.marg ψ T
  dich : ∀ (s : Fin F.m) (B : Finset (Fin F.m)), s ∉ B →
    (∀ x ∈ (F.factor s).carrier, F.flat ψ B x = ntr x • F.marg ψ B) ∨
    ∃ c : ℂ, ∀ x ∈ (F.factor s).carrier, F.expect {s} (dens ψ * F.flat ψ B x) = c • x
  lines : ∀ T : Finset (Fin F.m), ¬ IsScalar (F.marg ψ T) → (∀ T' ⊂ T, IsScalar (F.marg ψ T')) →
    3 ≤ T.card → ∀ j ∈ T, lab j
  step4 : ∀ R G : Finset (Fin F.m), Disjoint R G → R.Nonempty → (∀ r ∈ R, ¬ lab r) →
    (∀ g ∈ G, lab g) → IsScalar (F.marg ψ R) →
    (∀ y ∈ F.alg R, ∃ x ∈ F.alg G, F.flat ψ R x = y) → False

/-- **The conclusion of the pair claim.** -/
def PairConclusion (ψ : n → ℂ) (lab : Fin F.m → Prop) : Prop :=
  ∃ partner : Fin F.m → Fin F.m, ∀ s, ¬ lab s →
    ¬ lab (partner s) ∧ partner s ≠ s ∧ partner (partner s) = s ∧ F.PairProp ψ s (partner s)

variable {F} {ψ : n → ℂ} {lab : Fin F.m → Prop}

/-- **An inclusion-minimal non-scalar marginal among unlabelled factors is a pair.** -/
theorem exists_pair_in (inp : F.PairInputs ψ lab) {R : Finset (Fin F.m)}
    (hR : ∀ r ∈ R, ¬ lab r) (hns : ¬ IsScalar (F.marg ψ R)) :
    ∃ s ∈ R, ∃ s' ∈ R, s ≠ s' ∧ ¬ IsScalar (F.marg ψ {s, s'}) := by
  classical
  set S := R.powerset.filter (fun T => ¬ IsScalar (F.marg ψ T))
  have hS : S.Nonempty := ⟨R, by simp [S, hns]⟩
  obtain ⟨T, hT, hmin⟩ := S.exists_min_image Finset.card hS
  simp only [S, Finset.mem_filter, Finset.mem_powerset] at hT
  have hsub : ∀ T' ⊂ T, IsScalar (F.marg ψ T') := by
    intro T' hT'
    by_contra h
    have := hmin T' (by simp [S, h, (Finset.ssubset_iff_subset_ne.1 hT').1.trans hT.1])
    exact absurd (Finset.card_lt_card hT') (not_lt.2 this)
  rcases Nat.lt_or_ge T.card 3 with h3 | h3
  · interval_cases hc : T.card
    · rw [Finset.card_eq_zero] at hc
      exact absurd (hc ▸ F.scalar_marg_empty ψ) hT.2
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hc
      exact absurd (inp.one i) hT.2
    · obtain ⟨s, s', hss, rfl⟩ := Finset.card_eq_two.1 hc
      exact ⟨s, hT.1 (by simp), s', hT.1 (by simp), hss, hT.2⟩
  · obtain ⟨j, hj⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
    exact absurd (inp.lines T hT.2 hsub h3 j hj) (hR j (hT.1 hj))

/-! ### The pairs split off -/

/-- For a pair `s, s'` with the pair property, `A` in the algebra of a set `T` disjoint from `{s,
    s'}` and `p` in the algebra of `{s, s'}`, the trace of `dens ψ * A * p` is a scalar multiple,
    independent of nothing but `p`, of the trace of `dens ψ * A`. -/
theorem trace_pair_split {s s' : Fin F.m} (hp : F.PairProp ψ s s') {T : Finset (Fin F.m)}
    (hd : Disjoint T {s, s'}) {A p : Matrix n n ℂ} (hA : A ∈ F.alg T) (hp' : p ∈ F.alg {s, s'}) :
    ∃ μ : ℂ, (dens ψ * A * p).trace = μ * (dens ψ * A).trace := by
  obtain ⟨P, hPm, hPP, hPh, -, hcomm, hmin, hfix⟩ := hp
  obtain ⟨μ, hμ⟩ := hmin p hp'
  obtain ⟨hPd, hdP⟩ := dens_fix hPh hfix
  have hev : IsHom par 0 P := by
    have e : evenPart par P = P := by
      rw [evenPart, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, gradingOp_mul_self,
        Matrix.one_mul, ← two_smul ℂ P, smul_smul]
      norm_num
    rw [← e]; exact isHom_evenPart P
  have hPA : P * A = A * P := by
    have e0 := F.comm_of_disjoint (T := T) (T' := {s, s'}) hd (F.evenPart_mem_alg T hA) hPm
      (isHom_evenPart A) hev
    have e1 := F.comm_of_disjoint (T := T) (T' := {s, s'}) hd (F.oddPart_mem_alg T hA) hPm
      (isHom_oddPart A) hev
    rw [zero_mul, sgn_zero, one_smul] at e0 e1
    conv_lhs => rw [← evenPart_add_oddPart (par := par) A]
    conv_rhs => rw [← evenPart_add_oddPart (par := par) A]
    rw [Matrix.mul_add, Matrix.add_mul, e0, e1]
  refine ⟨μ, ?_⟩
  have s1 : (dens ψ * A * p).trace = (dens ψ * A * P * p).trace := by
    rw [Matrix.mul_assoc (dens ψ) A P, ← hPA, ← Matrix.mul_assoc, hdP]
  have s2 : (dens ψ * A * P * p).trace = (dens ψ * A * P * p * P).trace := by
    have h := trace_mul_comm P (dens ψ * A * P * p)
    have e : P * (dens ψ * A * P * p) = dens ψ * A * P * p := by
      simp only [← Matrix.mul_assoc, hPd]
    rw [e] at h
    exact h
  have s3 : dens ψ * A * P * p * P = μ • (dens ψ * A * P) := by
    rw [Matrix.mul_assoc _ p P, Matrix.mul_assoc _ P (p * P), ← Matrix.mul_assoc P p P, hμ,
      Matrix.mul_smul]
  have s4 : (dens ψ * A * P).trace = (dens ψ * A).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hPd]
  rw [s1, s2, s3, trace_smul, smul_eq_mul, s4]

/-! ### The flattening onto the unpaired factors -/

section Surj

variable (inp : F.PairInputs ψ lab)
  {R G : Finset (Fin F.m)} (hRs : IsScalar (F.marg ψ R)) (hG : ∀ g, g ∈ G ↔ lab g)
  {partner : Fin F.m → Fin F.m}
  (hpart : ∀ s, ¬ lab s → s ∉ R → partner s ∉ R ∧ ¬ lab (partner s) ∧ partner s ≠ s ∧
    partner (partner s) = s ∧ F.PairProp ψ s (partner s))

include hG hpart in
/-- The traces of `ρ y` against the algebra of the labelled factors and of the pairs vanish. -/
theorem trace_vanish_pairs {y : Matrix n n ℂ} (hy : y ∈ F.alg R) (h0 : F.flat ψ G y = 0) :
    ∀ S : Finset (Fin F.m), (∀ s ∈ S, ¬ lab s ∧ s ∉ R) → (∀ s ∈ S, partner s ∈ S) →
      ∀ c ∈ F.alg (G ∪ S), (dens ψ * y * c).trace = 0 := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hSU hScl c hc
    rcases S.eq_empty_or_nonempty with hS | ⟨s, hs⟩
    · subst hS
      rw [Finset.union_empty] at hc
      rw [← F.trace_expect_mul_mem G _ hc]
      change (F.flat ψ G y * c).trace = 0
      rw [h0, Matrix.zero_mul, trace_zero]
    · obtain ⟨hsl, hsR⟩ := hSU s hs
      obtain ⟨hs'R, hs'l, hss, hinv, hp⟩ := hpart s hsl hsR
      set s' := partner s with hs'def
      have hs' : s' ∈ S := hScl s hs
      set S' := (S.erase s).erase s'
      have hS'lt : S' ⊂ S := (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hs)
      have memS' : ∀ t, t ∈ S' ↔ t ∈ S ∧ t ≠ s ∧ t ≠ s' := by
        intro t; simp only [S', Finset.mem_erase]; tauto
      have hS'U : ∀ t ∈ S', ¬ lab t ∧ t ∉ R := fun t ht => hSU t ((memS' t).1 ht).1
      have hS'cl : ∀ t ∈ S', partner t ∈ S' := by
        intro t ht
        obtain ⟨htS, hts, hts'⟩ := (memS' t).1 ht
        obtain ⟨htl, htR⟩ := hSU t htS
        have hinvt := (hpart t htl htR).2.2.2.1
        refine (memS' _).2 ⟨hScl t htS, fun e => hts' ?_, fun e => hts ?_⟩
        · rw [← hinvt, e]
        · rw [← hinvt, e, hs'def, hinv]
      have IH := ih S' hS'lt hS'U hS'cl
      have hsplit : G ∪ S = (G ∪ S') ∪ {s, s'} := by
        ext t
        simp only [Finset.mem_union, memS', Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : t = s
        · subst h1; simp [hs]
        by_cases h2 : t = s'
        · rw [h2]; simp [hs']
        simp [h1, h2]
      have hsG : s ∉ G := fun h => hsl ((hG s).1 h)
      have hs'G : s' ∉ G := fun h => hs'l ((hG s').1 h)
      have hd : Disjoint (G ∪ S') {s, s'} := by
        rw [Finset.disjoint_right]
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        simp only [Finset.mem_union, memS', not_or, not_and]
        rcases ht with rfl | rfl
        · exact ⟨hsG, fun _ h => absurd rfl h⟩
        · exact ⟨hs'G, fun _ _ h => absurd rfl h⟩
      have hd' : Disjoint (R ∪ (G ∪ S')) {s, s'} := by
        rw [Finset.disjoint_union_left]
        refine ⟨?_, hd⟩
        rw [Finset.disjoint_right]
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact hsR
        · exact hs'R
      rw [hsplit] at hc
      have hsp := F.mem_span_mul hd hc
      clear hc
      induction hsp using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a, ha, p, hp', rfl⟩ := hz
        have hya : y * a ∈ F.alg (R ∪ (G ∪ S')) :=
          (F.alg _).mul_mem (F.alg_mono Finset.subset_union_left hy)
            (F.alg_mono Finset.subset_union_right ha)
        obtain ⟨μ, hμ⟩ := F.trace_pair_split hp hd' hya hp'
        rw [← Matrix.mul_assoc, Matrix.mul_assoc (dens ψ) y a, hμ, ← Matrix.mul_assoc, IH a ha,
          mul_zero]
      | zero => simp
      | add x z _ _ hx hz => rw [Matrix.mul_add, trace_add, hx, hz, add_zero]
      | smul c x _ hx => rw [Matrix.mul_smul, trace_smul, hx, smul_zero]

include inp hRs hG hpart in
/-- The adjoint flattening is injective on homogeneous elements. -/
theorem flat_inj_hom (hψ : ψ ≠ 0) {q : ZMod 2} {y : Matrix n n ℂ} (hy : y ∈ F.alg R)
    (hq : IsHom par q y) (h0 : F.flat ψ G y = 0) : y = 0 := by
  classical
  set U := Finset.univ.filter (fun s => ¬ lab s ∧ s ∉ R)
  have hU : ∀ s ∈ U, ¬ lab s ∧ s ∉ R := fun s hs => (Finset.mem_filter.1 hs).2
  have hUcl : ∀ s ∈ U, partner s ∈ U := by
    intro s hs
    obtain ⟨hsl, hsR⟩ := hU s hs
    obtain ⟨h1, h2, -⟩ := hpart s hsl hsR
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, h1⟩
  have hA := F.trace_vanish_pairs hG hpart hy h0 U hU hUcl
  have hC : ∀ i, i ∉ R → i ∈ G ∪ U := by
    intro i hi
    by_cases hl : lab i
    · exact Finset.mem_union_left _ ((hG i).2 hl)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl, hi⟩)
  -- the invariant
  let Inv : Matrix n n ℂ → Prop := fun X =>
    ∀ c ∈ F.alg (G ∪ U), (dens ψ * (c * X * cᴴ)).trace = 0
  have step : ∀ l : List (Fin F.m), (∀ i ∈ l, i ∉ R) → ∀ X, IsHom par 0 X → Inv X →
      Inv (F.expectL l X) ∧ IsHom par 0 (F.expectL l X) := by
    intro l
    induction l with
    | nil =>
      intro _ X hX hI
      rw [Factorization.expectL, List.foldr_nil, LinearMap.id_apply]
      exact ⟨hI, hX⟩
    | cons i l ihl =>
      intro hl X hX hI
      obtain ⟨hI', hX'⟩ := ihl (fun j hj => hl j (List.mem_cons_of_mem _ hj)) X hX hI
      have hiC : i ∈ G ∪ U := hC i (hl i List.mem_cons_self)
      rw [Factorization.expectL, List.foldr_cons, LinearMap.comp_apply, ← Factorization.expectL]
      refine ⟨?_, (F.basis i).cexp_isHom hX'⟩
      intro c hc
      change (dens ψ * (c * (F.basis i).cexp (F.expectL l X) * cᴴ)).trace = 0
      rw [HomBasis.cexp_apply]
      simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, Matrix.mul_sum, Matrix.sum_mul,
        trace_sum]
      refine (smul_eq_zero_of_right _ (Finset.sum_eq_zero fun α _ => ?_))
      rw [twist_of_isHom hX', zero_mul, sgn_zero, one_smul]
      have hcv : c * (F.basis i).v α ∈ F.alg (G ∪ U) :=
        (F.alg _).mul_mem hc (F.factor_le_alg hiC ((F.basis i).mem α))
      have := hI' _ hcv
      rw [conjTranspose_mul] at this
      simpa only [Matrix.mul_assoc] using this
  set X := yᴴ * dens ψ * y
  have hXe : IsHom par 0 X := by
    have := (hq.conjTranspose.mul inp.hom).mul hq
    rwa [add_zero, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul] at this
  have hXI : Inv X := by
    intro c hc
    have e : dens ψ * (c * X * cᴴ) = dens ψ * (c * yᴴ) * dens ψ * (y * cᴴ) := by
      simp only [X, Matrix.mul_assoc]
    rw [e, dens_mul_dens_trace]
    have hch : cᴴ ∈ F.alg (G ∪ U) := (F.algSub _).star_mem _ hc
    rw [show dens ψ * (y * cᴴ) = dens ψ * y * cᴴ from (Matrix.mul_assoc _ _ _).symm, hA _ hch,
      mul_zero]
  have h1 := (step _ (fun i hi => F.mem_outside.1 hi) X hXe hXI).1 1 (F.alg _).one_mem
  have hfin : (dens ψ * F.expect R X).trace = 0 := by
    have h2 : (dens ψ * (1 * F.expectL (F.outside R) X * 1ᴴ)).trace = 0 := h1
    rw [Matrix.one_mul, conjTranspose_one, Matrix.mul_one] at h2
    exact h2
  have e1 : (dens ψ * F.expect R X).trace = ((F.marg ψ R)ᴴ * X).trace := by
    rw [marg, F.trace_expect_mul, dens_herm]
  rw [e1, F.marg_herm, F.marg_eq_of_scalar ψ hRs, Matrix.smul_mul, Matrix.one_mul, trace_smul,
    smul_eq_mul] at hfin
  have hn := HomBasis.card_ne_zero' (Classical.arbitrary n)
  have hX0 : X.trace = 0 :=
    (mul_eq_zero.1 hfin).resolve_left (div_ne_zero (star_dot_self_ne_zero hψ) hn)
  have hyy : y * yᴴ ∈ F.alg R := (F.alg R).mul_mem hy ((F.algSub R).star_mem _ hy)
  have e2 : X.trace = (F.marg ψ R * (y * yᴴ)).trace := by
    rw [marg, F.trace_expect_mul_mem R _ hyy]
    show (yᴴ * dens ψ * y).trace = (dens ψ * (y * yᴴ)).trace
    rw [trace_mul_comm (dens ψ), trace_mul_comm, Matrix.mul_assoc]
  rw [e2, F.marg_eq_of_scalar ψ hRs, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul] at hX0
  have := (mul_eq_zero.1 hX0).resolve_left (div_ne_zero (star_dot_self_ne_zero hψ) hn)
  exact trace_mul_conjTranspose_self_eq_zero_iff.1 this

include inp hRs hG hpart in
/-- For nonzero `ψ`, the flattening map is injective on the subalgebra of the factors in `R`. -/
theorem flat_inj (hψ : ψ ≠ 0) {y : Matrix n n ℂ} (hy : y ∈ F.alg R) (h0 : F.flat ψ G y = 0) :
    y = 0 := by
  have h0' := h0
  rw [← evenPart_add_oddPart (par := par) y] at h0'
  simp only [flat, Matrix.mul_add, map_add] at h0'
  have he : IsHom par 0 (F.expect G (dens ψ * evenPart par y)) :=
    F.expect_isHom G (by simpa using inp.hom.mul (isHom_evenPart y))
  have ho : IsHom par 1 (F.expect G (dens ψ * oddPart par y)) :=
    F.expect_isHom G (by simpa using inp.hom.mul (isHom_oddPart y))
  have hu := isHom_unique he ho (isHom_zero 0) (isHom_zero 1) (by rw [h0', add_zero])
  have e0 := F.flat_inj_hom inp hRs hG hpart hψ (F.evenPart_mem_alg R hy) (isHom_evenPart y) hu.1
  have e1 := F.flat_inj_hom inp hRs hG hpart hψ (F.oddPart_mem_alg R hy) (isHom_oddPart y) hu.2
  rw [← evenPart_add_oddPart (par := par) y, e0, e1, add_zero]

/-- The flattening as a linear map. -/
def flatL (ψ : n → ℂ) (B : Finset (Fin F.m)) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (F.expect B).comp (LinearMap.mulLeft ℂ (dens ψ))

include inp hRs hG hpart in
/-- **The flattening from the labelled factors onto the unpaired factors is onto.** -/
theorem flat_surjective (hψ : ψ ≠ 0) : ∀ y ∈ F.alg R, ∃ x ∈ F.alg G, F.flat ψ R x = y := by
  let K := ((F.flatL ψ R).comp (F.flatL ψ G)).restrict
    (p := Subalgebra.toSubmodule (F.alg R)) (q := Subalgebra.toSubmodule (F.alg R))
    (fun x _ => F.expect_mem R _)
  have hinj : Function.Injective K := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨y, hy⟩ hK
    have hK' : F.flat ψ R (F.flat ψ G y) = 0 := congrArg Subtype.val hK
    have hyh : yᴴ ∈ F.alg R := (F.algSub R).star_mem _ hy
    have e1 : (yᴴ * F.flat ψ R (F.flat ψ G y)).trace =
        ((F.flat ψ G y)ᴴ * F.flat ψ G y).trace := by
      rw [show F.flat ψ R (F.flat ψ G y) = F.expect R (dens ψ * F.flat ψ G y) from rfl,
        F.trace_mul_expect_mem R _ hyh]
      have h3 : ((F.flat ψ G y)ᴴ * F.flat ψ G y).trace = ((dens ψ * y)ᴴ * F.flat ψ G y).trace := by
        rw [show (F.flat ψ G y)ᴴ = (F.expect G (dens ψ * y))ᴴ from rfl, F.trace_expect_mul,
          F.expect_fix G (F.flat_mem ψ G y)]
      rw [h3, conjTranspose_mul, dens_herm, Matrix.mul_assoc]
    rw [hK', Matrix.mul_zero, trace_zero, eq_comm, trace_conjTranspose_mul_self_eq_zero_iff] at e1
    exact Subtype.ext (F.flat_inj inp hRs hG hpart hψ hy e1)
  have hsurj := LinearMap.injective_iff_surjective.1 hinj
  intro y hy
  obtain ⟨⟨z, hz⟩, hzy⟩ := hsurj ⟨y, hy⟩
  exact ⟨F.flat ψ G z, F.flat_mem ψ G z, congrArg Subtype.val hzy⟩

end Surj

/-! ### The induction -/

/-- For nonzero `ψ` and pair inputs, if every unlabelled factor outside a set `R` of unlabelled
    factors has an unlabelled partner outside `R`, distinct from it, forming an involution with the
    pair property, then the pair conclusion holds. -/
theorem pairConclusion_aux (inp : F.PairInputs ψ lab) (hψ : ψ ≠ 0) :
    ∀ (k : ℕ) (R : Finset (Fin F.m)), R.card = k → (∀ r ∈ R, ¬ lab r) →
      ∀ partner : Fin F.m → Fin F.m, (∀ s, ¬ lab s → s ∉ R → partner s ∉ R ∧
        ¬ lab (partner s) ∧ partner s ≠ s ∧ partner (partner s) = s ∧ F.PairProp ψ s (partner s)) →
      F.PairConclusion ψ lab := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro R hk hR partner hpart
  classical
  by_cases hsc : IsScalar (F.marg ψ R)
  · rcases R.eq_empty_or_nonempty with rfl | hne
    · refine ⟨partner, fun s hs => ?_⟩
      obtain ⟨-, h1, h2, h3, h4⟩ := hpart s hs (Finset.notMem_empty s)
      exact ⟨h1, h2, h3, h4⟩
    · exfalso
      let G := Finset.univ.filter lab
      have hG : ∀ g, g ∈ G ↔ lab g := by simp [G]
      refine inp.step4 R G ?_ hne hR (fun g hg => (hG g).1 hg) hsc
        (flat_surjective inp hsc hG hpart hψ)
      rw [Finset.disjoint_left]
      intro r hr hrG
      exact hR r hr ((hG r).1 hrG)
  · obtain ⟨s, hs, s', hs', hss, hns⟩ := exists_pair_in inp hR hsc
    have hp : F.PairProp ψ s s' := F.pairProp_of_nonscalar hψ inp.hom inp.r1 hss inp.one
      (inp.dich s {s'} (by simpa using hss)) (inp.dich s' {s} (by simpa using hss.symm)) hns
    let partner' : Fin F.m → Fin F.m := fun t =>
      if t = s then s' else if t = s' then s else partner t
    let R' := (R.erase s).erase s'
    have memR' : ∀ t, t ∈ R' ↔ t ∈ R ∧ t ≠ s ∧ t ≠ s' := by
      intro t; simp only [R', Finset.mem_erase]; tauto
    have hlt : R' ⊂ R := (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hs)
    refine ih R'.card (hk ▸ Finset.card_lt_card hlt) R' rfl
      (fun r hr => hR r ((memR' r).1 hr).1) partner' ?_
    intro t ht htR'
    by_cases h1 : t = s
    · subst h1
      have e1 : partner' t = s' := by simp [partner']
      have e2 : partner' s' = t := by simp [partner', Ne.symm hss]
      rw [e1, e2]
      exact ⟨fun h => ((memR' s').1 h).2.2 rfl, hR s' hs', Ne.symm hss, rfl, hp⟩
    by_cases h2 : t = s'
    · subst h2
      have e1 : partner' t = s := by simp [partner', h1]
      have e2 : partner' s = t := by simp [partner']
      rw [e1, e2]
      exact ⟨fun h => ((memR' s).1 h).2.1 rfl, hR s hs, hss, rfl, F.pairProp_symm ψ hp⟩
    have htR : t ∉ R := fun h => htR' ((memR' t).2 ⟨h, h1, h2⟩)
    obtain ⟨hpR, hpl, hpne, hpinv, hpp⟩ := hpart t ht htR
    have e1 : partner' t = partner t := by simp [partner', h1, h2]
    have hps : partner t ≠ s := fun e => hpR (e ▸ hs)
    have hps' : partner t ≠ s' := fun e => hpR (e ▸ hs')
    have e2 : partner' (partner t) = t := by simp [partner', hps, hps', hpinv]
    rw [e1, e2]
    exact ⟨fun h => hpR ((memR' _).1 h).1, hpl, hpne, rfl, hpp⟩

/-- **The pair claim from its inputs** (Lemma 15.21). -/
theorem pairConclusion (inp : F.PairInputs ψ lab) (hψ : ψ ≠ 0) : F.PairConclusion ψ lab := by
  classical
  refine pairConclusion_aux inp hψ _ (Finset.univ.filter fun s => ¬ lab s) rfl
    (fun r hr => (Finset.mem_filter.1 hr).2) id ?_
  intro s hs hsR
  exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩) hsR

end Factorization

end SymPlGH.Algebra.Super

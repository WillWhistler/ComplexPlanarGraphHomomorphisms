module

public import SymPlGH.Paper.PrintedFirstA2S12

/-!
# Lemmas 12.1 and 12.7 for tables with values in any field of characteristic zero

Section 12.1 takes tables `F : ℒ^k → ℂ`. A closed family of such tables (`ClosedTableFamily`) is
closed under products, identifications of positions and sums over the last position, and contains
the constant one. Over any field of characteristic zero, in particular over `ℂ`, a closed family of
finite type has the conclusions (a)–(d) of Lemma 12.1 (`lemma_12_1_full`), and the positive tests of
Lemma 12.7 hold with `K` zero or a nonzero multiple of a member (`lemma_12_7_full`).

The ratios of two nonzero entries of a member lie in one finite set of roots of unity; they generate
a number field `E`. Every member is a nonzero scalar times a table with values in `E`, and these
tables form a closed family over `E` of finite type, to which Lemma 12.1 over a number field
applies. Supports, row rays and their numbers are unchanged by the scalar and by the inclusion
`E → K`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.TableFamily

open SymPlGH SymPlGH.Core SymPlGH.Statement SymPlGH.Problem SymPlGH.Problem.CaiChen
open SymPlGH.FiniteType SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

/-- A closed family of tables on `d` labels with values in a field `K`: it contains the constant
one, and it is closed under entrywise products, identifications of positions and sums over the
last position (Section 12.1). -/
structure ClosedTableFamily (K : Type*) [Field K] (d : ℕ) where
  functions : (n : ℕ) → Set ((Fin n → Fin d) → K)
  one : ∀ n, (fun _ => 1) ∈ functions n
  mul : ∀ {n f g}, f ∈ functions n → g ∈ functions n → (fun a => f a * g a) ∈ functions n
  reindex : ∀ {n m f}, f ∈ functions n → (index : Fin n → Fin m) →
    (fun a => f (a ∘ index)) ∈ functions m
  sumLast : ∀ {n f}, f ∈ functions (n + 1) → (fun a => ∑ c : Fin d, f (Fin.snoc a c)) ∈ functions n

/-- The nonzero rays of the rows of a table over its last position. -/
def nonzeroRowRaySet (K : Type*) [Field K] {d n : ℕ} (f : (Fin (n + 1) → Fin d) → K) :
    Finset (Submodule K (Fin d → K)) := by
  classical
  exact (Finset.univ.image (fun row : Fin n → Fin d =>
    projectiveRay K (nonplanarRowVector f row))).erase ⊥

/-- The relation "the rows at `u` and `u'` are nonzero and have the same direction" on pairs of
prefixes, written as one tuple of length `n + n`. -/
def NonzeroRowRayRelation (K : Type*) [Field K] {d n : ℕ} (f : (Fin (n + 1) → Fin d) → K)
    (assignment : Fin (n + n) → Fin d) : Prop :=
  let left := assignment ∘ Fin.castAdd n
  let right := assignment ∘ Fin.natAdd n
  nonplanarRowVector f left ≠ 0 ∧
    projectiveRay K (nonplanarRowVector f left) = projectiveRay K (nonplanarRowVector f right)

section Ratios

variable {K : Type*} [Field K] {d : ℕ} (family : ClosedTableFamily K d)

/-- A closed family contains the positive powers of its members. -/
theorem pow_mem {n : ℕ} {f : (Fin n → Fin d) → K} (hf : f ∈ family.functions n) :
    ∀ k : ℕ, (fun a => f a ^ (k + 1)) ∈ family.functions n
  | 0 => by simpa using hf
  | k + 1 => by
    have := family.mul (pow_mem hf k) hf
    simpa [pow_succ] using this

/-- The tuple of arity `d * d` reading two tuples. -/
private def pairIndex {n : ℕ} (a b : Fin n → Fin d) : Fin n → Fin (d * d) :=
  fun i => finProdFinEquiv (a i, b i)

private def pairFirst (d : ℕ) : Fin (d * d) → Fin d := fun k => (finProdFinEquiv.symm k).1

private def pairSecond (d : ℕ) : Fin (d * d) → Fin d := fun k => (finProdFinEquiv.symm k).2

private theorem pairFirst_comp {n : ℕ} (a b : Fin n → Fin d) :
    pairFirst d ∘ pairIndex a b = a := by
  funext i
  simp [pairFirst, pairIndex]

private theorem pairSecond_comp {n : ℕ} (a b : Fin n → Fin d) :
    pairSecond d ∘ pairIndex a b = b := by
  funext i
  simp [pairSecond, pairIndex]

/-- The nonzero entries of a member differ by roots of unity. -/
theorem tableRatio_pow_eq_one (finite : (projectiveRay K '' family.functions (d * d)).Finite)
    {n : ℕ} {f : (Fin n → Fin d) → K} (hf : f ∈ family.functions n) {a b : Fin n → Fin d}
    (ha : f a ≠ 0) (hb : f b ≠ 0) : ∃ k : ℕ, 0 < k ∧ (f a / f b) ^ k = 1 := by
  classical
  let g : (Fin (d * d) → Fin d) → K := fun x => f (x ∘ pairIndex a b)
  have hg : g ∈ family.functions (d * d) := family.reindex hf (pairIndex a b)
  have g1 : g (pairFirst d) = f a := by
    change f (pairFirst d ∘ pairIndex a b) = f a
    rw [pairFirst_comp]
  have g2 : g (pairSecond d) = f b := by
    change f (pairSecond d ∘ pairIndex a b) = f b
    rw [pairSecond_comp]
  have : Finite (projectiveRay K '' family.functions (d * d)) := finite.to_subtype
  let ray : ℕ → (projectiveRay K '' family.functions (d * d)) := fun k =>
    ⟨projectiveRay K (fun x => g x ^ (k + 1)), ⟨_, pow_mem family hg k, rfl⟩⟩
  obtain ⟨k, l, hkl, heq⟩ := Finite.exists_ne_map_eq_of_infinite ray
  have hray : projectiveRay K (fun x => g x ^ (k + 1)) = projectiveRay K (fun x => g x ^ (l + 1)) :=
    congrArg Subtype.val heq
  have minor := ((projectiveRay_eq_iff_minors _ _).mp hray).2 (pairFirst d) (pairSecond d)
  simp only [g1, g2] at minor
  rcases Nat.lt_or_gt_of_ne hkl with h | h
  · refine ⟨l - k, by omega, ?_⟩
    have e : (f a / f b) ^ (l - k) * ((f a) ^ (k + 1) * (f b) ^ (l + 1)) =
        (f a) ^ (l + 1) * (f b) ^ (k + 1) := by
      rw [div_pow, show l + 1 = (l - k) + (k + 1) by omega, pow_add, pow_add]
      field_simp
      ring
    have hne : (f a) ^ (k + 1) * (f b) ^ (l + 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)
    have h2 : (f a) ^ (l + 1) * (f b) ^ (k + 1) = (f a) ^ (k + 1) * (f b) ^ (l + 1) := by
      rw [minor]; ring
    exact (mul_eq_right₀ hne).mp (e.trans h2)
  · refine ⟨k - l, by omega, ?_⟩
    have e : (f a / f b) ^ (k - l) * ((f a) ^ (l + 1) * (f b) ^ (k + 1)) =
        (f a) ^ (k + 1) * (f b) ^ (l + 1) := by
      rw [div_pow, show k + 1 = (k - l) + (l + 1) by omega, pow_add, pow_add]
      field_simp
      ring
    have hne : (f a) ^ (l + 1) * (f b) ^ (k + 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)
    have h2 : (f a) ^ (k + 1) * (f b) ^ (l + 1) = (f a) ^ (l + 1) * (f b) ^ (k + 1) := by
      rw [minor]; ring
    exact (mul_eq_right₀ hne).mp (e.trans h2)

/-- The ratio read from a ray at the two pair tuples. -/
private def rayRatio (ray : Submodule K ((Fin (d * d) → Fin d) → K)) : K := by
  classical
  exact if h : ∃ g : (Fin (d * d) → Fin d) → K, projectiveRay K g = ray ∧ g (pairFirst d) ≠ 0 then
    h.choose (pairSecond d) / h.choose (pairFirst d) else 0

private theorem rayRatio_eq (g : (Fin (d * d) → Fin d) → K) (live : g (pairFirst d) ≠ 0) :
    rayRatio (projectiveRay K g) = g (pairSecond d) / g (pairFirst d) := by
  classical
  have key : ∀ g' : (Fin (d * d) → Fin d) → K, projectiveRay K g' = projectiveRay K g →
      g' (pairSecond d) / g' (pairFirst d) = g (pairSecond d) / g (pairFirst d) := by
    intro g' same
    obtain ⟨c, hc⟩ := (projectiveRay_eq_iff K g' g).mp same
    rw [← hc]
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul]
    have unit : (c : K) ≠ 0 := c.ne_zero
    by_cases zero : g' (pairFirst d) = 0
    · simp [zero]
    · field_simp
  unfold rayRatio
  split_ifs with h
  · exact key _ h.choose_spec.1
  · exact absurd ⟨g, rfl, live⟩ h

/-- The ratios of two entries of one member, the first nonzero, lie in one finite set. -/
theorem exists_finite_ratios (finite : (projectiveRay K '' family.functions (d * d)).Finite) :
    ∃ ratios : Finset K, ∀ n (f : (Fin n → Fin d) → K), f ∈ family.functions n →
      ∀ a b, f a ≠ 0 → f b / f a ∈ ratios := by
  classical
  refine ⟨finite.toFinset.image rayRatio, ?_⟩
  intro n f mem a b live
  let g : (Fin (d * d) → Fin d) → K := fun c => f (c ∘ pairIndex a b)
  have gmem : g ∈ family.functions (d * d) := family.reindex mem (pairIndex a b)
  have gFirst : g (pairFirst d) = f a := by
    change f (pairFirst d ∘ pairIndex a b) = f a
    rw [pairFirst_comp]
  have gSecond : g (pairSecond d) = f b := by
    change f (pairSecond d ∘ pairIndex a b) = f b
    rw [pairSecond_comp]
  refine Finset.mem_image.mpr ⟨projectiveRay K g, ?_, ?_⟩
  · exact finite.mem_toFinset.mpr ⟨g, gmem, rfl⟩
  · rw [rayRatio_eq g (gFirst ▸ live), gFirst, gSecond]

/-- One exponent `n₀ > 0` kills all the ratios of nonzero entries. -/
theorem exists_ratio_exponent (finite : (projectiveRay K '' family.functions (d * d)).Finite) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n (f : (Fin n → Fin d) → K), f ∈ family.functions n →
      ∀ a b, f a ≠ 0 → f b ≠ 0 → (f b / f a) ^ n₀ = 1 := by
  classical
  obtain ⟨S, hS⟩ := exists_finite_ratios family finite
  let k : K → ℕ := fun x => if h : ∃ k : ℕ, 0 < k ∧ x ^ k = 1 then h.choose else 1
  have kpos (x : K) : 0 < k x := by
    simp only [k]; split_ifs with h
    · exact h.choose_spec.1
    · exact one_pos
  refine ⟨∏ x ∈ S, k x, Finset.prod_pos fun x _ => kpos x, fun n f mem a b ha hb => ?_⟩
  have root : ∃ j : ℕ, 0 < j ∧ (f b / f a) ^ j = 1 := tableRatio_pow_eq_one family finite mem hb ha
  have hk : (f b / f a) ^ k (f b / f a) = 1 := by
    simp only [k, root, dite_true]; exact root.choose_spec.2
  obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem k (hS n f mem a b ha)
  rw [ht, pow_mul, hk, one_pow]

end Ratios

section Transfer

variable {K : Type} [Field K] [CharZero K] {d : ℕ}

/-- A number field inside `K` presented with a rational basis and an embedding into `Qbar`; it
carries no palette. -/
@[reducible] def subfieldPresentation (E : IntermediateField ℚ K) [FiniteDimensional ℚ E] :
    Presentation d := by
  letI : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.of_finite ℚ E
  exact {
    K := E
    dimension := Module.finrank ℚ E
    coordinates := (Module.finBasis ℚ E).equivFun
    intoQbar := (IsAlgClosed.lift (R := ℚ) (S := E) (M := Qbar)).toRingHom
    palette := ⟨[], []⟩ }

variable (E : IntermediateField ℚ K)

/-- The tables with values in `E` whose image in `K`, times a nonzero scalar, is a member. -/
def subfieldFamily [FiniteDimensional ℚ E] (family : ClosedTableFamily K d) :
    ClosedRecordFamily (subfieldPresentation (d := d) E) where
  functions n := {g | ∃ c : K, c ≠ 0 ∧ (fun a => c * ((g a : E) : K)) ∈ family.functions n}
  one n := ⟨1, one_ne_zero, by simpa using family.one n⟩
  mul := by
    rintro n f g ⟨c, hc, hf⟩ ⟨c', hc', hg⟩
    refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
    have h := family.mul hf hg
    convert h using 2 with a
    push_cast
    ring
  reindex := by
    rintro n m f ⟨c, hc, hf⟩ index
    exact ⟨c, hc, family.reindex hf index⟩
  sumLast := by
    rintro n f ⟨c, hc, hf⟩
    refine ⟨c, hc, ?_⟩
    have h := family.sumLast hf
    convert h using 2 with a
    push_cast
    rw [Finset.mul_sum]

private theorem scaled_eq_zero_iff {ι : Type*} {c : K} (hc : c ≠ 0) (v : ι → E) :
    (fun i => c * ((v i : E) : K)) = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    simp only [Pi.zero_apply, mul_eq_zero, hc, false_or] at this
    exact_mod_cast this
  · rintro rfl
    funext i
    simp

private theorem scaled_ray_eq_iff {ι : Type*} {c : K} (hc : c ≠ 0) (v w : ι → E) :
    projectiveRay K (fun i => c * ((v i : E) : K)) = projectiveRay K (fun i => c * ((w i : E) : K)) ↔
      projectiveRay E v = projectiveRay E w := by
  have hv : (fun i => c * ((v i : E) : K)) = c • fun i => algebraMap E K (v i) := by
    funext i; simp
  have hw : (fun i => c * ((w i : E) : K)) = c • fun i => algebraMap E K (w i) := by
    funext i; simp
  rw [hv, hw, projectiveRay_smul_nonzero K c hc, projectiveRay_smul_nonzero K c hc]
  exact projectiveRay_map_eq_iff (algebraMap E K) v w

private theorem card_erase_image_eq {α β γ : Type*} [Fintype α] [DecidableEq β] [DecidableEq γ]
    (u : α → β) (v : α → γ) (b₀ : β) (c₀ : γ) (zero : ∀ x, u x = b₀ ↔ v x = c₀)
    (fibres : ∀ x y, u x = u y ↔ v x = v y) :
    ((Finset.univ.image u).erase b₀).card = ((Finset.univ.image v).erase c₀).card := by
  classical
  have eu : (Finset.univ.image u).erase b₀ = (Finset.univ.filter fun x => u x ≠ b₀).image u := by
    ext y; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨hy, x, rfl⟩; exact ⟨x, hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨hx, x, rfl⟩
  have ev : (Finset.univ.image v).erase c₀ = (Finset.univ.filter fun x => u x ≠ b₀).image v := by
    ext y; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨hy, x, rfl⟩; exact ⟨x, fun h => hy ((zero x).mp h), rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨fun h => hx ((zero x).mpr h), x, rfl⟩
  rw [eu, ev, ← Set.ncard_coe_finset, ← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_image]
  exact image_ncard_eq_of_fibres _ u v fun x _ y _ => fibres x y

/-- Every member is a nonzero scalar times a table with values in the field generated by the
ratios. -/
private theorem exists_scaled_rep (family : ClosedTableFamily K d)
    (ratios : ∀ n (f : (Fin n → Fin d) → K), f ∈ family.functions n →
      ∀ a b, f a ≠ 0 → f b / f a ∈ E)
    {n : ℕ} {f : (Fin n → Fin d) → K} (mem : f ∈ family.functions n) :
    ∃ c : K, c ≠ 0 ∧ ∃ g : (Fin n → Fin d) → E, f = fun a => c * ((g a : E) : K) := by
  classical
  by_cases h : ∃ a₀, f a₀ ≠ 0
  · obtain ⟨a₀, h₀⟩ := h
    refine ⟨f a₀, h₀, fun a => ⟨f a / f a₀, ratios n f mem a₀ a h₀⟩, ?_⟩
    funext a
    simp only
    field_simp
  · push Not at h
    refine ⟨1, one_ne_zero, 0, ?_⟩
    funext a
    simp [h a]

end Transfer

/-- **Lemma 12.1** (the table lemma), for tables with values in any field `K` of characteristic
zero, in particular `K = ℂ`. Let `family` be a closed family of finite type on `d` labels: its
members of arity `d * d` have finitely many rays. (a) The ratios of two entries of one member, the
first nonzero, for all members, lie in one finite set; the ratios of nonzero entries are roots of
unity whose orders divide one integer `n₀`. (b) One Mal'tsev operation `φ`
(`φ(a, b, b) = a = φ(b, b, a)`) preserves the support of every member. (c) Over the last position,
the nonzero rows of a member have at most `d` directions. (d) For every member, the relation "the
rows at `u` and `u'` are nonzero and have the same direction" is preserved by `φ`. -/
theorem lemma_12_1_full {K : Type} [Field K] [CharZero K] {d : ℕ} (family : ClosedTableFamily K d)
    (finite : (projectiveRay K '' family.functions (d * d)).Finite) :
    (∃ ratios : Finset K, ∀ n (f : (Fin n → Fin d) → K), f ∈ family.functions n →
      ∀ a b, f a ≠ 0 → f b / f a ∈ ratios) ∧
    (∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n (f : (Fin n → Fin d) → K), f ∈ family.functions n →
      ∀ a b, f a ≠ 0 → f b ≠ 0 → (f b / f a) ^ n₀ = 1) ∧
    ∃ op : Fin d → Fin d → Fin d → Fin d, IsMalTsev op ∧
      (∀ n (f : (Fin n → Fin d) → K), f ∈ family.functions n →
        PreservesRelation op (fun a => f a ≠ 0)) ∧
      (∀ n (f : (Fin (n + 1) → Fin d) → K), f ∈ family.functions (n + 1) →
        (nonzeroRowRaySet K f).card ≤ d) ∧
      (∀ n (f : (Fin (n + 1) → Fin d) → K), f ∈ family.functions (n + 1) →
        PreservesRelation op (NonzeroRowRayRelation K f)) := by
  classical
  obtain ⟨S, hS⟩ := exists_finite_ratios family finite
  obtain ⟨n₀, hn₀, hroot⟩ := exists_ratio_exponent family finite
  refine ⟨⟨S, hS⟩, ⟨n₀, hn₀, hroot⟩, ?_⟩
  -- the ratios that occur, and the number field they generate
  let T : Set K := {x | ∃ n, ∃ f : (Fin n → Fin d) → K, f ∈ family.functions n ∧
    ∃ a b, f a ≠ 0 ∧ f b / f a = x}
  have hTS : T ⊆ (S : Set K) := by
    rintro x ⟨n, f, mem, a, b, ha, rfl⟩
    exact hS n f mem a b ha
  have : Finite T := (S.finite_toSet.subset hTS).to_subtype
  have integral : ∀ x ∈ T, IsIntegral ℚ x := by
    rintro x ⟨n, f, mem, a, b, ha, rfl⟩
    by_cases hb : f b = 0
    · rw [hb, zero_div]; exact isIntegral_zero
    · exact IsIntegral.of_pow hn₀ (by rw [hroot n f mem a b ha hb]; exact isIntegral_one)
  let E : IntermediateField ℚ K := IntermediateField.adjoin ℚ T
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin integral
  have ratiosE : ∀ n (f : (Fin n → Fin d) → K), f ∈ family.functions n →
      ∀ a b, f a ≠ 0 → f b / f a ∈ E := fun n f mem a b ha =>
    IntermediateField.subset_adjoin ℚ T ⟨n, f, mem, a, b, ha, rfl⟩
  let F' := subfieldFamily (d := d) E family
  -- the family over `E` has finite type
  have finite' : (projectiveRay (subfieldPresentation (d := d) E).K ''
      F'.functions (d * d)).Finite := by
    rw [← finite_projectiveRay_map_iff (algebraMap E K)]
    apply finite.subset
    rintro r ⟨_, ⟨g, ⟨c, hc, hg⟩, rfl⟩, rfl⟩
    refine ⟨_, hg, ?_⟩
    have e : (fun a => c * ((g a : E) : K)) = c • fun a => algebraMap E K (g a) := by
      funext a; simp
    rw [e, projectiveRay_smul_nonzero K c hc]
  obtain ⟨-, -, op, hop, supp, card, rows⟩ := lemma_12_1_printed_core F' finite'
  refine ⟨op, hop, ?_, ?_, ?_⟩
  · intro n f mem
    obtain ⟨c, hc, g, rfl⟩ := exists_scaled_rep E family ratiosE mem
    have h := supp n g ⟨c, hc, mem⟩
    have e : (fun a => c * ((g a : E) : K) ≠ 0) = fun a => g a ≠ 0 := by
      funext a
      simp [hc]
    rw [e]
    exact h
  · intro n f mem
    obtain ⟨c, hc, g, rfl⟩ := exists_scaled_rep E family ratiosE mem
    refine le_of_eq_of_le ?_ (card n g ⟨c, hc, mem⟩)
    unfold nonzeroRowRaySet nonplanarNonzeroRowRaySet
    exact card_erase_image_eq _ _ _ _
      (fun row => by
        rw [projectiveRay_eq_bot_iff, projectiveRay_eq_bot_iff]
        exact scaled_eq_zero_iff E hc (nonplanarRowVector g row))
      (fun row row' => scaled_ray_eq_iff E hc (nonplanarRowVector g row)
        (nonplanarRowVector g row'))
  · intro n f mem
    obtain ⟨c, hc, g, rfl⟩ := exists_scaled_rep E family ratiosE mem
    have h := rows n g ⟨c, hc, mem⟩
    have e : NonzeroRowRayRelation K (fun a => c * ((g a : E) : K)) =
        NonplanarNonzeroRowRayRelation (subfieldPresentation (d := d) E) g := by
      have rowv : ∀ row : Fin n → Fin d,
          nonplanarRowVector (fun a => c * ((g a : E) : K)) row =
            fun i => c * ((nonplanarRowVector g row i : E) : K) := fun _ => rfl
      funext assignment
      apply propext
      unfold NonzeroRowRayRelation NonplanarNonzeroRowRayRelation
      simp only [rowv]
      exact and_congr (not_congr (scaled_eq_zero_iff E hc _)) (scaled_ray_eq_iff E hc _ _)
    rw [e]
    exact h

/-- **Lemma 12.1 (the table lemma).** The printed statement: `SymPlGH.Paper.TableFamily.lemma_12_1_full`. -/
alias _root_.SymPlGH.Paper.lemma_12_1_printed := SymPlGH.Paper.TableFamily.lemma_12_1_full

section PositiveTests

open Matrix
open SymPlGH.Evaluation.Odd.Overlap (IsGram OneNonzeroValue positiveTest)

/-- **Lemma 12.7** (positive tests), for a closed family of tables with values in any field `K`,
in particular `K = ℂ`. Let `Inv` be preserved by an operation `φ` that preserves the supports of
the members of the family, and `M z` (`z ∈ Inv`) positive semidefinite matrices of one size whose
traces `tr(M z M z')` have one nonzero value. (a) Two nonzero matrices among them are equal or have
product zero, and `tr(M z M z') ≠ 0` if and only if `M z` and `M z'` are nonzero and equal. (b) For
`G` zero or a nonzero multiple of a member, and `ρ` commuting with `φ` with
`tr(M z M z') ≠ 0 ↔ G(ρ(z, z')) ≠ 0`, the relation "`M z` and `M z'` are nonzero and equal" is
preserved, and, for a Mal'tsev `φ`, so is `{z : M z = M z₀}` for every `z₀` with `M z₀ ≠ 0`. -/
theorem lemma_12_7_full {K : Type*} [Field K] {d : ℕ} (family : ClosedTableFamily K d)
    {op : Fin d → Fin d → Fin d → Fin d} {n : ℕ} {ι : Type} [Fintype ι]
    (hfam : ∀ m (f : (Fin m → Fin d) → K), f ∈ family.functions m →
      PreservesRelation op (fun a => f a ≠ 0))
    (malTsev : IsMalTsev op)
    (Inv : (Fin n → Fin d) → Prop) (hInv : PreservesRelation op Inv)
    (M : (Fin n → Fin d) → Matrix ι ι ℂ) (pos : ∀ z, Inv z → IsGram (M z))
    (R1 : OneNonzeroValue fun (z w : {z // Inv z}) => (M z.1 * M w.1).trace) :
    (∀ {z z' : Fin n → Fin d}, Inv z → Inv z' → M z ≠ 0 → M z' ≠ 0 →
      M z = M z' ∨ M z * M z' = 0) ∧
    (∀ {z z' : Fin n → Fin d}, Inv z → Inv z' →
      ((M z * M z').trace ≠ 0 ↔ M z ≠ 0 ∧ M z' ≠ 0 ∧ M z = M z')) ∧
    (∀ {m : ℕ} {G : (Fin m → Fin d) → K},
      (G = 0 ∨ ∃ c : K, c ≠ 0 ∧ ∃ f ∈ family.functions m, G = c • f) →
      ∀ (ρ : (Fin n → Fin d) → (Fin n → Fin d) → Fin m → Fin d),
      (∀ w₁ w₂ w₃ w₁' w₂' w₃', Inv w₁ → Inv w₂ → Inv w₃ → Inv w₁' → Inv w₂' → Inv w₃' →
        ρ (combineTuple op w₁ w₂ w₃) (combineTuple op w₁' w₂' w₃') =
          combineTuple op (ρ w₁ w₁') (ρ w₂ w₂') (ρ w₃ w₃')) →
      (∀ z z', Inv z → Inv z' → ((M z * M z').trace ≠ 0 ↔ G (ρ z z') ≠ 0)) →
      (∀ {z₁ z₂ z₃ z₁' z₂' z₃' : Fin n → Fin d},
        Inv z₁ ∧ Inv z₁' ∧ M z₁ ≠ 0 ∧ M z₁ = M z₁' →
        Inv z₂ ∧ Inv z₂' ∧ M z₂ ≠ 0 ∧ M z₂ = M z₂' →
        Inv z₃ ∧ Inv z₃' ∧ M z₃ ≠ 0 ∧ M z₃ = M z₃' →
        Inv (combineTuple op z₁ z₂ z₃) ∧ Inv (combineTuple op z₁' z₂' z₃') ∧
          M (combineTuple op z₁ z₂ z₃) ≠ 0 ∧
          M (combineTuple op z₁ z₂ z₃) = M (combineTuple op z₁' z₂' z₃')) ∧
      ∀ {z₀ : Fin n → Fin d}, Inv z₀ → M z₀ ≠ 0 →
        PreservesRelation op (fun z => Inv z ∧ M z = M z₀)) := by
  have tr := fun {z z' : Fin n → Fin d} (hz : Inv z) (hz' : Inv z') =>
    PositiveTests.trace_ne_zero_iff_nonzero_eq Inv M pos R1 hz hz'
  refine ⟨fun {z z'} hz hz' nz nz' => positiveTest (M := fun a : {z // Inv z} => M a.1)
      (fun a => pos a.1 a.2) R1 (z := ⟨z, hz⟩) (w := ⟨z', hz'⟩) nz nz',
    fun {z z'} hz hz' => ?_, ?_⟩
  · rw [tr hz hz']
    exact ⟨fun ⟨nz, e⟩ => ⟨nz, e ▸ nz, e⟩, fun ⟨nz, _, e⟩ => ⟨nz, e⟩⟩
  · intro m G hG ρ hρ hkern
    -- the support of `G` is preserved
    have support : PreservesRelation op (fun a => G a ≠ 0) := by
      rcases hG with rfl | ⟨c, hc, f, hf, rfl⟩
      · intro a _ _ ha
        exact absurd rfl ha
      · have key : ∀ a, (c • f) a ≠ 0 ↔ f a ≠ 0 := fun a => by
          simp only [Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hc, false_or]
        intro a₁ a₂ a₃ h₁ h₂ h₃
        exact (key _).2 (hfam m f hf _ _ _ ((key _).1 h₁) ((key _).1 h₂) ((key _).1 h₃))
    have pair : ∀ {z₁ z₂ z₃ z₁' z₂' z₃' : Fin n → Fin d},
        Inv z₁ ∧ Inv z₁' ∧ M z₁ ≠ 0 ∧ M z₁ = M z₁' →
        Inv z₂ ∧ Inv z₂' ∧ M z₂ ≠ 0 ∧ M z₂ = M z₂' →
        Inv z₃ ∧ Inv z₃' ∧ M z₃ ≠ 0 ∧ M z₃ = M z₃' →
        Inv (combineTuple op z₁ z₂ z₃) ∧ Inv (combineTuple op z₁' z₂' z₃') ∧
          M (combineTuple op z₁ z₂ z₃) ≠ 0 ∧
          M (combineTuple op z₁ z₂ z₃) = M (combineTuple op z₁' z₂' z₃') := by
      intro z₁ z₂ z₃ z₁' z₂' z₃' h₁ h₂ h₃
      obtain ⟨a₁, a₁', r₁⟩ := h₁
      obtain ⟨a₂, a₂', r₂⟩ := h₂
      obtain ⟨a₃, a₃', r₃⟩ := h₃
      have g (z z' : Fin n → Fin d) (hz : Inv z) (hz' : Inv z') (r : M z ≠ 0 ∧ M z = M z') :
          G (ρ z z') ≠ 0 :=
        (hkern z z' hz hz').mp ((tr hz hz').mpr r)
      have c := hInv _ _ _ a₁ a₂ a₃
      have c' := hInv _ _ _ a₁' a₂' a₃'
      have hc : G (ρ (combineTuple op z₁ z₂ z₃) (combineTuple op z₁' z₂' z₃')) ≠ 0 := by
        rw [hρ _ _ _ _ _ _ a₁ a₂ a₃ a₁' a₂' a₃']
        exact support _ _ _ (g _ _ a₁ a₁' r₁) (g _ _ a₂ a₂' r₂) (g _ _ a₃ a₃' r₃)
      exact ⟨c, c', (tr c c').mp ((hkern _ _ c c').mpr hc)⟩
    refine ⟨pair, fun {z₀} h₀ nz₀ => ?_⟩
    rintro z₁ z₂ z₃ ⟨a₁, e₁⟩ ⟨a₂, e₂⟩ ⟨a₃, e₃⟩
    have fixed : combineTuple op z₀ z₀ z₀ = z₀ := by
      funext i
      exact malTsev.1 (z₀ i) (z₀ i)
    have p := pair (z₁' := z₀) (z₂' := z₀) (z₃' := z₀)
      ⟨a₁, h₀, e₁ ▸ nz₀, e₁⟩ ⟨a₂, h₀, e₂ ▸ nz₀, e₂⟩ ⟨a₃, h₀, e₃ ▸ nz₀, e₃⟩
    rw [fixed] at p
    exact ⟨p.1, p.2.2.2⟩

/-- **Lemma 12.7 (positive tests).** The printed statement: `SymPlGH.Paper.TableFamily.lemma_12_7_full`. -/
alias _root_.SymPlGH.Paper.PositiveTests.lemma_12_7_printed := SymPlGH.Paper.TableFamily.lemma_12_7_full

end PositiveTests

end SymPlGH.Paper.TableFamily

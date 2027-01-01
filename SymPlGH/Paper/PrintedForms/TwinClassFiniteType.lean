module

public import SymPlGH.Paper.LegsEncodingSided
public import SymPlGH.Paper.GadgetsOrderOne
public import SymPlGH.FiniteType.Overlap

/-!
# Finite type from values on twin classes, and from legs

For a twinned Hadamard matrix, or block, with a period `ℓ`:

* *Finite type on twin classes* (one direction): if for every number of
  terminals, every choice of their sides and every choice of their degrees
  modulo `ℓ`, the values on twin classes of the plane gadgets with such
  terminals lie on finitely many lines, then the matrix (the block) has finite
  type. The value of a gadget is a nonzero scalar times the image of its value
  on twin classes under a linear map fixed by the sides and the degrees modulo
  `ℓ` (Lemma 6.1(ii)); repeating terminals is one more linear map.
* *Reduction to legs*: by the injective encodings of Lemma 7.6, it suffices
  that, for every `w`, the values on twin classes of the gadgets with `w` legs
  lie on finitely many lines.
* *Finite type from closing ratios* (Lemma 7.10(ii), last assertion): if for
  every `w` the closing ratios of all pairs of values on twin classes of
  gadgets with `w` legs lie in a finite set, the matrix (the block) has finite
  type.
* *Order one, bipartite kind* (Lemma 6.4): a twinned Hadamard block whose
  Hadamard factor has order one has finite type.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators

/-! ### Lines under linear maps -/

/-- Finitely many lines through finitely many linear maps: if every element of
`S` is a nonzero multiple of the image under one of finitely many linear maps
`L i` of an element of `Z i`, and each `Z i` lies on finitely many lines, then
so does `S`. -/
theorem lines_finite_of_cover {K X Y I : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [Finite I] (L : I → X →ₗ[K] Y) (Z : I → Set X)
    (hZ : ∀ i, ((fun z => Submodule.span K {z}) '' Z i).Finite) (S : Set Y)
    (hS : ∀ y ∈ S, ∃ i, ∃ z ∈ Z i, ∃ c : K, c ≠ 0 ∧ y = c • L i z) :
    ((fun y => Submodule.span K {y}) '' S).Finite := by
  refine (Set.finite_iUnion fun i => (hZ i).image (Submodule.map (L i))).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨i, z, hz, c, hc, rfl⟩ := hS y hy
  refine Set.mem_iUnion.mpr ⟨i, Submodule.span K {z}, ⟨z, hz, rfl⟩, ?_⟩
  change Submodule.map (L i) (Submodule.span K {z}) = Submodule.span K {c • L i z}
  rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc), Submodule.map_span, Set.image_singleton]

/-- Lines pulled back along an injective linear map. -/
theorem lines_finite_of_injective {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (Φ : X →ₗ[K] Y) (hΦ : Function.Injective Φ) (Z : Set X)
    (S : Set Y) (hS : ((fun y => Submodule.span K {y}) '' S).Finite) (hZ : ∀ z ∈ Z, Φ z ∈ S) :
    ((fun z => Submodule.span K {z}) '' Z).Finite := by
  refine (hS.preimage (Submodule.map_injective_of_injective hΦ).injOn).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨Φ z, hZ z hz, ?_⟩
  change Submodule.span K {Φ z} = Submodule.map Φ (Submodule.span K {z})
  rw [Submodule.map_span, Set.image_singleton]

/-- The lines of all functions on a set with at most one element are finite. -/
theorem lines_finite_of_subsingleton {K D : Type} [Field K] [Subsingleton D]
    (S : Set (D → K)) : ((fun z => Submodule.span K {z}) '' S).Finite := by
  refine ((Set.finite_singleton (Submodule.span K {fun _ : D => (1 : K)})).insert ⊥).subset ?_
  rintro _ ⟨z, -, rfl⟩
  by_cases hD : Nonempty D
  · obtain ⟨c⟩ := hD
    have hz : z = z c • fun _ : D => (1 : K) := funext fun x => by
      simp [Subsingleton.elim x c]
    by_cases h0 : z c = 0
    · left
      rw [hz, h0, zero_smul]
      exact Submodule.span_singleton_eq_bot.mpr rfl
    · right
      rw [Set.mem_singleton_iff, hz]
      exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ h0) _
  · left
    have : z = 0 := funext fun x => absurd ⟨x⟩ hD
    rw [this]
    exact Submodule.span_singleton_eq_bot.mpr rfl

/-! ### Repeated terminals as a linear map -/

open scoped Classical in
/-- `identifyTerminals occ` as a linear map. -/
def identifyTerminalsLin {K : Type} [Field K] {D : Type} [Fintype D] {n m : ℕ}
    (occ : Fin n → Fin m) : ((Fin m → D) → K) →ₗ[K] ((Fin n → D) → K) where
  toFun := identifyTerminals occ
  map_add' T T' := by
    funext x
    simp only [identifyTerminals, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c T := by
    funext x
    simp only [identifyTerminals, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
      mul_assoc]

theorem identifyTerminalsLin_apply {K : Type} [Field K] {D : Type} [Fintype D] {n m : ℕ}
    (occ : Fin n → Fin m) (T : (Fin m → D) → K) :
    identifyTerminalsLin occ T = identifyTerminals occ T := rfl

/-! ### The nonbipartite kind -/

namespace TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar}

/-- The values on twin classes of the plane gadgets with `n` terminals whose
degrees are congruent to `d` modulo `ℓ`. -/
def classValuesMod (T : TwinnedHadamard M) (ℓ n : ℕ) (d : Fin n → ℕ) :
    Set ((Fin n → Fin T.order) → Qbar) :=
  {z | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin n ⊕ V) E),
    Nonempty (TerminalDrawing G) ∧ (∀ i, vertexDegree G (.inl i) ≡ d i [MOD ℓ]) ∧
      z = T.classValue G}

/-- The values on twin classes of the plane gadgets with `w` legs (terminals
of degree one). -/
def legValues (T : TwinnedHadamard M) (w : ℕ) : Set ((Fin w → Fin T.order) → Qbar) :=
  {z | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin w ⊕ V) E),
    Nonempty (TerminalDrawing G) ∧ (∀ i, vertexDegree G (.inl i) = 1) ∧ z = T.classValue G}

/-- The phases of the terminals at fixed degrees, as a linear map from
functions of the indices to functions of the colours. -/
def phaseLin (T : TwinnedHadamard M) {n : ℕ} (d : Fin n → ℕ) :
    ((Fin n → Fin T.order) → Qbar) →ₗ[Qbar] ((Fin n → Fin q) → Qbar) where
  toFun z x := (∏ i, T.phase (x i) ^ d i) * z (T.twinClass ∘ x)
  map_add' z z' := by
    funext x
    simp only [Pi.add_apply, mul_add]
  map_smul' c z := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- **Finite type on twin classes** (nonbipartite kind). If, for every number
of terminals and every choice of their degrees modulo a period `ℓ`, the values
on twin classes of the plane gadgets with such terminals lie on finitely many
lines, then the matrix has finite type. -/
theorem finiteType_of_classValuesMod (T : TwinnedHadamard M) {ℓ : ℕ} (hℓ : T.IsPeriod ℓ)
    (h : ∀ (n : ℕ) (d : Fin n → ℕ),
      ((fun z => Submodule.span Qbar {z}) '' T.classValuesMod ℓ n d).Finite) :
    FiniteType (Matrix.of M) := by
  intro n m occ _
  refine lines_finite_of_cover (I := Fin m → Fin ℓ)
    (fun i => (identifyTerminalsLin occ).comp (T.phaseLin fun j => (i j : ℕ)))
    (fun i => T.classValuesMod ℓ m fun j => (i j : ℕ)) (fun i => h m _) _ ?_
  rintro _ ⟨f, ⟨V, E, _, _, G, hG, rfl⟩, rfl⟩
  let i : Fin m → Fin ℓ := fun j => ⟨vertexDegree G (.inl j) % ℓ, Nat.mod_lt _ hℓ.pos⟩
  refine ⟨i, T.classValue G, ⟨V, E, inferInstance, inferInstance, G, hG,
    fun j => (Nat.mod_modEq _ ℓ).symm, rfl⟩, T.scale ^ Fintype.card E,
    pow_ne_zero _ T.scale_ne_zero, ?_⟩
  have hval : gadgetValue (Matrix.of M) G =
      T.scale ^ Fintype.card E • T.phaseLin (fun j => (i j : ℕ)) (T.classValue G) := by
    funext x
    rw [T.gadgetValue_eq_classValue]
    simp only [phaseLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, i]
    rw [Finset.prod_congr rfl fun j _ => hℓ.phase_pow_mod (x j) (vertexDegree G (.inl j))]
    ring
  rw [hval]
  exact (identifyTerminalsLin occ).map_smul _ _

/-- **Reduction to legs** (nonbipartite kind). If for every `w` the values on
twin classes of the plane gadgets with `w` legs lie on finitely many lines,
the matrix has finite type. -/
theorem finiteType_of_legValues (T : TwinnedHadamard M)
    (h : ∀ w, ((fun z => Submodule.span Qbar {z}) '' T.legValues w).Finite) :
    FiniteType (Matrix.of M) := by
  obtain ⟨ℓ, hℓ⟩ := T.exists_period
  refine T.finiteType_of_classValuesMod hℓ fun n d => ?_
  obtain ⟨w, -, Φ, hΦ, henc⟩ := T.exists_legs_encoding hℓ n d
  refine lines_finite_of_injective Φ hΦ _ _ (h w) ?_
  rintro _ ⟨V, E, _, _, G, hG, hdeg, rfl⟩
  obtain ⟨V', E', _, _, G', hG', hdeg', hval⟩ := henc V E G hG hdeg
  exact ⟨V', E', inferInstance, inferInstance, G', hG', hdeg', hval.symm⟩

/-- **Lemma 7.10(ii), last assertion** (nonbipartite kind). Read the values in
`ℂ` by any embedding `ι`. If for every `w` there is a finite set `A` that
contains the closing ratios of every pair of values on twin classes of plane
gadgets with `w` legs, at every closing whose tensor is not zero, then the
matrix has finite type. -/
theorem finiteType_of_closingRatios (T : TwinnedHadamard M) (ι : Qbar →+* ℂ)
    (h : ∀ w, ∃ A : Set ℝ, A.Finite ∧ ∀ F ∈ T.legValues w, ∀ G ∈ T.legValues w,
      SymPlGH.FiniteType.CapFactorsIn A w
        (SymPlGH.FiniteType.pairDisk (fun x => ι (F x)) (fun x => ι (G x)))) :
    FiniteType (Matrix.of M) := by
  refine T.finiteType_of_legValues fun w => ?_
  obtain ⟨A, hA, caps⟩ := h w
  have hrays := (SymPlGH.FiniteType.finite_rays_of_capFactors
    ((fun F x => ι (F x)) '' T.legValues w) A hA (by
      rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩
      exact caps F hF G hG)).1
  exact (SymPlGH.FiniteType.finite_projectiveRay_map_iff ι _).mp hrays

end TwinnedHadamard

/-! ### The bipartite kind -/

namespace TwinnedHadamardBlock

variable {l r : ℕ} {B : Fin l → Fin r → Qbar}

/-- Every twinned Hadamard block has a period. -/
theorem exists_period (T : TwinnedHadamardBlock B) : ∃ ℓ, T.IsPeriod ℓ := by
  choose n hn hpow using T.rowPhase_root
  choose n' hn' hpow' using T.colPhase_root
  choose k hk hkpow using T.core_hadamard.1
  have hpos : 0 < (∏ x, n x) * (∏ y, n' y) * ∏ a, ∏ b, k a b :=
    Nat.mul_pos (Nat.mul_pos (Finset.prod_pos fun x _ => hn x) (Finset.prod_pos fun y _ => hn' y))
      (Finset.prod_pos fun a _ => Finset.prod_pos fun b _ => hk a b)
  refine ⟨2 * ((∏ x, n x) * (∏ y, n' y) * ∏ a, ∏ b, k a b),
    ⟨Nat.mul_pos two_pos hpos, even_two_mul _, fun x => ?_, fun y => ?_, fun a b => ?_⟩⟩
  · obtain ⟨c, hc⟩ : n x ∣ 2 * ((∏ x, n x) * (∏ y, n' y) * ∏ a, ∏ b, k a b) :=
      Dvd.dvd.mul_left (Dvd.dvd.mul_right (Dvd.dvd.mul_right
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ x)) _) _) _
    rw [hc, pow_mul, hpow, one_pow]
  · obtain ⟨c, hc⟩ : n' y ∣ 2 * ((∏ x, n x) * (∏ y, n' y) * ∏ a, ∏ b, k a b) :=
      Dvd.dvd.mul_left (Dvd.dvd.mul_right (Dvd.dvd.mul_left
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ y)) _) _) _
    rw [hc, pow_mul, hpow', one_pow]
  · obtain ⟨c, hc⟩ : k a b ∣ 2 * ((∏ x, n x) * (∏ y, n' y) * ∏ a, ∏ b, k a b) :=
      Dvd.dvd.mul_left (Dvd.dvd.mul_left ((Finset.dvd_prod_of_mem _ (Finset.mem_univ b)).trans
        (Finset.dvd_prod_of_mem (fun a => ∏ b, k a b) (Finset.mem_univ a))) _) _
    rw [hc, pow_mul, hkpow, one_pow]

theorem shore_eq_shoreOf (u : Fin l ⊕ Fin r) :
    shore u = SymPlGH.FiniteType.shoreOf u := by
  rcases u with x | y <;> rfl

/-- A gadget with sides vanishes at colours of the terminals off their sides. -/
theorem blockGadgetValue_eq_zero_of_not_fits {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2) (x : Fin n → Fin l ⊕ Fin r)
    (hx : ¬ ∀ i, SymPlGH.FiniteType.shoreOf (x i) = sort (.inl i)) :
    blockGadgetValue (Matrix.of B) G sort x = 0 := by
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  unfold blockGadgetValue
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
  split_ifs with hfi
  · refine absurd ?_ hi
    rw [← hfi, ← shore_eq_shoreOf]
    exact f.2 (.inl i)
  · rfl

/-- The values on twin classes of the plane gadgets with sides with `n`
terminals of sides `word` and degrees congruent to `d` modulo `ℓ`. -/
def classValuesMod (T : TwinnedHadamardBlock B) (ℓ n : ℕ) (word : Fin n → Fin 2)
    (d : Fin n → ℕ) : Set ((Fin n → Fin T.order) → Qbar) :=
  {z | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin n ⊕ V) E)
    (sort : V → Fin 2), Nonempty (TerminalDrawing G) ∧
      (∀ i, vertexDegree G (.inl i) ≡ d i [MOD ℓ]) ∧ z = T.sidedClassValue G (Sum.elim word sort)}

/-- The values on twin classes of the plane gadgets with sides with `w` legs
(left terminals of degree one). -/
def legValues (T : TwinnedHadamardBlock B) (w : ℕ) : Set ((Fin w → Fin T.order) → Qbar) :=
  {z | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin w ⊕ V) E)
    (sort : V → Fin 2), Nonempty (TerminalDrawing G) ∧ (∀ i, vertexDegree G (.inl i) = 1) ∧
      z = T.sidedClassValue G (Sum.elim (fun _ => 0) sort)}

open scoped Classical in
/-- The sides and the phases of the terminals at fixed degrees, as a linear
map from functions of the indices to functions of the colours. -/
def phaseLin (T : TwinnedHadamardBlock B) {n : ℕ} (word : Fin n → Fin 2) (d : Fin n → ℕ) :
    ((Fin n → Fin T.order) → Qbar) →ₗ[Qbar] ((Fin n → Fin l ⊕ Fin r) → Qbar) where
  toFun z x := (if ∀ i, SymPlGH.FiniteType.shoreOf (x i) = word i then (1 : Qbar) else 0) *
    (∏ i, T.colourPhase (x i) ^ d i) * z (T.colourClass ∘ x)
  map_add' z z' := by
    funext x
    simp only [Pi.add_apply, mul_add]
  map_smul' c z := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- **Finite type on twin classes** (bipartite kind). If, for every number of
terminals, every choice of their sides and every choice of their degrees
modulo a period `ℓ`, the values on twin classes of the plane gadgets with sides
with such terminals lie on finitely many lines, then the block has finite
type. -/
theorem finiteTypeBlock_of_classValuesMod (T : TwinnedHadamardBlock B) {ℓ : ℕ}
    (hℓ : T.IsPeriod ℓ)
    (h : ∀ (n : ℕ) (word : Fin n → Fin 2) (d : Fin n → ℕ),
      ((fun z => Submodule.span Qbar {z}) '' T.classValuesMod ℓ n word d).Finite) :
    FiniteTypeBlock (Matrix.of B) := by
  intro n m occ _ word
  refine lines_finite_of_cover (I := Fin m → Fin ℓ)
    (fun i => (identifyTerminalsLin occ).comp (T.phaseLin word fun j => (i j : ℕ)))
    (fun i => T.classValuesMod ℓ m word fun j => (i j : ℕ)) (fun i => h m word _) _ ?_
  rintro _ ⟨f, ⟨V, E, _, _, G, hG, sort, rfl⟩, rfl⟩
  let i : Fin m → Fin ℓ := fun j => ⟨vertexDegree G (.inl j) % ℓ, Nat.mod_lt _ hℓ.pos⟩
  refine ⟨i, T.sidedClassValue G (Sum.elim word sort), ⟨V, E, inferInstance, inferInstance, G,
    sort, hG, fun j => (Nat.mod_modEq _ ℓ).symm, rfl⟩, T.scale ^ Fintype.card E,
    pow_ne_zero _ T.scale_ne_zero, ?_⟩
  have hval : blockGadgetValue (Matrix.of B) G (Sum.elim word sort) =
      T.scale ^ Fintype.card E • T.phaseLin word (fun j => (i j : ℕ))
        (T.sidedClassValue G (Sum.elim word sort)) := by
    funext x
    simp only [phaseLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, i]
    by_cases hx : ∀ j, SymPlGH.FiniteType.shoreOf (x j) = word j
    · rw [T.blockGadgetValue_eq_sidedClassValue G _ x hx, ite_eq_left_of_eq_true _ _ (eq_true hx)]
      rw [Finset.prod_congr rfl fun j _ =>
        pow_eq_pow_mod (T.colourPhase_pow hℓ (x j)) (vertexDegree G (.inl j))]
      ring
    · rw [blockGadgetValue_eq_zero_of_not_fits G _ x hx, ite_eq_right_of_eq_false _ _ (eq_false hx)]
      ring
  rw [hval]
  exact (identifyTerminalsLin occ).map_smul _ _

/-- **Reduction to legs** (bipartite kind). If for every `w` the values on twin
classes of the plane gadgets with sides with `w` legs lie on finitely many
lines, the block has finite type. -/
theorem finiteTypeBlock_of_legValues (T : TwinnedHadamardBlock B)
    (h : ∀ w, ((fun z => Submodule.span Qbar {z}) '' T.legValues w).Finite) :
    FiniteTypeBlock (Matrix.of B) := by
  obtain ⟨ℓ, hℓ⟩ := T.exists_period
  refine T.finiteTypeBlock_of_classValuesMod hℓ fun n word d => ?_
  obtain ⟨w, -, Φ, hΦ, henc⟩ := T.exists_legs_encoding hℓ n word d
  refine lines_finite_of_injective Φ hΦ _ _ (h w) ?_
  rintro _ ⟨V, E, _, _, G, sort, hG, hdeg, rfl⟩
  obtain ⟨V', E', _, _, G', sort', hG', hdeg', hval⟩ := henc V E G sort hG hdeg
  exact ⟨V', E', inferInstance, inferInstance, G', sort', hG', hdeg', hval.symm⟩

/-- **Lemma 7.10(ii), last assertion** (bipartite kind). Read the values in
`ℂ` by any embedding `ι`. If for every `w` there is a finite set `A` that
contains the closing ratios of every pair of values on twin classes of plane
gadgets with sides with `w` legs, at every closing whose tensor is not zero,
then the block has finite type. -/
theorem finiteTypeBlock_of_closingRatios (T : TwinnedHadamardBlock B) (ι : Qbar →+* ℂ)
    (h : ∀ w, ∃ A : Set ℝ, A.Finite ∧ ∀ F ∈ T.legValues w, ∀ G ∈ T.legValues w,
      SymPlGH.FiniteType.CapFactorsIn A w
        (SymPlGH.FiniteType.pairDisk (fun x => ι (F x)) (fun x => ι (G x)))) :
    FiniteTypeBlock (Matrix.of B) := by
  refine T.finiteTypeBlock_of_legValues fun w => ?_
  obtain ⟨A, hA, caps⟩ := h w
  have hrays := (SymPlGH.FiniteType.finite_rays_of_capFactors
    ((fun F x => ι (F x)) '' T.legValues w) A hA (by
      rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩
      exact caps F hF G hG)).1
  exact (SymPlGH.FiniteType.finite_projectiveRay_map_iff ι _).mp hrays

/-- **Order one, bipartite kind** (Lemma 6.4): a twinned Hadamard block whose
Hadamard factor has order one has finite type. -/
theorem finiteTypeBlock_of_order_eq_one (T : TwinnedHadamardBlock B) (h : T.order = 1) :
    FiniteTypeBlock (Matrix.of B) := by
  obtain ⟨ℓ, hℓ⟩ := T.exists_period
  have : Subsingleton (Fin T.order) := ⟨fun a b => Fin.ext (by have := a.2; have := b.2; omega)⟩
  exact T.finiteTypeBlock_of_classValuesMod hℓ fun n word d => lines_finite_of_subsingleton _

end TwinnedHadamardBlock

/-! ### Lemmas 6.4 and 7.10(ii) -/

open scoped Classical in
/-- **Lemma 6.4 (order one).** If the Hadamard factor has order one, then the
twinned Hadamard matrix has finite type, in either kind; and in the
nonbipartite kind, for every graph `G = (V, E)` (planarity plays no part),
with `a` the unique index,
`Z(G) = (c H(a, a)) ^ |E| ∏_{v ∈ V} μ_a(deg v)`, and the problem is in FP. -/
theorem order_one :
    (∀ (q : ℕ) (M : Fin q → Fin q → Qbar) (T : TwinnedHadamard M), T.order = 1 →
      FiniteType (Matrix.of M) ∧
      ∀ (a : Fin T.order) (W E : Type) [Fintype W] [Fintype E] (G : MultiGraph W E),
        ∑ σ : W → Fin q, ∏ e, M (σ (G.src e)) (σ (G.dst e)) =
          (T.scale * T.core a a) ^ Fintype.card E * ∏ v, T.moment a (vertexDegree G v)) ∧
    (∀ (q : ℕ) (P : Presentation q) (T : TwinnedHadamard P.denotation.table), T.order = 1 →
      HasPolynomialTimeAlgorithm P) ∧
    ∀ (l r : ℕ) (B : Fin l → Fin r → Qbar) (T : TwinnedHadamardBlock B), T.order = 1 →
      FiniteTypeBlock (Matrix.of B) := by
  refine ⟨fun q M T h => ⟨T.finiteType_of_order_eq_one h, fun a W E _ _ G => ?_⟩,
    fun q P T h => TwinnedHadamard.hasPolynomialTimeAlgorithm_of_order_eq_one P T h,
    fun l r B T h => T.finiteTypeBlock_of_order_eq_one h⟩
  have hv := T.gadgetValue_of_order_eq_one h a (TwinnedHadamard.closedGadget G) Fin.elim0
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    TwinnedHadamard.vertexDegree_closedGadget] at hv
  rw [← hv]
  rfl

/-- **Lemma 7.10(ii), last assertion.** Read the values in `ℂ` by any embedding
`ι`. If for every `w` the closing ratios of all pairs of values on twin classes
of the gadgets with `w` legs lie in a finite set, the twinned Hadamard matrix
has finite type; in the bipartite kind, the same holds for the gadgets with
sides, and the block has finite type. -/
theorem finiteType_of_closingRatios :
    (∀ (q : ℕ) (M : Fin q → Fin q → Qbar) (T : TwinnedHadamard M) (ι : Qbar →+* ℂ),
      (∀ w, ∃ A : Set ℝ, A.Finite ∧ ∀ F ∈ T.legValues w, ∀ G ∈ T.legValues w,
        SymPlGH.FiniteType.CapFactorsIn A w
          (SymPlGH.FiniteType.pairDisk (fun x => ι (F x)) (fun x => ι (G x)))) →
      FiniteType (Matrix.of M)) ∧
    ∀ (l r : ℕ) (B : Fin l → Fin r → Qbar) (T : TwinnedHadamardBlock B) (ι : Qbar →+* ℂ),
      (∀ w, ∃ A : Set ℝ, A.Finite ∧ ∀ F ∈ T.legValues w, ∀ G ∈ T.legValues w,
        SymPlGH.FiniteType.CapFactorsIn A w
          (SymPlGH.FiniteType.pairDisk (fun x => ι (F x)) (fun x => ι (G x)))) →
      FiniteTypeBlock (Matrix.of B) :=
  ⟨fun _ _ T ι h => T.finiteType_of_closingRatios ι h,
    fun _ _ _ T ι h => T.finiteTypeBlock_of_closingRatios ι h⟩

end SymPlGH.Paper

module

public import SymPlGH.Paper.Choices.Defs
public import SymPlGH.Structure.Fields
public import SymPlGH.Structure.Lift.SortedLiftProps
public import SymPlGH.Structure.Lift.OrdinaryLift

@[expose] public section

attribute [local simp] Function.swap

/-!
# The library's purification and lifts as choices

Section 47, read against the constructions of Lemma 18.4 and Section 20
in the library.

* The prime purification of Lemma 18.4 (`exists_ordinarySpecialization`,
  `exists_sortedSpecialization`) is a purification in the sense of
  `IsPurification`: its entries are `ζ p^u` while the original entries are
  `ζ g^u` with the free generators `g`, and `g ↦ p` is injective on the free
  part, so a product of integral powers of entries is a root of unity for one
  table exactly when its free exponent vanishes, and then both products are
  the same root of unity.
* The lifts of Section 20 (`SortedLift.Input.lift`, `OrdinaryLift.Input.lift`)
  are `LiftData` and `OrdinaryLiftData`: the colour `x` is repeated
  `(D L_x)^k` times with the denominator clearing `D`, and the endpoint factor
  is the inverse base `1/β_x` with `β_x² = L_x / L_*`, so `t_x² L_x = L_*`.
-/

noncomputable section

namespace SymPlGH.Paper.Choices

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH SymPlGH.Structure SymPlGH.Problem
open SymPlGH.Core SymPlGH.Assembly
open scoped BigOperators

/-! ## Products of entries in coordinates -/

section Coordinates

variable {l r : ℕ}

theorem entryProduct_mul (A B : Fin l → Fin r → ℂ) (v : Fin l → Fin r → ℤ) :
    entryProduct (fun x y => A x y * B x y) v = entryProduct A v * entryProduct B v := by
  unfold entryProduct
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun y _ => mul_zpow _ _ _

theorem entryProduct_units {U : Type} [CommGroup U] (χ : U →* ℂˣ) (u : Fin l → Fin r → U)
    (v : Fin l → Fin r → ℤ) :
    entryProduct (fun x y => ((χ (u x y) : ℂˣ) : ℂ)) v =
      ((χ (∏ x, ∏ y, u x y ^ v x y) : ℂˣ) : ℂ) := by
  unfold entryProduct
  simp only [map_prod, map_zpow, Units.coe_prod, Units.val_zpow_eq_zpow_val]

theorem entryProduct_isOfFinOrder {ζ : Fin l → Fin r → ℂ} (hζ : ∀ x y, IsOfFinOrder (ζ x y))
    (v : Fin l → Fin r → ℤ) : IsOfFinOrder (entryProduct ζ v) := by
  have hne : ∀ x y, ζ x y ≠ 0 := fun x y h0 => by
    obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (hζ x y)
    rw [h0, zero_pow hn.ne'] at hp
    exact zero_ne_one hp
  let ζu : Fin l → Fin r → ℂˣ := fun x y => Units.mk0 (ζ x y) (hne x y)
  have hu : ∀ x y, IsOfFinOrder (ζu x y) := fun x y =>
    (Units.isOfFinOrder_val).mp (hζ x y)
  have e : entryProduct ζ v = ((∏ x, ∏ y, ζu x y ^ v x y : ℂˣ) : ℂ) := by
    unfold entryProduct
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, ζu, Units.val_mk0]
  rw [e]
  refine (Units.isOfFinOrder_val).mpr ?_
  refine Finset.prod_induction _ IsOfFinOrder
    (fun a b ha hb => (Commute.all a b).isOfFinOrder_mul ha hb)
    IsOfFinOrder.one fun x _ => ?_
  exact Finset.prod_induction _ IsOfFinOrder (fun a b ha hb =>
    (Commute.all a b).isOfFinOrder_mul ha hb)
    IsOfFinOrder.one fun y _ => (hu x y).zpow

/-- A root of unity times `χ(w)`, for an injective `χ` on a torsion-free group,
is a root of unity exactly when `w = 1`. -/
theorem isOfFinOrder_mul_units_iff {U : Type} [CommGroup U]
    (free : ∀ u : U, IsOfFinOrder u → u = 1) {χ : U →* ℂˣ} (inj : Function.Injective χ)
    {z : ℂ} (hz : IsOfFinOrder z) (w : U) :
    IsOfFinOrder (z * ((χ w : ℂˣ) : ℂ)) ↔ w = 1 := by
  constructor
  · intro h
    have hz0 : z ≠ 0 := fun h0 => by
      obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp hz
      rw [h0, zero_pow hn.ne'] at hp
      exact zero_ne_one hp
    let zu : ℂˣ := Units.mk0 z hz0
    have hzu : IsOfFinOrder zu := (Units.isOfFinOrder_val).mp hz
    have hprod : IsOfFinOrder (zu * χ w) := (Units.isOfFinOrder_val).mp (by simpa [zu] using h)
    have hχ : IsOfFinOrder (χ w) := by
      have := (Commute.all zu⁻¹ (zu * χ w)).isOfFinOrder_mul hzu.inv hprod
      simpa using this
    exact free w ((inj.isOfFinOrder_iff).mp hχ)
  · rintro rfl
    simpa using hz

/-- Two tables with common torsion parts `ζ` and free parts `π(u)` and `γ(u)`,
for injective `π` and `γ` on a torsion-free group, have the same relations. -/
theorem sameRelations_of_coordinates {U : Type} [CommGroup U]
    (free : ∀ u : U, IsOfFinOrder u → u = 1) {π γ : U →* ℂˣ}
    (hπ : Function.Injective π) (hγ : Function.Injective γ)
    {A B ζ : Fin l → Fin r → ℂ} (hζ : ∀ x y, IsOfFinOrder (ζ x y)) (u : Fin l → Fin r → U)
    (hA : ∀ x y, A x y = ζ x y * ((γ (u x y) : ℂˣ) : ℂ))
    (hB : ∀ x y, B x y = ζ x y * ((π (u x y) : ℂˣ) : ℂ)) : SameRelations A B := by
  intro v
  have eA : entryProduct A v = entryProduct ζ v * ((γ (∏ x, ∏ y, u x y ^ v x y) : ℂˣ) : ℂ) := by
    rw [show A = fun x y => ζ x y * ((γ (u x y) : ℂˣ) : ℂ) from funext fun x => funext (hA x),
      entryProduct_mul, entryProduct_units]
  have eB : entryProduct B v = entryProduct ζ v * ((π (∏ x, ∏ y, u x y ^ v x y) : ℂˣ) : ℂ) := by
    rw [show B = fun x y => ζ x y * ((π (u x y) : ℂˣ) : ℂ) from funext fun x => funext (hB x),
      entryProduct_mul, entryProduct_units]
  have hz := entryProduct_isOfFinOrder hζ v
  rw [eA, eB, isOfFinOrder_mul_units_iff free hγ hz, isOfFinOrder_mul_units_iff free hπ hz]
  refine ⟨Iff.rfl, fun h => ?_⟩
  rw [h, map_one, map_one]

/-- The integral exponent vectors have no torsion. -/
theorem multiplicativeInt_free {J : Type} (u : J → Multiplicative ℤ) (h : IsOfFinOrder u) :
    u = 1 := by
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  funext j
  have hj := congrFun hp j
  simp only [Pi.pow_apply, Pi.one_apply] at hj
  have h0 : Multiplicative.toAdd (u j ^ n) = 0 := by rw [hj]; rfl
  rw [toAdd_pow, nsmul_eq_mul] at h0
  have : Multiplicative.toAdd (u j) = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd (by exact_mod_cast h) hn.ne'
    · exact h
  exact congrArg Multiplicative.ofAdd this

/-- The prime character as a map into `ℂˣ`. -/
abbrev primeUnits (J : Type) [Fintype J] : (J → Multiplicative ℤ) →* ℂˣ :=
  (Units.map (Rat.castHom ℂ : ℚ →* ℂ)).comp (finiteRationalPrimeCharacter J)

theorem primeUnits_apply (J : Type) [Fintype J] (u : J → Multiplicative ℤ) :
    ((primeUnits J u : ℂˣ) : ℂ) = (((finiteRationalPrimeCharacter J u : ℚˣ) : ℚ) : ℂ) := rfl

theorem primeUnits_injective (J : Type) [Fintype J] : Function.Injective (primeUnits J) := by
  intro u u' h
  apply finiteRationalPrimeCharacter_injective J
  apply Units.ext
  have := congrArg (fun z : ℂˣ => (z : ℂ)) h
  simp only [primeUnits_apply] at this
  exact_mod_cast this

end Coordinates

/-! ## The prime purification -/

section Purification

/-- Lemma 18.4: the purified and the original entries of a zero-free edge
have a common root of unity `ζ` and a common exponent vector `u`, the
purified entry being `ζ p^u` and the original one `ζ g^u`, for a map
`u ↦ g^u` that is injective on the free part. -/
theorem exists_purifiedCoordinates_injective {q : ℕ} (P : Presentation q)
    (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure) :
    ∃ (J : Type) (_ : Fintype J) (γ : (J → Multiplicative ℤ) →* ℂˣ), Function.Injective γ ∧
      ∀ i j, P.interaction.table i j ≠ 0 → ∃ ζ : ℂ, IsOfFinOrder ζ ∧
        ∃ u : J → Multiplicative ℤ,
          P.field.complexEmbedding ((primePurifiedExactPresentation P pure).interaction.table i j) =
            ζ * ((primeUnits J u : ℂˣ) : ℂ) ∧
          P.field.complexEmbedding (P.interaction.table i j) = ζ * ((γ u : ℂˣ) : ℂ) := by
  classical
  obtain ⟨ι', J, hι, hJ, prime, hprime, power, split, hcharacter⟩ := hpure
  have hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure :=
    ⟨ι', J, hι, hJ, prime, hprime, power, split, hcharacter⟩
  let : Fintype ι' := hι
  let : Fintype J := hJ
  let (i : ι') : NeZero (prime i ^ power i) := ⟨pow_ne_zero _ (hprime i).ne_zero⟩
  let T := (i : ι') → Multiplicative (ZMod (prime i ^ power i))
  let σ := P.field.complexEmbedding
  let toK : ghBinaryValueGroup P →* P.field.Kˣ := Subgroup.subtype _
  let γ : (J → Multiplicative ℤ) →* ℂˣ :=
    ((Units.map (σ : P.field.K →* ℂ)).comp toK).comp
      (split.symm.toMonoidHom.comp (MonoidHom.inl _ T))
  have hγ : Function.Injective γ := by
    intro u u' h
    have h1 : ((γ u : ℂˣ) : ℂ) = ((γ u' : ℂˣ) : ℂ) := congrArg Units.val h
    have h2 := σ.injective h1
    have h3 : split.symm (u, 1) = split.symm (u', 1) :=
      Subtype.ext (Units.ext h2)
    exact congrArg Prod.fst (split.symm.injective h3)
  refine ⟨J, hJ, γ, hγ, fun i j hne => ?_⟩
  let g := ghBinaryEntryOrOne P (i, j)
  let t : ghBinaryValueGroup P := split.symm (1, (split g).2)
  let exponent := (split g).1
  let phase : P.field.K := t.val.val
  have ht : IsOfFinOrder t :=
    split.symm.toMonoidHom.isOfFinOrder (IsOfFinOrder.prod_mk IsOfFinOrder.one
      (isOfFinOrder_of_finite ((split g).2 : T)))
  have hphase : IsOfFinOrder (σ phase) :=
    (Units.coeHom ℂ).isOfFinOrder ((Units.map (σ : P.field.K →* ℂ)).isOfFinOrder
      ((Subgroup.subtype (ghBinaryValueGroup P)).isOfFinOrder ht))
  have hfactor : (primePurifiedExactInteraction P pure).table i j =
      phase * (((finiteRationalPrimeCharacter J exponent : ℚˣ) : ℚ) : P.field.K) := by
    have hor := primePurifiedExact_table_eq_character_at P pure
      hpure J T split hcharacter i j hne
    have he : ghBinaryEntryAt P i j hne = ghBinaryEntryOrOne P (i, j) := by
      simp [ghBinaryEntryOrOne, hne]
    rw [he] at hor
    change (primePurifiedExactInteraction P pure).table i j = _ at hor
    rw [hor]
    exact congrArg Units.val
      (splitPrimeCharacterExact_factor (purificationPresentation P).K
        (ghBinaryValueGroup P) T J split (Subgroup.subtype (ghBinaryValueGroup P))
        (ghBinaryEntryOrOne P (i, j)))
  let gK : P.field.K := (split.symm (exponent, 1) : ghBinaryValueGroup P).val.val
  have horig : P.interaction.table i j = phase * gK := by
    have hval : (g.val.val : P.field.K) = P.interaction.table i j :=
      ghBinaryEntryOrOne_val_of_ne P (i, j) hne
    have hsplit : g = split.symm (exponent, 1) * t := by
      apply split.injective
      rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      simp [exponent]
    rw [← hval, hsplit]
    simp only [Subgroup.coe_mul, Units.val_mul, phase, t, gK]
    exact mul_comm _ _
  refine ⟨σ phase, hphase, exponent, ?_, ?_⟩
  · change σ ((primePurifiedExactInteraction P pure).table i j) = _
    rw [hfactor, map_mul, map_ratCast]
    rfl
  · rw [horig, map_mul]
    rfl

/-- Lemma 18.4 and Section 47, ordinary mode: the library's prime purification of
a zero-free edge is a purification of its complex table. -/
theorem isPurification_primePurifiedExact {q : ℕ} (P : Presentation q) (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure)
    (zeroFree : ∀ i j, P.interaction.table i j ≠ 0) :
    IsPurification (EdgeProblem.ordinary P).entry
      (EdgeProblem.ordinary (primePurifiedExactPresentation P pure)).entry := by
  obtain ⟨J, hJ, γ, hγ, coords⟩ := exists_purifiedCoordinates_injective P pure hpure
  choose ζ hζ u hB hA using fun i j => coords i j (zeroFree i j)
  refine ⟨fun i j => ?_, fun i j => ⟨ζ i j, _, hζ i j, finiteRationalPrimeCharacter_pos J (u i j),
    hB i j⟩, sameRelations_of_coordinates multiplicativeInt_free (primeUnits_injective J) hγ hζ u
      hA hB⟩
  change P.field.complexEmbedding _ ≠ 0
  rw [hB i j]
  exact mul_ne_zero (fun h0 => by
      obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (hζ i j)
      rw [h0, zero_pow hn.ne'] at hp
      exact zero_ne_one hp) (Units.ne_zero _)

/-- Lemma 18.4 and Section 47, sorted mode: the library's prime purification of
the symmetric block, restricted to the rectangular block, is a purification
of the complex table of a zero-free rectangular edge. -/
theorem isPurification_primePurifiedCross {l r : ℕ} (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (zeroFree : ∀ i j, B i j ≠ 0)
    (pure : (SymPlGH.TwoSorted.unmarkedPresentation F B).symmetricBlockPresentation.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation (SymPlGH.TwoSorted.unmarkedPresentation F
        B).symmetricBlockPresentation)
      (presentationComplexEmbedding
        (purificationPresentation (SymPlGH.TwoSorted.unmarkedPresentation F
          B).symmetricBlockPresentation))
      (fun _ : Unit => 1)
      (binaryFamily (SymPlGH.TwoSorted.unmarkedPresentation F
        B).symmetricBlockPresentation.interaction)
      pure) :
    IsPurification (EdgeProblem.sorted F B).entry
      (EdgeProblem.sorted F (primePurifiedCrossPresentation
        (SymPlGH.TwoSorted.unmarkedPresentation F B) pure).block).entry := by
  let P0 := SymPlGH.TwoSorted.unmarkedPresentation F B
  let A := P0.symmetricBlockPresentation
  have live : ∀ a b, A.interaction.table (Fin.castAdd r a) (Fin.natAdd l b) ≠ 0 := by
    intro a b
    change SymPlGH.TwoSorted.symmetricBlock B (Fin.castAdd r a) (Fin.natAdd l b) ≠ 0
    rw [SymPlGH.TwoSorted.symmetricBlock_left_right]
    exact zeroFree a b
  obtain ⟨J, hJ, γ, hγ, coords⟩ := exists_purifiedCoordinates_injective A pure hpure
  have coords' : ∀ (a : Fin l) (b : Fin r), ∃ ζ : ℂ, IsOfFinOrder ζ ∧ ∃ u : J → Multiplicative ℤ,
      (EdgeProblem.sorted F (primePurifiedCrossPresentation P0 pure).block).entry a b =
        ζ * ((primeUnits J u : ℂˣ) : ℂ) ∧
      (EdgeProblem.sorted F B).entry a b = ζ * ((γ u : ℂˣ) : ℂ) := by
    intro a b
    obtain ⟨ζ, hζ, u, h1, h2⟩ := coords _ _ (live a b)
    refine ⟨ζ, hζ, u, h1, ?_⟩
    refine Eq.trans ?_ h2
    change F.complexEmbedding (B a b) = F.complexEmbedding
      (SymPlGH.TwoSorted.symmetricBlock B (Fin.castAdd r a) (Fin.natAdd l b))
    rw [SymPlGH.TwoSorted.symmetricBlock_left_right]
  choose ζ hζ u hB hA using coords'
  refine ⟨fun i j => ?_, fun i j => ⟨ζ i j, _, hζ i j, finiteRationalPrimeCharacter_pos J (u i j),
    hB i j⟩, sameRelations_of_coordinates multiplicativeInt_free (primeUnits_injective J) hγ hζ u
      hA hB⟩
  rw [hB i j]
  exact mul_ne_zero (fun h0 => by
      obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (hζ i j)
      rw [h0, zero_pow hn.ne'] at hp
      exact zero_ne_one hp) (Units.ne_zero _)

/-- Lemma 18.4 and Section 47, ordinary mode: the specialization of
`exists_ordinarySpecialization`, with transfers both ways, is a purification
of the original table. -/
theorem exists_ordinaryPurification {q : ℕ} (P : Presentation q)
    (zeroFree : ∀ i j, P.interaction.table i j ≠ 0) :
    ∃ P' : Presentation q, (EdgeProblem.ordinary P').ZeroFree ∧
      (EdgeProblem.ordinary P').Specialized ∧ Transfers (.ordinary P) (.ordinary P') ∧
      IsPurification (EdgeProblem.ordinary P).entry (EdgeProblem.ordinary P').entry := by
  obtain ⟨pure, hpure, _, _⟩ := exists_primePurifiedExactPresentation P
  let queries := primePurificationPublicQueries P pure hpure
  have hP := isPurification_primePurifiedExact P pure hpure zeroFree
  exact ⟨primePurifiedExactPresentation P pure, hP.1, hP.2.1,
    Transfers.of_queries (S := .ordinary P) (T := .ordinary (primePurifiedExactPresentation P pure))
      queries.1 queries.2, hP⟩

/-- Lemma 18.4 and Section 47, sorted mode: the specialization of
`exists_sortedSpecialization`, with transfers both ways, is a purification of
the original table. -/
theorem exists_sortedPurification {l r : ℕ} (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (zeroFree : ∀ i j, B i j ≠ 0) :
    ∃ B' : Fin l → Fin r → F.K, (EdgeProblem.sorted F B').ZeroFree ∧
      (EdgeProblem.sorted F B').Specialized ∧ Transfers (.sorted F B) (.sorted F B') ∧
      IsPurification (EdgeProblem.sorted F B).entry (EdgeProblem.sorted F B').entry := by
  let P0 := SymPlGH.TwoSorted.unmarkedPresentation F B
  let A := P0.symmetricBlockPresentation
  obtain ⟨pure, hpure, _, _⟩ := exists_primePurifiedExactPresentation A
  let C := primePurifiedCrossPresentation P0 pure
  have same : C.symmetricBlockPresentation = primePurifiedExactPresentation A pure :=
    primePurifiedCross_symmetricBlock_eq P0 pure hpure
  let queries := primePurificationPublicQueries A pure hpure
  have forward : PublicFiniteQuery A C.symmetricBlockPresentation := by
    rw [same]
    exact queries.1
  have reverse : PublicFiniteQuery C.symmetricBlockPresentation A := by
    rw [same]
    exact queries.2
  have hP := isPurification_primePurifiedCross F B zeroFree pure hpure
  exact ⟨C.block, hP.1, hP.2.1,
    Transfers.of_queries (S := .sorted F B) (T := .sorted F C.block) forward reverse, hP⟩

end Purification

/-! ## The lifts -/

section Lifts

/-- Inverse bases `t_x = 1/β_x` with `β_x² = L_x / L_*` satisfy `t_x² L_x = L_*`. -/
theorem inverseBase_norm {X : Type} {base L : X → ℚ} {Lstar : ℚ} (hb : ∀ x, 0 < base x)
    (hL : 0 < Lstar) (h : ∀ x, base x ^ 2 = L x / Lstar) (x : X) :
    ((base x : ℝ)⁻¹) ^ 2 * (L x : ℝ) = (Lstar : ℝ) := by
  have e : (L x : ℝ) = (base x : ℝ) ^ 2 * Lstar := by
    have := congrArg (fun z : ℚ => (z : ℝ)) (h x)
    push_cast at this
    rw [this]
    field_simp [(show (Lstar : ℝ) ≠ 0 by exact_mod_cast hL.ne')]
  have hb' : (base x : ℝ) ≠ 0 := by exact_mod_cast (hb x).ne'
  rw [e]
  field_simp

/-- The integral level `D L_x` as a real number, raised to the power `k`. -/
theorem natLevel_pow_cast {ν : ℕ} {D : ℕ} {L : ℚ} (h : (ν : ℚ) = D * L) (k : ℕ) :
    ((ν ^ k : ℕ) : ℂ) = (((D : ℝ) * (L : ℝ) : ℝ) : ℂ) ^ k := by
  have h' : (ν : ℂ) = (D : ℂ) * (L : ℂ) := by exact_mod_cast congrArg (fun z : ℚ => (z : ℂ)) h
  push_cast
  rw [h']

open Classical in
theorem card_filter_eq_of_sum {m l : ℕ} (E : Fin m → Fin l) (ν : Fin l → ℕ)
    (h : ∀ Q : Fin l → Prop, (Finset.univ.filter (fun j => Q (E j))).card =
      ∑ x, if Q x then ν x else 0) (x : Fin l) :
    (Finset.univ.filter fun j => E j = x).card = ν x := by
  have h1 := h (fun y => y = x)
  calc (Finset.univ.filter fun j => E j = x).card = ∑ y, (if y = x then ν y else 0) := by
        convert h1
    _ = ν x := by simp

namespace SortedLift

open SymPlGH.Structure.SortedLift

variable {l r : ℕ} (I : SortedLift.Input l r)

theorem rows_base_sq (x : Fin l) :
    I.rows.base x ^ 2 = I.rows.L x / I.rows.L I.rows.ostar := by
  unfold Shore.base
  rw [I.rows.β_sq, I.rows.atLevel_L, I.rows.o_atLevel]

theorem cols_base_sq (y : Fin r) :
    I.cols.base y ^ 2 = I.cols.L y / I.cols.L I.cols.ostar := by
  unfold Shore.base
  rw [I.cols.β_sq, I.cols.atLevel_L, I.cols.o_atLevel]

/-- Section 20 in sorted mode as a choice of Section 47: the library's lift at
an admissible power `k` repeats the row colour `x` exactly `(D L_x)^k` times
and the column colour `y` exactly `(D' R_y)^k` times, and divides by the
inverse bases, with `t_x² L_x` and `t'_y² R_y` constant. -/
def liftData (k : ℕ) (hk : LiftPower (EdgeProblem.sorted I.F I.B).entry k) :
    LiftData (EdgeProblem.sorted I.F I.B).entry where
  m := Fintype.card (I.rows.Copies k)
  n := Fintype.card (I.cols.Copies k)
  E := I.rows.E k (I.copiesL k)
  E' := I.cols.E k (I.copiesR k)
  onto := I.rows.E_surjective k (I.copiesL k)
  onto' := I.cols.E_surjective k (I.copiesR k)
  k := k
  power := hk
  c := I.rows.den
  c' := I.cols.den
  c_pos := by exact_mod_cast I.rows.den_pos
  c'_pos := by exact_mod_cast I.cols.den_pos
  mult := fun (x : Fin l) => by
    refine (congrArg (fun n : ℕ => (n : ℂ)) (card_filter_eq_of_sum _
      (fun x => I.rows.νAt k (I.rows.levIdx x)) (I.rows.card_copies k (I.copiesL k)) x)).trans ?_
    have e : rowLevel (EdgeProblem.sorted I.F I.B).entry x = (I.rows.L x : ℝ) :=
      I.rows.rowLevel_eq x
    rw [e]
    unfold Shore.νAt
    exact natLevel_pow_cast (by rw [I.rows.natLevel_cast, I.rows.value_levIdx]) k
  mult' := fun (y : Fin r) => by
    refine (congrArg (fun n : ℕ => (n : ℂ)) (card_filter_eq_of_sum _
      (fun y => I.cols.νAt k (I.cols.levIdx y)) (I.cols.card_copies k (I.copiesR k)) y)).trans ?_
    have e : rowLevel (transposeTable (EdgeProblem.sorted I.F I.B).entry) y = (I.cols.L y : ℝ) :=
      I.cols.rowLevel_eq y
    rw [e]
    unfold Shore.νAt
    exact natLevel_pow_cast (by rw [I.cols.natLevel_cast, I.cols.value_levIdx]) k
  t x := ((I.rows.base x : ℚ) : ℝ)⁻¹
  t' y := ((I.cols.base y : ℚ) : ℝ)⁻¹
  t_pos x := inv_pos.mpr (by exact_mod_cast I.rows.base_pos x)
  t'_pos y := inv_pos.mpr (by exact_mod_cast I.cols.base_pos y)
  t_norm := fun (x x' : Fin l) => by
    have e : ∀ z : Fin l, rowLevel (EdgeProblem.sorted I.F I.B).entry z = (I.rows.L z : ℝ) :=
      I.rows.rowLevel_eq
    rw [e, e, inverseBase_norm I.rows.base_pos (I.rows.L_pos _) (rows_base_sq I),
      inverseBase_norm I.rows.base_pos (I.rows.L_pos _) (rows_base_sq I)]
  t'_norm := fun (y y' : Fin r) => by
    have e : ∀ z : Fin r, rowLevel (transposeTable (EdgeProblem.sorted I.F I.B).entry) z =
        (I.cols.L z : ℝ) := I.cols.rowLevel_eq
    rw [e, e, inverseBase_norm I.cols.base_pos (I.cols.L_pos _) (cols_base_sq I),
      inverseBase_norm I.cols.base_pos (I.cols.L_pos _) (cols_base_sq I)]

/-- The table of `liftData` is the complex table of the library's lift. -/
theorem liftData_table (k : ℕ) (hk : LiftPower (EdgeProblem.sorted I.F I.B).entry k) :
    (liftData I k hk).table = (I.lift k).entry := by
  funext i j
  refine Eq.trans ?_ (I.lift_block k i j).symm
  simp only [LiftData.table, liftData, copyTable, Shore.w]
  push_cast
  rfl

end SortedLift

namespace OrdinaryLift

open SymPlGH.Structure.OrdinaryLift

variable {q : ℕ} (I : OrdinaryLift.Input q)

theorem base_sq (x : Fin q) : I.base x ^ 2 = I.L x / I.L I.ostar := by
  unfold Input.base
  have ho : I.o (I.atLevel x) = I.o I.ostar := I.o_eq_of_class (I.atLevel_class x)
  rw [div_pow, I.β_sq, I.β_sq, I.atLevel_L, ho]
  have h1 : I.L (I.o I.ostar) ≠ 0 := (I.L_pos _).ne'
  have h2 : I.L I.ostar ≠ 0 := (I.L_pos _).ne'
  field_simp

/-- Section 20 in ordinary mode as a choice of Section 47: the library's lift
repeats the colour `x` exactly `(D L_x)^k` times and divides by the inverse
base at both ends, with `t_x² L_x` constant. -/
def liftData : OrdinaryLiftData (EdgeProblem.ordinary I.P).entry where
  m := I.N
  E := I.E
  onto := I.E_surjective
  k := I.k
  power := I.power
  c := I.den
  c_pos := by exact_mod_cast I.den_pos
  mult := fun (x : Fin q) => by
    refine (congrArg (fun n : ℕ => (n : ℂ)) (card_filter_eq_of_sum _
      (fun x => I.ν (I.levIdx x)) I.card_copies x)).trans ?_
    show _ = (((I.den : ℝ) * rowLevel I.A x : ℝ) : ℂ) ^ I.k
    rw [I.rowLevel_eq]
    unfold Input.ν
    exact natLevel_pow_cast (by rw [I.natLevel_cast, I.value_levIdx]) I.k
  t x := ((I.base x : ℚ) : ℝ)⁻¹
  t_pos x := inv_pos.mpr (by exact_mod_cast I.base_pos x)
  t_norm := fun (x x' : Fin q) => by
    show (((I.base x : ℚ) : ℝ)⁻¹) ^ 2 * rowLevel I.A x =
      (((I.base x' : ℚ) : ℝ)⁻¹) ^ 2 * rowLevel I.A x'
    rw [I.rowLevel_eq, I.rowLevel_eq, inverseBase_norm I.base_pos (I.L_pos _) (base_sq I),
      inverseBase_norm I.base_pos (I.L_pos _) (base_sq I)]

/-- The table of `liftData` is the complex table of the library's lift. -/
theorem liftData_table : (liftData I).table = (EdgeProblem.ordinary I.lift).entry := by
  rw [I.lift_entry]
  funext i j
  simp only [OrdinaryLiftData.table, liftData, copyTable, Input.w]
  push_cast
  rfl

end OrdinaryLift

end Lifts


end SymPlGH.Paper.Choices

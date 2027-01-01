module

public import SymPlGH.Paper.Standalone.MatchgateBoolean
public import SymPlGH.Problem.Binary.BinaryMixedHolantResponseSize
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate
public import SymPlGH.Even.Direct.CodeCoordinates

/-!
# Planar #CSP on a cube with tied matchgate Walsh forms is in FP

Theorem 27.1 and Lemma 27.15, the converse: if every left signature of a palette on
the cube `F_2^e` has tied matchgate Walsh form (read through the complex embedding
of the exact field) and every right signature is an equality, then the planar Holant problem is
in FP (`hasPolynomialTimeAlgorithm_of_tiedMatchgateWalshForm`).

Invert the Walsh transform coordinate by coordinate (`table_eq_prod_hadamardTable`). All
variable sums then factor over the bits (`holant_map_eq_scalar_mul_prod_bits`), with the known
scalars multiplied once per occurrence. Each Boolean palette is the Walsh transform of
matchgates, so its plane evaluations are in FP (`bitPalette_hasPolynomialTimeAlgorithm`); there
are finitely many bits. The scalars `c` and the one-bit signatures `ψ_g` of Cycles (1) are only
determined up to rescaling, and are first normalized to algebraic numbers
(`exists_algebraic_walshForm`): `c` and the ratios of `ψ_g` are ratios of Walsh coefficients. A
tie class of size `m` makes `ψ_g` an `m`-th root of Walsh data, so the Boolean palettes are read
over an exact overfield, and the answer is returned by a rational-linear left inverse of the
field embedding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Standalone

open PlanarHom.Boolean (Cube)
open SymPlGH.Statement SymPlGH.Bridge
open PlanarCounting.Statement (ExactFieldPresentation)

section Algebraic

variable {d e : ℕ} {G : Type}

/-- The characters whose `i`-th bits mark the sets `T i`. -/
def charsOfSets {n : ℕ} (T : Fin e → Finset (Fin n)) : Fin n → Cube e :=
  fun j i => decide (j ∈ T i)

theorem bitLegs_charsOfSets {n : ℕ} (T : Fin e → Finset (Fin n)) (i : Fin e) :
    bitLegs (charsOfSets T) i = T i := by
  ext j
  simp [bitLegs, charsOfSets]

theorem isAlgebraic_character {n : ℕ} (a x : Fin n → Bool) :
    IsAlgebraic ℚ (character (K := ℂ) a x) := by
  unfold character
  refine Finset.prod_induction _ (fun z => IsAlgebraic ℚ z) (fun _ _ => IsAlgebraic.mul)
    isAlgebraic_one fun i _ => ?_
  unfold boolSign
  split_ifs
  · exact isAlgebraic_one.neg
  · exact isAlgebraic_one

theorem isAlgebraic_walsh (cube : Fin d ≃ Cube e) (s : SymPlGH.Statement.Signature ℂ d)
    (h : ∀ x, IsAlgebraic ℚ (s.table x)) (a : Fin s.arity → Cube e) :
    IsAlgebraic ℚ (walsh cube s a) := by
  unfold walsh
  refine Finset.sum_induction _ (fun z => IsAlgebraic ℚ z) (fun _ _ => IsAlgebraic.add)
    isAlgebraic_zero fun x _ => (h x).mul ?_
  exact Finset.prod_induction _ (fun z => IsAlgebraic ℚ z) (fun _ _ => IsAlgebraic.mul)
    isAlgebraic_one fun j _ => isAlgebraic_character _ _

/-- **Algebraic normalization of Cycles (1)**: a signature with algebraic entries of tied
matchgate Walsh form has such a form with algebraic `c` and `ψ_g`. Normalize every `ψ_g` at
one set where it does not vanish; `c` and the normalized values are ratios of Walsh
coefficients. -/
theorem exists_algebraic_walshForm (group : Fin e → G) (cube : Fin d ≃ Cube e)
    (s : SymPlGH.Statement.Signature ℂ d) (halg : ∀ x, IsAlgebraic ℚ (s.table x))
    (h : HasTiedMatchgateWalshForm group cube s) :
    ∃ (c : ℂ) (ψ : G → Finset (Fin s.arity) → ℂ), IsAlgebraic ℚ c ∧
      (∀ g S, IsAlgebraic ℚ (ψ g S)) ∧ (∀ g, CaiFuMatchgateIdentities (ψ g)) ∧
      ∀ a : Fin s.arity → Cube e, walsh cube s a = c * ∏ i, ψ (group i) (bitLegs a i) := by
  classical
  obtain ⟨c, ψ, hψ, hform⟩ := h
  by_cases hz : ∀ a, walsh cube s a = 0
  · refine ⟨0, fun _ _ => 0, isAlgebraic_zero, fun _ _ => isAlgebraic_zero, fun g => ?_,
      fun a => by rw [hz a, zero_mul]⟩
    intro a b
    simp
  push Not at hz
  obtain ⟨a0, ha0⟩ := hz
  rw [hform a0] at ha0
  have hc : c ≠ 0 := left_ne_zero_of_mul ha0
  have hψ0 : ∀ i, ψ (group i) (bitLegs a0 i) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha0) i (Finset.mem_univ i)
  let T : G → Finset (Fin s.arity) := fun g =>
    if hg : ∃ i, group i = g then bitLegs a0 hg.choose else ∅
  have hT : ∀ i, ψ (group i) (T (group i)) ≠ 0 := by
    intro i
    have hg : ∃ i', group i' = group i := ⟨i, rfl⟩
    have h0 := hψ0 hg.choose
    rw [hg.choose_spec] at h0
    simp only [T, dite_true_of hg]
    exact h0
  let ψ' : G → Finset (Fin s.arity) → ℂ := fun g S =>
    if ∃ i, group i = g then ψ g S / ψ g (T g) else 0
  let c' : ℂ := c * ∏ i, ψ (group i) (T (group i))
  have hψ'i : ∀ i S, ψ' (group i) S = ψ (group i) S / ψ (group i) (T (group i)) :=
    fun i S => ite_true_of ⟨i, rfl⟩ _ _
  have hψ'one : ∀ i, ψ' (group i) (T (group i)) = 1 := fun i => by
    rw [hψ'i, div_self (hT i)]
  have hprodT : ∏ i, ψ (group i) (T (group i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hT i
  have hc' : c' ≠ 0 := mul_ne_zero hc hprodT
  have hform' : ∀ a : Fin s.arity → Cube e,
      walsh cube s a = c' * ∏ i, ψ' (group i) (bitLegs a i) := by
    intro a
    rw [hform a]
    simp only [hψ'i, Finset.prod_div_distrib, c']
    field_simp
  have hwT : walsh cube s (charsOfSets fun i => T (group i)) = c' := by
    rw [hform']
    simp only [bitLegs_charsOfSets, hψ'one, Finset.prod_const_one, mul_one]
  have hc'alg : IsAlgebraic ℚ c' := hwT ▸ isAlgebraic_walsh cube s halg _
  refine ⟨c', ψ', hc'alg, fun g S => ?_, fun g => ?_, hform'⟩
  · by_cases hg : ∃ i, group i = g
    · obtain ⟨i0, rfl⟩ := hg
      let Tu := Function.update (fun i => T (group i)) i0 S
      have hwS : walsh cube s (charsOfSets Tu) = c' * ψ' (group i0) S := by
        rw [hform']
        congr 1
        simp only [bitLegs_charsOfSets]
        rw [Finset.prod_eq_single i0]
        · simp [Tu]
        · intro i _ hi
          simp only [Tu, Function.update_of_ne hi]
          exact hψ'one i
        · intro h
          exact absurd (Finset.mem_univ i0) h
      have heq : ψ' (group i0) S = walsh cube s (charsOfSets Tu) * c'⁻¹ := by
        rw [hwS]
        field_simp
      rw [heq]
      exact (isAlgebraic_walsh cube s halg _).mul hc'alg.inv
    · simp only [ψ', ite_false_of hg]
      exact isAlgebraic_zero
  · by_cases hg : ∃ i, group i = g
    · have hfun : ψ' g = fun S => (ψ g (T g))⁻¹ * ψ g S := by
        funext S
        simp only [ψ', ite_true_of hg]
        ring
      rw [hfun]
      exact caiFuMatchgateIdentities_const_mul (hψ g) _
    · have hfun : ψ' g = fun _ => 0 := by
        funext S
        simp only [ψ', ite_false_of hg]
      rw [hfun]
      intro a b
      simp

end Algebraic

section Maps

theorem map_boolSign {K L : Type} [Ring K] [Ring L] (f : K →+* L) (b : Bool) :
    f (boolSign b) = boolSign b := by
  cases b <;> simp [boolSign]

theorem map_character {K L : Type} [CommRing K] [CommRing L] (f : K →+* L) {n : ℕ}
    (a x : Fin n → Bool) : f (character a x) = character a x := by
  unfold character
  rw [map_prod]
  simp only [map_boolSign]

theorem map_hadamardTable {K L : Type} [CommRing K] [CommRing L] (f : K →+* L) {n : ℕ}
    (ψ : Finset (Fin n) → K) (v : Fin n → Bool) :
    f (hadamardTable ψ v) = hadamardTable (fun S => f (ψ S)) v := by
  unfold hadamardTable
  rw [map_sum]
  simp only [map_mul, map_character]

/-- The matchgate identities read through an injective ring map. -/
theorem caiFuMatchgateIdentities_of_map {K L : Type} [Field K] [Field L] (f : K →+* L) {n : ℕ}
    (φ : Finset (Fin n) → K) (h : CaiFuMatchgateIdentities (fun S => f (φ S))) :
    CaiFuMatchgateIdentities φ := by
  intro a b
  apply f.injective
  rw [map_zero, ← h a b, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [map_mul, map_pow, map_neg, map_one]

end Maps

section Presentations

variable {d : ℕ}

/-- The complex embedding of the exact field of a presentation. -/
def presentationComplexEmbedding (P : Presentation d) : P.K →+* ℂ :=
  qbarComplexEmbedding.comp P.intoQbar

/-- The exact field of a presentation. -/
def presentationField (P : Presentation d) : ExactFieldPresentation where
  K := P.K
  dimension := P.dimension
  coordinates := P.coordinates
  intoQbar := P.intoQbar

/-- A palette over an exact field, with the field's coordinates. -/
def fieldPresentation (F : ExactFieldPresentation) {d' : ℕ} (pal : Palette F.K d') :
    Presentation d' where
  K := F.K
  dimension := F.dimension
  coordinates := F.coordinates
  intoQbar := F.intoQbar
  palette := pal

open PlanarHom.Complexity in
/-- The plane Holant problem of a palette over an exact field, on the inputs of `P` that are
well formed for it, is in FP with output in the field's PlanarHom coordinates. -/
theorem fp_fieldPresentation_holant (P : Presentation d) (F : ExactFieldPresentation) {d' : ℕ}
    (pal : Palette F.K d') (hview : ∀ x : PlaneInput P, x.val.WellFormed pal)
    (h : HasPolynomialTimeAlgorithm (fieldPresentation F pal)) :
    FP (BitEncoding.ofLocal (planeInputBitEncoding P)) (numberFieldEncoding F.planarHomBasis)
      (fun x : PlaneInput P => holant pal x.val) := by
  let Q := fieldPresentation F pal
  have h1 : FP (BitEncoding.ofLocal (planeInputBitEncoding Q))
      (BitEncoding.ofLocal (valueBitEncoding Q))
        (fun q : PlaneInput Q => holant Q.palette q.val) := by
    rcases (hasPolynomialTimeAlgorithm_iff_inFP Q).mp h with ⟨m⟩
    exact ⟨m⟩
  have read : FP (BitEncoding.ofLocal (valueBitEncoding Q))
      (numberFieldEncoding F.planarHomBasis) (id : F.K → F.K) := by
    rcases SymPlGH.GHStatement.binaryMixedHolant_valueToFieldPolytime F with ⟨m⟩
    exact ⟨m⟩
  have h2 := FP.transportInput (ea := BitEncoding.ofLocal (planeInputBitEncoding P))
    (fun x : PlaneInput P => (⟨x.val, hview x, x.property.2⟩ : PlaneInput Q)) (fun _ => rfl)
    (h1.comp read)
  exact h2.congr fun _ => rfl

end Presentations

section Main

variable {d e : ℕ} {G : Type}

open PlanarHom.Complexity in
/-- **Planar #CSP on a cube with tied matchgate Walsh forms is in FP** (Theorem 27.1, the
converse). Let the colours of a presentation be the points of the cube `F_2^e`, labelled by
`cube`, and let the bits be grouped into tie classes by `group`. If every left signature has,
read through the complex embedding of the exact field, a Walsh transform
`f̂ = c ⊗_g ψ_g^{⊗ m_g}` with every `ψ_g` a Boolean matchgate signature in the given order of
the legs, and every right signature is an equality, then the planar Holant problem is solvable
in polynomial time. -/
theorem hasPolynomialTimeAlgorithm_of_tiedMatchgateWalshForm (P : Presentation d)
    (cube : Fin d ≃ Cube e) (group : Fin e → G)
    (left : ∀ σ ∈ P.palette.left,
      HasTiedMatchgateWalshForm group cube (σ.map (presentationComplexEmbedding P)))
    (right : ∀ σ ∈ P.palette.right, IsEqualitySignature σ) :
    HasPolynomialTimeAlgorithm P := by
  classical
  let F₀ := presentationField P
  let ι₀ : P.K →+* ℂ := presentationComplexEmbedding P
  let L := P.palette.left
  have alg₀ : ∀ z : P.K, IsAlgebraic ℚ (ι₀ z) := fun z => F₀.isAlgebraic_complexEmbedding z
  have hnorm : ∀ σ ∈ L, ∃ (c : ℂ) (ψ : G → Finset (Fin σ.arity) → ℂ), IsAlgebraic ℚ c ∧
      (∀ g S, IsAlgebraic ℚ (ψ g S)) ∧ (∀ g, CaiFuMatchgateIdentities (ψ g)) ∧
      ∀ a : Fin σ.arity → Cube e,
        walsh cube (σ.map ι₀) a = c * ∏ i, ψ (group i) (bitLegs a i) :=
    fun σ hσ => exists_algebraic_walshForm group cube (σ.map ι₀) (fun x => alg₀ _) (left σ hσ)
  choose! c ψ hcalg hψalg hψmg hform using hnorm
  let E := Σ τ : {τ // τ ∈ L}, Option (Fin e × Finset (Fin τ.1.arity))
  let v : E → ℂ := fun x => match x with
    | ⟨τ, none⟩ => c τ.1 / 2 ^ (e * τ.1.arity)
    | ⟨τ, some (i, S)⟩ => ψ τ.1 (group i) S
  have alg : ∀ x, IsAlgebraic ℚ (v x) := by
    rintro ⟨τ, _ | ⟨i, S⟩⟩
    · show IsAlgebraic ℚ (c τ.1 / 2 ^ (e * τ.1.arity))
      rw [div_eq_mul_inv]
      refine (hcalg τ.1 τ.2).mul (IsAlgebraic.inv ?_)
      have h2 := isAlgebraic_natCast (R := ℚ) (A := ℂ) (2 ^ (e * τ.1.arity))
      simpa using h2
    · exact hψalg τ.1 τ.2 _ _
  obtain ⟨F₁, old, w, hold, hw⟩ := SymPlGH.Record.Direct.exists_overfieldValues F₀ v alg
  let ι₁ : F₁.K →+* ℂ := F₁.complexEmbedding
  let c₁ : SymPlGH.Statement.Signature P.K d → F₁.K := fun σ =>
    if h : σ ∈ L then w ⟨⟨σ, h⟩, none⟩ else 0
  let ψ₁ : (σ : SymPlGH.Statement.Signature P.K d) → Fin e → Finset (Fin σ.arity) → F₁.K :=
    fun σ i S => if h : σ ∈ L then w ⟨⟨σ, h⟩, some (i, S)⟩ else 0
  have hc₁ : ∀ σ ∈ L, ι₁ (c₁ σ) = c σ / 2 ^ (e * σ.arity) := fun σ h => by
    simp only [c₁, dite_true_of h]
    exact hw _
  have hψ₁ : ∀ σ ∈ L, ∀ i S, ι₁ (ψ₁ σ i S) = ψ σ (group i) S := fun σ h i S => by
    simp only [ψ₁, dite_true_of h]
    exact hw _
  have hmg₁ : ∀ σ ∈ L, ∀ i, CaiFuMatchgateIdentities (ψ₁ σ i) := fun σ h i => by
    apply caiFuMatchgateIdentities_of_map ι₁
    have hfun : (fun S => ι₁ (ψ₁ σ i S)) = ψ σ (group i) := funext (hψ₁ σ h i)
    rw [hfun]
    exact hψmg σ h (group i)
  let oldR : P.K →+* F₁.K := old.toRingHom
  have hleft : ∀ σ ∈ P.palette.left, ∀ x : Fin σ.arity → Fin d,
      oldR (σ.table x) = c₁ σ * ∏ i, hadamardTable (ψ₁ σ i) (fun j => cube (x j) i) := by
    intro σ hσ x
    apply F₁.complexEmbedding_injective
    have h0 : F₁.complexEmbedding (oldR (σ.table x)) = ι₀ (σ.table x) := hold _
    rw [h0, map_mul, map_prod]
    simp only [map_hadamardTable]
    change ι₀ (σ.table x) = ι₁ (c₁ σ) * ∏ i, hadamardTable (fun S => ι₁ (ψ₁ σ i S)) _
    rw [hc₁ σ hσ]
    simp only [hψ₁ σ hσ]
    have hinv := table_eq_prod_hadamardTable group cube (σ.map ι₀) (c σ) (ψ σ) (hform σ hσ) x
    change (2 : ℂ) ^ (e * σ.arity) * ι₀ (σ.table x) = _ at hinv
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ two_ne_zero), mul_comm]
    exact hinv
  let QS := fieldPresentation F₁ (scalarPalette P.palette c₁)
  let QB : Fin e → Presentation 2 := fun i =>
    fieldPresentation F₁ (bitPalette P.palette (fun σ => hadamardTable (ψ₁ σ i)))
  have hS : HasPolynomialTimeAlgorithm QS :=
    scalarPalette_hasPolynomialTimeAlgorithm QS P.palette c₁ rfl
  have hB : ∀ i, HasPolynomialTimeAlgorithm (QB i) := fun i =>
    bitPalette_hasPolynomialTimeAlgorithm (QB i) P.palette (fun σ => ψ₁ σ i)
      (fun σ h => hmg₁ σ h i) rfl
  have fS := fp_fieldPresentation_holant P F₁ (scalarPalette P.palette c₁)
    (fun x => wellFormed_map_mk x.property.1 _ _) hS
  have fB : ∀ i, FP (BitEncoding.ofLocal (planeInputBitEncoding P))
      (numberFieldEncoding F₁.planarHomBasis)
      (fun x : PlaneInput P => holant (bitPalette P.palette
        (fun σ => hadamardTable (ψ₁ σ i))) x.val) :=
    fun i => fp_fieldPresentation_holant P F₁ _ (fun x => wellFormed_map_mk x.property.1 _ _) (hB i)
  let f : PlaneInput P → Option (Fin e) → F₁.K := fun x o => match o with
    | none => holant (scalarPalette P.palette c₁) x.val
    | some i => holant (bitPalette P.palette (fun σ => hadamardTable (ψ₁ σ i))) x.val
  have fprod := PlanarHom.BooleanTensorFPClosure.fp_product F₁.planarHomBasis
    (BitEncoding.ofLocal (planeInputBitEncoding P)) Finset.univ f (by
      rintro (_ | i) _
      · exact fS
      · exact fB i)
  have fold : FP (BitEncoding.ofLocal (planeInputBitEncoding P))
      (numberFieldEncoding F₁.planarHomBasis)
      (fun x : PlaneInput P => oldR (holant P.palette x.val)) := by
    refine fprod.congr fun x => ?_
    rw [holant_map_eq_scalar_mul_prod_bits oldR P.palette cube c₁
      (fun i σ => hadamardTable (ψ₁ σ i)) hleft right x.val x.property.1]
    rw [Fintype.prod_option]
  obtain ⟨g, hg⟩ := (old.toLinearMap).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr oldR.injective)
  have recode := PlanarHomFieldAnswerRecode.source_to_presentation_bits F₁.planarHomBasis P g
  have toValue : FP (BitEncoding.ofLocal P.bitEncoding)
      (BitEncoding.ofLocal (valueBitEncoding P)) (id : P.K → P.K) := by
    rcases coordinates_to_bitized_value_polytime P with ⟨m⟩
    exact ⟨m⟩
  have total := ((fold.comp recode).comp toValue).congr (g := fun x : PlaneInput P =>
    holant P.palette x.val) fun x => by
      change g (old (holant P.palette x.val)) = _
      exact LinearMap.congr_fun hg _
  apply (hasPolynomialTimeAlgorithm_iff_inFP P).mpr
  rcases total with ⟨m⟩
  exact ⟨m⟩

end Main

end SymPlGH.Paper.Standalone

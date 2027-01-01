module

public import SymPlGH.Hardness.Ordinary.RecordClosed

/-!
# The residual inputs of the record bank (Section 38)

See Section 38. From a tagged
coupon of compiler data (its encoding `enc`, injective on live tags, and its
slice at the outer labels of the tags), the band as an approximable tensor in
its plane order, the absence of pumps and the torsion of the unaries of `Σ`,
and the members of `Σ` for the outer projection, the outer crossing and the
mixed crossing, the three residual inputs of the record bank hold
(`recordInputs_of`): the rays of the records (`record_rays`), the units among
their closed sums (`record_closed`) and the torsion of the tag tables
(`chainTorsion_traceTable`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open CompilerFactorization Residual Moments Chart
open scoped BigOperators ComplexConjugate Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  {C : SeparatedChart P L X} {M : Matrix (Fin L.order) (Fin L.order) P.field.K} {r : ℝ}

/-- **The residual inputs of the record bank.** -/
theorem recordInputs_of (D : CompilerData C M r) {t₀ : ℕ} (enc : D.F.Tag → Fin t₀ → Fin C.h)
    {coupon : (Fin (2 + t₀) → Fin L.order) → ℂ} (approx : coupon ∈ ApproxEven P L (2 + t₀))
    (slice : ∀ u v (z : Fin t₀ → Fin L.order), coupon (Fin.append ![u, v] z) =
      ∑ t ∈ Finset.univ.filter (fun t => enc t = fun j => (C.label (z j)).1),
        D.F.φ (couponTagMatrix D t u v))
    (enc_inj : ∀ t t', D.F.G t ≠ 0 → D.F.G t' ≠ 0 → enc t = enc t' → t = t')
    (noPump : ResidualNoPump C D.F.φ) (torsion : ResidualTorsion C D.F.φ)
    {B : (Fin 4 → Fin L.order) → ℂ} (hBa : B ∈ ApproxEven P L 4)
    (hB : ∀ u w z v, B ![u, w, z, v] = bandKernel4 C u w z v)
    {nκ : ℕ} (hnκ : nκ ≠ 0) {χ : List (Fin C.h × Fin C.s) → ℂ} (hχ : χ ∈ (residualCalculus C D.F.φ).mem 4)
    (cross : ∀ a b c d : Fin C.h × Fin C.s, χ [a, b, c, d] = (nκ : ℂ) * if a = c ∧ b.1 = d.1 then 1 else 0)
    {nP : ℕ} (hnP : nP ≠ 0) {proj : List (Fin C.h × Fin C.s) → ℂ}
    (hproj : proj ∈ (residualCalculus C D.F.φ).mem 2)
    (eproj : ∀ a b : Fin C.h × Fin C.s, proj [a, b] = (nP : ℂ) * if a.1 = b.1 then 1 else 0)
    {nO : ℕ} (hnO : nO ≠ 0) {cr : List (Fin C.h × Fin C.s) → ℂ} (hcr : cr ∈ (residualCalculus C D.F.φ).mem 4)
    (ecr : ∀ a b c d : Fin C.h × Fin C.s, cr [a, b, c, d] = (nO : ℂ) * if a.1 = c.1 ∧ b.1 = d.1 then 1 else 0) :
    Nonempty (RecordInputs D) := by
  have conjι : ∀ z : D.F.K', ∃ z', D.F.φ z' = conj (D.F.φ z) := fun z => ⟨D.σ z, D.σ_conj z⟩
  have hcla := couponList_mem approx
  have hcl : ∀ w u (z : List (Fin L.order)), z.length = t₀ →
      couponList coupon (w :: u :: z) = ∑ t, tagMatchInd D enc t z * D.F.φ (couponTagMatrix D t w u) :=
    fun w u z hz => couponList_cons D enc slice w u z hz
  have hKg := compressF_kBlock_mem D enc hBa hB hcla hcl
  have hKv : ∀ l, l.length = 2 * t₀ + 4 →
      compressF C (kBlockT (t₀ := t₀) B (couponList coupon)) l = (kCount C t₀ : ℂ) * kF D enc l :=
    fun l hl => compressF_kBlock D enc hB hcl l hl
  have hκ : (nκ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnκ
  have hκP : (nP : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnP
  have hκO : (nO : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnO
  obtain ⟨T0, hT0⟩ := record_closed D enc enc_inj conjι noPump torsion hKg hKv hnκ hχ cross hnP hproj eproj
    hnO hcr ecr
  exact ⟨{
    T0 := T0
    rays := fun k => record_rays D enc enc_inj conjι noPump torsion hKg hKv hκ hχ cross hκP hproj eproj
      hκO hcr ecr k
    closed := hT0
    tableTorsion := chainTorsion_traceTable D enc approx slice enc_inj hκP hproj eproj hκO hcr ecr
      noPump torsion }⟩

/-- A tagged coupon of compiler data: an encoding of the tags by outer labels,
injective on live tags, and an approximable coupon with `t₀` tag marks whose
slice at the outer labels of the tags is the sum of the tag matrices with that
encoding. -/
def HasTaggedCoupon (D : CompilerData C M r) : Prop :=
  ∃ (t₀ : ℕ) (enc : D.F.Tag → Fin t₀ → Fin C.h) (coupon : (Fin (2 + t₀) → Fin L.order) → ℂ),
    coupon ∈ ApproxEven P L (2 + t₀) ∧
    (∀ u v (z : Fin t₀ → Fin L.order), coupon (Fin.append ![u, v] z) =
      ∑ t ∈ Finset.univ.filter (fun t => enc t = fun j => (C.label (z j)).1),
        D.F.φ (couponTagMatrix D t u v)) ∧
    ∀ t t', D.F.G t ≠ 0 → D.F.G t' ≠ 0 → enc t = enc t' → t = t'

/-- The members of `Σ` for the mixed crossing, the outer projection and the
outer crossing, with natural constants. -/
def HasResidualCrossings (C : SeparatedChart P L X) {K : Type} [Field K] (ι : K →+* ℂ) : Prop :=
  (∃ nκ : ℕ, nκ ≠ 0 ∧ ∃ χ ∈ (residualCalculus C ι).mem 4, ∀ a b c d : Fin C.h × Fin C.s,
      χ [a, b, c, d] = (nκ : ℂ) * if a = c ∧ b.1 = d.1 then 1 else 0) ∧
    (∃ nP : ℕ, nP ≠ 0 ∧ ∃ proj ∈ (residualCalculus C ι).mem 2, ∀ a b : Fin C.h × Fin C.s,
      proj [a, b] = (nP : ℂ) * if a.1 = b.1 then 1 else 0) ∧
    (∃ nO : ℕ, nO ≠ 0 ∧ ∃ cr ∈ (residualCalculus C ι).mem 4, ∀ a b c d : Fin C.h × Fin C.s,
      cr [a, b, c, d] = (nO : ℂ) * if a.1 = c.1 ∧ b.1 = d.1 then 1 else 0)

/-- **`CompilerRecordTheorem`** from tagged coupons, the absence of pumps and
the torsion of `Σ`, the band and the crossing members. -/
theorem compilerRecordTheorem_of_parts
    (hcoupon : ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) → 2 ≤ L.order →
      ¬ IsTuringHard P → ∀ X, IsExtremalPump P L X → ∀ C : SeparatedChart P L X, MomentForm C →
        ∀ (M : Matrix (Fin L.order) (Fin L.order) P.field.K) (r : ℝ), 0 < r →
          M.map P.field.complexEmbedding = (r : ℂ) • X.map Complex.ofRealHom →
            ∀ D : CompilerData C M r, HasTaggedCoupon D)
    (hres : ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) → 2 ≤ L.order →
      ¬ IsTuringHard P → ∀ X, IsExtremalPump P L X → ∀ C : SeparatedChart P L X, MomentForm C →
        ∀ (M : Matrix (Fin L.order) (Fin L.order) P.field.K) (r : ℝ), 0 < r →
          M.map P.field.complexEmbedding = (r : ℂ) • X.map Complex.ofRealHom →
            ∀ D : CompilerData C M r, ResidualNoPump C D.F.φ ∧ ResidualTorsion C D.F.φ)
    (hband : ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) →
      ¬ IsTuringHard P → ∀ X, IsExtremalPump P L X → ∀ C : SeparatedChart P L X,
        ∃ B ∈ ApproxEven P L 4, ∀ u w z v, B ![u, w, z, v] = bandKernel4 C u w z v)
    (hcross : ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), ¬ IsTuringHard P → ∀ X,
      IsExtremalPump P L X → ∀ (C : SeparatedChart P L X) {K : Type} [Field K] (ι : K →+* ℂ),
        HasResidualCrossings C ι) :
    CompilerRecordTheorem := by
  refine compilerRecordTheorem_of_inputs fun P L hdiag hord nh X hX C hC M r hr hM D => ?_
  obtain ⟨t₀, enc, coupon, approx, slice, enc_inj⟩ := hcoupon P L hdiag hord nh X hX C hC M r hr hM D
  obtain ⟨noPump, torsion⟩ := hres P L hdiag hord nh X hX C hC M r hr hM D
  obtain ⟨B, hBa, hB⟩ := hband P L hdiag nh X hX C
  obtain ⟨⟨nκ, hnκ, χ, hχ, cross⟩, ⟨nP, hnP, proj, hproj, eproj⟩, ⟨nO, hnO, cr, hcr, ecr⟩⟩ :=
    hcross P L nh X hX C D.F.φ
  exact recordInputs_of D enc approx slice enc_inj noPump torsion hBa hB hnκ hχ cross hnP hproj eproj
    hnO hcr ecr

end SymPlGH.Hardness.Ordinary

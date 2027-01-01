module

public import SymPlGH.Hardness.Ordinary.RecordClosed
public import SymPlGH.Paper.NeutralRecord.RecordAlgebra
public import SymPlGH.Paper.NeutralRecord.CouponChain
public import SymPlGH.Paper.NeutralRecord.CouponTables
public import SymPlGH.Paper.NeutralRecord.CouponTorsion
public import SymPlGH.Paper.NeutralRecord.RecordValue
public import SymPlGH.Paper.NeutralRecord.RecordGen
public import SymPlGH.Paper.NeutralRecord.RecordWords
public import SymPlGH.Paper.NeutralRecord.RecordTable
public import SymPlGH.Paper.NeutralRecord.RecordEntries
public import SymPlGH.Paper.NeutralRecord.RecordRays
public import SymPlGH.Paper.NeutralRecord.RecordClosed

/-!
# The residual inputs of the record bank (Section 38)

On compiler data at neutral terminals (`NeutralCompilerData`, Lemma 38.3).

See Section 38. From a tagged
coupon of compiler data (its encoding `enc`, injective on live tags, and its
slice at the outer labels of the tags), the band as an approximable tensor in
its plane order, the absence of pumps and the torsion of the unaries of `Σ`,
and the members of `Σ` for the outer projection, the outer crossing and the
mixed crossing, the three residual inputs of the record bank hold
(`recordInputs_of_neutral`): the rays of the records (`record_rays_neutral`), the units among
their closed sums (`record_closed_neutral`) and the torsion of the tag tables
(`chainTorsion_traceTable_neutral`).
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
theorem recordInputs_of_neutral (D : NeutralCompilerData C M r) {t₀ : ℕ} (enc : D.F.Tag → Fin t₀ → Fin C.h)
    {coupon : (Fin (2 + t₀) → Fin L.order) → ℂ} (approx : coupon ∈ ApproxEven P L (2 + t₀))
    (slice : ∀ u v (z : Fin t₀ → Fin L.order), coupon (Fin.append ![u, v] z) =
      ∑ t ∈ Finset.univ.filter (fun t => enc t = fun j => (C.label (z j)).1),
        D.F.φ (couponTagMatrix_neutral D t u v))
    (enc_inj : ∀ t t', D.F.G t ≠ 0 → D.F.G t' ≠ 0 → enc t = enc t' → t = t')
    (noPump : ResidualNoPump C D.F.φ) (torsion : ResidualTorsion C D.F.φ)
    {B : (Fin 4 → Fin L.order) → ℂ} (hBa : B ∈ ApproxEven P L 4)
    (hB : ∀ u w z v, B ![u, w, z, v] = bandKernel4_neutral C u w z v)
    {nκ : ℕ} (hnκ : nκ ≠ 0) {χ : List (Fin C.h × Fin C.s) → ℂ} (hχ : χ ∈ (residualCalculus C D.F.φ).mem 4)
    (cross : ∀ a b c d : Fin C.h × Fin C.s, χ [a, b, c, d] = (nκ : ℂ) * if a = c ∧ b.1 = d.1 then 1 else 0)
    {nP : ℕ} (hnP : nP ≠ 0) {proj : List (Fin C.h × Fin C.s) → ℂ}
    (hproj : proj ∈ (residualCalculus C D.F.φ).mem 2)
    (eproj : ∀ a b : Fin C.h × Fin C.s, proj [a, b] = (nP : ℂ) * if a.1 = b.1 then 1 else 0)
    {nO : ℕ} (hnO : nO ≠ 0) {cr : List (Fin C.h × Fin C.s) → ℂ} (hcr : cr ∈ (residualCalculus C D.F.φ).mem 4)
    (ecr : ∀ a b c d : Fin C.h × Fin C.s, cr [a, b, c, d] = (nO : ℂ) * if a.1 = c.1 ∧ b.1 = d.1 then 1 else 0) :
    Nonempty (RecordInputs_neutral D) := by
  have conjι : ∀ z : D.F.K', ∃ z', D.F.φ z' = conj (D.F.φ z) := fun z => ⟨D.σ z, D.σ_conj z⟩
  have hcla := couponList_mem_neutral approx
  have hcl : ∀ w u (z : List (Fin L.order)), z.length = t₀ →
      couponList_neutral coupon (w :: u :: z) = ∑ t, tagMatchInd_neutral D enc t z * D.F.φ (couponTagMatrix_neutral D t w u) :=
    fun w u z hz => couponList_cons_neutral D enc slice w u z hz
  have hKg := compressF_kBlock_mem_neutral D enc hBa hB hcla hcl
  have hKv : ∀ l, l.length = 2 * t₀ + 4 →
      compressF C (kBlockT_neutral (t₀ := t₀) B (couponList_neutral coupon)) l = (kCount_neutral C t₀ : ℂ) * kF_neutral D enc l :=
    fun l hl => compressF_kBlock_neutral D enc hB hcl l hl
  have hκ : (nκ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnκ
  have hκP : (nP : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnP
  have hκO : (nO : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnO
  obtain ⟨T0, hT0⟩ := record_closed_neutral D enc enc_inj conjι noPump torsion hKg hKv hnκ hχ cross hnP hproj eproj
    hnO hcr ecr
  exact ⟨{
    T0 := T0
    rays := fun k => record_rays_neutral D enc enc_inj conjι noPump torsion hKg hKv hκ hχ cross hκP hproj eproj
      hκO hcr ecr k
    closed := hT0
    tableTorsion := chainTorsion_traceTable_neutral D enc approx slice enc_inj hκP hproj eproj hκO hcr ecr
      noPump torsion }⟩

/-- A tagged coupon of compiler data: an encoding of the tags by outer labels,
injective on live tags, and an approximable coupon with `t₀` tag marks whose
slice at the outer labels of the tags is the sum of the tag matrices with that
encoding. -/
def HasTaggedCoupon_neutral (D : NeutralCompilerData C M r) : Prop :=
  ∃ (t₀ : ℕ) (enc : D.F.Tag → Fin t₀ → Fin C.h) (coupon : (Fin (2 + t₀) → Fin L.order) → ℂ),
    coupon ∈ ApproxEven P L (2 + t₀) ∧
    (∀ u v (z : Fin t₀ → Fin L.order), coupon (Fin.append ![u, v] z) =
      ∑ t ∈ Finset.univ.filter (fun t => enc t = fun j => (C.label (z j)).1),
        D.F.φ (couponTagMatrix_neutral D t u v)) ∧
    ∀ t t', D.F.G t ≠ 0 → D.F.G t' ≠ 0 → enc t = enc t' → t = t'

end SymPlGH.Hardness.Ordinary

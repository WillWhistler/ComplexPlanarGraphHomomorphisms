module

public import SymPlGH.Problem.Paid.PaidCoefficientLabel
public import SymPlGH.Problem.Paid.PaidGridSeriesSandwich
public import SymPlGH.Statement.QbarNormPhase

/-!
# The positive modulus probe on the paid grid

A zero-preserving coefficient specialization supplies the Gram's
squared modulus on the physical shore. The grid equality sums it
over its physical fibres. Previously paid moment labels keep their
exact coefficients in the same enlarged roster.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation Qbar)
open SymPlGH.TypedPendant
open PlanarHom.Boolean (Cube tensor tensor_pow)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Bridge (qbarComplexEmbedding)
open SymPlGH.Statement (qbarComplexNorm qbarComplexNorm_embed)
open scoped Classical BigOperators Matrix

variable {Q W : Type} {q b u dt : ℕ} {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W}
variable {oracle : Q → W}

set_option backward.isDefEq.respectTransparency false in
/-- S8.5.1 on the complete paid language, with the literal Gram
modulus formula in the selected grid coordinates. -/
theorem exists_paidGridModulusProbe
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop) (P : Fin u → Fin dt → Prop)
    (gram equal : Fin b) (tag : Fin dt) (gramTag : B gram tag tag) (equalTag : B equal tag tag)
    (paid : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B P qbits wbits oracle)
    {A : Type} [Fintype A] {width e : ℕ} (coord : D tag ≃ A × (Fin width × Cube e))
    (diag : ℝ) (ρ : Fin e → ℝ)
    (modulus : ∀ x y : D tag, ‖F.complexEmbedding (M gram x.val y.val)‖ =
      if (coord x).1 = (coord y).1 then diag * tensor ρ (coord x).2.2 (coord y).2.2 else 0)
    (equality : ∀ x y : D tag, M equal x.val y.val = if (coord x).2.2 = (coord y).2.2 then 1 else 0) :
    ∃ (G : ExactFieldPresentation) (φ : F.K →ₐ[ℚ] G.K)
      (M' : Fin (b+3) → Matrix (Fin q) (Fin q) G.K)
      (B' : Fin (b+3) → Fin dt → Fin dt → Prop),
      (∀ x, G.intoQbar (φ x) = F.intoQbar x) ∧
      (∀ i : Fin b, M' (i.castAdd 3) = (fun x y => φ (M i x y)) ∧ B' (i.castAdd 3) = B i) ∧
      B' (Fin.last (b+2)) tag tag ∧
      (∀ x y : D tag, G.complexEmbedding (M' (Fin.last (b+2)) x.val y.val) =
        ((((Fintype.card A : ℝ) * width ^ 2 * diag ^ 2) *
          tensor (fun j => ρ j ^ 2) (coord x).2.2 (coord y).2.2 : ℝ) : ℂ)) ∧
      Nonempty (DomainProductQuery G.planarHomBasis M' (fun i x => φ (U i x)) (fun _ => 1)
        D B' P qbits wbits oracle) := by
  let normSq : Qbar →*₀ Qbar := (powMonoidWithZeroHom (by decide : 2 ≠ 0)).comp qbarComplexNorm
  obtain ⟨G,φ,H,φRead,readH,⟨available⟩⟩ := exists_fixedFieldCoefficientLabelQuery
    F M U D B P gram normSq paid
  let V (i : Fin u) (x : Fin q) := φ (U i x)
  let M₁ := appendOne (fun i x y => φ (M i x y)) H
  let B₁ := appendOne B (B gram)
  let m := Fin.last b
  let E := equal.castAdd 1
  let same (x y : Fin dt) := x = tag ∧ y = tag
  have mPlaced : B₁ m tag tag := by simpa only [B₁,m,appendOne_aux] using gramTag
  have ePlaced : B₁ E tag tag := by simpa only [B₁,E,appendOne_old] using equalTag
  let first := restrictedSeriesTable (M₁ E) (M₁ m) (D tag)
  let final := restrictedSeriesTable first (M₁ E) (D tag)
  let M₂ := appendOne (appendOne M₁ first) final
  let B₂ := appendOne (appendOne B₁ same) same
  let Eq : Matrix (D tag) (D tag) ℂ := fun x y => if (coord x).2.2 = (coord y).2.2 then 1 else 0
  let Norm : Matrix (D tag) (D tag) ℂ := fun x y => G.complexEmbedding (M₁ m x.val y.val)
  let K (_ : A) : Matrix (Cube e) (Cube e) ℂ :=
    fun s t => ((diag ^ 2 * tensor (fun j => ρ j ^ 2) s t : ℝ) : ℂ)
  have eqRead (x y : D tag) : G.complexEmbedding (M₁ E x.val y.val) = Eq x y := by
    rw [show M₁ E = (fun x y => φ (M equal x y)) from appendOne_old _ _ _]
    change qbarComplexEmbedding (G.intoQbar (φ (M equal x.val y.val))) = _
    rw [φRead,equality]
    split_ifs with h <;> simp [Eq,h]
  have normRead (x y : D tag) : Norm x y = if (coord x).1 = (coord y).1 then
      K (coord x).1 (coord x).2.2 (coord y).2.2 else 0 := by
    change qbarComplexEmbedding (G.intoQbar (M₁ m x.val y.val)) = _
    rw [show M₁ m = H from appendOne_aux _ _,readH]
    simp only [normSq,MonoidWithZeroHom.comp_apply,powMonoidWithZeroHom_apply,map_pow,
      qbarComplexNorm_embed]
    change (↑‖F.complexEmbedding (M gram x.val y.val)‖ : ℂ) ^ 2 = _
    rw [modulus]
    split_ifs
    · rw [← Complex.ofReal_pow,mul_pow,← tensor_pow]
    · simp
  have firstRead (x y : D tag) : G.complexEmbedding (first x.val y.val) = (Eq * Norm) x y :=
    mapRestrictedSeriesTable_eq_mul G.complexEmbedding (D tag) (M₁ E) (M₁ m) Eq Norm eqRead
      (fun _ _ => rfl) x y
  have value (x y : D tag) : G.complexEmbedding (final x.val y.val) =
      (((Fintype.card A : ℝ) * width ^ 2 * diag ^ 2) *
        tensor (fun j => ρ j ^ 2) (coord x).2.2 (coord y).2.2 : ℝ) := by
    have last := mapRestrictedSeriesTable_eq_mul G.complexEmbedding (D tag) first (M₁ E)
      (Eq * Norm) Eq firstRead eqRead x y
    rw [last,gridEqualitySandwich_eq_sum coord Eq Norm K (by intro a b; unfold Eq; split_ifs <;> rfl) normRead]
    simp only [K,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_pow]
    ring
  let query := available.comp (appendGridSeriesSandwichStructuredFiniteQuery G.planarHomBasis
    M₁ V D B₁ P E m tag ePlaced mPlaced)
  refine ⟨G,φ,M₂,B₂,φRead,?_,?_,?_,⟨query⟩⟩
  · intro i
    have cast : i.castAdd 3 = ((i.castAdd 1).castAdd 1).castAdd 1 := rfl
    simp only [M₂,M₁,B₂,B₁,cast,appendOne_old,and_self]
  · simp [B₂,same,appendOne_aux]
  · intro x y
    rw [show M₂ (Fin.last (b+2)) = final from appendOne_aux _ _]
    exact value x y

end SymPlGH.TwoSorted

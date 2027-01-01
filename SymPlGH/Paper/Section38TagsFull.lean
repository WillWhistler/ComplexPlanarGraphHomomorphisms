module

public import SymPlGH.Paper.Section38TagsPrinted
public import SymPlGH.Paper.Section38TagsNeutral

/-!
# Lemma 38.3 in full

`lemma_38_3_full`: Lemma 38.3 for an extremal pump `X` with unit diagonal and a connected gadget
of the pump with two distinct neutral terminals (degrees multiples of the period). Its entries are the
complex images of the entries of a matrix `M` over the number field of the problem, and the
compiler data factor `X` itself (the scale `r = 1`): part (i) the factorization
`X = c₀ Σ_z Λ_{out(z)} (A^res_z ⊗ A^bit_z) Λ_{in(z)}ᵀ` over a number field `K'`, with `c₀ ≠ 0`; part
(ii) the tensor with tags, with `enc` injective on the admissible assignments.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Tags

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- **An extremal pump with unit diagonal is read in the number field of the problem**: its
entries are the complex images of the entries of a matrix over that field. -/
theorem exists_reading_of_unit_diagonal (hX : IsExtremalPump P L X) (hXd : ∀ a, X a a = 1) :
    ∃ M : Matrix (Fin L.order) (Fin L.order) P.field.K,
      M.map P.field.complexEmbedding = ((1 : ℝ) : ℂ) • X.map Complex.ofRealHom := by
  obtain ⟨⟨-, T, -, c, hc, hTX⟩, -, -⟩ := id hX
  have hTe : ∀ a b, P.field.complexEmbedding (res P L T a b) = c * (X a b : ℂ) := by
    intro a b
    have := congrFun (congrFun hTX a) b
    simpa only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe]
      using this
  let i0 : Fin L.order := ⟨0, L.order_pos⟩
  set e := res P L T i0 i0
  have hee : P.field.complexEmbedding e = c := by rw [hTe, hXd]; simp
  have he : e ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hee
    exact hc hee.symm
  refine ⟨e⁻¹ • res P L T, ?_⟩
  ext a b
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hTe, hee,
    Complex.ofRealHom_eq_coe, Complex.ofReal_one, one_mul]
  field_simp

/-- **Lemma 38.3 (expansion by tags), in full.** Suppose that the problem is not `#P`-hard, let
`X` be an extremal pump with unit diagonal, and `G` a connected gadget of the pump with two
distinct neutral terminals (degrees multiples of the period `ℓ`) and a plane drawing with the
terminals on the outer face. Then `X` is the complex image of a matrix `M` over the number field
of the problem, and there are compiler data `D` on `G` for `X` itself (scale one), whose tags are
the assignments `z` of two outer labels (outer label and character) to every vertex of `G`; they
carry part (i): the factorization `X = c₀ Σ_z Λ_{out(z)} (A^res_z ⊗ A^bit_z) Λ_{in(z)}ᵀ` over a
number field `K'`, with `c₀ ≠ 0` in `K'` and `A^bit_z` a sum of a quadratic phase over the inner
vertices at every admissible `z` (zero at the others); and, for part (ii), an integer `n₀ ≥ 0`, a
map `enc` from the assignments to tuples of `n₀` outer labels that is injective on the admissible
ones (`IsCurrentTag`: the condition of admissibility at every vertex, and the character of each
terminal its outer label), a number `c₁ ≠ 0` in `K'`, and a function `N_tag` of `2 + n₀`
indices with values in `K'`, a limit of even gadget values whose arguments are in the order
`a, y₁, …, y_{n₀}, a'`, such that `N_tag(a, y, a') = c₁ Σ_{z : enc(z) = o} P_z(a, a')`, where `o`
is the tuple of the outer labels of `y`. -/
theorem lemma_38_3_full (C : SeparatedChart P L X) (hdiag : ∀ a, L.core a a = 1)
    (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X) (hXd : ∀ a, X a a = 1)
    {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)
    (hD : Nonempty (OrderedBoundaryDrawing G)) (hconn : GraphConnected G)
    (hdeg : ∀ i, L.period ∣ G.degree (.inl i)) (κ0 : ℂ) (hκ0 : κ0 ≠ 0)
    (hXcv : ∀ i j,
      (X i j : ℂ) = κ0 * ordinaryClassValue P.field.complexEmbedding (M := edge P) L G ![i, j]) :
    ∃ M : Matrix (Fin L.order) (Fin L.order) P.field.K,
      M.map P.field.complexEmbedding = ((1 : ℝ) : ℂ) • X.map Complex.ofRealHom ∧
    ∃ D : NeutralCompilerData C M 1, (∃ (_ : D.V = V) (_ : D.E = E), HEq D.graph G) ∧
      ∃ (n₀ : ℕ) (enc : D.F.Tag → Fin n₀ → Fin C.h) (c₁ : D.F.K')
        (Ntag : (Fin (2 + n₀) → Fin L.order) → D.F.K'),
        c₁ ≠ 0 ∧
        (fun x => D.F.φ (Ntag x)) ∈ ApproxEven P L (2 + n₀) ∧
        (∀ u v (y : Fin n₀ → Fin L.order), Ntag (Fin.append ![u, v] y) =
          c₁ * ∑ t ∈ Finset.univ.filter (fun t => enc t = fun j => (C.label (y j)).1),
            neutralTagMatrix D t u v) ∧
        ∀ t t', IsCurrentTag C D.graph (D.tag t) → IsCurrentTag C D.graph (D.tag t') →
          enc t = enc t' → t = t' := by
  obtain ⟨M, hM⟩ := exists_reading_of_unit_diagonal hX hXd
  have hord := MomentCoordinates.two_le_order C
  have hC : MomentForm C := Moments.momentFormTheorem_holds P L hdiag hord nh X hX C
  obtain ⟨D, hDG⟩ :=
    compilerData_of_gadget_neutral C hC M 1 one_pos hM hX hord G hD hconn hdeg κ0 hκ0 hXcv
  obtain ⟨n₀, enc, coupon, happ, hslice, hinj⟩ :=
    Coupon.exists_taggedCoupon_neutral C D hdiag (approxEven_oInd hX C) (approxEven_eIndF hX C)
  let Ntag : (Fin (2 + n₀) → Fin L.order) → D.F.K' := fun x =>
    ∑ t ∈ Finset.univ.filter (fun t => enc t = fun j => (C.label (x (Fin.natAdd 2 j))).1),
      neutralTagMatrix D t (x 0) (x 1)
  have hN : ∀ u v (y : Fin n₀ → Fin L.order), Ntag (Fin.append ![u, v] y) =
      ∑ t ∈ Finset.univ.filter (fun t => enc t = fun j => (C.label (y j)).1),
        neutralTagMatrix D t u v := by
    intro u v y
    simp only [Ntag, Fin.append_right, fin_append_two_zero, fin_append_two_one]
  have hφ : (fun x => D.F.φ (Ntag x)) = coupon := by
    funext x
    rw [← fin_append_two x, hN, hslice, map_sum]
  refine ⟨M, hM, D, ⟨hDG.1, hDG.2.1, hDG.2.2⟩, n₀, enc, 1, Ntag, one_ne_zero, hφ ▸ happ,
    fun u v y => ?_, hinj⟩
  rw [hN, one_mul]

/-- **Lemma 38.3 (expansion by tags).** The printed statement: `lemma_38_3_full`. -/
alias lemma_38_3 := lemma_38_3_full

end SymPlGH.Paper.Tags

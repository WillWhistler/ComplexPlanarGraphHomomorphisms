module

public import SymPlGH.Paper.Section38Tags

/-!
# Expansion by tags, as printed (Lemma 38.3)

Part (ii) of Lemma 38.3 with the function `N_tag` taking its values in the number field `K'` of
the compiler data, and the constant `c₁ ≠ 0` of `K'` stated: the slice of `N_tag` at the outer
labels `o` of the reader marks is `c₁` times the sum of the matrices `P_z` of the assignments `z`
with `enc(z) = o`.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Tags

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

theorem castAdd_zero_two (t₀ : ℕ) : Fin.castAdd t₀ (0 : Fin 2) = (0 : Fin (2 + t₀)) :=
  Fin.ext (by simp)

theorem castAdd_one_two (t₀ : ℕ) : Fin.castAdd t₀ (1 : Fin 2) = (1 : Fin (2 + t₀)) :=
  Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < 2 + t₀)])

theorem fin_append_two {t₀ : ℕ} {α : Type} (x : Fin (2 + t₀) → α) :
    Fin.append ![x 0, x 1] (fun j => x (Fin.natAdd 2 j)) = x := by
  have h : (![x 0, x 1] : Fin 2 → α) = fun i => x (Fin.castAdd t₀ i) := by
    funext i
    fin_cases i
    · simp [castAdd_zero_two]
    · simp [castAdd_one_two]
  rw [h, Fin.append_castAdd_natAdd]

theorem fin_append_two_zero {t₀ : ℕ} {α : Type} (u v : α) (y : Fin t₀ → α) :
    Fin.append ![u, v] y 0 = u := by
  rw [← castAdd_zero_two, Fin.append_left]; rfl

theorem fin_append_two_one {t₀ : ℕ} {α : Type} (u v : α) (y : Fin t₀ → α) :
    Fin.append ![u, v] y 1 = v := by
  rw [← castAdd_one_two, Fin.append_left]; rfl

/-- **Lemma 38.3 (expansion by tags).** Suppose that the problem is not `#P`-hard, let `X` be an
extremal pump with unit diagonal (read in the number field of the problem as `M`), and `G` a
connected gadget of the pump with two distinct neutral terminals and a plane drawing with the
terminals on the outer face. Then there are compiler data `D` on `G`, which carry part (i): the
factorization `M = c₀ Σ_z Λ_{out(z)} (A^res_z ⊗ A^bit_z) Λ_{in(z)}ᵀ` over a number field `K'`, with
`c₀ ≠ 0` in `K'` and `A^bit_z` a sum of a quadratic phase over the inner vertices; and, for part
(ii), an integer `n₀ ≥ 0`, a map `enc` from the assignments to tuples of `n₀` outer labels that
is injective on the admissible ones, a number `c₁ ≠ 0` in `K'`, and a function `N_tag` of
`2 + n₀` indices with values in `K'`, a limit of even gadget values whose arguments are in the
order `a, y₁, …, y_{n₀}, a'`, such that `N_tag(a, y, a') = c₁ Σ_{z : enc(z) = o} P_z(a, a')`,
where `o` is the tuple of the outer labels of `y`. -/
theorem lemma_38_3_core (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X)
    (M : Matrix (Fin L.order) (Fin L.order) P.field.K) (r : ℝ) (hr : 0 < r)
    (hM : M.map P.field.complexEmbedding = (r : ℂ) • X.map Complex.ofRealHom)
    {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)
    (hD : Nonempty (OrderedBoundaryDrawing G)) (hconn : GraphConnected G)
    (hdeg : ∀ i, G.degree (.inl i) = L.period) (κ0 : ℂ) (hκ0 : κ0 ≠ 0)
    (hXcv : ∀ i j,
      (X i j : ℂ) = κ0 * ordinaryClassValue P.field.complexEmbedding (M := edge P) L G ![i, j]) :
    ∃ D : CompilerData C M r, (∃ (_ : D.V = V) (_ : D.E = E), HEq D.graph G) ∧
      ∃ (n₀ : ℕ) (enc : D.F.Tag → Fin n₀ → Fin C.h) (c₁ : D.F.K')
        (Ntag : (Fin (2 + n₀) → Fin L.order) → D.F.K'),
        c₁ ≠ 0 ∧
        (fun x => D.F.φ (Ntag x)) ∈ ApproxEven P L (2 + n₀) ∧
        (∀ u v (y : Fin n₀ → Fin L.order), Ntag (Fin.append ![u, v] y) =
          c₁ * ∑ t ∈ Finset.univ.filter (fun t => enc t = fun j => (C.label (y j)).1),
            couponTagMatrix D t u v) ∧
        ∀ t t', D.F.G t ≠ 0 → D.F.G t' ≠ 0 → enc t = enc t' → t = t' := by
  obtain ⟨D, hDG, n₀, enc, coupon, happ, hslice, hinj⟩ :=
    tags C hdiag nh hX M r hr hM G hD hconn hdeg κ0 hκ0 hXcv
  let Ntag : (Fin (2 + n₀) → Fin L.order) → D.F.K' := fun x =>
    ∑ t ∈ Finset.univ.filter (fun t => enc t = fun j => (C.label (x (Fin.natAdd 2 j))).1),
      couponTagMatrix D t (x 0) (x 1)
  have hN : ∀ u v (y : Fin n₀ → Fin L.order), Ntag (Fin.append ![u, v] y) =
      ∑ t ∈ Finset.univ.filter (fun t => enc t = fun j => (C.label (y j)).1),
        couponTagMatrix D t u v := by
    intro u v y
    simp only [Ntag, Fin.append_right, fin_append_two_zero, fin_append_two_one]
  have hφ : (fun x => D.F.φ (Ntag x)) = coupon := by
    funext x
    rw [← fin_append_two x, hN, hslice, map_sum]
  refine ⟨D, hDG, n₀, enc, 1, Ntag, one_ne_zero, hφ ▸ happ, fun u v y => ?_, hinj⟩
  rw [hN, one_mul]

end SymPlGH.Paper.Tags

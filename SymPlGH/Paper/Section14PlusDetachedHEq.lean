module

public import SymPlGH.Paper.Section14PlusDetachedTwo

/-!
# Summed terms between equal words (proof of Lemma 14.36, with Lemma 14.43)

The expansion and the disc of a detached tree end in words that agree only up to the empty words of identities
(`u ++ [] = u`). These lemmas carry summed terms at the unit across equal words: products and zeros of matrices between
equal words (`heq_mul_detWords`, `heq_zero_words`), free summed terms between equal words with equal values
(`heq_den_free`), and the tensor product with a part of value one on the empty word (`heq_den_tensor_nil`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {S : CouponSignature n} {d : ℕ}

theorem heq_prod_mk {α β β' : Type} (a : α) {b : β} {b' : β'} (h : HEq b b') : HEq (a, b) (a, b') := by
  cases h
  rfl

/-- **The index of `u ++ []` as an index of `u` is the cast along `u ++ [] = u`.** -/
theorem appendNilEquiv_apply_heq (dim : Fin n → ℕ) : ∀ (u : List (Fin n)) (x : WordIdx dim (u ++ [])),
    HEq (appendNilEquiv dim u x) x
  | [], x => by
      cases x
      rfl
  | a :: u, x => by
      obtain ⟨xa, x'⟩ := x
      have h : appendNilEquiv dim (a :: u) (xa, x') = (xa, appendNilEquiv dim u x') := rfl
      rw [h]
      exact heq_prod_mk xa (appendNilEquiv_apply_heq dim u x')

theorem heq_submatrix_of_heq_equiv {Λ : Type} {𝕜 : Type} {A A' B B' : Type} (hA : A = A') (hB : B = B')
    (eA : A ≃ A') (eB : B ≃ B') (hxA : ∀ x, HEq (eA x) x) (hxB : ∀ x, HEq (eB x) x)
    (M : Matrix (Λ × A') (Λ × B') 𝕜) :
    HEq (M.submatrix (Equiv.prodCongr (Equiv.refl Λ) eA) (Equiv.prodCongr (Equiv.refl Λ) eB)) M := by
  subst hA hB
  have hA : ∀ x, eA x = x := fun x => eq_of_heq (hxA x)
  have hB : ∀ x, eB x = x := fun x => eq_of_heq (hxB x)
  apply heq_of_eq
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id_eq, hA, hB]

/-- **A matrix read through `u ++ [] = u` is the matrix.** -/
theorem heq_submatrix_appendNilDet {Λ 𝕜 : Type} (dim : Fin n → ℕ) (u v : List (Fin n))
    (M : Matrix (Λ × WordIdx dim u) (Λ × WordIdx dim v) 𝕜) :
    HEq (M.submatrix (Equiv.prodCongr (Equiv.refl Λ) (appendNilEquiv dim u))
      (Equiv.prodCongr (Equiv.refl Λ) (appendNilEquiv dim v))) M :=
  heq_submatrix_of_heq_equiv (congrArg (WordIdx dim) (List.append_nil u))
    (congrArg (WordIdx dim) (List.append_nil v)) _ _ (appendNilEquiv_apply_heq dim u)
    (appendNilEquiv_apply_heq dim v) M

/-- **Products of matrices between equal words.** -/
theorem heq_mul_detWords {Λ 𝕜 : Type} [Fintype Λ] [Mul 𝕜] [AddCommMonoid 𝕜] (dim : Fin n → ℕ)
    {a b c a' b' c' : List (Fin n)} (ha : a = a') (hb : b = b') (hc : c = c')
    {M : Matrix (Λ × WordIdx dim a) (Λ × WordIdx dim b) 𝕜} {N : Matrix (Λ × WordIdx dim b) (Λ × WordIdx dim c) 𝕜}
    {M' : Matrix (Λ × WordIdx dim a') (Λ × WordIdx dim b') 𝕜}
    {N' : Matrix (Λ × WordIdx dim b') (Λ × WordIdx dim c') 𝕜} (hM : HEq M M') (hN : HEq N N') :
    HEq (M * N) (M' * N') := by
  subst ha hb hc
  rw [eq_of_heq hM, eq_of_heq hN]

/-- **The zero matrices between equal words.** -/
theorem heq_zero_words {Λ 𝕜 : Type} [Zero 𝕜] (dim : Fin n → ℕ) {a b a' b' : List (Fin n)} (ha : a = a')
    (hb : b = b') :
    HEq (0 : Matrix (Λ × WordIdx dim a) (Λ × WordIdx dim b) 𝕜)
      (0 : Matrix (Λ × WordIdx dim a') (Λ × WordIdx dim b') 𝕜) := by
  subst ha hb
  rfl

variable (Dt : PTData S d)

/-- **Free summed terms between equal words with equal values.** -/
theorem heq_den_free (ρ : Dt.H) {u v u' v' : List (Fin n)} (e : Expr S u v) (e' : Expr S u' v') (hu : u = u')
    (hv : v = v') (hval : HEq (Expr.value Dt.dim Dt.mat e) (Expr.value Dt.dim Dt.mat e')) :
    HEq (Dt.den ρ e noCodes) (Dt.den ρ e' noCodes) := by
  subst hu hv
  apply heq_of_eq
  unfold PTData.den
  let _ := Dt.grp
  exact partDen_free_congr Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete
    Dt.readers_complete ρ (eq_of_heq hval)

/-- **The tensor product with a part of value one on the empty word** is the first arm. -/
theorem heq_den_tensor_nil (ρ : Dt.H) {u v w : List (Fin n)} (e : Expr S u v) (e₀ : Expr S w w) (hw : w = [])
    (hv₀ : Expr.value Dt.dim Dt.mat e₀ = 1) (c : ℕ → Option (Fin d)) (h0 : c 0 = none)
    (hR : ∀ j, cArmR e c j = none) :
    HEq (Dt.den ρ (Expr.tensor e e₀) c) (Dt.den ρ e (cArmL e c)) := by
  subst hw
  unfold PTData.den
  let _ := Dt.grp
  rw [partDen_tensor_one_right Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete
    Dt.readers_complete ρ e e₀ hv₀ c h0 hR]
  exact heq_submatrix_appendNilDet Dt.dim v u _

end SymPlGH.Paper.Section14Record

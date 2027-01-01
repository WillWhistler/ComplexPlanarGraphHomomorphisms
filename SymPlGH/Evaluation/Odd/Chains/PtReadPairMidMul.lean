module

public import SymPlGH.Evaluation.Odd.Chains.PtReadTensorPt
public import SymPlGH.Evaluation.Odd.Chains.WirePairMidAlg

/-!
# The product read at a point (Lemmas 15.17 and 13.25)

Lemma 15.17 (the product: the first pair passes the first letter of the second, then
the first letters multiply in reversed order and the second letters in order), Lemma 15.17 (the reading
at the pair of slots), Lemma 13.25 (the tensor rules).

For a pair `J = X₁ ⊗ X₂` read in itself (`i = 𝟙`), the product `pairMidMul q 𝟙 m₁ m₂` is, up to the associators,
`q ▷ X₂` followed by `m₁ ⊗ m₂` (`pairMidMul_id_eq`, the pentagon). Read at the point `t`
(`rd_pairMidMul_pt`): the first element `v` passes the first letter `w₁` of the second by `q` at `t`, giving
`(a, (v₁, v₂))`; then `m₁` multiplies `(a, v₁)` at `t`, and `m₂` multiplies `(v₂, w₂)` at the points `s` reached past
the output of `m₁`, weighted by the cut `Q^s_t = passCut X₁ s t` of the passage on that output:
`Σ_(a, v₁, v₂) q_t(a, v₁, v₂ | v, w₁) Σ_(c', s) m₂_s(d | v₂, w₂) Q^s_t(c, c') m₁_t(c' | a, v₁)`.
When `m₂` reads as zero off `t₀` (`rd_pairMidMul_pt_of_cut`) only `s = t₀` remains, and the output cut
`Q^(t₀)_t` stays on the first output coordinate: the product at the point carries the passage of the point
through the first output letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : PtRead C)

/-- **The product of a pair read in itself**, by the pentagon: `q ▷ X₂` between associators, then `m₁ ⊗ m₂`. -/
theorem pairMidMul_id_eq {X₁ X₂ : C} (q : (X₁ ⊗ X₂) ⊗ X₁ ⟶ X₁ ⊗ (X₁ ⊗ X₂)) (m₁ : X₁ ⊗ X₁ ⟶ X₁)
    (m₂ : X₂ ⊗ X₂ ⟶ X₂) :
    pairMidMul q (𝟙 (X₁ ⊗ X₂)) m₁ m₂ =
      (α_ (X₁ ⊗ X₂) X₁ X₂).inv ≫ (q ▷ X₂) ≫ ((α_ X₁ X₁ X₂).inv ▷ X₂) ≫ (α_ (X₁ ⊗ X₁) X₂ X₂).hom ≫
        (m₁ ▷ (X₂ ⊗ X₂)) ≫ (X₁ ◁ m₂) := by
  unfold pairMidMul
  rw [MonoidalCategory.tensorHom_def]
  simp only [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
  monoidal

namespace PtRead

/-- A row against the reading of the inverse associator at one point substitutes the reassociated coordinates. -/
theorem sum_rd_assoc_inv_pt {X Y Z : C} (hX : K.wire X) (hY : K.wire Y) (hZ : K.wire Z)
    (g : K.ι ((X ⊗ Y) ⊗ Z) → ℂ) (t : K.Pt) (x : K.ι X) (y : K.ι Y) (z : K.ι Z) :
    ∑ p, g p * K.rd (α_ X Y Z).inv (t, p) (t, K.pt X (Y ⊗ Z) x (K.pt Y Z y z)) =
      g (K.pt (X ⊗ Y) Z (K.pt X Y x y) z) := by
  rw [K.sum_tens, K.sum_tens]
  simp only [K.rd_assoc_inv hX hY hZ, tens_pt, true_and, mul_ite, mul_one, mul_zero, ite_and]
  simp

/-- A row against the reading of the associator at one point substitutes the reassociated coordinates. -/
theorem sum_rd_assoc_hom_pt {X Y Z : C} (hX : K.wire X) (hY : K.wire Y) (hZ : K.wire Z)
    (g : K.ι (X ⊗ (Y ⊗ Z)) → ℂ) (t : K.Pt) (x : K.ι X) (y : K.ι Y) (z : K.ι Z) :
    ∑ p, g p * K.rd (α_ X Y Z).hom (t, p) (t, K.pt (X ⊗ Y) Z (K.pt X Y x y) z) =
      g (K.pt X (Y ⊗ Z) x (K.pt Y Z y z)) := by
  rw [K.sum_tens]
  conv_lhs => arg 2; ext a; rw [K.sum_tens]
  simp only [K.rd_assoc_hom hX hY hZ, tens_pt, true_and, mul_ite, mul_one, mul_zero, ite_and]
  simp

/-- A product with the reading of a map on the right, at one point. -/
theorem mul_rd_pt {X Y : C} {f : X ⟶ Y} (hf : K.act f) {γ : Type} (N : Matrix γ (K.Pt × K.ι Y) ℂ) (u : γ)
    (t : K.Pt) (x : K.ι X) : (N * K.rd f) u (t, x) = ∑ p, N u (t, p) * K.rd f (t, p) (t, x) := by
  rw [Matrix.mul_apply, K.sum_pair, Finset.sum_eq_single t (fun s _ hs => Finset.sum_eq_zero fun c _ => by
    rw [K.rd_diag hf _ _ hs, mul_zero]) (by simp)]

/-- A product with the reading of a map whiskered on the right reads the map at the same point. -/
theorem mul_rd_whiskerRight_pt {X X' Y : C} (hY : K.wire Y) {f : X ⟶ X'} (hf : K.act f) {γ : Type}
    (N : Matrix γ (K.Pt × K.ι (X' ⊗ Y)) ℂ) (u : γ) (t : K.Pt) (x : K.ι X) (y : K.ι Y) :
    (N * K.rd (f ▷ Y)) u (t, K.pt X Y x y) = ∑ x', N u (t, K.pt X' Y x' y) * K.rd f (t, x') (t, x) := by
  rw [Matrix.mul_apply, K.sum_pair, Finset.sum_eq_single t (fun s _ hs => Finset.sum_eq_zero fun c _ => by
    rw [K.rd_diag (K.act_whiskerRight hY hf) _ _ hs, mul_zero]) (by simp)]
  rw [K.sum_tens]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single y (fun c _ hc => by rw [K.rd_whiskerRight hY hf]; simp [hc]) (by simp)]
  rw [K.rd_whiskerRight hY hf]
  simp

/-- **The product read at a point** (Lemma 15.17): `v` passes the first letter `w₁` of the second element by `q`;
then `m₁` multiplies at `t` and `m₂` at the points `s` reached past the output of `m₁`, weighted by the cut of the
passage of `t` through the first output letter. -/
theorem rd_pairMidMul_pt {X₁ X₂ : C} (h₁ : K.wire X₁) (h₂ : K.wire X₂)
    {q : (X₁ ⊗ X₂) ⊗ X₁ ⟶ X₁ ⊗ (X₁ ⊗ X₂)} {m₁ : X₁ ⊗ X₁ ⟶ X₁} {m₂ : X₂ ⊗ X₂ ⟶ X₂}
    (hq : K.act q) (hm₁ : K.act m₁) (hm₂ : K.act m₂) (t : K.Pt) (c : K.ι X₁) (d : K.ι X₂)
    (v : K.ι (X₁ ⊗ X₂)) (w₁ : K.ι X₁) (w₂ : K.ι X₂) :
    K.rd (pairMidMul q (𝟙 (X₁ ⊗ X₂)) m₁ m₂) (t, K.pt X₁ X₂ c d)
        (t, K.pt (X₁ ⊗ X₂) (X₁ ⊗ X₂) v (K.pt X₁ X₂ w₁ w₂)) =
      ∑ a, ∑ v₁, ∑ v₂, K.rd q (t, K.pt X₁ (X₁ ⊗ X₂) a (K.pt X₁ X₂ v₁ v₂)) (t, K.pt (X₁ ⊗ X₂) X₁ v w₁) *
        ∑ c', ∑ s, K.rd m₂ (s, d) (s, K.pt X₂ X₂ v₂ w₂) * K.passCut X₁ s t c c' *
          K.rd m₁ (t, c') (t, K.pt X₁ X₁ a v₁) := by
  have hJ := K.wire_tensor h₁ h₂
  have a1 := K.act_assoc_inv hJ h₁ h₂
  have a2 := K.act_whiskerRight h₂ hq
  have a3 := K.act_whiskerRight h₂ (K.act_assoc_inv h₁ h₁ h₂)
  have a4 := K.act_assoc_hom (K.wire_tensor h₁ h₁) h₂ h₂
  have a5 := K.act_whiskerRight (K.wire_tensor h₂ h₂) hm₁
  have a6 := K.act_whiskerLeft h₁ hm₂
  rw [pairMidMul_id_eq, K.rd_comp a1 (K.act_comp a2 (K.act_comp a3 (K.act_comp a4 (K.act_comp a5 a6)))),
    K.rd_comp a2 (K.act_comp a3 (K.act_comp a4 (K.act_comp a5 a6))),
    K.rd_comp a3 (K.act_comp a4 (K.act_comp a5 a6)), K.rd_comp a4 (K.act_comp a5 a6)]
  rw [K.mul_rd_pt a1, K.sum_rd_assoc_inv_pt hJ h₁ h₂ (fun p => _), K.mul_rd_whiskerRight_pt h₂ hq, K.sum_tens]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [K.sum_tens]
  refine Finset.sum_congr rfl fun v₁ _ => ?_
  refine Finset.sum_congr rfl fun v₂ _ => ?_
  rw [mul_comm]
  congr 1
  rw [K.mul_rd_whiskerRight_pt h₂ (K.act_assoc_inv h₁ h₁ h₂)]
  rw [K.sum_rd_assoc_inv_pt h₁ h₁ h₂ (fun p => (K.rd ((m₁ ▷ (X₂ ⊗ X₂)) ≫ (X₁ ◁ m₂)) * K.rd (α_ (X₁ ⊗ X₁) X₂ X₂).hom)
    (t, K.pt X₁ X₂ c d) (t, K.pt ((X₁ ⊗ X₁) ⊗ X₂) X₂ p w₂))]
  rw [K.mul_rd_pt a4, K.sum_rd_assoc_hom_pt (K.wire_tensor h₁ h₁) h₂ h₂ (fun p => _)]
  rw [K.rd_tensor_pt h₁ (K.wire_tensor h₂ h₂) hm₁ hm₂]

/-- **The cuts of a unitary passage sum to the identity** over the points reached. -/
theorem sum_passCut_of_unitary {X : C} (hU : K.pass X * (K.pass X)ᴴ = 1) (t : K.Pt) (c c' : K.ι X) :
    ∑ s, K.passCut X s t c c' = if c = c' then 1 else 0 := by
  have h2 : (K.pass X)ᴴ * K.pass X = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.prodComm _ _)).1 hU
  have e := congrFun (congrFun h2 (t, c)) (t, c')
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at e
  simp only [conjTranspose_apply, Prod.mk.injEq, true_and] at e
  unfold passCut
  rw [Finset.sum_comm]
  exact e

/-- **A vector fixed by the cut of the return passage is not reached at any other point** (Lemma 15.17, one position
at both ends of a letter): if the cuts of the passage of `t₀` through `X` sum to the identity over the points reached
and the cut at `t₀` itself fixes `x`, the cut at every other point annihilates `x`. -/
theorem passCut_apply_eq_zero_of_fix {X : C} (t₀ : K.Pt)
    (hiso : ∀ c c', ∑ s, K.passCut X s t₀ c c' = if c = c' then 1 else 0) (x : K.ι X → ℂ)
    (hfix : ∀ c, ∑ c', K.passCut X t₀ t₀ c c' * x c' = x c) (s : K.Pt) (hs : s ≠ t₀) (c : K.ι X) :
    ∑ c', K.passCut X s t₀ c c' * x c' = 0 := by
  set y : K.Pt → K.ι X → ℂ := fun s z => ∑ c', K.pass X (z, s) (t₀, c') * x c' with hy
  have hQ : ∀ s c, ∑ c', K.passCut X s t₀ c c' * x c' = ∑ z, star (K.pass X (z, s) (t₀, c)) * y s z := by
    intro s c
    simp only [passCut, hy, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun c' _ => by ring
  have hq : ∀ s, ∑ c, star (x c) * ∑ c', K.passCut X s t₀ c c' * x c' = ∑ z, star (y s z) * y s z := by
    intro s
    simp only [hQ, Finset.mul_sum, hy, star_sum, star_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => by ring
  have htot : ∑ s, ∑ z, star (y s z) * y s z = ∑ c, star (x c) * x c := by
    simp only [← hq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    have e : ∀ c', ∑ s, star (x c) * (K.passCut X s t₀ c c' * x c') =
        star (x c) * ((if c = c' then 1 else 0) * x c') := fun c' => by
      rw [← hiso c c', Finset.sum_mul, Finset.mul_sum]
    simp only [e]
    rw [Finset.sum_eq_single c (fun c' _ h => by simp [Ne.symm h]) (by simp)]
    simp
  have h0 : ∑ z, star (y t₀ z) * y t₀ z = ∑ c, star (x c) * x c := by
    rw [← hq t₀]
    exact Finset.sum_congr rfl fun c _ => by rw [hfix c]
  have hn : ∀ w : ℂ, star w * w = ((Complex.normSq w : ℝ) : ℂ) := fun w => by
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  simp only [hn] at htot h0
  have hreal : ∑ s, ∑ z, Complex.normSq (y s z) = ∑ z, Complex.normSq (y t₀ z) := by
    have := htot.trans h0.symm
    exact_mod_cast this
  have herase : ∑ s' ∈ Finset.univ.erase t₀, ∑ z, Complex.normSq (y s' z) = 0 := by
    have := Finset.add_sum_erase Finset.univ (fun s' => ∑ z, Complex.normSq (y s' z)) (Finset.mem_univ t₀)
    linarith
  have hs0 : ∑ z, Complex.normSq (y s z) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun s' _ => Finset.sum_nonneg fun z _ => Complex.normSq_nonneg _)).1
      herase s (Finset.mem_erase.2 ⟨hs, Finset.mem_univ s⟩)
  have hz : ∀ z, y s z = 0 := fun z => Complex.normSq_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg (fun z _ => Complex.normSq_nonneg _)).1 hs0 z (Finset.mem_univ z))
  rw [hQ]
  simp [hz]

/-- **The product read at the point `t₀` with the first output letter literal** (Lemma 15.17): when the passages
of `t₀` through `X₁` are isometric and the cut of its return fixes the outputs of `m₁` at `t₀`, the product at
`t₀` is the passage `q` at `t₀` followed by the products `m₁` and `m₂` read at `t₀`. -/
theorem rd_pairMidMul_pt_literal {X₁ X₂ : C} (h₁ : K.wire X₁) (h₂ : K.wire X₂)
    {q : (X₁ ⊗ X₂) ⊗ X₁ ⟶ X₁ ⊗ (X₁ ⊗ X₂)} {m₁ : X₁ ⊗ X₁ ⟶ X₁} {m₂ : X₂ ⊗ X₂ ⟶ X₂}
    (hq : K.act q) (hm₁ : K.act m₁) (hm₂ : K.act m₂) (t₀ : K.Pt)
    (hiso : ∀ c c', ∑ s, K.passCut X₁ s t₀ c c' = if c = c' then 1 else 0)
    (hfix : ∀ c z, ∑ c', K.passCut X₁ t₀ t₀ c c' * K.rd m₁ (t₀, c') (t₀, z) = K.rd m₁ (t₀, c) (t₀, z))
    (c : K.ι X₁) (d : K.ι X₂) (v : K.ι (X₁ ⊗ X₂)) (w₁ : K.ι X₁) (w₂ : K.ι X₂) :
    K.rd (pairMidMul q (𝟙 (X₁ ⊗ X₂)) m₁ m₂) (t₀, K.pt X₁ X₂ c d)
        (t₀, K.pt (X₁ ⊗ X₂) (X₁ ⊗ X₂) v (K.pt X₁ X₂ w₁ w₂)) =
      ∑ a, ∑ v₁, ∑ v₂, K.rd q (t₀, K.pt X₁ (X₁ ⊗ X₂) a (K.pt X₁ X₂ v₁ v₂)) (t₀, K.pt (X₁ ⊗ X₂) X₁ v w₁) *
        (K.rd m₂ (t₀, d) (t₀, K.pt X₂ X₂ v₂ w₂) * K.rd m₁ (t₀, c) (t₀, K.pt X₁ X₁ a v₁)) := by
  rw [K.rd_pairMidMul_pt h₁ h₂ hq hm₁ hm₂]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
  refine congrArg (HMul.hMul _) ?_
  rw [Finset.sum_comm]
  have e : ∀ s, ∑ c', K.rd m₂ (s, d) (s, K.pt X₂ X₂ v₂ w₂) * K.passCut X₁ s t₀ c c' *
      K.rd m₁ (t₀, c') (t₀, K.pt X₁ X₁ a v₁) = K.rd m₂ (s, d) (s, K.pt X₂ X₂ v₂ w₂) *
      ∑ c', K.passCut X₁ s t₀ c c' * K.rd m₁ (t₀, c') (t₀, K.pt X₁ X₁ a v₁) := fun s => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c' _ => by ring
  simp only [e]
  rw [Finset.sum_eq_single t₀ (fun s _ hs => by
    rw [K.passCut_apply_eq_zero_of_fix t₀ hiso (fun c' => K.rd m₁ (t₀, c') (t₀, K.pt X₁ X₁ a v₁))
      (fun c => hfix c _) s hs c, mul_zero]) (by simp), hfix]

end PtRead

end SymPlGH.Evaluation.Odd.Chains

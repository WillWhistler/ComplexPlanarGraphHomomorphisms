module

public import SymPlGH.Even.Direct.TransportOwnSquare
public import SymPlGH.Even.Direct.TransportLabel
public import SymPlGH.Even.Direct.HostPassage

/-!
# The letter transports are unitary

Section 14 (the restriction `beta_(X,M) : X (x) M -> N (x) X` is an actual unitary, since `C_X` is the
composite of the passage `u` on the rail `A` and its genuine mate on the rail `A^v`, a
unitary). The cable of a letter through `End(A)` is an isometry (`letterCable_isometry`): it is the passage on one
rail followed by its mate on the other, and the computation uses only the magic laws of the blocks (self-adjoint
blocks, orthogonal blocks in a column, rows resolving the identity). When the cable maps `y ⊗ M` into `N ⊗ y`, the
coordinates of the cable in an orthonormal basis of `N` (the letter transport) form an isometry from `y ⊗ M`
(`letterTransport_isometry`). The transport through a word, the fold of the letter transports (Section 14), is then an
isometry (`transportFold_isometry`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Record.Direct
open scoped BigOperators Matrix

variable {K : Type} [Field K] [StarRing K] {q d : ℕ} {h : ℕ → ℕ → ℕ → ℕ → K}

/-- For `k < n`, summing `f c` over `c : Fin n` with `c = k` gives `f k`. -/
theorem sum_ite_eq_fin {n : ℕ} (k : ℕ) (hk : k < n) (f : ℕ → K) :
    ∑ c : Fin n, (if c.val = k then f c.val else 0) = f k := by
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro c _ hc
    have : c.val ≠ k := fun e => hc (Fin.ext e)
    simp [this]
  · simp

/-- **The kernel of the cable isometry**: for the blocks of a passage with the magic laws,
`Σ_{u,v,j} (Σ_c h_{b₂ v}(c, j) h_{a₂ u}(b', c)) (Σ_{c'} h_{b₁ v}(j, c') h_{a₁ u}(c', b)) = [a₂ = a₁][b₂ = b₁][b' = b]`. -/
theorem cable_kernel
    (col : ∀ j k i, j < q → k < q → i < q → ∀ a b, a < d → b < d →
      ∑ c : Fin d, h j i a c * h k i c b = if j = k then h j i a b else 0)
    (row : ∀ j, j < q → ∀ a b, a < d → b < d → ∑ i : Fin q, h j i.val a b = if a = b then 1 else 0)
    (a₁ b₁ a₂ b₂ : Fin q) {b b' : ℕ} (hb : b < d) (hb' : b' < d) :
    ∑ u : Fin q, ∑ v : Fin q, ∑ j : Fin d,
        (∑ c : Fin d, h b₂.val v.val c.val j.val * h a₂.val u.val b' c.val) *
          (∑ c' : Fin d, h b₁.val v.val j.val c'.val * h a₁.val u.val c'.val b) =
      if a₂ = a₁ ∧ b₂ = b₁ ∧ b' = b then 1 else 0 := by
  -- the contraction over `j`
  have stepJ : ∀ (u v : Fin q) (c c' : Fin d), ∑ j : Fin d, h b₂.val v.val c.val j.val * h b₁.val v.val j.val c'.val =
      if b₂ = b₁ then h b₂.val v.val c.val c'.val else 0 := by
    intro u v c c'
    rw [col b₂.val b₁.val v.val b₂.isLt b₁.isLt v.isLt c.val c'.val c.isLt c'.isLt]
    by_cases e : b₂ = b₁
    · simp [e]
    · have : b₂.val ≠ b₁.val := fun h' => e (Fin.ext h')
      simp [e, this]
  have expand : ∀ (u v : Fin q), ∑ j : Fin d,
      (∑ c : Fin d, h b₂.val v.val c.val j.val * h a₂.val u.val b' c.val) *
        (∑ c' : Fin d, h b₁.val v.val j.val c'.val * h a₁.val u.val c'.val b) =
      ∑ c : Fin d, ∑ c' : Fin d, h a₂.val u.val b' c.val * h a₁.val u.val c'.val b *
        (if b₂ = b₁ then h b₂.val v.val c.val c'.val else 0) := by
    intro u v
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_mul_sum _ _ _ _]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [← stepJ u v c c', Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [expand]
  by_cases eb : b₂ = b₁
  · subst eb
    simp only [ite_true]
    -- the contraction over `v`
    have stepV : ∀ (u : Fin q), ∑ v : Fin q, ∑ c : Fin d, ∑ c' : Fin d,
        h a₂.val u.val b' c.val * h a₁.val u.val c'.val b * h b₂.val v.val c.val c'.val =
        ∑ c : Fin d, h a₂.val u.val b' c.val * h a₁.val u.val c.val b := by
      intro u
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      have e : ∀ c' : Fin d, ∑ v : Fin q, h a₂.val u.val b' c.val * h a₁.val u.val c'.val b *
          h b₂.val v.val c.val c'.val =
          h a₂.val u.val b' c.val * h a₁.val u.val c'.val b * (if c.val = c'.val then 1 else 0) := by
        intro c'
        rw [← row b₂.val b₂.isLt c.val c'.val c.isLt c'.isLt, Finset.mul_sum]
      simp only [e, mul_ite, mul_one, mul_zero, Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [stepV]
    -- the contraction over `u`
    have stepU : ∑ u : Fin q, ∑ c : Fin d, h a₂.val u.val b' c.val * h a₁.val u.val c.val b =
        if a₂ = a₁ then (if b' = b then 1 else 0) else 0 := by
      have e : ∀ u : Fin q, ∑ c : Fin d, h a₂.val u.val b' c.val * h a₁.val u.val c.val b =
          if a₂.val = a₁.val then h a₂.val u.val b' b else 0 :=
        fun u => col a₂.val a₁.val u.val a₂.isLt a₁.isLt u.isLt b' b hb' hb
      simp only [e]
      by_cases ea : a₂ = a₁
      · subst ea
        simp only [ite_true]
        exact row a₂.val a₂.isLt b' b hb' hb
      · have : a₂.val ≠ a₁.val := fun h' => ea (Fin.ext h')
        simp [ea, this]
    rw [stepU]
    by_cases ea : a₂ = a₁ <;> by_cases e' : b' = b <;> simp [ea, e']
  · simp [eb]

/-- **The matrix of the cable**: rows `(u, v, j)` (the two rails and the letter), columns `(a, b'')` (an entry of
`End(A)`). -/
def cableMat (q d : ℕ) (h : ℕ → ℕ → ℕ → ℕ → K) (b : ℕ) : Matrix (Fin q × Fin q × Fin d) (Fin q × Fin q) K :=
  fun r p => ∑ c : Fin d, h p.2.val r.2.1.val r.2.2.val c.val * h p.1.val r.1.val c.val b

/-- The letter cable entry is an entry of the cable matrix applied to the vector of `X`. -/
theorem letterCable_eq_mulVec (b : ℕ) (X : ℕ → ℕ → K) (u v : Fin q) (j : Fin d) :
    TransportLabel.letterCable q d h b X u.val v.val j.val =
      (cableMat q d h b *ᵥ fun p => X p.1.val p.2.val) (u, v, j) := by
  simp only [TransportLabel.letterCable, cableMat, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- **The columns of the cable are orthonormal** (the kernel of the cable isometry). -/
theorem cableMat_conjTranspose_mul (sa : ∀ j i a b, star (h j i a b) = h j i b a)
    (col : ∀ j k i, j < q → k < q → i < q → ∀ a b, a < d → b < d →
      ∑ c : Fin d, h j i a c * h k i c b = if j = k then h j i a b else 0)
    (row : ∀ j, j < q → ∀ a b, a < d → b < d → ∑ i : Fin q, h j i.val a b = if a = b then 1 else 0)
    {b b' : ℕ} (hb : b < d) (hb' : b' < d) :
    (cableMat q d h b')ᴴ * cableMat q d h b = if b' = b then 1 else 0 := by
  ext p₂ p₁
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_congr rfl fun u _ => Fintype.sum_prod_type _]
  have e : ∀ (u v : Fin q) (j : Fin d), (cableMat q d h b')ᴴ p₂ (u, v, j) * cableMat q d h b (u, v, j) p₁ =
      (∑ c : Fin d, h p₂.2.val v.val c.val j.val * h p₂.1.val u.val b' c.val) *
        (∑ c' : Fin d, h p₁.2.val v.val j.val c'.val * h p₁.1.val u.val c'.val b) := by
    intro u v j
    simp only [Matrix.conjTranspose_apply, cableMat, star_sum, star_mul', sa]
  simp only [e]
  rw [cable_kernel col row p₁.1 p₁.2 p₂.1 p₂.2 hb hb']
  by_cases e' : b' = b
  · subst e'
    simp only [ite_true, and_true, Matrix.one_apply]
    by_cases ep : p₂ = p₁
    · subst ep; simp
    · have : ¬ (p₂.1 = p₁.1 ∧ p₂.2 = p₁.2) := fun h' => ep (Prod.ext h'.1 h'.2)
      simp [ep, this]
  · simp [e']

/-- **The cable of a letter is an isometry** (Section 14). -/
theorem letterCable_isometry (sa : ∀ j i a b, star (h j i a b) = h j i b a)
    (col : ∀ j k i, j < q → k < q → i < q → ∀ a b, a < d → b < d →
      ∑ c : Fin d, h j i a c * h k i c b = if j = k then h j i a b else 0)
    (row : ∀ j, j < q → ∀ a b, a < d → b < d → ∑ i : Fin q, h j i.val a b = if a = b then 1 else 0)
    {b b' : ℕ} (hb : b < d) (hb' : b' < d) (X X' : ℕ → ℕ → K) :
    ∑ u : Fin q, ∑ v : Fin q, ∑ j : Fin d,
        star (TransportLabel.letterCable q d h b' X' u.val v.val j.val) *
          TransportLabel.letterCable q d h b X u.val v.val j.val =
      if b' = b then ∑ a : Fin q, ∑ c : Fin q, star (X' a.val c.val) * X a.val c.val else 0 := by
  simp only [letterCable_eq_mulVec]
  set x : Fin q × Fin q → K := fun p => X p.1.val p.2.val
  set x' : Fin q × Fin q → K := fun p => X' p.1.val p.2.val
  have e : ∑ u : Fin q, ∑ v : Fin q, ∑ j : Fin d, star ((cableMat q d h b' *ᵥ x') (u, v, j)) *
      (cableMat q d h b *ᵥ x) (u, v, j) = star (cableMat q d h b' *ᵥ x') ⬝ᵥ (cableMat q d h b *ᵥ x) := by
    simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply]
  rw [e, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    cableMat_conjTranspose_mul sa col row hb hb']
  by_cases e' : b' = b
  · simp only [e', ite_true, Matrix.vecMul_one]
    simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, x, x']
  · simp only [e', ite_false, Matrix.vecMul_zero, zero_dotProduct]

/-- **The letter transport is an isometry** (Section 14): when the cable of `e_b ⊗ M_a` is read back by the
coordinates of the transported current (the range of the cable), the transport `β(n, j; b, a)` has orthonormal
columns. -/
theorem letterTransport_isometry (sa : ∀ j i a b, star (h j i a b) = h j i b a)
    (col : ∀ j k i, j < q → k < q → i < q → ∀ a b, a < d → b < d →
      ∑ c : Fin d, h j i a c * h k i c b = if j = k then h j i a b else 0)
    (row : ∀ j, j < q → ∀ a b, a < d → b < d → ∑ i : Fin q, h j i.val a b = if a = b then 1 else 0)
    {m m' : ℕ} (Mc Nc : ℕ → ℕ → ℕ → K)
    (orthoM : ∀ a a', a < m → a' < m →
      ∑ u : Fin q, ∑ v : Fin q, star (Mc a' u.val v.val) * Mc a u.val v.val = if a' = a then 1 else 0)
    (rangeFwd : ∀ b a u v j, b < d → a < m → u < q → v < q → j < d →
      ∑ n : Fin m', Nc n.val u v * TransportLabel.letterTransport q d h Mc Nc n.val j b a =
        TransportLabel.letterCable q d h b (Mc a) u v j)
    {b b' a a' : ℕ} (hb : b < d) (hb' : b' < d) (ha : a < m) (ha' : a' < m) :
    ∑ n : Fin m', ∑ j : Fin d, star (TransportLabel.letterTransport q d h Mc Nc n.val j.val b' a') *
        TransportLabel.letterTransport q d h Mc Nc n.val j.val b a =
      if b' = b ∧ a' = a then 1 else 0 := by
  have step : ∀ j : Fin d, ∑ n : Fin m', star (TransportLabel.letterTransport q d h Mc Nc n.val j.val b' a') *
      TransportLabel.letterTransport q d h Mc Nc n.val j.val b a =
      ∑ u : Fin q, ∑ v : Fin q, star (TransportLabel.letterCable q d h b' (Mc a') u.val v.val j.val) *
        TransportLabel.letterCable q d h b (Mc a) u.val v.val j.val := by
    intro j
    have hβ : ∀ n : Fin m', TransportLabel.letterTransport q d h Mc Nc n.val j.val b a =
        ∑ u : Fin q, ∑ v : Fin q, star (Nc n.val u.val v.val) *
          TransportLabel.letterCable q d h b (Mc a) u.val v.val j.val := fun n => rfl
    have hr : ∀ u v : Fin q, star (TransportLabel.letterCable q d h b' (Mc a') u.val v.val j.val) =
        ∑ n : Fin m', star (TransportLabel.letterTransport q d h Mc Nc n.val j.val b' a') * star (Nc n.val u.val v.val) := by
      intro u v
      rw [← rangeFwd b' a' u.val v.val j.val hb' ha' u.isLt v.isLt j.isLt, star_sum]
      exact Finset.sum_congr rfl fun n _ => by rw [star_mul', mul_comm]
    simp only [hβ, hr, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun n _ => by ring
  rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => step j]
  have reorder : ∑ j : Fin d, ∑ u : Fin q, ∑ v : Fin q,
      star (TransportLabel.letterCable q d h b' (Mc a') u.val v.val j.val) *
        TransportLabel.letterCable q d h b (Mc a) u.val v.val j.val =
      ∑ u : Fin q, ∑ v : Fin q, ∑ j : Fin d,
        star (TransportLabel.letterCable q d h b' (Mc a') u.val v.val j.val) *
          TransportLabel.letterCable q d h b (Mc a) u.val v.val j.val := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
  rw [reorder, letterCable_isometry sa col row hb hb' (Mc a) (Mc a')]
  by_cases e : b' = b
  · simp only [e, ite_true, true_and]
    exact orthoM a a' ha ha'
  · simp [e]

section Fold

variable (dim : ℕ → ℕ) (tr : Letter → ℕ → ℕ) (β : Letter → ℕ → ℕ → ℕ → ℕ → ℕ → K)

/-- Summing a conditional delta against `S` gives `S m₀` under the condition and zero otherwise. -/
theorem sum_delta_mul {n : ℕ} (p : Prop) [Decidable p] (m₀ : Fin n) (S : Fin n → K) :
    ∑ m₁ : Fin n, (if p ∧ m₀.val = m₁.val then (1 : K) else 0) * S m₁ = if p then S m₀ else 0 := by
  by_cases hp : p
  · simp only [hp, true_and, ite_mul, one_mul, zero_mul, Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · simp [hp]

/-- **The inner product of two composites through one more letter**: for `F = Σ_m A(n, c, m) P(m, -)` and
`F' = Σ_m A'(n, c, m) P'(m, -)`, `Σ_{n, c, o} conj F'(o) F(o) = Σ_{m₀, m₁} ⟨A'_{m₀}, A_{m₁}⟩ ⟨P'_{m₀}, P_{m₁}⟩`. -/
theorem inner_through_letter {N C M₀ : Type} [Fintype N] [Fintype C] [Fintype M₀] (X : Word)
    (A A' : N → C → M₀ → K) (P P' : M₀ → List ℕ → K) :
    ∑ n : N, ∑ c : C, sumOver dim X (fun o => star (∑ m : M₀, A' n c m * P' m o) * ∑ m : M₀, A n c m * P m o) =
      ∑ m₀ : M₀, ∑ m₁ : M₀, (∑ n : N, ∑ c : C, star (A' n c m₀) * A n c m₁) *
        sumOver dim X (fun o => star (P' m₀ o) * P m₁ o) := by
  have e : ∀ n c o, star (∑ m : M₀, A' n c m * P' m o) * ∑ m : M₀, A n c m * P m o =
      ∑ m₀ : M₀, ∑ m₁ : M₀, (star (A' n c m₀) * A n c m₁) * (star (P' m₀ o) * P m₁ o) := by
    intro n c o
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m₀ _ => Finset.sum_congr rfl fun m₁ _ => ?_
    rw [star_mul']
    ring
  simp only [e, sumOver_finsetSum, sumOver_mul_left, Finset.sum_mul]
  exact TransportLabel.sum_comm_22 _

/-- **The transport through a word is an isometry** (Section 14): the fold of letter transports with orthonormal
columns has orthonormal columns. -/
theorem transportFold_isometry (S L : Set ℕ) (closed : ∀ y M, M ∈ S → tr y M ∈ S)
    (iso : ∀ y : Letter, y.1 ∈ L → ∀ M ∈ S, ∀ b b' a a', b < dim y.1 → b' < dim y.1 → a < dim M → a' < dim M →
      ∑ n : Fin (dim (tr y M)), ∑ j : Fin (dim y.1), star (β y M n.val j.val b' a') * β y M n.val j.val b a =
        if b' = b ∧ a' = a then 1 else 0) :
    ∀ (X : Word) (M : ℕ), (∀ y ∈ X, y.1 ∈ L) → M ∈ S → ∀ (x x' : List ℕ), Valid dim X x → Valid dim X x' →
      ∀ a a', a < dim M → a' < dim M →
      ∑ n : Fin (dim (trW tr X M)), sumOver dim X (fun o =>
          star (TransportLabel.transportFold dim tr β X M (n.val :: o) (x' ++ [a'])) *
            TransportLabel.transportFold dim tr β X M (n.val :: o) (x ++ [a])) =
        if x' = x ∧ a' = a then 1 else 0
  | [], M, _, _, x, x', vx, vx', a, a', ha, ha' => by
    cases vx; cases vx'
    simp only [sumOver, List.nil_append, TransportLabel.transportFold_nil, trW, true_and]
    simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
    exact sum_ite_eq_fin a' ha' (fun m => if m = a then 1 else 0)
  | y :: X, M, hX, hM, x, x', vx, vx', a, a', ha, ha' => by
    obtain ⟨b, xr, rfl⟩ : ∃ b r, x = b :: r := by
      cases vx with
      | cons _ _ => exact ⟨_, _, rfl⟩
    obtain ⟨b', xr', rfl⟩ : ∃ b r, x' = b :: r := by
      cases vx' with
      | cons _ _ => exact ⟨_, _, rfl⟩
    obtain ⟨hb, vxr⟩ := List.forall₂_cons.mp vx
    obtain ⟨hb', vxr'⟩ := List.forall₂_cons.mp vx'
    have hN := TransportLabel.trW_mem tr S closed X M hM
    have ih := transportFold_isometry S L closed iso X M (fun z hz => hX z (List.mem_cons_of_mem y hz)) hM xr xr'
      vxr vxr' a a' ha ha'
    have hy := hX y List.mem_cons_self
    simp only [sumOver, List.cons_append, TransportLabel.transportFold_cons, trW]
    refine (inner_through_letter (N := Fin (dim (trW tr (y :: X) M))) (C := Fin (dim y.1))
      (M₀ := Fin (dim (trW tr X M))) dim X (fun n c m => β y (trW tr X M) n.val c.val b m.val)
      (fun n c m => β y (trW tr X M) n.val c.val b' m.val)
      (fun m o => TransportLabel.transportFold dim tr β X M (m.val :: o) (xr ++ [a]))
      (fun m o => TransportLabel.transportFold dim tr β X M (m.val :: o) (xr' ++ [a']))).trans ?_
    have hc : ∀ m₀ m₁ : Fin (dim (trW tr X M)),
        ∑ n : Fin (dim (trW tr (y :: X) M)), ∑ c : Fin (dim y.1),
          star (β y (trW tr X M) n.val c.val b' m₀.val) * β y (trW tr X M) n.val c.val b m₁.val =
        if b' = b ∧ m₀.val = m₁.val then 1 else 0 :=
      fun m₀ m₁ => iso y hy _ hN b b' m₁.val m₀.val hb hb' m₁.isLt m₀.isLt
    simp only [hc, sum_delta_mul]
    by_cases e : b' = b
    · subst e
      simp only [ite_true]
      rw [ih]
      simp
    · simp [e]

end Fold

end SymPlGH.Decision.Even.Exist

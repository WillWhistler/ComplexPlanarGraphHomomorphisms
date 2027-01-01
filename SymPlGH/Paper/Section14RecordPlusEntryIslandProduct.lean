module

public import SymPlGH.Paper.Section14RecordPlusEntryUnitCalculus
public import SymPlGH.Even.Direct.Compile.CompileCalculus

/-!
# The product step of the island comparison (Lemma 14.37, Section 14.10)

A map `G : Aᵛ → U` **wrapped in a rail** `J : Aᵛ U A → U` is `(1_{Aᵛ} ⊗ G ⊗ 1_A) ; J` (`wrapE`). The split of the
enlarged COPY followed by two maps wrapped in their rails has the half of the identification of the dual colour wire
with the colour wire, then COPY, then the two maps side by side, wrapped in the rail of the joined string
(`halfU_product_step`): the rail of the joined string is the two rails joined by the coevaluation, which the split
puts between the two legs, and the coevaluation passes the reference.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (idxList)
open scoped BigOperators Kronecker

variable {n : ℕ} {S : CouponSignature n}

/-- **A map wrapped in a rail**: `(1_{Aᵛ} ⊗ G ⊗ 1_A) ; J`. -/
def wrapE (aV a : Fin n) {U : List (Fin n)} (J : Expr S ([aV] ++ (U ++ [a])) U) (G : Expr S [aV] U) :
    Expr S ([aV] ++ ([aV] ++ [a])) U :=
  Expr.comp (Expr.tensor (Expr.id [aV]) (Expr.tensor G (Expr.id [a]))) J

/-- The marks of a map wrapped in a rail, from those of the map. -/
def wrapMarks (aV a : Fin n) {U : List (Fin n)} (G : Expr S [aV] U) (pG : List ℕ) : List ℕ :=
  (([] : List ℕ).map (· + 1) ++ (pG.map (· + 1) ++ ([] : List ℕ).map (· + (1 + Expr.arity G))).map
    (· + (1 + Expr.arity (Expr.id (S := S) [aV])))).map (· + 1) ++
    ([] : List ℕ).map (· + (1 + Expr.arity (Expr.tensor (Expr.id (S := S) [aV]) (Expr.tensor G (Expr.id [a])))))

theorem appendEquiv_single_apply {dim : Fin n → ℕ} (b : Fin n) (w : List (Fin n)) (v : Fin (dim b))
    (r : WordIdx dim w) : appendEquiv dim [b] w (v, r) = ((v, ()), r) := rfl

theorem appendEquiv_three_apply {dim : Fin n → ℕ} (b₁ b₂ b₃ : Fin n) (w : List (Fin n)) (v₁ : Fin (dim b₁))
    (v₂ : Fin (dim b₂)) (v₃ : Fin (dim b₃)) (r : WordIdx dim w) :
    appendEquiv dim [b₁, b₂, b₃] w (v₁, (v₂, (v₃, r))) = ((v₁, (v₂, (v₃, ()))), r) := rfl

theorem sum_wordIdx_cons {K : Type} [AddCommMonoid K] {dim : Fin n → ℕ} (b : Fin n) (w : List (Fin n))
    (f : WordIdx dim (b :: w) → K) : ∑ x, f x = ∑ v, ∑ r, f (v, r) :=
  Fintype.sum_prod_type f

theorem sum_wordIdx_nil {K : Type} [AddCommMonoid K] {dim : Fin n → ℕ} (f : WordIdx dim [] → K) :
    ∑ x, f x = f () :=
  Fintype.sum_unique f

section Step

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable {A : RegAlgebra Λ 𝕜} {dim : Fin n → ℕ} {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
  {Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜} {readers : Fin n → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜}
  {code : G ↪ Fin d} {hr : ∀ a, readers a ≤ d}

/-- **The half of a map wrapped in a rail**: the value of the rail after the chain of the inverse passage of `Aᵛ`,
the half of the map and the inverse passage of `A`. -/
theorem halfU_wrapE (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (ρ : H)
    (aV a : Fin n) {U : List (Fin n)} {J : Expr S ([aV] ++ (U ++ [a])) U} (hJ : PlainAt dim σ P mat J)
    (Gm : Expr S [aV] U) {pG : List ℕ} (y : List (Fin d)) (bG : ∀ p ∈ pG, p < Expr.arity Gm)
    (ly : y.length = pG.length) (i : Λ) (o : WordIdx dim U) (z : WordIdx dim ([aV] ++ ([aV] ++ [a]))) (j : Λ) :
    halfU A dim σ P mat Pi readers Θ code hr ρ (wrapE aV a J Gm) (wrapMarks aV a Gm pG) y (i, o) (z, j) =
      ∑ x : WordIdx dim ([aV] ++ (U ++ [a])), Expr.value dim mat J o x *
        ∑ s, ∑ t, (wordPassageAt σ P [aV] (leftLift σ [aV] (leftLift σ (U ++ [a]) ρ))).cinv
            (i, (appendEquiv dim [aV] (U ++ [a]) x).1) ((appendEquiv dim [aV] ([aV] ++ [a]) z).1, s) *
          (halfU A dim σ P mat Pi readers Θ code hr (leftLift σ [a] ρ) Gm pG y
              (s, (appendEquiv dim U [a] (appendEquiv dim [aV] (U ++ [a]) x).2).1)
              ((appendEquiv dim [aV] [a] (appendEquiv dim [aV] ([aV] ++ [a]) z).2).1, t) *
            (wordPassageAt σ P [a] (leftLift σ [a] ρ)).cinv
              (t, (appendEquiv dim U [a] (appendEquiv dim [aV] (U ++ [a]) x).2).2)
              ((appendEquiv dim [aV] [a] (appendEquiv dim [aV] ([aV] ++ [a]) z).2).2, j)) :=
  halfU_wrap complete readers_complete ρ [aV] [a] Gm hJ y bG ly i o z j

end Step

section Core

theorem sum_three_pull {K : Type} [CommRing K] {α : Type} [Fintype α] (Y : α → α → K) (D : α → α → α → K)
    (q : α → K) : ∑ c₀, (∑ e₁, ∑ e₂, Y e₁ e₂ * D e₁ e₂ c₀) * q c₀ = ∑ e₁, ∑ e₂, Y e₁ e₂ * ∑ c₀, D e₁ e₂ c₀ * q c₀ := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e₂ _ => Finset.sum_congr rfl fun c₀ _ => by ring

variable {K : Type} [CommRing K] {Λ Tv Ta Ia Ib : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Tv] [DecidableEq Tv]
  [Fintype Ta] [DecidableEq Ta] [Fintype Ia] [Fintype Ib]

/-- **The product step on index functions**: the split of the enlarged COPY (the left rail to the first leg, the right
rail to the second, the inner rails joined, COPY on the strands) after two wrapped halves is the identification and
COPY after the contraction of the two halves, between the outer passages, the inner rails joined: the inner passages
contracted at the joined rails are the identity of the reference (`bond`), and the identifications of the two copies
of the strand are the identification followed by COPY (`vcopy`). -/
theorem product_reorder {K : Type} [CommRing K] {Λ Tv Ta : Type} [Fintype Λ] [Fintype Tv] [Fintype Ta]
    (e : Ta → Tv) (copy' : Tv → Tv → K) (Af : Λ → Λ → Tv → K) (Bf : Λ → Λ → Tv → K) (Xf : Λ → Ta → Λ → K)
    (Yf : Λ → Tv → Λ → K) (Cz Cw : Λ → K) :
    (∑ m₂, ∑ m₃, ∑ m₅, copy' m₂ m₅ * ∑ s, (∑ s₁, ∑ t₁, Cz s₁ * (Af s₁ t₁ m₂ * Xf t₁ m₃ s)) *
        (∑ s₂, ∑ t₂, Yf s (e m₃) s₂ * (Bf s₂ t₂ m₅ * Cw t₂))) =
      ∑ s₁, ∑ t₁, ∑ s₂, ∑ t₂, ∑ m₂, ∑ m₅, Cz s₁ * Af s₁ t₁ m₂ * copy' m₂ m₅ * Bf s₂ t₂ m₅ * Cw t₂ *
        (∑ m₃, ∑ s, Xf t₁ m₃ s * Yf s (e m₃) s₂) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, x0]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x0, 2, x1, 2, x2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x0, 2, x1, 2, x2, 2, x3]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x0, 2, x1, 2, x2, 2, x3, 2, x4]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x0, 2, x1, 2, x2, 2, x3, 2, x4, 2, x5]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x0, 2, x1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x0, 2, x1, 2, x2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x0, 2, x1, 2, x2, 2, x3]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x0, 2, x1, 2, x2, 2, x3, 2, x4]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x0]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x0, 2, x1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x0, 2, x1, 2, x2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x0, 2, x1, 2, x2, 2, x3]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, x0]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x0, 2, x1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x0, 2, x1, 2, x2]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x0]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x0, 2, x1]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, x0]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem product_core (Cv Cv' : Matrix (Λ × Tv) (Tv × Λ) K) (Ca Ca' : Matrix (Λ × Ta) (Ta × Λ) K)
    (Ha : Matrix (Λ × Ia) (Ta × Λ) K) (Hb : Matrix (Λ × Ib) (Ta × Λ) K) (cpM : Matrix Ta Tv K)
    (dupM : Matrix (Ta × Ta) Ta K) (copy : Tv → Tv → Tv → K) (e : Ta ≃ Tv)
    (bond : ∀ t s₂ k k', ∑ m, ∑ s, Ca' (t, k) (m, s) * Cv' (s, k') (e m, s₂) = if t = s₂ ∧ e k = k' then 1 else 0)
    (vcopy : ∀ c c₁ c₂, ∑ m₁, ∑ m₂, cpM c₁ m₁ * cpM c₂ m₂ * copy c m₁ m₂ = ∑ c', dupM (c₁, c₂) c' * cpM c' c)
    (i : Λ) (xv : Tv) (xu : Ia) (xa : Ta) (xv' : Tv) (xu' : Ib) (xa' : Ta) (z c : Tv) (xx : Ta) (j : Λ) :
    (∑ m₂, ∑ m₃, ∑ m₅, copy c m₂ m₅ * ∑ s,
        (∑ s₁, ∑ t₁, Cv (i, xv) (z, s₁) * ((∑ c', Ha (s₁, xu) (c', t₁) * cpM c' m₂) * Ca' (t₁, xa) (m₃, s))) *
        (∑ s₂, ∑ t₂, Cv' (s, xv') (e m₃, s₂) * ((∑ c'', Hb (s₂, xu') (c'', t₂) * cpM c'' m₅) * Ca (t₂, xa') (xx, j)))) =
      (if e xa = xv' then 1 else 0) * ∑ s, ∑ t, Cv (i, xv) (z, s) *
        ((∑ c', (∑ e₁, ∑ e₂, (∑ r, Ha (s, xu) (e₁, r) * Hb (r, xu') (e₂, t)) * dupM (e₁, e₂) c') * cpM c' c) *
          Ca (t, xa') (xx, j)) := by
  -- the joined inner rails, contracted
  have hB : ∀ t₁ s₂, ∑ m₃, ∑ s, Ca' (t₁, xa) (m₃, s) * Cv' (s, xv') (e m₃, s₂) =
      if t₁ = s₂ ∧ e xa = xv' then 1 else 0 := fun t₁ s₂ => bond t₁ s₂ xa xv'
  calc _ = ∑ s₁, ∑ t₁, ∑ s₂, ∑ t₂, ∑ m₂, ∑ m₅, Cv (i, xv) (z, s₁) * (∑ c', Ha (s₁, xu) (c', t₁) * cpM c' m₂) *
          copy c m₂ m₅ * (∑ c'', Hb (s₂, xu') (c'', t₂) * cpM c'' m₅) * Ca (t₂, xa') (xx, j) *
          (∑ m₃, ∑ s, Ca' (t₁, xa) (m₃, s) * Cv' (s, xv') (e m₃, s₂)) :=
        product_reorder e (copy c) (fun s₁ t₁ m₂ => ∑ c', Ha (s₁, xu) (c', t₁) * cpM c' m₂)
          (fun s₂ t₂ m₅ => ∑ c'', Hb (s₂, xu') (c'', t₂) * cpM c'' m₅) (fun t₁ m₃ s => Ca' (t₁, xa) (m₃, s))
          (fun s m s₂ => Cv' (s, xv') (m, s₂)) (fun s₁ => Cv (i, xv) (z, s₁)) (fun t₂ => Ca (t₂, xa') (xx, j))
    _ = _ := by
        simp only [hB, ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        split_ifs with hE
        swap
        · simp
        rw [one_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hv : ∀ c' : Ta, ∀ c'' : Ta, ∑ c₀, dupM (c', c'') c₀ * cpM c₀ c =
            ∑ m₁, ∑ m₂, cpM c' m₁ * cpM c'' m₂ * copy c m₁ m₂ := fun c' c'' => (vcopy c c' c'').symm
        rw [sum_three_pull]
        simp only [hv, Finset.mul_sum, Finset.sum_mul]
        conv_lhs => enter [2, x0, 2, x1, 2, x2]; rw [Finset.sum_comm]
        conv_lhs => enter [2, x0, 2, x1]; rw [Finset.sum_comm]
        conv_lhs => enter [2, x0]; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        conv_lhs => enter [2, x0, 2, x1, 2, x2]; rw [Finset.sum_comm]
        conv_lhs => enter [2, x0, 2, x1]; rw [Finset.sum_comm]
        conv_lhs => enter [2, x0]; rw [Finset.sum_comm]
        conv_lhs => enter [2, x0, 2, x1]; rw [Finset.sum_comm]
        conv_lhs => enter [2, x0, 2, x1, 2, x2]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `product_core` in the arrangement of the expanded halves. -/
theorem product_core' (Cv Cv' : Matrix (Λ × Tv) (Tv × Λ) K) (Ca Ca' : Matrix (Λ × Ta) (Ta × Λ) K)
    (Ha : Matrix (Λ × Ia) (Ta × Λ) K) (Hb : Matrix (Λ × Ib) (Ta × Λ) K) (cpM : Matrix Ta Tv K)
    (dupM : Matrix (Ta × Ta) Ta K) (copy : Tv → Tv → Tv → K) (e : Ta ≃ Tv)
    (bond : ∀ t s₂ k k', ∑ m, ∑ s, Ca' (t, k) (m, s) * Cv' (s, k') (e m, s₂) = if t = s₂ ∧ e k = k' then 1 else 0)
    (vcopy : ∀ c c₁ c₂, ∑ m₁, ∑ m₂, cpM c₁ m₁ * cpM c₂ m₂ * copy c m₁ m₂ = ∑ c', dupM (c₁, c₂) c' * cpM c' c)
    (i : Λ) (xv : Tv) (xu : Ia) (xa : Ta) (xv' : Tv) (xu' : Ib) (xa' : Ta) (z c : Tv) (xx : Ta) (j : Λ) :
    (∑ m₂, ∑ m₃, ∑ m₅, (∑ s,
        (∑ s₁, ∑ t₁, Cv (i, xv) (z, s₁) * ((∑ c', Ha (s₁, xu) (c', t₁) * cpM c' m₂) * Ca' (t₁, xa) (m₃, s))) *
        (∑ s₂, ∑ t₂, Cv' (s, xv') (e m₃, s₂) * ((∑ c'', Hb (s₂, xu') (c'', t₂) * cpM c'' m₅) * Ca (t₂, xa') (xx, j))))
        * copy c m₂ m₅) =
      if e xa = xv' then ∑ s, ∑ t, Cv (i, xv) (z, s) *
        ((∑ c', (∑ e₁, ∑ e₂, (∑ r, Ha (s, xu) (e₁, r) * Hb (r, xu') (e₂, t)) * dupM (e₁, e₂) c') * cpM c' c) *
          Ca (t, xa') (xx, j)) else 0 := by
  have h := product_core Cv Cv' Ca Ca' Ha Hb cpM dupM copy e bond vcopy i xv xu xa xv' xu' xa' z c xx j
  simp only [mul_comm _ (copy c _ _)]
  rw [h]
  split_ifs <;> simp

/-- `product_core` with the six coordinates of the split read off any index set in bijection with them, and the two
coordinates of COPY read off any index set in bijection with them. -/
theorem product_core_gen {Mα Bα : Type} [Fintype Mα] [Fintype Bα] (Cv Cv' : Matrix (Λ × Tv) (Tv × Λ) K)
    (Ca Ca' : Matrix (Λ × Ta) (Ta × Λ) K)
    (Ha : Matrix (Λ × Ia) (Ta × Λ) K) (Hb : Matrix (Λ × Ib) (Ta × Λ) K) (cpM : Matrix Ta Tv K)
    (dupB : Bα → Ta → K) (r₁ r₂ : Bα → Ta) (hr : Function.Bijective fun b => (r₁ b, r₂ b))
    (copy : Tv → Tv → Tv → K) (e : Ta ≃ Tv)
    (q₁ q₂ q₄ q₅ : Mα → Tv) (q₃ q₆ : Mα → Ta)
    (hq : Function.Bijective fun m => ((q₁ m, (q₂ m, q₃ m)), (q₄ m, (q₅ m, q₆ m))))
    (bond : ∀ t s₂ k k', ∑ m, ∑ s, Ca' (t, k) (m, s) * Cv' (s, k') (e m, s₂) = if t = s₂ ∧ e k = k' then 1 else 0)
    (vcopy : ∀ b c, ∑ m₁, ∑ m₂, cpM (r₁ b) m₁ * cpM (r₂ b) m₂ * copy c m₁ m₂ = ∑ c', dupB b c' * cpM c' c)
    (i : Λ) (xv : Tv) (xu : Ia) (xa : Ta) (xv' : Tv) (xu' : Ib) (xa' : Ta) (z c : Tv) (xx : Ta) (j : Λ) :
    (∑ m, (∑ s,
        (∑ s₁, ∑ t₁, Cv (i, xv) (q₁ m, s₁) * ((∑ c', Ha (s₁, xu) (c', t₁) * cpM c' (q₂ m)) * Ca' (t₁, xa) (q₃ m, s))) *
        (∑ s₂, ∑ t₂, Cv' (s, xv') (q₄ m, s₂) * ((∑ c'', Hb (s₂, xu') (c'', t₂) * cpM c'' (q₅ m)) *
          Ca (t₂, xa') (q₆ m, j)))) *
        ((if q₁ m = z ∧ e (q₃ m) = q₄ m ∧ q₆ m = xx then 1 else 0) * copy c (q₂ m) (q₅ m))) =
      (if e xa = xv' then 1 else 0) * ∑ s, ∑ t, Cv (i, xv) (z, s) *
        ((∑ c', (∑ b, (∑ r, Ha (s, xu) (r₁ b, r) * Hb (r, xu') (r₂ b, t)) * dupB b c') * cpM c' c) *
          Ca (t, xa') (xx, j)) := by
  conv_rhs => rw [ite_mul, one_mul, zero_mul]
  let ebr := Equiv.ofBijective _ hr
  have hb : ∀ c' s t, (∑ b, (∑ r, Ha (s, xu) (r₁ b, r) * Hb (r, xu') (r₂ b, t)) * dupB b c') =
      ∑ e₁, ∑ e₂, (∑ r, Ha (s, xu) (e₁, r) * Hb (r, xu') (e₂, t)) * dupB (ebr.symm (e₁, e₂)) c' := by
    intro c' s t
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv ebr _ _ fun b => ?_
    simp [ebr]
  simp only [hb]
  rw [Fintype.sum_bijective _ hq _
    (fun t : (Tv × (Tv × Ta)) × (Tv × (Tv × Ta)) => (∑ s,
        (∑ s₁, ∑ t₁, Cv (i, xv) (t.1.1, s₁) * ((∑ c', Ha (s₁, xu) (c', t₁) * cpM c' t.1.2.1) * Ca' (t₁, xa) (t.1.2.2, s))) *
        (∑ s₂, ∑ t₂, Cv' (s, xv') (t.2.1, s₂) * ((∑ c'', Hb (s₂, xu') (c'', t₂) * cpM c'' t.2.2.1) *
          Ca (t₂, xa') (t.2.2.2, j)))) *
        ((if t.1.1 = z ∧ e t.1.2.2 = t.2.1 ∧ t.2.2.2 = xx then 1 else 0) * copy c t.1.2.1 t.2.2.1))
    (fun m => rfl)]
  simp only [Fintype.sum_prod_type]
  simp only [ite_and, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have vc : ∀ c c₁ c₂, ∑ m₁, ∑ m₂, cpM c₁ m₁ * cpM c₂ m₂ * copy c m₁ m₂ =
      ∑ c', dupB (ebr.symm (c₁, c₂)) c' * cpM c' c := by
    intro c c₁ c₂
    have h := vcopy (ebr.symm (c₁, c₂)) c
    have h1 : (r₁ (ebr.symm (c₁, c₂)), r₂ (ebr.symm (c₁, c₂))) = (c₁, c₂) := ebr.apply_symm_apply (c₁, c₂)
    simp only [Prod.mk.injEq] at h1
    rw [h1.1, h1.2] at h
    exact h
  exact product_core' Cv Cv' Ca Ca' Ha Hb cpM (Matrix.of fun p c' => dupB (ebr.symm p) c') copy e bond vc
    i xv xu xa xv' xu' xa' z c xx j

end Core

theorem mul_kron_one_apply_sum {K : Type} [CommRing K] {Λ α β γ : Type} [Fintype Λ] [DecidableEq Λ] [Fintype β]
    (M : Matrix α (β × Λ) K) (D : Matrix β γ K) (p : α) (c : γ) (t : Λ) :
    (M * (D ⊗ₖ (1 : Matrix Λ Λ K))) p (c, t) = ∑ b, M p (b, t) * D b c := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

theorem sum_pull_two {K : Type} [CommRing K] {M Sα Xα Yα : Type} [Fintype M] [Fintype Sα] [Fintype Xα] [Fintype Yα]
    (f : Xα → K) (g : Yα → K) (Af : Xα → M → Sα → K) (Bf : Yα → Sα → M → K) (D : M → K) :
    ∑ m, (∑ s, (∑ x, f x * Af x m s) * (∑ y, g y * Bf y s m)) * D m =
      ∑ x, ∑ y, f x * g y * ∑ m, (∑ s, Af x m s * Bf y s m) * D m := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, x0]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x0, 2, x1]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, x0]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem sum_pull_ite {K : Type} [CommRing K] {Xα Yα Zα : Type} [Fintype Xα] [Fintype Yα] [Fintype Zα]
    [DecidableEq Zα] (f : Xα → Yα → K) (b : Xα → Yα → Zα) (E : Xα → Yα → Prop) [∀ x y, Decidable (E x y)]
    (W : Zα → K) :
    ∑ X, (∑ x, ∑ y, f x y * (if X = b x y ∧ E x y then 1 else 0)) * W X =
      ∑ x, ∑ y, f x y * ((if E x y then 1 else 0) * W (b x y)) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (b x y)]
  · by_cases h : E x y <;> simp [h]
  · intro X _ hX
    simp [hX]
  · simp

section ProductStep

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable {A : RegAlgebra Λ 𝕜} {dim : Fin n → ℕ} {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
  {Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜} {readers : Fin n → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜}
  {code : G ↪ Fin d} {hr : ∀ a, readers a ≤ d}

/-- The marks of the identification followed by a map. -/
def cpMarks {aV a : Fin n} (cp : Expr S [aV] [a]) (pF : List ℕ) : List ℕ :=
  ([] : List ℕ).map (· + 1) ++ pF.map (· + (1 + Expr.arity cp))

theorem cpMarks_bound {aV a : Fin n} (cp : Expr S [aV] [a]) {U : List (Fin n)} (F : Expr S [a] U) {pF : List ℕ}
    (b : ∀ p ∈ pF, p < Expr.arity F) : ∀ p ∈ cpMarks cp pF, p < Expr.arity (Expr.comp cp F) := by
  intro p hp
  simp only [cpMarks, List.map_nil, List.nil_append, List.mem_map] at hp
  obtain ⟨p', hp', rfl⟩ := hp
  have := b p' hp'
  simp only [Expr.arity]
  omega

theorem cpMarks_length {aV a : Fin n} (cp : Expr S [aV] [a]) (pF : List ℕ) :
    (cpMarks cp pF).length = pF.length := by simp [cpMarks]

/-- The dual rail of an enlarged leg. -/
abbrev railLegV (aV a : Fin n) {dim : Fin n → ℕ} (z : WordIdx dim ([aV] ++ ([aV] ++ [a]))) : WordIdx dim [aV] :=
  (appendEquiv dim [aV] ([aV] ++ [a]) z).1

/-- The strand of an enlarged leg. -/
abbrev railLegC (aV a : Fin n) {dim : Fin n → ℕ} (z : WordIdx dim ([aV] ++ ([aV] ++ [a]))) : WordIdx dim [aV] :=
  (appendEquiv dim [aV] [a] (appendEquiv dim [aV] ([aV] ++ [a]) z).2).1

/-- The rail of an enlarged leg. -/
abbrev railLegA (aV a : Fin n) {dim : Fin n → ℕ} (z : WordIdx dim ([aV] ++ ([aV] ++ [a]))) : WordIdx dim [a] :=
  (appendEquiv dim [aV] [a] (appendEquiv dim [aV] ([aV] ++ [a]) z).2).2

/-- **The product step of the island comparison**, on halves: the split of the enlarged COPY after two maps
matching their wrapped trees matches the identification, COPY and the two trees side by side, wrapped in the rail of
the joined string. -/
theorem halfU_product_step (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (aV a : Fin n) (hσv : σ aV = 1) (hσa : σ a = 1) (e : WordIdx dim [a] ≃ WordIdx dim [aV])
    {Ua Ub : List (Fin n)} (Fa : Expr S [a] Ua) (Fb : Expr S [a] Ub) {pa pb : List ℕ} {ya yb : List (Fin d)}
    (ba : ∀ p ∈ pa, p < Expr.arity Fa) (bb : ∀ p ∈ pb, p < Expr.arity Fb)
    (la : ya.length = pa.length) (lb : yb.length = pb.length)
    (Ea : Expr S [aV, aV, a] Ua) (Eb : Expr S [aV, aV, a] Ub) {pa' pb' : List ℕ} {ya' yb' : List (Fin d)}
    (ba' : ∀ p ∈ pa', p < Expr.arity Ea) (la' : ya'.length = pa'.length)
    (cp : Expr S [aV] [a]) (dup : Expr S [a] [a, a]) (dp : Expr S [aV, aV, a] [aV, aV, a, aV, aV, a])
    {Ja : Expr S ([aV] ++ (Ua ++ [a])) Ua} {Jb : Expr S ([aV] ++ (Ub ++ [a])) Ub}
    {Jab : Expr S ([aV] ++ ((Ua ++ Ub) ++ [a])) (Ua ++ Ub)}
    (hJa : PlainAt dim σ P mat Ja) (hJb : PlainAt dim σ P mat Jb) (hJab : PlainAt dim σ P mat Jab)
    (copy : WordIdx dim [aV] → WordIdx dim [aV] → WordIdx dim [aV] → 𝕜)
    (hdp : ∀ (m : WordIdx dim ([aV, aV, a] ++ [aV, aV, a])) (z : WordIdx dim [aV, aV, a]),
      Expr.value dim mat dp m z =
        (if railLegV aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).1 = railLegV aV a z ∧
            e (railLegA aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).1) =
              railLegV aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).2 ∧
            railLegA aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).2 = railLegA aV a z then 1 else 0) *
          copy (railLegC aV a z) (railLegC aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).1)
            (railLegC aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).2))
    (hcopy : ∀ (b : WordIdx dim ([a] ++ [a])) (c : WordIdx dim [aV]),
      ∑ m₁, ∑ m₂, Expr.value dim mat cp (appendEquiv dim [a] [a] b).1 m₁ *
          Expr.value dim mat cp (appendEquiv dim [a] [a] b).2 m₂ * copy c m₁ m₂ =
        ∑ c', Expr.value dim mat dup b c' * Expr.value dim mat cp c' c)
    (hJ : ∀ (o : WordIdx dim (Ua ++ Ub)) (X : WordIdx dim ([aV] ++ ((Ua ++ Ub) ++ [a]))),
      Expr.value dim mat Jab o X = ∑ x : WordIdx dim ([aV] ++ (Ua ++ [a])), ∑ x' : WordIdx dim ([aV] ++ (Ub ++ [a])),
        Expr.value dim mat Ja (appendEquiv dim Ua Ub o).1 x * Expr.value dim mat Jb (appendEquiv dim Ua Ub o).2 x' *
          (if X = (appendEquiv dim [aV] ((Ua ++ Ub) ++ [a])).symm ((appendEquiv dim [aV] (Ua ++ [a]) x).1,
                (appendEquiv dim (Ua ++ Ub) [a]).symm ((appendEquiv dim Ua Ub).symm
                  ((appendEquiv dim Ua [a] (appendEquiv dim [aV] (Ua ++ [a]) x).2).1,
                    (appendEquiv dim Ub [a] (appendEquiv dim [aV] (Ub ++ [a]) x').2).1),
                  (appendEquiv dim Ub [a] (appendEquiv dim [aV] (Ub ++ [a]) x').2).2)) ∧
              e (appendEquiv dim Ua [a] (appendEquiv dim [aV] (Ua ++ [a]) x).2).2 =
                (appendEquiv dim [aV] (Ub ++ [a]) x').1 then 1 else 0))
    (hbond : ∀ (l : H) (t s₂ : Λ) (k : WordIdx dim [a]) (k' : WordIdx dim [aV]),
      ∑ m, ∑ s, (wordPassageAt σ P [a] l).cinv (t, k) (m, s) * (wordPassageAt σ P [aV] l).cinv (s, k') (e m, s₂) =
        if t = s₂ ∧ e k = k' then 1 else 0)
    (hIa : ∀ ρ, halfU A dim σ P mat Pi readers Θ code hr ρ Ea pa' ya' =
      halfU A dim σ P mat Pi readers Θ code hr ρ (wrapE aV a Ja (Expr.comp cp Fa))
        (wrapMarks aV a (Expr.comp cp Fa) (cpMarks cp pa)) ya)
    (hIb : ∀ ρ, halfU A dim σ P mat Pi readers Θ code hr ρ Eb pb' yb' =
      halfU A dim σ P mat Pi readers Θ code hr ρ (wrapE aV a Jb (Expr.comp cp Fb))
        (wrapMarks aV a (Expr.comp cp Fb) (cpMarks cp pb)) yb) (ρ : H) :
    halfU A dim σ P mat Pi readers Θ code hr ρ (Expr.comp dp (Expr.tensor Ea Eb))
        (([] : List ℕ).map (· + 1) ++ (pa'.map (· + 1) ++ pb'.map (· + (1 + Expr.arity Ea))).map
          (· + (1 + Expr.arity dp))) (ya' ++ yb') =
      halfU A dim σ P mat Pi readers Θ code hr ρ
        (wrapE aV a Jab (Expr.comp cp (Expr.comp dup (Expr.tensor Fa Fb))))
        (wrapMarks aV a (Expr.comp cp (Expr.comp dup (Expr.tensor Fa Fb)))
          (cpMarks cp (([] : List ℕ).map (· + 1) ++ (pa.map (· + 1) ++ pb.map (· + (1 + Expr.arity Fa))).map
            (· + (1 + Expr.arity dup))))) (ya ++ yb) := by
  ext ⟨i, o⟩ ⟨z, j⟩
  rw [halfU_comp_nil_left complete readers_complete]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  simp only [halfU_tensor complete ρ Ea Eb _ ba']
  rw [← la', List.take_left, List.drop_left, hIa, hIb]
  have lca : ya.length = (cpMarks cp pa).length := by rw [cpMarks_length, la]
  have lcb : yb.length = (cpMarks cp pb).length := by rw [cpMarks_length, lb]
  simp only [halfU_wrapE complete readers_complete _ aV a hJa (Expr.comp cp Fa) ya (cpMarks_bound cp Fa ba) lca,
    halfU_wrapE complete readers_complete _ aV a hJb (Expr.comp cp Fb) yb (cpMarks_bound cp Fb bb) lcb]
  rw [sum_pull_two]
  have bD : ∀ p ∈ ([] : List ℕ).map (· + 1) ++ (pa.map (· + 1) ++ pb.map (· + (1 + Expr.arity Fa))).map
      (· + (1 + Expr.arity dup)), p < Expr.arity (Expr.comp dup (Expr.tensor Fa Fb)) := by
    intro p hp
    simp only [List.map_nil, List.nil_append, List.mem_map, List.mem_append] at hp
    obtain ⟨p', hp', rfl⟩ := hp
    simp only [Expr.arity]
    rcases hp' with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have := ba q hq; omega
    · have := bb q hq; omega
  have lD : (ya ++ yb).length = (cpMarks cp (([] : List ℕ).map (· + 1) ++ (pa.map (· + 1) ++
      pb.map (· + (1 + Expr.arity Fa))).map (· + (1 + Expr.arity dup)))).length := by
    simp [cpMarks, la, lb]
  rw [halfU_wrapE complete readers_complete _ aV a hJab _ (ya ++ yb) (cpMarks_bound cp _ bD) lD]
  simp only [hJ]
  rw [sum_pull_ite]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  congr 1
  have hG : ∀ (l : H) {U : List (Fin n)} (F : Expr S [a] U) (pF : List ℕ) (yF : List (Fin d)),
      halfU A dim σ P mat Pi readers Θ code hr l (Expr.comp cp F) (cpMarks cp pF) yF =
        halfU A dim σ P mat Pi readers Θ code hr l F pF yF * (Expr.value dim mat cp ⊗ₖ (1 : Matrix Λ Λ 𝕜)) :=
    fun l U F pF yF => halfU_comp_nil_left complete readers_complete l cp F pF yF
  have hD := fun l : H => halfU_comp_nil_left (A := A) (σ := σ) (mat := mat) (P := P) (Pi := Pi) (Θ := Θ)
    (code := code) (hr := hr) complete readers_complete l dup (Expr.tensor Fa Fb)
    (pa.map (· + 1) ++ pb.map (· + (1 + Expr.arity Fa))) (ya ++ yb)
  simp only [hG, hD, mul_kron_one_apply_sum]
  simp only [halfU_tensor complete _ Fa Fb _ ba]
  rw [← la, List.take_left, List.drop_left]
  have hl1 : ∀ l, leftLift σ [a] l = l := fun l => by simp [leftLift, hσa]
  have hl2 : ∀ l, leftLift σ [aV] l = l := fun l => by simp [leftLift, hσv]
  simp only [leftLift_append, hl1, hl2, Equiv.apply_symm_apply, hdp]
  exact product_core_gen (wordPassageAt σ P [aV] (leftLift σ Ua (leftLift σ Ub ρ))).cinv
    (wordPassageAt σ P [aV] (leftLift σ Ub ρ)).cinv (wordPassageAt σ P [a] ρ).cinv
    (wordPassageAt σ P [a] (leftLift σ Ub ρ)).cinv
    (halfU A dim σ P mat Pi readers Θ code hr (leftLift σ Ub ρ) Fa pa ya)
    (halfU A dim σ P mat Pi readers Θ code hr ρ Fb pb yb) (Expr.value dim mat cp) (Expr.value dim mat dup)
    (fun b => (appendEquiv dim [a] [a] b).1) (fun b => (appendEquiv dim [a] [a] b).2)
    (appendEquiv dim [a] [a]).bijective copy e
    (fun m => railLegV aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).1)
    (fun m => railLegC aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).1)
    (fun m => railLegV aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).2)
    (fun m => railLegC aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).2)
    (fun m => railLegA aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).1)
    (fun m => railLegA aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).2)
    ((appendEquiv dim [aV, aV, a] [aV, aV, a]).trans
      (Equiv.prodCongr ((appendEquiv dim [aV] ([aV] ++ [a])).trans
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv dim [aV] [a])))
        ((appendEquiv dim [aV] ([aV] ++ [a])).trans
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv dim [aV] [a]))))).bijective
    (hbond (leftLift σ Ub ρ)) hcopy i _ _ _ _ _ _ _ _ _ j

end ProductStep

end SymPlGH.Paper.Section14Record

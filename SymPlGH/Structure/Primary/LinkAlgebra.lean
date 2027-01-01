module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Embedding.Set
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# The algebra of a network with corner links over a split block

Lemmas 10.3 and 10.4. The block is split, `K((a,x),(b,y)) = A(a,b) C(x,y)`.
A corner link between two rows is a path through a middle column whose exponents vanish on
the first factor and are `1, -1` on the second; by orthogonality of `C` it is `m n'` times
the equality of the second labels of its two rows (`linkFactor`). When the links connect all
midpoints, the second labels of all midpoints are one label `x` (`sum_const_of_links`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open scoped BigOperators

variable {K : Type} [Field K] {m n' q : ℕ}

/-- **A corner link is `m n'` times the equality of the second labels** (Lemma 10.3). -/
theorem linkFactor (A : Fin m → Fin m → K) (C : Fin n' → Fin n' → K) (row col : Fin q ≃ Fin m × Fin n')
    (α β : ℕ) (hα : ∀ a b, A a b ^ α = 1) (hβ : ∀ a b, A a b ^ β = 1)
    (orth : ∀ x x', ∑ y, C x y ^ α * C x' y ^ β = if x = x' then (n' : K) else 0) (i i' : Fin q) :
    (∑ j, (A (row i).1 (col j).1 * C (row i).2 (col j).2) ^ α *
        (A (row i').1 (col j).1 * C (row i').2 (col j).2) ^ β) =
      (m : K) * if (row i).2 = (row i').2 then (n' : K) else 0 := by
  rw [← col.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, mul_pow, hα, hβ, one_mul]
  rw [Finset.sum_congr rfl fun b _ => orth _ _, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- The product of link factors: `(m n')` to the number of links times the indicator that
every link joins two equal second labels. -/
theorem prod_linkFactors {L M : Type} [Fintype L] (lsrc ldst : L → M) (xs : M → Fin n') :
    (∏ ℓ, (m : K) * if xs (lsrc ℓ) = xs (ldst ℓ) then (n' : K) else 0) =
      ((m : K) * n') ^ Fintype.card L * if ∀ ℓ, xs (lsrc ℓ) = xs (ldst ℓ) then 1 else 0 := by
  by_cases h : ∀ ℓ, xs (lsrc ℓ) = xs (ldst ℓ)
  · rw [ite_eq_left h, mul_one, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun ℓ _ => by rw [ite_eq_left (h ℓ)]
  · rw [ite_eq_right h, mul_zero]
    push Not at h
    obtain ⟨ℓ, hℓ⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (by rw [ite_eq_right hℓ, mul_zero])

/-- Labels equal along every link are constant when the links connect all midpoints. -/
theorem const_of_links {L M : Type} (lsrc ldst : L → M)
    (connected : ∀ μ μ', Relation.EqvGen (fun u v => ∃ ℓ, lsrc ℓ = u ∧ ldst ℓ = v) μ μ')
    (xs : M → Fin n') (μ0 : M) :
    (∀ ℓ, xs (lsrc ℓ) = xs (ldst ℓ)) ↔ ∀ μ, xs μ = xs μ0 := by
  constructor
  · intro h μ
    induction connected μ μ0 with
    | rel u v huv =>
        obtain ⟨ℓ, rfl, rfl⟩ := huv
        exact h ℓ
    | refl => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h ℓ
    rw [h (lsrc ℓ), h (ldst ℓ)]

/-- A sum over labellings weighted by the indicator of constancy is a sum over one label. -/
theorem sum_const_indicator {M : Type} [Fintype M] [DecidableEq M] (μ0 : M)
    (F : (M → Fin n') → K) :
    (∑ xs : M → Fin n', (if ∀ μ, xs μ = xs μ0 then (1 : K) else 0) * F xs) =
      ∑ x0 : Fin n', F (fun _ => x0) := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun xs => xs μ0) (fun x0 => fun _ => x0) (fun _ _ => Finset.mem_univ _)
    (fun x0 _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩) (fun xs hxs => ?_)
    (fun _ _ => rfl) (fun xs hxs => ?_)
  · exact funext fun μ => ((Finset.mem_filter.mp hxs).2 μ).symm
  · congr 1
    exact funext fun μ => (Finset.mem_filter.mp hxs).2 μ

/-- Colourings by `Fin q` are pairs of colourings through `row`. -/
def splitColourings {M : Type} (row : Fin q ≃ Fin m × Fin n') :
    (M → Fin q) ≃ (M → Fin m) × (M → Fin n') where
  toFun cm := (fun μ => (row (cm μ)).1, fun μ => (row (cm μ)).2)
  invFun p μ := row.symm (p.1 μ, p.2 μ)
  left_inv cm := funext fun μ => by simp
  right_inv p := by ext <;> simp

/-- Sums over colourings split into sums over the two block coordinates. -/
theorem sum_splitColourings {M : Type} [Fintype M] [DecidableEq M] (row : Fin q ≃ Fin m × Fin n')
    (G : (M → Fin q) → K) :
    (∑ cm : M → Fin q, G cm) = ∑ a : M → Fin m, ∑ xs : M → Fin n', G (fun μ => row.symm (a μ, xs μ)) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (splitColourings row) _ _ (fun cm => ?_)
  congr 1
  funext μ
  simp [splitColourings]

section Value

variable {n : ℕ} {V M L E : Type} [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M] [Fintype L]
  [Fintype E]
  (A : Fin m → Fin m → K) (C : Fin n' → Fin n' → K) (row col : Fin q ≃ Fin m × Fin n')
  (mid : E → M) (ends : E → Fin n ⊕ V) (lsrc ldst : L → M) (bexp : E → ℕ) (α β : L → ℕ)
  (W : M → Fin q → K) (xp : Fin n → Fin q)

/-- The split block. -/
def splitBlock (i j : Fin q) : K := A (row i).1 (col j).1 * C (row i).2 (col j).2

/-- The value of a network with corner links over the split block: half-edges with
exponents `bexp` from midpoints to old vertices, links with exponents `α, β` through middle
columns, weights `W` at the midpoints, ports coloured by `xp`. -/
def linkValue : K :=
  ∑ cv : V → Fin q, ∑ cm : M → Fin q,
    (∏ h, splitBlock A C row col (cm (mid h)) (Sum.elim xp cv (ends h)) ^ bexp h) *
    (∏ ℓ, ∑ j, splitBlock A C row col (cm (lsrc ℓ)) j ^ α ℓ * splitBlock A C row col (cm (ldst ℓ)) j ^ β ℓ) *
    ∏ μ, W μ (cm μ)

/-- The first labels of the old vertices: ports read through `col`, private ones given. -/
def oldFirst (b : V → Fin m) : Fin n ⊕ V → Fin m := Sum.elim (fun i => (col (xp i)).1) b

/-- The second labels of the old vertices. -/
def oldSecond (y : V → Fin n') : Fin n ⊕ V → Fin n' := Sum.elim (fun i => (col (xp i)).2) y

omit [DecidableEq M] in
/-- The product of the corner links is a scalar times the indicator that all second coordinates
    agree. -/
theorem links_product (hα : ∀ ℓ a b, A a b ^ α ℓ = 1) (hβ : ∀ ℓ a b, A a b ^ β ℓ = 1)
    (orth : ∀ ℓ x x', ∑ y, C x y ^ α ℓ * C x' y ^ β ℓ = if x = x' then (n' : K) else 0)
    (connected : ∀ μ μ', Relation.EqvGen (fun u v => ∃ ℓ, lsrc ℓ = u ∧ ldst ℓ = v) μ μ') (μ0 : M)
    (cm : M → Fin q) :
    (∏ ℓ, ∑ j, splitBlock A C row col (cm (lsrc ℓ)) j ^ α ℓ * splitBlock A C row col (cm (ldst ℓ)) j ^ β ℓ) =
      ((m : K) * n') ^ Fintype.card L *
        if ∀ μ, (row (cm μ)).2 = (row (cm μ0)).2 then 1 else 0 := by
  simp only [splitBlock]
  rw [Finset.prod_congr rfl fun ℓ _ => linkFactor A C row col (α ℓ) (β ℓ) (hα ℓ) (hβ ℓ) (orth ℓ) _ _,
    prod_linkFactors lsrc ldst (fun μ => (row (cm μ)).2)]
  congr 1
  exact if_congr (const_of_links lsrc ldst connected (fun μ => (row (cm μ)).2) μ0) rfl rfl

omit [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M] in
/-- The half-edge product splits into the first and second block factors. -/
theorem halves_split (σ τ : E → ℕ) (bA : ∀ h a b, A a b ^ bexp h = A a b ^ σ h)
    (bC : ∀ h x y, C x y ^ bexp h = C x y ^ τ h) (a : M → Fin m) (x0 : Fin n') (b : V → Fin m)
    (y : V → Fin n') :
    (∏ h, splitBlock A C row col (row.symm (a (mid h), x0))
        (Sum.elim xp (fun v => col.symm (b v, y v)) (ends h)) ^ bexp h) =
      (∏ h, A (a (mid h)) (oldFirst col xp b (ends h)) ^ σ h) *
        ∏ h, C x0 (oldSecond col xp y (ends h)) ^ τ h := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun h _ => ?_
  rcases hw : ends h with i | v
  · simp only [splitBlock, Equiv.apply_symm_apply, Sum.elim_inl, oldFirst, oldSecond, mul_pow, bA, bC]
  · simp only [splitBlock, Equiv.apply_symm_apply, Sum.elim_inr, oldFirst, oldSecond, mul_pow, bA, bC]

omit [DecidableEq M] in
/-- The second block factors regroup by terminal. -/
theorem second_regroup (τ : E → ℕ) (x0 : Fin n') (y : V → Fin n')
    (private_ : ∀ v x y', ∏ h ∈ Finset.univ.filter (fun h => ends h = .inr v), C x y' ^ τ h = 1) :
    (∏ h, C x0 (oldSecond col xp y (ends h)) ^ τ h) =
      ∏ i, ∏ h ∈ Finset.univ.filter (fun h => ends h = .inl i), C x0 (col (xp i)).2 ^ τ h := by
  rw [← Finset.prod_fiberwise Finset.univ ends, Fintype.prod_sum_type]
  have priv : (∏ v, ∏ h ∈ Finset.univ.filter (fun h => ends h = .inr v),
      C x0 (oldSecond col xp y (ends h)) ^ τ h) = 1 := by
    refine Finset.prod_eq_one fun v _ => ?_
    rw [Finset.prod_congr rfl fun h hh => by rw [(Finset.mem_filter.mp hh).2]]
    exact private_ v x0 (y v)
  rw [priv, mul_one]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun h hh => ?_
  rw [(Finset.mem_filter.mp hh).2]
  rfl

omit [Fintype V] [DecidableEq V] in
/-- The first block sum and product interchange over midpoints. -/
theorem first_interchange (σ : E → ℕ) (x0 : Fin n') (b : V → Fin m) :
    (∑ a : M → Fin m, (∏ h, A (a (mid h)) (oldFirst col xp b (ends h)) ^ σ h) *
        ∏ μ, W μ (row.symm (a μ, x0))) =
      ∏ μ, ∑ a' : Fin m, W μ (row.symm (a', x0)) *
        ∏ h ∈ Finset.univ.filter (fun h => mid h = μ), A a' (oldFirst col xp b (ends h)) ^ σ h := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.prod_fiberwise Finset.univ mid, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun μ _ => ?_
  rw [mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun h hh => by rw [(Finset.mem_filter.mp hh).2]

/-- **The value of a network with corner links over the split block** (Lemma 10.3): the links make all
second labels of the midpoints one label `x0`, the private old
vertices sum their second labels freely, the ports contribute the powers of `C` along their
half-edges, and on the first factor the network is the network of the operators
`b, b' ↦ Σ_a W(a, x0) A(a,b)^σ A(a,b')^σ'`. -/
theorem linkValue_eq (σ τ : E → ℕ) (bA : ∀ h a b, A a b ^ bexp h = A a b ^ σ h)
    (bC : ∀ h x y, C x y ^ bexp h = C x y ^ τ h)
    (hα : ∀ ℓ a b, A a b ^ α ℓ = 1) (hβ : ∀ ℓ a b, A a b ^ β ℓ = 1)
    (orth : ∀ ℓ x x', ∑ y, C x y ^ α ℓ * C x' y ^ β ℓ = if x = x' then (n' : K) else 0)
    (connected : ∀ μ μ', Relation.EqvGen (fun u v => ∃ ℓ, lsrc ℓ = u ∧ ldst ℓ = v) μ μ') (μ0 : M)
    (private_ : ∀ v x y', ∏ h ∈ Finset.univ.filter (fun h => ends h = .inr v), C x y' ^ τ h = 1) :
    linkValue A C row col mid ends lsrc ldst bexp α β W xp =
      ((m : K) * n') ^ Fintype.card L * (n' : K) ^ Fintype.card V *
        ∑ x0 : Fin n', (∏ i, ∏ h ∈ Finset.univ.filter (fun h => ends h = .inl i),
            C x0 (col (xp i)).2 ^ τ h) *
          ∑ b : V → Fin m, ∏ μ, ∑ a' : Fin m, W μ (row.symm (a', x0)) *
            ∏ h ∈ Finset.univ.filter (fun h => mid h = μ), A a' (oldFirst col xp b (ends h)) ^ σ h := by
  let H (cv : V → Fin q) (cm : M → Fin q) : K :=
    ∏ h, splitBlock A C row col (cm (mid h)) (Sum.elim xp cv (ends h)) ^ bexp h
  let P (x0 : Fin n') : K := ∏ i, ∏ h ∈ Finset.univ.filter (fun h => ends h = .inl i),
    C x0 (col (xp i)).2 ^ τ h
  let Fa (b : V → Fin m) (x0 : Fin n') : K := ∑ a : M → Fin m,
    (∏ h, A (a (mid h)) (oldFirst col xp b (ends h)) ^ σ h) * ∏ μ, W μ (row.symm (a μ, x0))
  have inner (cv : V → Fin q) :
      (∑ cm : M → Fin q, H cv cm *
        (∏ ℓ, ∑ j, splitBlock A C row col (cm (lsrc ℓ)) j ^ α ℓ *
          splitBlock A C row col (cm (ldst ℓ)) j ^ β ℓ) * ∏ μ, W μ (cm μ)) =
      ((m : K) * n') ^ Fintype.card L * ∑ a : M → Fin m, ∑ x0 : Fin n',
        H cv (fun μ => row.symm (a μ, x0)) * ∏ μ, W μ (row.symm (a μ, x0)) := by
    simp only [links_product A C row col lsrc ldst α β hα hβ orth connected μ0]
    rw [sum_splitColourings row, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← sum_const_indicator μ0 (fun xs => ((m : K) * n') ^ Fintype.card L *
      (H cv (fun μ => row.symm (a μ, xs μ)) * ∏ μ, W μ (row.symm (a μ, xs μ))))]
    refine Finset.sum_congr rfl fun xs _ => ?_
    simp only [Equiv.apply_symm_apply]
    ring
  have halves (b : V → Fin m) (y : V → Fin n') (a : M → Fin m) (x0 : Fin n') :
      H (fun v => col.symm (b v, y v)) (fun μ => row.symm (a μ, x0)) =
        (∏ h, A (a (mid h)) (oldFirst col xp b (ends h)) ^ σ h) * P x0 := by
    simp only [H]
    rw [halves_split A C row col mid ends bexp xp σ τ bA bC a x0 b y,
      second_regroup C col ends xp τ x0 y private_]
  unfold linkValue
  rw [Finset.sum_congr rfl fun cv _ => inner cv, sum_splitColourings col]
  simp only [halves]
  have outer (b : V → Fin m) :
      (∑ y : V → Fin n', ((m : K) * n') ^ Fintype.card L * ∑ a : M → Fin m, ∑ x0 : Fin n',
        (∏ h, A (a (mid h)) (oldFirst col xp b (ends h)) ^ σ h) * P x0 * ∏ μ, W μ (row.symm (a μ, x0))) =
      ((m : K) * n') ^ Fintype.card L * (n' : K) ^ Fintype.card V * ∑ x0 : Fin n', P x0 * Fa b x0 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_comm]
    simp only [Fa, Finset.mul_sum, Nat.cast_pow]
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [Finset.sum_congr rfl fun b _ => outer b, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x0 _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  exact first_interchange A row col mid ends W xp σ x0 b

end Value

end SymPlGH.Structure.Primary

module

public import SymPlGH.Algebra.SuperStar.CentreColumn

/-!
# Section 17.6, Lemma 17.21: slots of a bimodule, and permutation multiplicities

A sum `B = ⊕_j M_{n_j}` of full matrix algebras is given by its matrix units `e_{ab}`, indexed by a finite set `I`
partitioned into blocks `blk : I → J` (`e_{ab} = 0` across blocks), with a base point `base j` in each block. An
action of `B` on a space `V` is a family of operators `E a b` with the relations of matrix units (`Units`). A right
action is written the same way, `E a b` standing for the right multiplication by `e_{ba}`.

**Slots** (`slotEquiv`). For two commuting actions `S` (of `B`) and `T` (of `B'`) on `V`, put
`Q_{jj'} = e_{base j, base j} V e'_{base j', base j'}` (`corner`), the **multiplicity space**. Then `V` is the sum,
over a row index `a ∈ I` and a column index `a' ∈ I'`, of `Q_{blk a, blk a'}`: `V ≅ ⊕_{j,j'} S_j ⊗ Q_{jj'} ⊗ S'_{j'}`
with the **row slot** `S_j = ℂ^{n_j}` and the **column slot** `S'_{j'}`; `B` acts on the row index only
(`slotEquiv_left`), `B'` on the column index only (`slotEquiv_right`), and neither on the multiplicity space.

**Permutation multiplicities** (`InvertibleSlots`, `InvertibleSlots.exists_perm`). Let `P` be a `B`–`B'` bimodule
and `P'` a `B'`–`B` bimodule with balanced bimodule products `μ : P × P' → B` and `ν : P' × P → B'`, both onto (a
split of each block unit), associative with each other: `μ(ξ, ζ) ξ' = ξ ν(ζ, ξ')` and `ν(ζ, ξ) ζ' = ζ μ(ξ, ζ')`.
Then the matrix of the dimensions of the multiplicity spaces of `P` times that of `P'` is the identity
(`InvertibleSlots.sum_finrank_mul`), in both orders, so there is a bijection `σ` from the blocks of `B` to those of `B'`
such that `Q_{jj'}` has dimension `1` for `j' = σ j` and is zero otherwise: **a colour wire has no multiplicity
slot**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open Module Matrix TensorProduct

variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]

/-- **An action of the matrix units of `⊕_j M_{n_j}`** on a space: operators `E a b` with
`E a b E c d = [b = c] E a d`, zero across blocks, the diagonal units summing to the identity. -/
structure Units (V : Type) [AddCommGroup V] [Module ℂ V] (blk : I → J) where
  E : I → I → Module.End ℂ V
  mul : ∀ a b c d (v : V), E a b (E c d v) = if b = c ∧ blk a = blk b then E a d v else 0
  off : ∀ a b, blk a ≠ blk b → E a b = 0
  sum : ∀ v : V, ∑ a, E a a v = v

namespace Units

variable {V : Type} [AddCommGroup V] [Module ℂ V] {blk : I → J} (S : Units V blk)

theorem mul_same (a b d : I) (h : blk a = blk b) (v : V) : S.E a b (S.E b d v) = S.E a d v := by
  rw [S.mul, if_pos ⟨rfl, h⟩]

theorem mul_ne {a b c d : I} (h : b ≠ c) (v : V) : S.E a b (S.E c d v) = 0 := by
  rw [S.mul, if_neg fun h' => h h'.1]

end Units

/-! ## Slots -/

section Slots

variable {I' J' : Type} [Fintype I'] [DecidableEq I'] [DecidableEq J']
  {blk : I → J} {base : J → I} {blk' : I' → J'} {base' : J' → I'}
  {V : Type} [AddCommGroup V] [Module ℂ V] (S : Units V blk) (T : Units V blk')

/-- **The multiplicity space** `Q_{jj'} = e_{base j, base j} V e'_{base j', base j'}`. -/
def corner (base : J → I) (base' : J' → I') (j : J) (j' : J') : Submodule ℂ V where
  carrier := {v | S.E (base j) (base j) (T.E (base' j') (base' j') v) = v}
  add_mem' {v w} hv hw := by
    simp only [Set.mem_setOf_eq, map_add] at *
    rw [hv, hw]
  zero_mem' := by simp
  smul_mem' c v hv := by
    simp only [Set.mem_setOf_eq, map_smul] at *
    rw [hv]

variable {S T}

theorem mem_corner {j : J} {j' : J'} {v : V} :
    v ∈ corner S T base base' j j' ↔ S.E (base j) (base j) (T.E (base' j') (base' j') v) = v := Iff.rfl

variable (hb : ∀ j, blk (base j) = j) (hb' : ∀ j', blk' (base' j') = j')
  (comm : ∀ a b c d (v : V), S.E a b (T.E c d v) = T.E c d (S.E a b v))

include comm

theorem corner_left {j : J} {j' : J'} {v : V} (hv : v ∈ corner S T base base' j j') :
    S.E (base j) (base j) v = v := by
  rw [mem_corner] at hv
  conv_lhs => rw [← hv]
  rw [S.mul_same _ _ _ rfl, hv]

theorem corner_right {j : J} {j' : J'} {v : V} (hv : v ∈ corner S T base base' j j') :
    T.E (base' j') (base' j') v = v := by
  rw [mem_corner] at hv
  conv_lhs => rw [← hv]
  rw [← comm, T.mul_same _ _ _ rfl, hv]

theorem proj_mem (j : J) (j' : J') (v : V) :
    S.E (base j) (base j) (T.E (base' j') (base' j') v) ∈ corner S T base base' j j' := by
  rw [mem_corner, comm (base j) (base j), S.mul_same _ _ _ rfl, ← comm, T.mul_same _ _ _ rfl]

variable (base base') in
/-- The projection onto a multiplicity space. -/
def cornerProj (j : J) (j' : J') : V →ₗ[ℂ] corner S T base base' j j' where
  toFun v := ⟨S.E (base j) (base j) (T.E (base' j') (base' j') v), proj_mem comm j j' v⟩
  map_add' v w := Subtype.ext (by simp only [map_add, Submodule.coe_add])
  map_smul' c v := Subtype.ext (by simp only [map_smul, Submodule.coe_smul, RingHom.id_apply])

theorem cornerProj_apply (j : J) (j' : J') (v : V) :
    (cornerProj base base' comm j j' v : V) = S.E (base j) (base j) (T.E (base' j') (base' j') v) := rfl

theorem slot_mem (a : I) (a' : I') (v : V) :
    S.E (base (blk a)) a (T.E (base' (blk' a')) a' v) ∈ corner S T base base' (blk a) (blk' a') := by
  rw [mem_corner, comm (base (blk a)) (base (blk a)), S.mul_same _ _ _ rfl, ← comm, T.mul_same _ _ _ rfl]

include hb hb' in
/-- **The slots of a bimodule**: `V` is the sum, over a row index `a` and a column index `a'`, of the multiplicity
spaces `Q_{blk a, blk a'}`; the coordinate of `v` at `(a, a')` is `e_{base, a} v e'_{a', base}`. -/
def slotEquiv : V ≃ₗ[ℂ] ((p : I × I') → corner S T base base' (blk p.1) (blk' p.2)) where
  toFun v p := ⟨S.E (base (blk p.1)) p.1 (T.E (base' (blk' p.2)) p.2 v), slot_mem comm p.1 p.2 v⟩
  map_add' v w := by
    funext p
    exact Subtype.ext (by simp only [map_add, Pi.add_apply, Submodule.coe_add])
  map_smul' c v := by
    funext p
    exact Subtype.ext (by simp only [map_smul, Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply])
  invFun w := ∑ p, S.E p.1 (base (blk p.1)) (T.E p.2 (base' (blk' p.2)) (w p))
  left_inv v := by
    simp only
    have e : ∀ p : I × I', S.E p.1 (base (blk p.1)) (T.E p.2 (base' (blk' p.2))
        (S.E (base (blk p.1)) p.1 (T.E (base' (blk' p.2)) p.2 v))) = S.E p.1 p.1 (T.E p.2 p.2 v) := by
      intro p
      rw [comm (base (blk p.1)) p.1, T.mul_same _ _ _ (hb' _).symm, comm p.1 (base (blk p.1)),
        S.mul_same _ _ _ (hb _).symm, ← comm]
    simp only [e]
    rw [Fintype.sum_prod_type]
    simp only [← map_sum, T.sum, S.sum]
  right_inv w := by
    funext p
    apply Subtype.ext
    simp only [map_sum]
    rw [Finset.sum_eq_single p]
    · have hw := (w p).2
      rw [mem_corner] at hw
      rw [comm p.1 (base (blk p.1)), T.mul_same _ _ _ (hb' _), comm (base (blk p.1)) p.1,
        S.mul_same _ _ _ (hb _), ← comm]
      exact hw
    · intro q _ hq
      by_cases h1 : q.1 = p.1
      · have h2 : q.2 ≠ p.2 := fun h2 => hq (Prod.ext h1 h2)
        rw [comm q.1 (base (blk q.1)), T.mul_ne (Ne.symm h2), map_zero]
      · rw [comm (base (blk p.1)) p.1, S.mul_ne (Ne.symm h1), map_zero]
    · simp

include hb hb' in
/-- **The dimension of a bimodule from its slots**: `dim V = ∑_{a, a'} dim Q_{blk a, blk a'}`. -/
theorem finrank_eq_sum_slots [FiniteDimensional ℂ V] :
    finrank ℂ V = ∑ p : I × I', finrank ℂ (corner S T base base' (blk p.1) (blk' p.2)) := by
  rw [(slotEquiv hb hb' comm).finrank_eq, Module.finrank_pi_fintype]

include hb hb' in
/-- **The left action acts on the row slot only**: the slot coordinate of `E a b v` at `(c, c')` is the coordinate of
`v` at `(b, c')`, moved to the row `c = a`. -/
theorem slotEquiv_left (a b : I) (v : V) (p : I × I') :
    ((slotEquiv hb hb' comm (S.E a b v) p : corner S T base base' _ _) : V) =
      if p.1 = a then S.E (base (blk p.1)) b (T.E (base' (blk' p.2)) p.2 v) else 0 := by
  change S.E (base (blk p.1)) p.1 (T.E (base' (blk' p.2)) p.2 (S.E a b v)) = _
  rw [← comm a b, S.mul, hb]
  simp only [and_true]

include hb hb' in
/-- **The right action acts on the column slot only.** -/
theorem slotEquiv_right (a b : I') (v : V) (p : I × I') :
    ((slotEquiv hb hb' comm (T.E a b v) p : corner S T base base' _ _) : V) =
      if p.2 = a then S.E (base (blk p.1)) p.1 (T.E (base' (blk' p.2)) b v) else 0 := by
  change S.E (base (blk p.1)) p.1 (T.E (base' (blk' p.2)) p.2 (T.E a b v)) = _
  rw [T.mul, hb']
  split_ifs with h1 h2 <;> simp_all

end Slots

/-! ## Permutation multiplicities -/

section Invertible

variable [Fintype J] {I' J' : Type} [Fintype I'] [DecidableEq I'] [Fintype J'] [DecidableEq J']
  {blk : I → J} {base : J → I} {blk' : I' → J'} {base' : J' → I'}
  {P P' : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup P'] [Module ℂ P']

/-- **Two bimodules with balanced, onto and mutually associative products**: `P` is a `B`–`B'` bimodule (left units
`S`, right units `T`), `P'` a `B'`–`B` bimodule (left units `T'`, right units `S'`); `μ : P × P' → B` and
`ν : P' × P → B'` are bimodule maps with values in the block-diagonal matrices, balanced over the middle algebra,
onto every block unit, and `μ(ξ, ζ) ξ' = ξ ν(ζ, ξ')`, `ν(ζ, ξ) ζ' = ζ μ(ξ, ζ')`. -/
structure InvertibleSlots (base : J → I) (base' : J' → I') (S : Units P blk) (T : Units P blk')
    (T' : Units P' blk') (S' : Units P' blk) where
  base_blk : ∀ j, blk (base j) = j
  base_blk' : ∀ j', blk' (base' j') = j'
  comm : ∀ a b c d (v : P), S.E a b (T.E c d v) = T.E c d (S.E a b v)
  comm' : ∀ a b c d (v : P'), T'.E a b (S'.E c d v) = S'.E c d (T'.E a b v)
  μ : P →ₗ[ℂ] P' →ₗ[ℂ] Matrix I I ℂ
  ν : P' →ₗ[ℂ] P →ₗ[ℂ] Matrix I' I' ℂ
  μL : ∀ a b, blk a = blk b → ∀ ξ ζ, μ (S.E a b ξ) ζ = single a b 1 * μ ξ ζ
  μR : ∀ a b, blk a = blk b → ∀ ξ ζ, μ ξ (S'.E a b ζ) = μ ξ ζ * single b a 1
  μbal : ∀ a b ξ ζ, μ (T.E a b ξ) ζ = μ ξ (T'.E b a ζ)
  μblk : ∀ ξ ζ a b, blk a ≠ blk b → μ ξ ζ a b = 0
  μsurj : ∀ j, ∃ (m : ℕ) (ξ : Fin m → P) (ζ : Fin m → P'), ∑ k, μ (ξ k) (ζ k) = single (base j) (base j) 1
  νL : ∀ a b, blk' a = blk' b → ∀ ζ ξ, ν (T'.E a b ζ) ξ = single a b 1 * ν ζ ξ
  νR : ∀ a b, blk' a = blk' b → ∀ ζ ξ, ν ζ (T.E a b ξ) = ν ζ ξ * single b a 1
  νbal : ∀ a b ζ ξ, ν (S'.E a b ζ) ξ = ν ζ (S.E b a ξ)
  νblk : ∀ ζ ξ a b, blk' a ≠ blk' b → ν ζ ξ a b = 0
  νsurj : ∀ j', ∃ (m : ℕ) (ζ : Fin m → P') (ξ : Fin m → P), ∑ k, ν (ζ k) (ξ k) = single (base' j') (base' j') 1
  assoc : ∀ ξ ζ ξ', ∑ a, ∑ b, μ ξ ζ a b • S.E a b ξ' = ∑ a, ∑ b, ν ζ ξ' a b • T.E b a ξ
  assoc' : ∀ ζ ξ ζ', ∑ a, ∑ b, ν ζ ξ a b • T'.E a b ζ' = ∑ a, ∑ b, μ ξ ζ' a b • S'.E b a ζ

namespace InvertibleSlots

variable {S : Units P blk} {T : Units P blk'} {T' : Units P' blk'} {S' : Units P' blk}

/-- The same data with the two bimodules exchanged. -/
def swap (X : InvertibleSlots base base' S T T' S') : InvertibleSlots base' base T' S' S T where
  base_blk := X.base_blk'
  base_blk' := X.base_blk
  comm := X.comm'
  comm' := X.comm
  μ := X.ν
  ν := X.μ
  μL := X.νL
  μR := X.νR
  μbal := X.νbal
  μblk := X.νblk
  μsurj := X.νsurj
  νL := X.μL
  νR := X.μR
  νbal := X.μbal
  νblk := X.μblk
  νsurj := X.μsurj
  assoc := X.assoc'
  assoc' := X.assoc

variable (X : InvertibleSlots base base' S T T' S')

/-- A product of matrices cut by two matrix units is a multiple of a matrix unit. -/
theorem single_mul_mul_single' {ι : Type} [Fintype ι] [DecidableEq ι] (a b : ι) (M : Matrix ι ι ℂ) :
    single a a 1 * M * single b b 1 = M a b • single a b 1 := by
  rw [single_mul_mul_single, one_mul, mul_one, smul_single, smul_eq_mul, mul_one]

/-- A combination of the units of an action by a matrix unit is the unit. -/
theorem sum_single_smul {V : Type} [AddCommGroup V] [Module ℂ V] {β : I → J} (U : Units V β) (a b : I) (c : ℂ)
    (v : V) : ∑ x, ∑ y, (c • single a b (1 : ℂ)) x y • U.E x y v = c • U.E a b v := by
  rw [Fintype.sum_eq_single a, Fintype.sum_eq_single b]
  · simp
  · intro y hy; simp [single, Ne.symm hy]
  · intro x hx; exact Finset.sum_eq_zero fun y _ => by simp [single, Ne.symm hx]

/-- A combination of the units of an action by a matrix unit, with transposed indices, is the unit. -/
theorem sum_single_smul' {V : Type} [AddCommGroup V] [Module ℂ V] {β : I → J} (U : Units V β) (a b : I) (c : ℂ)
    (v : V) : ∑ x, ∑ y, (c • single a b (1 : ℂ)) x y • U.E y x v = c • U.E b a v := by
  rw [Fintype.sum_eq_single a, Fintype.sum_eq_single b]
  · simp
  · intro y hy; simp [single, Ne.symm hy]
  · intro x hx; exact Finset.sum_eq_zero fun y _ => by simp [single, Ne.symm hx]

/-- The value of `μ` on two multiplicity spaces is a multiple of the matrix unit between the two base points. -/
theorem μ_corner {j i : J} {j' : J'} {v : P} {w : P'} (hv : v ∈ corner S T base base' j j')
    (hw : w ∈ corner T' S' base' base j' i) :
    X.μ v w = X.μ v w (base j) (base i) • single (base j) (base i) 1 := by
  have h1 := corner_left X.comm hv
  have h2 := corner_right X.comm' hw
  rw [← single_mul_mul_single', ← X.μL _ _ rfl, ← X.μR _ _ rfl, h1, h2]

/-- The value of `ν` on two multiplicity spaces is a multiple of the matrix unit between the two base points. -/
theorem ν_corner {j' k' : J'} {i : J} {w : P'} {x : P} (hw : w ∈ corner T' S' base' base j' i)
    (hx : x ∈ corner S T base base' i k') :
    X.ν w x = X.ν w x (base' j') (base' k') • single (base' j') (base' k') 1 := by
  have h1 := corner_left X.comm' hw
  have h2 := corner_right X.comm hx
  rw [← single_mul_mul_single', ← X.νL _ _ rfl, ← X.νR _ _ rfl, h1, h2]

include X in
/-- The base points of different blocks are different. -/
theorem base'_ne {j' k' : J'} (h : j' ≠ k') : base' j' ≠ base' k' := fun e =>
  h (by rw [← X.base_blk' j', e, X.base_blk' k'])

variable [FiniteDimensional ℂ P] [FiniteDimensional ℂ P']

/-- **The pairing of two multiplicity spaces by `μ`**, at the base points of `j` and `i`. -/
def β (j i : J) (j' : J') :
    corner S T base base' j j' →ₗ[ℂ] corner T' S' base' base j' i →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun v w => X.μ v w (base j) (base i))
    (fun v v' w => by simp only [Submodule.coe_add, map_add, LinearMap.add_apply, Matrix.add_apply])
    (fun c v w => by simp only [Submodule.coe_smul, map_smul, LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul])
    (fun v w w' => by simp only [Submodule.coe_add, map_add, Matrix.add_apply])
    (fun c v w => by simp only [Submodule.coe_smul, map_smul, Matrix.smul_apply, smul_eq_mul])

/-- **The key identity** (the computation `∑ p ⊗ p' = ∑ μ(p ⊗ p') ξ_i ⊗ ζ_i` on the multiplicity spaces): for a split
`∑_m μ(ξ_m, ζ_m) = e_{base i, base i}` with `ξ_m` and `ζ_m` in multiplicity spaces, every pure tensor of
`Q_{jj'} ⊗ Q'_{j'i}` is its pairing times one fixed tensor. -/
theorem tmul_eq {M : Type} [Fintype M] (jj : M → J') (ξ : M → P) (ζ : M → P') (j i : J) (j' : J')
    (hξ : ∀ m, ξ m ∈ corner S T base base' i (jj m)) (hζ : ∀ m, ζ m ∈ corner T' S' base' base (jj m) i)
    (hsum : ∑ m, X.μ (ξ m) (ζ m) = single (base i) (base i) 1)
    (v : corner S T base base' j j') (w : corner T' S' base' base j' i) :
    v ⊗ₜ[ℂ] w = X.β j i j' v w • ∑ m, cornerProj base base' X.comm j j' (S.E (base j) (base i) (ξ m)) ⊗ₜ[ℂ]
      cornerProj base' base X.comm' j' i (ζ m) := by
  set γ : M → ℂ := fun m => X.ν w (ξ m) (base' j') (base' (jj m)) with hγ
  -- the split recovers `w`
  have e0 : ∑ m, ∑ a, ∑ b, X.ν w (ξ m) a b • T'.E a b (ζ m) = (w : P') := by
    rw [Finset.sum_congr rfl fun m _ => X.assoc' w (ξ m) (ζ m)]
    calc _ = ∑ a, ∑ b, (∑ m, X.μ (ξ m) (ζ m)) a b • S'.E b a (w : P') := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Matrix.sum_apply, Finset.sum_smul]
      _ = w := by
          have h3 := sum_single_smul' S' (base i) (base i) 1 (w : P')
          simp only [one_smul] at h3
          rw [hsum, h3, corner_right X.comm' w.2]
  have e1 : ∀ m, ∑ a, ∑ b, X.ν w (ξ m) a b • T'.E a b (ζ m) =
      γ m • T'.E (base' j') (base' (jj m)) (ζ m) := by
    intro m
    rw [X.ν_corner w.2 (hξ m), sum_single_smul]
  have e2 : ∀ m, γ m • T'.E (base' j') (base' (jj m)) (ζ m) =
      γ m • (cornerProj base' base X.comm' j' i (ζ m) : P') := by
    intro m
    by_cases h : jj m = j'
    · rw [← h, cornerProj_apply, mem_corner.mp (hζ m), corner_left X.comm' (hζ m)]
    · have : γ m = 0 := X.νblk _ _ _ _ (by rw [X.base_blk', X.base_blk']; exact Ne.symm h)
      rw [this, zero_smul, zero_smul]
  have hw : w = ∑ m, γ m • cornerProj base' base X.comm' j' i (ζ m) := by
    apply Subtype.ext
    rw [← e0, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [e1, e2, Submodule.coe_smul]
  -- the coefficients move to the first factor
  have hγv : ∀ m, γ m • v = X.β j i j' v w • cornerProj base base' X.comm j j' (S.E (base j) (base i) (ξ m)) := by
    intro m
    have hassoc := X.assoc v w (ξ m)
    rw [X.μ_corner v.2 w.2, sum_single_smul, X.ν_corner w.2 (hξ m), sum_single_smul'] at hassoc
    have key : X.β j i j' v w • S.E (base j) (base i) (ξ m) = γ m • T.E (base' (jj m)) (base' j') v := hassoc
    apply Subtype.ext
    rw [Submodule.coe_smul, Submodule.coe_smul, cornerProj_apply, ← map_smul (S.E (base j) (base j)),
      ← map_smul (T.E (base' j') (base' j')), key]
    by_cases h : jj m = j'
    · have hb : base' (jj m) = base' j' := by rw [h]
      rw [hb, map_smul, map_smul, T.mul_same _ _ _ rfl, mem_corner.mp v.2]
    · have : γ m = 0 := X.νblk _ _ _ _ (by rw [X.base_blk', X.base_blk']; exact Ne.symm h)
      rw [this, zero_smul, zero_smul, map_zero, map_zero]
  conv_lhs => rw [hw, TensorProduct.tmul_sum]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', hγv, ← TensorProduct.smul_tmul']

/-- The fixed tensor of the key identity. -/
def fixedTensor {M : Type} [Fintype M] (ξ : M → P) (ζ : M → P') (j i : J) (j' : J') :
    corner S T base base' j j' ⊗[ℂ] corner T' S' base' base j' i :=
  ∑ m, cornerProj base base' X.comm j j' (S.E (base j) (base i) (ξ m)) ⊗ₜ[ℂ] cornerProj base' base X.comm' j' i (ζ m)

/-- **Every tensor of `Q_{jj'} ⊗ Q'_{j'i}` is its pairing times the fixed tensor.** -/
theorem eq_smul_fixed {M : Type} [Fintype M] (jj : M → J') (ξ : M → P) (ζ : M → P') (j i : J) (j' : J')
    (hξ : ∀ m, ξ m ∈ corner S T base base' i (jj m)) (hζ : ∀ m, ζ m ∈ corner T' S' base' base (jj m) i)
    (hsum : ∑ m, X.μ (ξ m) (ζ m) = single (base i) (base i) 1)
    (x : corner S T base base' j j' ⊗[ℂ] corner T' S' base' base j' i) :
    x = TensorProduct.lift (X.β j i j') x • X.fixedTensor ξ ζ j i j' := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, zero_smul]
  | tmul v w => rw [TensorProduct.lift.tmul]; exact X.tmul_eq jj ξ ζ j i j' hξ hζ hsum v w
  | add x y hx hy => rw [map_add, add_smul, ← hx, ← hy]

/-- **The dimension of `Q_{jj'} ⊗ Q'_{j'i}` is the pairing of the fixed tensor**, `0` or `1`. -/
theorem finrank_eq_lift_fixed {M : Type} [Fintype M] (jj : M → J') (ξ : M → P) (ζ : M → P') (j i : J) (j' : J')
    (hξ : ∀ m, ξ m ∈ corner S T base base' i (jj m)) (hζ : ∀ m, ζ m ∈ corner T' S' base' base (jj m) i)
    (hsum : ∑ m, X.μ (ξ m) (ζ m) = single (base i) (base i) 1) :
    (finrank ℂ (corner S T base base' j j' ⊗[ℂ] corner T' S' base' base j' i) : ℂ) =
      TensorProduct.lift (X.β j i j') (X.fixedTensor ξ ζ j i j') := by
  set F := X.fixedTensor ξ ζ j i j'
  set βt := TensorProduct.lift (X.β j i j')
  have hall : ∀ x, x = βt x • F := X.eq_smul_fixed jj ξ ζ j i j' hξ hζ hsum
  by_cases h0 : βt F = 0
  · have hF : F = 0 := by rw [hall F, h0, zero_smul]
    have : Subsingleton (corner S T base base' j j' ⊗[ℂ] corner T' S' base' base j' i) :=
      ⟨fun x y => by rw [hall x, hall y, hF, smul_zero, smul_zero]⟩
    rw [Module.finrank_zero_of_subsingleton, h0, Nat.cast_zero]
  · have h1 : βt F = 1 := by
      have e := congrArg βt (hall F)
      rw [map_smul, smul_eq_mul] at e
      have e' : βt F * (βt F - 1) = 0 := by rw [mul_sub, mul_one, ← e, sub_self]
      rcases mul_eq_zero.mp e' with h | h
      · exact absurd h h0
      · exact sub_eq_zero.mp h
    have hF : F ≠ 0 := fun hF => h0 (by rw [hF, map_zero])
    have hle : finrank ℂ (corner S T base base' j j' ⊗[ℂ] corner T' S' base' base j' i) ≤ 1 :=
      finrank_le_one F fun x => ⟨βt x, (hall x).symm⟩
    have : Nontrivial (corner S T base base' j j' ⊗[ℂ] corner T' S' base' base j' i) := ⟨⟨F, 0, hF⟩⟩
    have hpos := Module.finrank_pos (R := ℂ) (M := corner S T base base' j j' ⊗[ℂ] corner T' S' base' base j' i)
    rw [h1, show finrank ℂ (corner S T base base' j j' ⊗[ℂ] corner T' S' base' base j' i) = 1 by omega,
      Nat.cast_one]

include X in
/-- **The matrix of the dimensions of the multiplicity spaces of `P` times that of `P'` is the identity**:
`∑_{j'} dim Q_{jj'} · dim Q'_{j'i} = [j = i]`. -/
theorem sum_finrank_mul (j i : J) :
    ∑ j', finrank ℂ (corner S T base base' j j') * finrank ℂ (corner T' S' base' base j' i) =
      if j = i then 1 else 0 := by
  obtain ⟨m₀, ξ₀, ζ₀, hs₀⟩ := X.μsurj i
  -- the split, cut to the multiplicity spaces
  let jj : Fin m₀ × I' → J' := fun p => blk' p.2
  let ξ : Fin m₀ × I' → P := fun p => S.E (base i) (base i) (T.E (base' (blk' p.2)) p.2 (ξ₀ p.1))
  let ζ : Fin m₀ × I' → P' := fun p => T'.E (base' (blk' p.2)) p.2 (S'.E (base i) (base i) (ζ₀ p.1))
  have hξ : ∀ p, ξ p ∈ corner S T base base' i (jj p) := fun p => by
    rw [mem_corner]
    change S.E (base i) (base i) (T.E (base' (blk' p.2)) (base' (blk' p.2))
      (S.E (base i) (base i) (T.E (base' (blk' p.2)) p.2 (ξ₀ p.1)))) = _
    rw [X.comm (base i) (base i) (base' (blk' p.2)), S.mul_same _ _ _ rfl, ← X.comm, T.mul_same _ _ _ rfl]
  have hζ : ∀ p, ζ p ∈ corner T' S' base' base (jj p) i := fun p => by
    rw [mem_corner]
    change T'.E (base' (blk' p.2)) (base' (blk' p.2)) (S'.E (base i) (base i)
      (T'.E (base' (blk' p.2)) p.2 (S'.E (base i) (base i) (ζ₀ p.1)))) = _
    rw [← X.comm', S'.mul_same _ _ _ rfl, T'.mul_same _ _ _ rfl]
  have hsum : ∑ p, X.μ (ξ p) (ζ p) = single (base i) (base i) 1 := by
    have e : ∀ p : Fin m₀ × I', X.μ (ξ p) (ζ p) =
        single (base i) (base i) 1 * X.μ (ξ₀ p.1) (T'.E p.2 p.2 (ζ₀ p.1)) * single (base i) (base i) 1 := by
      intro p
      change X.μ (S.E (base i) (base i) (T.E (base' (blk' p.2)) p.2 (ξ₀ p.1)))
        (T'.E (base' (blk' p.2)) p.2 (S'.E (base i) (base i) (ζ₀ p.1))) = _
      rw [X.μL _ _ rfl, X.comm', X.μR _ _ rfl, X.μbal, T'.mul_same _ _ _ (X.base_blk' _).symm, ← Matrix.mul_assoc]
    rw [Finset.sum_congr rfl fun p _ => e p, Fintype.sum_prod_type]
    simp only [← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, T'.sum]
    rw [hs₀, single_mul_single_same, one_mul, single_mul_single_same, one_mul]
  have hrank := fun j' => X.finrank_eq_lift_fixed jj ξ ζ j i j' hξ hζ hsum
  rw [Finset.sum_congr rfl fun j' _ => (Module.finrank_tensorProduct (R := ℂ) (S := ℂ)
    (M := corner S T base base' j j') (M' := corner T' S' base' base j' i)).symm]
  apply Nat.cast_injective (R := ℂ)
  push_cast
  simp only [hrank, fixedTensor, map_sum, TensorProduct.lift.tmul]
  change ∑ j', ∑ p, X.μ (cornerProj base base' X.comm j j' (S.E (base j) (base i) (ξ p)) : P)
    (cornerProj base' base X.comm' j' i (ζ p) : P') (base j) (base i) = _
  by_cases hji : j = i
  · subst hji
    rw [if_pos rfl, Finset.sum_comm]
    have hterm : ∀ p : Fin m₀ × I', ∑ j', X.μ (cornerProj base base' X.comm j j' (S.E (base j) (base j) (ξ p)) : P)
        (cornerProj base' base X.comm' j' j (ζ p) : P') (base j) (base j) = X.μ (ξ p) (ζ p) (base j) (base j) := by
      intro p
      rw [Fintype.sum_eq_single (jj p)]
      · rw [corner_left X.comm (hξ p), cornerProj_apply, cornerProj_apply, mem_corner.mp (hξ p),
          mem_corner.mp (hζ p)]
      · intro j' hj'
        have h0 : T.E (base' j') (base' j') (ξ p) = 0 := by
          rw [← corner_right X.comm (hξ p), T.mul_ne (X.base'_ne hj')]
        rw [corner_left X.comm (hξ p), cornerProj_apply, h0, map_zero, map_zero, LinearMap.zero_apply,
          Matrix.zero_apply]
    simp only [hterm]
    rw [← Matrix.sum_apply, hsum]
    simp [single]
  · rw [if_neg hji]
    refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun p _ => ?_
    exact X.μblk _ _ _ _ (by rw [X.base_blk, X.base_blk]; exact hji)

include X in
/-- **The other order**: `∑_j dim Q'_{j'j} · dim Q_{ji'} = [j' = i']`. -/
theorem sum_finrank_mul' (j' i' : J') :
    ∑ j, finrank ℂ (corner T' S' base' base j' j) * finrank ℂ (corner S T base base' j i') =
      if j' = i' then 1 else 0 :=
  X.swap.sum_finrank_mul j' i'

/-- **Two matrices of natural numbers that are inverse to each other are permutation matrices.** -/
theorem exists_equiv_of_mul_eq_one {K K' : Type} [Fintype K] [Fintype K'] [DecidableEq K] [DecidableEq K']
    (q : K → K' → ℕ) (q' : K' → K → ℕ) (h : ∀ j i, ∑ j', q j j' * q' j' i = if j = i then 1 else 0)
    (h' : ∀ j' i', ∑ j, q' j' j * q j i' = if j' = i' then 1 else 0) :
    ∃ σ : K ≃ K', ∀ j j', q j j' = if σ j = j' then 1 else 0 := by
  have hex : ∀ j, ∃ j', q j j' * q' j' j ≠ 0 := fun j => by
    obtain ⟨j', -, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
      (f := fun j' => q j j' * q' j' j) (by rw [h j j, if_pos rfl]; exact one_ne_zero)
    exact ⟨j', hj'⟩
  choose σ hσ using hex
  have hex' : ∀ j', ∃ k, q' j' k * q k j' ≠ 0 := fun j' => by
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
      (f := fun k => q' j' k * q k j') (by rw [h' j' j', if_pos rfl]; exact one_ne_zero)
    exact ⟨k, hk⟩
  -- the only nonzero entry of the row `j` of `q` is at `σ j`
  have hA : ∀ j j'', q j j'' ≠ 0 → j'' = σ j := by
    intro j j'' hq
    by_contra hne
    obtain ⟨k, hk⟩ := hex' j''
    have hk1 : q' j'' k ≠ 0 := left_ne_zero_of_mul hk
    have hjk : j = k := by
      by_contra hjk
      have hle := Finset.single_le_sum (f := fun j' => q j j' * q' j' k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j'')
      rw [h j k, if_neg hjk] at hle
      exact Nat.mul_ne_zero hq hk1 (Nat.le_zero.mp hle)
    subst hjk
    have hle := Finset.add_le_sum (f := fun j' => q j j' * q' j' j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (σ j)) (Finset.mem_univ j'') (Ne.symm hne)
    rw [h j j, if_pos rfl] at hle
    have h1 := Nat.pos_of_ne_zero (hσ j)
    have h2 := Nat.pos_of_ne_zero (Nat.mul_ne_zero hq hk1)
    omega
  have hone : ∀ j, q j (σ j) = 1 := by
    intro j
    have hs := h j j
    rw [if_pos rfl, Fintype.sum_eq_single (σ j) fun j' hj' => by
      rw [show q j j' = 0 from by_contra fun hq => hj' (hA j j' hq), zero_mul]] at hs
    exact Nat.eq_one_of_mul_eq_one_right hs
  have hinj : Function.Injective σ := by
    intro j k hjk
    by_contra hne
    have hle := Finset.add_le_sum (f := fun l => q' (σ j) l * q l (σ j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j) (Finset.mem_univ k) hne
    rw [h' (σ j) (σ j), if_pos rfl] at hle
    have h1 := Nat.pos_of_ne_zero (hσ j)
    have h2 := Nat.pos_of_ne_zero (hσ k)
    rw [← hjk] at h2
    rw [mul_comm] at h1 h2
    omega
  have hsurj : Function.Surjective σ := by
    intro j'
    obtain ⟨k, hk⟩ := hex' j'
    exact ⟨k, (hA k j' (right_ne_zero_of_mul hk)).symm⟩
  refine ⟨Equiv.ofBijective σ (show Function.Bijective σ from ⟨hinj, hsurj⟩), fun j j' => ?_⟩
  change q j j' = if σ j = j' then 1 else 0
  split_ifs with hj
  · rw [← hj, hone]
  · exact by_contra fun hq => hj (hA j j' hq).symm

include X in
/-- **Permutation multiplicities** (Section 17.6, Lemma 17.21, the colour wire): there
is a bijection `σ` from the blocks of `B` to those of `B'` such that the multiplicity space `Q_{jj'}` of `P` has
dimension `1` for `j' = σ j` and is zero otherwise. -/
theorem exists_perm :
    ∃ σ : J ≃ J', ∀ j j', finrank ℂ (corner S T base base' j j') = if σ j = j' then 1 else 0 :=
  exists_equiv_of_mul_eq_one _ _ X.sum_finrank_mul X.sum_finrank_mul'

end InvertibleSlots

end Invertible

/-! ## The structures are satisfiable: the diagonal model with two blocks -/

section Diagonal

/-- The matrix units of `ℂ² = M_1 ⊕ M_1` acting on `ℂ²`: `E a a` is the coordinate projection, `E a b = 0` for
`a ≠ b`. -/
def diagE (a b : Fin 2) : Module.End ℂ (Fin 2 → ℂ) where
  toFun v i := if a = b ∧ i = a then v i else 0
  map_add' v w := by
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem diagE_apply (a b : Fin 2) (v : Fin 2 → ℂ) (i : Fin 2) :
    diagE a b v i = if a = b ∧ i = a then v i else 0 := rfl

/-- **The diagonal matrix units**: two blocks of size one, on `ℂ²`. -/
def diagUnits : Units (Fin 2 → ℂ) (id : Fin 2 → Fin 2) where
  E := diagE
  mul a b c d v := by
    funext i
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases i <;> simp [diagE_apply]
  off a b h := by
    refine LinearMap.ext fun v => funext fun i => ?_
    change diagE a b v i = 0
    rw [diagE_apply, if_neg fun h' => h h'.1]
  sum v := by
    funext i
    fin_cases i <;> simp [Fin.sum_univ_two, diagE_apply]

/-- The pointwise product as a diagonal matrix. -/
def diagProd : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.mk₂ ℂ (fun ξ ζ => Matrix.diagonal fun i => ξ i * ζ i)
    (fun ξ ξ' ζ => by
      ext i j; simp only [Matrix.diagonal_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> ring)
    (fun c ξ ζ => by
      ext i j; simp only [Matrix.diagonal_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (fun ξ ζ ζ' => by
      ext i j; simp only [Matrix.diagonal_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> ring)
    (fun c ξ ζ => by
      ext i j; simp only [Matrix.diagonal_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)

theorem diagProd_apply (ξ ζ : Fin 2 → ℂ) : diagProd ξ ζ = Matrix.diagonal fun i => ξ i * ζ i := rfl

theorem diagProd_left (a b : Fin 2) (hab : id a = id b) (ξ ζ : Fin 2 → ℂ) :
    diagProd (diagE a b ξ) ζ = single a b 1 * diagProd ξ ζ := by
  ext i j
  rw [diagProd_apply, diagProd_apply, Matrix.mul_apply]
  have h : a = b := hab
  subst h
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.single_apply, diagE_apply]

theorem diagProd_right (a b : Fin 2) (hab : id a = id b) (ξ ζ : Fin 2 → ℂ) :
    diagProd ξ (diagE a b ζ) = diagProd ξ ζ * single b a 1 := by
  ext i j
  rw [diagProd_apply, diagProd_apply, Matrix.mul_apply]
  have h : a = b := hab
  subst h
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.single_apply, diagE_apply]

theorem diagProd_bal (a b : Fin 2) (ξ ζ : Fin 2 → ℂ) :
    diagProd (diagE a b ξ) ζ = diagProd ξ (diagE b a ζ) := by
  ext i j
  rw [diagProd_apply, diagProd_apply]
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply, diagE_apply]

theorem diag_assoc (ξ ζ ξ' : Fin 2 → ℂ) :
    ∑ a, ∑ b, (Matrix.diagonal fun i => ξ i * ζ i) a b • diagE a b ξ' =
      ∑ a, ∑ b, (Matrix.diagonal fun i => ζ i * ξ' i) a b • diagE b a ξ := by
  funext i
  fin_cases i <;> simp [Fin.sum_univ_two, Matrix.diagonal_apply, diagE_apply] <;> ring

theorem diag_single_sum (j : Fin 2) :
    ∑ _k : Fin 1, diagProd (Pi.single j 1 : Fin 2 → ℂ) (Pi.single j 1 : Fin 2 → ℂ) = single (id j) (id j) 1 := by
  rw [Fin.sum_univ_one, diagProd_apply]
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal_apply, Matrix.single_apply]

/-- **The diagonal model is an instance of the invertible slots**: `ℂ²` as a bimodule over `ℂ²` on both sides, with
the pointwise product. -/
def diagInvertibleSlots : InvertibleSlots (id : Fin 2 → Fin 2) (id : Fin 2 → Fin 2) diagUnits diagUnits
    diagUnits diagUnits where
  base_blk _ := rfl
  base_blk' _ := rfl
  comm a b c d v := by
    funext i
    change diagE a b (diagE c d v) i = diagE c d (diagE a b v) i
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases i <;> simp [diagE_apply]
  comm' a b c d v := by
    funext i
    change diagE a b (diagE c d v) i = diagE c d (diagE a b v) i
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases i <;> simp [diagE_apply]
  μ := diagProd
  ν := diagProd
  μL := diagProd_left
  μR := diagProd_right
  μbal := diagProd_bal
  μblk ξ ζ a b h := by
    rw [diagProd_apply]
    exact Matrix.diagonal_apply_ne _ h
  μsurj j := ⟨1, fun _ => (Pi.single j 1 : Fin 2 → ℂ), fun _ => (Pi.single j 1 : Fin 2 → ℂ), diag_single_sum j⟩
  νL := diagProd_left
  νR := diagProd_right
  νbal := diagProd_bal
  νblk ζ ξ a b h := by
    rw [diagProd_apply]
    exact Matrix.diagonal_apply_ne _ h
  νsurj j := ⟨1, fun _ => (Pi.single j 1 : Fin 2 → ℂ), fun _ => (Pi.single j 1 : Fin 2 → ℂ), diag_single_sum j⟩
  assoc ξ ζ ξ' := diag_assoc ξ ζ ξ'
  assoc' ζ ξ ζ' := diag_assoc ζ ξ ζ'

/-- **Non-vacuity**: with two blocks the space `ℂ²` is nonzero, and every multiplicity space of the diagonal model at
two equal blocks is one-dimensional. -/
theorem diag_two_blocks_nontrivial :
    (Pi.single 0 1 : Fin 2 → ℂ) ≠ 0 ∧ ∀ j : Fin 2,
      finrank ℂ (corner diagUnits diagUnits (id : Fin 2 → Fin 2) (id : Fin 2 → Fin 2) j j) = 1 := by
  refine ⟨fun h => by simpa using congrFun h 0, fun j => ?_⟩
  obtain ⟨σ, hσ⟩ := InvertibleSlots.exists_perm diagInvertibleSlots
  have hcorner : (Pi.single j 1 : Fin 2 → ℂ) ∈
      corner diagUnits diagUnits (id : Fin 2 → Fin 2) (id : Fin 2 → Fin 2) j j := by
    rw [mem_corner]
    funext i
    change diagE j j (diagE j j (Pi.single j 1)) i = (Pi.single j 1 : Fin 2 → ℂ) i
    fin_cases j <;> fin_cases i <;> simp [diagE_apply]
  have hne : finrank ℂ (corner diagUnits diagUnits (id : Fin 2 → Fin 2) (id : Fin 2 → Fin 2) j j) ≠ 0 := by
    intro h0
    have hsub := Submodule.finrank_eq_zero.mp h0
    rw [hsub] at hcorner
    have h1 : (Pi.single j 1 : Fin 2 → ℂ) = 0 := (Submodule.mem_bot ℂ).mp hcorner
    simpa using congrFun h1 j
  rw [hσ j j] at hne ⊢
  split_ifs with h
  · rfl
  · exact absurd (if_neg h) hne

end Diagonal

end SymPlGH.Paper.Section17

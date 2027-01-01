module

public import SymPlGH.Paper.Section14StepsWireTypes

/-!
# The class wires as strings of equal wires, and the boxes of the entrance (Section 14.4, Lemma 14.19)

For a wire type `t` of a wire system `S` the class wire of half-degree `j` is the string of `j` copies of
`t` (`List.replicate j t`); a form `u` on `t` gives the form `u^{⊗ j}` on it (`powVec`).

* `powVec_vecMul_L`, `powVec_vecMul_R` ((E1) for strings): if `u ∘ P_{xx} = u` on one wire, then
  `u^{⊗ j} ∘ P_{xx} = u^{⊗ j}` on the string of `j` wires, by (14.crossown) applied from the last wire to the
  first.
* `splitBox`, `split_entrance` ((E2)): for `j ≥ 2` the box `s_j` is the cup of the class wire read on
  `𝕐_j 𝕐_1^∨ 𝕐_{j-1}^∨`; for `j = 1` it is `c^h ∑_I d_I ⊗ g_I ⊗ g_I^{⊗ h}`, for a family `g_I` with a dual
  family `d_I`, when the forms are `u_x = c α_x g_{cl x}` with `α_x^h = 1`.
* `weightBox`, `weight_entrance` ((E3)): `w_f = ∑_I c^j g_I^{⊗ j} ⊗ h_I`, when the readout takes the value
  `α_x^j f(x) [cl x = I]` on `h_I`.
* `edgeBox`, `edge_entrance` ((E4)): `e = ∑_J d'_J ⊗ ε_J`, when `(v'_{1,y} ⊗ v_{1,x})` pairs `d'_J ⊗ ε_J` to
  `C(x, y)^2` at `J = cl' y`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsEntranceBoxes

open Matrix SymPlGH.Paper.StepsWireSystem SymPlGH.Paper.StepsSquareRange
open scoped Kronecker

section Algebra

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem vecMul_kron (u : X → ℂ) (w : Y → ℂ) (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) :
    (fun p : X × Y => u p.1 * w p.2) ᵥ* (A ⊗ₖ B) = fun q => (u ᵥ* A) q.1 * (w ᵥ* B) q.2 := by
  funext q
  simp only [vecMul, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem kron_mulVec (u : X → ℂ) (w : Y → ℂ) (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) :
    (A ⊗ₖ B) *ᵥ (fun p : X × Y => u p.1 * w p.2) = fun q => (A *ᵥ u) q.1 * (B *ᵥ w) q.2 := by
  funext q
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem vecMul_sum' {κ : Type} [Fintype κ] (v : X → ℂ) (A : κ → Matrix X X ℂ) :
    v ᵥ* (∑ k, A k) = ∑ k, v ᵥ* A k := by
  funext q
  simp only [vecMul, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **(14.crossown)** for one wire: `u ∘ P_{xx} = u` gives `u ∘ P_{zx} = [z = x] u`. -/
theorem vecMul_cross [DecidableEq X] {L : ι → ι → Matrix X X ℂ} (hL : PassageArray L) (u : X → ℂ) (x : ι)
    (hu : u ᵥ* L x x = u) (z : ι) : u ᵥ* L z x = if z = x then u else 0 := by
  calc u ᵥ* L z x = (u ᵥ* L x x) ᵥ* L z x := by rw [hu]
    _ = u ᵥ* (L x x * L z x) := vecMul_vecMul _ _ _
    _ = _ := by
      rw [hL.col]
      by_cases h : z = x
      · subst h; simp [hu]
      · simp [h, Ne.symm h]

end Algebra

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℂ} (S : WireSystem C)

/-- (W2) for every wire type of the system, a base type or the dual of one. -/
theorem wt_isPassed (p : S.T × Bool) : (S.wt p).IsPassed := by
  obtain ⟨t, b⟩ := p
  cases b
  · exact S.W2 t
  · exact WireType.isPassed_dual (S.W2 t)

section Powers

variable (t : S.T × Bool)

/-- **The form `u^{⊗ j}`** on the string of `j` copies of the wire type `t`. -/
def powVec (u : (S.wt t).X → ℂ) : ∀ j : ℕ, (S.wire (List.replicate j t)).X → ℂ
  | 0 => fun _ => 1
  | 1 => u
  | j + 2 => fun p => u p.1 * powVec u (j + 1) p.2

theorem powVec_zero (u : (S.wt t).X → ℂ) (ν : (S.wire (List.replicate 0 t)).X) : powVec S t u 0 ν = 1 :=
  rfl

theorem powVec_one (u : (S.wt t).X → ℂ) (p : (S.wire (List.replicate 1 t)).X) : powVec S t u 1 p = u p :=
  rfl

theorem powVec_succ (u : (S.wt t).X → ℂ) (j : ℕ) (p : (S.wire (List.replicate (j + 2) t)).X) :
    powVec S t u (j + 2) p = u p.1 * powVec S t u (j + 1) p.2 :=
  rfl

theorem powVec_smul (a : ℂ) (u : (S.wt t).X → ℂ) :
    ∀ (j : ℕ) (ν : (S.wire (List.replicate j t)).X), powVec S t (a • u) j ν = a ^ j * powVec S t u j ν
  | 0, ν => by rw [powVec_zero, powVec_zero, pow_zero, mul_one]
  | 1, ν => by rw [powVec_one, powVec_one, pow_one]; rfl
  | j + 2, ν => by
    rw [powVec_succ, powVec_succ, powVec_smul a u (j + 1), Pi.smul_apply, smul_eq_mul, pow_succ]
    ring

/-- Reading a vector of the string of `m` copies as one of `m'` copies, for `m = m'`. -/
def recast {m m' : ℕ} (e : m = m') (ν : (S.wire (List.replicate m t)).X) : (S.wire (List.replicate m' t)).X :=
  e ▸ ν

theorem powVec_recast (u : (S.wt t).X → ℂ) {m m' : ℕ} (e : m = m') (ν : (S.wire (List.replicate m t)).X) :
    powVec S t u m' (recast S t e ν) = powVec S t u m ν := by
  subst e; rfl

/-- Appending one wire at the end: `(ν, μ) ↦ ν μ`, from the strings of `n` and `1` copies to that of
`n + 1` copies. -/
def snoc : ∀ n : ℕ, (S.wire (List.replicate n t)).X → (S.wt t).X → (S.wire (List.replicate (n + 1) t)).X
  | 0 => fun _ μ => μ
  | 1 => fun a μ => ((a, μ) : (S.wt t).X × (S.wt t).X)
  | n + 2 => fun p μ => ((p.1, snoc (n + 1) p.2 μ) : (S.wt t).X × (S.wire (List.replicate (n + 2) t)).X)

theorem powVec_snoc (u : (S.wt t).X → ℂ) :
    ∀ (n : ℕ) (ν : (S.wire (List.replicate n t)).X) (μ : (S.wt t).X),
      powVec S t u (n + 1) (snoc S t n ν μ) = powVec S t u n ν * u μ
  | 0, ν, μ => by rw [powVec_zero, one_mul]; rfl
  | 1, ν, μ => rfl
  | n + 2, ν, μ => by
    change u ν.1 * powVec S t u (n + 2) (snoc S t (n + 1) ν.2 μ) = u ν.1 * powVec S t u (n + 1) ν.2 * u μ
    rw [powVec_snoc u (n + 1) ν.2 μ, mul_assoc]

/-- **(E1) for a string of two wires**, the left colour: if `u ∘ P_{zx} = [z = x] u` on the first wire and
`w ∘ P_{xx} = w` on the second, then `(u ⊗ w) ∘ P_{xx} = u ⊗ w` on the string. -/
theorem join_vecMul_L' {V W : WireType ι} (u : V.X → ℂ) (w : W.X → ℂ) (x : ι)
    (hu : ∀ z, u ᵥ* V.L z x = if z = x then u else 0) (hw : w ᵥ* W.L x x = w) :
    (fun p : V.X × W.X => u p.1 * w p.2) ᵥ* (WireType.join V W).L x x = fun p => u p.1 * w p.2 := by
  change _ ᵥ* (∑ x₁, V.L x₁ x ⊗ₖ W.L x x₁) = _
  rw [vecMul_sum']
  simp only [vecMul_kron, hu]
  rw [Finset.sum_eq_single x (fun b _ hb => by funext q; simp [hb]) (by simp)]
  simp only [if_true, hw]
  rfl

/-- **(E1) for a string of two wires**, the right colour. -/
theorem join_vecMul_R' {V W : WireType ι} (u : V.X → ℂ) (w : W.X → ℂ) (y : ι)
    (hu : ∀ z, u ᵥ* V.R z y = if z = y then u else 0) (hw : w ᵥ* W.R y y = w) :
    (fun p : V.X × W.X => u p.1 * w p.2) ᵥ* (WireType.join V W).R y y = fun p => u p.1 * w p.2 := by
  change _ ᵥ* (∑ y₁, V.R y₁ y ⊗ₖ W.R y y₁) = _
  rw [vecMul_sum']
  simp only [vecMul_kron, hu]
  rw [Finset.sum_eq_single y (fun b _ hb => by funext q; simp [hb]) (by simp)]
  simp only [if_true, hw]
  rfl

theorem join_vecMul_L {V W : WireType ι} (hV : PassageArray V.L) (u : V.X → ℂ) (w : W.X → ℂ) (x : ι)
    (hu : u ᵥ* V.L x x = u) (hw : w ᵥ* W.L x x = w) :
    (fun p : V.X × W.X => u p.1 * w p.2) ᵥ* (WireType.join V W).L x x = fun p => u p.1 * w p.2 :=
  join_vecMul_L' u w x (vecMul_cross hV u x hu) hw

theorem join_vecMul_R {V W : WireType ι} (hV : PassageArray V.R) (u : V.X → ℂ) (w : W.X → ℂ) (y : ι)
    (hu : u ᵥ* V.R y y = u) (hw : w ᵥ* W.R y y = w) :
    (fun p : V.X × W.X => u p.1 * w p.2) ᵥ* (WireType.join V W).R y y = fun p => u p.1 * w p.2 :=
  join_vecMul_R' u w y (vecMul_cross hV u y hu) hw

theorem one_vecMul_empty_L (x : ι) :
    (fun _ => (1 : ℂ)) ᵥ* (WireType.empty (ι := ι)).L x x = fun _ => 1 := by
  funext p
  cases p
  simp [WireType.empty, vecMul, dotProduct]
  rfl

theorem one_vecMul_empty_R (y : ι) :
    (fun _ => (1 : ℂ)) ᵥ* (WireType.empty (ι := ι)).R y y = fun _ => 1 := by
  funext p
  cases p
  simp [WireType.empty, vecMul, dotProduct]
  rfl

/-- **(E1) for the string of `j` wires**, the left colour. -/
theorem powVec_vecMul_L (u : (S.wt t).X → ℂ) (x : ι) (hu : u ᵥ* (S.wt t).L x x = u) :
    ∀ j : ℕ, powVec S t u j ᵥ* (S.wire (List.replicate j t)).L x x = powVec S t u j
  | 0 => one_vecMul_empty_L x
  | 1 => hu
  | j + 2 => join_vecMul_L (wt_isPassed S t).1 u (powVec S t u (j + 1)) x hu (powVec_vecMul_L u x hu (j + 1))

/-- **(E1) for the string of `j` wires**, the right colour. -/
theorem powVec_vecMul_R (u : (S.wt t).X → ℂ) (y : ι) (hu : u ᵥ* (S.wt t).R y y = u) :
    ∀ j : ℕ, powVec S t u j ᵥ* (S.wire (List.replicate j t)).R y y = powVec S t u j
  | 0 => one_vecMul_empty_R y
  | 1 => hu
  | j + 2 => join_vecMul_R (wt_isPassed S t).2 u (powVec S t u (j + 1)) y hu (powVec_vecMul_R u y hu (j + 1))

end Powers

theorem prevHalf_one (h : ℕ) : prevHalf h 1 = h := by simp [prevHalf]

theorem prevHalf_add_two (h j : ℕ) : prevHalf h (j + 2) = j + 1 := by
  unfold prevHalf
  rw [if_neg (by omega)]
  omega

section Boxes

variable (t : S.T × Bool) {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- **The boxes `s_j`** on `𝕐_j 𝕐_1^∨ 𝕐_{p(j)}^∨`: for `j = 1` the vector `c^h ∑_I d_I ⊗ g_I ⊗ g_I^{⊗ h}`, for
`j ≥ 2` the cup of `𝕐_j`. -/
def splitBox (h : ℕ) (c : ℂ) (g d : Cl → (S.wt t).X → ℂ) :
    ∀ j : ℕ, (WireType.join (S.wire (List.replicate j t))
      (WireType.join (S.wire (List.replicate 1 t)) (S.wire (List.replicate (prevHalf h j) t)))).X → ℂ
  | 0 => fun _ => 0
  | 1 => fun p => c ^ h * ∑ I, d I p.1 * g I p.2.1 * powVec S t (g I) (prevHalf h 1) p.2.2
  | j + 2 => fun p => @ite _ (p.1 = snoc S t (j + 1) (recast S t (prevHalf_add_two h j) p.2.2) p.2.1)
      (Classical.propDecidable _) 1 0

/-- **(E2)**: `(u_x^{⊗ j} ⊗ 1 ⊗ 1) s_j = u_x ⊗ u_x^{⊗ p(j)}`. -/
theorem split_entrance (h : ℕ) (c : ℂ) (g d : Cl → (S.wt t).X → ℂ)
    (dual : ∀ I I', ∑ ξ, g I ξ * d I' ξ = if I = I' then 1 else 0) (cl : ι → Cl) (α : ι → ℂ)
    (roots : ∀ x, α x ^ h = 1) (u : ι → (S.wt t).X → ℂ) (hu : ∀ x, u x = (c * α x) • g (cl x))
    (j : ℕ) (hj : 1 ≤ j) (x : ι) (μ : (S.wt t).X)
    (ν : (S.wire (List.replicate (prevHalf h j) t)).X) :
    ∑ ξ, powVec S t (u x) j ξ * splitBox S t h c g d j (ξ, μ, ν) =
      powVec S t (u x) 1 μ * powVec S t (u x) (prevHalf h j) ν := by
  match j, hj, ν with
  | 1, _, ν =>
    have hd : ∀ I, ∑ ξ, u x ξ * d I ξ = (c * α x) * if cl x = I then 1 else 0 := fun I => by
      rw [hu x, ← dual (cl x) I, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ξ _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    have lhs : ∑ ξ, powVec S t (u x) 1 ξ * splitBox S t h c g d 1 (ξ, μ, ν) =
        ∑ ξ : (S.wt t).X, u x ξ * (c ^ h * ∑ I, d I ξ * g I μ * powVec S t (g I) (prevHalf h 1) ν) := rfl
    rw [lhs]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ I, ∑ ξ, u x ξ * (c ^ h * (d I ξ * g I μ * powVec S t (g I) (prevHalf h 1) ν)) =
        (∑ ξ, u x ξ * d I ξ) * (c ^ h * g I μ * powVec S t (g I) (prevHalf h 1) ν) := fun I => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun ξ _ => by ring
    simp only [this, hd, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    have hαp : α x ^ prevHalf h 1 = 1 := by rw [prevHalf_one]; exact roots x
    change _ = u x μ * powVec S t (u x) (prevHalf h 1) ν
    rw [hu x, powVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow, hαp,
      show c ^ h = c ^ prevHalf h 1 by rw [prevHalf_one]]
    ring
  | j + 2, _, ν =>
    let ξ₀ := snoc S t (j + 1) (recast S t (prevHalf_add_two h j) ν) μ
    have one : splitBox S t h c g d (j + 2) (ξ₀, μ, ν) = 1 := by
      show @ite ℂ _ (Classical.propDecidable _) 1 0 = 1
      exact if_pos rfl
    rw [Fintype.sum_eq_single ξ₀ (fun ξ hξ => by
      have : splitBox S t h c g d (j + 2) (ξ, μ, ν) = 0 := by
        show @ite ℂ (ξ = ξ₀) (Classical.propDecidable _) 1 0 = 0
        exact if_neg hξ
      rw [this, mul_zero]), one, mul_one, powVec_snoc, powVec_recast]
    exact mul_comm _ _

/-- **The boxes `w_f`** on `𝕐_j^∨ 𝕏_f`: `∑_I c^j g_I^{⊗ j} ⊗ h_I`. -/
def weightBox (c : ℂ) (g : Cl → (S.wt t).X → ℂ) (j : ℕ) (Z : WireType ι) (hv : Cl → Z.X → ℂ) :
    (WireType.join (S.wire (List.replicate j t)) Z).X → ℂ :=
  fun p => ∑ I, c ^ j * powVec S t (g I) j p.1 * hv I p.2

/-- **(E3)**: `(1 ⊗ k_x) w_f = f(x) u_x^{⊗ j}`, when `k_x(h_I) = α_x^j f(x) [cl x = I]`. -/
theorem weight_entrance (c : ℂ) (g : Cl → (S.wt t).X → ℂ) (cl : ι → Cl) (α : ι → ℂ)
    (u : ι → (S.wt t).X → ℂ) (hu : ∀ x, u x = (c * α x) • g (cl x)) (j : ℕ) (Z : WireType ι)
    (hv : Cl → Z.X → ℂ) (k : ι → Z.X → ℂ) (f : ι → ℂ)
    (hk : ∀ x I, ∑ ζ, hv I ζ * k x ζ = α x ^ j * f x * if cl x = I then 1 else 0)
    (x : ι) (μ : (S.wire (List.replicate j t)).X) :
    ∑ ζ, weightBox S t c g j Z hv (μ, ζ) * k x ζ = f x * powVec S t (u x) j μ := by
  simp only [weightBox, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ I, ∑ ζ, c ^ j * powVec S t (g I) j μ * hv I ζ * k x ζ =
      c ^ j * powVec S t (g I) j μ * ∑ ζ, hv I ζ * k x ζ := fun I => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ζ _ => by ring
  simp only [this, hk, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [hu x, powVec_smul, mul_pow]
  ring

/-- **The box `e`** on `𝕐'_1 𝕐_1`: `∑_J d'_J ⊗ ε_J`. -/
def edgeBox (tR tL : S.T × Bool) (dR : Cl → (S.wt tR).X → ℂ) (ε : Cl → (S.wt tL).X → ℂ) :
    (WireType.join (S.wire (List.replicate 1 tR)) (S.wire (List.replicate 1 tL))).X → ℂ :=
  fun p => ∑ J, dR J p.1 * ε J p.2

/-- **(E4)**: `(u'_y ⊗ u_x) e = C(x, y)^2`. -/
theorem edge_entrance (tR tL : S.T × Bool) (cR cL : ℂ) (gR dR : Cl → (S.wt tR).X → ℂ)
    (dualR : ∀ J J', ∑ μ, gR J μ * dR J' μ = if J = J' then 1 else 0) (gL ε : Cl → (S.wt tL).X → ℂ)
    (κ : Cl → Cl → ℂ) (hκ : ∀ I J, ∑ ν, gL I ν * ε J ν = κ I J) (clL clR : ι → Cl) (α β : ι → ℂ)
    (uR : ι → (S.wt tR).X → ℂ) (huR : ∀ y, uR y = (cR * β y) • gR (clR y))
    (uL : ι → (S.wt tL).X → ℂ) (huL : ∀ x, uL x = (cL * α x) • gL (clL x))
    (sq : ∀ x y, cR * β y * (cL * α x) * κ (clL x) (clR y) = C x y ^ 2) (x y : ι) :
    ∑ μ, ∑ ν, powVec S tR (uR y) 1 μ * powVec S tL (uL x) 1 ν * edgeBox S tR tL dR ε (μ, ν) = C x y ^ 2 := by
  have hR : ∀ J, ∑ μ, uR y μ * dR J μ = (cR * β y) * if clR y = J then 1 else 0 := fun J => by
    rw [huR y, ← dualR (clR y) J, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  have hL : ∀ J, ∑ ν, uL x ν * ε J ν = (cL * α x) * κ (clL x) J := fun J => by
    rw [huL x, ← hκ (clL x) J, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  have lhs : ∑ μ, ∑ ν, powVec S tR (uR y) 1 μ * powVec S tL (uL x) 1 ν * edgeBox S tR tL dR ε (μ, ν) =
      ∑ J, (∑ μ, uR y μ * dR J μ) * (∑ ν, uL x ν * ε J ν) := by
    change ∑ μ : (S.wt tR).X, ∑ ν : (S.wt tL).X, uR y μ * uL x ν * ∑ J, dR J μ * ε J ν = _
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun μ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => by ring
  rw [lhs]
  simp only [hR, hL, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← sq x y]
  ring

end Boxes

end SymPlGH.Paper.StepsEntranceBoxes

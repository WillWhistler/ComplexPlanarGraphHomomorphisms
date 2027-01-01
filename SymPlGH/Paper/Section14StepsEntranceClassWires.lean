module

public import SymPlGH.Paper.Section14StepsEntranceBoxes
public import SymPlGH.Paper.Section14StepsWeightStrings

@[expose] public section

attribute [local simp] Function.swap

/-!
# The class wires `𝕮 = 𝕎^{(1)} 𝕹_R`, `𝕮'^∨`, their forms, and the vectors of the entrance (Lemma 14.19)

With square classes `Q` of `C` (Lemma 14.12), the range of the squares `𝕎^{(a)}` is the wire type with
the basis `e^{(-1)}_J` and the passages `L^{(a)}`, `R^{(a)}` (`sqType`). For a wire `𝕹_R` with a vector
`β_R` (a displacement wire of the right side with its base vector) the class wire of half-degree `1` of the left
side is `𝕮 = 𝕎^{(1)} 𝕹_R` (`classWireL`), with the form `v_{1,x} = √(n/t) ⟨p_x ⊗ β_R, ·⟩` (`classFormL`); for
`𝕹_L`, `β_L` the class wire of the right side is `𝕮'^∨`, `𝕮' = 𝕎^{(1)} 𝕹_L` (`classWireR`), with the form
`v'_{1,y} = q_y ⊗ β_L` read on `𝕮'^∨` (`classFormR`).

* `classFormL_vecMul`, `classFormR_vecMul` ((E1) for one wire): `v_{1,x} ∘ P_{xx}[𝕮] = v_{1,x}`, from `p_x`
  matched at `x` and `β_R` transparent to the left colour (B1); `v'_{1,y} ∘ P'_{yy}[𝕮'^∨] = v'_{1,y}`, from `q_y`
  matched at `y` and (B1) for `β_L`.
* `classFormL_eq_frame`, `classFormR_eq_frame`: `v_{1,x} = √(n/t) α_x (p_{ιx} ⊗ β_R)^∨` (14.pframe) and
  `v'_{1,y} = β_y (e^{(-1)}_{ȷy} ⊗ β_L)`.
* `frameL_dual`, `frameR_dual`: the families `(p_I ⊗ β_R)` and `(e^{(-1)}_J ⊗ β_L)` are orthonormal (the dual
  families of the boxes `s_1`).
* `frameL_edge`, `edge_square`: `(p_I ⊗ β_R)^∨ (e^{(-1)}_J ⊗ β_R) = conj p_I(J)`, and
  `β_y √(n/t) α_x conj p_{ιx}(ȷy) = C(x, y)^2` (14.pframe, Lemma 14.12): the identity of (E4).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsEntranceBoxes

open Matrix SymPlGH.Paper.StepsWireSystem SymPlGH.Paper.StepsSquareRange SymPlGH.Paper.StepsRuns
open SymPlGH.Paper.StepsSquareRange.SquareClasses
open scoped Kronecker ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Cl : Type} [Fintype Cl] [DecidableEq Cl]
  {C : Matrix ι ι ℂ} (Q : SquareClasses C Cl)

theorem sum_mulVec' {X κ : Type} [Fintype X] [Fintype κ] (A : κ → Matrix X X ℂ) (v : X → ℂ) :
    (∑ k, A k) *ᵥ v = ∑ k, A k *ᵥ v := by
  funext q
  simp only [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem sum_join {V W : WireType ι} (F : (WireType.join V W).X → ℂ) :
    ∑ p, F p = ∑ a : V.X, ∑ b : W.X, F (a, b) :=
  Fintype.sum_prod_type F

/-- **The class wire `𝕮 = 𝕎^{(1)} 𝕹_R`** of half-degree `1` of the left side. -/
def classWireL (N : WireType ι) : WireType ι := WireType.join (sqType Q 1) N

/-- **The class wire `𝕮'^∨`**, `𝕮' = 𝕎^{(1)} 𝕹_L`, of half-degree `1` of the right side. -/
def classWireR (N : WireType ι) : WireType ι := (WireType.join (sqType Q 1) N).dual

variable {N : WireType ι}

/-- The vectors `p_I ⊗ β_R` of `𝕮`. -/
def frameL (βR : N.X → ℂ) (I : Cl) : (classWireL Q N).X → ℂ := fun q : Cl × N.X => Q.pI I q.1 * βR q.2

/-- The forms `(p_I ⊗ β_R)^∨` of unit vectors. -/
def coframeL (βR : N.X → ℂ) (I : Cl) : (classWireL Q N).X → ℂ := fun q : Cl × N.X => star (frameL Q βR I q)

/-- The vectors `e^{(-1)}_J ⊗ β_R` of `𝕮`. -/
def edgeVecL (βR : N.X → ℂ) (J : Cl) : (classWireL Q N).X → ℂ :=
  fun q : Cl × N.X => (Pi.single J 1 : Cl → ℂ) q.1 * βR q.2

/-- The vectors `e^{(-1)}_J ⊗ β_L` of `𝕮'`, read on `𝕮'^∨`. -/
def frameR (βL : N.X → ℂ) (J : Cl) : (classWireR Q N).X → ℂ := fun q : Cl × N.X => (Pi.single J 1 : Cl → ℂ) q.1 * βL q.2

/-- The forms `(e^{(-1)}_J ⊗ β_L)^∨`. -/
def coframeR (βL : N.X → ℂ) (J : Cl) : (classWireR Q N).X → ℂ := fun q : Cl × N.X => star (frameR Q βL J q)

/-- The scale `√(n/t)`. -/
def classScale : ℂ := sn (ι := ι) / Q.st

/-- **The form `v_{1,x} = √(n/t) ⟨p_x ⊗ β_R, ·⟩`** on `𝕮`, written in the frame `p_I` (14.pframe). -/
def classFormL (βR : N.X → ℂ) (x : ι) : (classWireL Q N).X → ℂ := (classScale Q * Q.α x) • coframeL Q βR (Q.clL x)

/-- **The form `v'_{1,y} = q_y ⊗ β_L`** on `𝕮'^∨`, written as `β_y (e^{(-1)}_{ȷy} ⊗ β_L)`. -/
def classFormR (βL : N.X → ℂ) (y : ι) : (classWireR Q N).X → ℂ := (1 * Q.β y) • frameR Q βL (Q.clR y)

theorem classFormL_eq_frame (βR : N.X → ℂ) (x : ι) :
    classFormL Q βR x = (classScale Q * Q.α x) • coframeL Q βR (Q.clL x) := rfl

theorem classFormR_eq_frame (βL : N.X → ℂ) (y : ι) :
    classFormR Q βL y = (1 * Q.β y) • frameR Q βL (Q.clR y) := rfl

/-- `v_{1,x} = √(n/t) ⟨p_x ⊗ β_R, ·⟩`. -/
theorem classFormL_eq [Nonempty ι] (βR : N.X → ℂ) (x : ι) :
    classFormL Q βR x = fun q : Cl × N.X => classScale Q * star (Q.pv x q.1) * star (βR q.2) := by
  funext q
  show (classScale Q * Q.α x) * star (Q.pI (Q.clL x) q.1 * βR q.2) = _
  rw [Q.pframe_eq x, Pi.smul_apply, smul_eq_mul, star_mul', star_mul', star_star]
  ring

/-- `v'_{1,y} = q_y ⊗ β_L`. -/
theorem classFormR_eq [Nonempty ι] (βL : N.X → ℂ) (y : ι) :
    classFormR Q βL y = fun q : Cl × N.X => Q.qv y q.1 * βL q.2 := by
  funext q
  show (1 * Q.β y) * ((Pi.single (Q.clR y) 1 : Cl → ℂ) q.1 * βL q.2) = _
  rw [Q.qv_eq y, Pi.smul_apply, smul_eq_mul]
  ring

theorem Lsq_herm [Nonempty ι] {a : ℤ} (ha : (pw C a).IsHadamard) (hb : (pw C (a - 2)).IsHadamard) (z x : ι) :
    (Q.Lsq a z x)ᴴ = Q.Lsq a z x := by
  simp only [Lsq, conjTranspose_mul, conjTranspose_conjTranspose, (Pab_passageArray ha hb).herm,
    Matrix.mul_assoc]

/-- **(E1) for `𝕮`**: `v_{1,x} ∘ P_{xx}[𝕮] = v_{1,x}`. -/
theorem classFormL_vecMul [Nonempty ι] (hC : C.IsHadamard) (ha : (pw C 1).IsHadamard)
    (hb : (pw C (1 - 2)).IsHadamard) (βR : N.X → ℂ) (herm : ∀ z x, (N.L z x)ᴴ = N.L z x)
    (transparent : ∀ x, StepsFiveWire.Matched N.L βR x) (x : ι) :
    classFormL Q βR x ᵥ* (classWireL Q N).L x x = classFormL Q βR x := by
  rw [classFormL_eq Q βR x]
  refine join_vecMul_L' (V := sqType Q 1) (W := N) (fun a => classScale Q * star (Q.pv x a))
    (fun b => star (βR b)) x (fun z => ?_) ?_
  · show (classScale Q • star (Q.pv x)) ᵥ* Q.Lsq 1 z x = if z = x then classScale Q • star (Q.pv x) else 0
    rw [smul_vecMul, ← Lsq_herm Q ha hb z x, ← star_mulVec, Q.matched_L hC 1 ha hb x z]
    split_ifs <;> simp
  · show star βR ᵥ* N.L x x = star βR
    rw [← herm x x, ← star_mulVec, transparent x x, if_pos rfl]

/-- **(E1) for `𝕮'^∨`**: `v'_{1,y} ∘ P'_{yy}[𝕮'^∨] = v'_{1,y}`. -/
theorem classFormR_vecMul [Nonempty ι] (hC : C.IsHadamard) (ha : (pw C 1).IsHadamard)
    (hb : (pw C (1 - 2)).IsHadamard) (βL : N.X → ℂ) (transparent : ∀ y, StepsFiveWire.Matched N.R βL y)
    (y : ι) : classFormR Q βL y ᵥ* (classWireR Q N).R y y = classFormR Q βL y := by
  rw [classFormR_eq Q βL y]
  change (fun q : Cl × N.X => Q.qv y q.1 * βL q.2) ᵥ*
    ((∑ y₁, Q.Rsq 1 y₁ y ⊗ₖ N.R y y₁ : Matrix (Cl × N.X) (Cl × N.X) ℂ))ᵀ = fun q : Cl × N.X => Q.qv y q.1 * βL q.2
  have hm : ∀ z, Q.Rsq 1 z y *ᵥ Q.qv y = if z = y then Q.qv y else 0 := Q.matched_R hC 1 ha hb y
  rw [vecMul_transpose]
  rw [sum_mulVec']
  simp only [kron_mulVec, hm]
  rw [Finset.sum_eq_single y (fun b _ hb => by funext q; simp [hb]) (by simp)]
  simp only [if_true, transparent y y]

/-- The family `p_I ⊗ β_R` is orthonormal: `(p_I ⊗ β_R)^∨ (p_{I'} ⊗ β_R) = [I = I']`. -/
theorem frameL_dual [Nonempty ι] (βR : N.X → ℂ) (unit : star βR ⬝ᵥ βR = 1) (I I' : Cl) :
    ∑ ξ, coframeL Q βR I ξ * frameL Q βR I' ξ = if I = I' then 1 else 0 := by
  rw [← Q.pI_orth I I', ← mul_one (star (Q.pI I) ⬝ᵥ Q.pI I'), ← unit]
  change ∑ ξ : Cl × N.X, _ = _
  rw [Fintype.sum_prod_type]
  simp only [coframeL, frameL, dotProduct, Finset.sum_mul_sum, star_mul', Pi.star_apply]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The family `e^{(-1)}_J ⊗ β_L` is orthonormal. -/
theorem frameR_dual (βL : N.X → ℂ) (unit : star βL ⬝ᵥ βL = 1) (J J' : Cl) :
    ∑ ξ, frameR Q βL J ξ * coframeR Q βL J' ξ = if J = J' then 1 else 0 := by
  have h1 : ∑ a : Cl, (Pi.single J 1 : Cl → ℂ) a * star ((Pi.single J' 1 : Cl → ℂ) a) =
      if J = J' then 1 else 0 := by
    rw [Finset.sum_eq_single J (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
    by_cases h : J = J' <;> simp [h, Pi.single_apply]
  have h2 : ∑ b : N.X, βL b * star (βL b) = 1 := by
    rw [← unit, dotProduct]
    exact Finset.sum_congr rfl fun b _ => by rw [Pi.star_apply, mul_comm]
  rw [show (if J = J' then (1 : ℂ) else 0) = (∑ a : Cl, (Pi.single J 1 : Cl → ℂ) a *
      star ((Pi.single J' 1 : Cl → ℂ) a)) * ∑ b : N.X, βL b * star (βL b) by rw [h1, h2, mul_one]]
  change ∑ ξ : Cl × N.X, _ = _
  rw [Fintype.sum_prod_type]
  simp only [coframeR, frameR, Finset.sum_mul_sum, star_mul']
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- `(p_I ⊗ β_R)^∨ (e^{(-1)}_J ⊗ β_R) = conj p_I(J)`. -/
theorem frameL_edge (βR : N.X → ℂ) (unit : star βR ⬝ᵥ βR = 1) (I J : Cl) :
    ∑ ν, coframeL Q βR I ν * edgeVecL Q βR J ν = star (Q.pI I J) := by
  have h1 : ∑ a : Cl, star (Q.pI I a) * (Pi.single J 1 : Cl → ℂ) a = star (Q.pI I J) := by
    rw [Finset.sum_eq_single J (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
    simp
  rw [show star (Q.pI I J) = (∑ a : Cl, star (Q.pI I a) * (Pi.single J 1 : Cl → ℂ) a) * (star βR ⬝ᵥ βR) by
    rw [h1, unit, mul_one]]
  change ∑ ξ : Cl × N.X, _ = _
  rw [Fintype.sum_prod_type]
  simp only [coframeL, frameL, edgeVecL, dotProduct, Finset.sum_mul_sum, star_mul', Pi.star_apply]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **The identity of (E4)**: `β_y √(n/t) α_x conj p_{ιx}(ȷy) = C(x, y)^2`, by (14.pframe) and Lemma 14.12. -/
theorem edge_square [Nonempty ι] (hC : C.IsHadamard) (x y : ι) :
    1 * Q.β y * (classScale Q * Q.α x) * star (Q.pI (Q.clL x) (Q.clR y)) = C x y ^ 2 := by
  have h := Q.pframe_coord hC x (Q.clR y)
  rw [Q.pframe_eq x, Pi.smul_apply, smul_eq_mul, star_mul', star_star] at h
  have hα : Q.α x ≠ 0 := fun h0 => by simpa [h0] using Q.α_unit x
  have h' : classScale Q * star (Q.pI (Q.clL x) (Q.clR y)) = Q.K (Q.clL x) (Q.clR y) := by
    apply mul_left_cancel₀ hα
    rw [classScale, ← h]
    ring
  rw [Q.sq x y, ← h']
  ring

end SymPlGH.Paper.StepsEntranceBoxes

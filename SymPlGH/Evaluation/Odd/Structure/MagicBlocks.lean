module

public import SymPlGH.Evaluation.Odd.Structure.BankVectors
public import Mathlib.Tactic.FieldSimp

/-!
# The magic blocks of the charged passage and the left blocks (Theorem 15.11)

Theorem 15.11 (the magic blocks `Q_IJ`, the fixed corner, the transported blocks, and its left-shore part).

Everything is computed from an S-form `H((λ,r),(J,s)) = K_λ(r,J) A_J(λ,s)` (Corollary 15.10) in the
gauge `K_λ(r,J₀) = 1`, with unimodular entries, `t = |ρ| = |𝒥|` and `b = |Λ| = |σ|`:

* `w l I J` is the vector `w^λ_{IJ}` of the magic blocks, `Q I J` the block of the charged passage written as a
  magic block:
  `Q_{IJ} = b⁻¹ G^* (⊕_λ |w^λ_{IJ}⟩⟨w^λ_{IJ}|) G` with `G((λ,A),(A',s)) = [A = A'] A_A(λ,s)`;
* `inner_w_right`, `inner_w_left`, `sum_w_right`, `sum_w_left`: for fixed `λ` and `I` (or `J`) the
  `w^λ_{IJ}` are an orthonormal basis (Theorem 15.11);
* `Q_hermitian`, `Q_mul_right`, `Q_mul_left`, `sum_Q_right`, `sum_Q_left`: `(Q_{IJ})` is a magic
  unitary of orthogonal projections (Theorem 15.11);
* `w_anchor`, `w_diag`, `Q_mulVec_anchor`: the fixed corner: `Q_{IJ} v = [I = J] v` for `v`
  supported on the class `J₀ = S`;
* `transport_Q`: `H Q_{IJ} H^* = b ∑_λ |v^λ_{IJ}⟩⟨v^λ_{IJ}|`, block diagonal in the left fine
  classes, with `v_{IJ}((λ,r)) = K_λ(r,I) conj K_λ(r,J)` (Theorem 15.11);
* `leftBlock y x`, the block `M^L_{yx}(J,I) = q⁻¹ (H Q_{IJ} H^*)(y,x)` of the passage through the
  left carrier: `leftBlock_apply` (zero off the fine classes, `t⁻¹ |ψ⟩⟨ψ|` with
  `ψ(J) = conj K_λ(r,J) K_λ(r',J)` on one class), `leftBlock_hermitian`, `leftBlock_mul_left`,
  `leftBlock_mul_right`, `sum_leftBlock_left`, `sum_leftBlock_right` (the magic array of rank-one
  projections, the left part of Theorem 15.11), and `sum_leftBlock_fine`, the literal
  exchange on `D_L` (Theorem 15.11).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open Matrix
open scoped BigOperators ComplexConjugate

variable {Λ ρ 𝒥 σ : Type} [Fintype Λ] [Fintype ρ] [Fintype 𝒥] [Fintype σ]
  [DecidableEq Λ] [DecidableEq ρ] [DecidableEq 𝒥] [DecidableEq σ]

namespace SForm

variable {H : Matrix (Λ × ρ) (𝒥 × σ) ℂ} (F : SForm H)

/-- The hypotheses of this file on an S-form: unimodular entries, square factors, and the
gauge `K_λ(r,J₀) = 1`. -/
structure Gauged (F : SForm H) (J₀ : 𝒥) : Prop where
  unitK : ∀ l r J, F.K l r J * conj (F.K l r J) = 1
  colA : ∀ J, (F.A J)ᴴ * F.A J = (Fintype.card Λ : ℂ) • 1
  squareK : Fintype.card ρ = Fintype.card 𝒥
  squareA : Fintype.card Λ = Fintype.card σ
  gauge : ∀ l r, F.K l r J₀ = 1

/-- `w^λ_{IJ}(A) = t⁻¹ ∑_r conj K_λ(r,A) K_λ(r,I) conj K_λ(r,J)`. -/
def w (l : Λ) (I J : 𝒥) (A : 𝒥) : ℂ :=
  (Fintype.card ρ : ℂ)⁻¹ * ∑ r, conj (F.K l r A) * (F.K l r I * conj (F.K l r J))

/-- The unnormalized chart `G((λ,A),(A',s)) = [A = A'] A_A(λ,s)`. -/
def G : Matrix (Λ × 𝒥) (𝒥 × σ) ℂ := fun x y => if x.2 = y.1 then F.A x.2 x.1 y.2 else 0

/-- The block-diagonal `⊕_λ |w^λ_{IJ}⟩⟨w^λ_{IJ}|`. -/
def D (I J : 𝒥) : Matrix (Λ × 𝒥) (Λ × 𝒥) ℂ :=
  fun x y => if x.1 = y.1 then F.w x.1 I J x.2 * conj (F.w x.1 I J y.2) else 0

/-- The magic block `Q_{IJ} = b⁻¹ G^* D_{IJ} G`. -/
def Q (I J : 𝒥) : Matrix (𝒥 × σ) (𝒥 × σ) ℂ :=
  (Fintype.card Λ : ℂ)⁻¹ • ((F.G)ᴴ * F.D I J * F.G)

section Sums

variable {F} {J₀ : 𝒥} (g : F.Gauged J₀)
include g

private theorem row_k' (l : Λ) (r r' : ρ) :
    ∑ J, F.K l r J * conj (F.K l r' J) = if r = r' then (Fintype.card 𝒥 : ℂ) else 0 := by
  have h := congrFun (congrFun (F.rowK l) r) r'
  simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,
    mul_zero] at h
  simpa [Complex.star_def] using h

private theorem col_k' (l : Λ) (J J' : 𝒥) :
    ∑ r, conj (F.K l r J) * F.K l r J' = if J = J' then (Fintype.card ρ : ℂ) else 0 := by
  have h := congrFun (congrFun (F.colK l) J) J'
  simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,
    mul_zero] at h
  simpa [Complex.star_def] using h

private theorem row_a' (J : 𝒥) (l l' : Λ) :
    ∑ s, F.A J l s * conj (F.A J l' s) = if l = l' then (Fintype.card σ : ℂ) else 0 := by
  have h := congrFun (congrFun (F.rowA J) l) l'
  simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,
    mul_zero] at h
  simpa [Complex.star_def] using h

private theorem colA' (J : 𝒥) (s s' : σ) :
    ∑ l, conj (F.A J l s) * F.A J l s' = if s = s' then (Fintype.card Λ : ℂ) else 0 := by
  have h := congrFun (congrFun (g.colA J) s) s'
  simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,
    mul_zero] at h
  simpa [Complex.star_def] using h

private theorem gen_inner (l : Λ) (a c : ρ → ℂ) :
    ∑ A, conj (∑ r, conj (F.K l r A) * a r) * (∑ r, conj (F.K l r A) * c r) =
      (Fintype.card 𝒥 : ℂ) * ∑ r, conj (a r) * c r := by
  calc
    _ = ∑ A, ∑ r, ∑ r', (F.K l r A * conj (F.K l r' A)) * (conj (a r) * c r') := by
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [map_sum,Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
      simp only [map_mul,Complex.conj_conj]
      ring
    _ = ∑ r, ∑ r', (∑ A, F.K l r A * conj (F.K l r' A)) * (conj (a r) * c r') := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Finset.sum_mul]
    _ = ∑ r, (Fintype.card 𝒥 : ℂ) * (conj (a r) * c r) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [row_k' g,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    _ = _ := by rw [Finset.mul_sum]

private theorem gen_complete (l : Λ) (a c : ρ → ℂ) :
    ∑ J, (∑ r, conj (F.K l r J) * a r) * conj (∑ r, conj (F.K l r J) * c r) =
      (Fintype.card 𝒥 : ℂ) * ∑ r, a r * conj (c r) := by
  calc
    _ = ∑ J, ∑ r, ∑ r', (F.K l r' J * conj (F.K l r J)) * (a r * conj (c r')) := by
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [map_sum,Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
      simp only [map_mul,Complex.conj_conj]
      ring
    _ = ∑ r, ∑ r', (∑ J, F.K l r' J * conj (F.K l r J)) * (a r * conj (c r')) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Finset.sum_mul]
    _ = ∑ r, (Fintype.card 𝒥 : ℂ) * (a r * conj (c r)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [row_k' g,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    _ = _ := by rw [Finset.mul_sum]

/-- For fixed `λ` and `I`, the `w^λ_{IJ}`, `J` running, are orthonormal (Theorem 15.11). -/
theorem inner_w_right (l : Λ) (I J J' : 𝒥) :
    ∑ A, conj (F.w l I J A) * F.w l I J' A = if J = J' then 1 else 0 := by
  have h := gen_inner g l (fun r => F.K l r I * conj (F.K l r J)) (fun r => F.K l r I * conj (F.K l r J'))
  have reduce (r : ρ) : conj (F.K l r I * conj (F.K l r J)) * (F.K l r I * conj (F.K l r J')) =
      conj (F.K l r J') * F.K l r J := by
    calc
      _ = (F.K l r I * conj (F.K l r I)) * (conj (F.K l r J') * F.K l r J) := by
        simp only [map_mul,Complex.conj_conj]; ring
      _ = _ := by rw [g.unitK,one_mul]
  simp only [reduce,col_k' g] at h
  simp only [w,map_mul,← mul_assoc]
  calc
    _ = conj ((Fintype.card ρ : ℂ)⁻¹) * (Fintype.card ρ : ℂ)⁻¹ *
        ∑ A, conj (∑ r, conj (F.K l r A) * (F.K l r I * conj (F.K l r J))) *
          ∑ r, conj (F.K l r A) * (F.K l r I * conj (F.K l r J')) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ => by ring
    _ = _ := by
      rw [h]
      have live : (Fintype.card ρ : ℂ) ≠ 0 := by
        have : Nonempty 𝒥 := ⟨J⟩
        rw [g.squareK]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      by_cases e : J = J'
      · subst e
        simp only [ite_true]
        rw [← g.squareK]
        rw [map_inv₀,Complex.conj_natCast]
        field_simp
      · simp [Ne.symm e,e]

private theorem gen_complete' (l : Λ) (a c : ρ → ℂ) :
    ∑ J, (∑ r, F.K l r J * a r) * conj (∑ r, F.K l r J * c r) =
      (Fintype.card 𝒥 : ℂ) * ∑ r, a r * conj (c r) := by
  calc
    _ = ∑ J, ∑ r, ∑ r', (F.K l r J * conj (F.K l r' J)) * (a r * conj (c r')) := by
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [map_sum,Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
      simp only [map_mul]
      ring
    _ = ∑ r, ∑ r', (∑ J, F.K l r J * conj (F.K l r' J)) * (a r * conj (c r')) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Finset.sum_mul]
    _ = ∑ r, (Fintype.card 𝒥 : ℂ) * (a r * conj (c r)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [row_k' g,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    _ = _ := by rw [Finset.mul_sum]

private theorem tLive (J : 𝒥) : (Fintype.card ρ : ℂ) ≠ 0 := by
  have : Nonempty 𝒥 := ⟨J⟩
  rw [g.squareK]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

private theorem close (J : 𝒥) (P : Prop) [Decidable P] :
    conj ((Fintype.card ρ : ℂ)⁻¹) * (Fintype.card ρ : ℂ)⁻¹ *
      ((Fintype.card 𝒥 : ℂ) * (if P then (Fintype.card ρ : ℂ) else 0)) = if P then 1 else 0 := by
  have live := tLive g J
  rw [← g.squareK,map_inv₀,Complex.conj_natCast]
  split_ifs
  · field_simp
  · simp

private theorem close' (J : 𝒥) (P : Prop) [Decidable P] :
    (Fintype.card ρ : ℂ)⁻¹ * conj ((Fintype.card ρ : ℂ)⁻¹) *
      ((Fintype.card 𝒥 : ℂ) * (if P then (Fintype.card ρ : ℂ) else 0)) = if P then 1 else 0 := by
  rw [mul_comm ((Fintype.card ρ : ℂ)⁻¹)]
  exact close g J P

/-- For fixed `λ` and `J`, the `w^λ_{IJ}`, `I` running, are orthonormal (Theorem 15.11). -/
theorem inner_w_left (l : Λ) (I I' J : 𝒥) :
    ∑ A, conj (F.w l I J A) * F.w l I' J A = if I = I' then 1 else 0 := by
  have h := gen_inner g l (fun r => F.K l r I * conj (F.K l r J)) (fun r => F.K l r I' * conj (F.K l r J))
  have reduce (r : ρ) : conj (F.K l r I * conj (F.K l r J)) * (F.K l r I' * conj (F.K l r J)) =
      conj (F.K l r I) * F.K l r I' := by
    calc
      _ = (F.K l r J * conj (F.K l r J)) * (conj (F.K l r I) * F.K l r I') := by
        simp only [map_mul,Complex.conj_conj]; ring
      _ = _ := by rw [g.unitK,one_mul]
  simp only [reduce,col_k' g] at h
  calc
    _ = conj ((Fintype.card ρ : ℂ)⁻¹) * (Fintype.card ρ : ℂ)⁻¹ *
        ∑ A, conj (∑ r, conj (F.K l r A) * (F.K l r I * conj (F.K l r J))) *
          ∑ r, conj (F.K l r A) * (F.K l r I' * conj (F.K l r J)) := by
      simp only [w,map_mul]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ => by ring
    _ = _ := by rw [h,close g J]

/-- Completeness: `∑_J |w^λ_{IJ}⟩⟨w^λ_{IJ}| = 1` (Theorem 15.11). -/
theorem sum_w_right (l : Λ) (I A A' : 𝒥) :
    ∑ J, F.w l I J A * conj (F.w l I J A') = if A = A' then 1 else 0 := by
  have h := gen_complete g l (fun r => conj (F.K l r A) * F.K l r I)
    (fun r => conj (F.K l r A') * F.K l r I)
  have reduce (r : ρ) : conj (F.K l r A) * F.K l r I * conj (conj (F.K l r A') * F.K l r I) =
      conj (F.K l r A) * F.K l r A' := by
    calc
      _ = (F.K l r I * conj (F.K l r I)) * (conj (F.K l r A) * F.K l r A') := by
        simp only [map_mul,Complex.conj_conj]; ring
      _ = _ := by rw [g.unitK,one_mul]
  simp only [reduce,col_k' g] at h
  calc
    _ = (Fintype.card ρ : ℂ)⁻¹ * conj ((Fintype.card ρ : ℂ)⁻¹) *
        ∑ J, (∑ r, conj (F.K l r J) * (conj (F.K l r A) * F.K l r I)) *
          conj (∑ r, conj (F.K l r J) * (conj (F.K l r A') * F.K l r I)) := by
      simp only [w,map_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      have e1 : ∑ r, conj (F.K l r A) * (F.K l r I * conj (F.K l r J)) =
          ∑ r, conj (F.K l r J) * (conj (F.K l r A) * F.K l r I) :=
        Finset.sum_congr rfl fun r _ => by ring
      have e2 : ∑ r, conj (F.K l r A') * (F.K l r I * conj (F.K l r J)) =
          ∑ r, conj (F.K l r J) * (conj (F.K l r A') * F.K l r I) :=
        Finset.sum_congr rfl fun r _ => by ring
      rw [e1,e2]
      ring
    _ = _ := by rw [h,close' g A]

/-- Completeness over `I` at fixed `J`. -/
theorem sum_w_left (l : Λ) (J A A' : 𝒥) :
    ∑ I, F.w l I J A * conj (F.w l I J A') = if A = A' then 1 else 0 := by
  have h := gen_complete' g l (fun r => conj (F.K l r A) * conj (F.K l r J))
    (fun r => conj (F.K l r A') * conj (F.K l r J))
  have reduce (r : ρ) : conj (F.K l r A) * conj (F.K l r J) * conj (conj (F.K l r A') * conj (F.K l r J)) =
      conj (F.K l r A) * F.K l r A' := by
    calc
      _ = (F.K l r J * conj (F.K l r J)) * (conj (F.K l r A) * F.K l r A') := by
        simp only [map_mul,Complex.conj_conj]; ring
      _ = _ := by rw [g.unitK,one_mul]
  simp only [reduce,col_k' g] at h
  calc
    _ = (Fintype.card ρ : ℂ)⁻¹ * conj ((Fintype.card ρ : ℂ)⁻¹) *
        ∑ I, (∑ r, F.K l r I * (conj (F.K l r A) * conj (F.K l r J))) *
          conj (∑ r, F.K l r I * (conj (F.K l r A') * conj (F.K l r J))) := by
      simp only [w,map_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      have e1 : ∑ r, conj (F.K l r A) * (F.K l r I * conj (F.K l r J)) =
          ∑ r, F.K l r I * (conj (F.K l r A) * conj (F.K l r J)) :=
        Finset.sum_congr rfl fun r _ => by ring
      have e2 : ∑ r, conj (F.K l r A') * (F.K l r I * conj (F.K l r J)) =
          ∑ r, F.K l r I * (conj (F.K l r A') * conj (F.K l r J)) :=
        Finset.sum_congr rfl fun r _ => by ring
      rw [e1,e2]
      ring
    _ = _ := by rw [h,close' g A]

/-- The fixed corner: `w^λ_{IJ}(J₀) = [I = J]`. -/
theorem w_anchor (l : Λ) (I J : 𝒥) : F.w l I J J₀ = if I = J then 1 else 0 := by
  have live := tLive g J
  have sum : ∑ r, conj (F.K l r J₀) * (F.K l r I * conj (F.K l r J)) =
      conj (∑ r, conj (F.K l r I) * F.K l r J) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [g.gauge]; simp
  rw [w,sum,col_k' g]
  split_ifs <;> simp [live]

/-- The fixed corner: `w^λ_{II}(A) = [A = J₀]`. -/
theorem w_diag (l : Λ) (I A : 𝒥) : F.w l I I A = if A = J₀ then 1 else 0 := by
  have live := tLive g A
  have sum : ∑ r, conj (F.K l r A) * (F.K l r I * conj (F.K l r I)) =
      ∑ r, conj (F.K l r A) * F.K l r J₀ :=
    Finset.sum_congr rfl fun r _ => by rw [g.unitK,g.gauge]
  rw [w,sum,col_k' g]
  split_ifs <;> simp [live]

/-- The block matrix `G` satisfies `G * Gᴴ = |σ| • 1`. -/
theorem G_mul_conjTranspose : F.G * (F.G)ᴴ = (Fintype.card σ : ℂ) • (1 : Matrix (Λ × 𝒥) (Λ × 𝒥) ℂ) := by
  ext ⟨l,A⟩ ⟨l',A'⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_eq_single A]
  · simp only [G,conjTranspose_apply,Complex.star_def,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
      Prod.mk.injEq]
    by_cases hA : A = A'
    · subst hA
      simp only [ite_true,and_true,mul_ite,mul_one,mul_zero]
      exact row_a' g A l l'
    · simp [hA,Ne.symm hA]
  · intro B hB
    apply Finset.sum_eq_zero
    intro s _
    simp [G,Ne.symm hB]

/-- The Gram of the matrix `G` is `|Λ|` times the identity. -/
theorem conjTranspose_G_mul : (F.G)ᴴ * F.G = (Fintype.card Λ : ℂ) • (1 : Matrix (𝒥 × σ) (𝒥 × σ) ℂ) := by
  ext ⟨A,s⟩ ⟨A',s'⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm,Fintype.sum_eq_single A]
  · simp only [G,conjTranspose_apply,Complex.star_def,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
      Prod.mk.injEq,ite_true]
    by_cases hA : A = A'
    · subst hA
      simp only [ite_true,true_and,mul_ite,mul_one,mul_zero]
      exact colA' g A s s'
    · simp [hA]
  · intro B hB
    apply Finset.sum_eq_zero
    intro l _
    simp [G,hB]

/-- The blocks `D I J` are self-adjoint. -/
theorem D_hermitian (I J : 𝒥) : (F.D I J)ᴴ = F.D I J := by
  ext x y
  simp only [D,conjTranspose_apply,Complex.star_def]
  by_cases h : y.1 = x.1
  · have h' := h.symm
    simp only [h,ite_true,map_mul,Complex.conj_conj]
    ring
  · have h' : ¬ x.1 = y.1 := fun e => h e.symm
    simp [h,h']

private theorem D_mul_gen (I J I' J' : 𝒥) (x y : Λ × 𝒥) :
    (F.D I J * F.D I' J') x y = if x.1 = y.1 then
      F.w x.1 I J x.2 * (∑ B, conj (F.w x.1 I J B) * F.w x.1 I' J' B) * conj (F.w x.1 I' J' y.2)
      else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_eq_single x.1]
  · simp only [D,ite_true]
    by_cases h : x.1 = y.1
    · simp only [h,ite_true,Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun B _ => by ring
    · simp [h]
  · intro m hm
    apply Finset.sum_eq_zero
    intro B _
    simp [D,Ne.symm hm]

/-- The blocks `D I J` with fixed `I` are orthogonal idempotents. -/
theorem D_mul_right (I J J' : 𝒥) : F.D I J * F.D I J' = if J = J' then F.D I J else 0 := by
  ext x y
  rw [D_mul_gen g,inner_w_right g]
  by_cases h : J = J'
  · subst h; simp [D]
  · simp [h]

/-- The blocks `D I J` with fixed `J` are orthogonal idempotents. -/
theorem D_mul_left (I I' J : 𝒥) : F.D I J * F.D I' J = if I = I' then F.D I J else 0 := by
  ext x y
  rw [D_mul_gen g,inner_w_left g]
  by_cases h : I = I'
  · subst h; simp [D]
  · simp [h]

/-- The blocks `D I J` with fixed `I` sum to the identity. -/
theorem sum_D_right (I : 𝒥) : ∑ J, F.D I J = 1 := by
  ext x y
  simp only [Matrix.sum_apply,D,Matrix.one_apply]
  by_cases h : x.1 = y.1
  · simp only [h,ite_true]
    rw [sum_w_right g]
    by_cases h2 : x.2 = y.2
    · simp [Prod.ext h h2]
    · have ne : x ≠ y := fun e => h2 (congrArg Prod.snd e)
      simp [h2,ne]
  · have ne : x ≠ y := fun e => h (congrArg Prod.fst e)
    simp [h,ne]

/-- The blocks `D I J` with fixed `J` sum to the identity. -/
theorem sum_D_left (J : 𝒥) : ∑ I, F.D I J = 1 := by
  ext x y
  simp only [Matrix.sum_apply,D,Matrix.one_apply]
  by_cases h : x.1 = y.1
  · simp only [h,ite_true]
    rw [sum_w_left g]
    by_cases h2 : x.2 = y.2
    · simp [Prod.ext h h2]
    · have ne : x ≠ y := fun e => h2 (congrArg Prod.snd e)
      simp [h2,ne]
  · have ne : x ≠ y := fun e => h (congrArg Prod.fst e)
    simp [h,ne]

private theorem Q_mul_gen (I J I' J' : 𝒥) :
    F.Q I J * F.Q I' J' = (Fintype.card Λ : ℂ)⁻¹ • ((F.G)ᴴ * (F.D I J * F.D I' J') * F.G) := by
  rcases isEmpty_or_nonempty Λ with e | ne
  · ext x y
    simp [Q,Matrix.mul_apply,G]
  · have b : (Fintype.card Λ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Q,Q,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    have mid : (F.G)ᴴ * F.D I J * F.G * ((F.G)ᴴ * F.D I' J' * F.G) =
        (Fintype.card Λ : ℂ) • ((F.G)ᴴ * (F.D I J * F.D I' J') * F.G) := by
      calc
        _ = (F.G)ᴴ * F.D I J * (F.G * (F.G)ᴴ) * F.D I' J' * F.G := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [G_mul_conjTranspose g,← g.squareA]
          simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.mul_assoc]
    rw [mid,smul_smul]
    congr 1
    field_simp

/-- **Theorem 15.11**: the `Q_{IJ}` are self-adjoint. -/
theorem Q_hermitian (I J : 𝒥) : (F.Q I J)ᴴ = F.Q I J := by
  rw [Q,conjTranspose_smul,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    D_hermitian g,star_inv₀,star_natCast,Matrix.mul_assoc]

/-- **Theorem 15.11**: the `Q_{IJ}`, `J` running, are mutually orthogonal projections. -/
theorem Q_mul_right (I J J' : 𝒥) : F.Q I J * F.Q I J' = if J = J' then F.Q I J else 0 := by
  rw [Q_mul_gen g,D_mul_right g]
  split_ifs
  · rfl
  · simp

/-- **Theorem 15.11**: the `Q_{IJ}`, `I` running, are mutually orthogonal projections. -/
theorem Q_mul_left (I I' J : 𝒥) : F.Q I J * F.Q I' J = if I = I' then F.Q I J else 0 := by
  rw [Q_mul_gen g,D_mul_left g]
  split_ifs
  · rfl
  · simp

/-- **Theorem 15.11**: each row of `(Q_{IJ})` sums to the identity. -/
theorem sum_Q_right (I : 𝒥) : ∑ J, F.Q I J = 1 := by
  rcases isEmpty_or_nonempty Λ with e | ne
  · have : IsEmpty σ := by
      rw [← Fintype.card_eq_zero_iff,← g.squareA]; exact Fintype.card_eq_zero
    ext x y
    exact isEmptyElim x.2
  · simp only [Q,← Finset.smul_sum,← Matrix.mul_sum,← Matrix.sum_mul,sum_D_right g,Matrix.mul_one,
      conjTranspose_G_mul g,smul_smul]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_smul]

/-- **Theorem 15.11**: each column of `(Q_{IJ})` sums to the identity. -/
theorem sum_Q_left (J : 𝒥) : ∑ I, F.Q I J = 1 := by
  rcases isEmpty_or_nonempty Λ with e | ne
  · have : IsEmpty σ := by
      rw [← Fintype.card_eq_zero_iff,← g.squareA]; exact Fintype.card_eq_zero
    ext x y
    exact isEmptyElim x.2
  · simp only [Q,← Finset.smul_sum,← Matrix.mul_sum,← Matrix.sum_mul,sum_D_left g,Matrix.mul_one,
      conjTranspose_G_mul g,smul_smul]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_smul]

/-- `D_{IJ}` fixes vectors supported on the anchor class when `I = J` and kills them otherwise
(the fixed corner, 4.3, on the chart side). -/
theorem D_mulVec_anchor (I J : 𝒥) (u : Λ × 𝒥 → ℂ) (supported : ∀ x, x.2 ≠ J₀ → u x = 0) :
    F.D I J *ᵥ u = if I = J then u else 0 := by
  funext x
  rw [mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_eq_single x.1]
  · rw [Fintype.sum_eq_single J₀]
    · simp only [D,ite_true,w_anchor g]
      by_cases e : I = J
      · subst e
        simp only [ite_true,map_one,mul_one,w_diag g]
        by_cases hx : x.2 = J₀
        · simp only [hx,ite_true]
          rw [← hx,one_mul]
        · simp [hx,supported x hx]
      · simp [e]
    · intro B hB
      simp [supported (x.1,B) hB]
  · intro m hm
    apply Finset.sum_eq_zero
    intro B _
    simp [D,Ne.symm hm]

/-- **The fixed corner**: `Q_{IJ} v = [I = J] v` for `v` supported on the class
`J₀`. -/
theorem Q_mulVec_anchor (I J : 𝒥) (v : 𝒥 × σ → ℂ) (supported : ∀ y, y.1 ≠ J₀ → v y = 0) :
    F.Q I J *ᵥ v = if I = J then v else 0 := by
  have chart : ∀ x : Λ × 𝒥, x.2 ≠ J₀ → (F.G *ᵥ v) x = 0 := by
    intro x hx
    rw [mulVec,dotProduct]
    apply Finset.sum_eq_zero
    intro y _
    by_cases h : x.2 = y.1
    · rw [supported y (fun e => hx (h.trans e)),mul_zero]
    · simp [G,h]
  rw [Q,Matrix.smul_mulVec,← mulVec_mulVec,← mulVec_mulVec,D_mulVec_anchor g I J _ chart]
  by_cases e : I = J
  · simp only [e,ite_true]
    rw [mulVec_mulVec,conjTranspose_G_mul g,smul_mulVec,one_mulVec,smul_smul]
    rcases isEmpty_or_nonempty Λ with em | ne
    · have : IsEmpty σ := by
        rw [← Fintype.card_eq_zero_iff,← g.squareA]; exact Fintype.card_eq_zero
      funext y; exact isEmptyElim y.2
    · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_smul]
  · simp only [e,ite_false,mulVec_zero,smul_zero]

/-- The row-class chart `E((λ,r),(λ',B)) = [λ = λ'] K_λ(r,B)`, with `H = E G`. -/
def E : Matrix (Λ × ρ) (Λ × 𝒥) ℂ := fun x y => if x.1 = y.1 then F.K x.1 x.2 y.2 else 0

/-- The factorization `E G = H`. -/
theorem E_mul_G : F.E * F.G = H := by
  ext x y
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_eq_single x.1,Fintype.sum_eq_single y.1]
  · simp [E,G,F.factor]
  · intro B hB; simp [G,hB]
  · intro m hm
    apply Finset.sum_eq_zero
    intro B _
    simp [E,Ne.symm hm]

/-- `∑_B K_λ(r,B) w^λ_{IJ}(B) = K_λ(r,I) conj K_λ(r,J)`: `E` carries the `w^λ_{IJ}` to the
`v^λ_{IJ}` of Theorem 15.11. -/
theorem sum_K_w (l : Λ) (r : ρ) (I J : 𝒥) :
    ∑ B, F.K l r B * F.w l I J B = F.K l r I * conj (F.K l r J) := by
  have live := tLive g I
  calc
    _ = (Fintype.card ρ : ℂ)⁻¹ * ∑ r', (∑ B, F.K l r B * conj (F.K l r' B)) *
        (F.K l r' I * conj (F.K l r' J)) := by
      simp only [w,Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun B _ => by ring
    _ = _ := by
      simp only [row_k' g,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      rw [← g.squareK]
      field_simp

/-- The vector `v_{IJ}((λ,r)) = K_λ(r,I) conj K_λ(r,J)` of Theorem 15.11 (unnormalized);
its restriction to a fine class `λ` is `t^{1/2} v^λ_{IJ}`. -/
def v (I J : 𝒥) (x : Λ × ρ) : ℂ := F.K x.1 x.2 I * conj (F.K x.1 x.2 J)

/-- **(for Theorem 15.11)**: `H Q_{IJ} H^* = b ∑_λ |v^λ_{IJ}⟩⟨v^λ_{IJ}|`, block diagonal in the
left fine classes: `(H Q_{IJ} H^*)(x,y) = |σ| [x.1 = y.1] v_{IJ}(x) conj v_{IJ}(y)`. -/
theorem transport_Q (I J : 𝒥) (x y : Λ × ρ) :
    (H * F.Q I J * Hᴴ) x y = if x.1 = y.1 then
      (Fintype.card σ : ℂ) * (F.v I J x * conj (F.v I J y)) else 0 := by
  rcases isEmpty_or_nonempty Λ with em | ne
  · exact isEmptyElim x.1
  have b : (Fintype.card Λ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have middle : H * F.Q I J * Hᴴ = (Fintype.card σ : ℂ) • (F.E * F.D I J * (F.E)ᴴ) := by
    calc
      _ = (F.E * F.G) * F.Q I J * (F.E * F.G)ᴴ := by rw [F.E_mul_G g]
      _ = (Fintype.card Λ : ℂ)⁻¹ • (F.E * (F.G * (F.G)ᴴ) * F.D I J * (F.G * (F.G)ᴴ) * (F.E)ᴴ) := by
        rw [Q,conjTranspose_mul]
        simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
      _ = _ := by
        rw [G_mul_conjTranspose g,← g.squareA]
        simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,smul_smul]
        congr 1
        field_simp
  rw [middle,Matrix.smul_apply,smul_eq_mul]
  have ED (m : Λ) (B' : 𝒥) : (F.E * F.D I J) x (m,B') = if x.1 = m then
      (∑ B, F.K x.1 x.2 B * F.w x.1 I J B) * conj (F.w x.1 I J B') else 0 := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_eq_single m]
    · by_cases h : x.1 = m
      · subst h
        simp only [E,D,ite_true,Finset.sum_mul]
        exact Finset.sum_congr rfl fun B _ => by ring
      · simp [E,h]
    · intro m' hm'
      apply Finset.sum_eq_zero
      intro B _
      simp [D,hm']
  have inner : (F.E * F.D I J * (F.E)ᴴ) x y = if x.1 = y.1 then
      (∑ B, F.K x.1 x.2 B * F.w x.1 I J B) * conj (∑ B, F.K y.1 y.2 B * F.w y.1 I J B) else 0 := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_eq_single y.1]
    · simp only [ED,conjTranspose_apply,Complex.star_def,E,ite_true]
      by_cases h : x.1 = y.1
      · simp only [h,ite_true,map_sum,Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        simp only [map_mul]
        ring
      · simp [h]
    · intro m hm
      apply Finset.sum_eq_zero
      intro B _
      have : ¬ y.1 = m := fun e => hm e.symm
      simp [conjTranspose_apply,E,this]
  rw [inner]
  by_cases h : x.1 = y.1
  · simp only [h,ite_true,sum_K_w g,v]
  · simp [h]

/-- `ψ_{yx}(J) = conj K_λ(r,J) K_λ(r',J)` for `y = (λ,r)`, `x = (λ,r')` (Theorem 15.11). -/
def psi (y x : Λ × ρ) (J : 𝒥) : ℂ := conj (F.K y.1 y.2 J) * F.K x.1 x.2 J

/-- The block `M^L_{yx}` of the passage of the right outer code through the left carrier
(Theorem 15.11): `M^L_{yx}(J,I) = q⁻¹ (H Q_{IJ} H^*)(y,x)`, `q = |Λ||ρ|`. -/
def leftBlock (y x : Λ × ρ) : Matrix 𝒥 𝒥 ℂ :=
  ((Fintype.card Λ : ℂ) * Fintype.card ρ)⁻¹ • Matrix.of fun J I => (H * F.Q I J * Hᴴ) y x

/-- **Theorem 15.11**: `M^L_{yx}` vanishes unless `y` and `x` lie in one left fine class, and there it is
`t⁻¹ |ψ_{yx}⟩⟨ψ_{yx}|`. -/
theorem leftBlock_apply (y x : Λ × ρ) (J I : 𝒥) :
    F.leftBlock y x J I = if y.1 = x.1 then
      (Fintype.card ρ : ℂ)⁻¹ * (F.psi y x J * conj (F.psi y x I)) else 0 := by
  rw [leftBlock,Matrix.smul_apply,of_apply,transport_Q g,smul_eq_mul]
  by_cases h : y.1 = x.1
  · rcases isEmpty_or_nonempty Λ with em | ne
    · exact isEmptyElim y.1
    have bl : (Fintype.card Λ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [h,ite_true,v,psi,map_mul,Complex.conj_conj]
    rw [← g.squareA]
    field_simp
  · simp [h]

/-- The left block vanishes when the first coordinates differ. -/
theorem leftBlock_eq_zero (y x : Λ × ρ) (h : y.1 ≠ x.1) : F.leftBlock y x = 0 := by
  ext J I
  rw [leftBlock_apply g]
  simp [h]

/-- **Theorem 15.11**, magic array: each row `y` of `(M^L_{yx})` sums to the identity. -/
theorem sum_leftBlock_right (y : Λ × ρ) : ∑ x, F.leftBlock y x = 1 := by
  ext J I
  have live := tLive g J
  rw [Matrix.sum_apply,Fintype.sum_prod_type,Fintype.sum_eq_single y.1]
  · simp only [leftBlock_apply g,ite_true,psi,Matrix.one_apply]
    calc
      _ = (Fintype.card ρ : ℂ)⁻¹ * (conj (F.K y.1 y.2 J) * F.K y.1 y.2 I) *
          (∑ r, conj (F.K y.1 r I) * F.K y.1 r J) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by simp only [map_mul,Complex.conj_conj]; ring
      _ = _ := by
        rw [col_k' g]
        by_cases e : I = J
        · subst e
          simp only [ite_true]
          rw [mul_comm (conj _),g.unitK]
          field_simp
        · simp [e,Ne.symm e]
  · intro m hm
    apply Finset.sum_eq_zero
    intro r _
    rw [leftBlock_eq_zero g _ _ (Ne.symm hm),Matrix.zero_apply]

/-- **(Theorem 15.11)** (the passage of `O_R` through the left fine carrier `D_L` is the literal
exchange): the blocks from a fine class `λ` to a row `y` sum to `[y ∈ λ] I`. -/
theorem sum_leftBlock_fine (y : Λ × ρ) (l : Λ) :
    ∑ x, (if x.1 = l then F.leftBlock y x else 0) = if y.1 = l then 1 else 0 := by
  by_cases h : y.1 = l
  · simp only [h,ite_true]
    rw [← sum_leftBlock_right g y]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x.1 = l
    · simp only [hx,ite_true]
    · simp only [hx,ite_false]
      rw [leftBlock_eq_zero g _ _ (fun e => hx (e ▸ h))]
  · simp only [h,ite_false]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x.1 = l
    · simp only [hx,ite_true]
      rw [leftBlock_eq_zero g _ _ (fun e => h (e.trans hx))]
    · simp only [hx,ite_false]

end Sums

end SForm

end SymPlGH.Evaluation.Odd.Structure

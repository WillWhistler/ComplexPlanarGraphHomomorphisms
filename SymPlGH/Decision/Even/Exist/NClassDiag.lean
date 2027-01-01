module

public import SymPlGH.Decision.Even.Exist.NClassBend

@[expose] public section

attribute [local simp] Function.swap

/-!
# Bending an output leg, applying a state and closing a physical leg in a native class

Section 42 (binary and nullary COPY and their bends; trees with bends allowed, every
physical leg closed by a tree edge). Three closure rules of a native class, each a composite of products, Kronecker
products and adjoints:

* `NClass.mem_bendR`: the first output leg `ℓ` of a member from `X` to `ℓ Y` bent through a cup of `ℓ'`, `ℓ` to the
  first input leg `ℓ'`: `M(y, a·|X| + x) = F(a·|Y| + y, x)`, the adjoint of the bend of the adjoint;
* `NClass.mem_applyState`: a member from `X ℓ` to `Y` applied to a member from the empty word to `ℓ` (a state) on
  its last input leg;
* `NClass.mem_diagIn`: the input leg of a member from `k` to `ℓ k` joined to its last output leg through the binary
  COPY and the uniform vector of `k`: `V(a·|k| + x) = W(a·|k| + x, x)`, the composite
  `(1_ℓ ⊗ Δ†)(W ⊗ 1_k) Δ 𝟙`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile Finset
open scoped BigOperators

namespace NClass

variable {sz : ELtr → ℕ} (N : NClass sz)

/-- **Bending the first output leg of a member to the first input leg through a cup**: the adjoint of the bend
(`mem_bendL`) of the adjoint. -/
theorem mem_bendR {ℓ ℓ' : ELtr} {X Y : List ELtr} {F C M : FM}
    (hF : F ∈ N.N X (ℓ :: Y)) (hC : C ∈ N.N [] [ℓ', ℓ]) (hsz : sz ℓ' = sz ℓ)
    (hCv : ∀ a < sz ℓ, ∀ b < sz ℓ, C (a * sz ℓ + b) 0 = if a = b then 1 else 0)
    (hbox : Boxed (eszL sz Y) (sz ℓ * eszL sz X) M)
    (hM : ∀ a < sz ℓ, ∀ y < eszL sz Y, ∀ x < eszL sz X, M y (a * eszL sz X + x) = F (a * eszL sz Y + y) x) :
    M ∈ N.N (ℓ' :: X) Y := by
  have hB := N.mem_bendL (N.adj hF) hC hsz hCv (M := fadj (eszL sz Y) (sz ℓ * eszL sz X) M) (boxed_fadj _ _ _)
    (fun a ha x hx y hy => by
      rw [fadj_lt (rm_lt ha hx) hy, fadj_lt hx (by rw [eszL_cons]; exact rm_lt ha hy), hM a ha y hy x hx])
  have h := N.adj hB
  rw [eszL_cons, hsz, fadj_fadj hbox] at h
  exact h

/-- **A member applied to a state on its last input leg is a member.** -/
theorem mem_applyState {ℓ : ELtr} {X Y : List ELtr} {F ω M : FM} (hF : F ∈ N.N (X ++ [ℓ]) Y)
    (hω : ω ∈ N.N [] [ℓ]) (hbox : Boxed (eszL sz Y) (eszL sz X) M)
    (hM : ∀ y < eszL sz Y, ∀ x < eszL sz X, M y x = ∑ b ∈ range (sz ℓ), F y (x * sz ℓ + b) * ω b 0) :
    M ∈ N.N X Y := by
  have K := N.comp (N.kron (N.id X) hω) hF
  rw [List.append_nil] at K
  have e₁ : eszL sz (X ++ [ℓ]) = eszL sz X * sz ℓ := by rw [eszL_append, eszL_cons, eszL_nil, mul_one]
  have e₂ : eszL sz [ℓ] = sz ℓ := by rw [eszL_cons, eszL_nil, mul_one]
  rw [e₁, e₂, eszL_nil] at K
  have hMK : M = fmul (eszL sz Y) (eszL sz X * sz ℓ) (eszL sz X) F
      (fkron (eszL sz X) (eszL sz X) (sz ℓ) 1 (fid (eszL sz X)) ω) := by
    refine Boxed.ext hbox (boxed_fmul _ _ _ _ _) fun y hy x hx => ?_
    rw [hM y hy x hx, fmul_lt hy hx, sum_range_mul]
    rw [Finset.sum_eq_single x (fun x' hx' h => Finset.sum_eq_zero fun b hb => by
        rw [fkron_eq (i₁ := x') (i₂ := b) (j₁ := x) (j₂ := 0) rfl (by ring) (mem_range.1 hx') (mem_range.1 hb) hx
          Nat.one_pos, fid_lt hx, ite_eq_right h, zero_mul, mul_zero])
      (fun h => absurd (mem_range.2 hx) h)]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [fkron_eq (i₁ := x) (i₂ := b) (j₁ := x) (j₂ := 0) rfl (by ring) hx (mem_range.1 hb) hx Nat.one_pos,
      fid_lt hx, ite_eq_left rfl, one_mul]
  rw [hMK]
  exact K

/-- **Joining the input leg of a member to its last output leg** through the binary COPY and the uniform vector:
`V(a·|k| + x) = W(a·|k| + x, x)` is the member `(1_ℓ ⊗ Δ†)(W ⊗ 1_k) Δ 𝟙` from the empty word to `ℓ k`. -/
theorem mem_diagIn {k ℓ : ELtr} {W Δ O V : FM} (hW : W ∈ N.N [k] [ℓ, k]) (hΔ : Δ ∈ N.N [k] [k, k])
    (hΔv : ∀ c₁ < sz k, ∀ c₂ < sz k, ∀ p < sz k, Δ (c₁ * sz k + c₂) p = if c₁ = p ∧ c₂ = p then 1 else 0)
    (hO : O ∈ N.N [] [k]) (hOv : ∀ p < sz k, O p 0 = 1)
    (hbox : Boxed (sz ℓ * sz k) 1 V) (hV : ∀ a < sz ℓ, ∀ x < sz k, V (a * sz k + x) 0 = W (a * sz k + x) x) :
    V ∈ N.N [] [ℓ, k] := by
  have E := N.comp hO hΔ
  have K₁ := N.kron hW (N.id [k])
  have K₂ := N.kron (N.id [ℓ]) (N.adj hΔ)
  have G₁ : _ ∈ N.N [] [ℓ, k, k] := N.comp E K₁
  have G : _ ∈ N.N [] [ℓ, k] := N.comp G₁ K₂
  simp only [eszL_cons, eszL_nil, mul_one] at G
  -- the state `Δ 𝟙` is the diagonal
  have hE : ∀ y < sz k, ∀ y' < sz k,
      fmul (sz k * sz k) (sz k) 1 Δ O (y * sz k + y') 0 = if y = y' then 1 else 0 := by
    intro y hy y' hy'
    rw [fmul_lt (rm_lt hy hy') Nat.one_pos]
    by_cases h : y = y'
    · subst h
      rw [Finset.sum_eq_single y (fun p _ hp => by rw [hΔv y hy y hy p (mem_range.1 ‹_›),
          ite_eq_right (fun e => hp e.1.symm), zero_mul]) (fun h' => absurd (mem_range.2 hy) h'),
        hΔv y hy y hy y hy, ite_eq_left ⟨rfl, rfl⟩, hOv y hy, one_mul, ite_eq_left rfl]
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [hΔv y hy y' hy' p (mem_range.1 hp), ite_eq_right (fun e => h (e.1.trans e.2.symm)), zero_mul]
  -- the composite with `W ⊗ 1`
  have hG₁ : ∀ a' < sz ℓ, ∀ z < sz k, ∀ x' < sz k,
      fmul (sz ℓ * (sz k * sz k)) (sz k * sz k) 1 (fkron (sz ℓ * sz k) (sz k) (sz k) (sz k) W (fid (sz k)))
        (fmul (sz k * sz k) (sz k) 1 Δ O) (a' * (sz k * sz k) + (z * sz k + x')) 0 = W (a' * sz k + z) x' := by
    intro a' ha' z hz x' hx'
    rw [fmul_lt (rm_lt ha' (rm_lt hz hx')) Nat.one_pos, sum_range_mul]
    rw [Finset.sum_eq_single x' (fun y _ hy => Finset.sum_eq_zero fun y' hy' => by
        rw [fkron_eq (i₁ := a' * sz k + z) (i₂ := x') (j₁ := y) (j₂ := y') (by ring) rfl (rm_lt ha' hz) hx'
          (mem_range.1 ‹_›) (mem_range.1 hy'), hE y (mem_range.1 ‹_›) y' (mem_range.1 hy'), fid_lt (mem_range.1 hy')]
        by_cases e : x' = y'
        · subst e; rw [ite_eq_right (fun e' => hy e'), mul_zero]
        · rw [ite_eq_right e, mul_zero, zero_mul]) (fun h => absurd (mem_range.2 hx') h)]
    rw [Finset.sum_eq_single x' (fun y' _ hy' => by
        rw [fkron_eq (i₁ := a' * sz k + z) (i₂ := x') (j₁ := x') (j₂ := y') (by ring) rfl (rm_lt ha' hz) hx' hx'
          (mem_range.1 ‹_›), fid_lt (mem_range.1 ‹_›), ite_eq_right (fun e => hy' e.symm), mul_zero, zero_mul])
      (fun h => absurd (mem_range.2 hx') h)]
    rw [fkron_eq (i₁ := a' * sz k + z) (i₂ := x') (j₁ := x') (j₂ := x') (by ring) rfl (rm_lt ha' hz) hx' hx' hx',
      hE x' hx' x' hx', fid_lt hx', ite_eq_left rfl, mul_one, mul_one]
  have hVG : V = fmul (sz ℓ * sz k) (sz ℓ * (sz k * sz k)) 1
      (fkron (sz ℓ) (sz ℓ) (sz k) (sz k * sz k) (fid (sz ℓ)) (fadj (sz k * sz k) (sz k) Δ))
      (fmul (sz ℓ * (sz k * sz k)) (sz k * sz k) 1 (fkron (sz ℓ * sz k) (sz k) (sz k) (sz k) W (fid (sz k)))
        (fmul (sz k * sz k) (sz k) 1 Δ O)) := by
    refine Boxed.ext hbox (boxed_fmul _ _ _ _ _) fun i hi j hj => ?_
    obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    obtain ⟨a, x, ha, hx, rfl⟩ : ∃ a x, a < sz ℓ ∧ x < sz k ∧ i = a * sz k + x :=
      ⟨i / sz k, i % sz k, div_lt_of_lt_mul' hi, Nat.mod_lt _ (pos_of_lt_mul_right hi), (Nat.div_add_mod' i _).symm⟩
    rw [hV a ha x hx, fmul_lt hi Nat.one_pos, sum_range_mul]
    simp_rw [sum_range_mul]
    rw [Finset.sum_eq_single a (fun a' ha' h => Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun x' _ => by
        rw [fkron_rm ha hx (mem_range.1 ha') (rm_lt (mem_range.1 ‹_›) (mem_range.1 ‹_›)), fid_lt (mem_range.1 ha'),
          ite_eq_right (fun e => h e.symm), zero_mul, zero_mul]) (fun h => absurd (mem_range.2 ha) h)]
    rw [Finset.sum_eq_single x (fun z hz h => Finset.sum_eq_zero fun x' hx' => by
        rw [fkron_rm ha hx ha (rm_lt (mem_range.1 hz) (mem_range.1 hx')),
          fadj_lt hx (rm_lt (mem_range.1 hz) (mem_range.1 hx')), hΔv z (mem_range.1 hz) x' (mem_range.1 hx') x hx,
          ite_eq_right (fun e => h e.1), star_zero, mul_zero, zero_mul]) (fun h => absurd (mem_range.2 hx) h)]
    rw [Finset.sum_eq_single x (fun x' hx' h => by
        rw [fkron_rm ha hx ha (rm_lt hx (mem_range.1 hx')), fadj_lt hx (rm_lt hx (mem_range.1 hx')),
          hΔv x hx x' (mem_range.1 hx') x hx, ite_eq_right (fun e => h e.2), star_zero, mul_zero, zero_mul])
      (fun h => absurd (mem_range.2 hx) h)]
    rw [fkron_rm ha hx ha (rm_lt hx hx), fadj_lt hx (rm_lt hx hx), hΔv x hx x hx x hx, ite_eq_left ⟨rfl, rfl⟩,
      star_one, fid_lt ha, ite_eq_left rfl, one_mul, one_mul, hG₁ a ha x hx x hx]
  rw [hVG]
  exact G

end NClass

end SymPlGH.Decision.Even.Exist

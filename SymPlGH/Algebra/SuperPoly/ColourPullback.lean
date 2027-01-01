module

public import SymPlGH.Algebra.SuperPoly.PermVecE

/-!
# Neutral tensors on colours

See Section 15.

Let `letterOf : C' → C` be a map of colours to classes. A tensor `x` on the variables `W` of a class
sequence `letterOf ∘ col'` is lifted to the variables `C' × W` (a variable of colour `c` is a variable of
`W` tagged by `c`; its class is its colour) by the indicator of the colours `col'` (`liftVec`); the lift
is undone by reading at the tags `col'` (`unliftVec`). The lifts of the neutral tensors of a
`NeutralData` on classes form a `NeutralData` on colours (`NeutralData.pullback`), given that the zero
tensor is neutral on every class sequence and that the neutral tensors are closed under the signs of the
parities on any set of positions (`posSign`): the colour parity sign of a lift is the lift of the
position sign on the positions of the colours of the set.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.SuperPoly

open Equiv

variable {C : Type} [Fintype C] [LinearOrder C] {W : Type} [Fintype W] [DecidableEq W]
  {cls : W → C} {p : W → ZMod 2}
variable {C' : Type} [Fintype C'] [LinearOrder C']

/-- **The lift of a tensor to the coloured variables** along a colour sequence. -/
def liftVec {n : ℕ} (col' : Fin n → C') (x : (Fin n → W) → ℂ) : (Fin n → C' × W) → ℂ :=
  fun v => if (fun i => (v i).1) = col' then x (fun i => (v i).2) else 0

/-- The reading of a coloured tensor at the tags of a colour sequence. -/
def unliftVec {n : ℕ} (col' : Fin n → C') : ((Fin n → C' × W) → ℂ) →ₗ[ℂ] ((Fin n → W) → ℂ) where
  toFun x v := x fun i => (col' i, v i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Unlifting a lifted tensor recovers the original tensor. -/
theorem unliftVec_liftVec {n : ℕ} (col' : Fin n → C') (x : (Fin n → W) → ℂ) :
    unliftVec col' (liftVec col' x) = x := by
  funext v
  simp [unliftVec, liftVec]

/-- Lifting the zero tensor gives zero. -/
theorem liftVec_zero {n : ℕ} (col' : Fin n → C') : liftVec col' (0 : (Fin n → W) → ℂ) = 0 := by
  funext v
  simp [liftVec]

/-- The coloured parity of a variable: the parity of its variable of `W`. -/
def tagPar (p : W → ZMod 2) (w : C' × W) : ZMod 2 := p w.2

/-- The parity sign on a set of positions. -/
def posSign (p : W → ZMod 2) {n : ℕ} (S : Finset (Fin n)) (x : (Fin n → W) → ℂ) : (Fin n → W) → ℂ :=
  fun v => bitSign (∑ i ∈ S, p (v i)) * x v

/-- Lifting tensors along colours commutes with graded reindexing. -/
theorem liftVec_permVecE {m n : ℕ} (e : Fin m ≃ Fin n) (col' : Fin m → C') (x : (Fin m → W) → ℂ) :
    permVecE (tagPar p) e (liftVec col' x) = liftVec (fun i => col' (e.symm i)) (permVecE p e x) := by
  funext v
  simp only [permVecE_apply, liftVec, tagPar]
  by_cases h : (fun i => (v i).1) = fun i => col' (e.symm i)
  · have h' : (fun a => (v (e a)).1) = col' := funext fun a => by
      have := congrFun h (e a)
      simpa using this
    simp [h, h']
  · have h' : ¬ (fun a => (v (e a)).1) = col' := fun h' => h (funext fun i => by
      have := congrFun h' (e.symm i)
      simpa using this)
    simp [h, h']

/-- Lifting tensors along colours commutes with graded permutation of tensor factors. -/
theorem liftVec_permVec {n : ℕ} (σ : Perm (Fin n)) (col' : Fin n → C') (x : (Fin n → W) → ℂ) :
    permVec (tagPar p) σ (liftVec col' x) = liftVec (fun i => col' (σ⁻¹ i)) (permVec p σ x) := by
  rw [← permVecE_perm, ← permVecE_perm, liftVec_permVecE]
  rfl

/-- A tuple on `Fin (n + m)` equals `Fin.append a b` exactly when its two restrictions are `a` and
    `b`. -/
theorem fin_append_eq_iff {α : Type} {n m : ℕ} (f : Fin (n + m) → α) (a : Fin n → α) (b : Fin m → α) :
    f = Fin.append a b ↔ (fun i => f (Fin.castAdd m i)) = a ∧ (fun j => f (Fin.natAdd n j)) = b := by
  constructor
  · rintro rfl
    exact ⟨funext fun i => Fin.append_left a b i, funext fun j => Fin.append_right a b j⟩
  · rintro ⟨ha, hb⟩
    funext k
    refine Fin.addCases (motive := fun k => f k = Fin.append a b k) (fun i => ?_) (fun j => ?_) k
    · rw [Fin.append_left, ← ha]
    · rw [Fin.append_right, ← hb]

/-- Composing a function with `Fin.append a b` is the append of the composites. -/
theorem fin_comp_append {α β : Type} {n m : ℕ} (g : α → β) (a : Fin n → α) (b : Fin m → α) :
    (fun k => g (Fin.append a b k)) = Fin.append (fun i => g (a i)) (fun j => g (b j)) := by
  rw [fin_append_eq_iff]
  exact ⟨funext fun i => by simp, funext fun j => by simp⟩

/-- `Fin.append a b = f` exactly when `a` and `b` are the two restrictions of `f`. -/
theorem append_eq_iff' {α : Type} {n m : ℕ} (f : Fin (n + m) → α) (a : Fin n → α) (b : Fin m → α) :
    Fin.append a b = f ↔ a = (fun i => f (Fin.castAdd m i)) ∧ b = (fun j => f (Fin.natAdd n j)) := by
  rw [eq_comm, fin_append_eq_iff, eq_comm (a := a), eq_comm (a := b)]

/-- Lifting tensors along colours commutes with the tensor product. -/
theorem liftVec_tensor {n m : ℕ} (c₁ : Fin n → C') (c₂ : Fin m → C') (x : (Fin n → W) → ℂ)
    (y : (Fin m → W) → ℂ) :
    tensorVec (liftVec c₁ x) (liftVec c₂ y) = liftVec (Fin.append c₁ c₂) (tensorVec x y) := by
  funext u
  simp only [tensorVec, liftVec, fin_append_eq_iff]
  by_cases h1 : (fun i => (u (Fin.castAdd m i)).1) = c₁ <;>
    by_cases h2 : (fun j => (u (Fin.natAdd n j)).1) = c₂ <;> simp [h1, h2]

/-- The coloured tuples as pairs of a colour tuple and a tuple. -/
def tagSplitEquiv (m : ℕ) : (Fin m → C' × W) ≃ (Fin m → C') × (Fin m → W) where
  toFun w := (fun j => (w j).1, fun j => (w j).2)
  invFun q j := (q.1 j, q.2 j)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Summing over the coloured tuples of fixed colours is summing over the tuples. -/
theorem sum_colour {m : ℕ} (c : Fin m → C') (g : (Fin m → W) → ℂ) :
    ∑ w : Fin m → C' × W, (if (fun j => (w j).1) = c then g (fun j => (w j).2) else 0) = ∑ u, g u := by
  classical
  rw [← (tagSplitEquiv (W := W) m).symm.sum_comp, Fintype.sum_prod_type]
  simp only [tagSplitEquiv, Equiv.coe_fn_symm_mk]
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with h
    · exact absurd (funext fun j => congrFun h j) hb
    · simp [h]
  · intro h
    exact absurd (Finset.mem_univ c) h

/-- The contraction of `liftVec col' x` with `liftVec col₂' y` is the lift of the contraction of
    `x` with `y` along the first `n` colours when the last `m` colours of `col'` are `col₂'`, and
    zero otherwise. -/
theorem liftVec_contract {n m : ℕ} (col' : Fin (n + m) → C') (col₂' : Fin m → C')
    (x : (Fin (n + m) → W) → ℂ) (y : (Fin m → W) → ℂ) :
    contractVec (liftVec col' x) (liftVec col₂' y) =
      if (fun j => col' (Fin.natAdd n j)) = col₂' then
        liftVec (fun i => col' (Fin.castAdd m i)) (contractVec x y) else 0 := by
  classical
  funext v
  simp only [contractVec]
  have key : ∀ w : Fin m → C' × W, liftVec col' x (Fin.append v w) * star (liftVec col₂' y w) =
      if (fun j => (w j).1) = col₂' then
        (if (fun i => (v i).1) = (fun i => col' (Fin.castAdd m i)) ∧ (fun j => col' (Fin.natAdd n j)) = col₂'
          then x (Fin.append (fun i => (v i).2) fun j => (w j).2) * star (y fun j => (w j).2) else 0)
      else 0 := by
    intro w
    have hfst : (fun i => (Fin.append v w i).1) = Fin.append (fun i => (v i).1) (fun j => (w j).1) :=
      fin_comp_append Prod.fst v w
    have hsnd : (fun i => (Fin.append v w i).2) = Fin.append (fun i => (v i).2) (fun j => (w j).2) :=
      fin_comp_append Prod.snd v w
    simp only [liftVec, hfst, hsnd, append_eq_iff']
    by_cases hw : (fun j => (w j).1) = col₂'
    · subst hw
      by_cases hv : (fun i => (v i).1) = fun i => col' (Fin.castAdd m i)
      · by_cases ht : (fun j => (w j).1) = fun j => col' (Fin.natAdd n j)
        · simp [hv, ht]
        · have ht' : ¬ (fun j => col' (Fin.natAdd n j)) = fun j => (w j).1 := fun h => ht h.symm
          simp [hv, ht, ht']
      · simp [hv]
    · simp [hw]
  simp_rw [key]
  rw [sum_colour col₂' (fun u => if (fun i => (v i).1) = (fun i => col' (Fin.castAdd m i)) ∧
      (fun j => col' (Fin.natAdd n j)) = col₂' then
        x (Fin.append (fun i => (v i).2) u) * star (y u) else 0)]
  by_cases ht : (fun j => col' (Fin.natAdd n j)) = col₂'
  · by_cases hv : (fun i => (v i).1) = fun i => col' (Fin.castAdd m i)
    · simp [ht, hv, liftVec, contractVec]
    · simp [ht, hv, liftVec]
  · simp [ht]

/-- Summing the class parities of a tuple over all classes gives the total parity of the tuple. -/
theorem sum_parZ_eq {n : ℕ} (v : Fin n → W) : ∑ c, parZ cls p v c = ∑ i, p (v i) := by
  unfold parZ
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- Lifting commutes with the class parity sign. -/
theorem liftVec_classParitySign {n : ℕ} (col' : Fin n → C') (T : Finset C') (x : (Fin n → W) → ℂ) :
    classParitySign (Prod.fst : C' × W → C') (tagPar p) T (liftVec col' x) =
      liftVec col' (posSign p (Finset.univ.filter fun i => col' i ∈ T) x) := by
  classical
  funext v
  simp only [classParitySign, liftVec, posSign]
  by_cases h : (fun i => (v i).1) = col'
  · simp only [h, ite_true]
    congr 2
    unfold parZ
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (v i).1 = col' i := congrFun h i
    rw [Finset.sum_ite_eq]
    simp [hi, tagPar]
  · simp [h]

namespace NeutralData

variable (D : NeutralData cls p) (letterOf : C' → C)

/-- A coloured factor is the lift of a neutral factor on the classes of its colours. -/
def PullSt : Factor C' (C' × W) → Prop
  | ⟨n, col', x'⟩ => ∃ x : (Fin n → W) → ℂ, (⟨n, fun i => letterOf (col' i), x⟩ : Factor C W) ∈ D.St ∧
      x' = liftVec col' x

/-- **The neutral tensors on colours**: the lifts of the neutral tensors on the classes of the colours
(Lemma 15.24, each colour with its own copy of its letter algebra). -/
def pullback (hzero : ∀ (n : ℕ) (col : Fin n → C), (⟨n, col, 0⟩ : Factor C W) ∈ D.St)
    (hpos : ∀ {n : ℕ} {col : Fin n → C} {x : (Fin n → W) → ℂ}, (⟨n, col, x⟩ : Factor C W) ∈ D.St →
      ∀ S : Finset (Fin n), (⟨n, col, posSign p S x⟩ : Factor C W) ∈ D.St) :
    NeutralData (Prod.fst : C' × W → C') (tagPar p) where
  St := {F | D.PullSt letterOf F}
  supp := by
    rintro ⟨n, col', x'⟩ ⟨x, -, rfl⟩ v hv
    by_contra h
    exact hv (by simp [liftVec, h])
  even := by
    rintro ⟨n, col', x'⟩ ⟨x, hx, rfl⟩ v hv
    have hv' : (fun i => (v i).1) = col' ∧ x (fun i => (v i).2) ≠ 0 := by
      by_cases h : (fun i => (v i).1) = col'
      · exact ⟨h, by simpa [liftVec, h] using hv⟩
      · exact absurd (by simp [liftVec, h]) hv
    have he := D.even _ hx (fun i => (v i).2) hv'.2
    rw [sum_parZ_eq] at he ⊢
    exact he
  unit_mem := by
    refine ⟨fun _ => 1, ?_, ?_⟩
    · have : (fun i : Fin 0 => letterOf (Fin.elim0 i : C')) = Fin.elim0 := funext fun i => i.elim0
      change (⟨0, fun i : Fin 0 => letterOf (Fin.elim0 i : C'), fun _ => 1⟩ : Factor C W) ∈ D.St
      rw [this]
      exact D.unit_mem
    · funext v
      simp only [liftVec]
      split_ifs with h
      · rfl
      · exact absurd (funext fun i => i.elim0) h
  perm_mem := by
    rintro n col' _ ⟨x, hx, rfl⟩ σ
    exact ⟨permVec p σ x, D.perm_mem hx σ, liftVec_permVec σ col' x⟩
  tensor_mem := by
    rintro ⟨n, c₁, _⟩ ⟨m, c₂, _⟩ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    refine ⟨tensorVec x y, ?_, liftVec_tensor c₁ c₂ x y⟩
    have h := D.tensor_mem hx hy
    simp only [Factor.tensor] at h ⊢
    rw [fin_comp_append letterOf c₁ c₂]
    exact h
  contract_mem := by
    rintro n m col' col₂' _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    rw [liftVec_contract]
    by_cases ht : (fun j => col' (Fin.natAdd n j)) = col₂'
    · simp only [ht, ↓reduceIte]
      exact ⟨contractVec x y, D.contract_mem hx hy, rfl⟩
    · simp only [ht, ↓reduceIte]
      exact ⟨0, hzero _ _, (liftVec_zero _).symm⟩
  parity_mem := by
    rintro n col' _ ⟨x, hx, rfl⟩ T
    exact ⟨_, hpos hx _, liftVec_classParitySign col' T x⟩

end NeutralData

end SymPlGH.Algebra.SuperPoly

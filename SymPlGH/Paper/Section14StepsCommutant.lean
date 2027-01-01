module

public import SymPlGH.Paper.Section14StepsChannelForm
public import SymPlGH.Paper.Section14StepsDisplacement

/-!
# Channels: the commutant of the range of `Ψ`, and the normal form (Section 14.6, Step 4)

Let `𝒜` be the algebra of a side (`SideAlgebra`), with the minimal projections `E_g`; an element of `𝒜` is
`∑_g c_g E_g` (`comb`). Let `𝓑` be a set of matrices whose commutant `𝓑'` (`comm`) lies in `𝒜`. The
coefficient vectors of the elements of `𝓑'` are an algebra of functions on the labels, and the classes of
labels on which they all agree (`Cls`) give the minimal projections `E'_k = ∑_{g ∈ k} E_g` of `𝓑'` (`Ep`).

* `Ep_mem`, `mem_span_Ep`: the `E'_k` lie in `𝓑'`, and every element of `𝓑'` is a combination of them.
* `Ep_mul`, `sum_Ep`, `Ep_herm`, `Ep_mul_E`, `Ep_mulVec_one`: they are pairwise orthogonal projections with sum
  `I`; `E'_k E_g = [g ∈ k] E_g`; and exactly the class of the label `0` fixes `𝟙`.
* `eq_of_fix_iff` : two self-adjoint idempotent maps with the same fixed matrices are equal.
* `psi_eq_sandwich` (the step `The commutant'): `Ψ(X) = ∑_k E'_k X E'_k` for `Ψ = Φ^*Φ`, when the commutant of
  the range of `Ψ` lies in `𝒜`.
* `normal_form` (**the normal form of a channel**): `Φ(X) = ∑_k W E'_k X E'_k W^*` with `W 𝟙 = 𝟙`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsCommutant

open Matrix SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsChannel
open scoped ComplexConjugate ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r]
variable (A : SideAlgebra ι r d)

/-- The element `∑_g c_g E_g` of the algebra of the side. -/
def comb (c : Fin r → ℂ) : Matrix ι ι ℂ := ∑ g, c g • A.E g

theorem E_herm (g : Fin r) : (A.E g)ᴴ = A.E g := by
  ext a b
  simp only [conjTranspose_apply]
  exact E_conj (A := A) g b a

theorem E_mul_comb (g : Fin r) (c : Fin r → ℂ) : A.E g * comb A c = c g • A.E g := by
  simp only [comb, Matrix.mul_sum, Matrix.mul_smul, A.orth, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq]; simp

theorem comb_mul (c c' : Fin r → ℂ) : comb A c * comb A c' = comb A (c * c') := by
  conv_lhs => rw [comb]
  rw [Matrix.sum_mul]
  simp only [Matrix.smul_mul, E_mul_comb, smul_smul]
  rfl

theorem comb_one : comb A 1 = 1 := by simp [comb, A.sum_one]

theorem comb_add (c c' : Fin r → ℂ) : comb A (c + c') = comb A c + comb A c' := by
  simp [comb, add_smul, Finset.sum_add_distrib]

theorem comb_smul (a : ℂ) (c : Fin r → ℂ) : comb A (a • c) = a • comb A c := by
  simp [comb, Finset.smul_sum, smul_smul]

theorem comb_herm (c : Fin r → ℂ) : (comb A c)ᴴ = comb A (star c) := by
  simp [comb, conjTranspose_sum, conjTranspose_smul, E_herm]

theorem comb_const (a : ℂ) : comb A (fun _ => a) = a • 1 := by
  rw [show (fun _ : Fin r => a) = a • (1 : Fin r → ℂ) by funext; simp, comb_smul, comb_one]

/-- The commutant of a set of matrices. -/
def comm (B : Set (Matrix ι ι ℂ)) : Set (Matrix ι ι ℂ) := {Y | ∀ X ∈ B, X * Y = Y * X}

variable (B : Set (Matrix ι ι ℂ))

/-- The coefficient vectors of the elements of `𝒜` that lie in the commutant of `𝓑`. -/
def coefSet : Set (Fin r → ℂ) := {c | comb A c ∈ comm B}

theorem coefSet_mul {c c' : Fin r → ℂ} (h : c ∈ coefSet A B) (h' : c' ∈ coefSet A B) :
    c * c' ∈ coefSet A B := by
  intro X hX
  show X * comb A (c * c') = comb A (c * c') * X
  rw [← comb_mul, ← Matrix.mul_assoc, h X hX, Matrix.mul_assoc, h' X hX, Matrix.mul_assoc]

theorem coefSet_add {c c' : Fin r → ℂ} (h : c ∈ coefSet A B) (h' : c' ∈ coefSet A B) :
    c + c' ∈ coefSet A B := by
  intro X hX
  show X * comb A (c + c') = comb A (c + c') * X
  rw [comb_add, Matrix.mul_add, Matrix.add_mul, h X hX, h' X hX]

theorem coefSet_smul (a : ℂ) {c : Fin r → ℂ} (h : c ∈ coefSet A B) : a • c ∈ coefSet A B := by
  intro X hX
  show X * comb A (a • c) = comb A (a • c) * X
  rw [comb_smul, Matrix.mul_smul, Matrix.smul_mul, h X hX]

theorem coefSet_const (a : ℂ) : (fun _ => a) ∈ coefSet A B := by
  intro X _
  show X * comb A (fun _ => a) = comb A (fun _ => a) * X
  rw [comb_const]; simp

theorem coefSet_prod {κ : Type} (s : Finset κ) (c : κ → Fin r → ℂ) (h : ∀ i ∈ s, c i ∈ coefSet A B) :
    (∏ i ∈ s, c i) ∈ coefSet A B := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact coefSet_const A B 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coefSet_mul A B (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Labels on which all coefficient vectors of the commutant agree. -/
def rel : Setoid (Fin r) where
  r g h := ∀ c ∈ coefSet A B, c g = c h
  iseqv := ⟨fun _ _ _ => rfl, fun h c hc => (h c hc).symm, fun h h' c hc => (h c hc).trans (h' c hc)⟩

/-- **The classes of labels**, which index the minimal projections of the commutant. -/
abbrev Cls := Quotient (rel A B)

noncomputable instance : Fintype (Cls A B) := by classical exact Quotient.fintype _
noncomputable instance : DecidableEq (Cls A B) := Classical.decEq _

/-- The indicator of a class. -/
def ind (k : Cls A B) : Fin r → ℂ := fun g => if (Quotient.mk _ g : Cls A B) = k then 1 else 0

/-- **The minimal projections** `E'_k = ∑_{g ∈ k} E_g` of the commutant. -/
def Ep (k : Cls A B) : Matrix ι ι ℂ := comb A (ind A B k)

theorem ind_mem (k : Cls A B) : ind A B k ∈ coefSet A B := by
  classical
  obtain ⟨g₀, rfl⟩ := Quotient.exists_rep k
  have sep : ∀ h, ¬ (rel A B) g₀ h → ∃ c ∈ coefSet A B, c g₀ ≠ c h := fun h hh => by
    change ¬ (∀ c ∈ coefSet A B, c g₀ = c h) at hh
    push_neg at hh
    exact hh
  choose! c hc hne using sep
  set p : Fin r → Fin r → ℂ := fun h =>
    if (rel A B) g₀ h then 1 else (c h g₀ - c h h)⁻¹ • (c h - fun _ => c h h) with hp
  have pmem : ∀ h, p h ∈ coefSet A B := fun h => by
    simp only [hp]
    split_ifs with hh
    · exact coefSet_const A B 1
    · refine coefSet_smul A B _ ?_
      rw [sub_eq_add_neg, show -(fun _ : Fin r => c h h) = fun _ => -c h h by funext; simp]
      exact coefSet_add A B (hc h hh) (coefSet_const A B _)
  have key : ind A B (Quotient.mk _ g₀) = ∏ h, p h := by
    funext g
    simp only [ind, Finset.prod_apply]
    by_cases hg : (rel A B) g₀ g
    · rw [if_pos (Quotient.sound hg).symm]
      symm
      refine Finset.prod_eq_one fun h _ => ?_
      simp only [hp]
      split_ifs with hh
      · rfl
      · have e : c h g = c h g₀ := (hg (c h) (hc h hh)).symm
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, e]
        exact inv_mul_cancel₀ (sub_ne_zero.mpr (hne h hh))
    · rw [if_neg (fun e => hg (Quotient.exact e.symm))]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ g) ?_
      simp only [hp, if_neg hg, Pi.smul_apply, Pi.sub_apply, sub_self, smul_zero]
  rw [key]
  exact coefSet_prod A B _ _ fun h _ => pmem h

theorem Ep_mem (k : Cls A B) : Ep A B k ∈ comm B := ind_mem A B k

theorem ind_mul (k l : Cls A B) : ind A B k * ind A B l = if k = l then ind A B k else 0 := by
  funext g
  by_cases hkl : k = l
  · subst hkl
    simp only [ind, Pi.mul_apply, if_true]
    split_ifs <;> simp
  · simp only [if_neg hkl, ind, Pi.mul_apply, Pi.zero_apply]
    split_ifs with h1 h2 <;> simp_all

theorem Ep_mul (k l : Cls A B) : Ep A B k * Ep A B l = if k = l then Ep A B k else 0 := by
  rw [Ep, Ep, comb_mul, ind_mul]
  split_ifs
  · rfl
  · simp [comb]

theorem sum_ind : ∑ k : Cls A B, ind A B k = 1 := by
  funext g
  simp only [Finset.sum_apply, ind, Pi.one_apply]
  rw [Finset.sum_ite_eq]; simp

theorem comb_sum {κ : Type} (s : Finset κ) (c : κ → Fin r → ℂ) :
    comb A (∑ i ∈ s, c i) = ∑ i ∈ s, comb A (c i) := by
  simp only [comb, Finset.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem sum_Ep : ∑ k : Cls A B, Ep A B k = 1 := by
  simp only [Ep, ← comb_sum, sum_ind, comb_one]

theorem Ep_herm (k : Cls A B) : (Ep A B k)ᴴ = Ep A B k := by
  rw [Ep, comb_herm]
  congr 1
  funext g
  simp only [ind, Pi.star_apply]
  split_ifs <;> simp

theorem E_mul_Ep (k : Cls A B) (g : Fin r) :
    A.E g * Ep A B k = if (Quotient.mk _ g : Cls A B) = k then A.E g else 0 := by
  rw [Ep, E_mul_comb]
  simp only [ind]
  split_ifs <;> simp

theorem Ep_mul_E (k : Cls A B) (g : Fin r) :
    Ep A B k * A.E g = if (Quotient.mk _ g : Cls A B) = k then A.E g else 0 := by
  rw [← Matrix.conjTranspose_conjTranspose (Ep A B k * A.E g), conjTranspose_mul, Ep_herm, E_herm,
    E_mul_Ep]
  split_ifs <;> simp [E_herm]

theorem Ep_mulVec_one (k : Cls A B) :
    Ep A B k *ᵥ (fun _ : ι => (1 : ℂ)) =
      if (Quotient.mk _ 0 : Cls A B) = k then (fun _ : ι => (1 : ℂ)) else (0 : ι → ℂ) := by
  simp only [Ep, comb, Matrix.sum_mulVec, smul_mulVec, E_mulVec_one, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, ind]
  split_ifs <;> simp

/-- **Every element of the commutant is a combination of the `E'_k`**, when the commutant lies in `𝒜`. -/
theorem mem_span_Ep (hleast : ∀ Y ∈ comm B, ∃ c, Y = comb A c) {Y : Matrix ι ι ℂ} (hY : Y ∈ comm B) :
    ∃ a : Cls A B → ℂ, Y = ∑ k, a k • Ep A B k := by
  obtain ⟨c, rfl⟩ := hleast Y hY
  have hc : c ∈ coefSet A B := hY
  refine ⟨fun k => c k.out, ?_⟩
  have : c = ∑ k : Cls A B, c k.out • ind A B k := by
    funext g
    simp only [Finset.sum_apply, Pi.smul_apply, ind, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    have : (rel A B) (Quotient.mk (rel A B) g).out g := Quotient.exact (Quotient.out_eq _)
    exact (this c hc).symm
  conv_lhs => rw [this]
  rw [comb_sum]
  simp only [comb_smul, Ep]

/-- **Two self-adjoint idempotent maps with the same fixed matrices are equal.** -/
theorem eq_of_fix_iff (P Q : Matrix ι ι ℂ → Matrix ι ι ℂ) (hP : ∀ X, P (P X) = P X) (hQ : ∀ X, Q (Q X) = Q X)
    (sP : ∀ X Y, trace (Xᴴ * P Y) = trace ((P X)ᴴ * Y)) (sQ : ∀ X Y, trace (Xᴴ * Q Y) = trace ((Q X)ᴴ * Y))
    (fix : ∀ X, P X = X ↔ Q X = X) (X : Matrix ι ι ℂ) : P X = Q X := by
  have key : ∀ Y, trace (Yᴴ * P X) = trace (Yᴴ * Q X) := fun Y => by
    have e1 : Q (P X) = P X := (fix (P X)).mp (hP X)
    have e2 : P (Q Y) = Q Y := (fix (Q Y)).mpr (hQ Y)
    calc trace (Yᴴ * P X) = trace (Yᴴ * Q (P X)) := by rw [e1]
      _ = trace ((Q Y)ᴴ * P X) := sQ Y (P X)
      _ = trace ((P (Q Y))ᴴ * X) := sP (Q Y) X
      _ = trace ((Q Y)ᴴ * X) := by rw [e2]
      _ = trace (Yᴴ * Q X) := (sQ Y X).symm
  have z : trace ((P X - Q X)ᴴ * (P X - Q X)) = 0 := by
    rw [Matrix.mul_sub, trace_sub, key, sub_self]
  exact sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp z)

/-- The map `X ↦ ∑_k E'_k X E'_k`. -/
def sandwich (X : Matrix ι ι ℂ) : Matrix ι ι ℂ := ∑ k : Cls A B, Ep A B k * X * Ep A B k

theorem sandwich_mul_Ep (X : Matrix ι ι ℂ) (l : Cls A B) :
    sandwich A B X * Ep A B l = Ep A B l * X * Ep A B l := by
  simp only [sandwich, Matrix.sum_mul, Matrix.mul_assoc, Ep_mul]
  rw [Finset.sum_eq_single l (fun k _ hk => by rw [if_neg hk, Matrix.mul_zero, Matrix.mul_zero]) (by simp)]
  simp

theorem Ep_mul_sandwich (X : Matrix ι ι ℂ) (l : Cls A B) :
    Ep A B l * sandwich A B X = Ep A B l * X * Ep A B l := by
  simp only [sandwich, Matrix.mul_sum, ← Matrix.mul_assoc, Ep_mul]
  rw [Finset.sum_eq_single l (fun k _ hk => by rw [if_neg (Ne.symm hk), Matrix.zero_mul, Matrix.zero_mul])
    (by simp)]
  simp

theorem sandwich_fix_iff (X : Matrix ι ι ℂ) :
    sandwich A B X = X ↔ ∀ k, X * Ep A B k = Ep A B k * X := by
  constructor
  · intro h k
    rw [← h, sandwich_mul_Ep, Ep_mul_sandwich]
  · intro h
    have : ∀ k, Ep A B k * X * Ep A B k = Ep A B k * X := fun k => by
      rw [Matrix.mul_assoc, h k, ← Matrix.mul_assoc, Ep_mul, if_pos rfl]
    simp only [sandwich, this]
    rw [← Finset.sum_mul, sum_Ep, Matrix.one_mul]

theorem sandwich_idem (X : Matrix ι ι ℂ) : sandwich A B (sandwich A B X) = sandwich A B X :=
  (sandwich_fix_iff A B _).mpr fun k => by rw [sandwich_mul_Ep, Ep_mul_sandwich]

theorem sandwich_selfAdjoint (X Y : Matrix ι ι ℂ) :
    trace (Xᴴ * sandwich A B Y) = trace ((sandwich A B X)ᴴ * Y) := by
  simp only [sandwich, Matrix.mul_sum, conjTranspose_sum, Matrix.sum_mul, trace_sum, conjTranspose_mul,
    Ep_herm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show Xᴴ * (Ep A B k * Y * Ep A B k) = (Xᴴ * (Ep A B k * Y)) * Ep A B k by simp [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

variable {L : Type} [Fintype L] [DecidableEq L] (G : L → Matrix ι ι ℂ)

/-- **The step `The commutant'**: `Ψ(X) = ∑_k E'_k X E'_k` for the classes of the commutant of the range of
`Ψ`, when that commutant lies in `𝒜`. -/
theorem psi_eq_sandwich (tp : ∑ l, (G l)ᴴ * G l = 1) (unital : ∑ l, G l * (G l)ᴴ = 1)
    (finite : SymPlGH.Evaluation.Frames.FinitePowerRays (sopPsi G))
    (hleast : ∀ Y ∈ comm {X | psi G X = X}, ∃ c, Y = comb A c) (X : Matrix ι ι ℂ) :
    psi G X = sandwich A {X | psi G X = X} X := by
  refine eq_of_fix_iff _ _ (psi_idem G tp unital finite) (sandwich_idem A _) (psi_selfAdjoint G)
    (sandwich_selfAdjoint A _) (fun X => ?_) X
  rw [sandwich_fix_iff]
  constructor
  · intro h k
    exact Ep_mem A _ k X h
  · intro h
    refine SymPlGH.Paper.StepsRepresentation.mem_of_commute_commutant (rangeAlg G tp unital) X fun Y hY => ?_
    have hY' : Y ∈ comm {X | psi G X = X} := fun a ha => (hY a ha).symm
    obtain ⟨a, rfl⟩ := mem_span_Ep A _ hleast hY'
    rw [Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, h k]

/-- **The normal form of a channel**: `Φ(X) = ∑_k W E'_k X E'_k W^*`, `W` unitary with `W 𝟙 = 𝟙`. -/
theorem normal_form (tp : ∑ l, (G l)ᴴ * G l = 1) (unital : ∑ l, G l * (G l)ᴴ = 1)
    (finite : SymPlGH.Evaluation.Frames.FinitePowerRays (sopPsi G)) (hJ : kraus G ones = ones)
    (hleast : ∀ Y ∈ comm {X | psi G X = X}, ∃ c, Y = comb A c) :
    ∃ W : Matrix ι ι ℂ, W * Wᴴ = 1 ∧ W *ᵥ (fun _ => (1 : ℂ)) = (fun _ => 1) ∧
      ∀ X, kraus G X = ∑ k : Cls A {X | psi G X = X},
        W * Ep A {X | psi G X = X} k * X * Ep A {X | psi G X = X} k * Wᴴ := by
  obtain ⟨W, hU, h1, hX⟩ := exists_conj_fixOne G tp unital finite hJ
  refine ⟨W, hU, h1, fun X => ?_⟩
  rw [hX, psi_eq_sandwich A G tp unital finite hleast, sandwich, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_assoc]

end SymPlGH.Paper.StepsCommutant

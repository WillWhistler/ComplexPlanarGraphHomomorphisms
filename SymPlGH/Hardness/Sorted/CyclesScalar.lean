module

public import SymPlGH.Hardness.Sorted.CyclesProduct
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# (Corollary 27.11): the scalar consequence

Corollary 27.11, the scalar consequence. Replace each constraint
function `A_c` by the product `P_c` of its one-bit signatures,

  `P_c(α) = ∏_i φ_{c, g(i)}({k : α_k(i) = 1})`        (`prodFn`)

(the Walsh transform `⊗_g φ_g^{⊗ m_g}` of the text). For every network
with a factorization the network polynomial is unchanged
(`Net.Factorization.Z_eq_prodFn`): the coefficients, nonzero exactly at the even sets and products over the
constraints, are exactly
those of the product, over the bits, of the one-bit networks of the
groups (`Net.bpoly`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open MvPolynomial
open scoped Classical symmDiff

variable {e : ℕ} {G : Type}

/-- The group of a bit, as an element of `Grp`. -/
def grpOf (group : Fin e → G) (i : Fin e) : Net.Grp group := ⟨group i, i, rfl⟩

/-- **The product form** `⊗_g φ_g^{⊗ m_g}` of a constraint, read from its
one-constraint network. -/
def prodFn {group : Fin e → G} {n : ℕ} {A : (Fin n → Cube e) → ℂ}
    (F₁ : (oneNet n).Factorization group (fun _ => A)) : (Fin n → Cube e) → ℂ :=
  fun α => ∏ i, phi F₁ (grpOf group i) (Finset.univ.filter fun k => α k i = true)

variable {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V]

namespace Net

variable {N : Net Lk Cn V}

/-- Even degree at every variable. -/
def VarEven (N : Net Lk Cn V) (T : Finset Lk) : Prop := ∀ v, Even (∑ a ∈ T, N.endCount v a)

/-- The product of the one-bit signatures over the constraints. -/
def Phi {group : Fin e → G} {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (F₁ : ∀ c, (oneNet (N.ar c)).Factorization group (fun _ => A c)) (g : Grp group)
    (T : Finset Lk) : ℂ :=
  ∏ c, phi (F₁ c) g (N.restr c T)

/-- The one-bit network polynomial of a group. -/
def bpoly {group : Fin e → G} {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (F₁ : ∀ c, (oneNet (N.ar c)).Factorization group (fun _ => A c)) (g : Grp group) :
    MvPolynomial (Lk × G) ℂ :=
  ∑ T : Finset Lk, monomial (eS g.1 T) (if N.VarEven T then Phi F₁ g T else 0)

/-- The exponent vectors `eS g T` are injective in `T`. -/
theorem eS_inj {g : G} {T T' : Finset Lk} (h : eS g T = eS g T') : T = T' := by
  ext a
  have := congrArg (fun f => f (a, g)) h
  simp only [eS_apply, and_true] at this
  by_cases ha : a ∈ T <;> by_cases ha' : a ∈ T' <;> simp_all

/-- The coefficient of `eS g T` in the Boolean factor is the product signature on even sets and
    zero otherwise. -/
theorem coeff_Bpoly {group : Fin e → G} {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (F₁ : ∀ c, (oneNet (N.ar c)).Factorization group (fun _ => A c)) (g : Grp group)
    (T : Finset Lk) :
    (bpoly F₁ g).coeff (eS g.1 T) = if N.VarEven T then Phi F₁ g T else 0 := by
  rw [bpoly, coeff_sum, Finset.sum_eq_single T]
  · rw [coeff_monomial]; simp
  · intro T' _ hT'
    rw [coeff_monomial]
    have : ¬ eS g.1 T' = eS g.1 T := fun h => hT' (eS_inj h)
    simp [this, Ne.symm this]
  · simp

/-- Coefficients of the Boolean factor off the vectors `eS g T` vanish. -/
theorem coeff_Bpoly_of_not {group : Fin e → G} {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (F₁ : ∀ c, (oneNet (N.ar c)).Factorization group (fun _ => A c)) (g : Grp group)
    {n : Lk × G →₀ ℕ} (hn : ∀ T : Finset Lk, n ≠ eS g.1 T) : (bpoly F₁ g).coeff n = 0 := by
  rw [bpoly, coeff_sum]
  exact Finset.sum_eq_zero fun T _ => by
    rw [coeff_monomial]
    have : ¬ eS g.1 T = n := fun h => hn T h.symm
    simp [this, Ne.symm this]

/-- **The support and the product rule of the coefficients together**: `L_g` is the one-bit network polynomial. -/
theorem Factorization.L_eq_Bpoly {group : Fin e → G}
    {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ} (hA : ∀ c, NormalFn group (N.ar c) (A c))
    (F : N.Factorization group A) (F₁ : ∀ c, (oneNet (N.ar c)).Factorization group (fun _ => A c))
    (g : Grp group) : F.L g = bpoly F₁ g := by
  ext n
  by_cases hn : ∃ T : Finset Lk, n = eS g.1 T
  · obtain ⟨T, rfl⟩ := hn
    rw [coeff_Bpoly]
    by_cases hE : N.EvenSet T
    · have hV : N.VarEven T := hE.2
      simp only [hV, ↓reduceIte]
      rw [F.coeff_eq_prod hA F₁ g T hE]
      rfl
    · have h0 : (F.L g).coeff (eS g.1 T) = 0 := by
        by_contra h
        exact hE ((F.coeff_ne_zero_iff hA g T).mp h)
      rw [h0]
      split_ifs with hV
      · have : ¬ ∀ c, Even (Finset.univ.filter fun k => N.leg c k ∈ T).card :=
          fun hc => hE ⟨hc, hV⟩
        push Not at this
        obtain ⟨c, hc⟩ := this
        refine (Finset.prod_eq_zero (Finset.mem_univ c) ?_).symm
        by_contra h
        have := ((F₁ c).coeff_ne_zero_iff (fun _ => hA c) g (N.restr c T)).mp h
        rw [oneNet_evenSet_iff] at this
        exact (Nat.not_even_iff_odd.mpr hc) this
      · rfl
  · push Not at hn
    rw [coeff_Bpoly_of_not F₁ g hn]
    by_contra h
    obtain ⟨T, hT, -⟩ := F.support_eq hA g h
    exact hn T hT

/-- Labellings as one set of links per bit. -/
def bitSets : (Lk → Cube e) ≃ (Fin e → Finset Lk) where
  toFun η i := Finset.univ.filter fun a => η a i = true
  invFun T a i := decide (a ∈ T i)
  left_inv η := by funext a i; simp
  right_inv T := by funext i; ext a; simp

/-- The degree of the labelling with bit sets `T` is the sum of their exponent vectors. -/
theorem deg_bitSets_symm (group : Fin e → G) (T : Fin e → Finset Lk) :
    deg group (bitSets.symm T) = ∑ i, eS (group i) (T i) := by
  simp only [deg, bitSets, Equiv.coe_fn_symm_mk, decide_eq_true_eq, eS]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]
  congr 1
  ext a; simp

/-- The labelling with bit sets `T` is admissible exactly when every `T i` is even. -/
theorem varOK_bitSets_symm_iff (T : Fin e → Finset Lk) :
    N.VarOK (bitSets.symm T) ↔ ∀ i, N.VarEven (T i) := by
  unfold VarOK VarEven
  have hs : ∀ v i, (∑ a, N.endCount v a * (if bitSets.symm T a i then 1 else 0)) =
      ∑ a ∈ T i, N.endCount v a := fun v i => by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T i)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun a => a ∉ T i) fun a ha => by
      simp [bitSets, (Finset.mem_filter.mp ha).2], add_zero]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp [bitSets, ha]
  simp only [hs]
  exact ⟨fun h i v => h v i, fun h v i => h i v⟩

/-- **The product network**: with the product forms as constraints the
network polynomial is `∏_g B_g^{m_g}`. -/
theorem z_prodFn {group : Fin e → G} {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (F₁ : ∀ c, (oneNet (N.ar c)).Factorization group (fun _ => A c)) :
    N.Z group (fun c => prodFn (F₁ c)) = ∏ g, bpoly F₁ g ^ mult group g.1 := by
  have hwt : ∀ T : Fin e → Finset Lk, N.wt (fun c => prodFn (F₁ c)) (bitSets.symm T) =
      ∏ i, (if N.VarEven (T i) then Phi F₁ (grpOf group i) (T i) else 0) := by
    intro T
    rw [Finset.prod_ite_zero]
    simp only [wt, varOK_bitSets_symm_iff, Finset.mem_univ, true_implies]
    split_ifs
    · simp only [prodFn, Phi]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun c _ => ?_
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    · rfl
  rw [Z, ← bitSets.symm.sum_comp]
  simp only [deg_bitSets_symm, hwt, monomial_sum_prod]
  rw [show (∑ x : Fin e → Finset Lk, ∏ i, monomial (eS (group i) (x i))
      (if N.VarEven (x i) then Phi F₁ (grpOf group i) (x i) else 0)) =
      ∏ i, ∑ T : Finset Lk, monomial (eS (group i) T)
        (if N.VarEven T then Phi F₁ (grpOf group i) T else 0) by
    convert (Fintype.prod_sum fun i (T : Finset Lk) => monomial (eS (group i) T)
      (if N.VarEven T then Phi F₁ (grpOf group i) T else 0)).symm]
  have hB : ∀ i, (∑ T : Finset Lk, monomial (eS (group i) T)
      (if N.VarEven T then Phi F₁ (grpOf group i) T else 0)) = bpoly F₁ (grpOf group i) :=
    fun i => rfl
  simp only [hB]
  rw [← Finset.prod_fiberwise' Finset.univ (grpOf group) (fun g => bpoly F₁ g)]
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [Finset.prod_const]
  congr 1
  unfold mult
  congr 1
  ext i
  simp [grpOf, Subtype.ext_iff]

/-- **(Corollary 27.11), scalar consequence**: replacing every constraint by the
product of its one-bit signatures leaves the network polynomial
unchanged. -/
theorem Factorization.Z_eq_prodFn {group : Fin e → G}
    {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ} (hA : ∀ c, NormalFn group (N.ar c) (A c))
    (F : N.Factorization group A) (F₁ : ∀ c, (oneNet (N.ar c)).Factorization group (fun _ => A c)) :
    N.Z group A = N.Z group (fun c => prodFn (F₁ c)) := by
  rw [F.eq, z_prodFn]
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [F.L_eq_Bpoly hA F₁ g]

end Net

end SymPlGH.Hardness.Sorted.Cycles

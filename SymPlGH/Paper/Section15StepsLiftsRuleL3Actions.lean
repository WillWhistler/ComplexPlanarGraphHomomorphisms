module

public import SymPlGH.Paper.Section15StepsLiftsRuleL3Centres
public import SymPlGH.Paper.Section15StepsLiftsHostLaws
public import SymPlGH.Paper.Section15StepsLiftsRulesPadding
public import SymPlGH.Paper.Section15StepsLiftsLetterB0
public import SymPlGH.Paper.Section15StepsLiftsLetterActions
public import SymPlGH.Paper.Section15StepsLiftsEmpty
public import SymPlGH.Paper.Section15StepsLiftsPlaces
public import SymPlGH.Paper.Section15StepsLiftsPaddingFaithful

/-!
# Section 15.11, Lemma 15.43, rule (L3): the two actions of a central element on a lift

At a place `p_c` of the distinguished classes, for a central element `y` of the list algebra, `ŷ = r₁(y) u_E` acts on
the host by the action `J_y` at the junction of `V Vᵛ` (`junction_eq_hostMul`). For an object whose passage `s`
through the host is unitary on the host, passes its product and its unit, `ŷ` is transparent for `s` if and only if
`s` commutes with `J_y` (`hostPass_junction_iff`). By the faithfulness of padding (Lemma 15.43(iv)) this holds if and
only if the two actions of `y` on the lift agree (`lift_actions_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {W X : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]

/-- **A vector carried across beside every vector is transparent.** -/
theorem transparent_of_mulVec (s : Matrix (W × X) (X × W) ℂ) (w : W → ℂ)
    (h : ∀ z : X → ℂ, s *ᵥ (fun p => z p.1 * w p.2) = fun r => w r.1 * z r.2) : Transparent s w := by
  intro a b
  funext t
  have k := congrFun (h (Pi.single b 1)) (t, a)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    mul_ite, mul_one, mul_zero] at k
  simp only [Matrix.mulVec, dotProduct, passageBlock, Matrix.of_apply]
  rw [k]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

/-- A transparent vector is carried across beside any vector: `c (z ⊗ w) = w ⊗ z`. -/
theorem transparent_carry_mulVec (c : Matrix (W × X) (X × W) ℂ) (w : W → ℂ) (h : Transparent c w) (z : X → ℂ) :
    c *ᵥ (fun p : X × W => z p.1 * w p.2) = fun r => w r.1 * z r.2 := by
  funext ⟨t, a⟩
  have e : ∀ b, ∑ t', c (t, a) (b, t') * w t' = if a = b then w t else 0 := by
    intro b
    have k := congrFun (h a b) t
    simp only [Matrix.mulVec, dotProduct, passageBlock] at k
    rw [k]; split_ifs <;> rfl
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  calc ∑ b, ∑ t', c (t, a) (b, t') * (z b * w t') = ∑ b, z b * ∑ t', c (t, a) (b, t') * w t' := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = w t * z a := by simp only [e, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; ring

/-- A product applied to a fixed first factor, beside a further wire. -/
theorem kron_one_lift_mulVec {A : Type} [Fintype A] [DecidableEq A] (Hm : Matrix A (A × A) ℂ) (yv : A → ℂ)
    (v : A × X → ℂ) :
    (Hm ⊗ₖ (1 : Matrix X X ℂ)) *ᵥ (fun p : (A × A) × X => yv p.1.1 * v (p.1.2, p.2)) =
      ((Hm * Matrix.of fun (p : A × A) (e : A) => yv p.1 * if p.2 = e then 1 else 0) ⊗ₖ (1 : Matrix X X ℂ)) *ᵥ v := by
  funext r
  obtain ⟨e₀, x₀⟩ := r
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

section PadGeneric

variable {Mt Ut Lt Ht Xp Tp : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut]
  [Fintype Lt] [DecidableEq Lt] [Fintype Ht] [DecidableEq Ht] [Fintype Xp] [DecidableEq Xp]
  [Fintype Tp] [DecidableEq Tp]

theorem padA3_mul_right_lift (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) (A : Matrix Lt Lt ℂ) :
    padA3 (Mt := Mt) (Ht := Ht) (Y * (A ⊗ₖ (1 : Matrix Ut Ut ℂ))) =
      padA3 (Mt := Mt) (Ht := Ht) Y * ((((1 : Matrix Mt Mt ℂ) ⊗ₖ A) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ)) := by
  ext ⟨m, ⟨u, ⟨l, h⟩⟩⟩ ⟨⟨⟨m', l'⟩, u'⟩, h'⟩
  simp only [padA3, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
    Equiv.refl_apply, Prod.map, Equiv.coe_refl, id, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
  try (split_ifs <;> ring)

theorem liftAct_padA4 (φ : Matrix (Mt × Lt) (Xp × Mt) ℂ) (A : Matrix Lt Lt ℂ) :
    ((((1 : Matrix Mt Mt ℂ) ⊗ₖ A) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ)) * padA4 (Ut := Ut) (Ht := Ht) φ =
      padA4 (Ut := Ut) (Ht := Ht) (((1 : Matrix Mt Mt ℂ) ⊗ₖ A) * φ) := by
  ext ⟨⟨⟨m, l⟩, u⟩, h⟩ ⟨x, ⟨⟨m', u'⟩, h'⟩⟩
  simp only [padA4, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
    Equiv.refl_apply, Prod.map, Equiv.coe_refl, id, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
  try (split_ifs <;> ring)

theorem padA4_mul_leg (φ : Matrix (Mt × Lt) (Xp × Mt) ℂ) (Bm : Matrix Mt Mt ℂ) :
    padA4 (Ut := Ut) (Ht := Ht) (φ * ((1 : Matrix Xp Xp ℂ) ⊗ₖ Bm)) =
      padA4 (Ut := Ut) (Ht := Ht) φ * ((1 : Matrix Xp Xp ℂ) ⊗ₖ ((Bm ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ))) := by
  ext ⟨⟨⟨m, l⟩, u⟩, h⟩ ⟨x, ⟨⟨m', u'⟩, h'⟩⟩
  simp only [padA4, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
    Equiv.refl_apply, Prod.map, Equiv.coe_refl, id, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
  try (split_ifs <;> ring)

/-- **The padding of `Y (A ⊗ 1)`**, when `φ` carries `B` on `M` to `A` on the lift: `(1 ⊗ A) φ = φ (1 ⊗ B)`. -/
theorem padGen_mul_liftAct (Cm : Matrix Tp ((Mt × Ut) × Ht) ℂ) (ψ : Matrix (Ht × Xp) (Lt × Ht) ℂ)
    (φ : Matrix (Mt × Lt) (Xp × Mt) ℂ) (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) (A : Matrix Lt Lt ℂ) (Bm : Matrix Mt Mt ℂ)
    (hφ : ((1 : Matrix Mt Mt ℂ) ⊗ₖ A) * φ = φ * ((1 : Matrix Xp Xp ℂ) ⊗ₖ Bm)) :
    padGen Cm ψ φ (Y * (A ⊗ₖ (1 : Matrix Ut Ut ℂ))) =
      padGen Cm ψ φ Y * ((1 : Matrix Xp Xp ℂ) ⊗ₖ ((Bm ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ))) := by
  unfold padGen
  rw [padA3_mul_right_lift]
  simp only [Matrix.mul_assoc]
  rw [liftAct_padA4, hφ, padA4_mul_leg]

end PadGeneric

end Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "E" => returning (shoreKindCharts M) sort pc (padded [])
local notation "lcap" => legCap (shoreKindCharts M) sort pc
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])
local notation "Jy" => junctionAt (shoreKindCharts M) sort [true] [false] (T := padded []) rfl

/-- **The data of a place of the distinguished classes**: the normalisation `c` of the cap of the leg, and the cuts. -/
theorem place_data (hpc : IsPlace M sort pc) :
    ∃ c : ℝ, 0 < c ∧ lcap * lcapᴴ = (c : ℂ) • 1 ∧ (shoreFamily M).frameProd sort pc pc = pc ∧ Qh * Qh = Qh ∧
      Pm * Pm = Pm ∧ Qhᴴ = Qh ∧ Pmᴴ = Pm ∧ Eᴴ = E := by
  obtain ⟨hP, hQ, -, -, -⟩ := isPlace_legs hpc
  obtain ⟨hl, hr, -⟩ := isPlace_facts hpc
  have hEh : (returning (shoreKindCharts M) sort pc (padded []))ᴴ = returning (shoreKindCharts M) sort pc (padded []) := by
    unfold returning returnProj
    rw [conjTranspose_mul, (hl _).2, (hr _ _).2, adjLeft_adjRight_comm]
  obtain ⟨lnum, rnum, hsl, hsr, a, b, ha, hb, rfl⟩ := hpc
  obtain ⟨hgram, hpos⟩ := legCap_gram_shore M sort lnum rnum hsl hsr a b ha hb
  have hp := frameProd_place_self sort (shore_flipsL M hsl ha) (shore_flipsR M hsr hb)
  exact ⟨_, hpos, hgram, hp, hQ, hP, (hr _ _).2, (hl _).2, hEh⟩

/-- **`ŷ` acts on the host by the junction action**: `J_y e = m_E(ŷ ⊗ e)` for `e` in the host, `y` central. -/
theorem junction_eq_hostMul (hpc : IsPlace M sort pc) (y : Gs → ℂ) (hy : ListCentral M sort y) (e : Eh → ℂ)
    (he : E *ᵥ e = e) :
    Jy y *ᵥ e = hostMul M sort pc *ᵥ (fun p => hostHat M sort pc y p.1 * e p.2) := by
  obtain ⟨c, hc, hgram, hp, hQi, hPi, hQh, hPh, hEh⟩ := place_data hpc
  have hJe : E *ᵥ (Jy y *ᵥ e) = Jy y *ᵥ e := by
    rw [Matrix.mulVec_mulVec, ← junctionAt_returning_comm' (T := padded []) [true] [false] rfl y hy,
      ← Matrix.mulVec_mulVec, he]
  refine host_eq_of_act (c := c) hc hp hQi _ _ hJe (host_hostMul hp _) fun x => ?_
  have k : (fun p : Eh × Gm => (Jy y *ᵥ e) p.1 * x p.2) = (Jy y ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ fun p => e p.1 * x p.2 := by
    rw [kron_mulVec_prodVec, Matrix.one_mulVec]
  rw [k, Matrix.mulVec_mulVec, hostAct_junction hc y hy, ← Matrix.mulVec_mulVec, hostAct_mul hc hp hQi hPi,
    hostAct_hostHat hc hgram hp hQi hPi hQh hPh hEh y hy, legM_hostAct_vec hPi]

section Pass

variable {Xo : Type} [Fintype Xo] [DecidableEq Xo]

/-- The passage through the host is cut by the host on its two sides. -/
theorem hostPass_cut (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) (hU : HostUnitary M sort pc s) (hEE : E * E = E) :
    s * ((1 : Matrix Xo Xo ℂ) ⊗ₖ E) = s ∧ (E ⊗ₖ (1 : Matrix Xo Xo ℂ)) * s = s := by
  have h1 : (sᴴ * s) * (sᴴ * s) = sᴴ * s := by
    rw [hU.1, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hEE]
  have h2 := fixed_of_partialIsometry s h1
  refine ⟨?_, ?_⟩
  · rw [← hU.1, ← Matrix.mul_assoc, h2]
  · rw [← hU.2, h2]

/-- **The passage of the product of the host, on vectors.** -/
theorem hostProduct_mulVec (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) (hP : HostProduct M sort pc s) (z : Xo → ℂ)
    (a b : Eh → ℂ) :
    s *ᵥ (fun p => z p.1 * (hostMul M sort pc *ᵥ fun r => a r.1 * b r.2) p.2) =
      (hostMul M sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) *ᵥ
        ((((1 : Matrix Eh Eh ℂ) ⊗ₖ s).submatrix (Equiv.prodAssoc Eh Eh Xo) id) *ᵥ
          (((s ⊗ₖ (1 : Matrix Eh Eh ℂ)).submatrix (Equiv.prodAssoc Eh Xo Eh).symm (Equiv.prodAssoc Xo Eh Eh).symm) *ᵥ
            fun p => z p.1 * (a p.2.1 * b p.2.2))) := by
  have k := congrArg (fun A => A *ᵥ fun p : Xo × (Eh × Eh) => z p.1 * (a p.2.1 * b p.2.2)) hP
  simp only at k
  rw [← Matrix.mulVec_mulVec] at k
  have hv : ((1 : Matrix Xo Xo ℂ) ⊗ₖ hostMul M sort pc) *ᵥ (fun p : Xo × (Eh × Eh) => z p.1 * (a p.2.1 * b p.2.2)) =
      fun p => z p.1 * (hostMul M sort pc *ᵥ fun r => a r.1 * b r.2) p.2 :=
    (kron_mulVec_prodVec (1 : Matrix Xo Xo ℂ) (hostMul M sort pc) z (fun r : Eh × Eh => a r.1 * b r.2)).trans
      (by rw [Matrix.one_mulVec])
  rw [hv] at k
  rw [k]
  simp only [← Matrix.mulVec_mulVec]

/-- **`ŷ` is transparent for the passage through the host if and only if the passage commutes with `J_y`**, for an
object whose passage is unitary on the host, passes its product and its unit, and a central element `y`. -/
theorem hostPass_junction_iff (hpc : IsPlace M sort pc) (s : Matrix (Eh × Xo) (Xo × Eh) ℂ)
    (hU : HostUnitary M sort pc s) (hP : HostProduct M sort pc s) (hu : HostUnit M sort pc s) (y : Gs → ℂ)
    (hy : ListCentral M sort y) :
    s * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Jy y) = (Jy y ⊗ₖ (1 : Matrix Xo Xo ℂ)) * s ↔
      Transparent s (hostHat M sort pc y) := by
  obtain ⟨c, hc, hgram, hp, hQi, hPi, hQh, hPh, hEh⟩ := place_data hpc
  have hEE : E * E = E := host_idem M sort pc hp
  obtain ⟨hsE, hEs⟩ := hostPass_cut s hU hEE
  have hkron : ∀ (A : Matrix Eh Eh ℂ) (z : Xo → ℂ) (e : Eh → ℂ),
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ A) *ᵥ (fun p => z p.1 * e p.2) = fun p => z p.1 * (A *ᵥ e) p.2 := fun A z e =>
    (kron_mulVec_prodVec (1 : Matrix Xo Xo ℂ) A z e).trans (by rw [Matrix.one_mulVec])
  have hkron' : ∀ (A : Matrix Eh Eh ℂ) (z : Xo → ℂ) (e : Eh → ℂ),
      (A ⊗ₖ (1 : Matrix Xo Xo ℂ)) *ᵥ (fun p => e p.1 * z p.2) = fun p => (A *ᵥ e) p.1 * z p.2 := fun A z e =>
    (kron_mulVec_prodVec A (1 : Matrix Xo Xo ℂ) e z).trans (by rw [Matrix.one_mulVec])
  constructor
  · intro hC
    refine transparent_of_mulVec s _ fun z => ?_
    have k := congrArg (fun A => A *ᵥ fun p : Xo × Eh => z p.1 * hostUnit M sort pc p.2) hC
    simp only at k
    rw [← Matrix.mulVec_mulVec, hkron, ← Matrix.mulVec_mulVec, hu z, hkron'] at k
    exact k
  · intro hT
    -- the action of `ŷ` by the product, as a matrix
    set Ly : Matrix (Eh × Eh) Eh ℂ := Matrix.of fun p e => hostHat M sort pc y p.1 * if p.2 = e then 1 else 0 with hLy
    have hLyv : ∀ e : Eh → ℂ, Ly *ᵥ e = fun p => hostHat M sort pc y p.1 * e p.2 := by
      intro e; funext p
      simp only [hLy, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hH : hostMul M sort pc * Ly * E = Jy y * E := by
      refine sub_eq_zero.mp (matrix_eq_zero_of_mulVec _ fun e => ?_)
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hLyv, ← Matrix.mulVec_mulVec,
        junction_eq_hostMul hpc y hy _ (by rw [Matrix.mulVec_mulVec, hEE]), sub_self]
    have hHk : ((hostMul M sort pc * Ly) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * s = (Jy y ⊗ₖ (1 : Matrix Xo Xo ℂ)) * s := by
      rw [← hEs, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        hH, Matrix.mul_one]
    have hJE : Jy y * E = E * Jy y := junctionAt_returning_comm' (T := padded []) [true] [false] rfl y hy
    refine matrix_ext_prodVec fun z e => ?_
    rw [← Matrix.mulVec_mulVec, hkron]
    -- `s (z ⊗ J e) = s (z ⊗ m(ŷ ⊗ E e))`
    have h1 : s *ᵥ (fun p => z p.1 * (Jy y *ᵥ e) p.2) =
        s *ᵥ (fun p => z p.1 * (hostMul M sort pc *ᵥ fun r => hostHat M sort pc y r.1 * (E *ᵥ e) r.2) p.2) := by
      calc s *ᵥ (fun p => z p.1 * (Jy y *ᵥ e) p.2)
          = s *ᵥ (((1 : Matrix Xo Xo ℂ) ⊗ₖ E) *ᵥ fun p => z p.1 * (Jy y *ᵥ e) p.2) := by
            rw [Matrix.mulVec_mulVec, hsE]
        _ = s *ᵥ (fun p => z p.1 * (Jy y *ᵥ (E *ᵥ e)) p.2) := by
            rw [hkron, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hJE]
        _ = _ := by rw [junction_eq_hostMul hpc y hy _ (by rw [Matrix.mulVec_mulVec, hEE])]
    rw [h1, hostProduct_mulVec s hP]
    -- the first passage carries `ŷ` across `z`
    have h2 : ((s ⊗ₖ (1 : Matrix Eh Eh ℂ)).submatrix (Equiv.prodAssoc Eh Xo Eh).symm (Equiv.prodAssoc Xo Eh Eh).symm) *ᵥ
        (fun p : Xo × (Eh × Eh) => z p.1 * (hostHat M sort pc y p.2.1 * (E *ᵥ e) p.2.2)) =
        fun p : Eh × (Xo × Eh) => hostHat M sort pc y p.1 * (z p.2.1 * (E *ᵥ e) p.2.2) := by
      rw [Matrix.submatrix_mulVec_equiv]
      have hw : ((fun p : Xo × (Eh × Eh) => z p.1 * (hostHat M sort pc y p.2.1 * (E *ᵥ e) p.2.2)) ∘
          ⇑(Equiv.prodAssoc Xo Eh Eh).symm.symm) = fun p : (Xo × Eh) × Eh => (z p.1.1 * hostHat M sort pc y p.1.2) *
            (E *ᵥ e) p.2 := by
        funext p; simp only [Function.comp, Equiv.symm_symm, Equiv.prodAssoc_apply, mul_assoc]
      rw [hw, show (fun p : (Xo × Eh) × Eh => (z p.1.1 * hostHat M sort pc y p.1.2) * (E *ᵥ e) p.2) =
          fun p => (fun r : Xo × Eh => z r.1 * hostHat M sort pc y r.2) p.1 * (E *ᵥ e) p.2 from rfl,
        (kron_mulVec_prodVec s (1 : Matrix Eh Eh ℂ) (fun r : Xo × Eh => z r.1 * hostHat M sort pc y r.2) (E *ᵥ e)),
        Matrix.one_mulVec, transparent_carry_mulVec s _ hT z]
      funext p
      simp only [Function.comp, Equiv.prodAssoc_symm_apply, mul_assoc]
    rw [h2]
    -- the second passage acts on `z ⊗ E e`
    have h3 : (((1 : Matrix Eh Eh ℂ) ⊗ₖ s).submatrix (Equiv.prodAssoc Eh Eh Xo) id) *ᵥ
        (fun p : Eh × (Xo × Eh) => hostHat M sort pc y p.1 * (z p.2.1 * (E *ᵥ e) p.2.2)) =
        fun p : (Eh × Eh) × Xo => hostHat M sort pc y p.1.1 *
          (s *ᵥ fun r => z r.1 * (E *ᵥ e) r.2) (p.1.2, p.2) := by
      rw [show ((1 : Matrix Eh Eh ℂ) ⊗ₖ s).submatrix (⇑(Equiv.prodAssoc Eh Eh Xo)) id =
          ((1 : Matrix Eh Eh ℂ) ⊗ₖ s).submatrix (Equiv.prodAssoc Eh Eh Xo) (Equiv.refl (Eh × (Xo × Eh))) from rfl,
        Matrix.submatrix_mulVec_equiv]
      rw [show (fun p : Eh × (Xo × Eh) => hostHat M sort pc y p.1 * (z p.2.1 * (E *ᵥ e) p.2.2)) ∘ ⇑(Equiv.refl (Eh × (Xo × Eh))).symm =
        fun p => hostHat M sort pc y p.1 * (fun r : Xo × Eh => z r.1 * (E *ᵥ e) r.2) p.2 from rfl,
        (kron_mulVec_prodVec (1 : Matrix Eh Eh ℂ) s (hostHat M sort pc y) (fun r : Xo × Eh => z r.1 * (E *ᵥ e) r.2)),
        Matrix.one_mulVec]
      funext p
      simp only [Function.comp, Equiv.prodAssoc_apply]
    rw [h3]
    -- the product with `ŷ` is `J_y` on the host
    set v := s *ᵥ fun r : Xo × Eh => z r.1 * (E *ᵥ e) r.2 with hv
    have h4 : (hostMul M sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) *ᵥ
        (fun p : (Eh × Eh) × Xo => hostHat M sort pc y p.1.1 * v (p.1.2, p.2)) =
        ((hostMul M sort pc * Ly) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *ᵥ v := by
      exact kron_one_lift_mulVec (hostMul M sort pc) (hostHat M sort pc y) v
    rw [h4, hv, Matrix.mulVec_mulVec, hHk, ← Matrix.mulVec_mulVec, ← hkron, Matrix.mulVec_mulVec _ s, hsE,
      Matrix.mulVec_mulVec]

end Pass

section Lift

variable {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G0" => CodeFamily.Tup (shoreFamily M) sort × strType q []

/-- **The padding of the empty string carries the junction action**: `C_∅ ((r(y) ⊗ 1) ⊗ 1) = J_y C_∅` and
`C_∅ ((1 ⊗ l(y)) ⊗ 1) = J_y C_∅`, for a central element `y`. -/
theorem padConc_nil_junction (y : Gs → ℂ) (hy : ListCentral M sort y) :
    padConc (shoreKindCharts M) sort [] * ((rM y ⊗ₖ (1 : Matrix G0 G0 ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      Jy y * padConc (shoreKindCharts M) sort [] ∧
    padConc (shoreKindCharts M) sort [] *
        (((1 : Matrix Gm Gm ℂ) ⊗ₖ adjLeft (Y := strType q []) (shoreFamily M) sort y) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      Jy y * padConc (shoreKindCharts M) sort [] := by
  have hbal := strConcatTo_balance (K := shoreKindCharts M) (sort := sort) [true] [] [true] rfl y
  have hLR := listLeft_eq_listRight_of_central (F := shoreFamily M) sort y hy
  have hl0 : adjLeft (Y := strType q []) (shoreFamily M) sort y =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier []) y := by
    rw [adjRight_nil (shoreKindCharts M), adjLeft, hLR]
  have hr := strConcatTo_adjRight (K := shoreKindCharts M) (sort := sort) [true] [] [true] rfl y
  have h1 : strConcatTo (shoreKindCharts M) sort [true] [] [true] rfl * (rM y ⊗ₖ (1 : Matrix G0 G0 ℂ)) =
      rM y * strConcatTo (shoreKindCharts M) sort [true] [] [true] rfl := by
    rw [← hbal, hl0, hr]
  have hJ : Jy y * strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl =
      strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl * (rM y ⊗ₖ (1 : Matrix Gh Gh ℂ)) :=
    strConcat_junction (K := shoreKindCharts M) [true] [false] y hy
  have hfirst : padConc (shoreKindCharts M) sort [] * ((rM y ⊗ₖ (1 : Matrix G0 G0 ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      Jy y * padConc (shoreKindCharts M) sort [] := by
    unfold padConc
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, h1, ← Matrix.mul_one (1 : Matrix Gh Gh ℂ),
      Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    exact hJ.symm
  refine ⟨hfirst, ?_⟩
  rw [← hfirst]
  unfold padConc
  simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hbal]

/-- **The passage of the lift through the empty string cancels on the left**: `R_∅ (A ⊗ 1) = R_∅ (B ⊗ 1)` gives
`A = B`, for a lift that passes the identity of `𝒩` unchanged. -/
theorem liftEmpty_cancel (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hR0 : liftPassage_empty_statement Y) (A B : Matrix Y.Λ.L Y.Λ.L ℂ)
    (h : Y.R [] * (A ⊗ₖ (1 : Matrix G0 G0 ℂ)) = Y.R [] * (B ⊗ₖ (1 : Matrix G0 G0 ℂ))) : A = B := by
  set ε := emptyIns (M := M) (sort := sort) (q := q)
  set ιL : Matrix (Y.Λ.L × Gs) Y.Λ.L ℂ := Matrix.of fun p x => if p.1 = x then (1 : ℂ) else 0 with hιL
  set ιR : Matrix (Gs × Y.Λ.L) Y.Λ.L ℂ := Matrix.of fun p x => if p.2 = x then (1 : ℂ) else 0 with hιR
  set Bb := balanceWith sort (listRight (shoreFamily M) sort) Y.Λ.bim.l with hBb
  have hR0' : Y.R [] * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ε) * ιL = (ε ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Bb * ιR := hR0
  have hmov : ∀ Z : Matrix Y.Λ.L Y.Λ.L ℂ, (Z ⊗ₖ (1 : Matrix G0 G0 ℂ)) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ε) * ιL =
      ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ε) * ιL * Z := by
    intro Z
    have k1 : (Z ⊗ₖ (1 : Matrix G0 G0 ℂ)) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ε) =
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ε) * (Z ⊗ₖ (1 : Matrix Gs Gs ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
        Matrix.one_mul]
    have k2 : (Z ⊗ₖ (1 : Matrix Gs Gs ℂ)) * ιL = ιL * Z := by
      ext ⟨a, g⟩ x
      simp only [hιL, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply,
        Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp
    rw [k1, Matrix.mul_assoc, k2, ← Matrix.mul_assoc]
  have hAB : (ε ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Bb * ιR * A = (ε ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Bb * ιR * B := by
    calc (ε ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Bb * ιR * A
        = Y.R [] * (((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ε) * ιL * A) := by rw [← hR0']; simp only [Matrix.mul_assoc]
      _ = Y.R [] * (A ⊗ₖ (1 : Matrix G0 G0 ℂ)) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ε) * ιL := by
          rw [← hmov]; simp only [Matrix.mul_assoc]
      _ = Y.R [] * (B ⊗ₖ (1 : Matrix G0 G0 ℂ)) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ε) * ιL := by rw [h]
      _ = Y.R [] * (((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ε) * ιL * B) := by
          rw [← hmov]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hR0']
  have hεε : (εᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (ε ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, emptyIns_iso, Matrix.one_mul, Matrix.one_kronecker_one]
  have hAB' : Bb * ιR * A = Bb * ιR * B := by
    have k := congrArg (fun Z => (εᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Z) hAB
    simp only [← Matrix.mul_assoc, hεε, Matrix.one_mul] at k
    exact k
  -- contracting the list
  set Γ : Matrix Y.Λ.L (Gs × Y.Λ.L) ℂ := Matrix.of fun x p => if p.2 = x then (1 : ℂ) else 0 with hΓ
  have hΓk : ∀ (Xm : Matrix Gs Gs ℂ) (Ym : Matrix Y.Λ.L Y.Λ.L ℂ), Γ * (Xm ⊗ₖ Ym) * ιR = (∑ g, ∑ g', Xm g g') • Ym := by
    intro Xm Ym
    ext x x'
    simp only [hΓ, hιR, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Fintype.sum_prod_type,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_comm
  have hsum : ∀ a : Gs, ∑ g, ∑ g', listRight (shoreFamily M) sort (Pi.single a 1) g g' = 1 := by
    intro a
    have e := listRight_mulVec_frameProd M sort (Pi.single a 1) ((shoreFamily M).frameUnit sort)
    rw [frameProd_unit_left'] at e
    have e2 : ∀ g, ∑ g', listRight (shoreFamily M) sort (Pi.single a 1) g g' = (Pi.single a (1 : ℂ) : Gs → ℂ) g := by
      intro g
      have := congrFun e g
      simpa [Matrix.mulVec, dotProduct, CodeFamily.frameUnit] using this
    simp only [e2, Finset.sum_pi_single', Finset.mem_univ, ite_true]
  have hΓB : Γ * Bb * ιR = 1 := by
    rw [hBb, balanceWith, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, hΓk, hsum, one_smul]
    exact coUnit_smul_left_sum (F := shoreFamily M) (sort := sort) (BimoduleWire.isLeftActionOf Y.Λ.bim)
  calc A = Γ * Bb * ιR * A := by rw [hΓB, Matrix.one_mul]
    _ = Γ * (Bb * ιR * A) := by simp only [Matrix.mul_assoc]
    _ = Γ * (Bb * ιR * B) := by rw [hAB']
    _ = B := by simp only [← Matrix.mul_assoc]; rw [hΓB, Matrix.one_mul]

/-- **The two actions of a central element on the lift agree if and only if `ŷ` is transparent** (Lemma 15.43,
(L3)), for an object whose passage through the host is unitary on the host and passes its product and its unit, and a
lift that passes the identity of `𝒩` unchanged. -/
theorem lift_actions_iff (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hR0 : liftPassage_empty_statement Y) (hU : HostUnitary M sort pc (cX [])) (hP : HostProduct M sort pc (cX []))
    (hu : HostUnit M sort pc (cX [])) (y : Gs → ℂ) (hy : ListCentral M sort y) :
    Y.Λ.bim.l y = Y.Λ.bim.r y ↔ Transparent (cX []) (hostHat M sort pc y) := by
  rw [← hostPass_junction_iff hpc (cX []) hU hP hu y hy]
  obtain ⟨hPm, hQh', hM, hH, -⟩ := isPlace_legs hpc
  have hm : legSize M ≠ 0 := shore_size_ne_zero M
  have hR := Y.isPass []
  have hl : ∀ η, Y.R [] * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix G0 G0 ℂ)) =
      (adjLeft (Y := strType q []) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R [] := fun η => hR.2.2.1 η
  have ht : balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [])) Y.Λ.bim.l * Y.R [] =
      Y.R [] := isLiftPassage_target Y.Λ hR
  obtain ⟨hJr, hJl⟩ := padConc_nil_junction y hy
  have hpadR := isLiftPassage_padGen Y.Λ hR
  have hco := padConc_coisometry (K := shoreKindCharts M) (sort := sort) []
  have hZ1 : padGen (padConc (shoreKindCharts M) sort []) Y.Λ.ψ Y.Λ.φ (Y.R [] * (Y.Λ.bim.l y ⊗ₖ (1 : Matrix G0 G0 ℂ))) =
      (Jy y ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (cX [] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ padConc (shoreKindCharts M) sort [])) := by
    rw [hl y, padGen_mul_left _ _ _ _ (adjLeft (Y := strType q []) (shoreFamily M) sort y), hJl, padGen_mul_conc, hpadR]
  have hZ2 : padGen (padConc (shoreKindCharts M) sort []) Y.Λ.ψ Y.Λ.φ (Y.R [] * (Y.Λ.bim.r y ⊗ₖ (1 : Matrix G0 G0 ℂ))) =
      cX [] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Jy y * padConc (shoreKindCharts M) sort [])) := by
    rw [padGen_mul_liftAct _ _ _ _ (Y.Λ.bim.r y) (rM y) (Y.Λ.φ_right y).symm, hpadR, Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hJr]
  constructor
  · intro hlr
    rw [hlr] at hZ1
    have k := congrArg (fun A => A * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (padConc (shoreKindCharts M) sort [])ᴴ)) (hZ1.symm.trans hZ2)
    simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hco, Matrix.one_kronecker_one,
      Matrix.mul_one] at k
    exact k.symm
  · intro hC
    refine liftEmpty_cancel Y hR0 _ _ ?_
    refine liftMap_eq_of_padGen Y.Λ (legSize M) (legSize M) (mul_ne_zero hm hm) hM hH [] (fun η => ?_) (fun η => ?_)
      ?_ ?_ ?_
    · have hc : adjLeft (Y := strType q []) (shoreFamily M) sort y * adjLeft (Y := strType q []) (shoreFamily M) sort η =
          adjLeft (Y := strType q []) (shoreFamily M) sort η * adjLeft (Y := strType q []) (shoreFamily M) sort y := by
        rw [← adjLeft_mul, ← adjLeft_mul, hy η]
      have hk : (adjLeft (Y := strType q []) (shoreFamily M) sort y ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
          (adjLeft (Y := strType q []) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) =
          (adjLeft (Y := strType q []) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
          (adjLeft (Y := strType q []) (shoreFamily M) sort y ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) := by
        rw [← Matrix.mul_kronecker_mul (adjLeft (Y := strType q []) (shoreFamily M) sort y)
          (adjLeft (Y := strType q []) (shoreFamily M) sort η) (1 : Matrix Y.Λ.L Y.Λ.L ℂ) 1,
          ← Matrix.mul_kronecker_mul (adjLeft (Y := strType q []) (shoreFamily M) sort η)
          (adjLeft (Y := strType q []) (shoreFamily M) sort y) (1 : Matrix Y.Λ.L Y.Λ.L ℂ) 1, hc]
      rw [hl y, Matrix.mul_assoc, hl η, ← Matrix.mul_assoc, hk, Matrix.mul_assoc]
    · have hk2 : (Y.Λ.bim.r y ⊗ₖ (1 : Matrix G0 G0 ℂ)) * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix G0 G0 ℂ)) =
          (Y.Λ.bim.l η ⊗ₖ (1 : Matrix G0 G0 ℂ)) * (Y.Λ.bim.r y ⊗ₖ (1 : Matrix G0 G0 ℂ)) := by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Y.Λ.bim.comm]
      rw [Matrix.mul_assoc, hk2, ← Matrix.mul_assoc, hl η, Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, ht]
    · rw [← Matrix.mul_assoc, ht]
    · rw [hZ1, hZ2, ← Matrix.mul_assoc, ← hC, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

end Lift

end SymPlGH.Paper.Section15Steps

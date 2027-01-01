module

public import SymPlGH.Paper.Section15StepsLiftsSecondWayWire
public import SymPlGH.Paper.Section15StepsLiftsSecondWayStringCarry
public import SymPlGH.Paper.Section15StepsLiftsSeedPass
public import SymPlGH.Paper.Section15StepsLiftsLocalNeutralAll

/-!
# Section 15.11, Lemma 15.48 ((10d)): the two ways of passing one wire, compared by the map rule

* `passesVectorOn_of_transparent`: a vector transparent for a passage is passed on every range.
* `liftPass_carry_empty`: a lift that passes `g : 𝒩 → 𝒩 ⊗ T` unchanged has `R_{X,T} (1 ⊗ g) = (g ⊗ 1) R_{X,∅}`,
  read through the insertion `𝒩 → 𝒩 ⊗ ∅`.
* `cutString_transparent_of_passes`: then the padding `g⁺(u_E)` is transparent for the passage through `T⁺`, the unit
  `u_E` of the host being transparent for the passage through the host (7d).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {W X : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]

/-- **A transparent vector is passed on every range**: `c (x ⊗ v) = v ⊗ x`. -/
theorem passesVectorOn_of_transparent (P : Matrix X X ℂ) (c : Matrix (W × X) (X × W) ℂ) (v : W → ℂ)
    (h : Transparent c v) : PassesVectorOn P c v P := by
  intro w x' x
  have e : ∀ x₀, (∑ s, c (w, x') (x₀, s) * v s) = if x' = x₀ then v w else 0 := by
    intro x₀
    have k := congrFun (h x' x₀) w
    simp only [Matrix.mulVec, dotProduct, passageBlock] at k
    rw [k]
    split_ifs <;> rfl
  simp only [e, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A transparent vector is carried across beside any vector: `c (z ⊗ w) = w ⊗ z`. -/
theorem transparent_mulVec (c : Matrix (W × X) (X × W) ℂ) (w : W → ℂ) (h : Transparent c w) (z : X → ℂ) :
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

/-- **The map `U_f` of the map rule is the identity on the range of `P`** when `f` carries a vector transparent for
the first passage to a nonzero vector transparent for the second. -/
theorem map_rule_unit_of_transparent {T₁ T₂ : Type} [Fintype T₁] [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂]
    (c₁ : Matrix (T₁ × X) (X × T₁) ℂ) (c₂ : Matrix (T₂ × X) (X × T₂) ℂ) (f : Matrix T₂ T₁ ℂ) (P V : Matrix X X ℂ)
    (h : c₂ * ((1 : Matrix X X ℂ) ⊗ₖ f) * (P ⊗ₖ (1 : Matrix T₁ T₁ ℂ)) =
      (f ⊗ₖ (1 : Matrix X X ℂ)) * c₁ * (V ⊗ₖ (1 : Matrix T₁ T₁ ℂ)))
    (v : T₁ → ℂ) (hv : Transparent c₁ v) (hfv : Transparent c₂ (f *ᵥ v)) (hne : f *ᵥ v ≠ 0) : V = P := by
  obtain ⟨t, ht⟩ : ∃ t, (f *ᵥ v) t ≠ 0 := by
    by_contra hh; push_neg at hh; exact hne (funext hh)
  ext a x₀
  have e := congrArg (fun A => (A *ᵥ fun p : X × T₁ => (if p.1 = x₀ then (1 : ℂ) else 0) * v p.2) (t, a)) h
  simp only at e
  have k1 : ∀ (B : Matrix X X ℂ), (B ⊗ₖ (1 : Matrix T₁ T₁ ℂ)) *ᵥ
      (fun p : X × T₁ => (if p.1 = x₀ then (1 : ℂ) else 0) * v p.2) = fun p => B p.1 x₀ * v p.2 := by
    intro B; funext ⟨b, s⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have k2 : ((1 : Matrix X X ℂ) ⊗ₖ f) *ᵥ (fun p : X × T₁ => P p.1 x₀ * v p.2) =
      fun p => P p.1 x₀ * (f *ᵥ v) p.2 := by
    funext ⟨b, s⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have k3 : (f ⊗ₖ (1 : Matrix X X ℂ)) *ᵥ (fun r : T₁ × X => v r.1 * V r.2 x₀) =
      fun r => (f *ᵥ v) r.1 * V r.2 x₀ := by
    funext ⟨s, b⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have eL : (c₂ * ((1 : Matrix X X ℂ) ⊗ₖ f) * (P ⊗ₖ (1 : Matrix T₁ T₁ ℂ))) *ᵥ
      (fun p : X × T₁ => (if p.1 = x₀ then (1 : ℂ) else 0) * v p.2) = fun r => (f *ᵥ v) r.1 * P r.2 x₀ := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, k1, k2]
    exact transparent_mulVec c₂ _ hfv (fun b => P b x₀)
  have eR : ((f ⊗ₖ (1 : Matrix X X ℂ)) * c₁ * (V ⊗ₖ (1 : Matrix T₁ T₁ ℂ))) *ᵥ
      (fun p : X × T₁ => (if p.1 = x₀ then (1 : ℂ) else 0) * v p.2) = fun r => (f *ᵥ v) r.1 * V r.2 x₀ := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, k1,
      show c₁ *ᵥ (fun p : X × T₁ => V p.1 x₀ * v p.2) = fun r => v r.1 * V r.2 x₀ from
        transparent_mulVec c₁ _ hv (fun b => V b x₀), k3]
  have e := congrFun (congrArg (fun A => A *ᵥ fun p : X × T₁ => (if p.1 = x₀ then (1 : ℂ) else 0) * v p.2) h) (t, a)
  simp only at e
  rw [eL, eR] at e
  exact (mul_left_cancel₀ ht e).symm

end Generic

section Shore

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- **A lift that passes `g` unchanged passes it against the empty string**: `R_{X,T} (1 ⊗ g) = (g ⊗ 1) R_{X,∅}`,
read through the insertion `𝒩 → 𝒩 ⊗ ∅`. -/
theorem liftPass_carry_empty (Pw : PlaceLift (pc := pc) Xo cX) (T : List Bool) (g : Matrix (G × strType q T) G ℂ)
    (hgr : ∀ η, g * listRight (shoreFamily M) sort η = adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η * g)
    (hpass : LiftPassesUnchanged Pw T g) (hR0 : liftPassage_empty_statement Pw) :
    Pw.R T * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ (g * (emptyIns (M := M) (sort := sort) (q := q))ᴴ)) =
      ((g * (emptyIns (M := M) (sort := sort) (q := q))ᴴ) ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) * Pw.R [] := by
  set ε := emptyIns (M := M) (sort := sort) (q := q)
  have hεε : εᴴ * ε = 1 := emptyIns_adjoint_mul
  refine eq_of_rightAct_unit (L := Pw.Λ.L) _ _
    (fun η => (1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Pw.Λ.bim.r η) ?_ ?_ ?_
  · intro η
    have hR4 : Pw.R T * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η) =
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Pw.Λ.bim.r η) * Pw.R T := (Pw.isPass T).2.2.2.1 η
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc g, emptyInsAdj_adjRight,
      ← Matrix.mul_assoc g, hgr η, Matrix.mul_assoc,
      show (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η * (g * εᴴ)) =
        ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η) *
          ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ (g * εᴴ)) by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, hR4, Matrix.mul_assoc]
  · intro η
    have hc : ((g * εᴴ) ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) *
        ((1 : Matrix (G × strType q []) (G × strType q []) ℂ) ⊗ₖ Pw.Λ.bim.r η) =
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Pw.Λ.bim.r η) * ((g * εᴴ) ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
        Matrix.one_mul]
    have hR4 : Pw.R [] * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier []) η) =
        ((1 : Matrix (G × strType q []) (G × strType q []) ℂ) ⊗ₖ Pw.Λ.bim.r η) * Pw.R [] := (Pw.isPass []).2.2.2.1 η
    rw [Matrix.mul_assoc, hR4, ← Matrix.mul_assoc, hc, Matrix.mul_assoc]
  · have hR : Pw.R [] * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ ε) *
        (Matrix.of fun (p : Pw.Λ.L × G) (x : Pw.Λ.L) => if p.1 = x then (1 : ℂ) else 0) =
        (ε ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) * balanceWith sort (listRight (shoreFamily M) sort) Pw.Λ.bim.l *
          (Matrix.of fun (p : G × Pw.Λ.L) (x : Pw.Λ.L) => if p.2 = x then (1 : ℂ) else 0) := hR0
    have hp : Pw.R T * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ g) *
        (Matrix.of fun (p : Pw.Λ.L × G) (x : Pw.Λ.L) => if p.1 = x then (1 : ℂ) else 0) =
        (g ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) * balanceWith sort (listRight (shoreFamily M) sort) Pw.Λ.bim.l *
          (Matrix.of fun (p : G × Pw.Λ.L) (x : Pw.Λ.L) => if p.2 = x then (1 : ℂ) else 0) := hpass
    calc Pw.R T * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ (g * εᴴ)) * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ ε) *
          (Matrix.of fun (p : Pw.Λ.L × G) (x : Pw.Λ.L) => if p.1 = x then (1 : ℂ) else 0)
        = Pw.R T * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ g) *
          (Matrix.of fun (p : Pw.Λ.L × G) (x : Pw.Λ.L) => if p.1 = x then (1 : ℂ) else 0) := by
          rw [Matrix.mul_assoc (Pw.R T), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc g, hεε,
            Matrix.mul_one]
      _ = ((g * εᴴ) ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) * (Pw.R [] * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ ε) *
          (Matrix.of fun (p : Pw.Λ.L × G) (x : Pw.Λ.L) => if p.1 = x then (1 : ℂ) else 0)) := by
          rw [hp, hR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc g, hεε,
            Matrix.mul_one, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]; rfl

/-- **The padding of a map passed unchanged, applied to the unit of the host, is transparent**: for a lift `X^♮` that
passes `g : 𝒩 → 𝒩 ⊗ T` unchanged, `C_T (1 ⊗ g ⊗ 1) C_∅^* u_E` is transparent for the passage of `X` through `T⁺`, the
unit `u_E` of the host being transparent for the passage through the host. -/
theorem cutString_transparent_of_passes (hpc : IsPlace M sort pc) (Pw : PlaceLift (pc := pc) Xo cX) (T : List Bool)
    (g : Matrix (G × strType q T) G ℂ)
    (hgr : ∀ η, g * listRight (shoreFamily M) sort η = adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η * g)
    (hpass : LiftPassesUnchanged Pw T g) (hR0 : liftPassage_empty_statement Pw)
    (htr : Transparent (cX []) (hostUnit M sort pc)) :
    Transparent (cX T) (padConc (shoreKindCharts M) sort T *ᵥ
      ((((1 : Matrix Gm Gm ℂ) ⊗ₖ (g * (emptyIns (M := M) (sort := sort) (q := q))ᴴ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *ᵥ
        ((padConc (shoreKindCharts M) sort [])ᴴ *ᵥ hostUnit M sort pc))) := by
  have hmid := padTriple_mid (Mt := Gm) (Ht := Gh) (Xo := Xo) Pw.Λ.ψ Pw.Λ.φ (Pw.R T) (Pw.R [])
    (g * (emptyIns (M := M) (sort := sort) (q := q))ᴴ) (liftPass_carry_empty Pw T g hgr hpass hR0)
  have hK0 := liftStringPass_eq_of_place hpc Pw
  have hCC := padConc_coisometry_gen (shoreKindCharts M) sort []
  have hgen : cX T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ padConc (shoreKindCharts M) sort T) =
      (padConc (shoreKindCharts M) sort T ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
        (padA2 (Mt := Gm) (Ut := G × strType q T) Pw.Λ.ψ * padA3 (Ht := Gh) (Pw.R T) *
          padA4 (Ut := G × strType q T) (Ht := Gh) Pw.Λ.φ) := by
    have k : padGen (padConc (shoreKindCharts M) sort T) Pw.Λ.ψ Pw.Λ.φ (Pw.R T) =
        cX T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ padConc (shoreKindCharts M) sort T) := (Pw.isPass T).2.2.2.2
    rw [← k]
    unfold padGen
    simp only [Matrix.mul_assoc]
  intro a x
  set Xg := ((1 : Matrix Gm Gm ℂ) ⊗ₖ (g * (emptyIns (M := M) (sort := sort) (q := q))ᴴ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)
  have b1 := block_intertwine _ _ _ hgen a x
  have b2 := block_intertwine _ _ _ hmid a x
  have hb0 : passageBlock (padA2 (Mt := Gm) (Ut := G × strType q []) Pw.Λ.ψ * padA3 (Ht := Gh) (Pw.R []) *
      padA4 (Ut := G × strType q []) (Ht := Gh) Pw.Λ.φ) a x =
      (padConc (shoreKindCharts M) sort [])ᴴ * passageBlock (cX []) a x * padConc (shoreKindCharts M) sort [] := by
    rw [← hK0]
    have k := passageBlock_scaled_carry 1 (padConc (shoreKindCharts M) sort [])ᴴ (cX []) a x
    simpa only [one_smul, conjTranspose_conjTranspose] using k
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, b1, Matrix.mul_assoc _ _ Xg, b2, hb0]
  have e2 : padConc (shoreKindCharts M) sort T * (Xg * ((padConc (shoreKindCharts M) sort [])ᴴ *
      passageBlock (cX []) a x * padConc (shoreKindCharts M) sort [])) * (padConc (shoreKindCharts M) sort [])ᴴ =
      padConc (shoreKindCharts M) sort T * Xg * (padConc (shoreKindCharts M) sort [])ᴴ * passageBlock (cX []) a x := by
    simp only [Matrix.mul_assoc]; rw [hCC, Matrix.mul_one]
  rw [e2, ← Matrix.mulVec_mulVec, htr a x]
  split_ifs <;> simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]

end Shore

section MapRule

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The map rule (15.maprule) with `U_f = 1`** (Lemma 15.41), for two wires that the fine classes pass on ranges
and every string: when `f` carries a vector transparent in the first way to a nonzero vector transparent in the
second, `c^{(2)}_X (1 ⊗ f) (P ⊗ 1) = (f ⊗ 1) c^{(1)}_X (P ⊗ 1)` on the part of grade zero `P` of the string. -/
theorem string_map_rule_unit (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
    {T₁ T₂ : List Bool} {Q₁ : Matrix (G × strType q T₁) (G × strType q T₁) ℂ}
    {Q₂ : Matrix (G × strType q T₂) (G × strType q T₂) ℂ}
    (W₁ : FinePassesOn (shoreKindCharts M) sort (shoreFineWires M d) pc T₁ Q₁)
    (W₂ : FinePassesOn (shoreKindCharts M) sort (shoreFineWires M d) pc T₂ Q₂)
    (f : Matrix (G × strType q T₂) (G × strType q T₁) ℂ) (hf : (shoreKindCharts M).Realisable sort T₁ T₂ f)
    (hfQ : Q₂ * f * Q₁ = f) (L : List FineLetter) (Pz : GradeZeroString d L)
    (v : G × strType q T₁ → ℂ) (hv : Q₁ *ᵥ v = v) (hvt : ∀ b, Transparent (finePassOfOn W₁ b) v)
    (hfvt : ∀ b, Transparent (finePassOfOn W₂ b) (f *ᵥ v)) (hne : f *ᵥ v ≠ 0) :
    stringPass d (finePassOfOn W₂) L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ f) *
        (Pz.P ⊗ₖ (1 : Matrix (G × strType q T₁) (G × strType q T₁) ℂ)) =
      (f ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) * stringPass d (finePassOfOn W₁) L *
        (Pz.P ⊗ₖ (1 : Matrix (G × strType q T₁) (G × strType q T₁) ℂ)) := by
  have hf0 : f ≠ 0 := fun h0 => hne (by rw [h0, Matrix.zero_mulVec])
  have hf₁ : f * Q₁ = f := by rw [← hfQ, Matrix.mul_assoc, W₁.Q_idem]
  have hf₂ : Q₂ * f = f := by rw [← hfQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, W₂.Q_idem]
  have hfv : Q₂ *ᵥ (f *ᵥ v) = f *ᵥ v := by rw [Matrix.mulVec_mulVec, hf₂]
  have ht₁ := transparent_stringPass (d := d) (fun b => (finePassOfOn_onRange W₁ b).1) hv hvt L
  have ht₂ := transparent_stringPass (d := d) (fun b => (finePassOfOn_onRange W₂ b).1) hfv hfvt L
  cases L with
  | nil =>
      ext ⟨t, a⟩ ⟨x, t'⟩
      simp only [stringPass, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

  | cons l L =>
      obtain ⟨V, hV⟩ := local_neutral_onRange_all lxfer W₁ W₂ f hf hfQ hf0 (l :: L) Pz
      have h := string_map_rule_range W₁.Q_herm W₁.Q_idem W₂.Q_herm W₂.Q_idem (finePassOfOn_onRange W₁)
        (finePassOfOn_onRange W₂) l L f hf₁ hf₂ Pz.P V hV
      have hVP := map_rule_unit_of_transparent _ _ f Pz.P V h v ht₁ ht₂ hne
      rw [hVP] at h
      exact h

end MapRule

end SymPlGH.Paper.Section15Steps

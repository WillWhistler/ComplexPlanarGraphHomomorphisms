module

public import SymPlGH.Paper.Section15StepsLiftsRuleL5Padding
public import SymPlGH.Paper.Section15StepsLiftsSecondWayMapRule
public import SymPlGH.Paper.Section15StepsLiftsSecondWayRealisable
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyKeeps
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyBlocks
public import SymPlGH.Paper.Section15StepsLiftsHostUnitGenerates
public import SymPlGH.Paper.Section15StepsLiftsConcatRules
public import SymPlGH.Paper.Section15StepsLiftsWireCross
public import SymPlGH.Paper.Section15StepsLiftsOfMaps
public import SymPlGH.Paper.Section15StepsShoreChartsKinds

/-!
# Section 15.11, Lemma 15.43 (8b), rule (L5): the anchor rule at the shores

At a place of the distinguished classes, for a realisable map `f : 𝒩 ⊗ T → 𝒩 ⊗ T'` that commutes with the two
actions, its padding `f⁺ = C' (M ⊗ f ⊗ H) C^*` is a realisable map between the padded strings returning to the place
(`padStringMap_realisable`, `returning_padStringMap`, `padStringMap_returning`). By the map rule (15.maprule) on the
ranges, the passages of an object of grade zero carry `f⁺` up to a map `U_f` of the object
(`GradeZeroRange.pass_map_rule`), and `U_f = 1` as soon as `f⁺` carries a vector transparent for the object to a
nonzero vector transparent for it (`GradeZeroRange.pass_anchor`). For a map `g : 𝒩 → 𝒩 ⊗ T` that the lift passes
unchanged, the padding `g⁺(u_E)` of the unit of the host is such a vector, `f⁺ g⁺(u_E) = (f g)⁺(u_E)`, and the latter
is not zero when `f g ≠ 0`, padding being faithful (Lemma 15.40). This is (L5) (`rule_L5_shore`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {Tw₁ Tw₂ S Xo : Type} [Fintype Tw₁] [DecidableEq Tw₁] [Fintype Tw₂] [DecidableEq Tw₂] [Fintype S]
  [DecidableEq S] [Fintype Xo] [DecidableEq Xo]

/-- **The map rule compressed to the range of an isometry**: if `c₂ (1 ⊗ f) (P ⊗ 1) = (f ⊗ 1) c₁ (V ⊗ 1)` on a
string, `ι` is an isometry into the range of `P` whose range projection commutes with the cut passage
`c₁ (1 ⊗ Q₁)`, and `f` maps the range of `Q₁` into that of `Q₂`, then the compressed passages satisfy
`c^ι₂ (1 ⊗ f) = (f ⊗ 1) c^ι₁ (ι^* V ι ⊗ 1)`. -/
theorem compress_map_rule (c₁ : Matrix (Tw₁ × S) (S × Tw₁) ℂ) (c₂ : Matrix (Tw₂ × S) (S × Tw₂) ℂ)
    (Q₁ : Matrix Tw₁ Tw₁ ℂ) (Q₂ : Matrix Tw₂ Tw₂ ℂ) (Fp : Matrix Tw₂ Tw₁ ℂ) (P V : Matrix S S ℂ)
    (ι : Matrix S Xo ℂ) (hι : ιᴴ * ι = 1) (hPι : P * ι = ι) (hQF : Q₂ * Fp = Fp) (hFQ : Fp * Q₁ = Fp)
    (hkeep : ((1 : Matrix Tw₁ Tw₁ ℂ) ⊗ₖ (ι * ιᴴ)) * (c₁ * ((1 : Matrix S S ℂ) ⊗ₖ Q₁)) =
      (c₁ * ((1 : Matrix S S ℂ) ⊗ₖ Q₁)) * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)))
    (h : c₂ * ((1 : Matrix S S ℂ) ⊗ₖ Fp) * (P ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)) =
      (Fp ⊗ₖ (1 : Matrix S S ℂ)) * c₁ * (V ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ))) :
    ((1 : Matrix Tw₂ Tw₂ ℂ) ⊗ₖ ιᴴ) * c₂ * (ι ⊗ₖ (1 : Matrix Tw₂ Tw₂ ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Q₂) *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ Fp) =
      (Fp ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (((1 : Matrix Tw₁ Tw₁ ℂ) ⊗ₖ ιᴴ) * c₁ * (ι ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)) *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ Q₁)) * ((ιᴴ * V * ι) ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)) := by
  set a₁ := c₁ * ((1 : Matrix S S ℂ) ⊗ₖ Q₁) with ha₁
  clear_value a₁
  have e1 : (ι ⊗ₖ (1 : Matrix Tw₂ Tw₂ ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Q₂) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Fp) =
      ((1 : Matrix S S ℂ) ⊗ₖ Fp) * (P ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)) * (ι ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)) *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ Q₁) := by
    simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hQF, hPι, hFQ]
  have e2 : ((1 : Matrix Tw₂ Tw₂ ℂ) ⊗ₖ ιᴴ) * (Fp ⊗ₖ (1 : Matrix S S ℂ)) =
      (Fp ⊗ₖ (1 : Matrix Xo Xo ℂ)) * ((1 : Matrix Tw₁ Tw₁ ℂ) ⊗ₖ ιᴴ) := by
    simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have e3 : (V ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)) * (ι ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Q₁) =
      ((1 : Matrix S S ℂ) ⊗ₖ Q₁) * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)) *
        ((V * ι) ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)) + ((1 : Matrix S S ℂ) ⊗ₖ Q₁) *
        (((1 - ι * ιᴴ) * (V * ι)) ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)) := by
    simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.add_kronecker]
    congr 1
    rw [Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc, add_sub_cancel]
  have e4 : ((1 : Matrix Tw₁ Tw₁ ℂ) ⊗ₖ ιᴴ) * a₁ * (((1 - ι * ιᴴ) * (V * ι)) ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)) = 0 := by
    have k : ((1 : Matrix Tw₁ Tw₁ ℂ) ⊗ₖ ιᴴ) * a₁ =
        ((1 : Matrix Tw₁ Tw₁ ℂ) ⊗ₖ ιᴴ) * a₁ * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)) := by
      calc ((1 : Matrix Tw₁ Tw₁ ℂ) ⊗ₖ ιᴴ) * a₁
          = ((1 : Matrix Tw₁ Tw₁ ℂ) ⊗ₖ ιᴴ) * (((1 : Matrix Tw₁ Tw₁ ℂ) ⊗ₖ (ι * ιᴴ)) * a₁) := by
            rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc, hι, Matrix.one_mul]
        _ = _ := by rw [hkeep, Matrix.mul_assoc]
    have hz : ι * ιᴴ * (1 - ι * ιᴴ) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc ι ιᴴ, ← Matrix.mul_assoc ιᴴ ι, hι, Matrix.one_mul,
        sub_self]
    rw [k, Matrix.mul_assoc _ ((ι * ιᴴ) ⊗ₖ _), ← mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc (ι * ιᴴ),
      hz, Matrix.zero_mul, Matrix.zero_kronecker, Matrix.mul_zero]
  have e5 : (ι ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Q₁) =
      ((1 : Matrix S S ℂ) ⊗ₖ Q₁) * (ι ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)) := by
    simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have e6 : ((ι * ιᴴ) ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)) * ((V * ι) ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)) =
      (ι ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)) * ((ιᴴ * V * ι) ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)) := by
    simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc]
  calc ((1 : Matrix Tw₂ Tw₂ ℂ) ⊗ₖ ιᴴ) * c₂ * (ι ⊗ₖ (1 : Matrix Tw₂ Tw₂ ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Q₂) *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ Fp)
      = ((1 : Matrix Tw₂ Tw₂ ℂ) ⊗ₖ ιᴴ) * (c₂ * ((1 : Matrix S S ℂ) ⊗ₖ Fp) * (P ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ))) *
          (ι ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Q₁) := by
        simp only [Matrix.mul_assoc] at e1 ⊢; rw [e1]
    _ = (Fp ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (((1 : Matrix Tw₁ Tw₁ ℂ) ⊗ₖ ιᴴ) * c₁ *
          ((V ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)) * (ι ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Q₁))) := by
        rw [h]; simp only [← Matrix.mul_assoc]; rw [e2]
    _ = (Fp ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (((1 : Matrix Tw₁ Tw₁ ℂ) ⊗ₖ ιᴴ) * a₁ *
          ((ι * ιᴴ) ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)) * ((V * ι) ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ)) +
          ((1 : Matrix Tw₁ Tw₁ ℂ) ⊗ₖ ιᴴ) * a₁ * (((1 - ι * ιᴴ) * (V * ι)) ⊗ₖ (1 : Matrix Tw₁ Tw₁ ℂ))) := by
        rw [e3, ha₁]; simp only [Matrix.mul_add, Matrix.mul_assoc]
    _ = _ := by
        rw [e4, add_zero, Matrix.mul_assoc _ ((ι * ιᴴ) ⊗ₖ _), e6, ha₁]
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc ((1 : Matrix S S ℂ) ⊗ₖ Q₁), ← e5]
        simp only [Matrix.mul_assoc]

/-- Two passages whose entries are all the identity carry every map between the wires. -/
theorem passage_map_of_blocks_one (c₁ : Matrix (Tw₁ × S) (S × Tw₁) ℂ) (c₂ : Matrix (Tw₂ × S) (S × Tw₂) ℂ)
    (h₁ : ∀ a b, passageBlock c₁ a b = 1) (h₂ : ∀ a b, passageBlock c₂ a b = 1) (A : Matrix Tw₂ Tw₁ ℂ) :
    c₂ * ((1 : Matrix S S ℂ) ⊗ₖ A) = (A ⊗ₖ (1 : Matrix S S ℂ)) * c₁ := by
  have e₁ : ∀ a b t t', c₁ (t, a) (b, t') = if t = t' then 1 else 0 := by
    intro a b t t'
    have k := congrFun (congrFun (h₁ a b) t) t'
    simpa [passageBlock, Matrix.one_apply] using k
  have e₂ : ∀ a b t t', c₂ (t, a) (b, t') = if t = t' then 1 else 0 := by
    intro a b t t'
    have k := congrFun (congrFun (h₂ a b) t) t'
    simpa [passageBlock, Matrix.one_apply] using k
  ext ⟨t, a⟩ ⟨b, t'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, e₁, e₂, mul_ite,
    ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

end Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] {M : pair.ShoreMatrices C finite S.charts}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

section Pad

variable {n : ℕ} {sort : Fin (n + 2) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Ks" => shoreKindCharts M

/-- **The padding of a realisable map between two strings is realisable**, at a place. -/
theorem padStringMap_realisable (xfer : FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (positive : 0 < q) (hpc : IsPlace M sort pc) (T T' : List Bool) (f : Matrix (G × strType q T') (G × strType q T) ℂ)
    (hf : (shoreKindCharts M).Realisable sort T T' f) :
    (shoreKindCharts M).Realisable sort (padded T) (padded T') (padStringMap (K := Ks) (pc := pc) T T' f) := by
  have pC := padConc_realisable M xfer roots conj keep sort positive T
  have pC' := padConc_realisable M xfer roots conj keep sort positive T'
  have hM := (kindList_place_actions_realisable M xfer roots sort conj keep hpc ((Ks).strCarrier [true])
    ((Ks).legString [true]) (legString_wire (M := M) C positive [true])
    (fun s => strCarrier_pass_mem_side M xfer C positive s [true])).1
  have hH := (kindList_place_actions_realisable M xfer roots sort conj keep hpc ((Ks).strCarrier [false])
    ((Ks).legString [false]) (legString_wire (M := M) C positive [false])
    (fun s => strCarrier_pass_mem_side M xfer C positive s [false])).2
  refine (((pC.adjoint C conj keep).comp ((hM.tensor hf).tensor hH)).comp pC').of_eq ?_
  simp only [padStringMap, legMs, legHs, Matrix.mul_assoc]

/-- **The padding lands in the padded string returning to the place**: `T'⁺ f⁺ = f⁺`. -/
theorem returning_padStringMap (hpc : IsPlace M sort pc) (T T' : List Bool)
    (f : Matrix (G × strType q T') (G × strType q T) ℂ) :
    returning Ks sort pc (padded T') * padStringMap (K := Ks) (pc := pc) T T' f =
      padStringMap (K := Ks) (pc := pc) T T' f := by
  obtain ⟨hP, hQ, -, -, -⟩ := isPlace_legs hpc
  unfold padStringMap
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, returning_padConc, Matrix.mul_assoc (padConc Ks sort T'),
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hP, hQ, Matrix.one_mul]

/-- `C^* T⁺ = (M ⊗ 1 ⊗ H) C^*`. -/
theorem padConc_adjoint_returning (hpc : IsPlace M sort pc) (T : List Bool) :
    (padConc Ks sort T)ᴴ * returning Ks sort pc (padded T) =
      ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) ⊗ₖ legHs Ks sort pc) *
        (padConc Ks sort T)ᴴ := by
  obtain ⟨hl, hr, -⟩ := isPlace_facts hpc
  have hPh : (legMs (q := q) sort pc)ᴴ = legMs (q := q) sort pc := (hl _).2
  have hQh : (legHs Ks sort pc)ᴴ = legHs Ks sort pc := (hr _ _).2
  have k := congrArg conjTranspose (returning_padConc Ks sort pc T)
  simpa only [conjTranspose_mul, returning_herm_of hpc, conjTranspose_kronecker, conjTranspose_one, hPh, hQh]
    using k

/-- **The padding is cut by the padded string returning to the place on the source**: `f⁺ T⁺ = f⁺`. -/
theorem padStringMap_returning (hpc : IsPlace M sort pc) (T T' : List Bool)
    (f : Matrix (G × strType q T') (G × strType q T) ℂ) :
    padStringMap (K := Ks) (pc := pc) T T' f * returning Ks sort pc (padded T) =
      padStringMap (K := Ks) (pc := pc) T T' f := by
  obtain ⟨hP, hQ, -, -, -⟩ := isPlace_legs hpc
  unfold padStringMap
  rw [Matrix.mul_assoc, padConc_adjoint_returning hpc, ← Matrix.mul_assoc, Matrix.mul_assoc (padConc Ks sort T'),
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hP, hQ, Matrix.mul_one]

end Pad

section Proj

variable {n : ℕ} {sort : Fin (n + 2) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {d : FineCodeData M.X S.charts.right S.charts.left}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Ks" => shoreKindCharts M

/-- **The map rule for the strings through the padded strings** (Lemma 15.41 on the ranges): for a realisable map
`F` between the padded strings `T⁺`, `T'⁺` returning to the place, the passages of a string of fine classes carry `F`
on the part of grade zero up to a map `V` of the string. -/
theorem stringThrough_padded_map_rule (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (positive : 0 < q) (hpc : IsPlace M sort pc) (T T' : List Bool)
    (Fp : Matrix (G × strType q (padded T')) (G × strType q (padded T)) ℂ)
    (hFr : (shoreKindCharts M).Realisable sort (padded T) (padded T') Fp)
    (hQF : returning Ks sort pc (padded T') * Fp = Fp) (hFQ : Fp * returning Ks sort pc (padded T) = Fp)
    (hF0 : Fp ≠ 0) (L : List FineLetter) (Pz : GradeZeroString d L) :
    ∃ V : Matrix (stringWire d L) (stringWire d L) ℂ,
      stringThrough M d sort pc FP T' L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Fp) *
          (Pz.P ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) =
        (Fp ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) * stringThrough M d sort pc FP T L *
          (V ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) := by
  cases L with
  | nil =>
      refine ⟨Pz.P, ?_⟩
      rw [passage_map_of_blocks_one _ _ (fun a b => FinePassedWire.stringPass_nil_block _ a b)
        (fun a b => FinePassedWire.stringPass_nil_block _ a b) Fp]
  | cons l L' =>
      obtain ⟨-, -, hcent⟩ := isPlace_facts hpc
      let W₁ := (FP T).toOn (kindList_returning_realisable M xfer roots conj keep sort positive hpc (padded T))
        (returning_herm_of hpc _) (returning_idem_of hpc _)
        (fun η => returning_comm (shoreKindCharts M) sort pc _ hcent η)
      let W₂ := (FP T').toOn (kindList_returning_realisable M xfer roots conj keep sort positive hpc (padded T'))
        (returning_herm_of hpc _) (returning_idem_of hpc _)
        (fun η => returning_comm (shoreKindCharts M) sort pc _ hcent η)
      have hW₁ : finePassOfOn W₁ = paddedFinePass M d sort pc FP T := by
        funext b; cases b <;> rfl
      have hW₂ : finePassOfOn W₂ = paddedFinePass M d sort pc FP T' := by
        funext b; cases b <;> rfl
      obtain ⟨V, hneu⟩ := local_neutral_onRange_all lxfer W₁ W₂ Fp hFr (by rw [hQF, hFQ]) hF0 (l :: L') Pz
      have hmap := string_map_rule_range (returning_herm_of hpc _) (returning_idem_of hpc _)
        (returning_herm_of hpc _) (returning_idem_of hpc _) (finePassOfOn_onRange W₁) (finePassOfOn_onRange W₂)
        l L' Fp hFQ hQF Pz.P V hneu
      rw [hW₁, hW₂] at hmap
      exact ⟨V, hmap⟩

/-- **The map rule for an object of grade zero through the padded strings**: its passages carry a realisable map `F`
between the padded strings returning to the place up to a map `U` of the object. -/
theorem GradeZeroRange.pass_map_rule (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (positive : 0 < q) (hpc : IsPlace M sort pc) (X : GradeZeroRange M d sort pc FP) (T T' : List Bool)
    (Fp : Matrix (G × strType q (padded T')) (G × strType q (padded T)) ℂ)
    (hFr : (shoreKindCharts M).Realisable sort (padded T) (padded T') Fp)
    (hQF : returning Ks sort pc (padded T') * Fp = Fp) (hFQ : Fp * returning Ks sort pc (padded T) = Fp)
    (hF0 : Fp ≠ 0) :
    ∃ U : Matrix X.Xo X.Xo ℂ, X.pass T' * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Fp) =
      (Fp ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * X.pass T * (U ⊗ₖ (1 : Matrix (G × strType q (padded T)) _ ℂ)) := by
  obtain ⟨V, hV⟩ := stringThrough_padded_map_rule (FP := FP) lxfer xfer roots conj keep positive hpc T T' Fp hFr
    hQF hFQ hF0 X.word X.part
  have hPι : X.part.P * X.incl = X.incl := by
    rcases X.admitted with h | h
    · rw [← h, Matrix.mul_assoc, X.iso, Matrix.mul_one]
    · have k := congrArg (fun A => A * X.incl) h.1
      simp only [Matrix.mul_assoc, X.iso, Matrix.mul_one] at k
      exact k
  have hkeep := GradeZeroRange.keepsAll xfer conj keep X T
  refine ⟨X.inclᴴ * V * X.incl, ?_⟩
  unfold GradeZeroRange.pass
  exact compress_map_rule _ _ _ _ Fp X.part.P V X.incl X.iso hPι hQF hFQ hkeep hV

/-- **The anchor rule for an object of grade zero through the padded strings** (15.maprule with `U_f = 1`): if `F`
carries a vector transparent for the passage of the object through `T⁺` to a nonzero vector transparent for its
passage through `T'⁺`, then `c_{X,T'⁺} (1 ⊗ F) = (F ⊗ 1) c_{X,T⁺}`. -/
theorem GradeZeroRange.pass_anchor (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (positive : 0 < q) (hpc : IsPlace M sort pc) (X : GradeZeroRange M d sort pc FP) (T T' : List Bool)
    (Fp : Matrix (G × strType q (padded T')) (G × strType q (padded T)) ℂ)
    (hFr : (shoreKindCharts M).Realisable sort (padded T) (padded T') Fp)
    (hQF : returning Ks sort pc (padded T') * Fp = Fp) (hFQ : Fp * returning Ks sort pc (padded T) = Fp)
    (v : G × strType q (padded T) → ℂ) (hv : Transparent (X.pass T) v) (hFv : Transparent (X.pass T') (Fp *ᵥ v))
    (hne : Fp *ᵥ v ≠ 0) :
    X.pass T' * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Fp) = (Fp ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * X.pass T := by
  have hF0 : Fp ≠ 0 := fun h0 => hne (by rw [h0, Matrix.zero_mulVec])
  obtain ⟨U, hU⟩ := GradeZeroRange.pass_map_rule lxfer xfer roots conj keep positive hpc X T T' Fp hFr hQF hFQ hF0
  have hU1 : U = 1 := map_rule_unit_of_transparent (X.pass T) (X.pass T') Fp 1 U
    (by rw [Matrix.one_kronecker_one, Matrix.mul_one]; exact hU) v hv hFv hne
  rw [hU, hU1, Matrix.one_kronecker_one, Matrix.mul_one]

/-- **The unit of the host is transparent for the passage of an object of grade zero through the host** (7d), when
it is for the fine classes of both sides. -/
theorem GradeZeroRange.pass_host_transparent (hpc : IsPlace M sort pc) (X : GradeZeroRange M d sort pc FP)
    (h7 : ∀ b, Transparent (finePassOf (FP []) b) (hostUnit M sort pc)) :
    Transparent (X.pass []) (hostUnit M sort pc) := by
  have hs : Transparent (stringThrough M d sort pc FP [] X.word) (hostUnit M sort pc) :=
    transparent_stringPass (d := d) (fun b => (paddedFinePass_onRange (FP := FP) [] b).1) (returning_hostUnit hpc)
      h7 X.word
  intro y x
  unfold GradeZeroRange.pass
  rw [passageBlock_compressToRange, Matrix.sum_mulVec]
  have e : ∀ a b, ((star (X.incl a y) * X.incl b x) •
      (passageBlock (stringThrough M d sort pc FP [] X.word) a b * returning Ks sort pc (padded []))) *ᵥ
        hostUnit M sort pc = if a = b then (star (X.incl a y) * X.incl b x) • hostUnit M sort pc else 0 := by
    intro a b
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, returning_hostUnit hpc, hs a b]
    split_ifs <;> simp
  simp only [Matrix.sum_mulVec, e, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_smul]
  have hι := congrFun (congrFun X.iso y) x
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hι
  rw [hι]
  split_ifs <;> simp

/-- `(M ⊗ 1 ⊗ H) C_∅^* u_E = C_∅^* u_E`. -/
theorem legs_padUnit (hpc : IsPlace M sort pc) :
    ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (G × strType q []) (G × strType q []) ℂ)) ⊗ₖ legHs Ks sort pc) *ᵥ
        ((padConc Ks sort [])ᴴ *ᵥ hostUnit M sort pc) = (padConc Ks sort [])ᴴ *ᵥ hostUnit M sort pc := by
  obtain ⟨hP, hQ, -, -, -⟩ := isPlace_legs hpc
  set Pl := (legMs (q := q) sort pc ⊗ₖ (1 : Matrix (G × strType q []) (G × strType q []) ℂ)) ⊗ₖ legHs Ks sort pc
  have hPP : Pl * Pl = Pl := by
    simp only [Pl, ← Matrix.mul_kronecker_mul, hP, hQ, Matrix.one_mul]
  have hCR := padConc_adjoint_returning (pc := pc) hpc []
  calc Pl *ᵥ ((padConc Ks sort [])ᴴ *ᵥ hostUnit M sort pc)
      = (Pl * ((padConc Ks sort [])ᴴ * returning Ks sort pc (padded []))) *ᵥ hostUnit M sort pc := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, returning_hostUnit hpc, Matrix.mulVec_mulVec]
    _ = ((padConc Ks sort [])ᴴ * returning Ks sort pc (padded [])) *ᵥ hostUnit M sort pc := by
        rw [hCR, ← Matrix.mul_assoc, hPP]
    _ = _ := by rw [← Matrix.mulVec_mulVec, returning_hostUnit hpc]

/-- `f⁺ C = C' (M ⊗ f ⊗ H)` for a map `f` that commutes with the two actions. -/
theorem padStringMap_mul_padConc (T T' : List Bool) (f : Matrix (G × strType q T') (G × strType q T) ℂ)
    (hfl : ∀ η, f * adjLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * f)
    (hfr : ∀ η, f * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T') η * f) :
    padStringMap (K := Ks) (pc := pc) T T' f * padConc Ks sort T =
      padConc Ks sort T' * ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs Ks sort pc) := by
  unfold padStringMap
  rw [Matrix.mul_assoc, Matrix.mul_assoc, legsMap_gram (K := Ks) (pc := pc) T T' f hfl hfr, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, padConc_coisometry, Matrix.one_mul]

/-- **`f⁺ g⁺(u_E) = (f g)⁺(u_E)`**, for maps `f`, `g` that commute with the two actions. -/
theorem padStringMap_cutUnit (hpc : IsPlace M sort pc) (T T' : List Bool)
    (f : Matrix (G × strType q T') (G × strType q T) ℂ) (g : Matrix (G × strType q T) G ℂ)
    (hfl : ∀ η, f * adjLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * f)
    (hfr : ∀ η, f * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T') η * f) :
    padStringMap (K := Ks) (pc := pc) T T' f *ᵥ (padConc Ks sort T *ᵥ
      ((((1 : Matrix Gm Gm ℂ) ⊗ₖ (g * (emptyIns (M := M) (sort := sort) (q := q))ᴴ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *ᵥ
        ((padConc Ks sort [])ᴴ *ᵥ hostUnit M sort pc))) =
    padConc Ks sort T' *ᵥ
      ((((1 : Matrix Gm Gm ℂ) ⊗ₖ (f * g * (emptyIns (M := M) (sort := sort) (q := q))ᴴ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *ᵥ
        ((padConc Ks sort [])ᴴ *ᵥ hostUnit M sort pc)) := by
  have hz := legs_padUnit (pc := pc) hpc
  calc _ = (padStringMap (K := Ks) (pc := pc) T T' f * padConc Ks sort T *
        (((1 : Matrix Gm Gm ℂ) ⊗ₖ (g * (emptyIns (M := M) (sort := sort) (q := q))ᴴ)) ⊗ₖ (1 : Matrix Gh Gh ℂ))) *ᵥ
        ((padConc Ks sort [])ᴴ *ᵥ hostUnit M sort pc) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = (padConc Ks sort T' *
        (((1 : Matrix Gm Gm ℂ) ⊗ₖ (f * g * (emptyIns (M := M) (sort := sort) (q := q))ᴴ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
        ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (G × strType q []) (G × strType q []) ℂ)) ⊗ₖ legHs Ks sort pc)) *ᵥ
        ((padConc Ks sort [])ᴴ *ᵥ hostUnit M sort pc) := by
        rw [padStringMap_mul_padConc T T' f hfl hfr, Matrix.mul_assoc, Matrix.mul_assoc]
        congr 2
        simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mulVec_mulVec, hz, ← Matrix.mulVec_mulVec]

/-- **The padding of a nonzero map, applied to the unit of the host, is not zero** (Lemma 15.40): for a nonzero map
`h : 𝒩 → 𝒩 ⊗ T` that commutes with the two actions, `C_T (1 ⊗ h ⊗ 1) C_∅^* u_E ≠ 0`. -/
theorem cutUnit_ne_zero (hpc : IsPlace M sort pc) (T : List Bool) (h : Matrix (G × strType q T) G ℂ)
    (hl : ∀ η, h * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * h)
    (hr : ∀ η, h * listRight (shoreFamily M) sort η = adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η * h)
    (h0 : h ≠ 0) :
    padConc Ks sort T *ᵥ
      ((((1 : Matrix Gm Gm ℂ) ⊗ₖ (h * (emptyIns (M := M) (sort := sort) (q := q))ᴴ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *ᵥ
        ((padConc Ks sort [])ᴴ *ᵥ hostUnit M sort pc)) ≠ 0 := by
  intro H
  apply h0
  set ε := emptyIns (M := M) (sort := sort) (q := q)
  set z := (padConc Ks sort [])ᴴ *ᵥ hostUnit M sort pc with hz
  set y := (((1 : Matrix Gm Gm ℂ) ⊗ₖ (h * εᴴ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *ᵥ z with hy
  have hfl : ∀ η, (h * εᴴ) * adjLeft (Y := strType q []) (shoreFamily M) sort η =
      adjLeft (shoreFamily M) sort η * (h * εᴴ) := fun η => by
    rw [Matrix.mul_assoc, emptyIns_adjoint_adjLeft, ← Matrix.mul_assoc, hl, Matrix.mul_assoc]
  have hfr : ∀ η, (h * εᴴ) * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier []) η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η * (h * εᴴ) := fun η => by
    rw [Matrix.mul_assoc, emptyIns_adjoint_adjRight, ← Matrix.mul_assoc, hr, Matrix.mul_assoc]
  have hzB : ((padConc Ks sort [])ᴴ * padConc Ks sort []) *ᵥ z = z := by
    rw [hz, Matrix.mulVec_mulVec, Matrix.mul_assoc, padConc_coisometry, Matrix.mul_one]
  have hz' : ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (G × strType q []) (G × strType q []) ℂ)) ⊗ₖ
      legHs Ks sort pc) *ᵥ z = z := legs_padUnit (pc := pc) hpc
  have hyz : (((1 : Matrix Gm Gm ℂ) ⊗ₖ (h * (emptyIns (M := M) (sort := sort) (q := q))ᴴ)) ⊗ₖ
      (1 : Matrix Gh Gh ℂ)) *ᵥ ((padConc Ks sort [])ᴴ *ᵥ hostUnit M sort pc) = y := rfl
  clear_value z
  set W := (legMs (q := q) sort pc ⊗ₖ (h * εᴴ)) ⊗ₖ legHs Ks sort pc with hW
  have e1 : y = W *ᵥ z := by
    rw [hy]
    nth_rewrite 1 [← hz']
    rw [Matrix.mulVec_mulVec]
    congr 1
    simp only [hW, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hg := legsMap_gram (K := Ks) (pc := pc) [] T (h * εᴴ) hfl hfr
  rw [← hW] at hg
  have hyB : ((padConc Ks sort T)ᴴ * padConc Ks sort T) *ᵥ y = y := by
    rw [e1]
    calc ((padConc Ks sort T)ᴴ * padConc Ks sort T) *ᵥ (W *ᵥ z)
        = ((padConc Ks sort T)ᴴ * padConc Ks sort T) *ᵥ (W *ᵥ (((padConc Ks sort [])ᴴ * padConc Ks sort []) *ᵥ z)) := by
          rw [hzB]
      _ = (((padConc Ks sort T)ᴴ * padConc Ks sort T) * W * ((padConc Ks sort [])ᴴ * padConc Ks sort [])) *ᵥ z := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (W * ((padConc Ks sort [])ᴴ * padConc Ks sort []) * ((padConc Ks sort [])ᴴ * padConc Ks sort [])) *ᵥ z := by
          rw [← hg]
      _ = W *ᵥ (((padConc Ks sort [])ᴴ * padConc Ks sort []) *ᵥ (((padConc Ks sort [])ᴴ * padConc Ks sort []) *ᵥ z)) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = W *ᵥ z := by rw [hzB, hzB]
  have hy0 : y = 0 := by
    rw [← hyB, ← Matrix.mulVec_mulVec, H, Matrix.mulVec_zero]
  exact hostUnit_padded_faithful M hpc (adjLeft (Y := strType q T) (shoreFamily M) sort)
    (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) h (fun η => ⟨hl η, hr η⟩) (hyz.trans hy0)

/-- **Rule (L5), the anchor rule** (Lemma 15.43, (15.anchor)), at the shores, for the lifts of the objects of grade
zero: at a place of the distinguished classes whose host has a unit transparent for the fine classes (7d), for a
realisable map `f : 𝒩 ⊗ T → 𝒩 ⊗ T'` and a map `g : 𝒩 → 𝒩 ⊗ T` that commute with the two actions, with `f g ≠ 0`,
such that the lift passes `g` and `f g` unchanged, `R_{X,T'} (1 ⊗ f) = (f ⊗ 1) R_{X,T}`, and the same for `f^*`. -/
theorem rule_L5_shore_succ (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (positive : 0 < q) (hpc : IsPlace M sort pc)
    (h7 : ∀ b, Transparent (finePassOf (FP []) b) (hostUnit M sort pc)) {X : GradeZeroRange M d sort pc FP}
    (Y : Lifted X) : rule_L5 Y := by
  intro T T' f g hf hfc hgl hgr hfg hpg hpfg
  obtain ⟨hP, hQ, hM, hH, -⟩ := isPlace_legs hpc
  have hm : legSize M ≠ 0 := shore_size_ne_zero M
  have hfl : ∀ η, f * adjLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * f := fun η => (hfc η).1
  have hfr : ∀ η, f * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T') η * f := fun η => (hfc η).2
  have hfl' : ∀ η, fᴴ * adjLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * fᴴ := by
    intro η
    obtain ⟨η', h'⟩ := listLeft_star (shoreFamily M) sort η
    have e : ∀ (Yt : Type) [Fintype Yt] [DecidableEq Yt],
        adjLeft (Y := Yt) (shoreFamily M) sort η = (adjLeft (Y := Yt) (shoreFamily M) sort η')ᴴ := by
      intro Yt _ _
      rw [adjLeft, adjLeft, conjTranspose_kronecker, conjTranspose_one, ← h', conjTranspose_conjTranspose]
    rw [e, e, ← conjTranspose_mul, ← hfl, conjTranspose_mul]
  have hfr' : ∀ η, fᴴ * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T') η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η * fᴴ := by
    intro η
    obtain ⟨η', h'⟩ := adjRight_star_uniform (M := M) (sort := sort) η
    have e1 := h' _ ((shoreKindCharts M).strCarrier T)
    have e2 := h' _ ((shoreKindCharts M).strCarrier T')
    have e1' : adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η =
        (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η')ᴴ := by rw [← e1, conjTranspose_conjTranspose]
    have e2' : adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T') η =
        (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T') η')ᴴ := by rw [← e2, conjTranspose_conjTranspose]
    rw [e1', e2', ← conjTranspose_mul, ← hfr, conjTranspose_mul]
  have hR0 := liftPassage_empty_of_place hpc Y
  have htr := GradeZeroRange.pass_host_transparent hpc X h7
  have hfgl : ∀ η, (f * g) * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * (f * g) := by
    intro η; rw [Matrix.mul_assoc, hgl, ← Matrix.mul_assoc, hfl, Matrix.mul_assoc]
  have hfgr : ∀ η, (f * g) * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T') η * (f * g) := by
    intro η; rw [Matrix.mul_assoc, hgr, ← Matrix.mul_assoc, hfr, Matrix.mul_assoc]
  have hv := cutString_transparent_of_passes hpc Y T g hgr hpg hR0 htr
  have hw := cutString_transparent_of_passes hpc Y T' (f * g) hfgr hpfg hR0 htr
  have hkey := padStringMap_cutUnit (pc := pc) hpc T T' f g hfl hfr
  have hne := cutUnit_ne_zero (pc := pc) hpc T' (f * g) hfgl hfgr hfg
  rw [← hkey] at hw hne
  have hrule := GradeZeroRange.pass_anchor lxfer xfer roots conj keep positive hpc X T T' _
    (padStringMap_realisable xfer roots conj keep positive hpc T T' f hf) (returning_padStringMap hpc T T' f)
    (padStringMap_returning hpc T T' f) _ hv hw hne
  have h1 := liftPassage_anchor_of_padded Y.Λ (legSize M) (legSize M) (mul_ne_zero hm hm) hM hH hP hQ T T'
    (Y.isPass T) (Y.isPass T') f hfl hfr hrule
  exact ⟨h1, liftPassage_anchor_adjoint Y.Λ T T' (Y.isPass T) (Y.isPass T') f hfl' hfr' h1⟩

end Proj

/-- **Rule (L5), the anchor rule** (Lemma 15.43, (15.anchor)), at the shores: at a place of the distinguished
classes whose host has a unit transparent for the fine classes (7d), the lift of every object of grade zero satisfies
(L5). -/
theorem rule_L5_shore (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (positive : 0 < q) {d : FineCodeData M.X S.charts.right S.charts.left} {N : ℕ} {sort : Fin N → Bool}
    {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hpc : IsPlace M sort pc)
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    (h7 : ∀ b, Transparent (finePassOf (FP []) b) (hostUnit M sort pc))
    {X : GradeZeroRange M d sort pc FP} (Y : Lifted X) : rule_L5 Y := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := by
    obtain ⟨lnum, rnum, hl, hr, -⟩ := hpc
    have hne : lnum ≠ rnum := fun e => by rw [e, hr] at hl; exact Bool.noConfusion hl
    refine ⟨N - 2, ?_⟩
    have h1 : lnum.val ≠ rnum.val := fun e => hne (Fin.ext e)
    have := lnum.isLt
    have := rnum.isLt
    omega
  exact rule_L5_shore_succ lxfer xfer roots conj keep positive hpc h7 Y

end SymPlGH.Paper.Section15Steps

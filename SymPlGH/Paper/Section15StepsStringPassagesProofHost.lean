module

public import SymPlGH.Paper.Section15StepsStringPassagesProofInduction
public import SymPlGH.Paper.Section15StepsStringPassagesProofTransferInsert
public import SymPlGH.Evaluation.Odd.Structure.OuterCellTrace

/-!
# Section 15.11, Lemma 15.38 (7g): the host

For the string `V Vᵛ` the passage `c_{V Vᵛ}` of the fine classes of rows is the passage `c_Z` of the host
(15.hostp), read through the chart `L_p ⊗ G_L` of the host. The map `Φ : p𝒩 ⊗ Z → V^p ⊗ 𝒥 ⊗ (Vᵛ)^p`,
`z ↦ ∑ (L_p ⊗ U_m) e_s ⊗ ι^*(p ⊗ ē_s ⊗ z ⊗ e_{s'}) ⊗ (L_p ⊗ Ū_m) e_{s'}`, the cups of `Y Ȳ` on both sides of the
host, commutes with the passages (the cups are transparent for `c` and its mate, and `Θ_b`, `ι^*` commute with
the passages), and `Θ_{V,Vᵛ} Φ = λ² (L_p ⊗ G_L)`: the contraction multiplies each letter of the corner by its
neighbour of `𝒥`, and the diagonal of `Z₀ = U_m U_m^*` is `λ = |S|/q`.

* `vecInsL`, `vecInsR`, `commutesPass_vecInsL`, `commutesPass_vecInsR`: inserting a transparent vector;
* `hostCups`, `hostCups_commutes`: the two cups beside the host;
* `hostListIns`, `hostPhi`, `hostPhi_commutes`;
* `gluing_hostPhi`: `Θ Φ = λ² (L_p ⊗ G_L)`;
* `stringPass_host`: the host clause of Lemma 15.38.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Insert

variable {D X W : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]

/-- The insertion `x ↦ x ⊗ v`. -/
def vecInsR (v : W → ℂ) : Matrix (X × W) X ℂ := Matrix.of fun a x => (if a.1 = x then 1 else 0) * v a.2

/-- The insertion `x ↦ v ⊗ x`. -/
def vecInsL (v : W → ℂ) : Matrix (W × X) X ℂ := Matrix.of fun a x => v a.1 * (if a.2 = x then 1 else 0)

theorem vecInsR_mulVec (v : W → ℂ) (u : X → ℂ) : vecInsR (X := X) v *ᵥ u = Evaluation.Frames.tensorVec u v := by
  funext ⟨x, w⟩
  simp only [vecInsR, Matrix.mulVec, dotProduct, Matrix.of_apply, Evaluation.Frames.tensorVec, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem vecInsL_mulVec (v : W → ℂ) (u : X → ℂ) : vecInsL (X := X) v *ᵥ u = Evaluation.Frames.tensorVec v u := by
  funext ⟨w, x⟩
  simp only [vecInsL, Matrix.mulVec, dotProduct, Matrix.of_apply, Evaluation.Frames.tensorVec, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **Inserting a transparent vector on the right commutes with the passages.** -/
theorem commutesPass_vecInsR {c : Matrix (X × D) (D × X) ℂ} {cw : Matrix (W × D) (D × W) ℂ} {v : W → ℂ}
    (hv : Transparent cw v) : CommutesPass c (successiveCarrierPassage c cw) (vecInsR v) := by
  rw [commutesPass_iff_block]
  intro a b
  refine Matrix.ext_of_mulVec_single fun x => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, vecInsR_mulVec, vecInsR_mulVec,
    passageBlock_successiveCarrierPassage, Matrix.sum_mulVec]
  simp only [kronecker_mulVec_tensorVec', show ∀ a b, passageBlock cw a b *ᵥ v = if a = b then v else 0 from hv]
  rw [Finset.sum_eq_single a]
  · simp
  · intro h _ hh
    rw [if_neg (Ne.symm hh)]
    funext p; simp [Evaluation.Frames.tensorVec]
  · simp

/-- **Inserting a transparent vector on the left commutes with the passages.** -/
theorem commutesPass_vecInsL {c : Matrix (X × D) (D × X) ℂ} {cw : Matrix (W × D) (D × W) ℂ} {v : W → ℂ}
    (hv : Transparent cw v) : CommutesPass c (successiveCarrierPassage cw c) (vecInsL v) := by
  rw [commutesPass_iff_block]
  intro a b
  refine Matrix.ext_of_mulVec_single fun x => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, vecInsL_mulVec, vecInsL_mulVec,
    passageBlock_successiveCarrierPassage, Matrix.sum_mulVec]
  simp only [kronecker_mulVec_tensorVec', show ∀ a b, passageBlock cw a b *ᵥ v = if a = b then v else 0 from hv]
  rw [Finset.sum_eq_single b]
  · simp
  · intro h _ hh
    rw [if_neg hh]
    funext p; simp [Evaluation.Frames.tensorVec]
  · simp

omit [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] in
theorem kron_mulVec_tv {X' Y Y' : Type} [Fintype X'] [Fintype Y'] (A : Matrix X X' ℂ) (B : Matrix Y Y' ℂ)
    (u : X' → ℂ) (v : Y' → ℂ) :
    (A ⊗ₖ B) *ᵥ Evaluation.Frames.tensorVec u v = Evaluation.Frames.tensorVec (A *ᵥ u) (B *ᵥ v) := by
  funext ij
  simp only [Matrix.mulVec, dotProduct, Evaluation.Frames.tensorVec, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- **Adjoining a list wire beside commuting maps.** -/
theorem CommutesPass.listPass {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {N : ℕ}
    (sort : Fin N → σ) {X' : Type} [Fintype X'] [DecidableEq X'] {c : Matrix (X × D) (D × X) ℂ}
    {c' : Matrix (X' × D) (D × X') ℂ} {f : Matrix X' X ℂ} (h : CommutesPass c c' f) :
    CommutesPass (Section15Steps.listPass F sort c) (Section15Steps.listPass F sort c')
      ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ f) := by
  rw [commutesPass_iff_block] at h ⊢
  intro a b
  rw [passageBlock_listPass, passageBlock_listPass, ← mul_kronecker_mul, ← mul_kronecker_mul, h, Matrix.one_mul]

end Insert

section TensorVec

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

theorem tv_sum_left {ι : Type} (s : Finset ι) (u : ι → X → ℂ) (v : Y → ℂ) :
    Evaluation.Frames.tensorVec (∑ i ∈ s, u i) v = ∑ i ∈ s, Evaluation.Frames.tensorVec (u i) v := by
  funext p; simp [Evaluation.Frames.tensorVec, Finset.sum_apply, Finset.sum_mul]

theorem tv_sum_right {ι : Type} (s : Finset ι) (u : X → ℂ) (v : ι → Y → ℂ) :
    Evaluation.Frames.tensorVec u (∑ i ∈ s, v i) = ∑ i ∈ s, Evaluation.Frames.tensorVec u (v i) := by
  funext p; simp [Evaluation.Frames.tensorVec, Finset.sum_apply, Finset.mul_sum]

theorem assocMat_mulVec_tv (u : X → ℂ) (v : Y → ℂ) (w : Z → ℂ) :
    Carrier.assocMat X Y Z *ᵥ Evaluation.Frames.tensorVec u (Evaluation.Frames.tensorVec v w) =
      Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec u v) w := by
  funext ⟨⟨x, y⟩, z⟩
  rw [assocMat_mulVec_apply]
  simp [Evaluation.Frames.tensorVec, mul_assoc]

theorem assocMat_conj_mulVec_tv (u : X → ℂ) (v : Y → ℂ) (w : Z → ℂ) :
    (Carrier.assocMat X Y Z)ᴴ *ᵥ Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec u v) w =
      Evaluation.Frames.tensorVec u (Evaluation.Frames.tensorVec v w) := by
  funext ⟨x, ⟨y, z⟩⟩
  rw [assocMat_conjTranspose_mulVec_apply]
  simp [Evaluation.Frames.tensorVec, mul_assoc]

theorem mateCup_eq_sum :
    (fun p : X × X => SymPlGH.Paper.StepsDualYB.mateCup p ()) =
      ∑ s, Evaluation.Frames.tensorVec (Pi.single s (1 : ℂ)) (Pi.single s 1) := by
  funext ⟨x, y⟩
  simp only [SymPlGH.Paper.StepsDualYB.mateCup, Matrix.of_apply, Finset.sum_apply, Evaluation.Frames.tensorVec,
    Pi.single_apply, mul_ite, mul_one, mul_zero]
  by_cases h : x = y
  · subst h; simp
  · simp [h]

end TensorVec

section Concat

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {X Y : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

theorem adjRight_smul (P : F.Carrier X) (c : ℂ) (η : F.Tup sort → ℂ) :
    adjRight F sort P (c • η) = c • adjRight F sort P η := by
  rw [(isRightActionOf_adjRight (sort := sort) P).expand, (isRightActionOf_adjRight (sort := sort) P).expand η,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, smul_smul]

/-- **The concatenation with a list `η` beside a vector**: `ε(w ⊗ (η ⊗ f)) = r(η) w ⊗ f`. -/
theorem concatGen_mulVec_tv_list (P : F.Carrier X) (w : F.Tup sort × X → ℂ) (η : F.Tup sort → ℂ) (f : Y → ℂ) :
    concatGen sort P (Y := Y) *ᵥ Evaluation.Frames.tensorVec w (Evaluation.Frames.tensorVec η f) =
      fun z => (adjRight F sort P η *ᵥ w) (z.1, z.2.1) * f z.2.2 := by
  funext ⟨g, x, y⟩
  rw [concatGen_mulVec_tensorVec]
  have e : (fun a => Evaluation.Frames.tensorVec η f (a, y)) = f y • η := by
    funext a; simp [Evaluation.Frames.tensorVec, mul_comm]
  rw [e, adjRight_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm]

end Concat

namespace Corner

open SymPlGH.Paper.StepsDualYB (mate mateCup)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "S" => pair.rightSupport
local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass
local notation "ZZ" => pair.rightSupport × Fin q

/-! ### The cups beside the host -/

/-- The cup `∑_s e_s ⊗ ē_s` of `Y ⊗ Ȳ`, in the coordinates `S`. -/
abbrev hostCupVec : S × S → ℂ := fun p => mateCup p ()

/-- **The passage of the fine classes of rows through `Y ⊗ (Ȳ ⊗ Z ⊗ Y) ⊗ Ȳ`**, letter by letter. -/
abbrev hostCupsPass : Matrix (((S × (S × (ZZ × S))) × S) × S) (S × ((S × (S × (ZZ × S))) × S)) ℂ :=
  successiveCarrierPassage (successiveCarrierPassage (cornerPass M)
    (successiveCarrierPassage (mate (cornerPass M)) (successiveCarrierPassage (hostZPass M) (cornerPass M))))
    (mate (cornerPass M))

/-- **The two cups beside the host**: `z ↦ ∑_{s,s'} e_s ⊗ (ē_s ⊗ z ⊗ e_{s'}) ⊗ ē_{s'}`. -/
def hostCups : Matrix ((S × (S × (ZZ × S))) × S) ZZ ℂ :=
  Carrier.assocMat S (S × (ZZ × S)) S *
    (((1 : Matrix S S ℂ) ⊗ₖ Carrier.assocMat S (ZZ × S) S) *
      ((Carrier.assocMat S S ((ZZ × S) × S))ᴴ *
        (vecInsL (X := (ZZ × S) × S) (hostCupVec (pair := pair)) *
          (Carrier.assocMat ZZ S S * vecInsR (X := ZZ) (hostCupVec (pair := pair))))))

/-- **The cups beside the host commute with the passages**: `c_Z` on the host, `c` and `c̄` on the corners. -/
theorem hostCups_commutes : CommutesPass (hostZPass M) (hostCupsPass M) (hostCups (pair := pair)) := by
  obtain ⟨hmagic, -, -, -, -⟩ := cornerPass_laws M
  set c := cornerPass M
  set m := mate c
  set cZ := hostZPass M
  have hcup : Transparent (successiveCarrierPassage c m) (hostCupVec (pair := pair)) :=
    SymPlGH.Paper.Section15Steps.cup_transparent_mate_right hmagic
  have h1 : CommutesPass cZ (successiveCarrierPassage cZ (successiveCarrierPassage c m))
      (vecInsR (X := ZZ) (hostCupVec (pair := pair))) := commutesPass_vecInsR hcup
  have h2 := commutesPass_assoc cZ c m
  have h3 : CommutesPass (successiveCarrierPassage (successiveCarrierPassage cZ c) m)
      (successiveCarrierPassage (successiveCarrierPassage c m) (successiveCarrierPassage (successiveCarrierPassage cZ c) m))
      (vecInsL (X := (ZZ × S) × S) (hostCupVec (pair := pair))) := commutesPass_vecInsL hcup
  have h4 := (commutesPass_assoc c m (successiveCarrierPassage (successiveCarrierPassage cZ c) m)).adjoint_of_unitary
    assocMat_unitary.1 assocMat_unitary.2
  have h5 : CommutesPass (successiveCarrierPassage c (successiveCarrierPassage m
        (successiveCarrierPassage (successiveCarrierPassage cZ c) m)))
      (successiveCarrierPassage c (successiveCarrierPassage (successiveCarrierPassage m (successiveCarrierPassage cZ c)) m))
      ((1 : Matrix S S ℂ) ⊗ₖ Carrier.assocMat S (ZZ × S) S) :=
    CommutesPass.passOne.passKron (commutesPass_assoc m (successiveCarrierPassage cZ c) m)
  have h6 := commutesPass_assoc c (successiveCarrierPassage m (successiveCarrierPassage cZ c)) m
  exact ((((h1.passComp h2).passComp h3).passComp h4).passComp h5).passComp h6

/-! ### The lists beside the cups -/

/-- **The lists of the three factors**: the list of the host on the first factor, `p` on the other two. -/
def hostListIns :
    Matrix (((ListTup M k × S) × (ListTup M k × (S × (ZZ × S)))) × (ListTup M k × S))
      (ListTup M k × ((S × (S × (ZZ × S))) × S)) ℂ :=
  Matrix.of fun a w => (if a.1.1.1 = w.1 then 1 else 0) * (if a.1.1.2 = w.2.1.1 then 1 else 0) * pR a.1.2.1 *
    (if a.1.2.2 = w.2.1.2 then 1 else 0) * pR a.2.1 * (if a.2.2 = w.2.2 then 1 else 0)

theorem hostListIns_mulVec (u : ListTup M k × ((S × (S × (ZZ × S))) × S) → ℂ) :
    hostListIns M k r *ᵥ u = fun a => pR a.1.2.1 * pR a.2.1 * u (a.1.1.1, ((a.1.1.2, a.1.2.2), a.2.2)) := by
  funext a
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (a.1.1.1, ((a.1.1.2, a.1.2.2), a.2.2))]
  · simp only [hostListIns, Matrix.of_apply, if_true]; ring
  · rintro ⟨t, ⟨⟨s1, v⟩, s4⟩⟩ _ h
    simp only [hostListIns, Matrix.of_apply]
    by_cases h1 : a.1.1.1 = t
    · by_cases h2 : a.1.1.2 = s1
      · by_cases h3 : a.1.2.2 = v
        · have h4 : a.2.2 ≠ s4 := fun h4 => h (by rw [h1, h2, h3, h4])
          simp [h4]
        · simp [h3]
      · simp [h2]
    · simp [h1]
  · simp

theorem hostListIns_tensorVec (l : ListTup M k → ℂ) (x : S → ℂ) (y : S × (ZZ × S) → ℂ) (z : S → ℂ) :
    hostListIns M k r *ᵥ Evaluation.Frames.tensorVec l (Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec x y) z) =
      Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec l x)
        (Evaluation.Frames.tensorVec pR y)) (Evaluation.Frames.tensorVec pR z) := by
  rw [hostListIns_mulVec]
  funext a
  simp only [Evaluation.Frames.tensorVec]
  ring

theorem single_prod_eq {A B : Type} [DecidableEq A] [DecidableEq B] (a : A) (b : B) :
    (Pi.single (a, b) (1 : ℂ) : A × B → ℂ) = Evaluation.Frames.tensorVec (Pi.single a 1) (Pi.single b 1) := by
  funext ⟨a', b'⟩
  simp only [Evaluation.Frames.tensorVec, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : a' = a <;> by_cases h2 : b' = b <;> simp [h1, h2]

theorem hostListIns_kron (A : Matrix S S ℂ) (B : Matrix (S × (ZZ × S)) (S × (ZZ × S)) ℂ) (E : Matrix S S ℂ) :
    hostListIns M k r * ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ ((A ⊗ₖ B) ⊗ₖ E)) =
      ((((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ A) ⊗ₖ ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ B)) ⊗ₖ
        ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ E)) * hostListIns M k r := by
  refine Matrix.ext_of_mulVec_single fun ⟨t, ⟨⟨s1, v⟩, s4⟩⟩ => ?_
  have e : (Pi.single (t, ((s1, v), s4)) (1 : ℂ) : ListTup M k × ((S × (S × (ZZ × S))) × S) → ℂ) =
      Evaluation.Frames.tensorVec (Pi.single t 1) (Evaluation.Frames.tensorVec
        (Evaluation.Frames.tensorVec (Pi.single s1 1) (Pi.single v 1)) (Pi.single s4 1)) := by
    rw [single_prod_eq t, single_prod_eq (s1, v) s4, single_prod_eq s1 v]
  rw [e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [kron_mulVec_tv, hostListIns_tensorVec, Matrix.one_mulVec]

theorem passageBlock_succ3 {D X1 X2 X3 : Type} [Fintype D] [DecidableEq D] [Fintype X1] [DecidableEq X1]
    [Fintype X2] [DecidableEq X2] [Fintype X3] [DecidableEq X3] (P1 : Matrix (X1 × D) (D × X1) ℂ)
    (P2 : Matrix (X2 × D) (D × X2) ℂ) (P3 : Matrix (X3 × D) (D × X3) ℂ) (a b : D) :
    passageBlock (successiveCarrierPassage (successiveCarrierPassage P1 P2) P3) a b =
      ∑ h, ∑ g, (passageBlock P1 g b ⊗ₖ passageBlock P2 h g) ⊗ₖ passageBlock P3 a h := by
  rw [passageBlock_successiveCarrierPassage]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [passageBlock_successiveCarrierPassage, kron_finsum_left]

/-- The passage through `(𝒩 ⊗ Y) ⊗ 𝒱 ⊗ (𝒩 ⊗ Ȳ)`, letter by letter. -/
abbrev hostBigPass :
    Matrix ((((ListTup M k × S) × VCoord M k) × (ListTup M k × S)) × S)
      (S × (((ListTup M k × S) × VCoord M k) × (ListTup M k × S))) ℂ :=
  successiveCarrierPassage (successiveCarrierPassage (listPass (OF) (listR k) (legC M true)) (transferAmbPass M k))
    (listPass (OF) (listR k) (legC M false))

theorem hostListIns_commutes :
    CommutesPass (listPass (OF) (listR k) (hostCupsPass M)) (hostBigPass M k) (hostListIns M k r) := by
  rw [commutesPass_iff_block]
  intro a b
  rw [passageBlock_succ3, passageBlock_listPass, passageBlock_succ3, kron_finsum_right, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [kron_finsum_right, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [passageBlock_listPass, passageBlock_listPass, passageBlock_listPass]
  exact (hostListIns_kron M k r _ _ _).symm

/-- The maps `Θ_V ⊗ ι^* ⊗ Θ_{Vᵛ}` onto `V^p ⊗ 𝒥 ⊗ (Vᵛ)^p`. -/
abbrev hostThetas :
    Matrix (((ListTup M k × strType q [true]) × (ListTup M k × (Fin q × Fin q))) × (ListTup M k × strType q [false]))
      (((ListTup M k × S) × VCoord M k) × (ListTup M k × S)) ℂ :=
  (legTheta M k r true ⊗ₖ (transferIotaV M k r)ᴴ) ⊗ₖ legTheta M k r false

/-- **The map `Φ` of the host into `V^p ⊗ 𝒥 ⊗ (Vᵛ)^p`.** -/
def hostPhi :
    Matrix (((ListTup M k × strType q [true]) × (ListTup M k × (Fin q × Fin q))) × (ListTup M k × strType q [false]))
      (ListTup M k × ZZ) ℂ :=
  hostThetas M k r * (hostListIns M k r * ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ hostCups (pair := pair)))

/-- The passage through `V^p ⊗ 𝒥 ⊗ (Vᵛ)^p` made of `c_V`, `c_𝒥`, `c_{Vᵛ}`. -/
abbrev hostSrcPass :
    Matrix ((((ListTup M k × strType q [true]) × (ListTup M k × (Fin q × Fin q))) × (ListTup M k × strType q [false])) × S)
      (S × (((ListTup M k × strType q [true]) × (ListTup M k × (Fin q × Fin q))) × (ListTup M k × strType q [false]))) ℂ :=
  successiveCarrierPassage (successiveCarrierPassage (legPass M k r true) (transferPass M k r)) (legPass M k r false)

/-- **`Φ` commutes with the passages**: `c_Z` on the host with lists, `c_V c_𝒥 c_{Vᵛ}` on the target. -/
theorem hostPhi_commutes
    (hfin : FinitePowerRays (transportedProjection (transferAmbPass M k) (transferRangeProj M k r))) :
    CommutesPass (listPass (OF) (listR k) (hostZPass M)) (hostSrcPass M k r) (hostPhi M k r) := by
  have hlp := (hostCups_commutes M).listPass (OF) (listR k)
  have hL := hostListIns_commutes M k r
  have hJ : CommutesPass (transferAmbPass M k) (transferPass M k r) (transferIotaV M k r)ᴴ := by
    rw [transferPass_eq_thetaPass]
    exact (transferTheta_data M k r).commutes (transfer_range_step M k r hfin)
  have hΘ := ((legPass_commutes M k r true).passKron hJ).passKron (legPass_commutes M k r false)
  exact (hlp.passComp hL).passComp hΘ

/-! ### The column of `Φ` -/

theorem hostCups_col (w0 : ZZ) :
    hostCups (pair := pair) *ᵥ Pi.single w0 1 =
      ∑ s, ∑ s', Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec (Pi.single s 1)
        (Evaluation.Frames.tensorVec (Pi.single s 1) (Evaluation.Frames.tensorVec (Pi.single w0 1) (Pi.single s' 1))))
        (Pi.single s' 1) := by
  have hc : hostCupVec (pair := pair) = ∑ s, Evaluation.Frames.tensorVec (Pi.single s (1 : ℂ)) (Pi.single s 1) :=
    mateCup_eq_sum
  simp only [hostCups, ← Matrix.mulVec_mulVec, vecInsR_mulVec, vecInsL_mulVec, hc]
  simp only [tv_sum_left, tv_sum_right, Matrix.mulVec_sum, assocMat_mulVec_tv, assocMat_conj_mulVec_tv, kron_mulVec_tv,
    Matrix.one_mulVec]
  exact Finset.sum_comm

/-- The vector `(L_p ⊗ U_m) (e_g ⊗ e_s)` of `V^p`. -/
abbrev hostU (t0 : ListTup M k) (s : S) : ListTup M k × strType q [true] → ℂ :=
  legTheta M k r true *ᵥ Evaluation.Frames.tensorVec (Pi.single t0 1) (Pi.single s 1)

/-- The vector `ι^* (p ⊗ ē_s ⊗ z ⊗ e_{s'})` of `𝒥`. -/
abbrev hostJ (s : S) (w0 : ZZ) (s' : S) : ListTup M k × (Fin q × Fin q) → ℂ :=
  (transferIotaV M k r)ᴴ *ᵥ Evaluation.Frames.tensorVec pR
    (Evaluation.Frames.tensorVec (Pi.single s 1) (Evaluation.Frames.tensorVec (Pi.single w0 1) (Pi.single s' 1)))

/-- The vector `(L_p ⊗ Ū_m) (p ⊗ e_{s'})` of `(Vᵛ)^p`. -/
abbrev hostVbar (s' : S) : ListTup M k × strType q [false] → ℂ :=
  legTheta M k r false *ᵥ Evaluation.Frames.tensorVec pR (Pi.single s' 1)

theorem hostPhi_col (t0 : ListTup M k) (w0 : ZZ) :
    hostPhi M k r *ᵥ Pi.single (t0, w0) 1 =
      ∑ s, ∑ s', Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec (hostU M k r t0 s) (hostJ M k r s w0 s'))
        (hostVbar M k r s') := by
  rw [hostPhi, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, single_prod_eq, kron_mulVec_tv, Matrix.one_mulVec,
    hostCups_col]
  simp only [tv_sum_right, Matrix.mulVec_sum, hostListIns_tensorVec, kron_mulVec_tv]

/-! ### The three vectors -/

/-- The list `L_p e_g` of the host. -/
abbrev hostList (t0 : ListTup M k) : ListTup M k → ℂ :=
  listLeft (OF) (listR k) pR *ᵥ Pi.single t0 1

theorem hostU_eq (t0 : ListTup M k) (s : S) :
    hostU M k r t0 s = Evaluation.Frames.tensorVec (hostList M k r t0)
      (fun y : strType q [true] => charts.right.maskedSource y.1 s) := by
  rw [hostU, legTheta]
  erw [kron_mulVec_tv]
  congr 1
  funext ⟨y, u⟩
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  change (∑ z : Fin q, strRightUnit (Fin q) (y, u) z * legU (charts := charts) _ z _) = _
  rw [Finset.sum_eq_single y]
  · simp [strRightUnit, legU]
  · intro b _ hb; simp [strRightUnit, Ne.symm hb]
  · simp

theorem hostV_eq (s' : S) :
    hostVbar M k r s' = Evaluation.Frames.tensorVec pR
      (fun y : strType q [false] => star (charts.right.maskedSource y.1 s')) := by
  rw [hostVbar, legTheta]
  erw [kron_mulVec_tv, listLeft_pR_mulVec M k r]
  congr 1
  funext ⟨y, u⟩
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  change (∑ z : Fin q, strRightUnit (Fin q) (y, u) z * legU (charts := charts) _ z _) = _
  rw [Finset.sum_eq_single y]
  · simp [strRightUnit, legU]
  · intro b _ hb; simp [strRightUnit, Ne.symm hb]
  · simp

theorem ambEmbed_mulVec_tv (g : ListTup M k → ℂ) (s : S) (w0 : ZZ) (s' : S) :
    ambEmbed M k *ᵥ Evaluation.Frames.tensorVec g
      (Evaluation.Frames.tensorVec (Pi.single s 1) (Evaluation.Frames.tensorVec (Pi.single w0 1) (Pi.single s' 1))) =
      fun a => g a.1 * star (charts.right.maskedSource a.2.1 s) * hostZChart charts (a.2.2.1, a.2.2.2.1) w0 *
        charts.right.maskedSource a.2.2.2.2 s' := by
  funext a
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (a.1, (s, (w0, s')))]
  · simp [ambEmbed, Evaluation.Frames.tensorVec]; ring
  · rintro ⟨g', ⟨s1, ⟨w, s2⟩⟩⟩ _ h
    simp only [ambEmbed, Matrix.of_apply, Evaluation.Frames.tensorVec, Pi.single_apply]
    by_cases h1 : a.1 = g'
    · subst h1
      by_cases h2 : s1 = s
      · by_cases h3 : w = w0
        · have h4 : s2 ≠ s' := fun h4 => h (by rw [h2, h3, h4])
          simp [h4]
        · simp [h3]
      · simp [h2]
    · simp [h1]
  · simp

theorem hostJ_eq (s : S) (w0 : ZZ) (s' : S) :
    hostJ M k r s w0 s' = Evaluation.Frames.tensorVec pR
      (fun j : Fin q × Fin q => star (charts.right.maskedSource j.1 s) * hostZChart charts (j.1, j.2) w0 *
        charts.right.maskedSource j.2 s') := by
  rw [hostJ, iotaV_eq, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec, ambEmbed_mulVec_tv]
  funext ⟨g, j⟩
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (g, (j.1, (j.1, (j.2, j.2))))]
  · simp only [conjTranspose_apply, kroneckerMap_apply, gradR_ref, Matrix.diagonal_apply_eq, deltaTwo_apply, if_true,
      Evaluation.Frames.tensorVec, placeOne, listGamma, slotPoint]
    split_ifs <;> simp
  · rintro ⟨g', a⟩ _ h
    simp only [conjTranspose_apply, kroneckerMap_apply, gradR_ref, deltaTwo_apply]
    by_cases h1 : g' = g
    · subst h1
      have h2 : a ≠ (j.1, (j.1, (j.2, j.2))) := fun h2 => h (by rw [h2])
      simp [h2]
    · simp [Matrix.diagonal_apply_ne _ h1]
  · simp

/-! ### `Θ` on the column of `Φ` -/

theorem hostCut_term (t0 : ListTup M k) (s : S) (w0 : ZZ) (s' : S) :
    glueSourceCut M k r [] true false [] *ᵥ Evaluation.Frames.tensorVec
        (Evaluation.Frames.tensorVec (hostU M k r t0 s) (hostJ M k r s w0 s')) (hostVbar M k r s') =
      Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec (hostU M k r t0 s) (hostJ M k r s w0 s'))
        (hostVbar M k r s') := by
  have hc : glueSourceCut M k r [] true false [] =
      (returning (shoreKindCharts M) (listR k) pR [true] ⊗ₖ transferProj M k r) ⊗ₖ
        returning (shoreKindCharts M) (listR k) pR [false] := rfl
  have h1 : returning (shoreKindCharts M) (listR k) pR [true] *ᵥ hostU M k r t0 s = hostU M k r t0 s := by
    rw [hostU, Matrix.mulVec_mulVec, (legTheta_data M k r true).Q_mul]
  have h2 : transferProj M k r *ᵥ hostJ M k r s w0 s' = hostJ M k r s w0 s' := by
    rw [hostJ, Matrix.mulVec_mulVec, (transferTheta_data M k r).Q_mul]
  have h3 : returning (shoreKindCharts M) (listR k) pR [false] *ᵥ hostVbar M k r s' = hostVbar M k r s' := by
    rw [hostVbar, Matrix.mulVec_mulVec, (legTheta_data M k r false).Q_mul]
  rw [hc, kron_mulVec_tv, kron_mulVec_tv, h1, h2, h3]

/-- The coefficients `f(j₁, j₂) = Ū_m(j₁, s) G_L((j₁, j₂), z) U_m(j₂, s')` of the vector of `𝒥`. -/
abbrev host_f (s : S) (w0 : ZZ) (s' : S) : Fin q × Fin q → ℂ :=
  fun j => star (charts.right.maskedSource j.1 s) * hostZChart charts (j.1, j.2) w0 * charts.right.maskedSource j.2 s'

theorem listLeft_pR_eq_gradR :
    listLeft (OF) (listR k) pR = gradR (OF) (listR k) r (refC M) :=
  (listLeft_pR M k r).trans (gradR_ref M k r).symm

theorem gradR_hostList (t0 : ListTup M k) (x : (OF).X true) :
    gradR (OF) (listR k) r x *ᵥ hostList M k r t0 = if x = refC M then hostList M k r t0 else 0 := by
  rw [hostList, listLeft_pR_eq_gradR M k r, Matrix.mulVec_mulVec, gradR_mul]
  split_ifs with h
  · rw [h]
  · exact Matrix.zero_mulVec _

theorem gradR_pR : gradR (OF) (listR k) r (refC M) *ᵥ pR = pR := by
  rw [← listLeft_pR_eq_gradR M k r]; exact listLeft_pR_mulVec M k r

/-- **The entry of the transfer wire at `csup` fixes the coefficients of the vector of `𝒥`.** -/
theorem blockAA_hostF (s : S) (w0 : ZZ) (s' : S) :
    passageBlock ((M.AL.tensor M.AL).pass true) (refC M) (refC M) *ᵥ
      host_f (charts := charts) s w0 s' = host_f (charts := charts) s w0 s' := by
  have h := hostJ_eq M 1 0 s w0 s'
  have hJ : transferProj M 1 0 *ᵥ hostJ M 1 0 s w0 s' = hostJ M 1 0 s w0 s' := by
    rw [hostJ, Matrix.mulVec_mulVec, (transferTheta_data M 1 0).Q_mul]
  rw [h, transferProj_eq, kron_mulVec_tv, gradR_pR] at hJ
  funext j
  have e := congrFun hJ ((fun _ => refC M : ListTup M 1), j)
  simp only [Evaluation.Frames.tensorVec, placeOne, listGamma, slotPoint, if_true, one_mul] at e
  exact e

theorem passageBlock_strOne (h : (OF).X true) :
    passageBlock (((shoreKindCharts M).strCarrier [true]).pass true) h (refC M) =
      passageBlock (M.L1.pass true) h (refC M) ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ) := by
  change passageBlock (successiveCarrierPassage (M.L1.pass true) ((CodeFamily.Carrier.unitC (OF)).pass true)) h
    (refC M) = _
  rw [passageBlock_successiveCarrierPassage, Finset.sum_eq_single h]
  · rw [Carrier.unitC_block, if_pos rfl]
  · intro g _ hg; rw [Carrier.unitC_block, if_neg (Ne.symm hg), Matrix.kronecker_zero]
  · simp

theorem blockL1_U (h : (OF).X true) :
    passageBlock (M.L1.pass true) h (refC M) * charts.right.maskedSource =
      if h = refC M then charts.right.maskedSource else 0 := by
  have hZ := legZ_U M true
  change cornerZ charts * charts.right.maskedSource = charts.right.maskedSource at hZ
  nth_rewrite 1 [← hZ]
  rw [← Matrix.mul_assoc, (cornerProj_block M).2.2.2.1 h (refC M)]
  split_ifs
  · exact hZ
  · exact Matrix.zero_mul _

/-- **The right action of `p` fixes the vector of `V ⊗ A A`** made of the corner and the coefficients of `𝒥`. -/
theorem adjRight_hostXJ (t0 : ListTup M k) (s : S) (w0 : ZZ) (s' : S) :
    adjRight (OF) (listR k) (((shoreKindCharts M).strCarrier [true]).tensor (M.AL.tensor M.AL)) pR *ᵥ
        Evaluation.Frames.tensorVec (hostList M k r t0)
          (Evaluation.Frames.tensorVec (fun y : strType q [true] => charts.right.maskedSource y.1 s)
            (host_f (charts := charts) s w0 s')) =
      Evaluation.Frames.tensorVec (hostList M k r t0)
          (Evaluation.Frames.tensorVec (fun y : strType q [true] => charts.right.maskedSource y.1 s)
            (host_f (charts := charts) s w0 s')) := by
  rw [adjRight_grad (OF) (listR k) r _ (refC M), gradMat, Matrix.sum_mulVec]
  simp only [kron_mulVec_tv, gradR_hostList]
  rw [Finset.sum_eq_single (refC M)]
  · rw [if_pos rfl]
    congr 1
    have hx : (fun y : Fin q × strType q [] => charts.right.maskedSource y.1 s) =
        Evaluation.Frames.tensorVec (charts.right.maskedSource *ᵥ Pi.single s 1) (fun _ : strType q [] => 1) := by
      funext ⟨y, u⟩
      simp [Evaluation.Frames.tensorVec, Matrix.mulVec, dotProduct, Pi.single_apply]
    have key : ∀ h, (passageBlock (((shoreKindCharts M).strCarrier [true]).pass true) h (refC M))ᴴ *ᵥ
        (fun y : strType q [true] => charts.right.maskedSource y.1 s) =
          if h = refC M then (fun y : strType q [true] => charts.right.maskedSource y.1 s) else 0 := by
      intro h
      rw [passageBlock_strOne M h]
      change ((passageBlock (M.L1.pass true) h (refC M) ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ))ᴴ *ᵥ
          (fun y : Fin q × strType q [] => charts.right.maskedSource y.1 s)) =
        (if h = refC M then (fun y : Fin q × strType q [] => charts.right.maskedSource y.1 s) else 0)
      rw [hx, conjTranspose_kronecker, conjTranspose_one, kron_mulVec_tv, Matrix.one_mulVec,
        ((M.L1.magic true).hermitian _ _).eq, Matrix.mulVec_mulVec, blockL1_U]
      split_ifs
      · rfl
      · rw [Matrix.zero_mulVec]; funext p; simp [Evaluation.Frames.tensorVec]
    rw [CodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage, conjTranspose_sum, Matrix.sum_mulVec]
    simp only [conjTranspose_kronecker, kron_mulVec_tv, key]
    rw [Finset.sum_eq_single (refC M)]
    · rw [if_pos rfl, (((M.AL.tensor M.AL).magic true).hermitian _ _).eq, blockAA_hostF]
    · intro h _ hh
      rw [if_neg hh]
      funext p; simp [Evaluation.Frames.tensorVec]
    · simp
  · intro x _ hx
    rw [if_neg hx]
    funext p; simp [Evaluation.Frames.tensorVec]
  · simp

/-- The vector of `V ⊗ (A A) ⊗ Vᵛ` that the contraction reads: `U_m(·, s) ⊗ f ⊗ Ū_m(·, s')`. -/
abbrev hostT (s : S) (w0 : ZZ) (s' : S) : (strType q [true] × (Fin q × Fin q)) × strType q [false] → ℂ :=
  fun x => charts.right.maskedSource x.1.1.1 s * host_f (charts := charts) s w0 s' x.1.2 *
    star (charts.right.maskedSource x.2.1 s')

/-- **`Θ_{V,Vᵛ}` on a term of the column of `Φ`**: the cuts and the concatenations leave the lists `L_p e_g`, and
what remains is the contraction. -/
theorem gluing_hostTerm (t0 : ListTup M k) (s : S) (w0 : ZZ) (s' : S) :
    gluing M k r [] true false [] *ᵥ Evaluation.Frames.tensorVec
        (Evaluation.Frames.tensorVec (hostU M k r t0 s) (hostJ M k r s w0 s')) (hostVbar M k r s') =
      returning (shoreKindCharts M) (listR k) pR [true, false] *ᵥ (glueD M k [] true false [] *ᵥ
        Evaluation.Frames.tensorVec (hostList M k r t0) (hostT (charts := charts) s w0 s')) := by
  rw [gluing_eq_pieces, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hostCut_term]
  congr 2
  have hu : adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier [true]) pR *ᵥ hostU M k r t0 s =
      hostU M k r t0 s := by
    have h1 : returning (shoreKindCharts M) (listR k) pR [true] *ᵥ hostU M k r t0 s = hostU M k r t0 s := by
      rw [hostU, Matrix.mulVec_mulVec, (legTheta_data M k r true).Q_mul]
    rw [← h1, Matrix.mulVec_mulVec, adjRight_returning]
  rw [glueConcat_eq, ← Matrix.mulVec_mulVec, kron_mulVec_tv, Matrix.one_mulVec]
  have hJ := hostJ_eq M k r s w0 s'
  have hV := hostV_eq M k r s'
  change concatGen (listR k) (((shoreKindCharts M).strCarrier [true]).tensor (M.AL.tensor M.AL))
      (Y := strType q [false]) *ᵥ Evaluation.Frames.tensorVec
        (concatGen (listR k) ((shoreKindCharts M).strCarrier [true]) (Y := Fin q × Fin q) *ᵥ
          Evaluation.Frames.tensorVec (hostU M k r t0 s) (hostJ M k r s w0 s')) (hostVbar M k r s') = _
  rw [hJ, concatGen_mulVec_tv_list, hu, hostU_eq, hV, ← hostU_eq]
  have hw : (fun z : ListTup M k × (strType q [true] × (Fin q × Fin q)) =>
      hostU M k r t0 s (z.1, z.2.1) * host_f (charts := charts) s w0 s' z.2.2) =
      Evaluation.Frames.tensorVec (hostList M k r t0)
        (Evaluation.Frames.tensorVec (fun y : strType q [true] => charts.right.maskedSource y.1 s)
          (host_f (charts := charts) s w0 s')) := by
    funext z
    rw [hostU_eq]
    simp only [Evaluation.Frames.tensorVec, mul_assoc]
  rw [hw, concatGen_mulVec_tv_list, adjRight_hostXJ]
  funext z
  simp only [Evaluation.Frames.tensorVec, hostT, mul_assoc]

/-! ### The contraction and the cut of the host -/

include M in
theorem cornerZ_diag (y : Fin q) :
    ∑ s, charts.right.maskedSource y s * star (charts.right.maskedSource y s) = lamR pair := by
  have h := SymPlGH.Evaluation.Odd.OddSupportPair.ShoreMatrices.L1_rightBlock_out_diag (M := M) (refC M) y
  rw [(cornerProj_block M).1] at h
  show _ = (pair.rightSupport.card : ℂ) * (q : ℂ)⁻¹
  rw [← h, cornerZ, Matrix.mul_apply]
  simp [Matrix.conjTranspose_apply]

theorem hostStrChart_col (t0 : ListTup M k) (w0 : ZZ) :
    hostStrChart M k r *ᵥ Pi.single (t0, w0) 1 =
      Evaluation.Frames.tensorVec (hostList M k r t0) (fun y => hostZChart charts (hostStrEquiv (q := q) y) w0) := by
  rw [hostStrChart, single_prod_eq, kron_mulVec_tv]
  congr 1
  funext y
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- **The contraction of the two cups**: summed over the cups, the contraction of `U_m ⊗ f ⊗ Ū_m` is `λ² G_L`. -/
theorem glueD_hostSum (t0 : ListTup M k) (w0 : ZZ) :
    ∑ s, ∑ s', glueD M k [] true false [] *ᵥ
        Evaluation.Frames.tensorVec (hostList M k r t0) (hostT (charts := charts) s w0 s') =
      (lamR pair ^ 2) • (hostStrChart M k r *ᵥ Pi.single (t0, w0) 1) := by
  rw [hostStrChart_col]
  simp only [glueD, kron_mulVec_tv, Matrix.one_mulVec, ← tv_sum_right]
  funext ⟨g, y⟩
  simp only [Pi.smul_apply, Evaluation.Frames.tensorVec, smul_eq_mul]
  have e : ∀ T : (strType q [true] × (Fin q × Fin q)) × strType q [false] → ℂ,
      (thetaContract (q := q) [] true false [] *ᵥ T) y = T (glueEmb [] true false [] y) := by
    intro T
    simp only [Matrix.mulVec, dotProduct, thetaContract_eq_emb, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  rw [Finset.sum_apply]
  simp only [Finset.sum_apply, e]
  have g1 : (glueEmb [] true false [] y).1.1.1 = y.1 := rfl
  have g2 : (glueEmb [] true false [] y).1.2 = (y.1, y.2.1) := rfl
  have g3 : (glueEmb [] true false [] y).2.1 = y.2.1 := rfl
  have g4 : hostStrEquiv (q := q) y = (y.1, y.2.1) := rfl
  simp only [hostT, host_f, g1, g2, g3, g4]
  set y1 := y.1
  set y2 := y.2.1
  have e2 : ∀ s s', charts.right.maskedSource y1 s *
      (star (charts.right.maskedSource y1 s) * hostZChart charts (y1, y2) w0 * charts.right.maskedSource y2 s') *
        star (charts.right.maskedSource y2 s') =
      (charts.right.maskedSource y1 s * star (charts.right.maskedSource y1 s)) *
        (charts.right.maskedSource y2 s' * star (charts.right.maskedSource y2 s')) * hostZChart charts (y1, y2) w0 := by
    intro s s'; ring
  simp only [e2, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [cornerZ_diag M y1, cornerZ_diag M y2]
  ring

/-- **The string `V Vᵛ` returning to `p` contains the host**: `l(p) r(p) (L_p ⊗ G_L) = L_p ⊗ G_L`. -/
theorem returning_hostStrChart :
    returning (shoreKindCharts M) (listR k) pR [true, false] * hostStrChart M k r = hostStrChart M k r := by
  set G' : Matrix (strType q [true, false]) (S × Fin q) ℂ := (hostZChart charts).submatrix (hostStrEquiv (q := q)) id
    with hG'
  have hH : hostStrChart M k r = ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ G') *
      (listLeft (OF) (listR k) pR ⊗ₖ (1 : Matrix ZZ ZZ ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hostStrChart]
  have ey : ∀ (y : strType q [true, false]) (w : S × Fin q), G' y w =
      (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)) * hostZChart charts :
        Matrix (strType q [true, false]) (S × Fin q) ℂ) y w := by
    intro y w
    rcases y with ⟨y1, y2, u⟩
    cases u
    change hostZChart charts (y1, y2) w =
      ∑ x : Fin q × Fin q, ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)) (y1, (y2, ())) x *
        hostZChart charts x w
    rw [Finset.sum_eq_single (y1, y2)]
    · simp [strRightUnit, Matrix.one_apply]
    · rintro ⟨a, b⟩ _ hab
      by_cases ha : y1 = a
      · have hb : ¬ y2 = b := fun hb => hab (by rw [← ha, ← hb])
        simp [strRightUnit, Matrix.one_apply, hb]
      · simp [strRightUnit, Matrix.one_apply, ha]
    · simp
  have hom : Carrier.Hom (M.DL.tensor M.AR) ((shoreKindCharts M).strCarrier [true, false]) G' := by
    have h := M.chart_hom.comp ((Carrier.Hom.id M.L1).kron (hom_strRightUnit M.Lv))
    have e : G' = (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)) * hostZChart charts :
        Matrix (strType q [true, false]) (S × Fin q) ℂ) := by
      funext y w
      exact ey y w
    rw [e]
    exact h
  have hc := adjRight_carrierHom (listR k) _ _ G' hom pR
  have hP := (host_algebra_core M k r).2.2.2.2.1
  have hl : adjLeft (Y := strType q [true, false]) (OF) (listR k) pR *
      ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ G') =
      ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ G') * adjLeft (Y := ZZ) (OF) (listR k) pR := by
    rw [adjLeft, adjLeft, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
  rw [hH]
  unfold returning returnProj
  calc adjLeft (OF) (listR k) pR * adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier [true, false]) pR *
        (((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ G') * (listLeft (OF) (listR k) pR ⊗ₖ (1 : Matrix ZZ ZZ ℂ)))
      = adjLeft (OF) (listR k) pR * (adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier [true, false]) pR *
          ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ G')) * (listLeft (OF) (listR k) pR ⊗ₖ (1 : Matrix ZZ ZZ ℂ)) := by
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ G') *
          (returnProj (OF) (listR k) (M.DL.tensor M.AR) pR * (listLeft (OF) (listR k) pR ⊗ₖ (1 : Matrix ZZ ZZ ℂ))) := by
        rw [← hc, ← Matrix.mul_assoc, hl, returnProj]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hP, ← mul_kronecker_mul, listLeft_pR_idem M k r, Matrix.one_mul]

/-! ### The host clause -/

/-- **`Θ_{V,Vᵛ} Φ = λ² (L_p ⊗ G_L)`.** -/
theorem gluing_hostPhi :
    gluingCons M k r true false [] * hostPhi M k r = (lamR pair ^ 2) • hostStrChart M k r := by
  refine Matrix.ext_of_mulVec_single fun ⟨t0, w0⟩ => ?_
  rw [← Matrix.mulVec_mulVec, hostPhi_col, Matrix.smul_mulVec]
  simp only [Matrix.mulVec_sum]
  have hterm : ∀ s s', gluingCons M k r true false [] *ᵥ Evaluation.Frames.tensorVec
      (Evaluation.Frames.tensorVec (hostU M k r t0 s) (hostJ M k r s w0 s')) (hostVbar M k r s') =
      returning (shoreKindCharts M) (listR k) pR [true, false] *ᵥ (glueD M k [] true false [] *ᵥ
        Evaluation.Frames.tensorVec (hostList M k r t0) (hostT (charts := charts) s w0 s')) :=
    fun s s' => gluing_hostTerm M k r t0 s w0 s'
  simp only [hterm]
  rw [show (∑ s, ∑ s', returning (shoreKindCharts M) (listR k) pR [true, false] *ᵥ (glueD M k [] true false [] *ᵥ
        Evaluation.Frames.tensorVec (hostList M k r t0) (hostT (charts := charts) s w0 s'))) =
      returning (shoreKindCharts M) (listR k) pR [true, false] *ᵥ ∑ s, ∑ s', glueD M k [] true false [] *ᵥ
        Evaluation.Frames.tensorVec (hostList M k r t0) (hostT (charts := charts) s w0 s') by
    simp only [Matrix.mulVec_sum]]
  rw [glueD_hostSum, Matrix.mulVec_smul, Matrix.mulVec_mulVec, returning_hostStrChart]

variable (hfin : FinitePowerRays (transportedProjection (transferAmbPass M k) (transferRangeProj M k r)))
include hfin

/-- **The host** (Lemma 15.38, 7g): for the string `V Vᵛ` the passage of the fine classes of rows is the passage
`c_Z` of the host, carried by the list algebra beside it, read through the chart `L_p ⊗ G_L` of the host. -/
theorem stringPass_host (hk : 0 < k) : StringPassagesHost M k r (stringPass M k r) := by
  have ih := stringPassAux_laws M k r hfin hk [] false
  have hJ := transferPass_onRange M k r hfin
  have hJa := transferPass_actions M k r hfin
  have hJt := transferPass_letters M k r hfin
  have h1 := legPass_onRange M k r true
  have hE := gluingSource_commutes (S₀ := []) h1 hJ ih.onRange (fun η a e => (legPass_actions M k r true η a e).2)
    (fun η a e => (hJa η a e).1) (fun η a e => (hJa η a e).2) ih.left (legPass_last M k r true) hJt.1 hJt.2
    ih.first
  have hD : ThetaData (lamR pair ^ 2) (gluingCons M k r true false [])
      (returning (shoreKindCharts M) (listR k) pR (true :: false :: []))
      (gluingSourceGram M k r [] true false []) (gluingSourceProj M k r [] true false []) :=
    gluing_thetaData M k r [] true false [] hk
  have hc : thetaPass (lamR pair ^ 2) (gluingCons M k r true false []) (hostSrcPass M k r) *
      ((1 : Matrix S S ℂ) ⊗ₖ gluingCons M k r true false []) =
      (gluingCons M k r true false [] ⊗ₖ (1 : Matrix S S ℂ)) * hostSrcPass M k r := hD.commutes hE
  have hΦ := hostPhi_commutes M k r hfin
  unfold CommutesPass at hΦ
  have hκ : lamR pair ^ 2 ≠ 0 := pow_ne_zero 2 lamR_ne_zero
  have hH : hostStrChart M k r = (lamR pair ^ 2)⁻¹ • (gluingCons M k r true false [] * hostPhi M k r) := by
    rw [gluing_hostPhi, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  unfold StringPassagesHost
  have hs : stringPass M k r [true, false] =
      thetaPass (lamR pair ^ 2) (gluingCons M k r true false []) (hostSrcPass M k r) := by
    simp only [stringPass, stringPassAux]
  rw [hs]
  rw [hH, kronecker_smul, smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, ← oneKron_mul_oneKron,
    ← Matrix.mul_assoc, hc, Matrix.mul_assoc, hΦ, ← Matrix.mul_assoc, kronOne_mul_kronOne]

end Corner

end SymPlGH.Paper.Section15Steps

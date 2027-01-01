module

public import SymPlGH.Paper.Section15StepsCapsUncutRowsPieces

/-!
# Section 15.11, Lemma 15.52 ((10h)) for the fine classes of rows: the middle map

On the strings at one number of the coarse classes of columns, the uncut cap of the leg read through the gluing maps
at the two junctions beside the cap is a map `Γ_b : 𝒥 ⊗ (b !b)^p ⊗ 𝒥 → 𝒥`. It factors through the middle contraction
`χ` of (8a): the diagonal of the middle string, `d ↦ ∑_{x ∈ d} W(x, x)`, is read by the adjoint of
`d ↦ P_d Ω` (the action of the fine class on the first letter of the cup `Ω` of `b (!b)`), and put back on the cut cup of
`Vᵛ ⊗ V` by the action of the fine classes on its first letter. Each piece commutes with the passages once the cup `Ω`
is transparent.

* `Corner.diagStar`, `Corner.diagStar_commutes`, `Corner.diagStar_eq`: `d ↦ P_d Ω`;
* `Corner.cupMid`, `Corner.cupMid_commutes`: the diagonal of `(b !b)^p` carried to the cut cup of `Vᵛ ⊗ V`;
* `Corner.uncutMiddle`, `Corner.uncutMiddle_commutes`: the map `Γ_b`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Strip

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)

namespace Corner

local notation "JJ" => Fin q × Fin q
local notation "Sd" => pair.rightSupport

/-- The indicators of the fine classes of rows, as the columns of a matrix. -/
def rowInd : Matrix (Fin q) Sd ℂ := Matrix.of fun x φ => if (S.charts.right.row x).2 = φ then 1 else 0

/-- **The fine classes on the cup**: `d ↦ P_d Ω`, `Ω` the cup of `b (!b)`, cut by the place. -/
def diagStar (b : Bool) : Matrix (strType q [b, !b]) Sd ℂ :=
  refBlock M [b, !b] * firstStrAct (S := S) b [!b] * ((1 : Matrix Sd Sd ℂ) ⊗ₖ refBlock M [b, !b]) *
    vecInsR (cupStr (q := q) b)

/-- **The action of the fine classes on the first letter of `Vᵛ`**, cut by the place. -/
abbrev actF : Matrix (strType q [false]) (Sd × strType q [false]) ℂ :=
  refBlock M [false] * firstStrAct (S := S) false [] * ((1 : Matrix Sd Sd ℂ) ⊗ₖ refBlock M [false])

/-- **The diagonal of `(b !b)^p` put on the cut cup of `Vᵛ ⊗ V`**: `W ↦ ∑_d ⟨P_d Ω, W⟩ (P_d ⊗ 1) Ω_{Vᵛ V}`. -/
def cupMid (b : Bool) : Matrix (strType q [false] × strType q [true]) (strType q [b, !b]) ℂ :=
  (actF M ⊗ₖ (1 : Matrix (strType q [true]) (strType q [true]) ℂ)) *
    (Carrier.assocMat Sd (strType q [false]) (strType q [true]) *
      (vecInsR (legCup (S := S)) * (diagStar M b)ᴴ))

/-- The regrouping `(𝒥 (Vᵛ V)) 𝒥 → (𝒥 Vᵛ)(V 𝒥)`. -/
def regroupJ : Matrix ((JJ × strType q [false]) × (strType q [true] × JJ))
    ((JJ × (strType q [false] × strType q [true])) × JJ) ℂ :=
  (Carrier.assocMat (JJ × strType q [false]) (strType q [true]) JJ)ᴴ *
    (Carrier.assocMat JJ (strType q [false]) (strType q [true]) ⊗ₖ (1 : Matrix JJ JJ ℂ))

/-- **The middle map `Γ_b`** of the uncut cap: `χ ∘ (1 ⊗ cupMid ⊗ 1)`. -/
def uncutMiddle (b : Bool) : Matrix JJ ((JJ × strType q [b, !b]) × JJ) ℂ :=
  middleCut M * (regroupJ * (((1 : Matrix JJ JJ ℂ) ⊗ₖ cupMid M b) ⊗ₖ (1 : Matrix JJ JJ ℂ)))

variable (hfin : FinitePowerRays (transportedProjection (transferAmbPass M 1) (transferRangeProj M 1 0)))

include hfin in
theorem diagStar_commutes (b : Bool) (hcup : Transparent (stripPass M [b, !b]) (cupStr (q := q) b)) :
    CommutesPass (fineSelf M) (stripPass M [b, !b]) (diagStar M b) :=
  (commutesPass_vecInsR hcup).passComp (firstStrAct_commutes M hfin b [!b])

include hfin in
theorem cupMid_commutes (b : Bool) (hcup : Transparent (stripPass M [b, !b]) (cupStr (q := q) b)) :
    CommutesPass (stripPass M [b, !b]) (successiveCarrierPassage (stripPass M [false]) (stripPass M [true]))
      (cupMid M b) := by
  have h1 : CommutesPass (stripPass M [b, !b]) (fineSelf M) (diagStar M b)ᴴ :=
    commutesPass_adjoint_of_herm (fineSelf_herm M) (stripPass_onRange M hfin [b, !b]).block_herm
      (diagStar_commutes M hfin b hcup)
  have h2 : CommutesPass (fineSelf M) (successiveCarrierPassage (fineSelf M)
      (successiveCarrierPassage (stripPass M [false]) (stripPass M [true]))) (vecInsR (legCup (S := S))) :=
    commutesPass_vecInsR (legCup_transparent M)
  have h3 := commutesPass_assoc (fineSelf M) (stripPass M [false]) (stripPass M [true])
  have h4 := (firstStrAct_commutes M hfin false []).passKron (CommutesPass.passOne (cX := stripPass M [true]))
  exact ((h1.passComp h2).passComp h3).passComp h4

include hfin in
theorem uncutMiddle_commutes (b : Bool) (hcup : Transparent (stripPass M [b, !b]) (cupStr (q := q) b)) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage (transferStripPass M) (stripPass M [b, !b]))
      (transferStripPass M)) (transferStripPass M) (uncutMiddle M b) := by
  have hM := ((CommutesPass.passOne (cX := transferStripPass M)).passKron (cupMid_commutes M hfin b hcup)).passKron
    (CommutesPass.passOne (cX := transferStripPass M))
  have h1 := (commutesPass_assoc (transferStripPass M) (stripPass M [false]) (stripPass M [true])).passKron
    (CommutesPass.passOne (cX := transferStripPass M))
  have h2 := (commutesPass_assoc (successiveCarrierPassage (transferStripPass M) (stripPass M [false]))
    (stripPass M [true]) (transferStripPass M)).adjoint_of_unitary assocMat_unitary.1 assocMat_unitary.2
  have h := ((hM.passComp h1).passComp h2).passComp (middleCut_commutes M hfin)
  unfold uncutMiddle regroupJ
  simpa only [Matrix.mul_assoc] using h

/-! ### The diagonal is carried across -/

omit [Nonempty pair.rightSupport] in
theorem rowInd_col (φ : Sd) : (fun x => rowInd (S := S) x φ) = rowIndicator (charts := S.charts) φ := rfl

theorem blockA_rowInd : blockA M * rowInd (S := S) = rowInd (S := S) := by
  ext x φ
  have e := congrFun (rowIndicator_transparent M (refC M) (refC M) φ) x
  rw [if_pos rfl] at e
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, rowInd] using e

theorem firstStrAct_vecInsR (b : Bool) :
    firstStrAct (S := S) b [!b] * vecInsR (cupStr (q := q) b) = copyStr (q := q) b * rowInd (S := S) := by
  ext t φ
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single φ, Finset.sum_eq_single t, Matrix.mul_apply,
    Finset.sum_eq_single t.1]
  · simp only [firstStrAct, firstRowInd, vecInsR, copyStr, rowInd, cupStr, Matrix.of_apply, Matrix.diagonal_apply,
      if_true, one_mul, legPairEquiv_apply]
    by_cases h1 : t.1 = t.2.1
    · simp [h1]
    · simp [h1, Prod.ext_iff, Ne.symm h1]
  · intro x _ hx
    simp only [copyStr, Matrix.of_apply, legPairEquiv_apply, Prod.mk.injEq]
    rw [if_neg (fun e => hx e.1.symm), zero_mul]
  · simp
  · intro t' _ ht
    simp only [firstStrAct, firstRowInd, Matrix.of_apply, Matrix.diagonal_apply]
    rw [if_neg (Ne.symm ht), zero_mul]
  · simp
  · intro φ' _ hφ
    exact Finset.sum_eq_zero fun t' _ => by simp [vecInsR, hφ]
  · simp

theorem diagStar_eq (b : Bool) : diagStar M b = copyStr (q := q) b * rowInd (S := S) := by
  have hv : ((1 : Matrix Sd Sd ℂ) ⊗ₖ refBlock M [b, !b]) * vecInsR (cupStr (q := q) b) =
      vecInsR (cupStr (q := q) b) := by
    ext ⟨φ, t⟩ φ'
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single φ']
    · have e := congrFun (refBlock_cupStr M b) t
      simp only [Matrix.mulVec, dotProduct] at e
      simp only [kroneckerMap_apply, Matrix.one_apply, vecInsR, Matrix.of_apply, if_true, mul_one, one_mul]
      by_cases h : φ = φ'
      · simp only [h, if_true, one_mul]; exact e
      · simp [h]
    · intro x _ hx
      exact Finset.sum_eq_zero fun _ _ => by simp [vecInsR, hx]
    · simp
  rw [diagStar, Matrix.mul_assoc, hv, Matrix.mul_assoc, firstStrAct_vecInsR, ← Matrix.mul_assoc, refBlock_copyStr,
    Matrix.mul_assoc, blockA_rowInd]

/-- **The diagonal read by the fine classes**: `⟨P_d Ω, W⟩ = ∑_{x ∈ d} W(x, x)`. -/
theorem diagStar_adj_mulVec (b : Bool) (W : strType q [b, !b] → ℂ) (φ : Sd) :
    ((diagStar M b)ᴴ *ᵥ W) φ = ∑ x, rowInd (S := S) x φ * W ((legPairEquiv b).symm (x, x)) := by
  rw [diagStar_eq, conjTranspose_mul, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  · simp only [rowInd, Matrix.of_apply]; split_ifs <;> simp
  · simp only [copyStr, Matrix.of_apply, apply_ite star, star_one, star_zero]
    rw [sum_legPairEquiv, Finset.sum_eq_single (x, x)]
    · simp
    · intro p _ hp; rw [Equiv.apply_symm_apply, if_neg hp, zero_mul]
    · simp

/-- The block `B_{Vᵛ}` in the coordinates of the letter: the corner projection `Z₀ = U U^*`, transposed. -/
theorem refBlock_false_apply (h h' : strType q [false]) :
    refBlock M [false] h h' = cornerZ S.charts h'.1 h.1 := by
  rw [refBlock_leg, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, legStrip_apply, legU, Bool.cond_false, Matrix.map_apply, cornerZ,
    Matrix.mul_apply, star_star]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [strRightUnit, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, star_star]
  ring

/-- **The fine classes commute with the corner on `Vᵛ`.** -/
theorem refBlock_false_rowInd (h x : strType q [false]) (φ : Sd) :
    refBlock M [false] h x * rowInd (S := S) x.1 φ = rowInd (S := S) h.1 φ * refBlock M [false] h x := by
  have hc := S.charts.right.classDiagonal_mul_source S.charts.rightForm M.hadamard φ
  have e := congrFun (congrFun hc x.1) h.1
  rw [MaskedHadamardClassNumbering.classDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal] at e
  rw [refBlock_false_apply]
  simp only [rowInd, Matrix.of_apply]
  change cornerZ S.charts x.1 h.1 * _ = _ * cornerZ S.charts x.1 h.1
  rw [mul_comm, e, mul_comm]

include M in
theorem legCup_diag (h : strType q [false]) (m : strType q [true]) (hm : m.1 = h.1) :
    legCup (S := S) (h, m) = lamR pair := by
  rw [legCup_apply, ← cornerZ_diag M h.1]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [legStrip_apply, legStrip_apply, hm]
  simp only [legU, Bool.cond_false, Bool.cond_true, Matrix.map_apply]
  rw [mul_comm]

theorem actF_apply (h h' : strType q [false]) (φ : Sd) :
    actF M h (φ, h') = ∑ x : strType q [false], refBlock M [false] h x * rowInd (S := S) x.1 φ *
      refBlock M [false] x h' := by
  rw [actF, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single φ, Finset.sum_eq_single x]
  · simp only [firstStrAct, firstRowInd, Matrix.of_apply, Matrix.diagonal_apply, if_true, kroneckerMap_apply,
      Matrix.one_apply, one_mul, rowInd]
    ring
  · intro y _ hy
    simp only [firstStrAct, firstRowInd, Matrix.of_apply, Matrix.diagonal_apply]
    rw [if_neg (Ne.symm hy), zero_mul]
  · simp
  · intro φ' _ hφ
    exact Finset.sum_eq_zero fun y _ => by simp [kroneckerMap_apply, Matrix.one_apply, hφ]
  · simp

theorem refBlock_actF (h : strType q [false]) (p : Sd × strType q [false]) :
    ∑ h₀ : strType q [false], refBlock M [false] h h₀ * actF M h₀ p = actF M h p := by
  have e : (refBlock M [false] * actF M : Matrix (strType q [false]) (Sd × strType q [false]) ℂ) = actF M := by
    simp only [actF, ← Matrix.mul_assoc, refBlock_idem]
  have := congrFun (congrFun e h) p
  rwa [Matrix.mul_apply] at this

theorem cupMid_mulVec (b : Bool) (W : strType q [b, !b] → ℂ) (h : strType q [false]) (m : strType q [true]) :
    (cupMid M b *ᵥ W) (h, m) =
      ∑ φ, ((diagStar M b)ᴴ *ᵥ W) φ * ∑ h', actF M h (φ, h') * legCup (S := S) (h', m) := by
  rw [cupMid, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, vecInsR_mulVec]
  set tv := Evaluation.Frames.tensorVec ((diagStar M b)ᴴ *ᵥ W) (legCup (S := S)) with htv
  have e1 : ((actF M ⊗ₖ (1 : Matrix (strType q [true]) (strType q [true]) ℂ)) *ᵥ
      (Carrier.assocMat Sd (strType q [false]) (strType q [true]) *ᵥ tv)) (h, m) =
      ∑ p : Sd × strType q [false], actF M h p *
        (Carrier.assocMat Sd (strType q [false]) (strType q [true]) *ᵥ tv) (p, m) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single m]
    · simp [kroneckerMap_apply, Matrix.one_apply]
    · intro m' _ hm; simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hm]
    · simp
  rw [e1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [assocMat_mulVec_apply, htv]
  simp only [Evaluation.Frames.tensorVec]
  ring

include M in
/-- The sum of the normalized indicator of a fine class of rows is one: `λ |d| = 1`. -/
theorem lamR_mul_card (c : Fin q) : lamR pair * ∑ x, rowInd (S := S) x (S.charts.right.row c).2 = 1 := by
  have e := congrFun (blockA_ones M) c
  simp only [Matrix.mulVec, dotProduct, mul_one, ALBlockRef_eq M] at e
  rw [← e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [rowInd, Matrix.of_apply, eq_comm]

/-- **The diagonal is carried across the cut cup**: the diagonal of `(B_{Vᵛ} ⊗ B_V) cupMid W` at `x` is `W(x, x)`, for
`W` returning to the place. -/
theorem cupMid_diag (b : Bool) {W : strType q [b, !b] → ℂ} (hW : refBlock M [b, !b] *ᵥ W = W)
    (cf : strType q [false]) (ct : strType q [true]) (hc : ct.1 = cf.1) :
    ((refBlock M [false] ⊗ₖ refBlock M [true]) *ᵥ (cupMid M b *ᵥ W)) (cf, ct) =
      W ((legPairEquiv b).symm (cf.1, cf.1)) := by
  have kv : ∀ (u : strType q [false] × strType q [true] → ℂ) (h : strType q [false]) (m : strType q [true]),
      ((refBlock M [false] ⊗ₖ refBlock M [true]) *ᵥ u) (h, m) =
        ∑ h₀, ∑ m₀, refBlock M [false] h h₀ * refBlock M [true] m m₀ * u (h₀, m₀) := by
    intro u h m
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply]
  set g := (diagStar M b)ᴴ *ᵥ W with hg
  have s1 : ((refBlock M [false] ⊗ₖ refBlock M [true]) *ᵥ (cupMid M b *ᵥ W)) (cf, ct) =
      ∑ φ, g φ * ∑ h', actF M cf (φ, h') * legCup (S := S) (h', ct) := by
    rw [kv]
    simp only [cupMid_mulVec]
    calc ∑ h₀ : strType q [false], ∑ m₀ : strType q [true],
          refBlock M [false] cf h₀ * refBlock M [true] ct m₀ *
            ∑ φ, g φ * ∑ h', actF M h₀ (φ, h') * legCup (S := S) (h', m₀)
        = ∑ h₀ : strType q [false], ∑ m₀ : strType q [true], ∑ φ, ∑ h' : strType q [false],
            g φ * ((refBlock M [false] cf h₀ * actF M h₀ (φ, h')) *
              (legCup (S := S) (h', m₀) * refBlock M [true] ct m₀)) := by
          refine Finset.sum_congr rfl fun h₀ _ => Finset.sum_congr rfl fun m₀ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun φ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h' _ => ?_
          ring
      _ = ∑ φ, ∑ h' : strType q [false], ∑ h₀ : strType q [false], ∑ m₀ : strType q [true],
            g φ * ((refBlock M [false] cf h₀ * actF M h₀ (φ, h')) *
              (legCup (S := S) (h', m₀) * refBlock M [true] ct m₀)) := by
          calc _ = ∑ h₀ : strType q [false], ∑ φ, ∑ h' : strType q [false], ∑ m₀ : strType q [true],
                g φ * ((refBlock M [false] cf h₀ * actF M h₀ (φ, h')) *
                  (legCup (S := S) (h', m₀) * refBlock M [true] ct m₀)) :=
                Finset.sum_congr rfl fun h₀ _ => by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun φ _ => Finset.sum_comm
            _ = ∑ φ, ∑ h₀ : strType q [false], ∑ h' : strType q [false], ∑ m₀ : strType q [true],
                g φ * ((refBlock M [false] cf h₀ * actF M h₀ (φ, h')) *
                  (legCup (S := S) (h', m₀) * refBlock M [true] ct m₀)) := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun φ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun φ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h' _ => ?_
          rw [← refBlock_actF M cf (φ, h')]
          rw [← legCup_sumM M h' ct, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h₀ _ => ?_
          rw [Finset.mul_sum]
  have s2 : ∀ φ, ∑ h', actF M cf (φ, h') * legCup (S := S) (h', ct) = rowInd (S := S) cf.1 φ * lamR pair := by
    intro φ
    simp only [actF_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have e : ∀ x : strType q [false], ∑ h' : strType q [false],
        refBlock M [false] cf x * rowInd (S := S) x.1 φ * refBlock M [false] x h' * legCup (S := S) (h', ct) =
        refBlock M [false] cf x * rowInd (S := S) x.1 φ * legCup (S := S) (x, ct) := by
      intro x
      rw [← legCup_sumH M ct x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h' _ => ?_
      ring
    simp only [e]
    have e2 : ∀ x : strType q [false], refBlock M [false] cf x * rowInd (S := S) x.1 φ * legCup (S := S) (x, ct) =
        rowInd (S := S) cf.1 φ * (legCup (S := S) (x, ct) * refBlock M [false] cf x) := by
      intro x
      rw [refBlock_false_rowInd M cf x φ]
      ring
    simp only [e2, ← Finset.mul_sum]
    rw [legCup_sumH M ct cf, legCup_diag M cf ct hc]
  rw [s1]
  simp only [s2]
  have s4 : ∑ φ, g φ * (rowInd (S := S) cf.1 φ * lamR pair) = g (S.charts.right.row cf.1).2 * lamR pair := by
    rw [Finset.sum_eq_single (S.charts.right.row cf.1).2]
    · simp [rowInd]
    · intro φ _ hφ
      simp [rowInd, Ne.symm hφ]
    · simp
  rw [s4, hg, diagStar_adj_mulVec]
  have s5 : ∀ x, rowInd (S := S) x (S.charts.right.row cf.1).2 * W ((legPairEquiv b).symm (x, x)) =
      rowInd (S := S) x (S.charts.right.row cf.1).2 * W ((legPairEquiv b).symm (cf.1, cf.1)) := by
    intro x
    by_cases hx : (S.charts.right.row x).2 = (S.charts.right.row cf.1).2
    · rw [diag_const_of_refBlock M b hW hx]
    · simp [rowInd, hx]
  simp only [s5, ← Finset.sum_mul]
  have := lamR_mul_card M cf.1
  calc (∑ x, rowInd (S := S) x (S.charts.right.row cf.1).2) * W ((legPairEquiv b).symm (cf.1, cf.1)) * lamR pair
      = (lamR pair * ∑ x, rowInd (S := S) x (S.charts.right.row cf.1).2) * W ((legPairEquiv b).symm (cf.1, cf.1)) := by
        ring
    _ = _ := by rw [this, one_mul]

/-! ### The middle map read on the coordinates -/

/-- The letter `c` as a string of one letter. -/
def oneLetter (b : Bool) (c : Fin q) : strType q [b] := (c, ())

omit [Nonempty pair.rightSupport] in
theorem oneLetter_fst (b : Bool) (c : Fin q) : (oneLetter (q := q) b c).1 = c := rfl

/-- The diagonal letter of the cut cup of `Vᵛ ⊗ V`. -/
def rdF : Matrix (Fin q) (strType q [false] × strType q [true]) ℂ :=
  funMat (fun c : Fin q => (oneLetter (q := q) false c, oneLetter (q := q) true c))

/-- The diagonal letter of `b (!b)`. -/
def rdW (b : Bool) : Matrix (Fin q) (strType q [b, !b]) ℂ := funMat (fun c : Fin q => (legPairEquiv b).symm (c, c))

/-- The contraction of the inner letters of two copies of `𝒥` against one letter. -/
def mcD : Matrix JJ ((JJ × Fin q) × JJ) ℂ :=
  ∑ c : Fin q, funMat (fun l : JJ => (((l.1, c), c), (c, l.2)))

/-- **The middle map on the coordinates**: `Γ⁰ (j ⊗ W ⊗ k) = ∑_c [j₂ = c] W(c, c) [k₁ = c] (j₁, k₂)`. -/
def gam0 (b : Bool) : Matrix JJ ((JJ × strType q [b, !b]) × JJ) ℂ :=
  mcD (q := q) * (((1 : Matrix JJ JJ ℂ) ⊗ₖ rdW (q := q) b) ⊗ₖ (1 : Matrix JJ JJ ℂ))

omit [Nonempty pair.rightSupport] in
theorem copyStr_adj_eq (b : Bool) : (copyStr (q := q) b)ᴴ = rdW (q := q) b := by
  ext x t
  simp only [Matrix.conjTranspose_apply, copyStr, rdW, funMat, Matrix.of_apply, apply_ite star, star_one, star_zero]
  by_cases h : legPairEquiv b t = (x, x)
  · rw [if_pos h, if_pos (by rw [← h, Equiv.symm_apply_apply])]
  · rw [if_neg h, if_neg (fun e => h (by rw [e, Equiv.apply_symm_apply]))]

/-- The regrouping `(𝒥 Vᵛ)(V 𝒥) → (𝒥 (Vᵛ V)) 𝒥` as an equivalence. -/
def regroupJEquiv : ((JJ × strType q [false]) × (strType q [true] × JJ)) ≃
    ((JJ × (strType q [false] × strType q [true])) × JJ) where
  toFun a := ((a.1.1, (a.1.2, a.2.1)), a.2.2)
  invFun a := ((a.1.1, a.1.2.1), (a.1.2.2, a.2))
  left_inv _ := rfl
  right_inv _ := rfl

omit [Nonempty pair.rightSupport] in
theorem regroupJ_eq : regroupJ (q := q) = funMat (regroupJEquiv (q := q)) := by
  rw [regroupJ, assocMat_conj_eq_funMat, assocMat_eq_funMat, one_eq_funMat, funMat_kron, funMat_mul]
  rfl

omit [Nonempty pair.rightSupport] in
theorem regroupJ_kron {W : Type} [Fintype W] [DecidableEq W] (A : Matrix JJ JJ ℂ) (X : Matrix (strType q [false])
    (strType q [false]) ℂ) (Y : Matrix (strType q [true]) (strType q [true]) ℂ) (Cm : Matrix JJ JJ ℂ) :
    ((A ⊗ₖ X) ⊗ₖ (Y ⊗ₖ Cm)) * regroupJ (q := q) = regroupJ (q := q) * ((A ⊗ₖ (X ⊗ₖ Y)) ⊗ₖ Cm) := by
  rw [regroupJ_eq]
  ext a w
  rw [mul_funMat_equiv, funMat_mul_apply]
  obtain ⟨⟨j, h⟩, ⟨m, k⟩⟩ := a
  obtain ⟨⟨j', ⟨h', m'⟩⟩, k'⟩ := w
  simp only [regroupJEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, kroneckerMap_apply]
  ring

omit [Nonempty pair.rightSupport] in
theorem middleContract_regroupJ :
    middleContract (q := q) * regroupJ (q := q) =
      mcD (q := q) * (((1 : Matrix JJ JJ ℂ) ⊗ₖ rdF (q := q)) ⊗ₖ (1 : Matrix JJ JJ ℂ)) := by
  rw [regroupJ_eq, middleContract, mcD, Matrix.sum_mul, Matrix.sum_mul, rdF, one_eq_funMat, funMat_kron,
    funMat_kron]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [funMat_mul, funMat_mul]
  rfl

theorem rdF_cupMid (b : Bool) :
    rdF (q := q) * ((refBlock M [false] ⊗ₖ refBlock M [true]) * (cupMid M b * refBlock M [b, !b])) =
      rdW (q := q) b * refBlock M [b, !b] := by
  ext c t
  have hW : refBlock M [b, !b] *ᵥ (fun t' => refBlock M [b, !b] t' t) = fun t' => refBlock M [b, !b] t' t := by
    funext t'
    have e := congrFun (congrFun (refBlock_idem M [b, !b]) t') t
    rwa [Matrix.mul_apply] at e
  have hd := cupMid_diag M b hW (oneLetter (q := q) false c) (oneLetter (q := q) true c) rfl
  simp only [rdF, rdW, funMat_mul_apply]
  rw [oneLetter_fst] at hd
  rw [← hd]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- **The middle map is the coordinate middle map on the strings returning to the place**:
`Γ_b ((B_{AA} ⊗ B) ⊗ B_{AA}) = B_{AA} Γ⁰ ((B_{AA} ⊗ B) ⊗ B_{AA})`. -/
theorem uncutMiddle_blocks (b : Bool) :
    uncutMiddle M b * ((blockAA M ⊗ₖ refBlock M [b, !b]) ⊗ₖ blockAA M) =
      blockAA M * (gam0 (q := q) b * ((blockAA M ⊗ₖ refBlock M [b, !b]) ⊗ₖ blockAA M)) := by
  set K := (blockAA M ⊗ₖ refBlock M [b, !b]) ⊗ₖ blockAA M with hK
  set Kc := (blockAA M ⊗ₖ refBlock M [false]) ⊗ₖ (refBlock M [true] ⊗ₖ blockAA M) with hKc
  have hk : (((1 : Matrix JJ JJ ℂ) ⊗ₖ cupMid M b) ⊗ₖ (1 : Matrix JJ JJ ℂ)) * K =
      ((blockAA M ⊗ₖ (cupMid M b * refBlock M [b, !b])) ⊗ₖ blockAA M) := by
    simp only [hK, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hB : blockAA M * blockAA M = blockAA M := blockAA_idem M
  calc uncutMiddle M b * K
      = blockAA M * (middleContract (q := q) * (Kc * (regroupJ (q := q) *
          ((((1 : Matrix JJ JJ ℂ) ⊗ₖ cupMid M b) ⊗ₖ (1 : Matrix JJ JJ ℂ)) * K)))) := by
        simp only [uncutMiddle, middleCut, hKc, Matrix.mul_assoc]
    _ = blockAA M * (middleContract (q := q) * (regroupJ (q := q) *
          (((blockAA M ⊗ₖ (refBlock M [false] ⊗ₖ refBlock M [true])) ⊗ₖ blockAA M) *
            ((blockAA M ⊗ₖ (cupMid M b * refBlock M [b, !b])) ⊗ₖ blockAA M)))) := by
        rw [hk, ← Matrix.mul_assoc Kc, hKc, regroupJ_kron (W := Unit), Matrix.mul_assoc]
    _ = blockAA M * (middleContract (q := q) * regroupJ (q := q) *
          ((blockAA M ⊗ₖ ((refBlock M [false] ⊗ₖ refBlock M [true]) * (cupMid M b * refBlock M [b, !b]))) ⊗ₖ
            blockAA M)) := by
        simp only [← Matrix.mul_kronecker_mul, hB, Matrix.mul_assoc]
    _ = blockAA M * (mcD (q := q) * ((blockAA M ⊗ₖ (rdW (q := q) b * refBlock M [b, !b])) ⊗ₖ blockAA M)) := by
        rw [middleContract_regroupJ, Matrix.mul_assoc, ← rdF_cupMid M b]
        simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    _ = _ := by
        rw [gam0, hK, Matrix.mul_assoc (mcD (q := q))]
        simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul]

end Corner

end Strip

end SymPlGH.Paper.Section15Steps

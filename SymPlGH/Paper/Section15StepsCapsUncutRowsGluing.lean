module

public import SymPlGH.Paper.Section15StepsCapsUncutRowsMiddle

/-!
# Section 15.11, Lemma 15.52 ((10h)) for the fine classes of rows: the uncut cap read through the gluing maps

For nonempty strings `S = L₀ c₀` and `S' = s₁ L₁` the uncut cap of the leg on the two middle letters of `S (b, !b) S'`,
read through the gluing maps `Θ_{S, b !b S'}` and `Θ_{b !b, S'}` at the two junctions beside the cap, is the gluing map
`Θ_{S,S'}` after the middle map `Γ_b` of `𝒥 ⊗ (b !b)^p ⊗ 𝒥` (the composition of `𝒥` with the diagonal of the middle
string in between).

* `Corner.capIns`, `Corner.capStr_eq_sum`: the uncut cap on the coordinates;
* `Corner.regroupFive`, `Corner.regroupFive_commutes`: the regrouping of the source;
* `Corner.capStr_thetaContract`: the identity on the coordinates;
* `Corner.capStr_gluing`: **`cap Θ_{S, b !b S'} (1 ⊗ Θ_{b !b, S'}) = Θ_{S,S'} ((1 ⊗ Γ_b) ⊗ 1) R P`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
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

section Regroup

variable {X W Y J : Type} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]
  [Fintype J] [DecidableEq J]

/-- The regrouping `(X J)((W J) Y) → (X ((J W) J)) Y` as an equivalence, read backwards. -/
def regroupFiveEquiv : (X × ((J × W) × J)) × Y ≃ (X × J) × ((W × J) × Y) where
  toFun a := ((a.1.1, a.1.2.1.1), ((a.1.2.1.2, a.1.2.2), a.2))
  invFun a := ((a.1.1, ((a.1.2, a.2.1.1), a.2.1.2)), a.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The regrouping of the source** of the two gluing maps beside the cap. -/
def regroupFive : Matrix ((X × ((J × W) × J)) × Y) ((X × J) × ((W × J) × Y)) ℂ :=
  funMat (regroupFiveEquiv (X := X) (W := W) (Y := Y) (J := J))

theorem regroupFive_kron (A : Matrix X X ℂ) (B : Matrix J J ℂ) (Cm : Matrix W W ℂ) (E : Matrix J J ℂ)
    (F : Matrix Y Y ℂ) :
    regroupFive * ((A ⊗ₖ B) ⊗ₖ ((Cm ⊗ₖ E) ⊗ₖ F)) = ((A ⊗ₖ ((B ⊗ₖ Cm) ⊗ₖ E)) ⊗ₖ F) * regroupFive := by
  rw [regroupFive]
  ext a w
  rw [mul_funMat_equiv, funMat_mul_apply]
  obtain ⟨⟨x, ⟨⟨j, v⟩, k⟩⟩, y⟩ := a
  obtain ⟨⟨x', j'⟩, ⟨⟨v', k'⟩, y'⟩⟩ := w
  simp only [regroupFiveEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, kroneckerMap_apply]
  ring

theorem regroupFive_eq :
    regroupFive (X := X) (W := W) (Y := Y) (J := J) =
      (((1 : Matrix X X ℂ) ⊗ₖ Carrier.assocMat J W J) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (((Carrier.assocMat X J (W × J))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * Carrier.assocMat (X × J) (W × J) Y) := by
  rw [regroupFive, assocMat_conj_eq_funMat, assocMat_eq_funMat, assocMat_eq_funMat, one_eq_funMat, one_eq_funMat,
    funMat_kron, funMat_kron, funMat_kron, funMat_mul, funMat_mul]
  rfl

theorem regroupFive_commutes {D : Type} [Fintype D] [DecidableEq D] (cX : Matrix (X × D) (D × X) ℂ)
    (cJ : Matrix (J × D) (D × J) ℂ) (cW : Matrix (W × D) (D × W) ℂ) (cY : Matrix (Y × D) (D × Y) ℂ) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage cX cJ)
        (successiveCarrierPassage (successiveCarrierPassage cW cJ) cY))
      (successiveCarrierPassage (successiveCarrierPassage cX
        (successiveCarrierPassage (successiveCarrierPassage cJ cW) cJ)) cY) regroupFive := by
  have h1 := commutesPass_assoc (successiveCarrierPassage cX cJ) (successiveCarrierPassage cW cJ) cY
  have h2 := ((commutesPass_assoc cX cJ (successiveCarrierPassage cW cJ)).adjoint_of_unitary assocMat_unitary.1
    assocMat_unitary.2).passKron (CommutesPass.passOne (cX := cY))
  have h3 := ((CommutesPass.passOne (cX := cX)).passKron (commutesPass_assoc cJ cW cJ)).passKron
    (CommutesPass.passOne (cX := cY))
  rw [regroupFive_eq]
  exact (h1.passComp h2).passComp h3

end Regroup

section Strip

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)

namespace Corner

local notation "JJ" => Fin q × Fin q

/-- **The insertion of the cup `e_c ⊗ ē_c` between `S` and `S'`.** -/
def capIns (S₁ S₂ : List Bool) (b : Bool) (c : Fin q) (z : strType q (S₁ ++ S₂)) :
    strType q (S₁ ++ ([b, !b] ++ S₂)) :=
  (strAppendEquiv S₁ ([b, !b] ++ S₂)).symm ((strAppendEquiv S₁ S₂ z).1,
    (strAppendEquiv [b, !b] S₂).symm ((legPairEquiv b).symm (c, c), (strAppendEquiv S₁ S₂ z).2))

include M in
theorem capStr_apply (S₁ S₂ : List Bool) (b : Bool) (z : strType q (S₁ ++ S₂))
    (x : strType q (S₁ ++ ([b, !b] ++ S₂))) :
    capStr (q := q) S₁ S₂ b z x =
      (if strAppendEquiv S₁ S₂ z = ((strAppendEquiv S₁ ([b, !b] ++ S₂) x).1,
          (strAppendEquiv [b, !b] S₂ (strAppendEquiv S₁ ([b, !b] ++ S₂) x).2).2) then 1 else 0) *
        (if (strAppendEquiv [b, !b] S₂ (strAppendEquiv S₁ ([b, !b] ++ S₂) x).2).1.1 =
          (strAppendEquiv [b, !b] S₂ (strAppendEquiv S₁ ([b, !b] ++ S₂) x).2).1.2.1 then 1 else 0) := by
  have e := congrFun (congrFun (uncutCap_eq M (sort := (Fin.elim0 : Fin 0 → Bool)) S₁ S₂ b)
    ((fun i => i.elim0 : CodeFamily.Tup (shoreFamily M) (Fin.elim0 : Fin 0 → Bool)), z))
    ((fun i => i.elim0 : CodeFamily.Tup (shoreFamily M) (Fin.elim0 : Fin 0 → Bool)), x)
  simp only [kroneckerMap_apply, Matrix.one_apply, if_true, one_mul] at e
  rw [← e]
  simp only [uncutCap, Matrix.of_apply, if_true, one_mul]

include M in
theorem capStr_eq_sum (S₁ S₂ : List Bool) (b : Bool) :
    capStr (q := q) S₁ S₂ b = ∑ c : Fin q, funMat (capIns (q := q) S₁ S₂ b c) := by
  ext z x
  rw [capStr_apply M, Matrix.sum_apply]
  obtain ⟨v, rfl⟩ : ∃ v, x = (strAppendEquiv S₁ ([b, !b] ++ S₂)).symm v :=
    ⟨strAppendEquiv S₁ ([b, !b] ++ S₂) x, by rw [Equiv.symm_apply_apply]⟩
  obtain ⟨v1, v2⟩ := v
  obtain ⟨w, rfl⟩ : ∃ w, v2 = (strAppendEquiv [b, !b] S₂).symm w :=
    ⟨strAppendEquiv [b, !b] S₂ v2, by rw [Equiv.symm_apply_apply]⟩
  obtain ⟨p, s'⟩ := w
  obtain ⟨pp, rfl⟩ : ∃ pp, p = (legPairEquiv b).symm pp := ⟨legPairEquiv b p, by rw [Equiv.symm_apply_apply]⟩
  obtain ⟨p1, p2⟩ := pp
  simp only [Equiv.apply_symm_apply, funMat, Matrix.of_apply, capIns]
  have hp : ∀ a : Fin q × Fin q, ((legPairEquiv b).symm a).1 = a.1 ∧ ((legPairEquiv b).symm a).2.1 = a.2 :=
    fun a => ⟨rfl, rfl⟩
  rw [(hp (p1, p2)).1, (hp (p1, p2)).2]
  simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases h1 : strAppendEquiv S₁ S₂ z = (v1, s')
  · rw [if_pos h1, one_mul]
    have hz1 : (strAppendEquiv S₁ S₂ z).1 = v1 := by rw [h1]
    have hz2 : (strAppendEquiv S₁ S₂ z).2 = s' := by rw [h1]
    simp only [hz1, hz2, true_and, and_true]
    by_cases h2 : p1 = p2
    · subst h2
      rw [if_pos rfl, Finset.sum_eq_single p1]
      · simp
      · intro c _ hc
        rw [if_neg]
        intro e
        exact hc e.1.symm
      · simp
    · rw [if_neg h2]
      symm
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [if_neg]
      intro e
      exact h2 (e.1.trans e.2.symm)
  · rw [if_neg h1, zero_mul]
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg]
    rintro ⟨e1, e2⟩
    exact h1 (Prod.ext e1.symm e2.2.symm)

/-- The contraction of the gluing map at the junction after the two letters `b !b`. -/
def thetaPair (b s₁ : Bool) (L₁ : List Bool) :
    Matrix (strType q (b :: (!b) :: s₁ :: L₁)) ((strType q [b, !b] × JJ) × strType q (s₁ :: L₁)) ℂ :=
  thetaContract (q := q) [b] (!b) s₁ L₁

theorem thetaPair_eq (b s₁ : Bool) (L₁ : List Bool) :
    thetaPair (q := q) b s₁ L₁ = funMat (Corner.glueEmb (q := q) [b] (!b) s₁ L₁) :=
  thetaContract_eq_funMat [b] (!b) s₁ L₁

/-- The uncut cap of the two letters `b !b` after `S = L₀ c₀`, before `S' = s₁ L₁`. -/
def capStrG (L₀ : List Bool) (c₀ b s₁ : Bool) (L₁ : List Bool) :
    Matrix (strType q ((L₀ ++ [c₀]) ++ (s₁ :: L₁))) (strType q ((L₀ ++ [c₀]) ++ (b :: (!b) :: s₁ :: L₁))) ℂ :=
  capStr (q := q) (L₀ ++ [c₀]) (s₁ :: L₁) b

include M in
theorem capStrG_eq_sum (L₀ : List Bool) (c₀ b s₁ : Bool) (L₁ : List Bool) :
    capStrG (q := q) L₀ c₀ b s₁ L₁ = ∑ c : Fin q, funMat (capIns (q := q) (L₀ ++ [c₀]) (s₁ :: L₁) b c) :=
  capStr_eq_sum M (L₀ ++ [c₀]) (s₁ :: L₁) b

include M in
/-- **The uncut cap read through the gluing maps, on the coordinates.** -/
theorem capStr_thetaContract (L₀ : List Bool) (c₀ b s₁ : Bool) (L₁ : List Bool) :
    capStrG (q := q) L₀ c₀ b s₁ L₁ * (thetaContract (q := q) L₀ c₀ b ((!b) :: s₁ :: L₁) *
      ((1 : Matrix (strType q (L₀ ++ [c₀]) × JJ) (strType q (L₀ ++ [c₀]) × JJ) ℂ) ⊗ₖ
        thetaPair (q := q) b s₁ L₁)) =
      thetaContract (q := q) L₀ c₀ s₁ L₁ * ((((1 : Matrix (strType q (L₀ ++ [c₀])) (strType q (L₀ ++ [c₀])) ℂ) ⊗ₖ
        gam0 (q := q) b) ⊗ₖ (1 : Matrix (strType q (s₁ :: L₁)) (strType q (s₁ :: L₁)) ℂ)) * regroupFive) := by
  have hg : gam0 (q := q) b = ∑ c : Fin q,
      funMat (fun l : JJ => (((l.1, c), (legPairEquiv b).symm (c, c)), (c, l.2))) := by
    rw [gam0, mcD, rdW, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [one_eq_funMat, funMat_kron, funMat_kron, funMat_mul]
    rfl
  have hL : capStrG (q := q) L₀ c₀ b s₁ L₁ * (thetaContract (q := q) L₀ c₀ b ((!b) :: s₁ :: L₁) *
      ((1 : Matrix (strType q (L₀ ++ [c₀]) × JJ) (strType q (L₀ ++ [c₀]) × JJ) ℂ) ⊗ₖ
        thetaPair (q := q) b s₁ L₁)) = ∑ c : Fin q, funMat ((Prod.map id (Corner.glueEmb (q := q) [b] (!b) s₁ L₁)) ∘
          (Corner.glueEmb (q := q) L₀ c₀ b ((!b) :: s₁ :: L₁)) ∘ (capIns (q := q) (L₀ ++ [c₀]) (s₁ :: L₁) b c)) := by
    rw [thetaPair_eq, capStrG_eq_sum M, thetaContract_eq_funMat, one_eq_funMat, funMat_kron, funMat_mul,
      Matrix.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [funMat_mul]
    rfl
  have hR : thetaContract (q := q) L₀ c₀ s₁ L₁ * ((((1 : Matrix (strType q (L₀ ++ [c₀])) (strType q (L₀ ++ [c₀])) ℂ) ⊗ₖ
      gam0 (q := q) b) ⊗ₖ (1 : Matrix (strType q (s₁ :: L₁)) (strType q (s₁ :: L₁)) ℂ)) * regroupFive) =
      ∑ c : Fin q, funMat ((regroupFiveEquiv (X := strType q (L₀ ++ [c₀])) (W := strType q [b, !b])
        (Y := strType q (s₁ :: L₁)) (J := JJ)) ∘
        (Prod.map (Prod.map id (fun l : JJ => (((l.1, c), (legPairEquiv b).symm (c, c)), (c, l.2)))) id) ∘
          (Corner.glueEmb (q := q) L₀ c₀ s₁ L₁)) := by
    rw [hg, thetaContract_eq_funMat, regroupFive, kronecker_sum_right, kronecker_sum_left_gen, Matrix.sum_mul,
      Matrix.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [one_eq_funMat, one_eq_funMat, funMat_kron, funMat_kron, funMat_mul, funMat_mul]
    rfl
  have h1 : ∀ v, strAppendEquiv (q := q) (L₀ ++ [c₀]) (b :: (!b) :: s₁ :: L₁)
      ((strAppendEquiv (q := q) (L₀ ++ [c₀]) ([b, !b] ++ s₁ :: L₁)).symm v) = v :=
    fun v => Equiv.apply_symm_apply _ v
  have h2 : ∀ v, strAppendEquiv (q := q) ([b] ++ [!b]) (s₁ :: L₁)
      ((strAppendEquiv (q := q) [b, !b] (s₁ :: L₁)).symm v) = v :=
    fun v => Equiv.apply_symm_apply _ v
  rw [hL, hR]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  funext z
  simp only [Function.comp_apply, Prod.map, capIns, regroupFiveEquiv, Equiv.coe_fn_mk, id_eq]
  simp only [Corner.glueEmb, h1, h2]
  rfl

/-- The gluing map at the junction after the two letters `b !b`. -/
def stripGluingPair (b s₁ : Bool) (L₁ : List Bool) :
    Matrix (strType q (b :: (!b) :: s₁ :: L₁)) ((strType q [b, !b] × JJ) × strType q (s₁ :: L₁)) ℂ :=
  stripGluing M [b] (!b) s₁ L₁

theorem stripGluingPair_eq (b s₁ : Bool) (L₁ : List Bool) :
    stripGluingPair M b s₁ L₁ = thetaPair (q := q) b s₁ L₁ *
      ((refBlock M [b, !b] ⊗ₖ blockAA M) ⊗ₖ refBlock M (s₁ :: L₁)) :=
  stripGluing_eq M [b] (!b) s₁ L₁

theorem refBlock_stripGluingPair (b s₁ : Bool) (L₁ : List Bool) :
    refBlock M (b :: (!b) :: s₁ :: L₁) * stripGluingPair M b s₁ L₁ = stripGluingPair M b s₁ L₁ :=
  refBlock_stripGluing M [b] (!b) s₁ L₁

/-- The uncut cap is natural for the coarse classes of columns: `B_{S S'} cap = cap B_{S b !b S'}`. -/
theorem refBlock_capStrG (L₀ : List Bool) (c₀ b s₁ : Bool) (L₁ : List Bool) :
    refBlock M ((L₀ ++ [c₀]) ++ (s₁ :: L₁)) * capStrG (q := q) L₀ c₀ b s₁ L₁ =
      capStrG (q := q) L₀ c₀ b s₁ L₁ * refBlock M ((L₀ ++ [c₀]) ++ (b :: (!b) :: s₁ :: L₁)) := by
  have h := capStr_hom M (L₀ ++ [c₀]) (s₁ :: L₁) b true (refC M) (refC M)
  rw [refBlock_eq, refBlock_eq]
  exact h

/-- **The uncut cap read through the gluing maps** (10h): `cap Θ_{S, b !b S'} (1 ⊗ Θ_{b !b, S'}) =
Θ_{S,S'} ((1 ⊗ Γ_b) ⊗ 1) R P`, `P` the cuts of the source. -/
theorem capStr_gluing (L₀ : List Bool) (c₀ b s₁ : Bool) (L₁ : List Bool) :
    capStrG (q := q) L₀ c₀ b s₁ L₁ * (stripGluing M L₀ c₀ b ((!b) :: s₁ :: L₁) *
      ((1 : Matrix (strType q (L₀ ++ [c₀]) × JJ) (strType q (L₀ ++ [c₀]) × JJ) ℂ) ⊗ₖ stripGluingPair M b s₁ L₁)) =
      stripGluing M L₀ c₀ s₁ L₁ * ((((1 : Matrix (strType q (L₀ ++ [c₀])) (strType q (L₀ ++ [c₀])) ℂ) ⊗ₖ
        uncutMiddle M b) ⊗ₖ (1 : Matrix (strType q (s₁ :: L₁)) (strType q (s₁ :: L₁)) ℂ)) * (regroupFive *
          ((refBlock M (L₀ ++ [c₀]) ⊗ₖ blockAA M) ⊗ₖ ((refBlock M [b, !b] ⊗ₖ blockAA M) ⊗ₖ
            refBlock M (s₁ :: L₁))))) := by
  set X := L₀ ++ [c₀] with hX
  set Y := s₁ :: L₁ with hY
  set BX := refBlock M X with hBX
  set BY := refBlock M Y with hBY
  set BW := refBlock M [b, !b] with hBW
  set BA := blockAA M with hBA
  set K := (BA ⊗ₖ BW) ⊗ₖ BA with hK
  set P2 := (BW ⊗ₖ BA) ⊗ₖ BY with hP2
  have e1 := stripGluing_eq M L₀ c₀ b ((!b) :: s₁ :: L₁)
  have e3 := stripGluing_eq M L₀ c₀ s₁ L₁
  have hc := capStr_thetaContract M L₀ c₀ b s₁ L₁
  -- the source of the two gluing maps
  have hG : stripGluing M L₀ c₀ b ((!b) :: s₁ :: L₁) *
      ((1 : Matrix (strType q X × JJ) (strType q X × JJ) ℂ) ⊗ₖ stripGluingPair M b s₁ L₁) =
      thetaContract (q := q) L₀ c₀ b ((!b) :: s₁ :: L₁) *
        (((1 : Matrix (strType q X × JJ) (strType q X × JJ) ℂ) ⊗ₖ thetaPair (q := q) b s₁ L₁) *
          ((BX ⊗ₖ BA) ⊗ₖ P2)) := by
    rw [e1, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, refBlock_stripGluingPair,
      stripGluingPair_eq, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  -- the regrouping carries the cuts
  have hR : regroupFive * ((BX ⊗ₖ BA) ⊗ₖ P2) = ((BX ⊗ₖ K) ⊗ₖ BY) * regroupFive := regroupFive_kron BX BA BW BA BY
  -- the left-hand side on the coordinates
  have hL1 : capStrG (q := q) L₀ c₀ b s₁ L₁ * (stripGluing M L₀ c₀ b ((!b) :: s₁ :: L₁) *
      ((1 : Matrix (strType q X × JJ) (strType q X × JJ) ℂ) ⊗ₖ stripGluingPair M b s₁ L₁)) =
      thetaContract (q := q) L₀ c₀ s₁ L₁ * (((BX ⊗ₖ (gam0 (q := q) b * K)) ⊗ₖ BY) * regroupFive) := by
    rw [hG, ← Matrix.mul_assoc (thetaContract _ _ _ _), ← Matrix.mul_assoc, hc, Matrix.mul_assoc,
      Matrix.mul_assoc, hR, ← Matrix.mul_assoc (_ ⊗ₖ _), ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.one_mul]
  -- the left-hand side returns to the place
  have hL2 : capStrG (q := q) L₀ c₀ b s₁ L₁ * (stripGluing M L₀ c₀ b ((!b) :: s₁ :: L₁) *
      ((1 : Matrix (strType q X × JJ) (strType q X × JJ) ℂ) ⊗ₖ stripGluingPair M b s₁ L₁)) =
      refBlock M (X ++ Y) * (capStrG (q := q) L₀ c₀ b s₁ L₁ * (stripGluing M L₀ c₀ b ((!b) :: s₁ :: L₁) *
        ((1 : Matrix (strType q X × JJ) (strType q X × JJ) ℂ) ⊗ₖ stripGluingPair M b s₁ L₁))) := by
    calc _ = capStrG (q := q) L₀ c₀ b s₁ L₁ * ((refBlock M ((L₀ ++ [c₀]) ++ (b :: (!b) :: s₁ :: L₁)) *
            stripGluing M L₀ c₀ b ((!b) :: s₁ :: L₁)) *
          ((1 : Matrix (strType q X × JJ) (strType q X × JJ) ℂ) ⊗ₖ stripGluingPair M b s₁ L₁)) := by
          rw [refBlock_stripGluing]
      _ = (capStrG (q := q) L₀ c₀ b s₁ L₁ * refBlock M ((L₀ ++ [c₀]) ++ (b :: (!b) :: s₁ :: L₁))) *
          (stripGluing M L₀ c₀ b ((!b) :: s₁ :: L₁) *
            ((1 : Matrix (strType q X × JJ) (strType q X × JJ) ℂ) ⊗ₖ stripGluingPair M b s₁ L₁)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [← refBlock_capStrG]; simp only [Matrix.mul_assoc]; rfl
  have ePG : (glueCarrier M L₀ c₀ s₁ L₁).pass true = successiveCarrierPassage (successiveCarrierPassage
      (((shoreKindCharts M).strCarrier X).pass true) ((M.AL.tensor M.AL).pass true))
      (((shoreKindCharts M).strCarrier Y).pass true) := rfl
  have hom : refBlock M (X ++ Y) * thetaContract (q := q) L₀ c₀ s₁ L₁ =
      thetaContract (q := q) L₀ c₀ s₁ L₁ * passageBlock ((glueCarrier M L₀ c₀ s₁ L₁).pass true) (refC M) (refC M) := by
    rw [refBlock_eq]; exact thetaContract_hom M L₀ c₀ s₁ L₁ true (refC M) (refC M)
  have b3 : ∀ (Wm : Matrix JJ ((JJ × strType q [b, !b]) × JJ) ℂ),
      passageBlock ((glueCarrier M L₀ c₀ s₁ L₁).pass true) (refC M) (refC M) * ((BX ⊗ₖ Wm) ⊗ₖ BY) =
      (BX ⊗ₖ (BA * Wm)) ⊗ₖ BY := fun Wm => by
    rw [ePG, hBX, hBY, refBlock_eq, refBlock_eq, block_three_absorb (((shoreKindCharts M).strCarrier X).magic true)
      (((shoreKindCharts M).strCarrier Y).magic true), ← refBlock_eq, ← refBlock_eq]
  have hL : capStrG (q := q) L₀ c₀ b s₁ L₁ * (stripGluing M L₀ c₀ b ((!b) :: s₁ :: L₁) *
      ((1 : Matrix (strType q X × JJ) (strType q X × JJ) ℂ) ⊗ₖ stripGluingPair M b s₁ L₁)) =
      thetaContract (q := q) L₀ c₀ s₁ L₁ * (((BX ⊗ₖ (uncutMiddle M b * K)) ⊗ₖ BY) * regroupFive) := by
    rw [hL2, hL1, ← Matrix.mul_assoc, hom, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ regroupFive, b3,
      uncutMiddle_blocks]
  -- the right-hand side
  have hRhs : stripGluing M L₀ c₀ s₁ L₁ * ((((1 : Matrix (strType q X) (strType q X) ℂ) ⊗ₖ uncutMiddle M b) ⊗ₖ
      (1 : Matrix (strType q Y) (strType q Y) ℂ)) * (regroupFive * ((BX ⊗ₖ BA) ⊗ₖ P2))) =
      thetaContract (q := q) L₀ c₀ s₁ L₁ * (((BX ⊗ₖ (uncutMiddle M b * K)) ⊗ₖ BY) * regroupFive) := by
    have hBM : BA * uncutMiddle M b = uncutMiddle M b := by
      rw [uncutMiddle, ← Matrix.mul_assoc, hBA, blockAA_middleCut]
    have hXX : BX * BX = BX := refBlock_idem M X
    have hYY : BY * BY = BY := refBlock_idem M Y
    have hk : ((BX ⊗ₖ BA) ⊗ₖ BY) * ((((1 : Matrix (strType q X) (strType q X) ℂ) ⊗ₖ uncutMiddle M b) ⊗ₖ
        (1 : Matrix (strType q Y) (strType q Y) ℂ)) * ((BX ⊗ₖ K) ⊗ₖ BY)) =
        (BX ⊗ₖ (uncutMiddle M b * K)) ⊗ₖ BY := by
      simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      rw [hXX, hYY, ← Matrix.mul_assoc BA, hBM]
    rw [hR, e3]
    calc _ = thetaContract (q := q) L₀ c₀ s₁ L₁ * ((((BX ⊗ₖ BA) ⊗ₖ BY) *
          ((((1 : Matrix (strType q X) (strType q X) ℂ) ⊗ₖ uncutMiddle M b) ⊗ₖ
            (1 : Matrix (strType q Y) (strType q Y) ℂ)) * ((BX ⊗ₖ K) ⊗ₖ BY))) * regroupFive) := by
          simp only [Matrix.mul_assoc]; rfl
      _ = _ := by rw [hk]
  rw [hL, hRhs]

end Corner

end Strip

end SymPlGH.Paper.Section15Steps

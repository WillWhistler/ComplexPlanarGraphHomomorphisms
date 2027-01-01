module

public import SymPlGH.Paper.Section15StepsBothSidesRowsContraction

/-!
# Section 15.11, Lemma 15.42 (8a) at one number: the strings without lists

With one number of the coarse classes of columns the strings returning to the place are the ranges of the blocks
`B_T` (Lemma 15.39); the passages `u_T` through them are those of Lemma 15.38 carried across `Θ_T = B_T J^*`. This
file carries the transfer wire and the gluing maps of (7g) across the same maps.

* `commutesPass_of_mul_onto`, `commutesPass_of_iso_mul`: cancelling an onto map on the right and a map with
  `ι^* ι = κ P` on the left;
* `blockAA`, `transferStrip`, `transferStripPass`: the transfer wire `𝒥` at one number, `B_{AA}`, and its passage;
* `stripGluing`: the gluing map `Θ_{S,S'}` read on the strings, with `stripGluing_commutes`, `stripGluing_coiso`
  and `stripGluing_eq`: `Θ_{S,S'} = d ((B_S ⊗ B_{AA}) ⊗ B_{S'})`, `d` the contraction of the two letters of `𝒥`.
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
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Cancel

variable {D A B C : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

/-- **Cancelling an onto map on the right**: if `T` and `f T` commute with the passages, `T T^* = κ R` with
`κ ≠ 0`, `f R = f` and the passage through the target of `T` is supported on `R`, then `f` commutes with them. -/
theorem commutesPass_of_mul_onto {cA : Matrix (A × D) (D × A) ℂ} {cB : Matrix (B × D) (D × B) ℂ}
    {cC : Matrix (C × D) (D × C) ℂ} {T : Matrix B A ℂ} {f : Matrix C B ℂ} {R : Matrix B B ℂ} {κ : ℂ}
    (hκ : κ ≠ 0) (hT : CommutesPass cA cB T) (hfT : CommutesPass cA cC (f * T)) (hTT : T * Tᴴ = κ • R)
    (hf : f * R = f) (hc : cB * ((1 : Matrix D D ℂ) ⊗ₖ R) = cB) : CommutesPass cB cC f := by
  unfold CommutesPass at hT hfT ⊢
  have e : cC * ((1 : Matrix D D ℂ) ⊗ₖ f) * ((1 : Matrix D D ℂ) ⊗ₖ T) =
      (f ⊗ₖ (1 : Matrix D D ℂ)) * cB * ((1 : Matrix D D ℂ) ⊗ₖ T) := by
    rw [Matrix.mul_assoc, oneKron_mul_oneKron, hfT, ← kronOne_mul_kronOne, Matrix.mul_assoc, ← hT,
      Matrix.mul_assoc]
  have e2 := congrArg (fun Z => Z * ((1 : Matrix D D ℂ) ⊗ₖ Tᴴ)) e
  simp only [Matrix.mul_assoc, oneKron_mul_oneKron, hTT, kronecker_smul, Matrix.mul_smul] at e2
  have e3 := smul_right_injective _ hκ e2
  rw [hc, hf] at e3
  exact e3

/-- **Cancelling a map with `ι^* ι = κ P` on the left**: if `ι` and `ι g` commute with the passages, `P g = g`
and the passage through the source of `ι` is supported on `P`, then `g` commutes with them. -/
theorem commutesPass_of_iso_mul {cA : Matrix (A × D) (D × A) ℂ} {cB : Matrix (B × D) (D × B) ℂ}
    {cC : Matrix (C × D) (D × C) ℂ} {ι : Matrix B C ℂ} {g : Matrix C A ℂ} {P : Matrix C C ℂ} {κ : ℂ}
    (hκ : κ ≠ 0) (hι : CommutesPass cC cB ι) (hg : CommutesPass cA cB (ι * g)) (hιι : ιᴴ * ι = κ • P)
    (hP : P * g = g) (hc : (P ⊗ₖ (1 : Matrix D D ℂ)) * cC = cC) : CommutesPass cA cC g := by
  unfold CommutesPass at hι hg ⊢
  have e : (ι ⊗ₖ (1 : Matrix D D ℂ)) * (cC * ((1 : Matrix D D ℂ) ⊗ₖ g)) =
      (ι ⊗ₖ (1 : Matrix D D ℂ)) * ((g ⊗ₖ (1 : Matrix D D ℂ)) * cA) := by
    rw [← Matrix.mul_assoc, ← hι, Matrix.mul_assoc, oneKron_mul_oneKron, hg, ← Matrix.mul_assoc,
      kronOne_mul_kronOne]
  have e2 := congrArg (fun Z => (ιᴴ ⊗ₖ (1 : Matrix D D ℂ)) * Z) e
  simp only [← Matrix.mul_assoc, kronOne_mul_kronOne, hιι, smul_kronecker, Matrix.smul_mul] at e2
  have e3 := smul_right_injective _ hκ e2
  rw [hc, hP] at e3
  exact e3

end Cancel

section Blocks

variable {D X Y Z Y' : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype Y'] [DecidableEq Y']

/-- **The diagonal block of a successive passage on a cut product**, three letters: with `B_i = c_i(x, x)`,
`(c₁ c₂ c₃)(x, x) ((B₁ ⊗ W) ⊗ B₃) = (B₁ ⊗ B₂ W) ⊗ B₃`. -/
theorem block_three_absorb {c₁ : Matrix (X × D) (D × X) ℂ} {c₂ : Matrix (Y × D) (D × Y) ℂ}
    {c₃ : Matrix (Z × D) (D × Z) ℂ} (h₁ : CheckerboardBlockProjections c₁) (h₃ : CheckerboardBlockProjections c₃)
    (x : D) (W : Matrix Y Y' ℂ) :
    passageBlock (successiveCarrierPassage (successiveCarrierPassage c₁ c₂) c₃) x x *
        ((passageBlock c₁ x x ⊗ₖ W) ⊗ₖ passageBlock c₃ x x) =
      (passageBlock c₁ x x ⊗ₖ (passageBlock c₂ x x * W)) ⊗ₖ passageBlock c₃ x x := by
  rw [passageBlock_successiveCarrierPassage, Matrix.sum_mul]
  simp only [passageBlock_successiveCarrierPassage, kronecker_sum_left_gen, Matrix.sum_mul, ← mul_kronecker_mul,
    h₁.columnProduct, h₃.rowProduct, ite_kronecker', kronecker_ite']
  simp

/-- **The diagonal block of a successive passage on a cut product**, two letters:
`(c₁ c₂)(x, x) (B₁ ⊗ W) = B₁ ⊗ B₂ W`. -/
theorem block_two_absorb {c₁ : Matrix (X × D) (D × X) ℂ} {c₂ : Matrix (Y × D) (D × Y) ℂ}
    (h₁ : CheckerboardBlockProjections c₁) (x : D) (W : Matrix Y Y ℂ) :
    passageBlock (successiveCarrierPassage c₁ c₂) x x * (passageBlock c₁ x x ⊗ₖ W) =
      passageBlock c₁ x x ⊗ₖ (passageBlock c₂ x x * W) := by
  rw [passageBlock_successiveCarrierPassage, Matrix.sum_mul]
  simp only [← mul_kronecker_mul, h₁.columnProduct, ite_kronecker']
  simp

end Blocks

section Strip

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)

namespace Corner

local notation "p1" => placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass
local notation "JJ" => Fin q × Fin q

/-- **The transfer wire at one number**: the entry `B_{AA}(csup, csup)` of the passage of the coarse classes of
columns through `A A`. -/
abbrev blockAA : Matrix JJ JJ ℂ := passageBlock ((M.AL.tensor M.AL).pass true) (refC M) (refC M)

theorem blockAA_herm : (blockAA M)ᴴ = blockAA M := (((M.AL.tensor M.AL).magic true).hermitian _ _).eq

theorem blockAA_idem : blockAA M * blockAA M = blockAA M :=
  (((M.AL.tensor M.AL).magic true).rowProduct _ _ _).trans (if_pos rfl)

/-- **`𝒥 = p ⊗ B_{AA}`** at one number: `l(p) r(p) = J B_{AA} J^*`. -/
theorem transferProj_one :
    transferProj M 1 0 = listPlaceIns M 0 0 JJ * blockAA M * (listPlaceIns M 0 0 JJ)ᴴ := by
  rw [transferProj_eq, gradR_ref]
  ext ⟨z, j⟩ ⟨z', j'⟩
  have rhs : (listPlaceIns M 0 0 JJ * blockAA M * (listPlaceIns M 0 0 JJ)ᴴ) (z, j) (z', j') =
      p1 z * p1 z' * blockAA M j j' := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, listPlaceIns, Matrix.of_apply, Fintype.sum_prod_type,
      mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, p1_apply, apply_ite star, star_one, star_zero]
  rw [rhs, p1_apply, p1_apply]
  simp only [kroneckerMap_apply, Matrix.diagonal_apply]
  have key := refTup_iff M
  by_cases h1 : z = refTup M
  · by_cases h2 : z' = refTup M
    · subst h1; subst h2; simp
    · have h3 : ¬ refTup M = z' := fun h => h2 h.symm
      subst h1; simp [h2, h3]
  · by_cases h4 : z = z'
    · subst h4
      simp only [h1, if_false, mul_zero, true_and, if_true]
      split_ifs with h5
      · exact absurd ((key z).1 h5) h1
      · rfl
    · simp [h1, h4]

/-- **The map `Θ_𝒥 = B_{AA} J^*`** from the transfer wire to its strings. -/
abbrev transferStrip : Matrix JJ (ListTup M 1 × JJ) ℂ := blockAA M * (listPlaceIns M 0 0 JJ)ᴴ

theorem transferStrip_data :
    ThetaData 1 (transferStrip M) (blockAA M) (transferProj M 1 0) (transferProj M 1 0) := by
  have hJ := listPlaceIns_iso M JJ
  have hB := blockAA_herm M
  have hB2 := blockAA_idem M
  have hR := transferProj_one M
  have hRh : (transferProj M 1 0)ᴴ = transferProj M 1 0 := transferProj_selfAdjoint M 1 0
  have hRR : transferProj M 1 0 * transferProj M 1 0 = transferProj M 1 0 := transferProj_idem M 1 0
  refine ⟨one_ne_zero, star_one ℂ, ?_, ?_, hB, hB2, hRh, hRR, hRh, hRR⟩
  · rw [one_smul, transferStrip, conjTranspose_mul, conjTranspose_conjTranspose, hB, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (listPlaceIns M 0 0 JJ), hJ, Matrix.one_mul, hB2]
  · rw [one_smul, transferStrip, conjTranspose_mul, conjTranspose_conjTranspose, hB, hR, Matrix.mul_assoc,
      ← Matrix.mul_assoc (blockAA M), hB2, Matrix.mul_assoc]

/-- **The passage of the fine classes of rows through the transfer wire at one number**, on its strings. -/
def transferStripPass : Matrix (JJ × pair.rightSupport) (pair.rightSupport × JJ) ℂ :=
  thetaPass 1 (transferStrip M) (transferPass M 1 0)

variable (hfin : FinitePowerRays (transportedProjection (transferAmbPass M 1) (transferRangeProj M 1 0)))
include hfin

theorem transferStripPass_onRange : PassageOnRange (blockAA M) (transferStripPass M) := by
  have h := transferPass_onRange M 1 0 hfin
  exact (transferStrip_data M).onRange h h.commutesPass_proj

theorem transferStrip_commutes : CommutesPass (transferPass M 1 0) (transferStripPass M) (transferStrip M) := by
  have h := transferPass_onRange M 1 0 hfin
  exact (transferStrip_data M).commutes h.commutesPass_proj

theorem transferStrip_commutes_adj :
    CommutesPass (transferStripPass M) (transferPass M 1 0) (transferStrip M)ᴴ := by
  have h := transferPass_onRange M 1 0 hfin
  exact (transferStrip_data M).commutes_adj h.commutesPass_proj

theorem stripPass_commutes_adj (T : List Bool) :
    CommutesPass (stripPass M T) (stringPass M 1 0 T) (stripTheta M T)ᴴ := by
  have h := stringPass_onRange M 1 0 hfin Nat.one_pos T
  exact (stripTheta_data M T).commutes_adj h.commutesPass_proj

omit hfin in
/-- **The string returning to the place at one number, for any carrier**: `l(p) r(p) = J B^* J^*`. -/
theorem returnProj_one_carrier {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : (shoreFamily M).Carrier Y) :
    returnProj (shoreFamily M) (listR 1) Pc p1 =
      listPlaceIns M 0 0 Y * (passageBlock (Pc.pass true) (refC M) (refC M))ᴴ * (listPlaceIns M 0 0 Y)ᴴ := by
  have h := returnProj_place (F := shoreFamily M) (listR 1) Pc 0 (refC M) M.flipsR
  rw [h, listLeft_pR M 1 0]
  ext ⟨z, t⟩ ⟨z', t'⟩
  have rhs : (listPlaceIns M 0 0 Y * (passageBlock (Pc.pass true) (refC M) (refC M))ᴴ *
      (listPlaceIns M 0 0 Y)ᴴ) (z, t) (z', t') =
      p1 z * p1 z' * (passageBlock (Pc.pass true) (refC M) (refC M))ᴴ t t' := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, listPlaceIns, Matrix.of_apply,
      mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, p1_apply, apply_ite star, star_one, star_zero]
  rw [rhs, p1_apply, p1_apply]
  simp only [kroneckerMap_apply, Matrix.diagonal_apply]
  have key := refTup_iff M
  by_cases h1 : z = refTup M
  · by_cases h2 : z' = refTup M
    · subst h1; subst h2; simp
    · have h3 : ¬ refTup M = z' := fun h => h2 h.symm
      subst h1; simp [h2, h3]
  · by_cases h4 : z = z'
    · subst h4
      simp only [h1, if_false, mul_zero, true_and, if_true]
      split_ifs with h5
      · exact absurd ((key z).1 h5) h1
      · rfl
    · simp [h1, h4]

omit hfin in
theorem adjRight_p1_ins_carrier {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : (shoreFamily M).Carrier Y) :
    adjRight (shoreFamily M) (listR 1) Pc p1 * listPlaceIns M 0 0 Y =
      listPlaceIns M 0 0 Y * (passageBlock (Pc.pass true) (refC M) (refC M))ᴴ := by
  have hR := returnProj_one_carrier M Pc
  have hJ := listPlaceIns_iso M Y
  calc adjRight (shoreFamily M) (listR 1) Pc p1 * listPlaceIns M 0 0 Y
      = adjRight (shoreFamily M) (listR 1) Pc p1 *
          (adjLeft (shoreFamily M) (listR 1) p1 * listPlaceIns M 0 0 Y) := by rw [adjLeft_p1_ins]
    _ = returnProj (shoreFamily M) (listR 1) Pc p1 * listPlaceIns M 0 0 Y := by
        rw [← Matrix.mul_assoc, ← adjLeft_adjRight_comm]; rfl
    _ = _ := by rw [hR, Matrix.mul_assoc, hJ, Matrix.mul_one]

omit hfin in
/-- **The concatenation at one number, for any carrier**: `ε (J ⊗ J) = J (B^* ⊗ 1)`. -/
theorem concatGen_one_ins_carrier {X : Type} [Fintype X] [DecidableEq X] (Pc : (shoreFamily M).Carrier X)
    (Y : Type) [Fintype Y] [DecidableEq Y] :
    concatGen (listR 1) Pc (Y := Y) * (listPlaceIns M 0 0 X ⊗ₖ listPlaceIns M 0 0 Y) =
      listPlaceIns M 0 0 (X × Y) * ((passageBlock (Pc.pass true) (refC M) (refC M))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hA := adjRight_p1_ins_carrier M Pc
  have hs : (Pi.single (refTup M) 1 : ListTup M 1 → ℂ) = p1 := by
    funext z; rw [p1_apply, Pi.single_apply]
  ext ⟨g, x, y⟩ ⟨s, s'⟩
  have e := congrFun (congrFun hA (g, x)) s
  rw [concatGen_eq_submatrix, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Matrix.submatrix_apply, id_eq, genSplit, concatSplitGen,
    Equiv.prodAssoc_symm_apply, Matrix.of_apply, kroneckerMap_apply, listPlaceIns, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Matrix.mul_apply, Matrix.one_apply] at e ⊢
  by_cases hy : y = s'
  · subst hy
    have hr : ∀ x₁, ∑ x₂, adjRight (shoreFamily M) (listR 1) Pc (Pi.single x₂ 1)
        (g, x) (x₁, s) * (p1 x₁ * p1 x₂) =
        adjRight (shoreFamily M) (listR 1) Pc p1 (g, x) (x₁, s) * p1 x₁ := by
      intro x₁
      rw [Finset.sum_eq_single (refTup M)]
      · rw [hs, p1_apply M (refTup M), if_pos rfl, mul_one]
      · intro x₂ _ hx; rw [p1_apply M x₂, if_neg hx]; simp
      · simp
    simp only [if_true, hr, e]
    rw [Finset.sum_eq_single x]
    · simp
    · intro x₁ _ hx; simp [Ne.symm hx]
    · simp
  · simp [hy]

/-! ### The gluing maps on the strings -/

/-- **The gluing map `Θ_{S,S'}` read on the strings**: `Θ_{S S'} Θ (Θ_S^* ⊗ Θ_𝒥^* ⊗ Θ_{S'}^*)`. -/
def stripGluing (L₀ : List Bool) (b b' : Bool) (L₁ : List Bool) :
    Matrix (strType q ((L₀ ++ [b]) ++ (b' :: L₁))) ((strType q (L₀ ++ [b]) × JJ) × strType q (b' :: L₁)) ℂ :=
  stripTheta M ((L₀ ++ [b]) ++ (b' :: L₁)) * gluing M 1 0 L₀ b b' L₁ *
    (((stripTheta M (L₀ ++ [b]))ᴴ ⊗ₖ (transferStrip M)ᴴ) ⊗ₖ (stripTheta M (b' :: L₁))ᴴ)

/-- **The gluing maps commute with the passages on the strings.** -/
theorem stripGluing_commutes (L₀ : List Bool) (b b' : Bool) (L₁ : List Bool) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage (stripPass M (L₀ ++ [b])) (transferStripPass M))
      (stripPass M (b' :: L₁))) (stripPass M ((L₀ ++ [b]) ++ (b' :: L₁))) (stripGluing M L₀ b b' L₁) := by
  have h1 := ((stripPass_commutes_adj M hfin (L₀ ++ [b])).passKron (transferStrip_commutes_adj M hfin)).passKron
    (stripPass_commutes_adj M hfin (b' :: L₁))
  have h2 : CommutesPass (successiveCarrierPassage (successiveCarrierPassage (stringPass M 1 0 (L₀ ++ [b]))
      (transferPass M 1 0)) (stringPass M 1 0 (b' :: L₁))) (stringPass M 1 0 ((L₀ ++ [b]) ++ (b' :: L₁)))
      (gluing M 1 0 L₀ b b' L₁) := stringPass_gluing M 1 0 hfin Nat.one_pos L₀ b b' L₁
  have h3 := stripPass_commutes M hfin ((L₀ ++ [b]) ++ (b' :: L₁))
  have h := (h1.passComp h2).passComp h3
  unfold stripGluing
  simpa only [Matrix.mul_assoc] using h

omit hfin in
/-- **The gluing maps are onto the strings returning to the place**: `Θ Θ^* = λ² B_{S S'}`. -/
theorem stripGluing_coiso (L₀ : List Bool) (b b' : Bool) (L₁ : List Bool) :
    stripGluing M L₀ b b' L₁ * (stripGluing M L₀ b b' L₁)ᴴ =
      lamR pair ^ 2 • refBlock M ((L₀ ++ [b]) ++ (b' :: L₁)) := by
  have dX := stripTheta_data M (L₀ ++ [b])
  have dY := stripTheta_data M (b' :: L₁)
  have dW := stripTheta_data M ((L₀ ++ [b]) ++ (b' :: L₁))
  have dJ := transferStrip_data M
  have dG := gluing_thetaData M 1 0 L₀ b b' L₁ Nat.one_pos
  have hK : (((stripTheta M (L₀ ++ [b]))ᴴ ⊗ₖ (transferStrip M)ᴴ) ⊗ₖ (stripTheta M (b' :: L₁))ᴴ) *
      (((stripTheta M (L₀ ++ [b]))ᴴ ⊗ₖ (transferStrip M)ᴴ) ⊗ₖ (stripTheta M (b' :: L₁))ᴴ)ᴴ =
      gluingSourceProj M 1 0 L₀ b b' L₁ := by
    rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose, ← mul_kronecker_mul, ← mul_kronecker_mul, dX.iso, dY.iso, dJ.iso, one_smul,
      one_smul, one_smul]
    rfl
  unfold stripGluing
  set Θ := gluing M 1 0 L₀ b b' L₁ with hΘ
  set K := ((stripTheta M (L₀ ++ [b]))ᴴ ⊗ₖ (transferStrip M)ᴴ) ⊗ₖ (stripTheta M (b' :: L₁))ᴴ with hKdef
  set T := stripTheta M ((L₀ ++ [b]) ++ (b' :: L₁)) with hT
  have e : T * Θ * K * (T * Θ * K)ᴴ = T * (Θ * (K * Kᴴ)) * Θᴴ * Tᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e, hK, dG.mul_P, Matrix.mul_assoc T, dG.coiso, Matrix.mul_smul, Matrix.smul_mul, dW.mul_E, dW.coiso, one_smul]

omit hfin in
/-- **The gluing map on the strings is the contraction of the cut strings**:
`Θ_{S,S'} = d ((B_S ⊗ B_{AA}) ⊗ B_{S'})`, `d` the contraction of the two letters of `𝒥` against the last letter of `S`
and the first of `S'`. -/
theorem stripGluing_eq (L₀ : List Bool) (b b' : Bool) (L₁ : List Bool) :
    stripGluing M L₀ b b' L₁ = thetaContract (q := q) L₀ b b' L₁ *
      ((refBlock M (L₀ ++ [b]) ⊗ₖ blockAA M) ⊗ₖ refBlock M (b' :: L₁)) := by
  set X := L₀ ++ [b] with hX
  set Y := b' :: L₁ with hY
  set W := X ++ Y with hW
  have iJ := listPlaceIns_iso M JJ
  have iW := listPlaceIns_iso M (strType q W)
  have eT : ∀ T : List Bool, (stripTheta M T)ᴴ = listPlaceIns M 0 0 (strType q T) * refBlock M T := fun T => by
    rw [stripTheta, conjTranspose_mul, conjTranspose_conjTranspose, refBlock_herm]
  have eJ : (transferStrip M)ᴴ = listPlaceIns M 0 0 JJ * blockAA M := by
    rw [transferStrip, conjTranspose_mul, conjTranspose_conjTranspose, blockAA_herm]
  have rT : ∀ T : List Bool, returning (shoreKindCharts M) (listR 1) p1 T *
      (listPlaceIns M 0 0 (strType q T) * refBlock M T) = listPlaceIns M 0 0 (strType q T) * refBlock M T := fun T => by
    rw [returning_one, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (listPlaceIns M 0 0 (strType q T))ᴴ,
      listPlaceIns_iso, Matrix.one_mul, refBlock_idem]
  have rJ : transferProj M 1 0 * (listPlaceIns M 0 0 JJ * blockAA M) = listPlaceIns M 0 0 JJ * blockAA M := by
    rw [transferProj_one, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (listPlaceIns M 0 0 JJ)ᴴ, iJ,
      Matrix.one_mul, blockAA_idem]
  have hcut : glueSourceCut M 1 0 L₀ b b' L₁ *
      (((stripTheta M X)ᴴ ⊗ₖ (transferStrip M)ᴴ) ⊗ₖ (stripTheta M Y)ᴴ) =
      ((listPlaceIns M 0 0 (strType q X) * refBlock M X) ⊗ₖ (listPlaceIns M 0 0 JJ * blockAA M)) ⊗ₖ
        (listPlaceIns M 0 0 (strType q Y) * refBlock M Y) := by
    rw [glueSourceCut, eT, eT, eJ, ← mul_kronecker_mul, ← mul_kronecker_mul, rT, rT, rJ]
  have c1 := concatGen_one_ins M X JJ
  have step1 : concatGen (listR 1) ((shoreKindCharts M).strCarrier X) (Y := JJ) *
      ((listPlaceIns M 0 0 (strType q X) * refBlock M X) ⊗ₖ (listPlaceIns M 0 0 JJ * blockAA M)) =
      listPlaceIns M 0 0 (strType q X × JJ) * (refBlock M X ⊗ₖ blockAA M) := by
    rw [mul_kronecker_mul, ← Matrix.mul_assoc, c1, Matrix.mul_assoc, ← mul_kronecker_mul, refBlock_idem,
      Matrix.one_mul]
  have c2 := concatGen_one_ins_carrier M (glueCarrierXJ M L₀ b) (strType q Y)
  have ePXJ : (glueCarrierXJ M L₀ b).pass true =
      successiveCarrierPassage (((shoreKindCharts M).strCarrier X).pass true) ((M.AL.tensor M.AL).pass true) := rfl
  have bXJ : (passageBlock ((glueCarrierXJ M L₀ b).pass true) (refC M) (refC M))ᴴ * (refBlock M X ⊗ₖ blockAA M) =
      refBlock M X ⊗ₖ blockAA M := by
    rw [(((glueCarrierXJ M L₀ b).magic true).hermitian _ _).eq, ePXJ, refBlock_eq,
      block_two_absorb (((shoreKindCharts M).strCarrier X).magic true), blockAA_idem]
  have step2 : concatGen (listR 1) (glueCarrierXJ M L₀ b) (Y := strType q Y) *
      ((listPlaceIns M 0 0 (strType q X × JJ) * (refBlock M X ⊗ₖ blockAA M)) ⊗ₖ
        (listPlaceIns M 0 0 (strType q Y) * refBlock M Y)) =
      listPlaceIns M 0 0 ((strType q X × JJ) × strType q Y) * ((refBlock M X ⊗ₖ blockAA M) ⊗ₖ refBlock M Y) := by
    rw [mul_kronecker_mul, ← Matrix.mul_assoc, c2, Matrix.mul_assoc, ← mul_kronecker_mul, bXJ, Matrix.one_mul]
  have hconc : glueConcat M 1 L₀ b b' L₁ *
      (((listPlaceIns M 0 0 (strType q X) * refBlock M X) ⊗ₖ (listPlaceIns M 0 0 JJ * blockAA M)) ⊗ₖ
        (listPlaceIns M 0 0 (strType q Y) * refBlock M Y)) =
      listPlaceIns M 0 0 ((strType q X × JJ) × strType q Y) * ((refBlock M X ⊗ₖ blockAA M) ⊗ₖ refBlock M Y) := by
    rw [glueConcat_eq, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, step1, step2]
  have hd : glueD M 1 L₀ b b' L₁ * listPlaceIns M 0 0 ((strType q X × JJ) × strType q Y) =
      listPlaceIns M 0 0 (strType q W) * thetaContract (q := q) L₀ b b' L₁ :=
    kron_one_listPlaceIns M (thetaContract (q := q) L₀ b b' L₁)
  have kJ : ∀ {Z : Type} (Zm : Matrix (strType q W) Z ℂ),
      (listPlaceIns M 0 0 (strType q W))ᴴ * (listPlaceIns M 0 0 (strType q W) * Zm) = Zm := fun Zm => by
    rw [← Matrix.mul_assoc, iW, Matrix.one_mul]
  have ePG : (glueCarrier M L₀ b b' L₁).pass true = successiveCarrierPassage (successiveCarrierPassage
      (((shoreKindCharts M).strCarrier X).pass true) ((M.AL.tensor M.AL).pass true))
      (((shoreKindCharts M).strCarrier Y).pass true) := rfl
  have hom : refBlock M W * thetaContract (q := q) L₀ b b' L₁ =
      thetaContract (q := q) L₀ b b' L₁ * passageBlock ((glueCarrier M L₀ b b' L₁).pass true) (refC M) (refC M) := by
    rw [refBlock_eq]; exact thetaContract_hom M L₀ b b' L₁ true (refC M) (refC M)
  have b3 : passageBlock ((glueCarrier M L₀ b b' L₁).pass true) (refC M) (refC M) *
      ((refBlock M X ⊗ₖ blockAA M) ⊗ₖ refBlock M Y) = (refBlock M X ⊗ₖ blockAA M) ⊗ₖ refBlock M Y := by
    rw [ePG, refBlock_eq, refBlock_eq, block_three_absorb (((shoreKindCharts M).strCarrier X).magic true)
      (((shoreKindCharts M).strCarrier Y).magic true), blockAA_idem]
  rw [stripGluing, gluing_eq_pieces]
  simp only [Matrix.mul_assoc]
  rw [hcut, hconc, ← Matrix.mul_assoc (glueD M 1 L₀ b b' L₁), hd, returning_one]
  simp only [Matrix.mul_assoc]
  rw [kJ, kJ, ← Matrix.mul_assoc (refBlock M W), refBlock_idem, ← Matrix.mul_assoc, hom, Matrix.mul_assoc, b3]

end Corner

end Strip

end SymPlGH.Paper.Section15Steps

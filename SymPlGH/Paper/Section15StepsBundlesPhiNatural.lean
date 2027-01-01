module

public import SymPlGH.Paper.Section15StepsBundlesObjectBraid
public import SymPlGH.Paper.Section15StepsBundlesHostModules
public import SymPlGH.Paper.Section15StepsLiftsFinePasses39HostChart

/-!
# Section 15.11, Lemma 15.56 (v): the passage of the further lists through the host modules

Over `𝒩' = 𝒩 ⊗ ℛ` the further lists `ℛ` pass a wire `𝒩 ⊗ Y` of a string `Y` by `Φ_Y`: by the inverse `ρ` of the
passage of `𝒩` through them, then through the string. The maps that build the projection of the lift commute with
these passages:

* `longStrPass`: the passage `Φ_Y`;
* `CommutesPass.adjoint_of_passUnitary`: the adjoint of a map of unitary passages is a map of passages;
* `strConcatTo_longStrPass`: every concatenation of strings with lists adjoined;
* `legMs_longStrPass`, `legHs_longStrPass`: the legs at a place;
* `cupMap_longStrPass`, `legCap_longStrPass`, `normCapN_longStrPass`: the cup, the cap and the normalised cap;
* `hostConc_longStrPass_adjoint`, `normCapN_longStrPass_adjoint`, `cupIns_longStrPass`: the forms used in the core
  identity of Lemma 15.56.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Adjoint

variable {D X Y : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The adjoint of a map of unitary passages is a map of the passages in the other direction.** -/
theorem CommutesPass.adjoint_of_passUnitary {c : Matrix (X × D) (D × X) ℂ} {c' : Matrix (Y × D) (D × Y) ℂ}
    {f : Matrix Y X ℂ} (hc : c * cᴴ = 1) (hc' : c'ᴴ * c' = 1) (h : CommutesPass c c' f) :
    CommutesPass c' c fᴴ := by
  unfold CommutesPass at h ⊢
  have e := congrArg conjTranspose h
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] at e
  calc c * ((1 : Matrix D D ℂ) ⊗ₖ fᴴ) = c * (((1 : Matrix D D ℂ) ⊗ₖ fᴴ) * c'ᴴ) * c' := by
        rw [Matrix.mul_assoc c, Matrix.mul_assoc _ c'ᴴ c', hc', Matrix.mul_one]
    _ = (fᴴ ⊗ₖ (1 : Matrix D D ℂ)) * c' := by
        rw [e, ← Matrix.mul_assoc, hc, Matrix.one_mul]

end Adjoint

section Generic

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)

/-- **The passage `Φ_Y` of the further lists through `𝒩 ⊗ Y`**: by `ρ` through `𝒩`, then through the string. -/
abbrev longStrPass (Y : List Bool) :
    Matrix ((F.Tup s × strType q Y) × F.Tup t) (F.Tup t × (F.Tup s × strType q Y)) ℂ :=
  successiveCarrierPassage (listRhoPass F s (longTailCarrier F t)) (F.framePassage (K.strCarrier Y) t)

theorem longStrPass_unitary (Y : List Bool) :
    longStrPass K s t Y * (longStrPass K s t Y)ᴴ = 1 ∧ (longStrPass K s t Y)ᴴ * longStrPass K s t Y = 1 :=
  longListPass_unitary F s t (K.strCarrier Y)

/-- The reindexing of a juxtaposition of strings onto its two strings. -/
def strAppendMat (S S' : List Bool) : Matrix (strType q (S ++ S')) (strType q S × strType q S') ℂ :=
  Matrix.of fun y z => if strAppendEquiv S S' y = z then 1 else 0

/-- **The passage through `S S'` is the passage through `S` then `S'`**, as a map of passages. -/
theorem strAppendMat_commutes (S S' : List Bool) :
    CommutesPass (successiveCarrierPassage (F.framePassage (K.strCarrier S) t) (F.framePassage (K.strCarrier S') t))
      (F.framePassage (K.strCarrier (S ++ S')) t) (strAppendMat (q := q) S S') := by
  unfold CommutesPass
  ext ⟨y, A⟩ ⟨C, z⟩
  have hL : (F.framePassage (K.strCarrier (S ++ S')) t *
      ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ strAppendMat (q := q) S S')) (y, A) (C, z) =
      F.framePassage (K.strCarrier (S ++ S')) t (y, A) (C, (strAppendEquiv S S').symm z) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single C]
    · rw [Finset.sum_eq_single ((strAppendEquiv S S').symm z)]
      · simp [strAppendMat]
      · intro y' _ hy'
        simp only [kroneckerMap_apply, Matrix.one_apply, strAppendMat, of_apply, ite_true, one_mul]
        rw [if_neg (fun e => hy' (by rw [← e, Equiv.symm_apply_apply])), mul_zero]
      · simp
    · intro x _ hx
      exact Finset.sum_eq_zero fun y' _ => by simp [kroneckerMap_apply, Matrix.one_apply, hx]
    · simp
  have hR : ((strAppendMat (q := q) S S' ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) *
      successiveCarrierPassage (F.framePassage (K.strCarrier S) t) (F.framePassage (K.strCarrier S') t)) (y, A) (C, z) =
      successiveCarrierPassage (F.framePassage (K.strCarrier S) t) (F.framePassage (K.strCarrier S') t)
        (strAppendEquiv S S' y, A) (C, z) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (strAppendEquiv S S' y, A)]
    · simp [strAppendMat]
    · rintro ⟨p, B⟩ _ hp
      simp only [kroneckerMap_apply, Matrix.one_apply, strAppendMat, of_apply]
      by_cases h1 : strAppendEquiv S S' y = p
      · subst h1
        have hAB : A ≠ B := fun e => hp (by rw [e])
        simp [hAB]
      · simp [h1]
    · simp
  rw [hL, hR, framePassage_append K t S S' y A C ((strAppendEquiv S S').symm z), Equiv.apply_symm_apply]
  obtain ⟨z1, z2⟩ := z
  generalize strAppendEquiv S S' y = p
  obtain ⟨y1, y2⟩ := p
  rw [successiveCarrierPassage_apply]

/-- **Every concatenation of strings with lists adjoined commutes with the passages of the further lists.** -/
theorem strConcatTo_longStrPass (S S' U : List Bool) (h : S ++ S' = U) :
    CommutesPass (successiveCarrierPassage (longStrPass K s t S) (longStrPass K s t S')) (longStrPass K s t U)
      (strConcatTo K s S S' U h) := by
  subst h
  have hg := concatGen_commutes s (longTailCarrier F t) (K.strCarrier S) (F.framePassage (K.strCarrier S) t)
    (SymPlGH.Paper.Section15.framePassage_hom F t (K.strCarrier S)) (F.framePassage (K.strCarrier S') t)
  have hE := (CommutesPass.passOne (cX := listRhoPass F s (longTailCarrier F t))).passKron
    (strAppendMat_commutes K t S S')
  have e : strConcatTo K s S S' (S ++ S') rfl =
      ((1 : Matrix (F.Tup s) (F.Tup s) ℂ) ⊗ₖ strAppendMat (q := q) S S') *
        concatGen s (K.strCarrier S) (Y := strType q S') := by
    rw [show strConcatTo K s S S' (S ++ S') rfl = strConcat K s S S' from rfl, strConcat_eq_concatGen_sub]
    ext ⟨g, u⟩ w
    simp only [submatrix_apply, id, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      strAppendMat, of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [e]
  exact hg.passComp hE

/-- **The left action of an element transparent for `ρ` commutes with the passages of the further lists.** -/
theorem adjLeft_longStrPass (Y : List Bool) (p : F.Tup s → ℂ)
    (ht : Transparent (listRhoPass F s (longTailCarrier F t)) p) :
    CommutesPass (longStrPass K s t Y) (longStrPass K s t Y) (adjLeft (Y := strType q Y) F s p) := by
  rw [adjLeft_eq_leftActMap]
  exact (commutesPass_vecInsL ht).passComp (listRhoPass_left s (longTailCarrier F t) _)

/-- **The right action of an element transparent for `ρ` commutes with the passages of the further lists.** -/
theorem adjRight_longStrPass (Y : List Bool) (p : F.Tup s → ℂ)
    (ht : Transparent (listRhoPass F s (longTailCarrier F t)) p) :
    CommutesPass (longStrPass K s t Y) (longStrPass K s t Y) (adjRight F s (K.strCarrier Y) p) := by
  rw [adjRight_eq_rightActMap]
  exact (commutesPass_vecInsR ht).passComp (listRhoPass_right s (longTailCarrier F t) (K.strCarrier Y)
    (SymPlGH.Paper.Section15.framePassage_hom F t (K.strCarrier Y)))

/-- A vector of a string kept by every block of every code passage is transparent for the passage of the further
lists. -/
theorem transparent_framePassage_of_blocks (Y : List Bool) (v : strType q Y → ℂ)
    (hv : ∀ (r : Bool) (a b : F.X r), passageBlock ((K.strCarrier Y).pass r) a b *ᵥ v = if a = b then v else 0) :
    Transparent (F.framePassage (K.strCarrier Y) t) v := fun a b =>
  cableBlocks_mulVec_of_blocks (K.strCarrier Y) v hv t a b

/-- **Inserting a vector kept by the codes commutes with the passages of the further lists**: `𝒩 → 𝒩 ⊗ Y`,
`x ↦ x ⊗ v`, with `𝒩` passed by `ρ`. -/
theorem vecInsR_longStrPass (Y : List Bool) (v : strType q Y → ℂ)
    (hv : ∀ (r : Bool) (a b : F.X r), passageBlock ((K.strCarrier Y).pass r) a b *ᵥ v = if a = b then v else 0) :
    CommutesPass (listRhoPass F s (longTailCarrier F t)) (longStrPass K s t Y) (vecInsR (X := F.Tup s) v) :=
  commutesPass_vecInsR (transparent_framePassage_of_blocks K t Y v hv)

end Generic

section Shores

variable {q : ℕ} {Pq : Presentation q q} {R₀ : ResiduePalette Pq} {D : FramedProductData Pq R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) {n P : ℕ} (s : Fin (n + 2) → Bool) (t : Fin P → Bool)
  (pc : (shoreFamily M).Tup s → ℂ) (c : ℝ)

/-- **The leg `M` commutes with the passages of the further lists**, at a place. -/
theorem legMs_longStrPass (hpc : IsPlace M s pc) :
    CommutesPass (longStrPass (shoreKindCharts M) s t [true]) (longStrPass (shoreKindCharts M) s t [true])
      (legMs (q := q) s pc) :=
  adjLeft_longStrPass (shoreKindCharts M) s t [true] pc
    (transparent_of_passesTail (shoreFamily M) s t pc (passesTail_place M s t hpc))

/-- **The leg `H` commutes with the passages of the further lists**, at a place. -/
theorem legHs_longStrPass (hpc : IsPlace M s pc) :
    CommutesPass (longStrPass (shoreKindCharts M) s t [false]) (longStrPass (shoreKindCharts M) s t [false])
      (legHs (shoreKindCharts M) s pc) :=
  adjRight_longStrPass (shoreKindCharts M) s t [false] pc
    (transparent_of_passesTail (shoreFamily M) s t pc (passesTail_place M s t hpc))

/-- **The cup of `Vᵛ V` commutes with the passages of the further lists.** -/
theorem cupMap_longStrPass :
    CommutesPass (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
      (longStrPass (shoreKindCharts M) s t [false, true]) (cupMap (shoreFamily M) (q := q) s) := by
  have e : cupMap (shoreFamily M) (q := q) s = vecInsR (X := (shoreFamily M).Tup s) (legCupVec (q := q) [false, true] rfl) := by
    ext ⟨g, y⟩ g'
    simp only [cupMap, insertVec, vecInsR, of_apply]
    split_ifs <;> simp
  rw [e]
  exact vecInsR_longStrPass (shoreKindCharts M) s t [false, true] _ (legCup_block M)

/-- **The cap of the leg commutes with the passages of the further lists**, at a place. -/
theorem legCap_longStrPass (hpc : IsPlace M s pc) :
    CommutesPass (successiveCarrierPassage (longStrPass (shoreKindCharts M) s t [false])
        (longStrPass (shoreKindCharts M) s t [true]))
      (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t)) (legCap (shoreKindCharts M) s pc) := by
  have h1 := (legHs_longStrPass M s t pc hpc).passKron (legMs_longStrPass M s t pc hpc)
  have h2 := strConcatTo_longStrPass (shoreKindCharts M) s t [false] [true] [false, true] rfl
  obtain ⟨u1, u2⟩ := framePassage_unitary (shoreFamily M) s (longTailCarrier (shoreFamily M) t)
  have hc : listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t) *
      (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))ᴴ = 1 := by
    rw [listRhoPass, conjTranspose_conjTranspose]; exact u2
  have h3 := (cupMap_longStrPass M s t).adjoint_of_passUnitary hc
    (longStrPass_unitary (shoreKindCharts M) s t [false, true]).2
  have k := (h1.passComp h2).passComp h3
  have e : legCap (shoreKindCharts M) s pc = (cupMap (shoreFamily M) (q := q) s)ᴴ *
      (strConcatTo (shoreKindCharts M) s [false] [true] [false, true] rfl *
        (legHs (shoreKindCharts M) s pc ⊗ₖ legMs (q := q) s pc)) := by
    rw [← Matrix.mul_assoc]; rfl
  rw [e]
  exact k

/-- The inclusion of `𝒩` as `𝒩 ⊗ ∅` commutes with the passages of the further lists. -/
theorem nilIns_longStrPass :
    CommutesPass (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
      (longStrPass (shoreKindCharts M) s t []) (vecInsR (X := (shoreFamily M).Tup s) (fun _ : strType q [] => (1 : ℂ))) :=
  vecInsR_longStrPass (shoreKindCharts M) s t [] _ fun r a b => by
    rw [show ((shoreKindCharts M).strCarrier []).pass r = coordinateCodeExchange from rfl,
      coordinateCodeExchange_block]
    split_ifs
    · exact Matrix.one_mulVec _
    · exact Matrix.zero_mulVec _

/-- **The normalised cap commutes with the passages of the further lists**, at a place. -/
theorem normCapN_longStrPass (hpc : IsPlace M s pc) :
    CommutesPass (successiveCarrierPassage (longStrPass (shoreKindCharts M) s t [false])
        (longStrPass (shoreKindCharts M) s t [true]))
      (longStrPass (shoreKindCharts M) s t []) (normCapN M s pc c) := by
  have e : normCapN M s pc c = vecInsR (X := (shoreFamily M).Tup s) (fun _ : strType q [] => (1 : ℂ)) *
      ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) • legCap (shoreKindCharts M) s pc) := by
    ext ⟨g, u⟩ w
    simp only [normCapN, submatrix_apply, id, vecInsR, Matrix.mul_apply, of_apply, Fintype.sum_prod_type,
      mul_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.smul_apply]
  rw [e]
  exact ((legCap_longStrPass M s t pc hpc).passSmul _).passComp (nilIns_longStrPass M s t)

/-- **(N2) The adjoint of the normalised cap and the passages of the further lists**, at a place:
`(Φ_H then Φ_M) (1 ⊗ a^*) = (a^* ⊗ 1) Φ_∅`. -/
theorem normCapN_longStrPass_adjoint (hpc : IsPlace M s pc) :
    CommutesPass (longStrPass (shoreKindCharts M) s t [])
      (successiveCarrierPassage (longStrPass (shoreKindCharts M) s t [false])
        (longStrPass (shoreKindCharts M) s t [true])) (normCapN M s pc c)ᴴ := by
  have hu1 := longStrPass_unitary (shoreKindCharts M) s t [false]
  have hu2 := longStrPass_unitary (shoreKindCharts M) s t [true]
  have hs := successiveCarrierPassage_unitary (longStrPass (shoreKindCharts M) s t [false])
    (longStrPass (shoreKindCharts M) s t [true]) hu1.2 hu1.1 hu2.2 hu2.1
  exact (normCapN_longStrPass M s t pc c hpc).adjoint_of_passUnitary hs.2
    (longStrPass_unitary (shoreKindCharts M) s t []).2

/-- **(N1) The adjoint of the concatenation onto the host and the passages of the further lists**:
`(Φ_M then Φ_H) (1 ⊗ ε^*) = (ε^* ⊗ 1) Φ_{T⁺}` for the empty string. -/
theorem hostConc_longStrPass_adjoint :
    CommutesPass (longStrPass (shoreKindCharts M) s t (padded []))
      (successiveCarrierPassage (longStrPass (shoreKindCharts M) s t [true])
        (longStrPass (shoreKindCharts M) s t [false]))
      (strConcatTo (shoreKindCharts M) s [true] [false] (padded []) rfl)ᴴ := by
  have hu1 := longStrPass_unitary (shoreKindCharts M) s t [true]
  have hu2 := longStrPass_unitary (shoreKindCharts M) s t [false]
  have hs := successiveCarrierPassage_unitary (longStrPass (shoreKindCharts M) s t [true])
    (longStrPass (shoreKindCharts M) s t [false]) hu1.2 hu1.1 hu2.2 hu2.1
  exact (strConcatTo_longStrPass (shoreKindCharts M) s t [true] [false] (padded []) rfl).adjoint_of_passUnitary
    hs.2 (longStrPass_unitary (shoreKindCharts M) s t (padded [])).2

/-- **(N3) The insertion `ι : M → E ⊗ M` and the passages of the further lists**, at a place:
`(Φ_{T⁺} then Φ_M) (1 ⊗ ι) = (ι ⊗ 1) Φ_M`. -/
theorem cupIns_longStrPass (hpc : IsPlace M s pc) :
    CommutesPass (longStrPass (shoreKindCharts M) s t [true])
      (successiveCarrierPassage (longStrPass (shoreKindCharts M) s t (padded []))
        (longStrPass (shoreKindCharts M) s t [true])) (cupIns M s pc c) := by
  have hu1 := longStrPass_unitary (shoreKindCharts M) s t [true]
  have hu0 := longStrPass_unitary (shoreKindCharts M) s t []
  have hs := successiveCarrierPassage_unitary (longStrPass (shoreKindCharts M) s t [true])
    (longStrPass (shoreKindCharts M) s t []) hu1.2 hu1.1 hu0.2 hu0.1
  have r1 := (strConcatTo_longStrPass (shoreKindCharts M) s t [true] [] [true] rfl).adjoint_of_passUnitary hs.2 hu1.2
  have r2 := (CommutesPass.passOne (cX := longStrPass (shoreKindCharts M) s t [true])).passKron
    (normCapN_longStrPass_adjoint M s t pc c hpc)
  have r3 := commutesPass_assoc (longStrPass (shoreKindCharts M) s t [true])
    (longStrPass (shoreKindCharts M) s t [false]) (longStrPass (shoreKindCharts M) s t [true])
  have r4 := (strConcatTo_longStrPass (shoreKindCharts M) s t [true] [false] (padded []) rfl).passKron
    (CommutesPass.passOne (cX := longStrPass (shoreKindCharts M) s t [true]))
  have k := ((r1.passComp r2).passComp r3).passComp r4
  have e : (cupInsN M s pc c).submatrix (Equiv.prodAssoc _ _ _) id =
      Carrier.assocMat _ _ _ * cupInsN M s pc c := by
    ext ⟨⟨x, y⟩, z⟩ v
    rw [Carrier.assocMat_mul_apply]
    rfl
  unfold cupIns
  rw [e]
  unfold cupInsN
  exact k

/-- **(N4) The legs commute with the passages of the further lists**, at a place (`legMs_longStrPass`,
`legHs_longStrPass`). -/
theorem legs_longStrPass (hpc : IsPlace M s pc) :
    CommutesPass (longStrPass (shoreKindCharts M) s t [true]) (longStrPass (shoreKindCharts M) s t [true])
        (legMs (q := q) s pc) ∧
      CommutesPass (longStrPass (shoreKindCharts M) s t [false]) (longStrPass (shoreKindCharts M) s t [false])
        (legHs (shoreKindCharts M) s pc) :=
  ⟨legMs_longStrPass M s t pc hpc, legHs_longStrPass M s t pc hpc⟩

end Shores

end SymPlGH.Paper.Section15Steps

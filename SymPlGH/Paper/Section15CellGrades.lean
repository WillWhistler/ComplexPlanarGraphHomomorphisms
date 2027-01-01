module

public import SymPlGH.Paper.Section15CellCounts
public import SymPlGH.Paper.Section15PairGramCross

/-!
# Lemma 15.17(b) at the cell: one group of the grades with a loop, from the Gram of the pairs

At a cut whose total-zero pairs pass every object, with the Gram `ν ν^* = n J′` of the product of the pairs of loops,
the pair `p_a ⊗ p_b` of two block states is nonzero when the closed arrows natural for both strands are scalars, and
each part of the Gram acts on it by the product of the frame numbers of `a` and `b`. So the Gram on the pair over
`(a, b)` is `(d_B k²)⁻² |Γ_a ∩ Γ_b|`, one number for all pairs:

* `rawGram_of_jMul_gram`: the Gram of the product before scaling is `n / (d_B k²)²` times `J′`;
* `sum_frameNumber_mul`: `Σ_g ζ_{a,g} ζ_{b,g} = (d_B k²)⁻² |Γ_a ∩ Γ_b|`;
* `card_inter_eq_of_gram`: **`|Γ_a ∩ Γ_b| = n` for all summands `a`, `b`**, the pairs `(a, a)` among them;
* `RNatCell.cell_gradesWithLoop_eq`: **the groups of the grades with a loop at the summands of the refined cut of the
  cell are one group**: `|Γ_a ∩ Γ_b| = |Γ_a| = |Γ_b|`.

Paper: Lemma 15.17(b), Section 15.12, step (5a) (`v v^* = g₀² |Γ_i ∩ Γ_j|` on `J_{ij}`; every pair `(i, j)` occurs,
through the grade zero; so `Γ_i = Γ_j`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric
  SymPlGH.Evaluation.Frames SymPlGH.TwoSorted

attribute [local instance] StrandComponent.positionGroup

/-! ### The Gram before scaling -/

section Cut

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

/-- **The Gram of the product (2) before scaling from the Gram of the product of the comparison code**: if
`ν = d_B k² (J′ ⊗ J′)(2)J′` has `ν ν^* = n J′`, then `J′ (2)^* (J′ ⊗ J′) (2) J′ = (n / (d_B k²)²) J′`. -/
theorem rawGram_of_jMul_gram {n : ℂ} (hn : D.adjoint W.jMul ≫ W.jMul = n • W.jUncutRange) :
    W.jUncutRange ≫ D.adjoint Cr.pairMulRaw ≫ (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫
      W.jUncutRange = (n / ((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2) • W.jUncutRange := by
  set c : ℂ := (W.V.dB : ℂ) * (W.k : ℂ) ^ 2 with hcdef
  have hk : (W.k : ℂ) ≠ 0 := fun h0 => by
    have h1 := W.k_mul
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hc0 : c ≠ 0 := mul_ne_zero (RangeCentre.dB_ne_zero (B := W.V)) (pow_ne_zero 2 hk)
  have hcc : (starRingEnd ℂ) c = c := by
    rw [hcdef, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_ofReal]
  have hraw : D.adjoint ((W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange) ≫
      (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange = (n / c ^ 2) • W.jUncutRange := by
    have e : D.adjoint W.jMul ≫ W.jMul = (c ^ 2) •
        (D.adjoint ((W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange) ≫
          (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange) := by
      unfold CutVacuumCentre.jMul
      rw [LinearMap.map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, smul_smul, hcc]
      congr 1
      rw [hcdef]
      ring
    rw [e] at hn
    rw [← one_smul ℂ (D.adjoint ((W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange) ≫
          (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange),
      ← inv_mul_cancel₀ (pow_ne_zero 2 hc0), mul_smul, hn, smul_smul, div_eq_inv_mul]
  rw [← hraw, D.adjoint_comp, D.adjoint_comp, adjoint_tensorHom', W.jUncutRange_adjoint]
  simp only [Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, W.jUncutRange_idem]

end Cut

/-! ### The common count of two summands -/

section CutFlat

variable {Kk : Type} [Ring Kk] [Algebra ℂ Kk] [StarRing Kk] {Fr : RefFrobenius Kk} {ℓ : Type}
  {Aw : ℓ → BimCat Fr} {R : PositiveRead (BalObj.monoidalDagger Aw)} {Ks : CutStrands R}
  {Cr : CutCrossingsCore Ks} (W : CutVacuumCentre Cr) (laws : Ks.host.FrobeniusLaws) (hstd : Ks.host.FlatStandard)
  (Z : CentralBlocks (hostMatchingCut Ks.host laws hstd))

/-- **The sum of the products of the frame numbers of two summands counts their common grades with a loop**:
`Σ_g ζ_{a,g} ζ_{b,g} = |Γ_a ∩ Γ_b| (d_B k²)⁻²`. -/
theorem sum_frameNumber_mul (a b : Fin Z.r) :
    ∑ g, frameNumber W laws hstd Z a g * frameNumber W laws hstd Z b g =
      ((Finset.univ.filter fun g =>
        LoopSystem.loopSpace Z (hostLoopAlgebra W.hostLoopProj laws hstd) a g ≠ ⊥ ∧
          LoopSystem.loopSpace Z (hostLoopAlgebra W.hostLoopProj laws hstd) b g ≠ ⊥).card : ℂ) *
        ((supportScale W : ℂ))⁻¹ ^ 2 := by
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases ha : LoopSystem.loopSpace Z (hostLoopAlgebra W.hostLoopProj laws hstd) a g = ⊥
  · simp [frameNumber_of_bot W laws hstd Z ha, ha]
  · by_cases hb : LoopSystem.loopSpace Z (hostLoopAlgebra W.hostLoopProj laws hstd) b g = ⊥
    · simp [frameNumber_of_bot W laws hstd Z hb, hb]
    · simp [frameNumber_of_ne_bot W laws hstd Z ha, frameNumber_of_ne_bot W laws hstd Z hb, ha, hb, sq]

/-- **The common count of two summands is the number of the comparison code**: at a cut whose total-zero pairs pass
every object, with `ν ν^* = n J′`, the closed arrows natural for both strands being scalars, for two summands whose
block units are the values of states of grade zero natural for both strands and passed literally by the host,
`|Γ_a ∩ Γ_b| = n`. -/
theorem card_inter_eq_of_gram (hP : Cr.PairsPass)
    (hscal : ∀ z : 𝟙_ (BalObj Aw) ⟶ 𝟙_ (BalObj Aw), (∀ s, (Cr.Xs s).Natural z) → ∃ t : ℂ, z = t • 𝟙 _)
    (hblock : ∀ b, Z.p b ∈ hostLoopAlgebra W.hostLoopProj laws hstd) {a b : Fin Z.r}
    (hsa : BlockSplitsNatural W laws hstd Z a) (hsb : BlockSplitsNatural W laws hstd Z b)
    {ca cb : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj}
    (hca : Z.p a = (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host ca) :
      Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ))
    (hcb : Z.p b = (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host cb) :
      Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ))
    (hna : ∀ s, (Cr.Xs s).Natural ca) (hnb : ∀ s, (Cr.Xs s).Natural cb)
    (hla : ca ≫ (W.piece 0).loopProjH = ca) (hlb : cb ≫ (W.piece 0).loopProjH = cb)
    (hpa : (λ_ Ks.hostObj).inv ≫ (ca ▷ Ks.hostObj) ≫ Cr.hostCable = (ρ_ Ks.hostObj).inv ≫ (Ks.hostObj ◁ ca))
    (hpb : (λ_ Ks.hostObj).inv ≫ (cb ▷ Ks.hostObj) ≫ Cr.hostCable = (ρ_ Ks.hostObj).inv ≫ (Ks.hostObj ◁ cb))
    {n : ℂ} (hn : (BalObj.monoidalDagger Aw).adjoint W.jMul ≫ W.jMul = n • W.jUncutRange) :
    ((Finset.univ.filter fun g =>
        LoopSystem.loopSpace Z (hostLoopAlgebra W.hostLoopProj laws hstd) a g ≠ ⊥ ∧
          LoopSystem.loopSpace Z (hostLoopAlgebra W.hostLoopProj laws hstd) b g ≠ ⊥).card : ℂ) = n := by
  have hnz : ∀ {x : Fin Z.r} {c : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj},
      Z.p x = (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c) :
        Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ) → c ≠ 0 := by
    intro x c hc h0
    apply Z.ne_zero x
    have hv : hostStateVec Ks.host c = 0 := by
      subst h0
      simp only [hostStateVec]
      exact Matrix.zero_mul _
    rw [hc, hv]
    have e1 := leftAction_smul (m := hostFlatMul Ks.host) (0 : ℂ) (0 : Matrix Ks.host.H.bo.bim.ι Unit ℂ)
    simp only [zero_smul] at e1
    exact e1
  have hne := pairState₂_ne_zero hscal hna hnb (hnz hca) (hnz hcb)
  have hgram := rawGram_of_jMul_gram W hn
  have h := gram_eq_sum_mul hP hla hlb hne _ _
    (support_frame_state W laws hstd Z hblock hsa hca (W.loop_zero_vac hla) hpa)
    (support_frame_state W laws hstd Z hblock hsb hcb (W.loop_zero_vac hlb) hpb) hgram
  have h' : n / ((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2 =
      ∑ g, frameNumber W laws hstd Z a g * frameNumber W laws hstd Z b g := h
  rw [sum_frameNumber_mul W laws hstd Z a b, ← supportScale_coe W] at h'
  have hw0 : ((supportScale W : ℂ)) ≠ 0 := by exact_mod_cast (supportScale_pos W).ne'
  set N : ℂ := ((Finset.univ.filter fun g =>
      LoopSystem.loopSpace Z (hostLoopAlgebra W.hostLoopProj laws hstd) a g ≠ ⊥ ∧
        LoopSystem.loopSpace Z (hostLoopAlgebra W.hostLoopProj laws hstd) b g ≠ ⊥).card : ℂ) with hN
  calc N = N * ((supportScale W : ℂ))⁻¹ ^ 2 * ((supportScale W : ℂ)) ^ 2 := by field_simp
    _ = n / ((supportScale W : ℂ)) ^ 2 * ((supportScale W : ℂ)) ^ 2 := by rw [h']
    _ = n := by field_simp

end CutFlat

/-- **Two finite sets whose intersection has the size of each are equal.** -/
theorem filter_eq_of_card_inter {α : Type} [Fintype α] {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : (Finset.univ.filter fun x => P x ∧ Q x).card = (Finset.univ.filter P).card)
    (hQ : (Finset.univ.filter fun x => P x ∧ Q x).card = (Finset.univ.filter Q).card) (x : α) : P x ↔ Q x := by
  have sP : (Finset.univ.filter fun x => P x ∧ Q x) ⊆ Finset.univ.filter P := fun y hy => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy.1
  have sQ : (Finset.univ.filter fun x => P x ∧ Q x) ⊆ Finset.univ.filter Q := fun y hy => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy.2
  have eP := Finset.eq_of_subset_of_card_le sP hP.symm.le
  have eQ := Finset.eq_of_subset_of_card_le sQ hQ.symm.le
  constructor
  · intro hx
    have : x ∈ Finset.univ.filter P := by simp [hx]
    rw [← eP] at this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.2
  · intro hx
    have : x ∈ Finset.univ.filter Q := by simp [hx]
    rw [← eQ] at this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.1

/-- **Predicates whose pairwise common counts are one number are equal**: if `|{x : P_i x ∧ P_j x}| = n` for all
`i`, `j`, then `P_i = P_j`. -/
theorem iff_of_card_inter_const {α ι : Type} [Fintype α] (P : ι → α → Prop) [∀ i, DecidablePred (P i)] {n : ℂ}
    (h : ∀ i j, ((Finset.univ.filter fun x => P i x ∧ P j x).card : ℂ) = n) (i j : ι) (x : α) :
    P i x ↔ P j x := by
  have hd : ∀ k, (Finset.univ.filter fun x => P k x ∧ P k x) = Finset.univ.filter (P k) := fun k => by
    ext y; simp
  have e1 : (Finset.univ.filter fun x => P i x ∧ P j x).card = (Finset.univ.filter (P i)).card := by
    have := (h i j).trans (h i i).symm
    rw [hd i] at this
    exact_mod_cast this
  have e2 : (Finset.univ.filter fun x => P i x ∧ P j x).card = (Finset.univ.filter (P j)).card := by
    have := (h i j).trans (h j j).symm
    rw [hd j] at this
    exact_mod_cast this
  exact filter_eq_of_card_inter e1 e2 x

/-! ### At the cell -/

namespace RNatCell

open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  (I : Refinement Yc.jFineCut) {nc : ℕ}
  (c : Fin nc → (𝟙_ (BalObj (openedLetters I.Dl)) ⟶ (FineCut.carriedStrands I.hB).hostObj))
  (hnat : ∀ i, NaturalStateC (I.cut nc c).Cr (c i))
  (hvac : ∀ i, vacF (I.cut nc c).W * hostStateVec (I.cut nc c).Ks.host (c i) =
    hostStateVec (I.cut nc c).Ks.host (c i))
  (hloop : ∀ i, loopF (I.cut nc c).W * hostStateVec (I.cut nc c).Ks.host (c i) =
    hostStateVec (I.cut nc c).Ks.host (c i))
  (hvv : ∀ i j, frobeniusLeftAction (hostFlatMul (I.cut nc c).Ks.host) (hostStateVec (I.cut nc c).Ks.host (c i)) *
      frobeniusLeftAction (hostFlatMul (I.cut nc c).Ks.host) (hostStateVec (I.cut nc c).Ks.host (c j)) =
    if i = j then frobeniusLeftAction (hostFlatMul (I.cut nc c).Ks.host) (hostStateVec (I.cut nc c).Ks.host (c i))
    else 0)
  (hv1 : ∑ i, frobeniusLeftAction (hostFlatMul (I.cut nc c).Ks.host) (hostStateVec (I.cut nc c).Ks.host (c i)) = 1)
  (hscal : ClosedScalarC (I.cut nc c).Cr) (hlines : CentreLinesC (I.cut nc c).W c)
  (hpass : ∀ i, (λ_ (I.cut nc c).Ks.hostObj).inv ≫ (c i ▷ (I.cut nc c).Ks.hostObj) ≫ (I.cut nc c).Cr.hostCable =
    (ρ_ (I.cut nc c).Ks.hostObj).inv ≫ ((I.cut nc c).Ks.hostObj ◁ c i))

include hpass in
/-- **The common count of two summands of the refined cut of the cell is the number of the comparison code**
(Lemma 15.17(b), step (5a)): `|Γ_a ∩ Γ_b| = n` for all block units `p_a`, `p_b`. -/
theorem cell_card_inter (a b : Fin (refinedBlocks (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines).r) :
    ((Finset.univ.filter fun g =>
        LoopSystem.loopSpace (refinedBlocks (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines)
          (I.cut nc c).loopAlg a g ≠ ⊥ ∧
        LoopSystem.loopSpace (refinedBlocks (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines)
          (I.cut nc c).loopAlg b g ≠ ⊥).card : ℂ) = (Yc.jCutLawInputsOf.n : ℂ) := by
  obtain ⟨i, hi, -⟩ := refinedBlocks_p (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines a
  obtain ⟨j, hj, -⟩ := refinedBlocks_p (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines b
  have hn := refined_jGram_of_eq Yc I.hB I.hmin (I.cut nc c).W rfl HEq.rfl HEq.rfl
  exact card_inter_eq_of_gram (I.cut nc c).W (I.cut nc c).hostLaws (I.cut nc c).hostStd
    (refinedBlocks (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines)
    (FineCut.carriedCrossings_pairsPass I.hB I.hmin) hscal
    (refinedBlocks_mem_loop (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines)
    (fun s hs hf hid => refinedBlocks_splitNatural (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines a s hs hf hid)
    (fun s hs hf hid => refinedBlocks_splitNatural (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines b s hs hf hid)
    hi hj (hnat i) (hnat j)
    (state_piece_zero_of_flat (I.cut nc c).W (hvac i) (hloop i))
    (state_piece_zero_of_flat (I.cut nc c).W (hvac j) (hloop j)) (hpass i) (hpass j) hn

include hpass in
/-- **The groups of the grades with a loop at the summands of the refined cut of the cell are one group**
(Lemma 15.17(b), step (5a)): every pair of summands occurs, and the Gram on the pair over `(a, b)` is one number,
so `|Γ_a ∩ Γ_b| = |Γ_a| = |Γ_b|` and `Γ_a = Γ_b`. -/
theorem cell_gradesWithLoop_eq (a b : Fin (refinedBlocks (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines).r) :
    gradesWithLoopFull (refinedBlocks_mem_loop (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines)
        (cell_fullLoops Yc I c hnat hvac hloop hvv hv1 hscal hlines) a =
      gradesWithLoopFull (refinedBlocks_mem_loop (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines)
        (cell_fullLoops Yc I c hnat hvac hloop hvv hv1 hscal hlines) b := by
  ext g
  exact iff_of_card_inter_const (fun a g => LoopSystem.loopSpace
      (refinedBlocks (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines) (I.cut nc c).loopAlg a g ≠ ⊥)
    (fun a b => cell_card_inter Yc I c hnat hvac hloop hvv hv1 hscal hlines hpass a b) a b g

end RNatCell

end SymPlGH.Paper.Section15

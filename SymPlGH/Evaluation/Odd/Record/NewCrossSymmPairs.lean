module

public import SymPlGH.Evaluation.Odd.Record.NewCrossSymmCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeSquares

/-!
# The symmetry of the crossings of two realized codes from their reading on two pairs of points (Lemma 15.17)

Section 15 (the relative crossing of Lemma 15.16 between `X¹` and `Y²`, transported with the reversed order
on the output, is an actual ordinary crossing whose square with the reverse is the identity; the base change on free
words), Lemma 15.16.

For a code realized on the word of a list, its crossing through the word of a second code cut by its projection at
the input and the output (`RealizedCode.projCut`) is read, in the coordinates of a passive word, as the cut opened cable
with the projection of the code read on its range at both ends (`RealizedCode.projCut_read_passive`); so that cut
opened cable is the crossing placed at the first pair of the free openings (`projCable_eq_place`). The base change of
the first code through the second, followed by the inverse of the base change of the second through the first, is
the passage of the pins through the pins (`passivePsi_mul_passivePhi`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

section Abstract

variable {A U X Y : Type} [Fintype A] [DecidableEq A] [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

/-- A map of the passing object at the output of a successive passage is a map at the output of the second. -/
theorem one_kron_mul_successive (l : Matrix (X × U) (U × X) ℂ) (r : Matrix (Y × U) (U × Y) ℂ) (E : Matrix U U ℂ) :
    ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ E) * successiveCarrierPassage l r =
      successiveCarrierPassage l (((1 : Matrix Y Y ℂ) ⊗ₖ E) * r) := by
  ext ⟨⟨x₁, y₁⟩, u₁⟩ ⟨u₀, x₀, y₀⟩
  simp only [Matrix.mul_apply, successiveCarrierPassage_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Maps of the passing object natural for the first passage move into the second.** -/
theorem kron_conj_successive (l : Matrix (X × U) (U × X) ℂ) (r : Matrix (Y × U) (U × Y) ℂ) (E F : Matrix U U ℂ)
    (hl : l * (F ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ F) * l) :
    ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ E) * successiveCarrierPassage l r * (F ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) =
      successiveCarrierPassage l (((1 : Matrix Y Y ℂ) ⊗ₖ E) * r * (F ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  rw [one_kron_mul_successive, successiveCarrierPassage_mul_kron, hl, successiveCarrierPassage_kron_mul]

/-- A product with a matrix reindexed on its columns is the reindexed product. -/
theorem mul_submatrix_cols {l m o : Type} (M : Matrix l X ℂ) (N : Matrix X m ℂ) (f : o → m) :
    M * N.submatrix id f = (M * N).submatrix id f := by
  ext i j
  simp [Matrix.mul_apply]

end Abstract

/-- **The crossing of a realized code through a tree of letters cut by its projection**: the projection at the input,
the cut crossing, and the projection at the output. -/
def RealizedCode.projCut {R : OnePairRead S} {O : OpenedCode S} (X : RealizedCode R O) (x : WireTree) :
    R.wire X.l ⊗ R.evalTree x ⟶ R.evalTree x ⊗ R.wire X.l :=
  (X.proj ▷ R.evalTree x) ≫ X.cutCab x ≫ (R.evalTree x ◁ X.proj)

/-- The projected cut of a realized code at a wire tree is a one-pair action. -/
theorem RealizedCode.projCut_act {R : OnePairRead S} {O : OpenedCode S} (X : RealizedCode R O) (x : WireTree) :
    R.act (X.projCut x) :=
  R.act_comp (R.act_whiskerRight X.proj_act _) (R.act_comp (X.cutCab_act x) (R.act_whiskerLeft _ X.proj_act))

namespace OnePairRead

variable (R : OnePairRead S)

/-- **A map of the second factor beside a word, in coordinates of the two words**: the map read after the points of
the pair pass the word, and passed back. -/
theorem read_whiskerLeft_coords (Z : R.𝒜) {U U' : R.𝒜} {f : U ⟶ U'} (hf : R.act f) {Wz Wu Wu' : Type} [Fintype Wz]
    [DecidableEq Wz] [Fintype Wu] [DecidableEq Wu] [Fintype Wu'] [DecidableEq Wu'] (eZ : R.idx Z ≃ Wz)
    (eU : R.idx U ≃ Wu) (eU' : R.idx U' ≃ Wu') :
    (R.read (Z ◁ f)).submatrix (Prod.map id ((R.tensorEquiv Z U').trans (eZ.prodCongr eU')).symm)
        (Prod.map id ((R.tensorEquiv Z U).trans (eZ.prodCongr eU)).symm) =
      (Fine.passInMat (R.passIn eZ) Wu')ᴴ *
        ((1 : Matrix Wz Wz ℂ) ⊗ₖ (R.read f).submatrix (Prod.map id eU'.symm) (Prod.map id eU.symm)) *
        Fine.passInMat (R.passIn eZ) Wu := by
  rw [R.read_whiskerLeft Z hf, Matrix.submatrix_submatrix]
  unfold Fine.ltensorMat
  rw [submatrix_mul_mul_equiv _ _ _ _ (eZ.prodCongr ((Equiv.refl _).prodCongr eU')).symm
    (eZ.prodCongr ((Equiv.refl _).prodCongr eU)).symm]
  congr 1
  · congr 1
    · rw [← Matrix.conjTranspose_submatrix]
      congr 1
      ext ⟨z, a, u⟩ ⟨a', z', u'⟩
      simp [Fine.passInMat, OnePairRead.passIn, Matrix.one_apply, eU'.symm.injective.eq_iff]
    · ext ⟨z, a, u⟩ ⟨z', a', u'⟩
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, eZ.symm.injective.eq_iff]
  · ext ⟨z, a, u⟩ ⟨a', z', u'⟩
    simp [Fine.passInMat, OnePairRead.passIn, Matrix.one_apply, eU.symm.injective.eq_iff]

end OnePairRead

/-- **The crossing cut by the projection read at the pair in the coordinates of a passive word**: the read cable with
the range of the code at its input and the projection of the code read on its range at both ends. -/
theorem RealizedCode.projCut_read_passive {R : OnePairRead S} {Os : OpenedCode S} (Xs : RealizedCode R Os)
    (T : PassiveWord S) (L : Matrix (T.W × openedIdx S Os.word) (openedIdx S Os.word × T.W) ℂ)
    (hT : treeCable (fun b => Os.letterPassA (wireDLetter period b)) T.tree =
      L.submatrix (Prod.map T.ξ id) (Prod.map id T.ξ)) :
    (R.read (Xs.projCut T.tree)).submatrix
        (Prod.map id ((R.tensorEquiv (R.evalTree T.tree) (R.wire Xs.l)).trans
          ((T.coord R).prodCongr (wireWordCoords R Xs.l Xs.word))).symm)
        (Prod.map id ((R.tensorEquiv (R.wire Xs.l) (R.evalTree T.tree)).trans
          ((wireWordCoords R Xs.l Xs.word).prodCongr (T.coord R))).symm) =
      ((Fine.passInMat (pairPassage T.carrier) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word))ᴴ *
        (((1 : Matrix T.W T.W ℂ) ⊗ₖ (Os.emb * Os.code.P * Os.embᴴ)) *
          (L * ((Os.emb * Os.embᴴ) ⊗ₖ (1 : Matrix T.W T.W ℂ))) *
          ((Os.emb * Os.code.P * Os.embᴴ) ⊗ₖ (1 : Matrix T.W T.W ℂ)))).submatrix id
        (fun p : oneSlotPt S × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word × T.W) =>
          ((p.1, p.2.1), p.2.2)) := by
  set eT := (R.tensorEquiv (R.evalTree T.tree) (R.wire Xs.l)).trans
    ((T.coord R).prodCongr (wireWordCoords R Xs.l Xs.word)) with heT
  set eS := (R.tensorEquiv (R.wire Xs.l) (R.evalTree T.tree)).trans
    ((wireWordCoords R Xs.l Xs.word).prodCongr (T.coord R)) with heS
  have hr : R.read (Xs.projCut T.tree) = R.read (R.evalTree T.tree ◁ Xs.proj) * R.read (Xs.cutCab T.tree) *
      R.read (Xs.proj ▷ R.evalTree T.tree) := by
    unfold RealizedCode.projCut
    rw [R.read_comp (R.act_whiskerRight Xs.proj_act _) (R.act_comp (Xs.cutCab_act _)
      (R.act_whiskerLeft _ Xs.proj_act)), R.read_comp (Xs.cutCab_act _) (R.act_whiskerLeft _ Xs.proj_act)]
  have h1 : (R.read (R.evalTree T.tree ◁ Xs.proj)).submatrix (Prod.map id eT.symm) (Prod.map id eT.symm) =
      (Fine.passInMat (pairPassage T.carrier) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word))ᴴ *
        ((1 : Matrix T.W T.W ℂ) ⊗ₖ (Os.emb * Os.code.P * Os.embᴴ)) *
        Fine.passInMat (pairPassage T.carrier) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word) := by
    have h := R.read_whiskerLeft_coords (R.evalTree T.tree) Xs.proj_act (T.coord R) (wireWordCoords R Xs.l Xs.word)
      (wireWordCoords R Xs.l Xs.word)
    rw [T.pass_eq R, ← Xs.proj_read] at h
    exact h
  have h2 := Xs.cutCab_read_passive T L hT
  have h3 : (R.read (Xs.proj ▷ R.evalTree T.tree)).submatrix (Prod.map id eS.symm) (Prod.map id eS.symm) =
      ((Os.emb * Os.code.P * Os.embᴴ) ⊗ₖ (1 : Matrix T.W T.W ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm := by
    rw [R.read_whiskerRight Xs.proj_act, Xs.proj_read]
    ext ⟨a, w, t⟩ ⟨a', w', t'⟩
    simp [eS, Fine.rtensorMat, Matrix.kroneckerMap_apply, Matrix.one_apply, (T.coord R).symm.injective.eq_iff]
  rw [hr, submatrix_mul_mul_equiv _ _ _ _ ((Equiv.refl (oneSlotPt S)).prodCongr eT.symm)
    ((Equiv.refl (oneSlotPt S)).prodCongr eS.symm)]
  simp only [coe_equiv_prodCongr, Equiv.coe_refl]
  rw [h1, h2, h3]
  have hf : (fun p : oneSlotPt S × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word × T.W) =>
      ((p.1, p.2.1), p.2.2)) = ⇑(Equiv.prodAssoc (oneSlotPt S)
        (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word) T.W).symm := rfl
  have hu := Fine.passInMat_mul_adj (pairPassage T.carrier)
    (Y := WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word) (pairPassage_unitary T.carrier).2
  rw [hf, mul_submatrix_cols, Matrix.submatrix_mul_equiv]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Fine.passInMat (pairPassage T.carrier) _), hu, Matrix.one_mul]


/-- **The word of a code as a passive word**, reducible to its tree of letters, its coordinates and the carrier of its
word. -/
abbrev codeWordPassive (O : OpenedCode S) (l : List Bool) (h : O.word = wireKept period l) : PassiveWord S where
  tree := WireTree.ofList l
  W := WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word
  ξ := treeWordEquiv (q := q) l h
  carrier := oldWordCarrier S O.word
  wireTreePass_eq := wireTreePass_word S l h

/-- The cut opened cable of a code through the word of a second code, with the projection of the code read on its range
at both ends, in the opened coordinates. -/
theorem cutCable_proj_eq {Os Ot : OpenedCode S} :
    ((1 : Matrix (openedIdx S Ot.word) (openedIdx S Ot.word) ℂ) ⊗ₖ (Os.emb * Os.code.P * Os.embᴴ)) *
        Os.cutCable Ot.word *
        ((Os.emb * Os.code.P * Os.embᴴ) ⊗ₖ (1 : Matrix (openedIdx S Ot.word) (openedIdx S Ot.word) ℂ)) =
      successiveCarrierPassage (pairPassage (oldCarrier S Os.word))ᴴ
        (((1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word)
          (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word) ℂ) ⊗ₖ (Os.emb * Os.code.P * Os.embᴴ)) *
          (listCable Os.letterPassA Ot.word * ((Os.emb * Os.embᴴ) ⊗ₖ
            (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word)
              (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word) ℂ))) *
          ((Os.emb * Os.code.P * Os.embᴴ) ⊗ₖ (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q)
            Ot.word) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word) ℂ))) := by
  have hc : Os.cutCable Ot.word = successiveCarrierPassage (pairPassage (oldCarrier S Os.word))ᴴ
      (listCable Os.letterPassA Ot.word * ((Os.emb * Os.embᴴ) ⊗ₖ
        (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word)
          (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word) ℂ))) := by
    rw [← Os.openedCable_cut_eq, oldCables_adjoint]
  have hn := pairPassage_natural Os.oldP
  have hl : (pairPassage (oldCarrier S Os.word))ᴴ *
      ((Os.emb * Os.code.P * Os.embᴴ) ⊗ₖ (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ)) =
      ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ (Os.emb * Os.code.P * Os.embᴴ)) *
        (pairPassage (oldCarrier S Os.word))ᴴ := by
    have e := congrArg Matrix.conjTranspose hn
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Os.projRange_herm] at e
    exact e.symm
  rw [hc]
  exact kron_conj_successive _ _ _ _ hl

/-- The cable of the code of a passive word through it, with the projections at both ends, is natural for the outer
codes. -/
theorem projCable_hom (Os Ot : OpenedCode S) :
    CodeFamily.Carrier.Hom ((oldCarrier S Os.word).tensor (oldWordCarrier S Ot.word))
      ((oldWordCarrier S Ot.word).tensor (oldCarrier S Os.word))
      (((1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word)
          (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word) ℂ) ⊗ₖ (Os.emb * Os.code.P * Os.embᴴ)) *
          (listCable Os.letterPassA Ot.word * ((Os.emb * Os.embᴴ) ⊗ₖ
            (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word)
              (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word) ℂ))) *
          ((Os.emb * Os.code.P * Os.embᴴ) ⊗ₖ (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q)
            Ot.word) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word) ℂ))) := by
  have h0 := (Os.oldE.kron (CodeFamily.Carrier.Hom.id (oldWordCarrier S Ot.word))).comp (letterCable_hom Os Ot)
  have h1 := ((Os.oldP.kron (CodeFamily.Carrier.Hom.id (oldWordCarrier S Ot.word))).comp h0).comp
    ((CodeFamily.Carrier.Hom.id (oldWordCarrier S Ot.word)).kron Os.oldP)
  simpa only [Matrix.mul_assoc] using h1

/-- **The cut opened cable with the projections at both ends is the crossing cut by the projection placed at the first
pair** (Lemma 15.17, proofs of (a) and (b)). -/
theorem projCable_eq_place {R : OnePairRead S} (Kp : KPairRead R) {Os Ot : OpenedCode S} (Xs : RealizedCode R Os)
    (Xt : RealizedCode R Ot) :
    ((1 : Matrix (openedIdx S Ot.word) (openedIdx S Ot.word) ℂ) ⊗ₖ (Os.emb * Os.code.P * Os.embᴴ)) *
        Os.cutCable Ot.word *
        ((Os.emb * Os.code.P * Os.embᴴ) ⊗ₖ (1 : Matrix (openedIdx S Ot.word) (openedIdx S Ot.word) ℂ)) =
      (passivePhi Kp Xs (codeWordPassive Ot Xt.l Xt.word))ᴴ *
        Kp.read (Kp.place (Xs.projCut (codeWordPassive Ot Xt.l Xt.word).tree)) *
        passivePsi Kp Xs (codeWordPassive Ot Xt.l Xt.word) := by
  rw [cutCable_proj_eq]
  exact passive_cable_of_read Kp Xs (codeWordPassive Ot Xt.l Xt.word) (Xs.projCut_act _) _ (projCable_hom Os Ot)
    (Xs.projCut_read_passive _ _ (treeCable_word Os.letterPassA _ (fun _ => rfl) Xt.l Xt.word))

/-- **The crossing cut by the projection is natural for the outer codes passing the pins and the word.** -/
theorem projCut_pinWordPass {R : OnePairRead S} {Os Ot : OpenedCode S} (Xs : RealizedCode R Os)
    (Xt : RealizedCode R Ot) :
    R.pinWordPass (R.wire Xt.l ⊗ R.wire Xs.l) *
        ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ R.read (Xs.projCut (WireTree.ofList Xt.l))) =
      (R.read (Xs.projCut (WireTree.ofList Xt.l)) ⊗ₖ (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ)) *
        R.pinWordPass (R.wire Xs.l ⊗ R.wire Xt.l) :=
  Xs.pinWordPass_of_read (codeWordPassive Ot Xt.l Xt.word) _ (projCable_hom Os Ot)
    (Xs.projCut_read_passive _ _ (treeCable_word Os.letterPassA _ (fun _ => rfl) Xt.l Xt.word))

section Abstract

variable {A Ws Wt : Type} [Fintype A] [DecidableEq A] [Fintype Ws] [DecidableEq Ws] [Fintype Wt] [DecidableEq Wt]

/-- **The base change followed by the inverse of the reverse base change is the passage of the pins through the
pins**: the second pins moved back across the first word, then forward across the pins and the first word. -/
theorem pinChange_mul_pinsBack (cS : Matrix (Ws × A) (A × Ws) ℂ) (κ : Matrix (A × A) (A × A) ℂ)
    (hcS : cSᴴ * cS = 1) :
    pinChange (Wt := Wt) cS * (pinsBack (Ws := Wt) (successiveCarrierPassage κ cS))ᴴ =
      κ ⊗ₖ (1 : Matrix (Ws × Wt) (Ws × Wt) ℂ) := by
  ext ⟨⟨a₁, a₂⟩, w, t⟩ ⟨⟨d₁, d₂⟩, v, t'⟩
  simp only [pinChange, pinsBack, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.submatrix_apply, successiveCarrierPassage_apply, Fintype.sum_prod_type,
    star_star, star_mul', star_sum]
  have e : ∀ h, (∑ x₁, ∑ x₂, star (cS (x₁, x₂) (a₂, w)) * cS (x₁, x₂) (h, v)) =
      if (a₂, w) = (h, v) then 1 else 0 := fun h => by
    have := congrFun (congrFun hcS (a₂, w)) (h, v)
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using this
  rw [Finset.sum_eq_single a₁ (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
  simp only [ite_true, one_mul, apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, Prod.mk.injEq]
  by_cases ht : t' = t
  · subst ht
    simp only [ite_true, and_true]
    have e2 : (∑ x₁, ∑ x₂, star (cS (x₁, x₂) (a₂, w)) * ∑ h, κ (a₁, h) (d₁, d₂) * cS (x₁, x₂) (h, v)) =
        ∑ h, κ (a₁, h) (d₁, d₂) * ∑ x₁, ∑ x₂, star (cS (x₁, x₂) (a₂, w)) * cS (x₁, x₂) (h, v) := by
      simp only [Finset.mul_sum]
      calc _ = ∑ x₁, ∑ h, ∑ x₂, star (cS (x₁, x₂) (a₂, w)) * (κ (a₁, h) (d₁, d₂) * cS (x₁, x₂) (h, v)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ h, ∑ x₁, ∑ x₂, star (cS (x₁, x₂) (a₂, w)) * (κ (a₁, h) (d₁, d₂) * cS (x₁, x₂) (h, v)) :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            ring
    rw [e2]
    simp only [e, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
    by_cases hw : w = v <;> simp [hw]
  · have ht' : ¬ t = t' := fun h => ht h.symm
    simp [ht']

end Abstract

/-- **The base change of the first code through the word of the second, followed by the inverse of the base change of
the second through the word of the first, is the passage of the pins through the pins** (Lemma 15.17 of (b): the
two crossings sit at the two pairs). -/
theorem passivePsi_mul_passivePhi {R : OnePairRead S} {Os Ot : OpenedCode S} (Xs : RealizedCode R Os)
    (Xt : RealizedCode R Ot) :
    passivePsi R.twoPairRead Xs (codeWordPassive Ot Xt.l Xt.word) *
        (passivePhi R.twoPairRead Xt (codeWordPassive Os Xs.l Xs.word))ᴴ =
      pairPassage (pinCarrier S) ⊗ₖ
        (1 : Matrix (R.idx (R.wire Xs.l ⊗ R.wire Xt.l)) (R.idx (R.wire Xs.l ⊗ R.wire Xt.l)) ℂ) := by
  unfold passivePsi passivePhi
  rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
  rw [pairPassage_carrierTensor (pinCarrier S) (oldWordCarrier S Os.word),
    pinChange_mul_pinsBack _ _ (pairPassage_unitary _).1]
  ext ⟨⟨a, b⟩, x⟩ ⟨⟨c, d⟩, y⟩
  simp only [KPairRead.tensorCoord, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, id, Prod.mk.injEq]
  have hinj := ((R.tensorEquiv (R.wire Xs.l) (R.wire Xt.l)).trans
    ((wireWordCoords R Xs.l Xs.word).prodCongr (wireWordCoords R Xt.l Xt.word))).injective
  have c1 : (codeWordPassive Ot Xt.l Xt.word).coord R = wireWordCoords R Xt.l Xt.word := rfl
  have c2 : (codeWordPassive Os Xs.l Xs.word).coord R = wireWordCoords R Xs.l Xs.word := rfl
  rw [c1, c2]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hinj h1) h2
  · subst h2
    exact absurd rfl h1
  · rfl

section Assoc

variable {I₁ I₂ I₃ I₄ I₅ I₆ I₇ I₈ : Type} [Fintype I₁] [Fintype I₂] [Fintype I₃] [Fintype I₄] [Fintype I₅]
  [Fintype I₆] [Fintype I₇] [Fintype I₈]

/-- Two projections split into two factors each, around two maps. -/
theorem split_proj_five {q₁ : Matrix I₁ I₁ ℂ} {q₂ : Matrix I₁ I₁ ℂ} {C : Matrix I₁ I₂ ℂ} {q₃ q₄ : Matrix I₂ I₂ ℂ}
    {Dm : Matrix I₂ I₁ ℂ} : q₁ * q₂ * C * (q₃ * q₄) * Dm * (q₁ * q₂) = q₁ * (q₂ * C * q₃) * (q₄ * Dm * q₁) * q₂ := by
  simp only [Matrix.mul_assoc]

/-- Two maps conjugated into a reading, with the conjugations meeting in between. -/
theorem conj_cables_meet {a : Matrix I₁ I₁ ℂ} {Φ : Matrix I₃ I₁ ℂ} {K₁ : Matrix I₃ I₄ ℂ} {Ψ₁ : Matrix I₄ I₂ ℂ}
    {Φ₂ : Matrix I₅ I₂ ℂ} {K₂ : Matrix I₅ I₆ ℂ} {Ψ₂ : Matrix I₆ I₁ ℂ} {d : Matrix I₁ I₁ ℂ} {Kb' : Matrix I₃ I₃ ℂ}
    {Kb : Matrix I₆ I₆ ℂ} {G : Matrix I₄ I₅ ℂ} (ha : a * Φᴴ = Φᴴ * Kb') (hd : Ψ₂ * d = Kb * Ψ₂)
    (hG : Ψ₁ * Φ₂ᴴ = G) :
    a * (Φᴴ * K₁ * Ψ₁) * (Φ₂ᴴ * K₂ * Ψ₂) * d = Φᴴ * (Kb' * K₁ * G * K₂ * Kb) * Ψ₂ := by
  calc a * (Φᴴ * K₁ * Ψ₁) * (Φ₂ᴴ * K₂ * Ψ₂) * d = (a * Φᴴ) * K₁ * (Ψ₁ * Φ₂ᴴ) * K₂ * (Ψ₂ * d) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [ha, hG, hd]; simp only [Matrix.mul_assoc]

end Assoc

/-- The passage of the pins through the pins beside a word is an involution. -/
theorem pinPass_kron_mul_self {Z : Type} [Fintype Z] [DecidableEq Z] :
    (pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix Z Z ℂ)) * (pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix Z Z ℂ)) = 1 := by
  rw [← Matrix.mul_kronecker_mul, pairPassage_pin_mul_self, Matrix.one_mul, Matrix.one_kronecker_one]

/-- **(Section 15) for two realized codes in opened coordinates from their reading on two pairs of
points** (Lemma 15.17):
when the crossings of the two codes, each cut by its projection, read on two pairs of points with the passage of the
pins through the pins between them, cut by the projections of the codes beside each other, give those projections,
the two cut opened cables one after the other with the projections of the codes read on their ranges at the input,
between them and at the output fix those projections. -/
theorem cutCable_symm_of_pairs {R : OnePairRead S} {Os Ot : OpenedCode S} (Xs : RealizedCode R Os)
    (Xt : RealizedCode R Ot) (hpass : ∀ Z : R.𝒜, (R.pass Z)ᴴ * R.pass Z = 1 ∧ R.pass Z * (R.pass Z)ᴴ = 1)
    (h : Fine.SecondPair.pairLift (F := S.outer) (R.read (Xt.proj ▷ R.wire Xs.l)) *
        ((pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix (R.idx (R.wire Xt.l ⊗ R.wire Xs.l))
          (R.idx (R.wire Xt.l ⊗ R.wire Xs.l)) ℂ)) *
          Fine.SecondPair.pairLift (F := S.outer) (R.read (Xs.projCut (WireTree.ofList Xt.l))) *
          (pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix (R.idx (R.wire Xs.l ⊗ R.wire Xt.l))
            (R.idx (R.wire Xs.l ⊗ R.wire Xt.l)) ℂ))) *
        Fine.SecondPair.pairLift (F := S.outer) (R.read (Xt.projCut (WireTree.ofList Xs.l))) *
        ((pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix (R.idx (R.wire Xt.l ⊗ R.wire Xs.l))
          (R.idx (R.wire Xt.l ⊗ R.wire Xs.l)) ℂ)) *
          Fine.SecondPair.pairLift (F := S.outer) (R.read (R.wire Xt.l ◁ Xs.proj)) *
          (pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix (R.idx (R.wire Xt.l ⊗ R.wire Xs.l))
            (R.idx (R.wire Xt.l ⊗ R.wire Xs.l)) ℂ))) =
      Fine.SecondPair.pairLift (F := S.outer) (R.read (Xt.proj ▷ R.wire Xs.l)) *
        ((pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix (R.idx (R.wire Xt.l ⊗ R.wire Xs.l))
          (R.idx (R.wire Xt.l ⊗ R.wire Xs.l)) ℂ)) *
          Fine.SecondPair.pairLift (F := S.outer) (R.read (R.wire Xt.l ◁ Xs.proj)) *
          (pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix (R.idx (R.wire Xt.l ⊗ R.wire Xs.l))
            (R.idx (R.wire Xt.l ⊗ R.wire Xs.l)) ℂ)))) :
    ((Ot.emb * Ot.code.P * Ot.embᴴ) ⊗ₖ (Os.emb * Os.code.P * Os.embᴴ)) * Os.cutCable Ot.word *
        ((Os.emb * Os.code.P * Os.embᴴ) ⊗ₖ (Ot.emb * Ot.code.P * Ot.embᴴ)) * Ot.cutCable Os.word *
        ((Ot.emb * Ot.code.P * Ot.embᴴ) ⊗ₖ (Os.emb * Os.code.P * Os.embᴴ)) =
      (Ot.emb * Ot.code.P * Ot.embᴴ) ⊗ₖ (Os.emb * Os.code.P * Os.embᴴ) := by
  -- the projections beside the codes, and the two cut cables as crossings placed at the first pair
  have e1 := projCable_eq_place R.twoPairRead Xs Xt
  have e2 := projCable_eq_place R.twoPairRead Xt Xs
  have hnt := pairPassage_natural Ot.oldP
  rw [Xt.proj_read] at hnt
  have hns := pairPassage_natural Os.oldP
  rw [Xs.proj_read] at hns
  have b' := passive_beside' R.twoPairRead Xs (codeWordPassive Ot Xt.l Xt.word) (codeWordPassive Ot Xt.l Xt.word)
    Xt.proj_act hnt
  have c1 : (codeWordPassive Ot Xt.l Xt.word).coord R = wireWordCoords R Xt.l Xt.word := rfl
  have c2 : (codeWordPassive Os Xs.l Xs.word).coord R = wireWordCoords R Xs.l Xs.word := rfl
  rw [c1, ← Xt.proj_read] at b'
  have b := passive_beside R.twoPairRead Xt (codeWordPassive Os Xs.l Xs.word) (codeWordPassive Os Xs.l Xs.word)
    Xs.proj_act
  rw [c2, ← Xs.proj_read] at b
  have uΦ := passivePhi_unitary R.twoPairRead Xs (codeWordPassive Ot Xt.l Xt.word)
  have uΨ := passivePsi_unitary R.twoPairRead Xt (codeWordPassive Os Xs.l Xs.word)
  have hb' : ((Ot.emb * Ot.code.P * Ot.embᴴ) ⊗ₖ (1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ)) *
      (passivePhi R.twoPairRead Xs (codeWordPassive Ot Xt.l Xt.word))ᴴ =
      (passivePhi R.twoPairRead Xs (codeWordPassive Ot Xt.l Xt.word))ᴴ *
        R.twoPairRead.read (R.twoPairRead.beside' (R.wire Xs.l) Xt.proj) := by
    rw [← b', Matrix.mul_assoc, uΦ, Matrix.mul_one]
  have hb : passivePsi R.twoPairRead Xt (codeWordPassive Os Xs.l Xs.word) *
      ((1 : Matrix (openedIdx S Ot.word) (openedIdx S Ot.word) ℂ) ⊗ₖ (Os.emb * Os.code.P * Os.embᴴ)) =
      R.twoPairRead.read (R.twoPairRead.beside (R.wire Xt.l) Xs.proj) *
        passivePsi R.twoPairRead Xt (codeWordPassive Os Xs.l Xs.word) := by
    rw [← b, ← Matrix.mul_assoc, ← Matrix.mul_assoc, uΨ, Matrix.one_mul]
  have G := passivePsi_mul_passivePhi Xs Xt
  have G' : passivePhi R.twoPairRead Xs (codeWordPassive Ot Xt.l Xt.word) *
      (passivePsi R.twoPairRead Xt (codeWordPassive Os Xs.l Xs.word))ᴴ =
      pairPassage (pinCarrier S) ⊗ₖ
        (1 : Matrix (R.idx (R.wire Xt.l ⊗ R.wire Xs.l)) (R.idx (R.wire Xt.l ⊗ R.wire Xs.l)) ℂ) := by
    have g := congrArg Matrix.conjTranspose (passivePsi_mul_passivePhi Xt Xs)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker,
      pairPassage_pin_selfAdjoint, Matrix.conjTranspose_one] at g
    exact g
  -- the crossings placed at the first pair are their readings on the second pair conjugated by the pin passage
  have k1 := R.placeMat_eq_pinConj (Xs.projCut (WireTree.ofList Xt.l)) (hpass _).1 (hpass _).1 (hpass _).2
    (projCut_pinWordPass Xs Xt)
  have k2 := R.placeMat_eq_pinConj (Xt.projCut (WireTree.ofList Xs.l)) (hpass _).1 (hpass _).1 (hpass _).2
    (projCut_pinWordPass Xt Xs)
  have kb' := R.besideMat'_eq_pairLift (R.wire Xs.l) Xt.proj_act
  have kb := R.besideMat_eq_pairLift (R.wire Xt.l) Xs.proj_act
  have key : R.twoPairRead.read (R.twoPairRead.beside' (R.wire Xs.l) Xt.proj) *
      R.twoPairRead.read (R.twoPairRead.place (Xs.projCut (codeWordPassive Ot Xt.l Xt.word).tree)) *
      (pairPassage (pinCarrier S) ⊗ₖ
        (1 : Matrix (R.idx (R.wire Xs.l ⊗ R.wire Xt.l)) (R.idx (R.wire Xs.l ⊗ R.wire Xt.l)) ℂ)) *
      R.twoPairRead.read (R.twoPairRead.place (Xt.projCut (codeWordPassive Os Xs.l Xs.word).tree)) *
      R.twoPairRead.read (R.twoPairRead.beside (R.wire Xt.l) Xs.proj) =
      R.twoPairRead.read (R.twoPairRead.beside' (R.wire Xs.l) Xt.proj) *
        (pairPassage (pinCarrier S) ⊗ₖ
          (1 : Matrix (R.idx (R.wire Xt.l ⊗ R.wire Xs.l)) (R.idx (R.wire Xt.l ⊗ R.wire Xs.l)) ℂ)) *
        R.twoPairRead.read (R.twoPairRead.beside (R.wire Xt.l) Xs.proj) := by
    change R.besideMat' (R.wire Xs.l) Xt.proj * _ * _ * _ * R.besideMat (R.wire Xt.l) Xs.proj =
      R.besideMat' (R.wire Xs.l) Xt.proj * _ * R.besideMat (R.wire Xt.l) Xs.proj
    change _ * ((pinBehind (R.pass (R.wire Xt.l ⊗ R.wire Xs.l)))ᴴ *
        (R.read (Xs.projCut (WireTree.ofList Xt.l)) ⊗ₖ (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ)) *
        pinBehind (R.pass (R.wire Xs.l ⊗ R.wire Xt.l))) * _ *
      ((pinBehind (R.pass (R.wire Xs.l ⊗ R.wire Xt.l)))ᴴ *
        (R.read (Xt.projCut (WireTree.ofList Xs.l)) ⊗ₖ (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ)) *
        pinBehind (R.pass (R.wire Xt.l ⊗ R.wire Xs.l))) * _ = _
    rw [k1, k2, kb', kb]
    have hk := congrArg (fun M => M * (pairPassage (pinCarrier S) ⊗ₖ
      (1 : Matrix (R.idx (R.wire Xt.l ⊗ R.wire Xs.l)) (R.idx (R.wire Xt.l ⊗ R.wire Xs.l)) ℂ))) h
    simp only [Matrix.mul_assoc, pinPass_kron_mul_self, Matrix.mul_one] at hk ⊢
    exact hk
  -- assemble
  have hQ : (Ot.emb * Ot.code.P * Ot.embᴴ) ⊗ₖ (Os.emb * Os.code.P * Os.embᴴ) =
      ((Ot.emb * Ot.code.P * Ot.embᴴ) ⊗ₖ (1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ)) *
        ((1 : Matrix (openedIdx S Ot.word) (openedIdx S Ot.word) ℂ) ⊗ₖ (Os.emb * Os.code.P * Os.embᴴ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hQ' : (Os.emb * Os.code.P * Os.embᴴ) ⊗ₖ (Ot.emb * Ot.code.P * Ot.embᴴ) =
      ((Os.emb * Os.code.P * Os.embᴴ) ⊗ₖ (1 : Matrix (openedIdx S Ot.word) (openedIdx S Ot.word) ℂ)) *
        ((1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ) ⊗ₖ (Ot.emb * Ot.code.P * Ot.embᴴ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hRHS : (Ot.emb * Ot.code.P * Ot.embᴴ) ⊗ₖ (Os.emb * Os.code.P * Os.embᴴ) =
      (passivePhi R.twoPairRead Xs (codeWordPassive Ot Xt.l Xt.word))ᴴ *
        (R.twoPairRead.read (R.twoPairRead.beside' (R.wire Xs.l) Xt.proj) *
          (pairPassage (pinCarrier S) ⊗ₖ
            (1 : Matrix (R.idx (R.wire Xt.l ⊗ R.wire Xs.l)) (R.idx (R.wire Xt.l ⊗ R.wire Xs.l)) ℂ)) *
          R.twoPairRead.read (R.twoPairRead.beside (R.wire Xt.l) Xs.proj)) *
        passivePsi R.twoPairRead Xt (codeWordPassive Os Xs.l Xs.word) := by
    rw [hQ, ← b', ← b, ← G']
    simp only [Matrix.mul_assoc]
  rw [hQ, hQ', split_proj_five, e1, e2, conj_cables_meet hb' hb G, key, ← hRHS, hQ]

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Evaluation.Odd.Record.PtReadCable

/-!
# The successive passage of cut passages through the word of a list (Lemmas 15.17 and 13.19)

Lemma 15.17 (the passage of a code through a word is the cable of its half-passages, cut by
the range of the code at its input), Lemma 13.19 (successive passages).

* `successiveCarrierPassage_cut`: the successive passage of two passages cut by an idempotent at their input is the
  successive passage cut at its input, when the first passage is natural for the idempotent;
* `ptListEquiv`: the coordinates of the word of a list of letters of a full monoidal subcategory, in a reading at the
  points of a reference, as the coordinates of the tree of the list;
* `ptListCab_cut`: **the successive passage of the cut opened readings through the word of a list is the passage
  through the tree of the list cut at its input**, in the coordinates of the tree and of the code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section CutStep

variable {X Y U : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]

/-- **The successive passage of two passages cut at their input is the successive passage cut at its input**, when
the first passage is natural for the idempotent. -/
theorem successiveCarrierPassage_cut {E : Matrix U U ℂ} (hE : E * E = E) {c : Matrix (X × U) (U × X) ℂ}
    (d : Matrix (Y × U) (U × Y) ℂ) (hc : MatrixPassNatural c c E) :
    successiveCarrierPassage (c * (E ⊗ₖ (1 : Matrix X X ℂ))) (d * (E ⊗ₖ (1 : Matrix Y Y ℂ))) =
      successiveCarrierPassage c d * (E ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) := by
  have hc' : c * (E ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ E) * c := hc
  have hEE : d * (E ⊗ₖ (1 : Matrix Y Y ℂ)) * (E ⊗ₖ (1 : Matrix Y Y ℂ)) = d * (E ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hE, Matrix.one_mul]
  rw [hc', successiveCarrierPassage_kron_mul, hEE, ← successiveCarrierPassage_kron_mul, ← hc',
    successiveCarrierPassage_mul_kron]

/-- The successive passage of passages reindexed at their carriers and at the base. -/
theorem successiveCarrierPassage_submatrix_base {X' Y' U' : Type} [Fintype U'] [DecidableEq U']
    (c : Matrix (X × U) (U × X) ℂ) (d : Matrix (Y × U) (U × Y) ℂ) (e : X' ≃ X) (g : Y' ≃ Y) (β : U' ≃ U) :
    successiveCarrierPassage (c.submatrix (Prod.map e β) (Prod.map β e))
        (d.submatrix (Prod.map g β) (Prod.map β g)) =
      (successiveCarrierPassage c d).submatrix (Prod.map (Prod.map e g) β) (Prod.map β (Prod.map e g)) := by
  ext ⟨⟨x₁, y₁⟩, u₁⟩ ⟨u₀, x₀, y₀⟩
  simp only [successiveCarrierPassage_apply, Matrix.submatrix_apply, Prod.map_apply]
  exact Fintype.sum_equiv β _ _ fun _ => rfl

end CutStep

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : PtRead C) (P : ObjectProperty C) [P.IsMonoidal]
  (letter : Bool → P.FullSubcategory)

/-- **The coordinates of the word of a list of letters as the coordinates of the tree of the list**, from the
coordinates of the letters and of the unit. -/
def ptListEquiv {q : ℕ} (ξ : ∀ b, K.ι (letter b).obj ≃ Fin q) (ξ₀ : K.ι (𝟙_ C) ≃ Unit) :
    ∀ l : List Bool, K.ι (WireTree.eval letter (WireTree.ofList l)).obj ≃ (WireTree.ofList l).Idx q
  | [] => ξ₀
  | b :: l => (K.tens (letter b).obj (WireTree.eval letter (WireTree.ofList l)).obj).trans
      ((ξ b).prodCongr (ptListEquiv ξ ξ₀ l))

variable {K P letter}

/-- **The successive passage of the cut opened readings through the word of a list is the passage through the tree
of the list cut at its input** (Lemma 15.17): when the opened reading at the unit is the literal exchange and at each
letter a passage natural for an idempotent, all cut by the idempotent at the input and reindexed to the coordinates of
the letters and of the code. -/
theorem ptListCab_cut {q : ℕ} (ξ : ∀ b, K.ι (letter b).obj ≃ Fin q) (ξ₀ : K.ι (𝟙_ C) ≃ Unit) {V : C} {Kc : Type}
    [Fintype Kc] [DecidableEq Kc] (β : K.Pt × K.ι V ≃ Kc) {E : Matrix Kc Kc ℂ} (hE : E * E = E)
    (f : Bool → Matrix (Fin q × Kc) (Kc × Fin q) ℂ) (hf : ∀ b, MatrixPassNatural (f b) (f b) E)
    {A₀ : Matrix (K.ι (𝟙_ C) × (K.Pt × K.ι V)) ((K.Pt × K.ι V) × K.ι (𝟙_ C)) ℂ}
    {A : ∀ b, Matrix (K.ι (letter b).obj × (K.Pt × K.ι V)) ((K.Pt × K.ι V) × K.ι (letter b).obj) ℂ}
    (hA₀ : A₀ = (coordinateCodeExchange (D := Kc) (X := Unit) * (E ⊗ₖ (1 : Matrix Unit Unit ℂ))).submatrix
      (Prod.map ξ₀ β) (Prod.map β ξ₀))
    (hA : ∀ b, A b = (f b * (E ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))).submatrix (Prod.map (ξ b) β)
      (Prod.map β (ξ b))) (l : List Bool) :
    ptListCab K P letter A₀ A l =
      (treeCable f (WireTree.ofList l) * (E ⊗ₖ (1 : Matrix ((WireTree.ofList l).Idx q)
        ((WireTree.ofList l).Idx q) ℂ))).submatrix (Prod.map (ptListEquiv K P letter ξ ξ₀ l) β)
        (Prod.map β (ptListEquiv K P letter ξ ξ₀ l)) := by
  induction l with
  | nil => exact hA₀
  | cons b l ih =>
    have hT : MatrixPassNatural (f b) (f b) E := hf b
    have e1 : ptListCab K P letter A₀ A (b :: l) =
        (successiveCarrierPassage (A b) (ptListCab K P letter A₀ A l)).submatrix
          (Prod.map (K.tens (letter b).obj (WireTree.eval letter (WireTree.ofList l)).obj) id)
          (Prod.map id (K.tens (letter b).obj (WireTree.eval letter (WireTree.ofList l)).obj)) := rfl
    rw [e1, hA b, ih, successiveCarrierPassage_submatrix_base, successiveCarrierPassage_cut hE _ hT,
      Matrix.submatrix_submatrix]
    rfl

section Natural

variable {V L : C}

/-- **A map of the base word before a passage reads as the right tensor rule**: the reading of `(g ▷ L) ≫ p`, with
the point moved behind, is that of `p` after `g` beside the identity of `L`. -/
theorem ptOpRd_whiskerRight_comp (hL : K.wire L) {g : V ⟶ V} {p : V ⊗ L ⟶ L ⊗ V} (hg : K.act g) (hp : K.act p) :
    ptOpRd K ((g ▷ L) ≫ p) = ptOpRd K p * (K.rd g ⊗ₖ (1 : Matrix (K.ι L) (K.ι L) ℂ)) := by
  have a := K.act_whiskerRight hL hg
  ext ⟨t, x, v⟩ ⟨⟨t₀, v₀⟩, x₀⟩
  simp only [ptOpRd, Matrix.of_apply, K.rd_comp a hp, Matrix.mul_apply, K.sum_pair, K.sum_tens,
    Fintype.sum_prod_type, K.rd_whiskerRight hL hg, PtRead.tens_pt, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- **A map of the base word after a passage reads as the left tensor rule** through the passage of the point past
`L`. -/
theorem ptOpRd_comp_whiskerLeft (hL : K.wire L) {g : V ⟶ V} {p : V ⊗ L ⟶ L ⊗ V} (hg : K.act g) (hp : K.act p) :
    ptOpRd K (p ≫ (L ◁ g)) = ltensorMat (K.pass L) (K.rd g) * ptOpRd K p := by
  have a := K.act_whiskerLeft hL hg
  ext ⟨t, x, v⟩ ⟨⟨t₀, v₀⟩, x₀⟩
  simp only [ptOpRd, Matrix.of_apply, K.rd_comp hp a, Matrix.mul_apply, K.sum_pair, K.sum_tens,
    Fintype.sum_prod_type, K.rd_whiskerLeft hL hg, PtRead.tens_pt, ltensorMat_apply']

/-- **A passage natural for a map of the base word stays natural with the point moved forward** across `L`, when the
passage of the point past `L` is unitary. -/
theorem ptOpRd_passNatural (hL : K.wire L) {g : V ⟶ V} {p : V ⊗ L ⟶ L ⊗ V} (hg : K.act g) (hp : K.act p)
    (hU : K.pass L * (K.pass L)ᴴ = 1) (hn : (g ▷ L) ≫ p = p ≫ (L ◁ g)) :
    MatrixPassNatural (passInMat (K.pass L) (K.ι V) * ptOpRd K p) (passInMat (K.pass L) (K.ι V) * ptOpRd K p)
      (K.rd g) := by
  unfold MatrixPassNatural
  have e1 : passInMat (K.pass L) (K.ι V) * ptOpRd K p * (K.rd g ⊗ₖ (1 : Matrix (K.ι L) (K.ι L) ℂ)) =
      passInMat (K.pass L) (K.ι V) * ptOpRd K (p ≫ (L ◁ g)) := by
    rw [Matrix.mul_assoc, ← ptOpRd_whiskerRight_comp hL hg hp, hn]
  rw [e1, ptOpRd_comp_whiskerLeft hL hg hp, ltensorMat]
  simp only [← Matrix.mul_assoc]
  rw [passInMat_mul_adj _ hU, Matrix.one_mul]

end Natural

section Unit

variable {V : C}

/-- **The cut passage through the unit, read with the point moved forward, is the literal exchange after the reading
of the projection**, when the unitors of the base word are absorbed as the reindexings of the coordinates and the
passage of the point past the unit is literal. -/
theorem ptOpRd_unit_cut {g : V ⟶ V} (hg : K.act g) (hla : K.act (λ_ V).inv) (ξ₀ : K.ι (𝟙_ C) ≃ Unit)
    (hρ : ∀ {Z : C} {h : V ⟶ Z}, K.act h → ∀ r w,
      K.rd ((ρ_ V).hom ≫ h) r w = K.rd h r (w.1, (K.tens V (𝟙_ C) w.2).1))
    (hl0 : ∀ {Z : C} (h : Z ⟶ V) r w, K.rd (h ≫ (λ_ V).inv) r w = K.rd h (r.1, (K.tens (𝟙_ C) V r.2).2) w)
    (hpass : K.pass (𝟙_ C) =
      (coordinateCodeExchange (D := K.Pt) (X := Unit)).submatrix (Prod.map ξ₀ id) (Prod.map id ξ₀)) :
    passInMat (K.pass (𝟙_ C)) (K.ι V) * ptOpRd K ((ρ_ V).hom ≫ g ≫ (λ_ V).inv) =
      (coordinateCodeExchange (D := K.Pt × K.ι V) (X := Unit) *
        (K.rd g ⊗ₖ (1 : Matrix Unit Unit ℂ))).submatrix (Prod.map ξ₀ id) (Prod.map id ξ₀) := by
  ext ⟨z, t, v⟩ ⟨⟨t₀, v₀⟩, z₀⟩
  have e0 : ptOpRd K ((ρ_ V).hom ≫ g ≫ (λ_ V).inv) (t, (z, v)) ((t₀, v₀), z₀) = K.rd g (t, v) (t₀, v₀) := by
    simp only [ptOpRd, Matrix.of_apply]
    rw [hρ (K.act_comp hg hla), hl0]
    simp only [PtRead.tens_pt]
  rw [Matrix.mul_apply, Fintype.sum_eq_single (t, (z, v))]
  · rw [e0]
    simp only [hpass, passInMat, coordinateCodeExchange, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.one_apply, Prod.map_apply, id, Equiv.prodComm_apply, Prod.swap_prod_mk, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Prod.mk.injEq, Subsingleton.elim (ξ₀ _) (ξ₀ z₀), Subsingleton.elim (ξ₀ z) (ξ₀ z₀)]
    simp [ite_and, Finset.sum_ite_eq]
  · rintro ⟨t₁, z₁, v₁⟩ h
    have hz : z₁ = z := ξ₀.injective (Subsingleton.elim _ _)
    subst hz
    by_cases ht : t₁ = t
    · subst ht
      have hv : v₁ ≠ v := fun hv => h (by rw [hv])
      simp [hpass, passInMat, Matrix.one_apply, Ne.symm hv]
    · simp [hpass, passInMat, coordinateCodeExchange, Matrix.one_apply, Ne.symm ht]

end Unit

section Reindex

variable {Kc Kc' : Type} [Fintype Kc] [DecidableEq Kc] [Fintype Kc'] [DecidableEq Kc'] {q : ℕ}

/-- **The passage through a tree, reindexed at the base, is the passage from the reindexed letter passages.** -/
theorem treeCable_reindexBase (β : Kc' ≃ Kc) (f : Bool → Matrix (Fin q × Kc) (Kc × Fin q) ℂ) (x : WireTree) :
    treeCable (fun b => (f b).submatrix (Prod.map id β) (Prod.map β id)) x =
      (treeCable f x).submatrix (Prod.map id β) (Prod.map β id) := by
  induction x with
  | unit =>
    ext ⟨⟨⟩, a⟩ ⟨a', ⟨⟩⟩
    simp [treeCable, coordinateCodeExchange, Matrix.one_apply]
  | letter b => rfl
  | tensor x y ihx ihy =>
    show successiveCarrierPassage _ _ = _
    rw [ihx, ihy]
    exact successiveCarrierPassage_submatrix_base (treeCable f x) (treeCable f y) (Equiv.refl _) (Equiv.refl _) β

/-- A passage natural for a matrix of the base stays natural after a reindexing of its carrier. -/
theorem passNatural_submatrix_carrier {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    (ξ : I' ≃ I) {c : Matrix (I × Kc) (Kc × I) ℂ} {E : Matrix Kc Kc ℂ} (h : MatrixPassNatural c c E) :
    MatrixPassNatural (c.submatrix (Prod.map ξ id) (Prod.map id ξ)) (c.submatrix (Prod.map ξ id) (Prod.map id ξ))
      E := by
  unfold MatrixPassNatural at h ⊢
  have bij : Function.Bijective (Prod.map (id : Kc → Kc) ξ) :=
    ((Equiv.refl Kc).prodCongr ξ).bijective
  have bij' : Function.Bijective (Prod.map ξ (id : Kc → Kc)) :=
    (ξ.prodCongr (Equiv.refl Kc)).bijective
  have k1 : (E ⊗ₖ (1 : Matrix I' I' ℂ)) = (E ⊗ₖ (1 : Matrix I I ℂ)).submatrix (Prod.map id ξ) (Prod.map id ξ) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp [Matrix.one_apply, ξ.injective.eq_iff]
  have k2 : ((1 : Matrix I' I' ℂ) ⊗ₖ E) = ((1 : Matrix I I ℂ) ⊗ₖ E).submatrix (Prod.map ξ id) (Prod.map ξ id) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [Matrix.one_apply, ξ.injective.eq_iff]
  rw [k1, k2, ← Matrix.submatrix_mul _ _ _ _ _ bij, ← Matrix.submatrix_mul _ _ _ _ _ bij', h]

/-- A matrix cut at its input, written on reindexed coordinates of its carrier. -/
theorem mul_kron_one_carrier {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (ξ : I ≃ J)
    (M : Matrix (I × Kc) (Kc × I) ℂ) (G : Matrix Kc Kc ℂ) :
    M * (G ⊗ₖ (1 : Matrix I I ℂ)) =
      ((M.submatrix (Prod.map ξ.symm id) (Prod.map id ξ.symm)) * (G ⊗ₖ (1 : Matrix J J ℂ))).submatrix
        (Prod.map ξ (Equiv.refl Kc)) (Prod.map (Equiv.refl Kc) ξ) := by
  have bij : Function.Bijective (Prod.map (id : Kc → Kc) ξ.symm) := ((Equiv.refl Kc).prodCongr ξ.symm).bijective
  have k : (G ⊗ₖ (1 : Matrix I I ℂ)) =
      (G ⊗ₖ (1 : Matrix J J ℂ)).submatrix (Prod.map id ξ) (Prod.map id ξ) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp [Matrix.one_apply, ξ.injective.eq_iff]
  ext ⟨i, a⟩ ⟨b, j⟩
  rw [k, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv ((Equiv.refl Kc).prodCongr ξ) _ _ fun x => ?_
  obtain ⟨x₁, x₂⟩ := x
  simp

/-- A cut passage reindexed at its base and its carrier. -/
theorem cut_reindexBase {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] (β : Kc' ≃ Kc)
    (ν : I' ≃ I) (T : Matrix (I × Kc) (Kc × I) ℂ) (E : Matrix Kc Kc ℂ) :
    (T.submatrix (Prod.map id β) (Prod.map β id) * (E.submatrix β β ⊗ₖ (1 : Matrix I I ℂ))).submatrix
        (Prod.map ν β.symm) (Prod.map β.symm ν) =
      (T * (E ⊗ₖ (1 : Matrix I I ℂ))).submatrix (Prod.map ν (Equiv.refl Kc)) (Prod.map (Equiv.refl Kc) ν) := by
  ext ⟨i, a⟩ ⟨b, j⟩
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Prod.map_apply, id, Equiv.coe_refl]
  refine Fintype.sum_equiv (β.prodCongr (Equiv.refl I)) _ _ fun x => ?_
  obtain ⟨x₁, x₂⟩ := x
  simp [Matrix.one_apply]

/-- A cut passage reindexed at its base, from a passage that is the base reindexing of another. -/
theorem cut_reindexBase_of_eq {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    (β : Kc' ≃ Kc) (ν : I' ≃ I) {T : Matrix (I × Kc) (Kc × I) ℂ} {T' : Matrix (I × Kc') (Kc' × I) ℂ}
    (E : Matrix Kc Kc ℂ) (hT : T' = T.submatrix (Prod.map id β) (Prod.map β id)) :
    (T * (E ⊗ₖ (1 : Matrix I I ℂ))).submatrix (Prod.map ν (Equiv.refl Kc)) (Prod.map (Equiv.refl Kc) ν) =
      (T' * (E.submatrix β β ⊗ₖ (1 : Matrix I I ℂ))).submatrix (Prod.map ν β.symm) (Prod.map β.symm ν) := by
  subst hT
  exact (cut_reindexBase β ν T E).symm

/-- **The point moved forward across a letter, after a reading, in reindexed coordinates**: when the passage of the
point and the reading are reindexings of a passage and a reading on other coordinates of the letter and of the base,
so is the product. -/
theorem passInMat_mul_reindex {Pt Li Ui W : Type} [Fintype Pt] [DecidableEq Pt] [Fintype Li] [DecidableEq Li]
    [Fintype Ui] [DecidableEq Ui] [Fintype W] [DecidableEq W] (ξ : Li ≃ Fin q) (κ : W ≃ Ui)
    {cP : Matrix (Li × Pt) (Pt × Li) ℂ} {pp : Matrix (Fin q × Pt) (Pt × Fin q) ℂ}
    (hP : cP = pp.submatrix (Prod.map ξ id) (Prod.map id ξ))
    {N : Matrix (Pt × (Li × Ui)) ((Pt × Ui) × Li) ℂ} {rh : Matrix (Pt × (Fin q × W)) ((Pt × W) × Fin q) ℂ}
    (hN : rh = N.submatrix (Prod.map id (Prod.map ξ.symm κ)) (Prod.map (Prod.map id κ) ξ.symm)) :
    ((passInMat cP Ui * N).submatrix (Prod.map ξ.symm id) (Prod.map id ξ.symm)).submatrix
        (Prod.map id ((Equiv.refl Pt).prodCongr κ)) (Prod.map ((Equiv.refl Pt).prodCongr κ) id) =
      passInMat pp W * rh := by
  subst hP hN
  ext ⟨y, p, w⟩ ⟨⟨p', w'⟩, y'⟩
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, passInMat, Matrix.of_apply,
    Prod.map_apply, id, Equiv.prodCongr_apply, Equiv.coe_refl, Equiv.apply_symm_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    κ.injective.eq_iff]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  rw [← Equiv.sum_comp ξ.symm]
  simp only [Equiv.apply_symm_apply]

end Reindex

end SymPlGH.Evaluation.Odd.Record

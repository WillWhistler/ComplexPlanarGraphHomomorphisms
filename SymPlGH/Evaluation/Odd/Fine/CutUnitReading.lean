module

public import SymPlGH.Evaluation.Odd.Fine.PairCut
public import SymPlGH.Evaluation.Odd.Fine.PresentSeed
public import SymPlGH.Evaluation.Odd.Chains.MoritaWire

@[expose] public section

attribute [local simp] Function.swap

/-!
# The two-fold right presentation of the cut reads the units and the cups of the cut (Lemma 15.16)

Lemma 15.16 and its padding (the free presentations `D_L ⊗ pK` of the cut probe; the opened seed `(Vᴴ η) ⊗ w` of
a vector `w` passed literally).

At a component of a slot resolution, for a carrier `P` on `Y`, an isometry `ι : D → F(P)` whose range is the left
action of a position `z`, and a vector `w` of `P` passed literally:

* `cornerRefFrobenius_k_pos`, `cornerRefFrobenius_k_pos_of_ne`: the corner of the reference at an isometry of positive
  rank, or at a nonzero component, is nonzero (`cornerRefFrobenius_k`);
* `presentCutRight₂_units`: the two-fold right presentation of the cut reads two units of the cut beside `Z` as
  `1_Z ⊗ w ⊗ w`, from the one-fold reading `presentCutRight_unit` applied beside `Z` and beside `Z ⊗ D`;
* `mul_adj_eq_pairCut`: a product `m` on `D` carried by `ι` to the opened product `F(M)` of a carrier map
  `M : P ⊗ P → P` has `m m^* = (ι ⊗ ι) F(Mᴴ M) (ι^* ⊗ ι^*)`, the cut of `Mᴴ M` on the two letters;
* `presentCutRight₂_cup`: for a product `m` with unit `u` whose product followed by its adjoint is the cut of a carrier
  map `A` of `P ⊗ P`, the two-fold right presentation reads the cup `u m^*` beside `Z` as `1_Z ⊗ A (w ⊗ w)`
  (`pairCut_readsR` and `presentCutRight₂_units`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (pP : CPass R V P)

include hp in
/-- **The corner of the reference at an isometry of positive rank is nonzero**: its dimension is the rank
(`cornerRefFrobenius_k`). -/
theorem cornerRefFrobenius_k_pos (hr : 0 < r) : 0 < (cornerRefFrobenius hV).k := by
  rw [cornerRefFrobenius_k (laws := R.specialDaggerFrobenius) (hp := hp)]
  exact hr

include hp in
/-- **The corner of the reference at a nonzero component is nonzero.** -/
theorem cornerRefFrobenius_k_pos_of_ne (hne : V * Vᴴ ≠ 0) : 0 < (cornerRefFrobenius hV).k := by
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h
    exact absurd (by ext i j; simp [Matrix.mul_apply]) hne
  · exact cornerRefFrobenius_k_pos R hV hp h

variable {D : BimCat (cornerRefFrobenius hV)} (ι : D ⟶ FO R hV hp P pP)
  {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}

/-- The matrix of a map between balanced products, indexed by the coordinates of the products. -/
private abbrev matBalBal {A B A' B' : BimCat (cornerRefFrobenius hV)} (f : A ⊗ B ⟶ A' ⊗ B') :
    Matrix (Fin (BimCat.bc A' B').d) (Fin (BimCat.bc A B).d) ℂ :=
  BimCat.mat f

/-- A matrix with rows `(W ⊗ D) × Y`, read with the coordinates `Fin × Y` of the balanced product. -/
private abbrev rowsAsFin {A B : BimCat (cornerRefFrobenius hV)} {X : Type} (N : Matrix ((A ⊗ B).bim.ι × Y) X ℂ) :
    Matrix (Fin (BimCat.bc A B).d × Y) X ℂ :=
  N

/-- **The two-fold right presentation of the cut reads two units of the cut beside `Z` as `1_Z ⊗ w ⊗ w`**
(Lemma 15.16, the padding), when the position acts as the identity on the right of `Z` and of `D`. -/
theorem presentCutRight₂_units {w : Matrix Y Unit ℂ}
    (hw : (carrierData R P hV hp pP).PassesLiterally w) (Z : BimCat (cornerRefFrobenius hV))
    (hZ : unitRight z Z = 𝟙 Z) (hD : unitRight z D = 𝟙 D) {u : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ D}
    (hu : u ≫ ι = (carrierData R P hV hp pP).seed hw ≫ unitLeft z (FO R hV hp P pP)) :
    presentCutRight₂ R hV hp P Z pP ι *
        matBalR ((ρ_ Z).inv ≫ (Z ◁ ((λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫ (u ⊗ₘ u))) ≫
          (α_ Z D D).inv) =
      Matrix.of fun (q : Z.bim.ι × (Y × Y)) (a : Z.bim.ι) => if q.1 = a then w q.2.1 () * w q.2.2 () else 0 := by
  have hf : (ρ_ Z).inv ≫ (Z ◁ ((λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫ (u ⊗ₘ u))) ≫ (α_ Z D D).inv =
      ((ρ_ Z).inv ≫ (Z ◁ u)) ≫ ((ρ_ (Z ⊗ D)).inv ≫ ((Z ⊗ D) ◁ u)) := by
    rw [MonoidalCategory.tensorHom_def]
    monoidal
  have hZD : unitRight z (Z ⊗ D) = 𝟙 (Z ⊗ D) := by
    rw [MoritaWire.unitRight_tensor, hD, MonoidalCategory.whiskerLeft_id]
  have h1 : presentCutRight R hV hp P Z pP ι * matBalR ((ρ_ Z).inv ≫ (Z ◁ u)) =
      Matrix.of fun (q : Z.bim.ι × Y) (a : Z.bim.ι) => if q.1 = a then w q.2 () else 0 := by
    refine (presentCutRight_unit R hV hp P Z pP ι hw u hu hZ).trans ?_
    ext q a
    simp only [Matrix.of_apply, ite_mul, one_mul, zero_mul]
  have h2 : rowsAsFin R hV (presentCutRight R hV hp P (Z ⊗ D) pP ι) *
      matBalBal R hV ((ρ_ (Z ⊗ D)).inv ≫ ((Z ⊗ D) ◁ u)) =
      Matrix.of fun (q : Fin (BimCat.bc Z D).d × Y) (a : Fin (BimCat.bc Z D).d) =>
        if q.1 = a then w q.2 () else 0 := by
    refine (presentCutRight_unit R hV hp P (Z ⊗ D) pP ι hw u hu hZD).trans ?_
    ext q a
    simp only [Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rfl
  have split : matBalR ((ρ_ Z).inv ≫ (Z ◁ ((λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫ (u ⊗ₘ u))) ≫
      (α_ Z D D).inv) =
      matBalBal R hV ((ρ_ (Z ⊗ D)).inv ≫ ((Z ⊗ D) ◁ u)) * matBalR ((ρ_ Z).inv ≫ (Z ◁ u)) := by
    rw [hf]
    rfl
  rw [split]
  change Coord.permMatrix (Equiv.prodAssoc Z.bim.ι Y Y) * (presentCutRight R hV hp P Z pP ι ⊗ₖ (1 : Matrix Y Y ℂ)) *
      rowsAsFin R hV (presentCutRight R hV hp P (Z ⊗ D) pP ι) *
        (matBalBal R hV ((ρ_ (Z ⊗ D)).inv ≫ ((Z ⊗ D) ◁ u)) * matBalR ((ρ_ Z).inv ≫ (Z ◁ u))) = _
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (rowsAsFin R hV _), h2]
  have hK : (presentCutRight R hV hp P Z pP ι ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (Matrix.of fun (q : Fin (BimCat.bc Z D).d × Y) (a : Fin (BimCat.bc Z D).d) =>
        if q.1 = a then w q.2 () else 0) =
      Matrix.of fun (q : (Z.bim.ι × Y) × Y) (a : Fin (BimCat.bc Z D).d) =>
        presentCutRight R hV hp P Z pP ι q.1 a * w q.2 () := by
    ext ⟨q₁, y₂⟩ a
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [Matrix.mul_assoc (Coord.permMatrix (Equiv.prodAssoc Z.bim.ι Y Y))
    (presentCutRight R hV hp P Z pP ι ⊗ₖ (1 : Matrix Y Y ℂ)), hK]
  have hM : (Matrix.of fun (q : (Z.bim.ι × Y) × Y) (a : Fin (BimCat.bc Z D).d) =>
        presentCutRight R hV hp P Z pP ι q.1 a * w q.2 ()) * matBalR ((ρ_ Z).inv ≫ (Z ◁ u)) =
      Matrix.of fun (q : (Z.bim.ι × Y) × Y) (a : Z.bim.ι) =>
        (presentCutRight R hV hp P Z pP ι * matBalR ((ρ_ Z).inv ≫ (Z ◁ u))) q.1 a * w q.2 () := by
    ext q a
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [Matrix.mul_assoc, hM, h1, Coord.permMatrix_mul]
  ext ⟨z₀, y₁, y₂⟩ a
  simp only [Matrix.submatrix_apply, Matrix.of_apply, id, Equiv.prodAssoc_symm_apply]
  split_ifs <;> simp

/-- **The product of the cut followed by its adjoint is the cut of a carrier map on the two letters** (Lemma 15.16, the
padding): for an isometry `ι : D → F(P)` with range the left action of `z`, and a product `m` on `D` carried by `ι` to
the opened product `μ = F(M)` of a carrier map `M : P ⊗ P → P`, `m m^* = (ι ⊗ ι) F(Mᴴ M) (ι^* ⊗ ι^*)`, with `Mᴴ M` the
composite `P ⊗ P → P → P ⊗ P`. -/
theorem mul_adj_eq_pairCut (pPP : CPass R V (P.tensor P)) (iso : ι ≫ BimCat.adj ι = 𝟙 D)
    (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP))
    {M : Matrix Y (Y × Y) ℂ} (hM : CodeFamily.Carrier.Hom (P.tensor P) P M)
    {μ : FO R hV hp P pP ⊗ FO R hV hp P pP ⟶ FO R hV hp P pP}
    (hμ : μ = (carrierTensorIso R P P hV hp pP pP pPP).hom ≫ carrierHom R hV hp hM pPP pP) {m : D ⊗ D ⟶ D}
    (hm : m ≫ ι = (ι ⊗ₘ ι) ≫ μ) :
    m ≫ BimCat.adj m = pairCut R hV hp P pP pPP ι (hM.comp hM.adjoint) := by
  have hk_abs : unitLeft z (FO R hV hp P pP) ≫ BimCat.adj ι = BimCat.adj ι := by
    rw [← range, Category.assoc, iso, Category.comp_id]
  have hm' : m = (ι ⊗ₘ ι) ≫ μ ≫ BimCat.adj ι := by
    calc m = m ≫ ι ≫ BimCat.adj ι := by rw [iso, Category.comp_id]
      _ = (ι ⊗ₘ ι) ≫ μ ≫ BimCat.adj ι := by rw [← Category.assoc, hm, Category.assoc]
  have hpass : unitLeft z (FO R hV hp P pP) ≫ BimCat.adj μ ≫ (BimCat.adj ι ⊗ₘ BimCat.adj ι) =
      BimCat.adj μ ≫ (BimCat.adj ι ⊗ₘ BimCat.adj ι) := by
    rw [← Category.assoc, unitLeft_natural, Category.assoc, ← unitLeft_whiskerRight,
      MonoidalCategory.whiskerRight_comp_tensorHom, hk_abs]
  have hadj : BimCat.adj μ =
      carrierHom R hV hp hM.adjoint pP pPP ≫ (carrierTensorIso R P P hV hp pP pP pPP).inv := by
    rw [hμ, BimCat.adj_comp_bim']
    exact congrArg (· ≫ (carrierTensorIso R P P hV hp pP pP pPP).inv) (adj_carrierHom R hV hp hM pPP pP)
  calc m ≫ BimCat.adj m
      = (ι ⊗ₘ ι) ≫ μ ≫ (BimCat.adj ι ≫ ι) ≫ BimCat.adj μ ≫ (BimCat.adj ι ⊗ₘ BimCat.adj ι) := by
        rw [hm', BimCat.adj_comp_bim', BimCat.adj_comp_bim', BimCat.adj_adj_host, BimCat.adj_tensorHom_bim]
        simp only [Category.assoc]
    _ = (ι ⊗ₘ ι) ≫ μ ≫ BimCat.adj μ ≫ (BimCat.adj ι ⊗ₘ BimCat.adj ι) := by
        rw [range, hpass]
    _ = (ι ⊗ₘ ι) ≫ ((carrierTensorIso R P P hV hp pP pP pPP).hom ≫
          carrierHom R hV hp (hM.comp hM.adjoint) pPP pPP ≫ (carrierTensorIso R P P hV hp pP pP pPP).inv) ≫
          (BimCat.adj ι ⊗ₘ BimCat.adj ι) := by
        rw [hadj, hμ, ← carrierHom_comp R hV hp hM hM.adjoint pPP pP pPP]
        simp only [Category.assoc]

/-- **The two-fold right presentation of the cut reads a cup of the cut beside `Z`** (Lemma 15.16, the padding): for a
state `u` of `D` carried by the cut to the opened seed of `w` cut by `z`, and a product `m` on `D` with unit `u` whose
product followed by its adjoint is the cut of a carrier map `A` of `P ⊗ P`, the cup `u m^*` beside `Z` reads as
`1_Z ⊗ A (w ⊗ w)`, when the position acts as the identity on the right of `Z` and of `D`. -/
theorem presentCutRight₂_cup (pPP : CPass R V (P.tensor P)) (iso : ι ≫ BimCat.adj ι = 𝟙 D)
    (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP)) (pF : UnitCommutes z (FO R hV hp P pP))
    {A : Matrix (Y × Y) (Y × Y) ℂ} (hA : CodeFamily.Carrier.Hom (P.tensor P) (P.tensor P) A)
    {w : Matrix Y Unit ℂ}
    (hw : (carrierData R P hV hp pP).PassesLiterally w) (Z : BimCat (cornerRefFrobenius hV))
    (hZ : unitRight z Z = 𝟙 Z) (hD : unitRight z D = 𝟙 D) {u : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ D}
    (hu : u ≫ ι = (carrierData R P hV hp pP).seed hw ≫ unitLeft z (FO R hV hp P pP)) {m : D ⊗ D ⟶ D}
    (hum : ((λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫ (u ⊗ₘ u)) ≫ m = u)
    (hm : m ≫ BimCat.adj m = pairCut R hV hp P pP pPP ι hA) :
    presentCutRight₂ R hV hp P Z pP ι * matBalR ((ρ_ Z).inv ≫ (Z ◁ (u ≫ BimCat.adj m)) ≫ (α_ Z D D).inv) =
      Matrix.of fun (q : Z.bim.ι × (Y × Y)) (a : Z.bim.ι) =>
        if q.1 = a then ∑ b : Y × Y, A q.2 b * (w b.1 () * w b.2 ()) else 0 := by
  have hcup : u ≫ BimCat.adj m =
      ((λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫ (u ⊗ₘ u)) ≫ (m ≫ BimCat.adj m) := by
    rw [← Category.assoc, hum]
  have hsplit : (ρ_ Z).inv ≫ (Z ◁ (u ≫ BimCat.adj m)) ≫ (α_ Z D D).inv =
      ((ρ_ Z).inv ≫ (Z ◁ ((λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫ (u ⊗ₘ u))) ≫ (α_ Z D D).inv) ≫
        ((α_ Z D D).hom ≫ (Z ◁ (m ≫ BimCat.adj m)) ≫ (α_ Z D D).inv) := by
    rw [hcup, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hmat : matBalR ((ρ_ Z).inv ≫ (Z ◁ (u ≫ BimCat.adj m)) ≫ (α_ Z D D).inv) =
      matCutR₂ R hV ((α_ Z D D).hom ≫ (Z ◁ (m ≫ BimCat.adj m)) ≫ (α_ Z D D).inv) *
        matBalR ((ρ_ Z).inv ≫ (Z ◁ ((λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫ (u ⊗ₘ u))) ≫
          (α_ Z D D).inv) := by
    rw [hsplit]
    exact BimCat.mat_comp _ _
  have hreads : presentCutRight₂ R hV hp P Z pP ι *
      matCutR₂ R hV ((α_ Z D D).hom ≫ (Z ◁ (m ≫ BimCat.adj m)) ≫ (α_ Z D D).inv) =
      ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ A) * presentCutRight₂ R hV hp P Z pP ι := by
    rw [hm]
    exact pairCut_readsR R hV hp P pP pPP ι iso range pF hA Z
  rw [hmat, ← Matrix.mul_assoc, hreads, Matrix.mul_assoc, presentCutRight₂_units R hV hp P pP ι hw Z hZ hD hu]
  ext ⟨z₀, y⟩ a
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, mul_ite, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end SymPlGH.Evaluation.Odd.Fine

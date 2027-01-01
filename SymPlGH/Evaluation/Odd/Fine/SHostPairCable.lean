module

public import SymPlGH.Evaluation.Odd.Fine.SHostKeep
public import SymPlGH.Evaluation.Odd.Fine.PairCut
public import SymPlGH.Evaluation.Odd.Chains.MateCable

/-!
# A carrier map of the pair passes the opened S-host cabled over the pair (Lemma 15.16)

Lemma 15.16 (`P_B` passes the S-host and the seed cables, so in the representative of
Section 15 it induces a projection by acting on the probe in the middle),
Section 15 (the passage `c^S:= (I ⊗ S)(R_L ⊗ I)` of `D_L` through `Z_R`).

At a passing component, with `F` the opening and `Φ` the tensor comparison:

* `pairCableMat g`: the matrix of the cable of a passage `g : P ⊗ Q → Q ⊗ P` over the pair `P ⊗ P`, the
  second letter first;
* `passCable_tensorOpened`: the cable of the opened passage `Φ F(g) Φ⁻¹` over the opened pair is the
  opening of the matrix cable, through the comparisons of the words of three letters;
  `pairMap_passCable`: a carrier map `A` of `P ⊗ P` commuting with the matrix cable gives
  `Φ F(A) Φ⁻¹` commuting with the opened cable;
* `sHostHom`, `shostPassage_map_eq`: the opened S-host `φ (I ⊗ F(s))(F(r) ⊗ I) φ⁻¹` is the opening of
  the S-host matrix `a (1 ⊗ s) a^* (r ⊗ 1) a`; `pairMap_shostCable`: the same for the S-host cabled over
  the pair; `pairMap_shostCable₂`: a carrier map of the pair commuting with the matrix cables of `r` through
  `P` and of `s` through `Q` passes the opened S-host cabled over the pair;
* `Chains.passCable_conjPass`, `Chains.passCable_hostPass`, `Chains.passCable_conjPass_hostPass_comm`: in
  any monoidal category the cable over a pair of the transported passage `φ (I ⊗ S)(R ⊗ I) φ⁻¹` is the
  transported cable, the pair passing `D` and then `A`, so a map of the pair passing the cables of `R` and
  `S` passes it;
* `Chains.mateCable_comm_of_passCable`: a map of a pair passing a passage cabled over the pair passes the
  cable of the reverse passage; `Chains.tensor_unitLeft_comm`: a map of a pair commutes with a position
  on both letters that commutes with the letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The cable of a transported passage is the transported cable.** -/
theorem passCable_conjPass {D X Zo : C} (φ : X ≅ Zo) (Γ' : D ⊗ X ⟶ X ⊗ D) :
    passCable (conjPass φ Γ') (conjPass φ Γ') =
      ((D ⊗ D) ◁ φ.inv) ≫ passCable Γ' Γ' ≫ (φ.hom ▷ (D ⊗ D)) := by
  have e : (D ◁ (φ.hom ▷ D)) ≫ (α_ D Zo D).inv ≫ ((D ◁ φ.inv) ▷ D) = (α_ D X D).inv := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp,
      Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.comp_id]
  unfold passCable conjPass
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% e, associator_naturality_right_assoc, associator_naturality_left]

/-- **The cable over a pair of the passage through `D ⊗ A`**: the pair passes `D`, then `A`. -/
theorem passCable_hostPass {D A : C} (R : D ⊗ D ⟶ D ⊗ D) (S : D ⊗ A ⟶ A ⊗ D) :
    passCable (hostPass R S) (hostPass R S) =
      (α_ (D ⊗ D) D A).inv ≫ (passCable R R ▷ A) ≫ (α_ D (D ⊗ D) A).hom ≫ (D ◁ passCable S S) ≫
        (α_ D A (D ⊗ D)).inv := by
  calc passCable (hostPass R S) (hostPass R S)
      = (α_ D D (D ⊗ A)).hom ≫ (D ◁ (α_ D D A).inv) ≫ (D ◁ (R ▷ A)) ≫ (D ◁ (α_ D D A).hom) ≫
          (α_ D D (D ⊗ A)).inv ≫ ((D ⊗ D) ◁ S) ≫ (R ▷ (A ⊗ D)) ≫ (α_ D D (A ⊗ D)).hom ≫
          (D ◁ (α_ D A D).inv) ≫ (D ◁ (S ▷ D)) ≫ (D ◁ (α_ A D D).hom) ≫ (α_ D A (D ⊗ D)).inv := by
        unfold passCable hostPass
        monoidal
    _ = (α_ D D (D ⊗ A)).hom ≫ (D ◁ (α_ D D A).inv) ≫ (D ◁ (R ▷ A)) ≫ (D ◁ (α_ D D A).hom) ≫
          (α_ D D (D ⊗ A)).inv ≫ (R ▷ (D ⊗ A)) ≫ ((D ⊗ D) ◁ S) ≫ (α_ D D (A ⊗ D)).hom ≫
          (D ◁ (α_ D A D).inv) ≫ (D ◁ (S ▷ D)) ≫ (D ◁ (α_ A D D).hom) ≫ (α_ D A (D ⊗ D)).inv := by
        rw [whisker_exchange_assoc]
    _ = _ := by
        unfold passCable
        monoidal

/-- **A map of a pair passing the cables of `R` through `D` and of `S` through `A` passes the cable of
the transported S-host passage.** -/
theorem passCable_conjPass_hostPass_comm {D A Zo : C} (φ : D ⊗ A ≅ Zo) (R : D ⊗ D ⟶ D ⊗ D)
    (S : D ⊗ A ⟶ A ⊗ D) {f : D ⊗ D ⟶ D ⊗ D}
    (hR : (f ▷ D) ≫ passCable R R = passCable R R ≫ (D ◁ f))
    (hS : (f ▷ A) ≫ passCable S S = passCable S S ≫ (A ◁ f)) :
    (f ▷ Zo) ≫ passCable (conjPass φ (hostPass R S)) (conjPass φ (hostPass R S)) =
      passCable (conjPass φ (hostPass R S)) (conjPass φ (hostPass R S)) ≫ (Zo ◁ f) := by
  rw [passCable_conjPass, passCable_hostPass]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hR,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hS,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc, whisker_exchange]

end Monoidal

section Dagger

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A map of a pair passing a passage cabled over the pair passes the reversed cable**: the cable of
the reverse `Γ^*` (the passed object through both letters) is the adjoint of the cable of `Γ`. -/
theorem mateCable_comm_of_passCable {D Z : C} (Γ : Passage d D Z) {f : D ⊗ D ⟶ D ⊗ D}
    (h : (f ▷ Z) ≫ passCable Γ.map Γ.map = passCable Γ.map Γ.map ≫ (Z ◁ f)) :
    (Z ◁ f) ≫ mateCable (d.adjoint Γ.map) (d.adjoint Γ.map) =
      mateCable (d.adjoint Γ.map) (d.adjoint Γ.map) ≫ (f ▷ Z) := by
  have hadj : d.adjoint (mateCable (d.adjoint Γ.map) (d.adjoint Γ.map)) = passCable Γ.map Γ.map := by
    rw [adjoint_mateCable, d.adjoint_adjoint]
    rfl
  have hu := mateCable_unitary (d := d) (s₁ := d.adjoint Γ.map) (s₂ := d.adjoint Γ.map)
    ⟨(Passage.reverse Γ).unitary_left, (Passage.reverse Γ).unitary_right⟩
    ⟨(Passage.reverse Γ).unitary_left, (Passage.reverse Γ).unitary_right⟩
  rw [hadj] at hu
  calc (Z ◁ f) ≫ mateCable (d.adjoint Γ.map) (d.adjoint Γ.map)
      = mateCable (d.adjoint Γ.map) (d.adjoint Γ.map) ≫ passCable Γ.map Γ.map ≫ (Z ◁ f) ≫
          mateCable (d.adjoint Γ.map) (d.adjoint Γ.map) := by rw [reassoc_of% hu.1]
    _ = mateCable (d.adjoint Γ.map) (d.adjoint Γ.map) ≫ (f ▷ Z) ≫ passCable Γ.map Γ.map ≫
          mateCable (d.adjoint Γ.map) (d.adjoint Γ.map) := by rw [← reassoc_of% h]
    _ = _ := by rw [hu.2, Category.comp_id]

/-- **A map of a pair commutes with the position on both letters** when the position commutes with the
letter. -/
theorem tensor_unitLeft_comm {z : 𝟙_ C ⟶ 𝟙_ C} {D : C} (hz : UnitCommutes z D) (f : D ⊗ D ⟶ D ⊗ D) :
    f ≫ (unitLeft z D ⊗ₘ unitLeft z D) = (unitLeft z D ⊗ₘ unitLeft z D) ≫ f := by
  have e : unitLeft z D ⊗ₘ unitLeft z D = unitLeft z (D ⊗ D) ≫ unitLeft z (D ⊗ D) := by
    rw [MonoidalCategory.tensorHom_def, whiskerLeft_unitLeft, ← unitLeft_eq_unitRight hz,
      unitLeft_whiskerRight]
  rw [e, ← Category.assoc, ← unitLeft_natural z f, Category.assoc, ← unitLeft_natural z f, ← Category.assoc]

end Dagger

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The matrix of the cable over a pair**: for a passage `g : P ⊗ Q → Q ⊗ P`, the two letters of
`P ⊗ P` pass `Q`, the second letter first. -/
def pairCableMat (g : Matrix (Y × X) (X × Y) ℂ) : Matrix (Y × (X × X)) ((X × X) × Y) ℂ :=
  (Carrier.assocMat Y X X)ᴴ * (g ⊗ₖ (1 : Matrix X X ℂ)) * Carrier.assocMat X Y X *
    ((1 : Matrix X X ℂ) ⊗ₖ g) * (Carrier.assocMat X X Y)ᴴ

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r₀ : ℕ} {V : Matrix (Fin k) (Fin r₀) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)

section PairCable

variable {P : F.Carrier X} {Q : F.Carrier Y} (pP : CPass R V P) (pQ : CPass R V Q)
  (pPP : CPass R V (P.tensor P)) (pPP_Q : CPass R V ((P.tensor P).tensor Q))
  (pQ_PP : CPass R V (Q.tensor (P.tensor P)))

/-- The pair map of `A`, whiskered by the opened carrier of `Q`, followed by the left triple map is
    the left triple map of `A` tensored with the identity. -/
theorem pairMap_whiskerRight_tripleL {A : Matrix (X × X) (X × X) ℂ}
    (hA : Carrier.Hom (P.tensor P) (P.tensor P) A) :
    (pairMap R hV hp P pP pPP hA ▷ FO R hV hp Q pQ) ≫ tripleL R hV hp P P Q pP pP pQ pPP pPP_Q =
      tripleL R hV hp P P Q pP pP pQ pPP pPP_Q ≫
        carrierHom R hV hp (hA.kron (Carrier.Hom.id Q)) pPP_Q pPP_Q := by
  unfold pairMap tripleL
  simp only [comp_whiskerRight, Category.assoc]
  rw [← comp_whiskerRight_assoc (carrierTensorIso R P P hV hp pP pP pPP).inv
      (carrierTensorIso R P P hV hp pP pP pPP).hom, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    nat_left Q hA pPP pPP pQ pPP_Q pPP_Q]

/-- The opened carrier of `Q` whiskered by the pair map of `A`, followed by the right triple map,
    is the right triple map of the identity tensored with `A`. -/
theorem whiskerLeft_pairMap_tripleR {A : Matrix (X × X) (X × X) ℂ}
    (hA : Carrier.Hom (P.tensor P) (P.tensor P) A) :
    (FO R hV hp Q pQ ◁ pairMap R hV hp P pP pPP hA) ≫ tripleR R hV hp Q P P pQ pP pP pPP pQ_PP =
      tripleR R hV hp Q P P pQ pP pP pPP pQ_PP ≫
        carrierHom R hV hp ((Carrier.Hom.id Q).kron hA) pQ_PP pQ_PP := by
  unfold pairMap tripleR
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc _ (carrierTensorIso R P P hV hp pP pP pPP).inv
      (carrierTensorIso R P P hV hp pP pP pPP).hom, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, nat_right Q hA pQ pPP pPP pQ_PP pQ_PP]

variable (pPQ : CPass R V (P.tensor Q)) (pQP : CPass R V (Q.tensor P))
  (pP_PQ : CPass R V (P.tensor (P.tensor Q))) (pP_QP : CPass R V (P.tensor (Q.tensor P)))
  (pPQ_P : CPass R V ((P.tensor Q).tensor P)) (pQP_P : CPass R V ((Q.tensor P).tensor P))

include pPP_Q pQ_PP pP_PQ pP_QP pPQ_P pQP_P in
/-- **The opened cable over a pair is the opening of the matrix cable**, through the comparisons of
the words of three letters. -/
theorem passCable_tensorOpened {g : Matrix (Y × X) (X × Y) ℂ} (hg : Carrier.Hom (P.tensor Q) (Q.tensor P) g) :
    passCable (tensorOpened R hV hp hg pP pQ pPQ pQ pP pQP) (tensorOpened R hV hp hg pP pQ pPQ pQ pP pQP) ≫
        tripleR R hV hp Q P P pQ pP pP pPP pQ_PP =
      tripleL R hV hp P P Q pP pP pQ pPP pPP_Q ≫
        carrierHom R hV hp ((((((Carrier.Hom.assoc P P Q).adjoint.comp ((Carrier.Hom.id P).kron hg)).comp
          (Carrier.Hom.assoc P Q P)).comp (hg.kron (Carrier.Hom.id P))).comp (Carrier.Hom.assoc Q P P).adjoint))
          pPP_Q pQ_PP := by
  unfold passCable
  simp only [Category.assoc]
  rw [push_assoc Q P P pQ pP pP pQP pPP pQP_P pQ_PP,
    reassoc_of% (push_whiskerRight P hg pP pQ pPQ pQ pP pQP pP pPQ_P pQP_P),
    reassoc_of% (push_assocInv P Q P pP pQ pP pPQ pQP pPQ_P pP_QP),
    reassoc_of% (push_whiskerLeft P hg pP pP pQ pPQ pQ pP pQP pP_PQ pP_QP),
    reassoc_of% (push_assoc P P Q pP pP pQ pPP pPQ pPP_Q pP_PQ)]
  simp only [carrierHom_comp]
  congr 1
  apply carrierHom_congr
  simp only [Matrix.mul_assoc]

include pPP_Q pQ_PP pP_PQ pP_QP pPQ_P pQP_P in
/-- **A carrier map of the pair passes the opened cable** when it commutes with the matrix cable. -/
theorem pairMap_passCable {g : Matrix (Y × X) (X × Y) ℂ} (hg : Carrier.Hom (P.tensor Q) (Q.tensor P) g)
    {A : Matrix (X × X) (X × X) ℂ} (hA : Carrier.Hom (P.tensor P) (P.tensor P) A)
    (hmat : pairCableMat g * (A ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ A) * pairCableMat g) :
    (pairMap R hV hp P pP pPP hA ▷ FO R hV hp Q pQ) ≫
        passCable (tensorOpened R hV hp hg pP pQ pPQ pQ pP pQP) (tensorOpened R hV hp hg pP pQ pPQ pQ pP pQP) =
      passCable (tensorOpened R hV hp hg pP pQ pPQ pQ pP pQP) (tensorOpened R hV hp hg pP pQ pPQ pQ pP pQP) ≫
        (FO R hV hp Q pQ ◁ pairMap R hV hp P pP pPP hA) := by
  have : Mono (tripleR R hV hp Q P P pQ pP pP pPP pQ_PP) := by
    unfold tripleR
    infer_instance
  apply (cancel_mono (tripleR R hV hp Q P P pQ pP pP pPP pQ_PP)).mp
  simp only [Category.assoc]
  rw [whiskerLeft_pairMap_tripleR R hV hp pP pQ pPP pQ_PP hA,
    reassoc_of% (passCable_tensorOpened R hV hp pP pQ pPP pPP_Q pQ_PP pPQ pQP pP_PQ pP_QP pPQ_P pQP_P hg),
    passCable_tensorOpened R hV hp pP pQ pPP pPP_Q pQ_PP pPQ pQP pP_PQ pP_QP pPQ_P pQP_P hg,
    reassoc_of% (pairMap_whiskerRight_tripleL R hV hp pP pQ pPP pPP_Q hA)]
  simp only [carrierHom_comp]
  congr 1
  apply carrierHom_congr
  unfold pairCableMat at hmat
  simp only [Matrix.mul_assoc] at hmat ⊢
  exact hmat

end PairCable

section SHost

variable {P : F.Carrier X} {Q : F.Carrier Y} {μD : Matrix X (X × X) ℂ} {μA : Matrix Y (Y × Y) ℂ}
  {uD : Matrix X Unit ℂ} {uA : Matrix Y Unit ℂ} {r : Matrix (X × X) (X × X) ℂ}
  {s : Matrix (Y × X) (X × Y) ℂ} {u : Matrix (X × Y) (Y × X) ℂ}
  (hr : Carrier.Hom (P.tensor P) (P.tensor P) r) (hs : Carrier.Hom (P.tensor Q) (Q.tensor P) s)

variable {R hV hp} (L : SHostMatrixLaws μD μA uD uA r s u) (π : SHostPasses R (V := V) P Q)

/-- **A carrier map of the pair commuting with the cables of `R_L` through `D_L` and of `S` through
`A_R` passes the opened S-host cabled over the pair.** -/
theorem pairMap_shostCable₂ {A : Matrix (X × X) (X × X) ℂ} (hA : Carrier.Hom (P.tensor P) (P.tensor P) A)
    (hmatR : pairCableMat r * (A ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ A) * pairCableMat r)
    (hmatS : pairCableMat s * (A ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ A) * pairCableMat s) :
    (pairMap R hV hp P π.pP π.pPP hA ▷ FO R hV hp (P.tensor Q) π.pPQ) ≫
        passCable (shostPassage hr hs L π).map (shostPassage hr hs L π).map =
      passCable (shostPassage hr hs L π).map (shostPassage hr hs L π).map ≫
        (FO R hV hp (P.tensor Q) π.pPQ ◁ pairMap R hV hp P π.pP π.pPP hA) := by
  rw [shostPassage_map]
  exact passCable_conjPass_hostPass_comm _ _ _
    (pairMap_passCable R hV hp π.pP π.pP π.pPP π.pPP_P π.pP_PP π.pPP π.pPP π.pP_PP π.pP_PP π.pPP_P
      π.pPP_P hr hA hmatR)
    (pairMap_passCable R hV hp π.pP π.pQ π.pPP π.pPP_Q π.pQ_PP π.pPQ π.pQP π.pP_PQ π.pP_QP π.pPQ_P
      π.pQP_P hs hA hmatS)

end SHost

end SymPlGH.Evaluation.Odd.Fine

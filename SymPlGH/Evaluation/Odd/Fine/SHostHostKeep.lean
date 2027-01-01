module

public import SymPlGH.Evaluation.Odd.Fine.SHostKeep
public import SymPlGH.Evaluation.Odd.Fine.SHostAssembly
public import SymPlGH.Evaluation.Odd.Chains.HostRL
public import SymPlGH.Evaluation.Odd.Chains.BimHostIso
public import SymPlGH.Evaluation.Odd.Chains.ChainCornerKeep
public import SymPlGH.Evaluation.Odd.Chains.MoritaWire

@[expose] public section

attribute [local simp] Function.swap

/-!
# The S-host of the host data keeps the corner curries (Section 15)

Section 15 (the `p`-corner of `F(c^S)` is a passage of `P_p:= p calA` through `E_p`; on
the corner `pWp (pWp)^v = pK ⊗ End(U Y)` it is `I ⊗ U c^ U^*`).

* `keep_of_cut`: in a monoidal dagger category, if a passage `Γ` of `D'` keeps `T : Y → Z` acting as `O`,
  then it keeps `J = c κ T` cut by a unit projection `p` on both sides, for `κ`, `k` with ranges the left
  actions of `p`, acting as `(k ⊗ κ) O (κ^* ⊗ k^*)`;
* `shostHost_corner_keep`: at the opened S-host (`shostHost`), the corner passage of the descended probe
  keeps every family of curries `j` whose host image is `c κ F(t)` cut by `p`, when the S-host keeps
  `F(t)` on matrices (`shostPassage_keep`); this is the hypothesis `hkeep` of `chiL_corner` with
  `j = seedCurry v ιp`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

section Monoidal

universe u' v'

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- For an idempotent scalar `p`, its right unit action on `X` is idempotent. -/
theorem unitRight_idem' {p : 𝟙_ C ⟶ 𝟙_ C} (hp : p ≫ p = p) (X : C) :
    unitRight p X ≫ unitRight p X = unitRight p X := by
  unfold unitRight
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hp]

/-- **A passage keeping a map keeps its two-sided cuts** (Section 15). -/
theorem keep_of_cut (p : 𝟙_ C ⟶ 𝟙_ C) (hp : p ≫ p = p) {E D' Mp Y Z : C} (k : E ⟶ D') (κ : Mp ⟶ Y)
    (T : Y ⟶ Z) (Γ : D' ⊗ Z ⟶ Z ⊗ D') (O : D' ⊗ Y ⟶ Y ⊗ D') (hO : (D' ◁ T) ≫ Γ = O ≫ (T ▷ D'))
    (hk : d.adjoint k ≫ k = unitLeft p D') (hκ : d.adjoint κ ≫ κ = unitLeft p Y)
    (hpD : UnitCommutes p D') (c : ℂ) :
    (k ⊗ₘ (c • (κ ≫ T ≫ unitLeft p Z ≫ unitRight p Z))) ≫ Γ =
      ((k ⊗ₘ κ) ≫ O ≫ (d.adjoint κ ⊗ₘ d.adjoint k)) ≫
        ((c • (κ ≫ T ≫ unitLeft p Z ≫ unitRight p Z)) ⊗ₘ k) := by
  set J := κ ≫ T ≫ unitLeft p Z ≫ unitRight p Z with hJ
  have hl : k ⊗ₘ (c • J) = c • (k ⊗ₘ J) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def k J,
      MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
  have hr : (c • J) ⊗ₘ k = c • (J ⊗ₘ k) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def J k,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
  rw [hl, hr, Linear.smul_comp, Linear.comp_smul]
  congr 1
  have hD : unitLeft p D' = unitRight p D' := hpD
  have e3 : unitLeft p Z ▷ D' = unitLeft p (Z ⊗ D') := unitLeft_whiskerRight p Z D'
  have e4 : unitRight p Z ▷ D' = unitRight p (Z ⊗ D') := by
    rw [← whiskerLeft_unitLeft, hD, Chains.MoritaWire.unitRight_tensor]
  have nf : (k ⊗ₘ J) ≫ Γ =
      (k ⊗ₘ κ) ≫ O ≫ (T ▷ D') ≫ (unitLeft p Z ▷ D') ≫ (unitRight p Z ▷ D') := by
    have e1 : D' ◁ unitLeft p Z = unitLeft p (D' ⊗ Z) := by
      rw [whiskerLeft_unitLeft, ← hD, unitLeft_whiskerRight]
    have e2 : D' ◁ unitRight p Z = unitRight p (D' ⊗ Z) := (Chains.MoritaWire.unitRight_tensor (p := p) D' Z).symm
    rw [hJ, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def k κ]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [e1, e2, unitRight_natural, ← Category.assoc (unitLeft p (D' ⊗ Z)), unitLeft_natural, e3, e4]
    simp only [Category.assoc]
    rw [reassoc_of% hO]
  rw [nf]
  have e5 : (d.adjoint κ ⊗ₘ d.adjoint k) ≫ (J ⊗ₘ k) =
      (T ▷ D') ≫ (unitLeft p Z ▷ D') ≫ (unitRight p Z ▷ D') := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, hk, hJ, ← Category.assoc, hκ,
      ← Category.assoc (unitLeft p Y), unitLeft_natural, Category.assoc, ← Category.assoc (unitLeft p Z),
      unitLeft_idem' hp, MonoidalCategory.tensorHom_def, whiskerLeft_unitLeft]
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight, unitRight_idem' hp]
  simp only [Category.assoc]
  rw [e5]

/-- **The cut of a unitary passage to the corners is a coisometry** (Section 15): for isometries `k`,
`κ` with ranges the left actions of `p` and a unitary `O`, `c_p = (k ⊗ κ) O (κ^* ⊗ k^*)` satisfies
`c_p^* c_p = 1`. -/
theorem cut_coisometry (p : 𝟙_ C ⟶ 𝟙_ C) (hp : p ≫ p = p) {E D' Mp Y : C} (k : E ⟶ D') (κ : Mp ⟶ Y)
    (O : D' ⊗ Y ⟶ Y ⊗ D') (hO : d.adjoint O ≫ O = 𝟙 _)
    (hk : d.adjoint k ≫ k = unitLeft p D') (hκ : d.adjoint κ ≫ κ = unitLeft p Y)
    (hk1 : k ≫ d.adjoint k = 𝟙 E) (hκ1 : κ ≫ d.adjoint κ = 𝟙 Mp) (hpD : UnitCommutes p D') :
    d.adjoint ((k ⊗ₘ κ) ≫ O ≫ (d.adjoint κ ⊗ₘ d.adjoint k)) ≫
      ((k ⊗ₘ κ) ≫ O ≫ (d.adjoint κ ⊗ₘ d.adjoint k)) = 𝟙 _ := by
  have hD : unitLeft p D' = unitRight p D' := hpD
  have hadj : d.adjoint ((k ⊗ₘ κ) ≫ O ≫ (d.adjoint κ ⊗ₘ d.adjoint k)) =
      (κ ⊗ₘ k) ≫ d.adjoint O ≫ (d.adjoint k ⊗ₘ d.adjoint κ) := by
    have hat : ∀ {A B A' B' : C} (f : A ⟶ B) (g : A' ⟶ B'), d.adjoint (f ⊗ₘ g) = d.adjoint f ⊗ₘ d.adjoint g := by
      intro A B A' B' f g
      rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
        MonoidalCategory.tensorHom_def']
    rw [d.adjoint_comp, d.adjoint_comp, hat, hat, d.adjoint_adjoint, d.adjoint_adjoint, Category.assoc]
  have hmid : (d.adjoint k ⊗ₘ d.adjoint κ) ≫ (k ⊗ₘ κ) = unitLeft p (D' ⊗ Y) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, hk, hκ, MonoidalCategory.tensorHom_def,
      whiskerLeft_unitLeft, ← hD, unitLeft_whiskerRight, unitLeft_idem' hp]
  have hκp : κ ≫ unitLeft p Y = κ := by rw [← hκ, ← Category.assoc, hκ1, Category.id_comp]
  rw [hadj]
  simp only [Category.assoc]
  rw [reassoc_of% hmid, ← Category.assoc (d.adjoint O), ← unitLeft_natural, Category.assoc,
    reassoc_of% hO, ← unitLeft_whiskerRight, ← MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id, hκp,
    MonoidalCategory.tensorHom_comp_tensorHom, hκ1, hk1, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_whiskerRight]

end Monoidal

section Resolution

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r₀ : ℕ} {V : Matrix (Fin k) (Fin r₀) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {P : F.Carrier X} {Q : F.Carrier Y} {μD : Matrix X (X × X) ℂ} {μA : Matrix Y (Y × Y) ℂ}
  {uD : Matrix X Unit ℂ} {uA : Matrix Y Unit ℂ} {r : Matrix (X × X) (X × X) ℂ}
  {s : Matrix (Y × X) (X × Y) ℂ} {u : Matrix (X × Y) (Y × X) ℂ}
  {hμD : Carrier.Hom (P.tensor P) P μD} {hμA : Carrier.Hom (Q.tensor Q) Q μA}
  {huD : Carrier.Hom (Carrier.unitC F) P uD} {huA : Carrier.Hom (Carrier.unitC F) Q uA}
  {hr : Carrier.Hom (P.tensor P) (P.tensor P) r} {hs : Carrier.Hom (P.tensor Q) (Q.tensor P) s}
  {hu : Carrier.Hom (Q.tensor P) (P.tensor Q) u}
  {L : SHostMatrixLaws μD μA uD uA r s u} {π : SHostPasses R (V := V) P Q}
  {hSD : SpecialDaggerFrobeniusMatrix μD uD 1} {μZ : Matrix (X × Y) ((X × Y) × (X × Y)) ℂ}
  {uZ : Matrix (X × Y) Unit ℂ} {hSZ : SpecialDaggerFrobeniusMatrix μZ uZ 1}
  {hμZ : Carrier.Hom ((P.tensor Q).tensor (P.tensor Q)) (P.tensor Q) μZ}
  {huZ : Carrier.Hom (Carrier.unitC F) (P.tensor Q) uZ}
  {A : EndAlgebra (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))}
  {hZmul : (letterAlg R (P.tensor Q) hSZ hV hp hμZ huZ π.pPQ).mul =
      ((carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ).inv ▷ FO R hV hp (P.tensor Q) π.pPQ) ≫
      ((FO R hV hp P π.pP ⊗ FO R hV hp Q π.pQ) ◁ (carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ).inv) ≫
      hostProd (openedCarrierProd P hμD π.pP π.pPP) (openedCarrierProd Q hμA π.pQ π.pQQ)
        (tensorOpened R hV hp hu π.pQ π.pP π.pQP π.pP π.pQ π.pPQ) ≫
      (carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ).hom}
  {hZunit : (letterAlg R (P.tensor Q) hSZ hV hp hμZ huZ π.pPQ).unit =
      hostUnit (openedUnitOf π.pU P huD π.pP) (openedUnitOf π.pU Q huA π.pQ) ≫
        (carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ).hom}
  {pc : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}
  {hpZ : UnitCommutes pc (letterAlg R (P.tensor Q) hSZ hV hp hμZ huZ π.pPQ).obj}
  {hpA : UnitCommutes pc (letterAlg R P hSD hV hp hμD huD π.pP).obj}
  {sE : A.M ⊗ A.Md ⟶ (letterAlg R (P.tensor Q) hSZ hV hp hμZ huZ π.pPQ).obj}
  {sr : sE ≫ BimCat.adj sE = 𝟙 _}
  {srange : BimCat.adj sE ≫ sE = unitLeft pc (letterAlg R (P.tensor Q) hSZ hV hp hμZ huZ π.pPQ).obj}
  {smul : (sE ▷ (A.M ⊗ A.Md)) ≫ ((letterAlg R (P.tensor Q) hSZ hV hp hμZ huZ π.pPQ).obj ◁ sE) ≫
      (letterAlg R (P.tensor Q) hSZ hV hp hμZ huZ π.pPQ).mul = A.mul ≫ sE}
  {sunit : (letterAlg R (P.tensor Q) hSZ hV hp hμZ huZ π.pPQ).unit ≫ BimCat.adj sE = A.unit}
  {E : BimCat (cornerRefFrobenius hV)} {kE : E ⟶ (letterAlg R P hSD hV hp hμD huD π.pP).obj}
  {kiso : kE ≫ BimCat.adj kE = 𝟙 E}
  {krange : BimCat.adj kE ≫ kE = unitLeft pc (letterAlg R P hSD hV hp hμD huD π.pP).obj}

end Resolution

end SymPlGH.Evaluation.Odd.Fine

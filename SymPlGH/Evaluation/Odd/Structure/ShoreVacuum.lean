module

public import SymPlGH.Evaluation.Odd.Structure.ShoreSide
public import SymPlGH.Evaluation.Odd.Chains.ProbeDescentLaws
public import SymPlGH.Evaluation.Odd.Chains.CornerCutComm
public import SymPlGH.Evaluation.Odd.Structure.CornerActRestrict

/-!
# The vacuum of the descended probe of a shore at a slot corner (Section 15)

Lemma 15.16 (`D_0 := P_0 D_R` and `A_0 := P_0 D_L` are the vacuum ranges, `P_0` is the average on classes of
size `s`, and `s_R^(1/2) mu_0` is the normalised coordinate COPY of the blocks; the copied points of the codes
are transparent through every eligible word, so the vacuum projections commute with `t`, and `B` and its
structure maps are natural for the passages of the reference, hence morphisms of the joint opening; `P_B` passes
the S-host and the seed cables and induces a projection by acting on the probe in the middle; the vacuum `C_0 =
D_0 ⊗_τ A_0` of the cut).

* `ShoreSide.Vacuum`: on the fine carrier `D` of a shore, a projection `P₀` with `s > 0`
  fixing the unit, with the exposed row `μ (P₀ ⊗ 1) μ^* = 1/s` and the vacuum row `μ (P₀ ⊗ P₀) μ^* = P₀/s` of the
  coordinate COPY, natural for the outer codes, and passed by the self-passage `r` and the passage `s` of `D` through
  `A` of the S-host on the passing slot.
* `Fine.tensorOpened_passing`, `Chains.hostPass_passing`, `Chains.conjPass_passing`, `Fine.shostPassage_passing`: an
  opened passage, the cabled S-host passage and its transport are natural for an opened map on the passing slot when
  their matrices are.
* At a slot whose sort is the own code of the shore (namespace `ShoreSide`): the opened vacuum `F(P₀)` of `calA = F(D)`
  (`vacOpen`) has the unit, exposed and vacuum laws of the corner algebra, commutes with the corner projection and
  with the S-host passage (`vacOpen_host`); its cut to the position `p` descends to **the vacuum of the descended
  probe** (`probeVac`), self-adjoint, idempotent, fixing the unit of `P`, with the exposed row
  `μ_P^* (Π₀ ⊗ 1) μ_P = 1/s` and the vacuum row `μ_P^* (Π₀ ⊗ Π₀) μ_P = Π₀/s`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

namespace Chains

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The cabled S-host passage is natural for a map of its passing strand** passed by both factors. -/
theorem hostPass_passing {D A : C} (R : D ⊗ D ⟶ D ⊗ D) (S : D ⊗ A ⟶ A ⊗ D) (f : D ⟶ D)
    (hR : (f ▷ D) ≫ R = R ≫ (D ◁ f)) (hS : (f ▷ A) ≫ S = S ≫ (A ◁ f)) :
    (f ▷ (D ⊗ A)) ≫ hostPass R S = hostPass R S ≫ ((D ⊗ A) ◁ f) := by
  unfold hostPass
  calc (f ▷ (D ⊗ A)) ≫ (α_ D D A).inv ≫ (R ▷ A) ≫ (α_ D D A).hom ≫ (D ◁ S) ≫ (α_ D A D).inv
      = (α_ D D A).inv ≫ (((f ▷ D) ≫ R) ▷ A) ≫ (α_ D D A).hom ≫ (D ◁ S) ≫ (α_ D A D).inv := by monoidal
    _ = (α_ D D A).inv ≫ ((R ≫ (D ◁ f)) ▷ A) ≫ (α_ D D A).hom ≫ (D ◁ S) ≫ (α_ D A D).inv := by rw [hR]
    _ = (α_ D D A).inv ≫ (R ▷ A) ≫ (α_ D D A).hom ≫ (D ◁ ((f ▷ A) ≫ S)) ≫ (α_ D A D).inv := by monoidal
    _ = (α_ D D A).inv ≫ (R ▷ A) ≫ (α_ D D A).hom ≫ (D ◁ (S ≫ (A ◁ f))) ≫ (α_ D A D).inv := by rw [hS]
    _ = ((α_ D D A).inv ≫ (R ▷ A) ≫ (α_ D D A).hom ≫ (D ◁ S) ≫ (α_ D A D).inv) ≫ ((D ⊗ A) ◁ f) := by
        monoidal

/-- **A passage read through an isomorphism stays natural for a map of its passing strand.** -/
theorem conjPass_passing {D X Zo : C} (φ : X ≅ Zo) (Γ' : D ⊗ X ⟶ X ⊗ D) (f : D ⟶ D)
    (h : (f ▷ X) ≫ Γ' = Γ' ≫ (X ◁ f)) : (f ▷ Zo) ≫ conjPass φ Γ' = conjPass φ Γ' ≫ (Zo ◁ f) := by
  unfold conjPass
  rw [← Category.assoc, ← MonoidalCategory.whisker_exchange, Category.assoc, reassoc_of% h,
    MonoidalCategory.whisker_exchange]
  simp only [Category.assoc]

end Chains

namespace Structure.Passage

universe u' v'

variable {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'}

/-- **The reverse of a passage natural for a map of its passing strand is natural for it on the passed slot.** -/
theorem reverse_comm_of {D' X' : C'} (Γ : Passage d' D' X') (f : D' ⟶ D')
    (h : (f ▷ X') ≫ Γ.map = Γ.map ≫ (X' ◁ f)) :
    (X' ◁ f) ≫ (Passage.reverse Γ).map = (Passage.reverse Γ).map ≫ (f ▷ X') := by
  change (X' ◁ f) ≫ d'.adjoint Γ.map = d'.adjoint Γ.map ≫ (f ▷ X')
  calc (X' ◁ f) ≫ d'.adjoint Γ.map = (d'.adjoint Γ.map ≫ Γ.map) ≫ (X' ◁ f) ≫ d'.adjoint Γ.map := by
        rw [Γ.unitary_right, Category.id_comp]
    _ = d'.adjoint Γ.map ≫ ((f ▷ X') ≫ Γ.map) ≫ d'.adjoint Γ.map := by
        rw [h]; simp only [Category.assoc]
    _ = d'.adjoint Γ.map ≫ (f ▷ X') := by
        rw [Category.assoc, Γ.unitary_left, Category.comp_id]

end Structure.Passage

namespace Fine

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r₀ : ℕ} {V : Matrix (Fin k) (Fin r₀) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **An opened passage is natural for an opened map of its passing strand** when its matrix passes the map. -/
theorem tensorOpened_passing {P : F.Carrier X} {Q : F.Carrier Y} {g : Matrix (Y × X) (X × Y) ℂ}
    (hg : Carrier.Hom (P.tensor Q) (Q.tensor P) g) {f : Matrix X X ℂ} (hf : Carrier.Hom P P f)
    (pP : CPass R V P) (pQ : CPass R V Q) (pPQ : CPass R V (P.tensor Q)) (pQP : CPass R V (Q.tensor P))
    (hgf : g * (f ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ f) * g) :
    (carrierHom R hV hp hf pP pP ▷ FO R hV hp Q pQ) ≫ tensorOpened R hV hp hg pP pQ pPQ pQ pP pQP =
      tensorOpened R hV hp hg pP pQ pPQ pQ pP pQP ≫ (FO R hV hp Q pQ ◁ carrierHom R hV hp hf pP pP) := by
  have nl := nat_left (R := R) (hV := hV) (hp := hp) Q hf pP pP pQ pPQ pPQ
  have nr := nat_right (R := R) (hV := hV) (hp := hp) Q hf pQ pP pP pQP pQP
  apply (cancel_mono (carrierTensorIso R Q P hV hp pQ pP pQP).hom).mp
  unfold tensorOpened
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% nl, nr, Iso.inv_hom_id_assoc, carrierHom_comp, carrierHom_comp]
  congr 1
  apply carrierHom_congr
  exact hgf

/-- **A matrix row opens to the row of the opened maps**: `μ (f ⊗ f) μ^* = c g` gives
`F(μ)^* (F(f) ⊗ F(f)) F(μ) = c F(g)` through the tensor comparison. -/
theorem carrierHom_row {P : F.Carrier X} {μ : Matrix X (X × X) ℂ} (hμ : Carrier.Hom (P.tensor P) P μ)
    {f : Matrix X X ℂ} (hf : Carrier.Hom P P f) (c : ℂ) (hcf : Carrier.Hom P P (c • f)) (pP : CPass R V P)
    (pPP : CPass R V (P.tensor P)) (h : μ * ((f ⊗ₖ f) * μᴴ) = c • f) :
    (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
        ((carrierTensorIso R P P hV hp pP pP pPP).hom ≫ carrierHom R hV hp hμ pPP pP) ≫
        (carrierHom R hV hp hf pP pP ⊗ₘ carrierHom R hV hp hf pP pP) ≫
        ((carrierTensorIso R P P hV hp pP pP pPP).hom ≫ carrierHom R hV hp hμ pPP pP) =
      c • carrierHom R hV hp hf pP pP := by
  have hiso : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
      (carrierTensorIso R P P hV hp pP pP pPP).hom = (carrierTensorIso R P P hV hp pP pP pPP).inv := rfl
  rw [(BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint_comp, adj_carrierHom,
    hiso, ← carrierHom_smul R hV hp hf c hcf pP pP,
    ← reassoc_of% (carrierTensorIso_natural R hV hp hf hf pP pP pPP pP pP pPP)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [carrierHom_comp, carrierHom_comp]
  exact carrierHom_congr R hV hp _ _ (by simpa only [Matrix.mul_assoc] using h) pP pP

/-- **A matrix exposed row opens to the exposed row of the opened maps**: `μ (f ⊗ 1) μ^* = c 1` gives
`F(μ)^* (F(f) ⊗ 1) F(μ) = c 1` through the tensor comparison. -/
theorem carrierHom_exposed {P : F.Carrier X} {μ : Matrix X (X × X) ℂ} (hμ : Carrier.Hom (P.tensor P) P μ)
    {f : Matrix X X ℂ} (hf : Carrier.Hom P P f) (c : ℂ) (hc1 : Carrier.Hom P P (c • (1 : Matrix X X ℂ)))
    (pP : CPass R V P) (pPP : CPass R V (P.tensor P)) (h : μ * ((f ⊗ₖ (1 : Matrix X X ℂ)) * μᴴ) = c • 1) :
    (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
        ((carrierTensorIso R P P hV hp pP pP pPP).hom ≫ carrierHom R hV hp hμ pPP pP) ≫
        (carrierHom R hV hp hf pP pP ▷ FO R hV hp P pP) ≫
        ((carrierTensorIso R P P hV hp pP pP pPP).hom ≫ carrierHom R hV hp hμ pPP pP) =
      c • 𝟙 (FO R hV hp P pP) := by
  have hiso : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
      (carrierTensorIso R P P hV hp pP pP pPP).hom = (carrierTensorIso R P P hV hp pP pP pPP).inv := rfl
  rw [(BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint_comp, adj_carrierHom,
    hiso, ← carrierHom_id R hV hp P pP,
    ← carrierHom_smul R hV hp (Carrier.Hom.id P) c hc1 pP pP,
    reassoc_of% (nat_left (R := R) (hV := hV) (hp := hp) P hf pP pP pP pPP pPP)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [carrierHom_comp, carrierHom_comp]
  exact carrierHom_congr R hV hp _ _ (by simpa only [Matrix.mul_assoc] using h) pP pP

/-- **A matrix fixing a unit opens to a map fixing the opened unit.** -/
theorem carrierHom_fixUnit {P : F.Carrier X} {u : Matrix X Unit ℂ} (hu : Carrier.Hom (Carrier.unitC F) P u)
    {f : Matrix X X ℂ} (hf : Carrier.Hom P P f) (pU : CPass R V (Carrier.unitC F)) (pP : CPass R V P)
    (h : f * u = u) :
    ((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hu pU pP) ≫ carrierHom R hV hp hf pP pP =
      (unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hu pU pP := by
  rw [Category.assoc, carrierHom_comp]
  congr 1
  exact carrierHom_congr R hV hp _ _ h pU pP

variable {P : F.Carrier X} {Q : F.Carrier Y} {μD : Matrix X (X × X) ℂ} {μA : Matrix Y (Y × Y) ℂ}
  {uD : Matrix X Unit ℂ} {uA : Matrix Y Unit ℂ} {r : Matrix (X × X) (X × X) ℂ}
  {s : Matrix (Y × X) (X × Y) ℂ} {u : Matrix (X × Y) (Y × X) ℂ}
  (hr : Carrier.Hom (P.tensor P) (P.tensor P) r) (hs : Carrier.Hom (P.tensor Q) (Q.tensor P) s)
  (L : SHostMatrixLaws μD μA uD uA r s u) (π : SHostPasses R (V := V) P Q)

/-- **The opened S-host passage is natural for an opened map of `calA` on its passing slot** when the self-passage
and the four-cycle pass the map. -/
theorem shostPassage_passing {f : Matrix X X ℂ} (hf : Carrier.Hom P P f)
    (hrf : r * (f ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ f) * r)
    (hsf : s * (f ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ f) * s) :
    (carrierHom R hV hp hf π.pP π.pP ▷ FO R hV hp (P.tensor Q) π.pPQ) ≫ (shostPassage hr hs L π).map =
      (shostPassage hr hs L π).map ≫ (FO R hV hp (P.tensor Q) π.pPQ ◁ carrierHom R hV hp hf π.pP π.pP) := by
  rw [shostPassage_map]
  apply conjPass_passing
  apply hostPass_passing
  · exact tensorOpened_passing hr hf π.pP π.pP π.pPP π.pPP hrf
  · exact tensorOpened_passing hs hf π.pP π.pQ π.pPQ π.pQP hsf

end Fine

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ}

/-- **The vacuum of the fine carrier of a shore** (Lemma 15.16): a projection `P₀` of `D` with
`s > 0`, fixing the unit, with the exposed and the vacuum rows of the coordinate COPY, natural for the codes of the
family, and passed by the self-passage `r` and the passage `s` of `D` through `A` on the passing slot. -/
structure ShoreSide.Vacuum (σ : ShoreSide F e pt q) where
  P₀ : Matrix σ.S σ.S ℂ
  s : ℕ
  s_pos : 0 < s
  herm : P₀ᴴ = P₀
  idem : P₀ * P₀ = P₀
  unit : P₀ * onesCol σ.S = onesCol σ.S
  exposed : (coordinateCopy (C := σ.S))ᴴ * (P₀ ⊗ₖ (1 : Matrix σ.S σ.S ℂ)) * coordinateCopy (C := σ.S) =
    ((s : ℂ))⁻¹ • (1 : Matrix σ.S σ.S ℂ)
  row : (coordinateCopy (C := σ.S))ᴴ * (P₀ ⊗ₖ P₀) * coordinateCopy (C := σ.S) = ((s : ℂ))⁻¹ • P₀
  hom : Carrier.Hom σ.D σ.D P₀
  r_pass : σ.r * (P₀ ⊗ₖ (1 : Matrix σ.S σ.S ℂ)) = ((1 : Matrix σ.S σ.S ℂ) ⊗ₖ P₀) * σ.r
  sm_pass : σ.sm * (P₀ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) = ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ P₀) * σ.sm

namespace ShoreSide

variable (σ : ShoreSide F e pt q) (ν : σ.Vacuum) (O : OuterOpening F) {r : ℕ}
  {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (i : Fin (O.n + 2)) (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W)
  (pWv : CPass O.res V σ.Wv)

/-- Scalar multiples of carrier maps of the shore are carrier maps. -/
theorem vacuum_hom_smul (c : ℂ) {f : Matrix σ.S σ.S ℂ} (hf : Carrier.Hom σ.D σ.D f) :
    Carrier.Hom σ.D σ.D (c • f) := fun t a b => by
  rw [Matrix.mul_smul, Matrix.smul_mul, hf t a b]

/-- **The opened vacuum** `F(P₀)` of `calA = F(D)`. -/
abbrev vacOpen : FO O.res hV hp σ.D pD ⟶ FO O.res hV hp σ.D pD := carrierHom O.res hV hp ν.hom pD pD

/-- The opened vacuum projection is self-adjoint. -/
theorem vacOpen_adjoint :
    (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (σ.vacOpen ν O hV hp pD) =
      σ.vacOpen ν O hV hp pD := by
  rw [adj_carrierHom]
  exact carrierHom_congr O.res hV hp _ _ ν.herm pD pD

/-- The opened vacuum projection is idempotent. -/
theorem vacOpen_idem : σ.vacOpen ν O hV hp pD ≫ σ.vacOpen ν O hV hp pD = σ.vacOpen ν O hV hp pD := by
  rw [carrierHom_comp]
  exact carrierHom_congr O.res hV hp _ _ ν.idem pD pD

/-- **The opened vacuum fixes the opened unit of `D`.** -/
theorem vacOpen_unit :
    ((unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
        carrierHom O.res hV hp (hom_onesCol σ.D σ.D_rowUnit) (passesCarrier_unitC O.res hV hp) pD) ≫
        σ.vacOpen ν O hV hp pD =
      (unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
        carrierHom O.res hV hp (hom_onesCol σ.D σ.D_rowUnit) (passesCarrier_unitC O.res hV hp) pD :=
  carrierHom_fixUnit (hom_onesCol σ.D σ.D_rowUnit) ν.hom (passesCarrier_unitC O.res hV hp) pD ν.unit

/-- **The vacuum row of the opened vacuum** for the opened COPY of `D`: `μ^* (F(P₀) ⊗ F(P₀)) μ = F(P₀) / s`. -/
theorem vacOpen_row :
    (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
        ((carrierTensorIso O.res σ.D σ.D hV hp pD pD (passesCarrier_tensor O.res hV hp σ.D σ.D pD pD)).hom ≫
          carrierHom O.res hV hp (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic)
            (passesCarrier_tensor O.res hV hp σ.D σ.D pD pD) pD) ≫
        (σ.vacOpen ν O hV hp pD ⊗ₘ σ.vacOpen ν O hV hp pD) ≫
        ((carrierTensorIso O.res σ.D σ.D hV hp pD pD (passesCarrier_tensor O.res hV hp σ.D σ.D pD pD)).hom ≫
          carrierHom O.res hV hp (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic)
            (passesCarrier_tensor O.res hV hp σ.D σ.D pD pD) pD) =
      ((ν.s : ℂ))⁻¹ • σ.vacOpen ν O hV hp pD :=
  carrierHom_row (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic) ν.hom _ (σ.vacuum_hom_smul _ ν.hom) pD
    (passesCarrier_tensor O.res hV hp σ.D σ.D pD pD) (by simpa only [Matrix.mul_assoc, Matrix.conjTranspose_conjTranspose] using ν.row)

/-- **The exposed row of the opened vacuum** for the opened COPY of `D`: `μ^* (F(P₀) ⊗ 1) μ = 1 / s`. -/
theorem vacOpen_exposed :
    (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
        ((carrierTensorIso O.res σ.D σ.D hV hp pD pD (passesCarrier_tensor O.res hV hp σ.D σ.D pD pD)).hom ≫
          carrierHom O.res hV hp (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic)
            (passesCarrier_tensor O.res hV hp σ.D σ.D pD pD) pD) ≫
        (σ.vacOpen ν O hV hp pD ▷ FO O.res hV hp σ.D pD) ≫
        ((carrierTensorIso O.res σ.D σ.D hV hp pD pD (passesCarrier_tensor O.res hV hp σ.D σ.D pD pD)).hom ≫
          carrierHom O.res hV hp (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic)
            (passesCarrier_tensor O.res hV hp σ.D σ.D pD pD) pD) =
      ((ν.s : ℂ))⁻¹ • 𝟙 (FO O.res hV hp σ.D pD) :=
  carrierHom_exposed (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic) ν.hom _
    (σ.vacuum_hom_smul _ (Carrier.Hom.id σ.D)) pD (passesCarrier_tensor O.res hV hp σ.D σ.D pD pD)
    (by simpa only [Matrix.mul_assoc, Matrix.conjTranspose_conjTranspose] using ν.exposed)

variable (hi : O.sort i = e σ.s)

/-- The corner `p calA` of the S-host, as a central split of `calA`. -/
abbrev vacSplit : CentralSplit (σ.shoreHost O hV hp i pD pA pW pWv hi).cA :=
  positionSplit (σ.shoreHost O hV hp i pD pA pW pWv hi).cA (σ.shoreHost O hV hp i pD pA pW pWv hi).p
    (σ.shoreHost O hV hp i pD pA pW pWv hi).hpA (σ.shoreHost O hV hp i pD pA pW pWv hi).k
    (σ.shoreHost O hV hp i pD pA pW pWv hi).kiso (σ.shoreHost O hV hp i pD pA pW pWv hi).krange

/-- The opened vacuum as an endomorphism of the algebra `calA` of the S-host. -/
abbrev vacA : (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.obj ⟶ (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.obj :=
  σ.vacOpen ν O hV hp pD

/-- **The opened vacuum commutes with the cut by the position.** -/
theorem vacA_keeps : (σ.vacSplit O hV hp i pD pA pW pWv hi).Keeps (σ.vacA ν O hV hp i pD pA pW pWv hi) := by
  unfold CentralSplit.Keeps
  have hk := (σ.shoreHost O hV hp i pD pA pW pWv hi).krange
  change σ.vacA ν O hV hp i pD pA pW pWv hi ≫ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
      (σ.shoreHost O hV hp i pD pA pW pWv hi).k ≫ (σ.shoreHost O hV hp i pD pA pW pWv hi).k =
    ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (σ.shoreHost O hV hp i pD pA pW pWv hi).k ≫
      (σ.shoreHost O hV hp i pD pA pW pWv hi).k) ≫ σ.vacA ν O hV hp i pD pA pW pWv hi
  rw [hk]
  exact (unitLeft_natural _ (σ.vacA ν O hV hp i pD pA pW pWv hi)).symm

/-- **The S-host passage of the corner commutes with the opened vacuum** (Lemma 15.16: `P_B` passes the S-host). -/
theorem vacA_host :
    ((σ.shoreHost O hV hp i pD pA pW pWv hi).corner.Z.obj ◁ σ.vacA ν O hV hp i pD pA pW pWv hi) ≫
        (σ.shoreHost O hV hp i pD pA pW pWv hi).corner.c.map =
      (σ.shoreHost O hV hp i pD pA pW pWv hi).corner.c.map ≫
        (σ.vacA ν O hV hp i pD pA pW pWv hi ▷ (σ.shoreHost O hV hp i pD pA pW pWv hi).corner.Z.obj) :=
  Structure.Passage.reverse_comm_of _ _
    (shostPassage_passing σ.r_hom σ.s_hom σ.laws (σ.hostPasses O hV hp pD pA) ν.hom ν.r_pass ν.sm_pass)

/-- The cut of the opened vacuum to the position: `k F(P₀) k^*` on `p calA`. -/
abbrev vacCut : (σ.shoreProbe O hV hp i pD pA pW pWv hi).DF.obj ⟶ (σ.shoreProbe O hV hp i pD pA pW pWv hi).DF.obj :=
  (σ.vacSplit O hV hp i pD pA pW pWv hi).cut (σ.vacA ν O hV hp i pD pA pW pWv hi)

/-- **The cut vacuum commutes with the host passage of the descended probe.** -/
theorem vacCut_hostComm :
    (σ.shoreProbe O hV hp i pD pA pW pWv hi).HostComm (σ.vacCut ν O hV hp i pD pA pW pWv hi) :=
  HostCorner.hostComm_cut (σ.shoreHost O hV hp i pD pA pW pWv hi).corner (σ.shoreEnd_laws O hV hp i pW hi)
    (σ.shoreEnd_snake O hV hp i pW) (σ.shoreProbeObj O hV hp i pD pA pW pWv hi)
    (σ.shoreProbeι O hV hp i pD pA pW pWv hi) (σ.shoreProbe O hV hp i pD pA pW pWv hi).iso
    (σ.shoreProbe O hV hp i pD pA pW pWv hi).range (σ.vacA_host ν O hV hp i pD pA pW pWv hi)
    (σ.vacA_keeps ν O hV hp i pD pA pW pWv hi)

/-- **The vacuum of the descended probe** at the position (Lemma 15.16): the descent of the cut of the
opened vacuum `F(P₀)`. -/
def probeVac : σ.shoreProbeObj O hV hp i pD pA pW pWv hi ⟶ σ.shoreProbeObj O hV hp i pD pA pW pWv hi :=
  (σ.shoreProbe O hV hp i pD pA pW pWv hi).descend (σ.vacCut ν O hV hp i pD pA pW pWv hi)

/-- The vacuum cut of the shore probe is self-adjoint. -/
theorem vacCut_adjoint :
    (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (σ.vacCut ν O hV hp i pD pA pW pWv hi) =
      σ.vacCut ν O hV hp i pD pA pW pWv hi :=
  ((σ.vacSplit O hV hp i pD pA pW pWv hi).cut_adjoint (σ.vacA ν O hV hp i pD pA pW pWv hi)).trans
    (congrArg (σ.vacSplit O hV hp i pD pA pW pWv hi).cut (σ.vacOpen_adjoint ν O hV hp pD))

/-- The vacuum cut of the shore probe is idempotent. -/
theorem vacCut_idem :
    σ.vacCut ν O hV hp i pD pA pW pWv hi ≫ σ.vacCut ν O hV hp i pD pA pW pWv hi =
      σ.vacCut ν O hV hp i pD pA pW pWv hi :=
  ((σ.vacSplit O hV hp i pD pA pW pWv hi).cut_comp (σ.vacA_keeps ν O hV hp i pD pA pW pWv hi)).trans
    (congrArg (σ.vacSplit O hV hp i pD pA pW pWv hi).cut (σ.vacOpen_idem ν O hV hp pD))

/-- **The vacuum of the probe is self-adjoint.** -/
theorem probeVac_adjoint :
    (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (σ.probeVac ν O hV hp i pD pA pW pWv hi) =
      σ.probeVac ν O hV hp i pD pA pW pWv hi :=
  ((σ.shoreProbe O hV hp i pD pA pW pWv hi).descend_adjoint (σ.shoreEnd_evNorm O hV hp i pW hi)
    (σ.vacCut_hostComm ν O hV hp i pD pA pW pWv hi)).symm.trans
    (congrArg (σ.shoreProbe O hV hp i pD pA pW pWv hi).descend (σ.vacCut_adjoint ν O hV hp i pD pA pW pWv hi))

/-- **The vacuum of the probe is idempotent.** -/
theorem probeVac_idem :
    σ.probeVac ν O hV hp i pD pA pW pWv hi ≫ σ.probeVac ν O hV hp i pD pA pW pWv hi =
      σ.probeVac ν O hV hp i pD pA pW pWv hi :=
  ((σ.shoreProbe O hV hp i pD pA pW pWv hi).descend_comp (σ.shoreEnd_evNorm O hV hp i pW hi)
    (σ.vacCut_hostComm ν O hV hp i pD pA pW pWv hi) (σ.vacCut_hostComm ν O hV hp i pD pA pW pWv hi)).symm.trans
    (congrArg (σ.shoreProbe O hV hp i pD pA pW pWv hi).descend (σ.vacCut_idem ν O hV hp i pD pA pW pWv hi))


/-- The product of the algebra `calA` of the S-host is the opened coordinate COPY of `D`. -/
theorem shoreHost_cA_mul : (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.mul =
    (carrierTensorIso O.res σ.D σ.D hV hp pD pD (passesCarrier_tensor O.res hV hp σ.D σ.D pD pD)).hom ≫
      carrierHom O.res hV hp (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic)
        (passesCarrier_tensor O.res hV hp σ.D σ.D pD pD) pD :=
  letterMul_eq O.res σ.D coordinateCopy_specialDaggerFrobenius hV hp
    (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic) (hom_onesCol σ.D σ.D_rowUnit) pD
    (passesCarrier_tensor O.res hV hp σ.D σ.D pD pD)

/-- The unit of the algebra `calA` of the S-host is the opened unit of `D`. -/
theorem shoreHost_cA_unit : (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.unit =
    (unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
      carrierHom O.res hV hp (hom_onesCol σ.D σ.D_rowUnit) (passesCarrier_unitC O.res hV hp) pD :=
  letterUnit_eq O.res σ.D coordinateCopy_specialDaggerFrobenius hV hp
    (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic) (hom_onesCol σ.D σ.D_rowUnit) pD
    (passesCarrier_unitC O.res hV hp)

/-- The opened vacuum fixes the unit of the algebra `calA` of the S-host. -/
theorem vacA_unit : (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.unit ≫ σ.vacA ν O hV hp i pD pA pW pWv hi =
    (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.unit := by
  rw [σ.shoreHost_cA_unit O hV hp i pD pA pW pWv hi]
  exact σ.vacOpen_unit ν O hV hp pD

/-- The vacuum row of the opened vacuum in the algebra `calA` of the S-host. -/
theorem vacA_row :
    (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.mul ≫
        (σ.vacA ν O hV hp i pD pA pW pWv hi ⊗ₘ σ.vacA ν O hV hp i pD pA pW pWv hi) ≫
        (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.mul =
      ((ν.s : ℂ))⁻¹ • σ.vacA ν O hV hp i pD pA pW pWv hi := by
  rw [σ.shoreHost_cA_mul O hV hp i pD pA pW pWv hi]
  exact σ.vacOpen_row ν O hV hp pD

/-- The exposed row of the opened vacuum in the algebra `calA` of the S-host. -/
theorem vacA_exposed :
    (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.mul ≫
        (σ.vacA ν O hV hp i pD pA pW pWv hi ▷ (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.obj) ≫
        (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.mul =
      ((ν.s : ℂ))⁻¹ • 𝟙 (σ.shoreHost O hV hp i pD pA pW pWv hi).cA.obj := by
  rw [σ.shoreHost_cA_mul O hV hp i pD pA pW pWv hi]
  exact σ.vacOpen_exposed ν O hV hp pD

/-- **The vacuum of the probe fixes the unit of `P`.** -/
theorem probeVac_unit : (σ.shoreProbe O hV hp i pD pA pW pWv hi).unitP ≫ σ.probeVac ν O hV hp i pD pA pW pWv hi =
    (σ.shoreProbe O hV hp i pD pA pW pWv hi).unitP :=
  (σ.shoreProbe O hV hp i pD pA pW pWv hi).unitP_descend (σ.shoreEnd_evNorm O hV hp i pW hi)
    (σ.vacCut_hostComm ν O hV hp i pD pA pW pWv hi)
    ((σ.vacSplit O hV hp i pD pA pW pWv hi).cut_unit (σ.vacA_keeps ν O hV hp i pD pA pW pWv hi)
      (σ.vacA_unit ν O hV hp i pD pA pW pWv hi))

/-- **The vacuum row of the probe** (Lemma 15.16): `μ_P^* (Π₀ ⊗ Π₀) μ_P = Π₀ / s`. -/
theorem probeVac_vacuum :
    (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (σ.shoreProbe O hV hp i pD pA pW pWv hi).mulP ≫
        (σ.probeVac ν O hV hp i pD pA pW pWv hi ⊗ₘ σ.probeVac ν O hV hp i pD pA pW pWv hi) ≫
        (σ.shoreProbe O hV hp i pD pA pW pWv hi).mulP =
      ((ν.s : ℂ))⁻¹ • σ.probeVac ν O hV hp i pD pA pW pWv hi :=
  (σ.shoreProbe O hV hp i pD pA pW pWv hi).descend_vacuumRow (σ.shoreEnd_evNorm O hV hp i pW hi) _
    (σ.vacCut_hostComm ν O hV hp i pD pA pW pWv hi)
    ((σ.vacSplit O hV hp i pD pA pW pWv hi).cut_row _ (σ.vacA_keeps ν O hV hp i pD pA pW pWv hi)
      (σ.vacA_row ν O hV hp i pD pA pW pWv hi))

/-- **The exposed row of the probe** (Lemma 15.16): `μ_P^* (Π₀ ⊗ 1) μ_P = 1 / s`. -/
theorem probeVac_exposed :
    (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (σ.shoreProbe O hV hp i pD pA pW pWv hi).mulP ≫
        (σ.probeVac ν O hV hp i pD pA pW pWv hi ▷ σ.shoreProbeObj O hV hp i pD pA pW pWv hi) ≫
        (σ.shoreProbe O hV hp i pD pA pW pWv hi).mulP =
      ((ν.s : ℂ))⁻¹ • 𝟙 (σ.shoreProbeObj O hV hp i pD pA pW pWv hi) :=
  (σ.shoreProbe O hV hp i pD pA pW pWv hi).descend_exposed (σ.shoreEnd_evNorm O hV hp i pW hi) _
    (σ.vacCut_hostComm ν O hV hp i pD pA pW pWv hi)
    ((σ.vacSplit O hV hp i pD pA pW pWv hi).cut_exposed _ (σ.vacA_keeps ν O hV hp i pD pA pW pWv hi)
      (σ.vacA_exposed ν O hV hp i pD pA pW pWv hi))

end ShoreSide

end SymPlGH.Evaluation.Odd

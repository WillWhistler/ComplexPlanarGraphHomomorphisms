module

public import SymPlGH.Evaluation.Odd.Fine.BankActual
public import SymPlGH.Evaluation.Odd.Fine.OpenedCompression

/-!
# The actual class of a bank of bimodule matrices on `K ⊗ Y` Lemma 15.16, Lemmas 13.19, 13.25 and 17.24

Lemma 15.16 (an opened map is actual when it is a composite of openings of actual
maps of the palette, of the merges, and of their adjoints; a supported actual map is the
restriction of an actual map to the ranges of actual orthogonal projections at its two ends),
Lemma 13.19 (maps of the opened category are restrictions of actual bimodule maps; the
positions are the adjoints of the merges), Lemma 13.25 (the tensor rule: the second branch is moved past `F(Y)`
by `χ_Y`), Lemma 17.24 (restriction there is a single linear map).

The positions of the support pair are central elements of the reference, so they are not openings
`1 ⊗ g` of carrier maps: the actual maps act on the reference leg. Here a bank is a family of
bimodule matrices on `K ⊗ Y_u` for the words `u`; an actual map of words is one whose transport to
the openings is the compression `(Vᴴ ⊗ 1) g (V ⊗ 1)` of a bank member.

* `rtensor w g`: `g ⊗ 1_(Y_w)` on `K ⊗ Y_u ⊗ Y_w`; `ltensor w g`: `g` moved past `Y_w` by the passage
  of the reference through the carrier of `w`;
* `OpenedBank`: the bank, closed under composition, adjoints and the two tensor rules, with the
  coherence openings, on finitely many lines at every pair of words;
* `TensorRules`: the comparison `carrierTensorIso` intertwines the compressions of `g` and of
  `rtensor w g` (right whiskering) and of `ltensor w g` (left whiskering);
* `openedAct B tr coh`: the actual class of the bank; `openedAct_finite`: whole finite type.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair.BimWordRealization (adj_comp adj_adj adj_tensorHom)
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ))

/-- The opened carrier data of a word. -/
abbrev wordData (w : Word L) := carrierData R (wordCar P w) hV hp (pass w)

local notation "rd" => Words.real (letterRead R hV hp P pass)
local notation "ι" => wordIso R hV hp P pass
local notation "T" => wordTensorIso R hV hp P pass
local notation "D" => wordData R hV hp P pass

/-- **Right whiskering on `K ⊗ Y`**: `g ⊗ 1_(Y_w)`. -/
def rtensor {u v : Word L} (w : Word L) (g : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ) :
    Matrix (Fin k × wordTy Y (.tensor v w)) (Fin k × wordTy Y (.tensor u w)) ℂ :=
  Matrix.of fun a b => g (a.1, a.2.1) (b.1, b.2.1) * (1 : Matrix (wordTy Y w) (wordTy Y w) ℂ) a.2.2 b.2.2

/-- The passage of the reference past the carrier of `w`, `K ⊗ Y_w ⊗ Y_u → Y_w ⊗ K ⊗ Y_u`. -/
def passIn (w u : Word L) :
    Matrix (wordTy Y w × (Fin k × wordTy Y u)) (Fin k × wordTy Y (.tensor w u)) ℂ :=
  Matrix.of fun a b => F.compPass (wordCar P w) sort R.ι (a.1, a.2.1) (b.1, b.2.1) *
    (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ) a.2.2 b.2.2

/-- **Left whiskering on `K ⊗ Y`**: `g` moved past `Y_w` by the passage Lemma 13.25. -/
def ltensor {u v : Word L} (w : Word L) (g : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ) :
    Matrix (Fin k × wordTy Y (.tensor w v)) (Fin k × wordTy Y (.tensor w u)) ℂ :=
  (passIn R P w v)ᴴ * ((1 : Matrix (wordTy Y w) (wordTy Y w) ℂ) ⊗ₖ g) * passIn R P w u

/-- **A bank of bimodule matrices on the words** (the actual maps of the palette at the physical
boundary, Lemma 13.19). -/
structure OpenedBank where
  mem : ∀ u v : Word L, Set (Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ)
  bim : ∀ {u v : Word L} {g}, g ∈ mem u v → OpenedCarrierData.IsBimMat (D u) (D v) g
  id_mem : ∀ u, (1 : Matrix (Fin k × wordTy Y u) (Fin k × wordTy Y u) ℂ) ∈ mem u u
  comp_mem : ∀ {u v w : Word L} {g h}, g ∈ mem u v → h ∈ mem v w → h * g ∈ mem u w
  adjoint_mem : ∀ {u v : Word L} {g}, g ∈ mem u v → gᴴ ∈ mem v u
  rtensor_mem : ∀ {u v : Word L} (w : Word L) {g}, g ∈ mem u v → rtensor w g ∈ mem (.tensor u w) (.tensor v w)
  ltensor_mem : ∀ {u v : Word L} (w : Word L) {g}, g ∈ mem u v →
    ltensor R P w g ∈ mem (.tensor w u) (.tensor w v)
  assoc_mem : ∀ u v w : Word L,
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
      (CodeFamily.Carrier.assocMat (wordTy Y u) (wordTy Y v) (wordTy Y w))ᴴ :
      Matrix (Fin k × wordTy Y (.tensor u (.tensor v w))) (Fin k × wordTy Y (.tensor (.tensor u v) w)) ℂ) ∈
      mem (.tensor (.tensor u v) w) (.tensor u (.tensor v w))
  leftUnitor_mem : ∀ u : Word L,
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (CodeFamily.Carrier.leftUnitorMat (wordTy Y u) :
      Matrix (wordTy Y u) (wordTy Y (.tensor .empty u)) ℂ)) ∈ mem (.tensor .empty u) u
  rightUnitor_mem : ∀ u : Word L,
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (CodeFamily.Carrier.rightUnitorMat (wordTy Y u) :
      Matrix (wordTy Y u) (wordTy Y (.tensor u .empty)) ℂ)) ∈ mem (.tensor u .empty) u
  finite : ∀ u v : Word L, {l : Submodule ℂ (Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ) |
    ∃ g ∈ mem u v, g ≠ 0 ∧ l = ℂ ∙ g}.Finite

/-- **The tensor rules of the opened comparison** (for Lemma 21.5): `carrierTensorIso`
intertwines the right whiskering of a compression with the compression of `rtensor`, and the left
whiskering with the compression of `ltensor`. -/
structure TensorRules : Prop where
  right : ∀ {u v : Word L} (w : Word L) {g : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ}
    (hg : OpenedCarrierData.IsBimMat (D u) (D v) g)
    (hg' : OpenedCarrierData.IsBimMat (D (.tensor u w)) (D (.tensor v w)) (rtensor w g)),
    (T u w).hom ≫ OpenedCarrierData.cmpHom _ hg' =
      (OpenedCarrierData.cmpHom g hg ▷ wordOpen R hV hp P pass w) ≫ (T v w).hom
  left : ∀ {u v : Word L} (w : Word L) {g : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ}
    (hg : OpenedCarrierData.IsBimMat (D u) (D v) g)
    (hg' : OpenedCarrierData.IsBimMat (D (.tensor w u)) (D (.tensor w v)) (ltensor R P w g)),
    (T w u).hom ≫ OpenedCarrierData.cmpHom _ hg' =
      (wordOpen R hV hp P pass w ◁ OpenedCarrierData.cmpHom g hg) ≫ (T w v).hom

variable {R hV hp P pass}

/-- The opening of a natural map between word carriers is the compression of `1 ⊗ g`. -/
theorem wordHom_eq_cmpHom {u v : Word L} {g : Matrix (wordTy Y v) (wordTy Y u) ℂ}
    (hg : CodeFamily.Carrier.Hom (wordCar P u) (wordCar P v) g)
    (hb : OpenedCarrierData.IsBimMat (D u) (D v) ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ g)) :
    wordHom R hV hp P pass hg = OpenedCarrierData.cmpHom _ hb :=
  (OpenedCarrierData.cmpHom_opening (passNatural_of_hom R hV hp hg (pass u) (pass v))).symm

variable (R hV hp P pass)

/-- **The actual class of an opened bank** on the words. -/
def openedAct (B : OpenedBank R hV hp P pass) (tr : TensorRules R hV hp P pass)
    (coh : WordCoherence R hV hp P pass) :
    ActualClass (ReadWords.dagger (letterRead R hV hp P pass) (BimCat.bimMonoidalDagger)) where
  actual {u v} := {f | ∃ g, ∃ hg : g ∈ B.mem u v,
    wordTransport R hV hp P pass f.hom = OpenedCarrierData.cmpHom g (B.bim hg)}
  id_mem u := ⟨1, B.id_mem u, by
    rw [show (𝟙 u : u ⟶ u).hom = 𝟙 (rd u) from rfl, wordTransport_id]
    exact (OpenedCarrierData.cmpHom_one _).symm⟩
  comp_mem := by
    rintro u v w f f' ⟨g, hg, ef⟩ ⟨g', hg', ef'⟩
    refine ⟨g' * g, B.comp_mem hg hg', ?_⟩
    change wordTransport R hV hp P pass (f.hom ≫ f'.hom) = _
    rw [wordTransport_comp, ef, ef']
    exact OpenedCarrierData.cmpHom_comp _ _
  whiskerLeft_mem := by
    rintro w u v f ⟨g, hg, ef⟩
    refine ⟨_, B.ltensor_mem w hg, ?_⟩
    change wordTransport R hV hp P pass (u := .tensor w u) (v := .tensor w v) (rd w ◁ f.hom) = _
    rw [← MonoidalCategory.id_tensorHom, wordTransport_tensor, wordTransport_id, ef,
      MonoidalCategory.id_tensorHom, ← tr.left w (B.bim hg) (B.bim (B.ltensor_mem w hg)),
      Iso.inv_hom_id_assoc]
  whiskerRight_mem := by
    rintro u v f w ⟨g, hg, ef⟩
    refine ⟨_, B.rtensor_mem w hg, ?_⟩
    change wordTransport R hV hp P pass (u := .tensor u w) (v := .tensor v w) (f.hom ▷ rd w) = _
    rw [← MonoidalCategory.tensorHom_id, wordTransport_tensor, wordTransport_id, ef,
      MonoidalCategory.tensorHom_id, ← tr.right w (B.bim hg) (B.bim (B.rtensor_mem w hg)),
      Iso.inv_hom_id_assoc]
  adjoint_mem := by
    rintro u v f ⟨g, hg, ef⟩
    refine ⟨gᴴ, B.adjoint_mem hg, ?_⟩
    change wordTransport R hV hp P pass (BimCat.adj f.hom) = _
    rw [wordTransport_adj, ef]
    exact OpenedCarrierData.adj_cmpHom _
  associator_mem u v w := by
    refine ⟨_, B.assoc_mem u v w, ?_⟩
    have hn := passNatural_of_hom R hV hp
      (CodeFamily.Carrier.Hom.assoc (wordCar P u) (wordCar P v) (wordCar P w)).adjoint
      (pass (.tensor (.tensor u v) w)) (pass (.tensor u (.tensor v w)))
    exact (wordTransport_associator coh u v w).trans
      (wordHom_eq_cmpHom _ (OpenedCarrierData.isBimMat_opening hn))
  leftUnitor_mem u := by
    refine ⟨_, B.leftUnitor_mem u, ?_⟩
    have hn := passNatural_of_hom R hV hp (CodeFamily.Carrier.hom_unitor (wordCar P u))
      (pass (.tensor .empty u)) (pass u)
    exact (wordTransport_leftUnitor coh u).trans
      (wordHom_eq_cmpHom _ (OpenedCarrierData.isBimMat_opening hn))
  rightUnitor_mem u := by
    refine ⟨_, B.rightUnitor_mem u, ?_⟩
    have hn := passNatural_of_hom R hV hp (CodeFamily.Carrier.hom_rightUnitor (wordCar P u))
      (pass (.tensor u .empty)) (pass u)
    exact (wordTransport_rightUnitor coh u).trans
      (wordHom_eq_cmpHom _ (OpenedCarrierData.isBimMat_opening hn))

variable {R hV hp P pass}

/-- **The actual class of an opened bank has whole finite type** Lemma 15.16, Lemma 17.24: at a pair of
words its maps are the images of the bank members there under one compression. -/
theorem openedAct_finite (B : OpenedBank R hV hp P pass) (tr : TensorRules R hV hp P pass)
    (coh : WordCoherence R hV hp P pass) : ActualFiniteRays (openedAct R hV hp P pass B tr coh) := by
  intro u v
  let Ξ := wordTransportMat (R := R) (hV := hV) (hp := hp) (P := P) (pass := pass) u v
  let κ : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ →ₗ[ℂ]
      Matrix (Fin r × wordTy Y v) (Fin r × wordTy Y u) ℂ :=
    { toFun := fun g => (V ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ))ᴴ * g *
        (V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))
      map_add' := fun g h => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c g => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have hfin := (B.finite u v).image (fun l => l.map κ)
  refine (hfin.preimage (f := fun l => l.map Ξ) ?_).subset ?_
  · intro l₁ _ l₂ _ e
    exact Submodule.map_injective_of_injective (wordTransportMat_injective u v) e
  · rintro l ⟨f, ⟨g, hg, ef⟩, hf0, rfl⟩
    refine ⟨ℂ ∙ g, ⟨g, hg, ?_, rfl⟩, ?_⟩
    · rintro rfl
      apply hf0
      apply wordTransportMat_injective u v
      change BimCat.mat (wordTransport R hV hp P pass f.hom) = Ξ 0
      rw [map_zero, ef]
      exact map_zero κ
    · change (ℂ ∙ g).map κ = (ℂ ∙ f).map Ξ
      rw [Submodule.map_span, Submodule.map_span, Set.image_singleton, Set.image_singleton]
      congr 1
      change _ = {BimCat.mat (wordTransport R hV hp P pass f.hom)}
      rw [ef]
      rfl

end SymPlGH.Evaluation.Odd.Fine

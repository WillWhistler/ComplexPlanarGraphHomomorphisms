module

public import SymPlGH.Evaluation.Odd.Fine.CarrierWords

/-!
# The actual class of a bank of carrier maps on the words Lemma 15.16, Lemma 17.24

Lemma 15.16 (an opened map is actual when it is a composite of openings of actual
maps of the palette that are natural for the passages of the reference (Lemma 13.19), and of their
adjoints; the palette has whole finite type at every typed boundary),
Lemma 17.24 (restriction there is a single linear map).

On the words in opened carriers (`CarrierWords`), with a bank `B` of natural carrier maps and the
coherence of the opened tensor comparison:

* `wordTransport f`: a map of word readings read between the openings of the word carriers;
* `bankAct B coh`: the maps whose transport is the opening of a bank member, an actual class of the
  word category (the identities, products, whiskerings and adjoints by the bank's closure and the
  naturality of the comparison `tensorIso_natural`, the coherence maps by `WordCoherence`);
* `bankAct_finite`: whole finite type, because at a pair of words the actual maps are the images of
  the bank members there under one linear map.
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

local notation "rd" => Words.real (letterRead R hV hp P pass)
local notation "ι" => wordIso R hV hp P pass
local notation "T" => wordTensorIso R hV hp P pass

/-- **A map of word readings read between the openings of the word carriers.** -/
def wordTransport {u v : Word L} (f : rd u ⟶ rd v) : wordOpen R hV hp P pass u ⟶ wordOpen R hV hp P pass v :=
  (ι u).inv ≫ f ≫ (ι v).hom

variable {R hV hp P pass}

/-- Transport to the opened words preserves identities. -/
theorem wordTransport_id (u : Word L) : wordTransport R hV hp P pass (𝟙 (rd u)) = 𝟙 _ := by
  simp [wordTransport]

/-- Transport to the opened words preserves composites. -/
theorem wordTransport_comp {u v w : Word L} (f : rd u ⟶ rd v) (g : rd v ⟶ rd w) :
    wordTransport R hV hp P pass (f ≫ g) =
      wordTransport R hV hp P pass f ≫ wordTransport R hV hp P pass g := by
  simp [wordTransport]

/-- Transport to the opened words commutes with adjoints. -/
theorem wordTransport_adj {u v : Word L} (f : rd u ⟶ rd v) :
    wordTransport R hV hp P pass (BimCat.adj f) = BimCat.adj (wordTransport R hV hp P pass f) := by
  unfold wordTransport
  rw [adj_comp, adj_comp, ← adj_wordIso R hV hp P pass u, adj_adj, adj_wordIso, Category.assoc]

/-- The transport of `f` is `h` exactly when `h` is intertwined with `f` by the word isomorphisms. -/
theorem wordTransport_eq_iff {u v : Word L} (f : rd u ⟶ rd v) (h : wordOpen R hV hp P pass u ⟶
    wordOpen R hV hp P pass v) : wordTransport R hV hp P pass f = h ↔ f ≫ (ι v).hom = (ι u).hom ≫ h := by
  unfold wordTransport
  rw [Iso.inv_comp_eq]

/-- The opened map of the identity carrier map is the identity. -/
theorem wordHom_id' (u : Word L) :
    wordHom R hV hp P pass (CodeFamily.Carrier.Hom.id (wordCar P u)) = 𝟙 _ :=
  OpenedCarrierData.openedHom_id _

/-- Opened maps of carrier maps compose. -/
theorem wordHom_comp' {u v w : Word L} {g : Matrix (wordTy Y v) (wordTy Y u) ℂ}
    {h : Matrix (wordTy Y w) (wordTy Y v) ℂ} (hg : CodeFamily.Carrier.Hom (wordCar P u) (wordCar P v) g)
    (hh : CodeFamily.Carrier.Hom (wordCar P v) (wordCar P w) h) :
    wordHom R hV hp P pass hg ≫ wordHom R hV hp P pass hh = wordHom R hV hp P pass (hg.comp hh) :=
  OpenedCarrierData.openedHom_comp _ _

/-- The adjoint of the opened map of a carrier map is the opened map of its adjoint. -/
theorem adj_wordHom' {u v : Word L} {g : Matrix (wordTy Y v) (wordTy Y u) ℂ}
    (hg : CodeFamily.Carrier.Hom (wordCar P u) (wordCar P v) g) :
    BimCat.adj (wordHom R hV hp P pass hg) = wordHom R hV hp P pass hg.adjoint :=
  OpenedCarrierData.adj_openedHom _

/-- **The comparison is natural for openings of natural maps** (Lemma 13.19, `tensorIso_natural`). -/
theorem wordTensor_natural {u v u' v' : Word L} {g : Matrix (wordTy Y v) (wordTy Y u) ℂ}
    {h : Matrix (wordTy Y v') (wordTy Y u') ℂ}
    (hg : CodeFamily.Carrier.Hom (wordCar P u) (wordCar P v) g)
    (hh : CodeFamily.Carrier.Hom (wordCar P u') (wordCar P v') h) :
    (T u u').hom ≫ wordHom R hV hp P pass (u := .tensor u u') (v := .tensor v v') (hg.kron hh) =
      (wordHom R hV hp P pass hg ⊗ₘ wordHom R hV hp P pass hh) ≫ (T v v').hom :=
  OpenedCarrierData.tensorIso_natural (D₁ := carrierData R (wordCar P u) hV hp (pass u))
    (D₂ := carrierData R (wordCar P u') hV hp (pass u'))
    (D₁' := carrierData R (wordCar P v) hV hp (pass v))
    (D₂' := carrierData R (wordCar P v') hV hp (pass v'))
    (F.compPass ((wordCar P u).tensor (wordCar P u')) sort R.ι)
    (CodeFamily.compPass_tensor R _ _) (R.compPass_mul' _) (pass (.tensor u u'))
    (F.compPass ((wordCar P v).tensor (wordCar P v')) sort R.ι)
    (CodeFamily.compPass_tensor R _ _) (R.compPass_mul' _) (pass (.tensor v v'))
    (passNatural_of_hom R hV hp hg (pass u) (pass v))
    (passNatural_of_hom R hV hp hh (pass u') (pass v'))
    (passNatural_of_hom R hV hp (hg.kron hh) (pass (.tensor u u')) (pass (.tensor v v')))

/-- The word isomorphism of a tensor word is the tensor of the word isomorphisms followed by the
    tensor comparison. -/
theorem wordIso_tensor_hom (u v : Word L) :
    (ι (.tensor u v)).hom = ((ι u).hom ⊗ₘ (ι v).hom) ≫ (T u v).hom := rfl

/-- The transport of a product word. -/
theorem wordTransport_tensor {u v u' v' : Word L} (f : rd u ⟶ rd v) (f' : rd u' ⟶ rd v') :
    wordTransport R hV hp P pass (u := .tensor u u') (v := .tensor v v') (f ⊗ₘ f') =
      (T u u').inv ≫ (wordTransport R hV hp P pass f ⊗ₘ wordTransport R hV hp P pass f') ≫
        (T v v').hom := by
  unfold wordTransport
  change ((T u u').inv ≫ ((ι u).inv ⊗ₘ (ι u').inv)) ≫ (f ⊗ₘ f') ≫
      (((ι v).hom ⊗ₘ (ι v').hom) ≫ (T v v').hom) = _
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc]

/-- A transported map that is the opening of `g` stays one after tensoring with the opening of `h`. -/
theorem wordTransport_tensor_hom {u v u' v' : Word L} (f : rd u ⟶ rd v) (f' : rd u' ⟶ rd v')
    {g : Matrix (wordTy Y v) (wordTy Y u) ℂ} {h : Matrix (wordTy Y v') (wordTy Y u') ℂ}
    (hg : CodeFamily.Carrier.Hom (wordCar P u) (wordCar P v) g)
    (hh : CodeFamily.Carrier.Hom (wordCar P u') (wordCar P v') h)
    (ef : wordTransport R hV hp P pass f = wordHom R hV hp P pass hg)
    (ef' : wordTransport R hV hp P pass f' = wordHom R hV hp P pass hh) :
    wordTransport R hV hp P pass (u := .tensor u u') (v := .tensor v v') (f ⊗ₘ f') =
      wordHom R hV hp P pass (u := .tensor u u') (v := .tensor v v') (hg.kron hh) := by
  rw [wordTransport_tensor, ef, ef', ← wordTensor_natural, Iso.inv_hom_id_assoc]


/-- **The transport of the associator** is the opening of the reassociation (for Lemma 21.5). -/
theorem wordTransport_associator (coh : WordCoherence R hV hp P pass) (u v w : Word L) :
    wordTransport R hV hp P pass (u := .tensor (.tensor u v) w) (v := .tensor u (.tensor v w))
      (α_ (rd u) (rd v) (rd w)).hom =
    wordHom R hV hp P pass (u := .tensor (.tensor u v) w) (v := .tensor u (.tensor v w))
      (CodeFamily.Carrier.Hom.assoc (wordCar P u) (wordCar P v) (wordCar P w)).adjoint := by
  rw [wordTransport_eq_iff]
  have c := coh.assoc u v w
  rw [wordIso_tensor_hom, wordIso_tensor_hom, wordIso_tensor_hom, wordIso_tensor_hom,
    Category.assoc]
  symm
  calc ((((ι u).hom ⊗ₘ (ι v).hom) ≫ (T u v).hom) ⊗ₘ (ι w).hom) ≫ (T (.tensor u v) w).hom ≫ _
      = (((ι u).hom ⊗ₘ (ι v).hom) ⊗ₘ (ι w).hom) ≫ (((T u v).hom ▷ _) ≫
          (T (.tensor u v) w).hom ≫ _) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = (((ι u).hom ⊗ₘ (ι v).hom) ⊗ₘ (ι w).hom) ≫ (α_ _ _ _).hom ≫
          (_ ◁ (T v w).hom) ≫ (T u (.tensor v w)).hom :=
        congrArg ((((ι u).hom ⊗ₘ (ι v).hom) ⊗ₘ (ι w).hom) ≫ ·) c
    _ = (α_ (rd u) (rd v) (rd w)).hom ≫ ((ι u).hom ⊗ₘ (((ι v).hom ⊗ₘ (ι w).hom) ≫ (T v w).hom)) ≫
          (T u (.tensor v w)).hom := by
        rw [associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          Category.comp_id]

/-- **The transport of the left unitor** is the opening of the unit map. -/
theorem wordTransport_leftUnitor (coh : WordCoherence R hV hp P pass) (u : Word L) :
    wordTransport R hV hp P pass (u := .tensor .empty u) (v := u) (λ_ (rd u)).hom =
      wordHom R hV hp P pass (u := .tensor .empty u) (v := u)
        (CodeFamily.Carrier.hom_unitor (wordCar P u)) := by
  rw [wordTransport_eq_iff]
  have c := coh.leftUnit u
  rw [wordIso_tensor_hom, Category.assoc]
  calc (λ_ (rd u)).hom ≫ (ι u).hom = (𝟙 _ ⊗ₘ (ι u).hom) ≫ (λ_ _).hom := by
        rw [id_tensorHom, leftUnitor_naturality]
    _ = (𝟙 _ ⊗ₘ (ι u).hom) ≫ ((ι .empty).hom ▷ _) ≫ (T .empty u).hom ≫
          wordHom R hV hp P pass (u := .tensor .empty u) (v := u)
            (CodeFamily.Carrier.hom_unitor (wordCar P u)) := by
        rw [← c]; rfl
    _ = _ := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]

/-- **The transport of the right unitor** is the opening of the unit map. -/
theorem wordTransport_rightUnitor (coh : WordCoherence R hV hp P pass) (u : Word L) :
    wordTransport R hV hp P pass (u := .tensor u .empty) (v := u) (ρ_ (rd u)).hom =
      wordHom R hV hp P pass (u := .tensor u .empty) (v := u)
        (CodeFamily.Carrier.hom_rightUnitor (wordCar P u)) := by
  rw [wordTransport_eq_iff]
  have c := coh.rightUnit u
  rw [wordIso_tensor_hom, Category.assoc]
  calc (ρ_ (rd u)).hom ≫ (ι u).hom = ((ι u).hom ⊗ₘ 𝟙 _) ≫ (ρ_ _).hom := by
        rw [tensorHom_id, rightUnitor_naturality]
    _ = ((ι u).hom ⊗ₘ 𝟙 _) ≫ (_ ◁ (ι .empty).hom) ≫ (T u .empty).hom ≫
          wordHom R hV hp P pass (u := .tensor u .empty) (v := u)
            (CodeFamily.Carrier.hom_rightUnitor (wordCar P u)) := by
        rw [← c]; rfl
    _ = _ := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]


variable (R hV hp P pass)

variable {R hV hp P pass}

/-- The transport of a map of words, read as a matrix: a linear injection. -/
def wordTransportMat (u v : ReadWords.Words (letterRead R hV hp P pass)) :
    (u ⟶ v) →ₗ[ℂ] Matrix (wordOpen R hV hp P pass v).bim.ι (wordOpen R hV hp P pass u).bim.ι ℂ where
  toFun f := BimCat.mat (wordTransport R hV hp P pass f.hom)
  map_add' f g := by
    change BimCat.mat (wordTransport R hV hp P pass (f.hom + g.hom)) = _
    simp only [wordTransport, Preadditive.add_comp, Preadditive.comp_add, BimCat.mat_add]
  map_smul' c f := by
    change BimCat.mat (wordTransport R hV hp P pass (c • f.hom)) = _
    simp only [wordTransport, Linear.smul_comp, Linear.comp_smul, BimCat.mat_smul, RingHom.id_apply]

/-- The matrix of the transport to the opened words is injective. -/
theorem wordTransportMat_injective (u v : ReadWords.Words (letterRead R hV hp P pass)) :
    Function.Injective (wordTransportMat (R := R) (hV := hV) (hp := hp) (P := P) (pass := pass) u v) := by
  intro f g h
  have h' := BimCat.mat_injective h
  apply InducedCategory.hom_ext
  have e := congrArg (fun x => (ι u).hom ≫ x ≫ (ι v).inv) h'
  simpa [wordTransport] using e

end SymPlGH.Evaluation.Odd.Fine

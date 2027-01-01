module

public import SymPlGH.Evaluation.Odd.Fine.OpenedHom
public import SymPlGH.Evaluation.Odd.Chains.BimDim
public import SymPlGH.Evaluation.Frames.CarrierUnit

/-!
# The opening of the unit carrier is the unit object Lemma 13.19

Lemma 13.19 (the unit object passes every code by the
literal exchange), Lemma 15.16 (the seed of a carrier is the opening of a state passed
literally).

* `cornerAlg_bijective`, `cornerRefFrobenius_k`: the corner of the reference at a central projection
  of rank `r` acts regularly on `ℂ^r` (through the vector `Vᴴ η`), so it has dimension `r`;
* `OpenedCarrierData.unitIso`: an opened carrier with one coordinate whose unit vector is passed
  literally is isomorphic to the unit object, by its opened seed (an isometry between objects of
  the same dimension);
* `unitCarrierIso`: on a slot resolution, `F(ℂ) ≅ 𝟙` at every passing component.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

include laws hp in
/-- **The corner acts regularly on `ℂ^r`** through the vector `Vᴴ η`. -/
theorem cornerAlg_bijective :
    Function.Bijective fun x : cornerAlg hV =>
      (x : Matrix (Fin r) (Fin r) ℂ) *ᵥ (Vᴴ *ᵥ fun i => η i ()) := by
  have reg := regularAlg_bijective laws
  have pp : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV.iso, Matrix.one_mul]
  -- `x (Vᴴ η) = Vᴴ (p T) η` for `x = Vᴴ T V`
  have key : ∀ T : regularAlg m laws, (cornerHom hV T : Matrix (Fin r) (Fin r) ℂ) *ᵥ
      (Vᴴ *ᵥ fun i => η i ()) = Vᴴ *ᵥ ((V * Vᴴ * (T : Matrix X X ℂ)) *ᵥ fun i => η i ()) := by
    intro T
    rw [cornerHom_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    rw [hV.central _ T.2]
    simp only [Matrix.mul_assoc]
  have hfix : ∀ S : Matrix X X ℂ, V *ᵥ (Vᴴ *ᵥ ((V * Vᴴ * S) *ᵥ fun i => η i ())) =
      (V * Vᴴ * S) *ᵥ fun i => η i () := by
    intro S
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV.iso, Matrix.one_mul]
  constructor
  · rintro ⟨_, T, rfl⟩ ⟨_, T', rfl⟩ h
    change (cornerHom hV T : Matrix (Fin r) (Fin r) ℂ) *ᵥ _ =
      (cornerHom hV T' : Matrix (Fin r) (Fin r) ℂ) *ᵥ _ at h
    rw [key, key] at h
    have h2 := congrArg (fun w => V *ᵥ w) h
    simp only [hfix] at h2
    have hpT : V * Vᴴ * (T : Matrix X X ℂ) ∈ regularAlg m laws := Subalgebra.mul_mem _ hp T.2
    have hpT' : V * Vᴴ * (T' : Matrix X X ℂ) ∈ regularAlg m laws := Subalgebra.mul_mem _ hp T'.2
    have e : (⟨_, hpT⟩ : regularAlg m laws) = ⟨_, hpT'⟩ := reg.1 h2
    apply Subtype.ext
    change cornerHom hV T = cornerHom hV T'
    rw [cornerHom_apply, cornerHom_apply]
    have e' : V * Vᴴ * (T : Matrix X X ℂ) = V * Vᴴ * (T' : Matrix X X ℂ) := congrArg Subtype.val e
    calc Vᴴ * (T : Matrix X X ℂ) * V = Vᴴ * (V * Vᴴ * (T : Matrix X X ℂ)) * V := by
          rw [← Matrix.mul_assoc Vᴴ (V * Vᴴ), ← Matrix.mul_assoc Vᴴ V, hV.iso, Matrix.one_mul]
      _ = Vᴴ * (V * Vᴴ * (T' : Matrix X X ℂ)) * V := by rw [e']
      _ = Vᴴ * (T' : Matrix X X ℂ) * V := by
          rw [← Matrix.mul_assoc Vᴴ (V * Vᴴ), ← Matrix.mul_assoc Vᴴ V, hV.iso, Matrix.one_mul]
  · intro w
    obtain ⟨T, hT⟩ := reg.2 (V *ᵥ w)
    refine ⟨⟨cornerHom hV T, T, rfl⟩, ?_⟩
    change (cornerHom hV T : Matrix (Fin r) (Fin r) ℂ) *ᵥ _ = w
    have hT' : (T : Matrix X X ℂ) *ᵥ (fun i => η i ()) = V *ᵥ w := hT
    rw [key, ← Matrix.mulVec_mulVec, hT', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc Vᴴ V, hV.iso, Matrix.one_mul, hV.iso, Matrix.one_mulVec]

include laws hp in
/-- **The corner of rank `r` has dimension `r`.** -/
theorem cornerRefFrobenius_k : (cornerRefFrobenius hV).k = r := by
  have e : cornerAlg hV ≃ₗ[ℂ] (Fin r → ℂ) := LinearEquiv.ofBijective
    { toFun := fun x : cornerAlg hV => (x : Matrix (Fin r) (Fin r) ℂ) *ᵥ (Vᴴ *ᵥ fun i => η i ())
      map_add' := fun x y => by
        change ((x : Matrix (Fin r) (Fin r) ℂ) + (y : Matrix (Fin r) (Fin r) ℂ)) *ᵥ _ =
          (x : Matrix (Fin r) (Fin r) ℂ) *ᵥ _ + (y : Matrix (Fin r) (Fin r) ℂ) *ᵥ _
        exact Matrix.add_mulVec _ _ _
      map_smul' := fun c x => by
        change (c • (x : Matrix (Fin r) (Fin r) ℂ)) *ᵥ _ = c • ((x : Matrix (Fin r) (Fin r) ℂ) *ᵥ _)
        exact Matrix.smul_mulVec _ _ _ }
    (cornerAlg_bijective (laws := laws) (hp := hp))
  have h1 := Module.finrank_eq_card_basis (cornerRefFrobenius hV).basis
  rw [e.finrank_eq, Module.finrank_fin_fun, Fintype.card_fin] at h1
  exact h1.symm

namespace OpenedCarrierData

variable (D : OpenedCarrierData laws std hV hp)

/-- **An opened carrier with one coordinate whose unit vector passes literally is the unit
object.** -/
def unitIso (hcard : Fintype.card D.Y = 1) {w : Matrix D.Y Unit ℂ} (hw : D.PassesLiterally w)
    (hn : (wᴴ * w) () () = 1) : 𝟙_ (BimCat (cornerRefFrobenius hV)) ≅ D.letter where
  hom := D.seed hw
  inv := BimCat.adj (D.seed hw)
  hom_inv_id := D.seed_iso hw hn
  inv_hom_id := BimCat.bimDimData.unitary_of_isometry (D.seed hw) (D.seed_iso hw hn) (by
    change Fintype.card (Fin (cornerRefFrobenius hV).k) = Fintype.card (Fin r × D.Y)
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, hcard, mul_one,
      cornerRefFrobenius_k (laws := laws) (hp := hp)])

end OpenedCarrierData

section Resolution

open SymPlGH.Evaluation.Frames

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)
  {r' : ℕ} {V' : Matrix (Fin k) (Fin r') ℂ} (hV' : CornerData R.refAlg V') (hp' : V' * V'ᴴ ∈ R.refAlg)

/-- **The unit carrier is passed literally by the compressed passage.** -/
theorem compPass_unitC_passesLiterally
    (pass : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (CodeFamily.Carrier.unitC F)
      sort R.ι) (V' * V'ᴴ)) :
    (carrierData R (CodeFamily.Carrier.unitC F) hV' hp' pass).PassesLiterally
      (1 : Matrix Unit Unit ℂ) := by
  intro kv
  have hb : ∀ l' l, passageBlock (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι) l' l =
      if l' = l then 1 else 0 := by
    intro l' l
    have h := compPass_block_unit R (CodeFamily.Carrier.unitC F) (CodeFamily.Carrier.Hom.id _) l' l
    rw [Matrix.mul_one] at h
    exact h
  ext ⟨⟨⟩, v⟩ ⟨⟨⟩, ⟨⟩⟩
  change (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι * (kv ⊗ₖ (1 : Matrix Unit Unit ℂ)))
    ((), v) ((), ()) = ((1 : Matrix Unit Unit ℂ) ⊗ₖ kv) ((), v) ((), ())
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have e : ∀ x : Fin k, F.compPass (CodeFamily.Carrier.unitC F) sort R.ι ((), v) (x, ()) =
      if v = x then 1 else 0 := by
    intro x
    have := congrFun (congrFun (hb v x) ()) ()
    simp only [passageBlock] at this
    rw [this]
    split_ifs <;> rfl
  simp only [Fintype.univ_punit, Finset.sum_singleton, e, kroneckerMap_apply, Matrix.one_apply_eq,
    mul_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Lemma 13.19 for the unit: the opening of the unit carrier is the unit object.** -/
def unitCarrierIso
    (pass : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (CodeFamily.Carrier.unitC F)
      sort R.ι) (V' * V'ᴴ)) :
    𝟙_ (BimCat (cornerRefFrobenius hV')) ≅ (carrierData R (CodeFamily.Carrier.unitC F) hV' hp' pass).letter :=
  (carrierData R (CodeFamily.Carrier.unitC F) hV' hp' pass).unitIso Fintype.card_unit
    (compPass_unitC_passesLiterally R hV' hp' pass)
    (by change (((1 : Matrix Unit Unit ℂ)ᴴ * (1 : Matrix Unit Unit ℂ)) : Matrix Unit Unit ℂ) () () = 1
        simp)

end Resolution

end SymPlGH.Evaluation.Odd.Fine

module

public import SymPlGH.Even.Direct.Seed.SeedDesign
public import SymPlGH.Even.Direct.Seed.SeedShape

/-!
# The seed identities of the direct replay

See Lemmas 14.23 and 14.34, with Lemma 14.3 and Lemma 14.13: the
seed program writes the state that denotes the live map at the clock `0`
(`seedProgramOf_denotes`, the field `seedDenotes` of `MoveIdentities`), and the outside factor
times the value of the seed state is the value of the input (`seedProgramOf_value`, the field
`seedValue`); this is Lemma 14.21.

The hypotheses are those of the entrance (the vertex states `E.VertexStates`, the block of the
table the block of the datum) and of the fields of the datum: every field value is `0` or a root
of unity of order dividing `rootOrder`, the fields of the coupons are those of the datum, and every
site is a legal placement.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Record.Direct.SeedMap SymPlGH.NativeOwner
open SymPlGH.Core SymPlGH.UnitEquation
open scoped BigOperators NumberField

noncomputable section

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K') {ι : D.presentation.field.K →+* K'}
  {block : ℕ → ℕ → D.presentation.field.K} {field : Bool → ℕ → ℕ → D.presentation.field.K}
  (E : EntranceCoupons T ι block field) (fieldsOf : Bool → List (ℕ → D.presentation.field.K))
  (legal : Bool → List ℕ → ℕ → Prop) (rootOrder : ℕ) (hVS : E.VertexStates fieldsOf legal)

/-- The marks of every site lie among the fields of its shore when the coupon fields are listed
as the fields of the datum. -/
theorem marksBounded_of_length (hL : (fieldsOf false).length = D.presentation.leftFields.length)
    (hR : (fieldsOf true).length = D.presentation.rightFields.length) : MarksBounded (D := D) fieldsOf := by
  intro x v j hj
  cases v with
  | inl i =>
      simp only [siteMarkList,Sum.elim_inl,List.mem_map] at hj
      obtain ⟨l,_,rfl⟩ := hj
      simp only [shoreSide,Sum.elim_inl]
      rw [hL]; exact l.isLt
  | inr i =>
      simp only [siteMarkList,Sum.elim_inr,List.mem_map] at hj
      obtain ⟨l,_,rfl⟩ := hj
      simp only [shoreSide,Sum.elim_inr]
      rw [hR]; exact l.isLt

/-- A product over the sites is the product over the list of sites. -/
theorem prod_seedSites {M : Type} [CommMonoid M] (x : Input D) (f : PublicExteriorSite (seedGraph x) → M) :
    ((seedSites x).map f).prod = ∏ v, f v := by
  classical
  rw [← List.prod_toFinset f (seedSites_nodup x)]
  congr 1
  ext v
  simp [mem_seedSites]

/-- **The outside factor times the value of the seed state is the value of the input** (the field
`seedValue` of `MoveIdentities`, Lemma 14.34 with Lemma 14.3). -/
theorem seedProgramOf_value (d : ℕ) [NumberField (Fld D d)] (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 (Fld D d))))
    {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ} (embedding : ScalarLedger G k →* S.unit (Fld D d))
    (qne : (T.q : K') ≠ 0) (hq : T.q = q) (hT : 0 < rootOrder) (roots : FieldRoots T fieldsOf rootOrder)
    (hlegal : SitesLegal (D := D) legal) (bound : MarksBounded (D := D) fieldsOf)
    (hblock : ∀ a b (ha : a < q) (hb : b < q), block a b = D.presentation.block ⟨a,ha⟩ ⟨b,hb⟩)
    (hleft : ∀ (j : Fin D.presentation.leftFields.length) (c : Fin q),
      (fieldsOf false).getD j.val (fun _ => 0) c.val = D.presentation.leftFields.get j c)
    (hright : ∀ (j : Fin D.presentation.rightFields.length) (c : Fin q),
      (fieldsOf true).getD j.val (fun _ => 0) c.val = D.presentation.rightFields.get j c) (x : Input D) :
    ι (fieldedValue D.presentation x.val.val.val.val) =
      ι ((factorProgramOf T E fieldsOf legal rootOrder hVS d).run x) *
        (ι (ledgerValue S embedding ((seedProgramOf T E fieldsOf legal rootOrder hVS G k).run x).2) *
          stateDenote T.alphabet ((seedProgramOf T E fieldsOf legal rootOrder hVS G k).run x).1) := by
  have well := x.val.property.1.1
  have spec := seedStateOf_spec T E fieldsOf legal rootOrder hVS roots hlegal bound x
  set st := seedStateOf T E fieldsOf legal rootOrder hVS x
  set lam := seedScaleOf T E fieldsOf legal rootOrder hVS x
  have hstate : ∀ v (c : Fin q), siteMarks x v c = lam v * field (shoreSide v) (st v) c.val := by
    intro v c
    rw [← (spec v).2.2.2 c.val (hq ▸ c.isLt)]
    cases v with
    | inl i =>
        simp only [siteMarks,siteMarkList,Sum.elim_inl,shoreSide,List.map_map,Function.comp_def,hleft]
    | inr i =>
        simp only [siteMarks,siteMarkList,Sum.elim_inr,shoreSide,List.map_map,Function.comp_def,hright]
  have value := seed_state_value T E x well st qne (fun u => (spec u).1) (fun u => (spec u).2.1) hq hblock lam
    (fun u => (spec u).2.2.1) hstate
  rw [seedProgramOf_run T E fieldsOf legal rootOrder hVS G k hT roots hlegal bound x well,value,
    factorProgramOf_run T E fieldsOf legal rootOrder hVS d hT x]
  have ledger : ledgerValue S embedding (1 : ScalarLedger G k) = 1 := by
    simp [ledgerValue]
  rw [ledger]
  -- the constant of the seed
  have const : seedConst T E fieldsOf legal rootOrder hVS x =
      (∏ v, E.vconst (shoreSide v) (st v) * (lam v)⁻¹) * ∏ e, edgeScaleF E.econst x e := by
    unfold seedConst
    rw [prod_seedSites x (fun v => E.vconst (shoreSide v) (st v) * (lam v)⁻¹),
      ← seedPlanOf_allDarts x well seedName st (seed_live x),seed_prod_allDarts x well seedName st (seed_live x)]
    congr 1
    exact Fintype.prod_equiv (seedBlackEquiv x) _ _ fun b => by
      simp only [edgeScaleF,Equiv.symm_apply_apply]
      rfl
  have qK : (q : D.presentation.field.K) ≠ 0 := by
    intro h
    apply qne
    rw [hq,← map_natCast ι q,h,map_zero]
  have ne : seedConst T E fieldsOf legal rootOrder hVS x ≠ 0 := by
    rw [const]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ =>
      mul_ne_zero (E.vconst_ne _ _) (inv_ne_zero (spec v).2.2.1)) (Finset.prod_ne_zero_iff.mpr fun e _ => ?_)
    unfold edgeScaleF
    split_ifs
    · exact inv_ne_zero qK
    · exact E.econst_ne
  show ι (fieldedValue D.presentation x.val.val.val.val) =
    ι (seedConst T E fieldsOf legal rootOrder hVS x)⁻¹ *
      (ι (1 : D.presentation.field.K) *
        (ι ((∏ v, E.vconst (shoreSide v) (st v) * (lam v)⁻¹) * ∏ e, edgeScaleF E.econst x e) *
          ι (fieldedValue D.presentation x.val.val.val.val)))
  rw [map_one,one_mul,← const,← mul_assoc,← map_mul,inv_mul_cancel₀ ne,map_one,one_mul]

end

end SymPlGH.Record.Direct

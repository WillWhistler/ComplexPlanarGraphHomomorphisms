module

public import SymPlGH.Paper.Section14RecordKitCorrespondEntrance
public import SymPlGH.Paper.Section14RecordKitValues
public import SymPlGH.Paper.Section14RecordSeedEntranceValue
public import SymPlGH.Even.Direct.Seed.SeedRoots
public import SymPlGH.Even.Direct.Seed.SeedIdentities
public import SymPlGH.Even.Direct.Seed.SeedSitesFramed
public import SymPlGH.Even.Direct.Seed.SeedProgramValue

/-!
# The boxes of the entrance of an instance at the matrix of the datum (Lemma 14.21)

At the kit of the matrix of the datum every vertex of an instance enters through its key (`routeSiteKey`): its
shore, the classes of its marks and the grade of its half-degree. The box `B_f` of the vertex is the box of the vertex
state chosen at the key (`routeVcp`), and the fixed scalar taken out for its weight is the scalar of the key, at the
position of the key in the fixed list of keys (`routeWt`). `routeEntranceValueKit` proves the identities of the
entrance at this kit (`EntranceValueKit`): (E1) to (E4), the laws of the boxes `B_f`, the grades of the chains, the
Hadamard matrix `W` of the datum, the weights of the vertices as nonzero multiples `λ_v` of the fields of their boxes,
and the fixed scalars `c_v⁻¹ λ_v` and `e⁻¹`.

Lemma 14.21, proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
  SymPlGH.Paper.Section14Record
open SymPlGH.Record SymPlGH.Source
open SymPlGH.Decision.Even.Cert (dimsOf)
open scoped BigOperators

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

variable (r : ℕ) (x : Input D)

/-- **The key of a vertex of an instance**: its shore, the classes of its marks and the grade of its half-degree. -/
def routeSiteKey (v : PublicExteriorSite (seedGraph x)) : Bool × List ℕ × ℕ :=
  vertexKey (framedFieldsOf D) r (routeEnt X).N (shoreSide v) (SymPlGH.Record.Direct.siteMarkList x v)
    (siteBlacks x v).length

/-- **The box `B_f` of a vertex of an instance**: the box of the vertex state chosen at its key. -/
def routeVcp (v : PublicExteriorSite (seedGraph x)) : VCoupon :=
  routeVCoupon X (shoreSide v) (routeKeyState X r (routeSiteKey X r x v)).1

/-- **The weight code of a vertex of an instance**: the position of its key in the fixed list of keys. -/
def routeWt (v : PublicExteriorSite (seedGraph x)) : ℕ :=
  (vertexKeys (framedFieldsOf D) r (routeEnt X).N).idxOf (routeSiteKey X r x v)

theorem routeWt_key (hr : 0 < r) (v : PublicExteriorSite (seedGraph x)) :
    (vertexKeys (framedFieldsOf D) r (routeEnt X).N)[routeWt X r x v]? = some (routeSiteKey X r x v) := by
  have hm : routeSiteKey X r x v ∈ vertexKeys (framedFieldsOf D) r (routeEnt X).N :=
    vertexKey_mem (framedFieldsOf D) r (routeEnt X).N hr (routeEnt X).N_pos _ _ _
  unfold routeWt
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hm), List.getElem_idxOf]

variable {period' : ℕ} (Cp : FramedCyclicPresentation D period')

/-- **The vertex state chosen at the key of a vertex**: of the shore of the vertex, of the grade of its
half-degree, with a nonzero recorded scalar by which the product of the marked weights is the field of the state. -/
theorem routeSiteKey_spec (v : PublicExteriorSite (seedGraph x)) :
    (routeKeyState X Cp.tagPeriod (routeSiteKey X Cp.tagPeriod x v)).1 < (routeEnt X).fieldCount (shoreSide v) ∧
      (routeEnt X).grade (shoreSide v) (routeKeyState X Cp.tagPeriod (routeSiteKey X Cp.tagPeriod x v)).1 =
        gradeOf (routeEnt X).N (siteBlacks x v).length ∧
      (routeKeyState X Cp.tagPeriod (routeSiteKey X Cp.tagPeriod x v)).2 ≠ 0 ∧
      ∀ c : Fin q, siteMarks x v c = (routeKeyState X Cp.tagPeriod (routeSiteKey X Cp.tagPeriod x v)).2 *
        routeEntField X (shoreSide v) (routeKeyState X Cp.tagPeriod (routeSiteKey X Cp.tagPeriod x v)).1 c.val := by
  have hL := colourFields_length D.presentation.leftFields
  have hR := colourFields_length D.presentation.rightFields
  have hleft : ∀ (j : Fin D.presentation.leftFields.length) (c : Fin q),
      (framedFieldsOf D false).getD j.val (fun _ => 0) c.val = D.presentation.leftFields.get j c :=
    fun j c => colourFields_getD D.presentation.leftFields j c.val c.isLt
  have hright : ∀ (j : Fin D.presentation.rightFields.length) (c : Fin q),
      (framedFieldsOf D true).getD j.val (fun _ => 0) c.val = D.presentation.rightFields.get j c :=
    fun j c => colourFields_getD D.presentation.rightFields j c.val c.isLt
  have roots := fieldRoots_of_cyclic (𝕋) Cp (framedFieldsOf D) rfl hL hR hleft hright
  obtain ⟨h₁, h₂, h₃, h₄⟩ := keyState_spec (routeEnt X) (framedFieldsOf D) (framedLegal D) Cp.tagPeriod
    (routeEnt_spec X).2.2.2.2.1 roots (shoreSide v) (SymPlGH.Record.Direct.siteMarkList x v) (siteBlacks x v).length
    (sitesLegal_framed x v) (marksBounded_of_length (framedFieldsOf D) hL hR x v)
  refine ⟨h₁, h₂, h₃, fun c => ?_⟩
  erw [← h₄ c.val c.isLt]
  cases v with
  | inl i =>
      simp only [siteMarks, SymPlGH.Record.Direct.siteMarkList, Sum.elim_inl, shoreSide, List.map_map,
        Function.comp_def, hleft]
  | inr i =>
      simp only [siteMarks, SymPlGH.Record.Direct.siteMarkList, Sum.elim_inr, shoreSide, List.map_map,
        Function.comp_def, hright]

set_option maxHeartbeats 1600000 in
/-- **The identities of the entrance of an instance at the matrix of the datum** (Lemma 14.21): with the boxes of
the vertices chosen at their keys, the weight codes the positions of the keys, and the codes of the fixed scalars of
the entrance the scalars of the keys and `e⁻¹` of the kit. -/
theorem routeEntranceValueKit (Cd : EntranceCodes) (hv : ∀ i, Cd.vscalar i = keyScalarIdx i)
    (he : Cd.escalar = edgeScalar) :
    EntranceValueKit Cd x (routeWt X Cp.tagPeriod x) (routeEntKit X) (routeVcp X Cp.tagPeriod x)
      (recordKit X Cp.tagPeriod) (routeBlocks X).letters := by
  have inj := D.presentation.field.complexEmbedding.injective
  have spec := routeSiteKey_spec X x Cp
  refine
    { laws := routeEntKit_laws (X := X)
      mate := fun s y _ j i a b => kit_mate (routeBlocks X) s y j i a b
      vlaw := fun v => routeVCoupon_law (X := X) (spec v).1
      grades := fun v => by
        have e₁ : (instSeedMap x).half v = halfDegree x v := rfl
        have e₂ : halfDegree x v = (siteBlacks x v).length := rfl
        have h := routeVCoupon_chainGrades X (instSeedMap x) (routeVcp X Cp.tagPeriod x) v
          (by rw [e₁, e₂]; exact (spec v).2.1)
        rwa [e₁] at h
      hadamard := isHadamard_map _ (routeLetters X).star_emb (𝕋).hadamard
      q_eq := rfl
      H_eq := fun a b => kit_H (routeBlocks X) a b
      weight := ⟨fun v => D.presentation.field.complexEmbedding
          (routeKeyState X Cp.tagPeriod (routeSiteKey X Cp.tagPeriod x v)).2, fun v => ⟨fun c => ?_, ?_⟩⟩
      edge := ?_
      const_ne := fun v => by
        show (routeLetters X).K.complexEmbedding ((routeLetters X).ι ((routeEnt X).vconst _ _)) ≠ 0
        rw [(routeLetters X).ι_emb]
        exact (map_ne_zero_iff _ inj).2 ((routeEnt X).vconst_ne _ _)
      econst_ne := by
        show (routeLetters X).K.complexEmbedding ((routeLetters X).ι (routeEnt X).econst) ≠ 0
        rw [(routeLetters X).ι_emb]
        exact (map_ne_zero_iff _ inj).2 (routeEnt X).econst_ne
      n_pos := Fin.pos (Classical.arbitrary (Fin q)) }
  · show _ = _ * (routeLetters X).K.complexEmbedding ((routeLetters X).ι _)
    rw [(routeLetters X).ι_emb, (spec v).2.2.2 c, map_mul]
  · rw [hv, recordConst_key X Cp.tagPeriod (routeWt X Cp.tagPeriod x v)
      (routeWt_key X Cp.tagPeriod x Cp.tag_period_positive v)]
    show _ * _ = ((routeLetters X).K.complexEmbedding ((routeLetters X).ι _))⁻¹ * _
    rw [(routeLetters X).ι_emb, mul_comm]
    rfl
  · rw [he, recordConst_edge]
    show _ = ((routeLetters X).K.complexEmbedding ((routeLetters X).ι _))⁻¹
    rw [(routeLetters X).ι_emb]

end Route

end SymPlGH.Paper.Section14RecordKit

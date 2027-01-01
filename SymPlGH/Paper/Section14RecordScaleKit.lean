module

public import SymPlGH.Paper.Section14RecordScale
public import SymPlGH.Even.Direct.Even.EvenRouteScalar

/-!
# Lemma 14.38 (Scale) at the matrix of the datum

At the matrix of the datum the fixed scalars of the kit (`recordConst`) lie in the field of the table, the field of
the letters of the route: each is a value there, a product, an inverse, the number of colours or `1`
(`recordConst_mem_fieldRange`); and the value `Z_W(G,w)` is read there through the field of the datum with
polynomially many bits (`routeValueSize`). So the pieces of Lemma 14.23 at the matrix of the datum have the facts of
the scale once the entry of the table through a private expression holds (`Section14Concrete.scaleFacts`), and
`lemma14_24_of_concreteLedger` gives Lemma 14.38 at every even datum from the construction with that entry
(`ConcreteLedgerEvery`), as `lemma14_20And23_of_concreteLedger` gives Lemmas 14.34 and 14.37.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- A value of the field of the datum is a value of the field of the letters of the route. -/
theorem datum_mem_fieldRange (z : D.presentation.field.K) :
    D.presentation.field.complexEmbedding z ∈ (routeLetters X).K.complexEmbedding.fieldRange :=
  ⟨(routeLetters X).ι z, (routeLetters X).ι_emb z⟩

/-- **The fixed scalars of the kit lie in the field of the letters of the route.** -/
theorem recordConst_mem_fieldRange (r c : ℕ) :
    recordConst X r c ∈ (routeLetters X).K.complexEmbedding.fieldRange := by
  have hval : ∀ y, (routeLetters X).K.complexEmbedding y ∈ (routeLetters X).K.complexEmbedding.fieldRange :=
    fun y => ⟨y, rfl⟩
  have hentrance : ∀ j, entranceConst X r j ∈ (routeLetters X).K.complexEmbedding.fieldRange := by
    intro j
    unfold entranceConst
    split_ifs
    · exact Subfield.inv_mem _ (datum_mem_fieldRange X _)
    · split
      · unfold keyScalar
        exact Subfield.mul_mem _ (datum_mem_fieldRange X _) (Subfield.inv_mem _ (datum_mem_fieldRange X _))
      · exact Subfield.one_mem _
  unfold recordConst
  split_ifs <;> (try split) <;>
    first
    | exact hval _
    | exact Subfield.one_mem _
    | exact hentrance _
    | exact Subfield.inv_mem _ (hval _)
    | exact natCast_mem _ q

/-- **The facts of the scale at the matrix of the datum**, from the entry of the table through a private
expression. -/
theorem Section14Concrete.scaleFacts (S : Section14Concrete X Cp) (hledger : S.pieces.PrivateTableLedger) :
    ScaleFacts S.pieces where
  table := S.privateTableFacts hledger
  colours := Fin.pos (Classical.arbitrary (Fin q))
  consts := ⟨fun c => Classical.choose (recordConst_mem_fieldRange X Cp.tagPeriod c),
    fun c _ => Classical.choose_spec (recordConst_mem_fieldRange X Cp.tagPeriod c)⟩
  value := by
    let ι : D.presentation.field.K →ₐ[ℚ] (routeLetters X).K.K := routeLettersι X
    refine ⟨fun x => ι (fieldedValue D.presentation x.val.val.val.val), fun x => ?_, routeValueSize ι⟩
    change (routeLetters X).K.complexEmbedding (ι _) = D.presentation.field.complexEmbedding _
    have h := (routeLetters X).ι_emb (fieldedValue D.presentation x.val.val.val.val)
    rw [routeLetters_ι] at h
    exact h

end Route

/-- **Lemma 14.38 from the construction at the matrix of the datum** with the entry of the table through a private
expression. -/
theorem lemma14_24_of_concreteLedger (h : ConcreteLedgerEvery) : Lemma14_24 := by
  refine lemma14_24_of_scaleFacts fun {n P R D period} C hev hraw hroots => ?_
  obtain ⟨E, ⟨W⟩⟩ := exists_routeWireSystem C hev hraw hroots
  let _ := E.nonempty
  obtain ⟨S, hS⟩ := h C hev hraw hroots E W
  exact ⟨S.pieces, S.scaleFacts E.X hS⟩

end SymPlGH.Paper.Section14Record

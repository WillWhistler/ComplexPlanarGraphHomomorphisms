module

public import SymPlGH.Even.Direct.Route.RouteExtraKeys
public import SymPlGH.Even.Direct.Route.RouteKeyPlaced
public import SymPlGH.Even.Direct.Route.RouteTDParts

/-!
# The coupons of the datum of the typed names of the route are zero or bank members

Theorem 14.1 and Lemmas 14.24, 14.35 and 14.32, with the typed names of Lemma 14.24.

The placement of the letter of a name of the route (`routeNamePl₀`) is placed as the physical word of the name: an old
letter at the placement of the name of its key, placed as the physical word of the letter (`keyPlacement_placedAs`)
and moved to the dimension of the letter; a strand and the host at the rail pin of their shore moved to the
coordinates of the letter, placed on one port of the shore (`railPin_conj_placedAs`): `routeNamePl₀_placedAs`. So the
coupons of the datum of the typed names of the route are zero or bank members at the placements of the codes and of
the names (`routeTD_couponsMem`), the hypothesis of the frame parts of the route (`routeTD_parts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Record
  SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)

/-- A placement moved along an equality of dimensions keeps its physical word, currents and coordinates. -/
theorem PortPlacement.PlacedAs.cast_dim {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {d d' : ℕ}
    (h : d = d') {Pl : PortPlacement R (Fin d)} {f : List Bool} {cur : List R.PortCurrent}
    {emb : ℕ → List (Fin q ⊕ Fin q) → ℂ} (hP : Pl.PlacedAs f cur emb) :
    (h ▸ Pl : PortPlacement R (Fin d')).PlacedAs f cur emb := by
  subst h
  exact hP

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- **The placement of the letter of every name of the route is placed as the physical word of the
name** (Theorem 14.1 and Lemma 13.23): an old letter on the physical word of its letter, a strand
and the host on one port of
their shore. -/
theorem routeNamePl₀_placedAs (n : ℕ) (hn : n ∈ (routeKeyData X R).names) :
    (routeNamePl₀ X R (routeLetters X).ι (routeLetters X).ι_emb n hn).PlacedAs (routeNameFine X R n)
      (routeNameCur X R n) (routeNameEmbed X R n) := by
  unfold routeNamePl₀
  by_cases h : n ∈ (routeTable X R).oldLetters
  · rw [dite_eq_left h]
    have hk := keyPlacement_placedAs (routeLetters X) period (routeLetters X).ι (routeLetters X).ι_emb
      ((routeLetters X).keyOf n)
    have hi := (routeLetters X).index_keyOf h
    refine (PortPlacement.PlacedAs.cast_dim (routeName_dim_key X R h) hk).congr_data ?_ ?_ ?_
    · rw [hi]
      simp [routeNameFine, h]
    · rw [hi]
      simp [routeNameCur, h]
    · rw [hi]
      simp [routeNameEmbed, h]
  · rw [dite_eq_right h]
    by_cases hR : n = (routeTable X R).L.strandR
    · rw [ite_eq_left hR]
      refine (railPin_conj_placedAs D DR.control period (routeLetters X).ι (routeLetters X).ι_emb (fun _ => rfl)
        (routeName_dim_of_not_old X R hn h)).congr_data ?_ ?_ ?_
      · subst hR
        simp [routeNameFine, h]
      · simp [routeNameCur, h]
      · subst hR
        simp [routeNameEmbed, h]
    · rw [ite_eq_right hR]
      refine (railPin_conj_placedAs D DL.control period (routeLetters X).ι (routeLetters X).ι_emb (fun _ => rfl)
        (routeName_dim_of_not_old X R hn h)).congr_data ?_ ?_ ?_
      · simp [routeNameFine, h, hR]
      · simp [routeNameCur, h]
      · simp [routeNameEmbed, h, hR]

/-- **The coupons of the datum of the typed names of the route are zero or bank members** (Lemmas 14.24 and 14.35)
at the placements of the codes and of the names: the hypothesis of the frame parts of the route. -/
theorem routeTD_couponsMem : RouteTDCouponsMem X R :=
  routeTD_couponsZeroOrMem_placed (plN := routeNamePl₀ X R (routeLetters X).ι (routeLetters X).ι_emb)
    (routeNamePl₀_placedAs X R)

end Route

end SymPlGH.Record.Direct

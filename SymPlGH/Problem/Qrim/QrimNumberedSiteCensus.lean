module

public import SymPlGH.Problem.Qrim.QrimNumberedVertices
public import SymPlGH.Problem.Qrim.QrimRowsAtMixedCode
public import PlanarHom.GraphComponentDecomposition

/-!
# Distinct directed names in the issued Q-rim chart

The physical row component and the position in its word determine
each directed contact. The same printed address determines each
new cap tip and paid transverse pin.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing
open SymPlGH.Complexity.Structured Kasteleyn
open scoped Classical

theorem numberedQrimRowParts_nodup (input : QrimRowsInput) :
    (numberedQrimRowPartsProgram.run input.1).Nodup := by
  rw [numberedQrimRowPartsProgram_run]
  exact (GraphComponentCode.parts_nodup _).filter _

namespace QrimPlacedRows

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {A : ExactRibbonAtlas D}
  {returns : Finset E} {column : V → Bool} (C : QrimPlacedRows A returns column)
  (site : V ↪ ℕ) (number : E ↪ ℕ) (input : QrimRowsInput)
  (component : {part // part ∈ numberedQrimRowPartsProgram.run input.1} ≃ QrimRowComponent G returns column)
  (read : ∀ p, numberedQrimOneContactRowProgram.run (input,p.val) =
    (p.val.headD 0,(C.row (component p)).contour.word.map (realQrimContact (G := G) site number column)))

include read

/-- The numbered contour forest visits each directed original contact
once, even when several visits point to the same old column. -/
theorem numberedQrimContacts_nodup :
    (((numberedQrimContactRowsProgram.run input).flatMap Prod.snd).map Prod.fst).Nodup := by
  let parts := numberedQrimRowPartsProgram.run input.1
  let key (part : List ℕ) := ((numberedQrimOneContactRowProgram.run (input,part)).2).map Prod.fst
  have partsUnique : parts.Nodup := numberedQrimRowParts_nodup input
  have same (p : {part // part ∈ parts}) :
      key p.val = (C.row (component p)).contour.word.map (bodyPortNumber number) := by
    dsimp only [key]
    rw [read p,List.map_map]
    rfl
  rw [numberedQrimContactRowsProgram_run,List.flatMap_map,List.map_flatMap]
  change (parts.flatMap key).Nodup
  refine List.nodup_flatMap.mpr ⟨?_,?_⟩
  · intro p present
    rw [same ⟨p,present⟩]
    exact (C.row (component ⟨p,present⟩)).word.nodup.map (bodyPortNumber number).injective
  · refine List.Pairwise.imp_of_mem ?_ partsUnique
    intro p q hp hq apart
    apply List.disjoint_left.mpr
    intro address left right
    rw [same ⟨p,hp⟩] at left
    rw [same ⟨q,hq⟩] at right
    obtain ⟨d,dSeen,dName⟩ := List.mem_map.mp left
    obtain ⟨e,eSeen,eName⟩ := List.mem_map.mp right
    obtain ⟨i,iRead⟩ := List.mem_iff_get.mp dSeen
    obtain ⟨j,jRead⟩ := List.mem_iff_get.mp eSeen
    have sameDart : C.dart ⟨component ⟨p,hp⟩,i⟩ = C.dart ⟨component ⟨q,hq⟩,j⟩ :=
      iRead.trans (((bodyPortNumber number).injective (dName.trans eName.symm)).trans jRead.symm)
    have samePart := component.injective (congrArg Sigma.fst (C.dart_injective sameDart))
    exact apart (congrArg Subtype.val samePart)

/-- The input row scan emits precisely the original measured visits
with both the shore and the destination key of each contact. -/
theorem numberedQrimContacts_atOccurrence (p : QrimContact) :
    p ∈ (numberedQrimContactRowsProgram.run input).flatMap Prod.snd ↔
      ∃ u : C.Visit, realQrimContact (G := G) site number column (C.dart u) = p := by
  rw [numberedQrimContactRowsProgram_run,List.flatMap_map,List.mem_flatMap]
  constructor
  · rintro ⟨part,present,contact⟩
    let q : {part // part ∈ numberedQrimRowPartsProgram.run input.1} := ⟨part,present⟩
    change p ∈ (numberedQrimOneContactRowProgram.run (input,q.val)).2 at contact
    rw [read q] at contact
    obtain ⟨d,dSeen,same⟩ := List.mem_map.mp contact
    obtain ⟨i,iRead⟩ := List.mem_iff_get.mp dSeen
    exact ⟨⟨component q,i⟩,(congrArg (realQrimContact (G := G) site number column) iRead).trans same⟩
  · rintro ⟨u,rfl⟩
    let q := component.symm u.1
    refine ⟨q.val,q.property,?_⟩
    rw [read q,component.apply_symm_apply]
    exact List.mem_map.mpr ⟨C.dart u,List.get_mem _ _,rfl⟩

end QrimPlacedRows

private def contactPrivateSites (p : QrimContact) : List QrimPrivateWireSite :=
  let turn : Bool := decide (p.1 % 2 = 1)
  (false,p.1,!turn) ::
    (if p.2.1 then [] else [(true,p.1,!turn),(true,p.1,turn)]) ++ [(false,p.1,turn)]

private theorem contactPrivateSites_read (p : QrimContact) :
    ((numberedQrimWireSitesProgram.run [p]).filterMap (Sum.elim (fun _ => none) some)) =
      contactPrivateSites p := by
  rw [numberedQrimWireSitesProgram_run,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change (List.filterMap (Sum.elim (fun _ => none) some)
    (.inr (false,p.1,!decide (p.1 % 2 = 1)) ::
      (if p.2.1 then [.inl p.2.2] else
        [.inr (true,p.1,!decide (p.1 % 2 = 1)),.inr (true,p.1,decide (p.1 % 2 = 1))]) ++
      [.inr (false,p.1,decide (p.1 % 2 = 1))])) = _
  cases column : p.2.1 <;> cases turn : decide (p.1 % 2 = 1) <;> simp [contactPrivateSites,column,turn,List.filterMap_cons]

private theorem contactPrivateSites_mem (p : QrimContact) (name : QrimPrivateWireSite) :
    name ∈ contactPrivateSites p ↔
      name.2.1 = p.1 ∧ (name.1 = true → p.2.1 = false) := by
  rcases name with ⟨coupon,dart,upper⟩
  cases coupon <;> cases upper <;> cases column : p.2.1 <;> cases turn : decide (p.1 % 2 = 1) <;>
    simp [contactPrivateSites,column,turn]

private theorem contactPrivateSites_nodup (p : QrimContact) :
    (contactPrivateSites p).Nodup := by
  cases column : p.2.1 <;> cases turn : decide (p.1 % 2 = 1) <;>
    simp [contactPrivateSites,column,turn]

/-- Only the private part of the on-tape Q word is used as an
index. Shared old columns may be visited as often as needed. -/
private theorem numberedQrimVerticesProgram_privateSites (rows : List (ℕ × List QrimContact)) :
    (numberedQrimVerticesProgram.run rows).2 = (rows.flatMap Prod.snd).flatMap contactPrivateSites := by
  rw [numberedQrimVerticesProgram_columns,List.flatMap_assoc]
  apply List.flatMap_congr
  intro row present
  rw [numberedQrimWireSitesProgram_run,List.filterMap_flatMap]
  apply List.flatMap_congr
  intro p contact
  have one := contactPrivateSites_read p
  rwa [numberedQrimWireSitesProgram_run,List.flatMap_cons,List.flatMap_nil,List.append_nil] at one

theorem numberedQrimVerticesProgram_column_mem (rows : List (ℕ × List QrimContact))
    (name : QrimPrivateWireSite) :
    name ∈ (numberedQrimVerticesProgram.run rows).2 ↔
      ∃ row ∈ rows, ∃ p ∈ row.2, name.2.1 = p.1 ∧ (name.1 = true → p.2.1 = false) := by
  simp only [numberedQrimVerticesProgram_privateSites,List.mem_flatMap,contactPrivateSites_mem]
  constructor
  · rintro ⟨p,⟨row,present,contact⟩,same,marked⟩
    exact ⟨row,present,p,contact,same,marked⟩
  · rintro ⟨row,present,p,contact,same,marked⟩
    exact ⟨p,⟨row,present,contact⟩,same,marked⟩

/-- No two allocated cap or coupon names alias under the actual
numbered chart. The only uniqueness premise is on old dart keys. -/
theorem numberedQrimVerticesProgram_distinct (rows : List (ℕ × List QrimContact))
    (keys : ((rows.flatMap Prod.snd).map Prod.fst).Nodup) :
    (numberedQrimVerticesProgram.run rows).1.1.Nodup ∧
      (numberedQrimVerticesProgram.run rows).2.Nodup := by
  have returns :
      ((rows.flatMap Prod.snd).filter (fun p => !p.2.1)).map Prod.fst =
        (numberedQrimVerticesProgram.run rows).1.1 := by
    rw [numberedQrimVerticesProgram_darts,List.filter_flatMap,List.map_flatMap]
  constructor
  · rw [← returns]
    exact keys.sublist (List.filter_sublist.map _)
  · rw [numberedQrimVerticesProgram_privateSites]
    refine List.nodup_flatMap.mpr ⟨fun p _ => contactPrivateSites_nodup p,?_⟩
    have unique := keys.of_map Prod.fst
    rw [List.nodup_map_iff_inj_on unique] at keys
    refine List.Pairwise.imp_of_mem ?_ unique
    intro p q pSeen qSeen apart
    apply List.disjoint_left.mpr
    intro name left right
    exact apart (keys p pSeen q qSeen
      (((contactPrivateSites_mem p name).mp left).1.symm.trans ((contactPrivateSites_mem q name).mp right).1))

end SymPlGH.TwoSorted

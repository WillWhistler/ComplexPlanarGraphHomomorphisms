module

public import SymPlGH.Paper.Section14RecordAssemblyConcreteBoxes
public import SymPlGH.Paper.Section14RecordKitCorrespondFaces
public import SymPlGH.Paper.Section14RecordKitFormOpsInst
public import SymPlGH.Paper.Section14RecordEntranceFormsSoundFaces

/-!
# The boxes of the entrance have their base-vector forms at the matrix of the datum

At the matrix of the datum, with the root order `Cp.tagPeriod` of the keys, the bank wire types and labels of
`concreteBoxes` give every box of the entrance of an instance its base-vector form (`concreteBoxes_forms`): the box
`w_f` of the weight of a vertex, the split box of a corner `i ≥ 2` and the box of an edge are the completed maps at
the labels of `concreteBoxes` applied to the base vectors of its bank wire types, these wire types are in the banks
of their sides, and the completed maps are maps of the system (proof of Lemma 14.23, `Boxes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
  SymPlGH.Paper.Section14Record
open SymPlGH.Record SymPlGH.Source

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (r : ℕ)

theorem baseWordOf_optWord (oR oL : Option ℕ) :
    (recordKit X r).baseWordOf oR oL = optWord oR ++ optWord oL := by
  cases oR <;> cases oL <;> rfl

/-- **A box with a completed map has its base-vector form**: if the box at the label `t` on the string `W` is, at
every valid index list, the completed map at the label `tag` applied to the vacua of the optional bank wire types
`oR`, `oL`, and the completed map commutes with the passages, then the box has the form of these base vectors and
this map. -/
theorem formOf_of_map {W : Word} {t tag : ℕ} {oR oL : Option ℕ}
    (hval : ∀ y, Valid (kit (routeBlocks X)).dim W y →
      (recordKit X r).A.coupon t [] W y [] = sumOver (kit (routeBlocks X)).dim (optWord oR ++ optWord oL) (fun z =>
        (recordKit X r).A.coupon tag (optWord oR ++ optWord oL) W y z *
          vacProd (routeBanks X).vac (optWord oR ++ optWord oL) z))
    (hnat : ∀ sh, IsNaturalMap (kit (routeBlocks X)).dim (kit (routeBlocks X)).q ((kit (routeBlocks X)).pass sh)
      (optWord oR ++ optWord oL) W ((recordKit X r).A.coupon tag (optWord oR ++ optWord oL) W)) :
    FormOf (recordKit X r).A.dim (kit (routeBlocks X)) ((recordKit X r).fixedVal t [] W)
      ((recordKit X r).baseOf oR oL) ((recordKit X r).fixedVal tag ((recordKit X r).baseWordOf oR oL) W) := by
  have hbw := baseWordOf_optWord X r oR oL
  refine ⟨fun o vo => ?_, fun sh => ?_⟩
  · show (recordKit X r).A.coupon t [] W o [] = (if ((recordKit X r).baseOf oR oL).tgt =
        (recordKit X r).baseWordOf oR oL then sumOver (recordKit X r).A.dim ((recordKit X r).baseOf oR oL).tgt
        (fun m => (recordKit X r).A.coupon tag ((recordKit X r).baseWordOf oR oL) W o m *
          ((recordKit X r).baseOf oR oL).f m []) else 0)
    rw [if_pos (baseOf_tgt r oR oL), baseOf_tgt r oR oL, hval o (valid_kit X r vo), recordKit_dim X r]
    refine sumOver_congr_gen _ _ fun m vm => ?_
    rw [baseOf_f r oR oL m (by rw [hbw]; exact vm), hbw]
  · show IsNaturalMap (kit (routeBlocks X)).dim (kit (routeBlocks X)).q ((kit (routeBlocks X)).pass sh)
      ((recordKit X r).baseWordOf oR oL) W ((recordKit X r).A.coupon tag ((recordKit X r).baseWordOf oR oL) W)
    rw [hbw]
    exact hnat sh

theorem routeGen_fixedVal {W : Word} {tag : ℕ} {oR oL : Option ℕ}
    (h : genMap (routeBlocks X) (optWord oR ++ optWord oL) W
      ((recordKit X r).A.coupon tag (optWord oR ++ optWord oL) W)) :
    routeGen X ((recordKit X r).fixedVal tag ((recordKit X r).baseWordOf oR oL) W) := by
  show genMap (routeBlocks X) ((recordKit X r).baseWordOf oR oL) W
    ((recordKit X r).A.coupon tag ((recordKit X r).baseWordOf oR oL) W)
  rw [baseWordOf_optWord]
  exact h

theorem vboxBanks_eq (key : ℕ) (h : keyStateIdx X r key < (routeEnt X).fieldCount (keyAt X r key).1) :
    vboxBanks X r key = ((recordKit_vboxMap X r _ h).choose, (recordKit_vboxMap X r _ h).choose_spec.choose) :=
  dif_pos h

theorem splitBanks_eq (s : Bool) (g : ℕ) (h₁ : 1 ≤ g) (h₂ : g ≤ (routeEnt X).N) :
    splitBanks X r s g = ((recordKit_splitMap X r s g h₁ h₂).choose,
      (recordKit_splitMap X r s g h₁ h₂).choose_spec.choose) :=
  dif_pos ⟨h₁, h₂⟩

/-- The bank wire types of the box `w_f` of a key whose vertex state is a vertex state of its shore. -/
theorem vboxBanks_spec (key : ℕ) (h : keyStateIdx X r key < (routeEnt X).fieldCount (keyAt X r key).1) :
    (∀ b ∈ (vboxBanks X r key).1, b ∈ (routeBanks X).banks true) ∧
      (∀ b ∈ (vboxBanks X r key).2, b ∈ (routeBanks X).banks false) ∧
      genMap (routeBlocks X) (optWord (vboxBanks X r key).1 ++ optWord (vboxBanks X r key).2)
        (vboxWord X (keyAt X r key).1 (keyStateIdx X r key))
        ((recordKit X r).A.coupon (entVBoxMapTag X (keyAt X r key).1 (keyStateIdx X r key))
          (optWord (vboxBanks X r key).1 ++ optWord (vboxBanks X r key).2)
          (vboxWord X (keyAt X r key).1 (keyStateIdx X r key))) ∧
      (∀ sh, IsNaturalMap (kit (routeBlocks X)).dim (kit (routeBlocks X)).q ((kit (routeBlocks X)).pass sh)
        (optWord (vboxBanks X r key).1 ++ optWord (vboxBanks X r key).2)
        (vboxWord X (keyAt X r key).1 (keyStateIdx X r key))
        ((recordKit X r).A.coupon (entVBoxMapTag X (keyAt X r key).1 (keyStateIdx X r key))
          (optWord (vboxBanks X r key).1 ++ optWord (vboxBanks X r key).2)
          (vboxWord X (keyAt X r key).1 (keyStateIdx X r key)))) ∧
      (∀ y, Valid (kit (routeBlocks X)).dim (vboxWord X (keyAt X r key).1 (keyStateIdx X r key)) y →
        (routeVCoupon X (keyAt X r key).1 (keyStateIdx X r key)).B y =
          sumOver (kit (routeBlocks X)).dim (optWord (vboxBanks X r key).1 ++ optWord (vboxBanks X r key).2)
            (fun z => (recordKit X r).A.coupon (entVBoxMapTag X (keyAt X r key).1 (keyStateIdx X r key))
              (optWord (vboxBanks X r key).1 ++ optWord (vboxBanks X r key).2)
              (vboxWord X (keyAt X r key).1 (keyStateIdx X r key)) y z *
              vacProd (routeBanks X).vac (optWord (vboxBanks X r key).1 ++ optWord (vboxBanks X r key).2) z)) ∧
      ((plusCatalogue X (routeBlocks X) (routeBanks X)).fixed (entVBoxMapTag X (keyAt X r key).1 (keyStateIdx X r key))
        (optWord (vboxBanks X r key).1 ++ optWord (vboxBanks X r key).2)
        (vboxWord X (keyAt X r key).1 (keyStateIdx X r key))).isSome := by
  rw [vboxBanks_eq X r key h]
  exact (recordKit_vboxMap X r _ h).choose_spec.choose_spec

/-- The bank wire types of the split box of a grade within the strands. -/
theorem splitBanks_spec (s : Bool) (g : ℕ) (h₁ : 1 ≤ g) (h₂ : g ≤ (routeEnt X).N) :
    (∀ b ∈ (splitBanks X r s g).1, b ∈ (routeBanks X).banks true) ∧
      (∀ b ∈ (splitBanks X r s g).2, b ∈ (routeBanks X).banks false) ∧
      genMap (routeBlocks X) (optWord (splitBanks X r s g).1 ++ optWord (splitBanks X r s g).2) (jnWord X s g)
        ((recordKit X r).A.coupon (entSplitMapTag X s g)
          (optWord (splitBanks X r s g).1 ++ optWord (splitBanks X r s g).2) (jnWord X s g)) ∧
      (∀ sh, IsNaturalMap (kit (routeBlocks X)).dim (kit (routeBlocks X)).q ((kit (routeBlocks X)).pass sh)
        (optWord (splitBanks X r s g).1 ++ optWord (splitBanks X r s g).2) (jnWord X s g)
        ((recordKit X r).A.coupon (entSplitMapTag X s g)
          (optWord (splitBanks X r s g).1 ++ optWord (splitBanks X r s g).2) (jnWord X s g))) ∧
      (∀ y, Valid (kit (routeBlocks X)).dim (jnWord X s g) y →
        (routeEntKit X).jn s g y =
          sumOver (kit (routeBlocks X)).dim (optWord (splitBanks X r s g).1 ++ optWord (splitBanks X r s g).2)
            (fun z => (recordKit X r).A.coupon (entSplitMapTag X s g)
              (optWord (splitBanks X r s g).1 ++ optWord (splitBanks X r s g).2) (jnWord X s g) y z *
              vacProd (routeBanks X).vac (optWord (splitBanks X r s g).1 ++ optWord (splitBanks X r s g).2) z)) ∧
      ((plusCatalogue X (routeBlocks X) (routeBanks X)).fixed (entSplitMapTag X s g)
        (optWord (splitBanks X r s g).1 ++ optWord (splitBanks X r s g).2) (jnWord X s g)).isSome := by
  rw [splitBanks_eq X r s g h₁ h₂]
  exact (recordKit_splitMap X r s g h₁ h₂).choose_spec.choose_spec

/-- The bank wire types of the box of an edge. -/
theorem edgeBanks_spec :
    (∀ b ∈ (edgeBanks X r).1, b ∈ (routeBanks X).banks true) ∧
      (∀ b ∈ (edgeBanks X r).2, b ∈ (routeBanks X).banks false) ∧
      genMap (routeBlocks X) (optWord (edgeBanks X r).1 ++ optWord (edgeBanks X r).2) entEdgeWord
        ((recordKit X r).A.coupon (entEdgeMapTag X)
          (optWord (edgeBanks X r).1 ++ optWord (edgeBanks X r).2) entEdgeWord) ∧
      (∀ sh, IsNaturalMap (kit (routeBlocks X)).dim (kit (routeBlocks X)).q ((kit (routeBlocks X)).pass sh)
        (optWord (edgeBanks X r).1 ++ optWord (edgeBanks X r).2) entEdgeWord
        ((recordKit X r).A.coupon (entEdgeMapTag X)
          (optWord (edgeBanks X r).1 ++ optWord (edgeBanks X r).2) entEdgeWord)) ∧
      (∀ y, Valid (kit (routeBlocks X)).dim entEdgeWord y →
        (routeEntKit X).edge y =
          sumOver (kit (routeBlocks X)).dim (optWord (edgeBanks X r).1 ++ optWord (edgeBanks X r).2)
            (fun z => (recordKit X r).A.coupon (entEdgeMapTag X)
              (optWord (edgeBanks X r).1 ++ optWord (edgeBanks X r).2) entEdgeWord y z *
              vacProd (routeBanks X).vac (optWord (edgeBanks X r).1 ++ optWord (edgeBanks X r).2) z)) ∧
      ((plusCatalogue X (routeBlocks X) (routeBanks X)).fixed (entEdgeMapTag X)
        (optWord (edgeBanks X r).1 ++ optWord (edgeBanks X r).2) entEdgeWord).isSome :=
  (recordKit_edgeMap X r).choose_spec.choose_spec

variable (x : Input D) {period' : ℕ} (Cp : FramedCyclicPresentation D period')

set_option maxHeartbeats 1600000 in
/-- **The boxes of the entrance of an instance have their base-vector forms** at the matrix of the datum (proof of
Lemma 14.23, `Boxes`). -/
theorem concreteBoxes_forms :
    EntranceBoxForms (routeCodes X Cp.tagPeriod) x (routeWt X Cp.tagPeriod x) (recordKit X Cp.tagPeriod)
      (kit (routeBlocks X)) (routeBank X) (routeGen X) (concreteBoxes X Cp.tagPeriod) := by
  have hN := (routeEnt X).N_pos
  refine ⟨fun v => ?_, fun v i h₂ hi => ?_, ?_⟩
  · -- the box `w_f`
    have hlt := routeWt_lt X x Cp v
    have hkey := routeKeyAt_wt X x Cp v
    have hidx := routeKeyStateIdx_wt X x Cp v
    have hs : (routeSiteKey X Cp.tagPeriod x v).1 = shoreSide v := rfl
    have hn := (routeSiteKey_spec X x Cp v).1
    have hspec := vboxBanks_spec X Cp.tagPeriod (routeWt X Cp.tagPeriod x v)
      (by rw [hkey, hidx, hs]; exact hn)
    rw [hkey, hidx, hs] at hspec
    obtain ⟨hR, hL, hg, hnat, hval, -⟩ := hspec
    have hw : wboxWord (routeCodes X Cp.tagPeriod) (shoreSide v) (halfDegree x v)
        ((routeCodes X Cp.tagPeriod).readoutWire (routeWt X Cp.tagPeriod x v)) =
        vboxWord X (shoreSide v) (routeKeyState X Cp.tagPeriod (routeSiteKey X Cp.tagPeriod x v)).1 := by
      rw [routeCodes_readoutWire X Cp.tagPeriod hlt, hkey, routeKeyStateIdx_wt X x Cp v]
      unfold wboxWord vboxWord
      rw [routeCodes_classWire, (routeSiteKey_spec X x Cp v).2.1]
      rfl
    have htag : (concreteBoxes X Cp.tagPeriod).wTag (routeWt X Cp.tagPeriod x v) =
        entVBoxMapTag X (shoreSide v) (routeKeyState X Cp.tagPeriod (routeSiteKey X Cp.tagPeriod x v)).1 := by
      show (routeWboxMapP X Cp.tagPeriod).run _ = _
      rw [routeWboxMapP_run X Cp.tagPeriod hlt, hkey, hidx, hs]
    have hbox : (routeCodes X Cp.tagPeriod).wbox (routeWt X Cp.tagPeriod x v) =
        entVBoxTag X (shoreSide v) (routeKeyState X Cp.tagPeriod (routeSiteKey X Cp.tagPeriod x v)).1 := by
      rw [routeCodes_wbox X Cp.tagPeriod hlt, hkey, hidx, hs]
    rw [htag, hbox, hw]
    refine ⟨hR, hL, formOf_of_map X Cp.tagPeriod (fun y vy => ?_) hnat, routeGen_fixedVal X Cp.tagPeriod hg⟩
    rw [recordKit_vbox X Cp.tagPeriod _ hn y (valid_record X Cp.tagPeriod vy)]
    exact hval y vy
  · -- the split box of the corner `i`
    have hj := gradeOf_range hN i
    obtain ⟨hR, hL, hg, hnat, hval, -⟩ := splitBanks_spec X Cp.tagPeriod (shoreSide v) _ hj.1 hj.2
    have hw : splitWord (routeCodes X Cp.tagPeriod) (shoreSide v) (halfDegree x v) i =
        jnWord X (shoreSide v) (gradeOf (routeEnt X).N i) := by
      unfold splitWord incLetter jnWord
      rw [routeCodes_classWire, routeCodes_classWire, routeCodes_classWire, predGrade_gradeOf _ _ hN h₂]
      simp [gradeOf]
    have htag : (concreteBoxes X Cp.tagPeriod).sTag (shoreSide v) (halfDegree x v) i =
        entSplitMapTag X (shoreSide v) (gradeOf (routeEnt X).N i) := routeSplitMapP_run X (shoreSide v) i
    rw [htag, routeCodes_split, hw]
    refine ⟨hR, hL, formOf_of_map X Cp.tagPeriod (fun y vy => ?_) hnat, routeGen_fixedVal X Cp.tagPeriod hg⟩
    rw [recordKit_split X Cp.tagPeriod (shoreSide v) _ hj.1 hj.2 y (valid_record X Cp.tagPeriod vy)]
    exact hval y vy
  · -- the box of an edge
    obtain ⟨hR, hL, hg, hnat, hval, -⟩ := edgeBanks_spec X Cp.tagPeriod
    have hw : edgeWord (routeCodes X Cp.tagPeriod) = entEdgeWord := by
      unfold edgeWord entEdgeWord
      rw [routeCodes_classWire, routeCodes_classWire]
      simp [gradeOf]
    show OptBank (routeBank X) true (edgeBanks X Cp.tagPeriod).1 ∧ OptBank (routeBank X) false
      (edgeBanks X Cp.tagPeriod).2 ∧ _ ∧ _
    rw [show (routeCodes X Cp.tagPeriod).edgeBox = entEdgeTag X from rfl,
      show (concreteBoxes X Cp.tagPeriod).eTag = entEdgeMapTag X from rfl, hw]
    refine ⟨hR, hL, formOf_of_map X Cp.tagPeriod (fun y vy => ?_) hnat, routeGen_fixedVal X Cp.tagPeriod hg⟩
    rw [recordKit_edge X Cp.tagPeriod y (valid_record X Cp.tagPeriod vy)]
    exact hval y vy

end Route

end SymPlGH.Paper.Section14RecordKit

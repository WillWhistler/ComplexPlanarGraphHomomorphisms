module

public import SymPlGH.Paper.Section14RecordKitCorrespondCoupons
public import SymPlGH.Paper.Section14RecordKitCorrespondNatural

/-!
# The boxes of the entrance and their maps in the kit of the record (Lemma 14.21)

The kit of the record names the boxes of the entrance and their completed maps by labels of the entrance
(`entVBoxTag`, `entSplitTag`, `entEdgeTag` and `entVBoxMapTag`, `entSplitMapTag`, `entEdgeMapTag`). Read on the
strings of wire types of the boxes, the fixed tensors of the kit at these labels are the boxes `B_f`, `J_j` and the box
of an edge of the entrance kit (`recordKit_vbox`, `recordKit_split`, `recordKit_edge`). The fixed tensor at the label
of a completed map goes from the base vectors of at most one bank wire type of each side to the string of the box,
commutes with the passages of both colours at the kit, and applied to the base vectors gives the box, and the catalogue holds it at these strings
(`recordKit_vboxMap`, `recordKit_splitMap`, `recordKit_edgeMap`): the base-vector forms of the entrance.

Lemma 14.21, proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
  SymPlGH.Paper.Section14Record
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

/-- The expansion of the indices does not see the dimensions off the old letters. -/
theorem expandI_old : ∀ (W : Word) (A : List ℕ),
    expandI (𝕋).alphabet.dim (routeBlocks X).wl W A = expandI (routeLetters X).dim (routeBlocks X).wl W A
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: W, i :: A => by
      have e : dimsOf (𝕋).alphabet.dim ((routeBlocks X).wl a.1) = dimsOf (routeLetters X).dim ((routeBlocks X).wl a.1) :=
        List.map_congr_left fun x hx => (𝕋).dim_old ((routeBlocks X).old a.1 x hx)
      simp only [expandI, wholeIdx, e, expandI_old W A]

theorem valid_kit (r : ℕ) {W : Word} {y : List ℕ} (h : Valid (recordKit X r).A.dim W y) :
    Valid (kit (routeBlocks X)).dim W y := by
  rwa [recordKit_dim] at h

theorem valid_record (r : ℕ) {W : Word} {y : List ℕ} (h : Valid (kit (routeBlocks X)).dim W y) :
    Valid (recordKit X r).A.dim W y := by
  rwa [recordKit_dim]

variable (r : ℕ)

/-! ## The boxes -/

/-- **The fixed tensor of the kit at the label of the box `B_f`** is the box `B_f` of the entrance kit. -/
theorem recordKit_vbox (s : Bool) {n : ℕ} (hn : n < (routeEnt X).fieldCount s) (l : List ℕ)
    (vl : Valid (recordKit X r).A.dim (vboxWord X s n) l) :
    (recordKit X r).A.coupon (entVBoxTag X s n) [] (vboxWord X s n) l [] = (routeVCoupon X s n).B l := by
  have ty := (routeEnt_spec X).2.2.2.1.vnode s n hn
  rw [recordAlphabet_coupon_ent X r _ (entRecipe_vbox X s hn) (vbox_mem_entKeys X s hn).1 [] (vboxWord X s n)
    (by rw [ty.2.1, ty.2.2, expandW_vboxWord X s hn]; rfl) vl List.Forall₂.nil,
    routeVCoupon_eval X s hn l (valid_kit X r vl), expandI_old]
  rfl

/-- **The fixed tensor of the kit at the label of the split box `J_j`** is the box `J_j` of the entrance kit. -/
theorem recordKit_split (s : Bool) (j : ℕ) (h₁ : 1 ≤ j) (h₂ : j ≤ (routeEnt X).N) (l : List ℕ)
    (vl : Valid (recordKit X r).A.dim (jnWord X s j) l) :
    (recordKit X r).A.coupon (entSplitTag X s j) [] (jnWord X s j) l [] = (routeEntKit X).jn s j l := by
  have ty := (routeEnt_spec X).2.2.2.1.jn s j h₁ h₂
  rw [recordAlphabet_coupon_ent X r _ (entRecipe_split X s h₂) (split_mem_entKeys X s h₂).1 [] (jnWord X s j)
    (by rw [ty.2.1, ty.2.2, expandW_jnWord X s j h₁ h₂]; rfl) vl List.Forall₂.nil,
    routeEntKit_jn_eval X s j h₁ h₂ l (valid_kit X r vl), expandI_old]
  rfl

/-- **The fixed tensor of the kit at the label of the box of an edge** is the box of an edge of the entrance kit. -/
theorem recordKit_edge (l : List ℕ) (vl : Valid (recordKit X r).A.dim (entEdgeWord) l) :
    (recordKit X r).A.coupon (entEdgeTag X) [] (entEdgeWord) l [] = (routeEntKit X).edge l := by
  have ty := (routeEnt_spec X).2.2.2.1.edge
  rw [recordAlphabet_coupon_ent X r _ (entRecipe_edge X) (edge_mem_entKeys X).1 [] (entEdgeWord)
    (by rw [ty.2.1, ty.2.2, expandW_edgeWord]; rfl) vl List.Forall₂.nil,
    routeEntKit_edge_eval X l (valid_kit X r vl), expandI_old]
  rfl

/-! ## The completed maps -/

/-- **The base-vector form of a box of the entrance in the kit of the record**, from the owner normal form of its
recipe: the fixed tensor at the label of its completed map, from the base vectors of at most one bank wire type of
each side, natural for both passages at the kit, applied to the base vectors gives the box. -/
theorem recordKit_entForm {t tm : ℕ} {e : Expr} (he : entRecipe X t = some e)
    (hm : entRecipe X tm = some (entMap e)) (hmem : entKey X (entMap e) ∈ entKeys X) (Y : Word)
    (hn : (𝕋).OwnerNormalForm (routeEnt X).fixedWords e)
    (hty : RecipeTyped (routeEnt X).fixedWords e (expandW (routeBlocks X).wl Y))
    (ht : ∀ c ∈ recipeTriples e, (routeTableInputs X).OldTripleAt (routeEnt X).fixedWords c)
    (hw : e.Within (routeEnt X).fixedWords.length) :
    ∃ oR oL : Option ℕ, (∀ b ∈ oR, b ∈ (routeBanks X).banks true) ∧ (∀ b ∈ oL, b ∈ (routeBanks X).banks false) ∧
      genMap (routeBlocks X) (optWord oR ++ optWord oL) Y ((recordKit X r).A.coupon tm (optWord oR ++ optWord oL) Y) ∧
      (∀ s, IsNaturalMap (kit (routeBlocks X)).dim (kit (routeBlocks X)).q ((kit (routeBlocks X)).pass s)
        (optWord oR ++ optWord oL) Y ((recordKit X r).A.coupon tm (optWord oR ++ optWord oL) Y)) ∧
      (∀ y, Valid (kit (routeBlocks X)).dim Y y →
        (routeLetters X).K.complexEmbedding (e.eval (𝕋).alphabet (routeEnt X).fixedWords
          (expandI (routeLetters X).dim (routeBlocks X).wl Y y) []) =
          sumOver (kit (routeBlocks X)).dim (optWord oR ++ optWord oL) (fun x =>
            (recordKit X r).A.coupon tm (optWord oR ++ optWord oL) Y y x *
              vacProd (routeBanks X).vac (optWord oR ++ optWord oL) x)) ∧
      ((plusCatalogue X (routeBlocks X) (routeBanks X)).fixed tm (optWord oR ++ optWord oL) Y).isSome := by
  obtain ⟨oR, oL, hR, hL, hs, htg, hnat, hval⟩ := routeEnt_kitMap _ e Y hn hty ht
  have hc : ∀ y x, Valid (kit (routeBlocks X)).dim Y y → Valid (kit (routeBlocks X)).dim (optWord oR ++ optWord oL) x →
      (routeLetters X).K.complexEmbedding ((entMap e).eval (𝕋).alphabet (routeEnt X).fixedWords
        (expandI (routeLetters X).dim (routeBlocks X).wl Y y)
        (expandI (routeLetters X).dim (routeBlocks X).wl (optWord oR ++ optWord oL) x)) =
      (recordKit X r).A.coupon tm (optWord oR ++ optWord oL) Y y x := by
    intro y x vy vx
    rw [recordAlphabet_coupon_ent X r tm hm hmem _ Y (by rw [hs, htg]) (valid_record X r vy) (valid_record X r vx),
      expandI_old, expandI_old]
  have sys := entMap_system _ e hn hty.1 (fixedWords_old hw) ht
  rw [hs, htg] at sys
  refine ⟨oR, oL, hR, hL, ⟨1, _, sys, fun y x vy vx => by rw [one_mul, ← hc y x vy vx]⟩,
    fun s => IsNaturalMap.congr_valid hc (hnat s), fun y vy => ?_,
    plusCatalogue_fixed_ent_isSome X (routeBlocks X) (routeBanks X) hm hmem _ _
      (by rw [hs, htg, flatWord_eq, flatWord_eq])⟩
  rw [hval y vy]
  exact sumOver_congr _ _ fun x vx => by rw [hc y x vy vx]

/-- **The base-vector form of the box `B_f`** in the kit of the record. -/
theorem recordKit_vboxMap (s : Bool) {n : ℕ} (hn : n < (routeEnt X).fieldCount s) :
    ∃ oR oL : Option ℕ, (∀ b ∈ oR, b ∈ (routeBanks X).banks true) ∧ (∀ b ∈ oL, b ∈ (routeBanks X).banks false) ∧
      genMap (routeBlocks X) (optWord oR ++ optWord oL) (vboxWord X s n)
        ((recordKit X r).A.coupon (entVBoxMapTag X s n) (optWord oR ++ optWord oL) (vboxWord X s n)) ∧
      (∀ sh, IsNaturalMap (kit (routeBlocks X)).dim (kit (routeBlocks X)).q ((kit (routeBlocks X)).pass sh)
        (optWord oR ++ optWord oL) (vboxWord X s n)
        ((recordKit X r).A.coupon (entVBoxMapTag X s n) (optWord oR ++ optWord oL) (vboxWord X s n))) ∧
      (∀ y, Valid (kit (routeBlocks X)).dim (vboxWord X s n) y →
        (routeVCoupon X s n).B y = sumOver (kit (routeBlocks X)).dim (optWord oR ++ optWord oL) (fun x =>
          (recordKit X r).A.coupon (entVBoxMapTag X s n) (optWord oR ++ optWord oL) (vboxWord X s n) y x *
            vacProd (routeBanks X).vac (optWord oR ++ optWord oL) x)) ∧
      ((plusCatalogue X (routeBlocks X) (routeBanks X)).fixed (entVBoxMapTag X s n)
        (optWord oR ++ optWord oL) (vboxWord X s n)).isSome := by
  have ty := (routeEnt_spec X).2.2.2.1.vnode s n hn
  rw [← expandW_vboxWord X s hn] at ty
  obtain ⟨oR, oL, hR, hL, hg, hnat, hval, hcat⟩ := recordKit_entForm X r (entRecipe_vbox X s hn) (entRecipe_vboxMap X s hn)
    (vbox_mem_entKeys X s hn).2 _ ((routeEnt X).vnodeNormal s n) ty ((routeEnt_spec X).2.2.2.2.2.1.vnode s n hn)
    ((routeEnt X).vnodeWithin s n)
  exact ⟨oR, oL, hR, hL, hg, hnat, fun y vy => (routeVCoupon_eval X s hn y vy).trans (hval y vy), hcat⟩

/-- **The base-vector form of the split box `J_j`** in the kit of the record. -/
theorem recordKit_splitMap (s : Bool) (j : ℕ) (h₁ : 1 ≤ j) (h₂ : j ≤ (routeEnt X).N) :
    ∃ oR oL : Option ℕ, (∀ b ∈ oR, b ∈ (routeBanks X).banks true) ∧ (∀ b ∈ oL, b ∈ (routeBanks X).banks false) ∧
      genMap (routeBlocks X) (optWord oR ++ optWord oL) (jnWord X s j)
        ((recordKit X r).A.coupon (entSplitMapTag X s j) (optWord oR ++ optWord oL) (jnWord X s j)) ∧
      (∀ sh, IsNaturalMap (kit (routeBlocks X)).dim (kit (routeBlocks X)).q ((kit (routeBlocks X)).pass sh)
        (optWord oR ++ optWord oL) (jnWord X s j)
        ((recordKit X r).A.coupon (entSplitMapTag X s j) (optWord oR ++ optWord oL) (jnWord X s j))) ∧
      (∀ y, Valid (kit (routeBlocks X)).dim (jnWord X s j) y →
        (routeEntKit X).jn s j y = sumOver (kit (routeBlocks X)).dim (optWord oR ++ optWord oL) (fun x =>
          (recordKit X r).A.coupon (entSplitMapTag X s j) (optWord oR ++ optWord oL) (jnWord X s j) y x *
            vacProd (routeBanks X).vac (optWord oR ++ optWord oL) x)) ∧
      ((plusCatalogue X (routeBlocks X) (routeBanks X)).fixed (entSplitMapTag X s j)
        (optWord oR ++ optWord oL) (jnWord X s j)).isSome := by
  have ty := (routeEnt_spec X).2.2.2.1.jn s j h₁ h₂
  rw [← expandW_jnWord X s j h₁ h₂] at ty
  obtain ⟨oR, oL, hR, hL, hg, hnat, hval, hcat⟩ := recordKit_entForm X r (entRecipe_split X s h₂) (entRecipe_splitMap X s h₂)
    (split_mem_entKeys X s h₂).2 _ ((routeEnt X).jnNormal s j) ty ((routeEnt_spec X).2.2.2.2.2.1.jn s j h₁ h₂)
    ((routeEnt X).jnWithin s j)
  exact ⟨oR, oL, hR, hL, hg, hnat, fun y vy => (routeEntKit_jn_eval X s j h₁ h₂ y vy).trans (hval y vy), hcat⟩

/-- **The base-vector form of the box of an edge** in the kit of the record. -/
theorem recordKit_edgeMap :
    ∃ oR oL : Option ℕ, (∀ b ∈ oR, b ∈ (routeBanks X).banks true) ∧ (∀ b ∈ oL, b ∈ (routeBanks X).banks false) ∧
      genMap (routeBlocks X) (optWord oR ++ optWord oL) (entEdgeWord)
        ((recordKit X r).A.coupon (entEdgeMapTag X) (optWord oR ++ optWord oL) (entEdgeWord)) ∧
      (∀ sh, IsNaturalMap (kit (routeBlocks X)).dim (kit (routeBlocks X)).q ((kit (routeBlocks X)).pass sh)
        (optWord oR ++ optWord oL) (entEdgeWord)
        ((recordKit X r).A.coupon (entEdgeMapTag X) (optWord oR ++ optWord oL) (entEdgeWord))) ∧
      (∀ y, Valid (kit (routeBlocks X)).dim (entEdgeWord) y →
        (routeEntKit X).edge y = sumOver (kit (routeBlocks X)).dim (optWord oR ++ optWord oL) (fun x =>
          (recordKit X r).A.coupon (entEdgeMapTag X) (optWord oR ++ optWord oL) (entEdgeWord) y x *
            vacProd (routeBanks X).vac (optWord oR ++ optWord oL) x)) ∧
      ((plusCatalogue X (routeBlocks X) (routeBanks X)).fixed (entEdgeMapTag X)
        (optWord oR ++ optWord oL) (entEdgeWord)).isSome := by
  have ty := (routeEnt_spec X).2.2.2.1.edge
  rw [← expandW_edgeWord] at ty
  obtain ⟨oR, oL, hR, hL, hg, hnat, hval, hcat⟩ := recordKit_entForm X r (entRecipe_edge X) (entRecipe_edgeMap X)
    (edge_mem_entKeys X).2 _ (routeEnt X).edgeNormal ty (routeEnt_spec X).2.2.2.2.2.1.edge (routeEnt X).edgeWithin
  exact ⟨oR, oL, hR, hL, hg, hnat, fun y vy => (routeEntKit_edge_eval X y vy).trans (hval y vy), hcat⟩

end Route

end SymPlGH.Paper.Section14RecordKit

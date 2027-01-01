module

public import SymPlGH.Decision.Even.Open.BORegion

/-!
# The region field of the black bigon in each position of the opposite faces

Lemma 14.9 (the black bigon; the same calculation applies if the exterior connects two boundary points to each
other; in the open substitution the retained lists are concatenated at the exposed cuts, reversing the white
readings, so each remaining or inserted leg is again read once, and when a cut hits the outer region the two
marked intervals keep their old
order). The two white faces `W₁`, `W₂` beside a black bigon merge; the new content is the
product of the old contents with the two cups joining the new legs. By the position of the faces:

* both inner (`bb_region_inner`): the merged face carries `bbMerge`;
* one outer (`bb_region_absorb`): the inner face is absorbed into the outer content as a block, the cup legs, the old
  legs of the inner face and the cup legs again (`absorbMap`), inserted into the outer reading where the cut was;
* both outer (`bb_region_outer`, BO): the outer content is `boMerge` of the old one; with a detached tree among the
  pieces after the move its tensor is a factor (`bb_region_outer_mul`).

Each gives the field `region` of `BBStep`: the new regions read the old ones times the indicators joining `zpx` to `zpy`
and `zLx` to `zLy`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-! ### The block of an absorbed face -/

/-- **The block of an inner face absorbed into the outer content**: on the legs `c₁ ++ c₂ᵣ ++ U ++ V ++ d₁ ++ d₂ᵣ` (the
lengths of `c₁`, `c₂`, `U`, `V` given), the old map `R` of the face on `V ++ U`, the cup joining `c₂` to `d₁` and the
cup joining `c₁` to `d₂`. -/
def absorbMap (R : List ℕ → ℂ) (n₁ n₂ nU nV : ℕ) (l : List ℕ) : ℂ :=
  let r₁ := l.drop n₁
  let r₂ := r₁.drop n₂
  let r₃ := r₂.drop nU
  let r₄ := r₃.drop nV
  R (r₃.take nV ++ r₂.take nU) *
    ((if (r₁.take n₂).reverse = r₄.take n₂ then 1 else 0) * (if l.take n₁ = (r₄.drop n₂).reverse then 1 else 0))

/-- **The value of the block**: the old map on the old legs times the two indicators. -/
theorem absorbMap_value (R : List ℕ → ℂ) (c₁ c₂ U V d₁ d₂ : List ℕ) (h₁ : d₁.length = c₂.length) (ℓ : ℕ → ℕ) :
    absorbMap R c₁.length c₂.length U.length V.length ((c₁ ++ c₂.reverse ++ U ++ V ++ d₁ ++ d₂.reverse).map ℓ) =
      R ((V ++ U).map ℓ) * (joinVal c₂ d₁ ℓ * joinVal c₁ d₂ ℓ) := by
  simp only [absorbMap, List.map_append, List.append_assoc]
  have t : ∀ (u v : List ℕ) (n : ℕ), u.length = n → (u ++ v).take n = u ∧ (u ++ v).drop n = v :=
    fun u v n h => ⟨List.take_left' h, List.drop_left' h⟩
  rw [(t (c₁.map ℓ) _ _ (by simp)).2, (t (c₁.map ℓ) _ _ (by simp)).1,
    (t (c₂.reverse.map ℓ) _ _ (by simp)).2, (t (c₂.reverse.map ℓ) _ _ (by simp)).1,
    (t (U.map ℓ) _ _ (by simp)).2, (t (U.map ℓ) _ _ (by simp)).1,
    (t (V.map ℓ) _ _ (by simp)).2, (t (V.map ℓ) _ _ (by simp)).1,
    (t (d₁.map ℓ) _ _ (by simp [h₁])).2, (t (d₁.map ℓ) _ _ (by simp [h₁])).1]
  simp only [joinVal, List.map_reverse, List.reverse_reverse]

/-! ### The region field by the position of the faces -/

variable {D : Type} {Kt : OpenKit}

/-- **Both faces inner**: the two faces listed first merge into the face listed first, with the map `bbMerge`. -/
theorem bb_region_inner {fr fr' : Frame D} (R₁ R₂ : List ℕ → ℂ) (W₁ W₂ W' : List D) (rest : List (WRec D))
    (a₁ a₂ b₂ zI zJ zpx zpy zLx zLy : List ℕ) (κ ℓ ℓ' : ℕ → ℕ)
    (hwh : fr.whites = ⟨W₁, R₁⟩ :: ⟨W₂, R₂⟩ :: rest)
    (hwh' : fr'.whites = ⟨W', bbMerge R₁ R₂ a₂.length zJ.length zpx.length zLx.length a₁.length zI.length⟩ :: rest)
    (h₁ : itemLegs (fr.dc.reading W₁) = zI ++ a₁) (h₂ : itemLegs (fr.dc.reading W₂) = zJ ++ b₂ ++ a₂)
    (h' : itemLegs (fr'.dc.reading W') = a₂ ++ zJ ++ zpy ++ zLy.reverse ++ a₁ ++ zI ++ zLx ++ zpx.reverse ++ b₂)
    (hrest : ∀ w ∈ rest, fr'.dc.reading w.ds = fr.dc.reading w.ds)
    (hold : ∀ n ∈ zI ++ a₁ ++ zJ ++ b₂ ++ a₂, ℓ' n = ℓ n)
    (hrestl : ∀ w ∈ rest, ∀ n ∈ itemLegs (fr.dc.reading w.ds), ℓ' n = ℓ n)
    (houter : fr'.outerVal Kt κ ℓ' = fr.outerVal Kt κ ℓ)
    (hp : zpy.length = zpx.length) (hL : zLy.length = zLx.length) :
    fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ' =
      fr.regionProd ℓ * fr.outerVal Kt κ ℓ * (joinVal zpx zpy ℓ' * joinVal zLx zLy ℓ') := by
  have hR : (rest.map fun w => w.R ((itemLegs (fr'.dc.reading w.ds)).map ℓ')) =
      (rest.map fun w => w.R ((itemLegs (fr.dc.reading w.ds)).map ℓ)) :=
    List.map_congr_left fun w hw => by
      rw [hrest w hw]
      congr 1
      exact List.map_congr_left fun n hn => hrestl w hw n hn
  have e₁ : (zI ++ a₁).map ℓ' = (zI ++ a₁).map ℓ :=
    List.map_congr_left fun n hn => hold n (by simp only [List.mem_append] at hn ⊢; tauto)
  have e₂ : (zJ ++ b₂ ++ a₂).map ℓ' = (zJ ++ b₂ ++ a₂).map ℓ :=
    List.map_congr_left fun n hn => hold n (by simp only [List.mem_append] at hn ⊢; tauto)
  simp only [Frame.regionProd, hwh, hwh', List.map_cons, List.prod_cons, h₁, h₂, h', houter, hR]
  rw [bbMerge_value R₁ R₂ a₂ zJ zpy zLy a₁ zI zLx zpx b₂ hp hL ℓ', e₁, e₂]
  ring

/-- **One face outer**: the inner face listed first is absorbed into the outer content, as the block `c₁ ++ c₂ᵣ ++ U ++
V ++ d₁ ++ d₂ᵣ` (its old reading `V ++ U`) inserted into the outer reading after `A`, the trees of the outer content
unchanged. With `W₂` inner: `(c₁, c₂, d₁, d₂) = (zLx, zpx, zpy, zLy)`; with `W₁` inner: `(zpy, zLy, zLx, zpx)`. -/
theorem bb_region_absorb {fr fr' : Frame D} (Ri : List ℕ → ℂ) (Wi : List D) (rest : List (WRec D))
    (A B : List Item) (c₁ c₂ U V d₁ d₂ : List ℕ) (κ ℓ ℓ' : ℕ → ℕ)
    (hwh : fr.whites = ⟨Wi, Ri⟩ :: rest) (hwh' : fr'.whites = rest)
    (hi : itemLegs (fr.dc.reading Wi) = V ++ U)
    (ho : fr.outerReading = A ++ B)
    (ho' : fr'.outerReading = A ++ (c₁ ++ c₂.reverse ++ U ++ V ++ d₁ ++ d₂.reverse).map Sum.inl ++ B)
    (hmap : fr'.outerMap = SymPlGH.Decision.Even.PlaneMaps.insertF (itemLegs A).length
      (c₁ ++ c₂.reverse ++ U ++ V ++ d₁ ++ d₂.reverse).length fr.outerMap
      (absorbMap Ri c₁.length c₂.length U.length V.length))
    (hpieces : (fr'.pieces.map fun Q => pieceVal Kt Q κ ℓ').prod = (fr.pieces.map fun Q => pieceVal Kt Q κ ℓ).prod)
    (hrest : ∀ w ∈ rest, fr'.dc.reading w.ds = fr.dc.reading w.ds)
    (hrestl : ∀ w ∈ rest, ∀ n ∈ itemLegs (fr.dc.reading w.ds), ℓ' n = ℓ n)
    (hold : ∀ n ∈ itemLegs (A ++ B) ++ U ++ V, ℓ' n = ℓ n) (h₁ : d₁.length = c₂.length) :
    fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ' =
      fr.regionProd ℓ * fr.outerVal Kt κ ℓ * (joinVal c₂ d₁ ℓ' * joinVal c₁ d₂ ℓ') := by
  have hR : (rest.map fun w => w.R ((itemLegs (fr'.dc.reading w.ds)).map ℓ')) =
      (rest.map fun w => w.R ((itemLegs (fr.dc.reading w.ds)).map ℓ)) :=
    List.map_congr_left fun w hw => by
      rw [hrest w hw]
      congr 1
      exact List.map_congr_left fun n hn => hrestl w hw n hn
  have eAB : (itemLegs (A ++ B)).map ℓ' = (itemLegs (A ++ B)).map ℓ :=
    List.map_congr_left fun n hn => hold n (by simp [hn])
  have eVU : (V ++ U).map ℓ' = (V ++ U).map ℓ :=
    List.map_congr_left fun n hn => hold n (by simp only [List.mem_append] at hn ⊢; tauto)
  simp only [Frame.regionProd, Frame.outerVal, hwh, hwh', List.map_cons, List.prod_cons, hi, ho, ho', hmap,
    hpieces, hR]
  rw [insert_cup_value fr.outerMap (absorbMap Ri c₁.length c₂.length U.length V.length) A B
      (c₁ ++ c₂.reverse ++ U ++ V ++ d₁ ++ d₂.reverse) ℓ',
    absorbMap_value Ri c₁ c₂ U V d₁ d₂ h₁ ℓ', eAB, eVU]
  ring

/-- **The region field at BO with a factor of the pieces**: both opposite faces are the outer face, the inner faces are
kept and read as before, and the outer reading from the marks `U₂ V₁ m₂ V₂ U₁ m₁` becomes `U₂ c₁ c₂ᵣ U₁ m₁` and
`V₂ d₁ d₂ᵣ V₁ m₂` with the map `boMerge` of the old one; the tensors of the pieces after the move are `T` times those
before (`T` the tensor of a detached tree, or `1`). -/
theorem bb_region_outer_mul {fr fr' : Frame D} (U₁ U₂ V₁ V₂ : List Item) (c₁ c₂ d₁ d₂ : List ℕ) (m₁ m₂ : ℕ)
    (κ ℓ ℓ' : ℕ → ℕ) (T : ℂ)
    (hwh : fr'.whites = fr.whites) (hwr : ∀ w ∈ fr.whites, fr'.dc.reading w.ds = fr.dc.reading w.ds)
    (hwl : ∀ w ∈ fr.whites, ∀ n ∈ itemLegs (fr.dc.reading w.ds), ℓ' n = ℓ n)
    (ho : fr.outerReading = U₂ ++ V₁ ++ [Sum.inr m₂] ++ V₂ ++ U₁ ++ [Sum.inr m₁])
    (ho' : fr'.outerReading = (U₂ ++ (c₁ ++ c₂.reverse).map Sum.inl ++ U₁ ++ [Sum.inr m₁]) ++
      (V₂ ++ (d₁ ++ d₂.reverse).map Sum.inl ++ V₁ ++ [Sum.inr m₂]))
    (hmap : fr'.outerMap = boMerge fr.outerMap (itemLegs U₂).length c₁.length c₂.length (itemLegs U₁).length
      (itemLegs V₂).length)
    (hpieces : (fr'.pieces.map fun Q => pieceVal Kt Q κ ℓ').prod = T * (fr.pieces.map fun Q => pieceVal Kt Q κ ℓ).prod)
    (hold : ∀ n ∈ itemLegs (U₂ ++ V₁ ++ [Sum.inr m₂] ++ V₂ ++ U₁ ++ [Sum.inr m₁]), ℓ' n = ℓ n)
    (h₁ : d₁.length = c₂.length) (h₂ : d₂.length = c₁.length) :
    fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ' =
      T * (fr.regionProd ℓ * fr.outerVal Kt κ ℓ * (joinVal c₂ d₁ ℓ' * joinVal c₁ d₂ ℓ')) := by
  have hW : (fr.whites.map fun w => w.R ((itemLegs (fr'.dc.reading w.ds)).map ℓ')) =
      (fr.whites.map fun w => w.R ((itemLegs (fr.dc.reading w.ds)).map ℓ)) :=
    List.map_congr_left fun w hw => by
      rw [hwr w hw]
      congr 1
      exact List.map_congr_left fun n hn => hwl w hw n hn
  have eo : (itemLegs (U₂ ++ V₁ ++ [Sum.inr m₂] ++ V₂ ++ U₁ ++ [Sum.inr m₁])).map ℓ' =
      (itemLegs (U₂ ++ V₁ ++ [Sum.inr m₂] ++ V₂ ++ U₁ ++ [Sum.inr m₁])).map ℓ :=
    List.map_congr_left fun n hn => hold n hn
  simp only [Frame.regionProd, Frame.outerVal, hwh, hW, ho, ho', hmap, hpieces]
  rw [bo_outer_value fr.outerMap U₁ U₂ V₁ V₂ c₁ c₂ d₁ d₂ m₁ m₂ h₁ h₂ ℓ', eo]
  ring

/-- **The region field at BO** (both opposite faces are the outer face): the inner faces are kept and read as before,
and the outer reading from the marks `U₂ V₁ m₂ V₂ U₁ m₁` becomes `U₂ c₁ c₂ᵣ U₁ m₁` and `V₂ d₁ d₂ᵣ V₁ m₂` with the map
`boMerge` of the old one. -/
theorem bb_region_outer {fr fr' : Frame D} (U₁ U₂ V₁ V₂ : List Item) (c₁ c₂ d₁ d₂ : List ℕ) (m₁ m₂ : ℕ)
    (κ ℓ ℓ' : ℕ → ℕ)
    (hwh : fr'.whites = fr.whites) (hwr : ∀ w ∈ fr.whites, fr'.dc.reading w.ds = fr.dc.reading w.ds)
    (hwl : ∀ w ∈ fr.whites, ∀ n ∈ itemLegs (fr.dc.reading w.ds), ℓ' n = ℓ n)
    (ho : fr.outerReading = U₂ ++ V₁ ++ [Sum.inr m₂] ++ V₂ ++ U₁ ++ [Sum.inr m₁])
    (ho' : fr'.outerReading = (U₂ ++ (c₁ ++ c₂.reverse).map Sum.inl ++ U₁ ++ [Sum.inr m₁]) ++
      (V₂ ++ (d₁ ++ d₂.reverse).map Sum.inl ++ V₁ ++ [Sum.inr m₂]))
    (hmap : fr'.outerMap = boMerge fr.outerMap (itemLegs U₂).length c₁.length c₂.length (itemLegs U₁).length
      (itemLegs V₂).length)
    (hpieces : (fr'.pieces.map fun Q => pieceVal Kt Q κ ℓ').prod = (fr.pieces.map fun Q => pieceVal Kt Q κ ℓ).prod)
    (hold : ∀ n ∈ itemLegs (U₂ ++ V₁ ++ [Sum.inr m₂] ++ V₂ ++ U₁ ++ [Sum.inr m₁]), ℓ' n = ℓ n)
    (h₁ : d₁.length = c₂.length) (h₂ : d₂.length = c₁.length) :
    fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ' =
      fr.regionProd ℓ * fr.outerVal Kt κ ℓ * (joinVal c₂ d₁ ℓ' * joinVal c₁ d₂ ℓ') := by
  rw [bb_region_outer_mul U₁ U₂ V₁ V₂ c₁ c₂ d₁ d₂ m₁ m₂ κ ℓ ℓ' 1 hwh hwr hwl ho ho' hmap
    (by rw [one_mul]; exact hpieces) hold h₁ h₂, one_mul]

end SymPlGH.Decision.Even.Open

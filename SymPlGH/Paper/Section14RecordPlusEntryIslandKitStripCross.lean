module

public import SymPlGH.Paper.Section14RecordKitDetachedReadsCross
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitPlain

/-!
# The crossing of the dual colour wire from the left (Section 14.10; Lemma 14.37)

The dual colour wire `Aᵛ` of a side crossing a word `Y` of old letters from its left, `Aᵛ Y → Y Aᵛ`, is the plane
expression of the crossings with the letters of `Y`, the first first (`crossWordL`). Read in `ℂ` it is the passage of
the strand through `Y`: at the colour `i` entering at the left and `j` leaving at the right, the block `h^Y_(j i)` of
the strand of the side at the index lists of `Y` (`crossWordL_dual_mapRep`). Its coupons are plain
(`allCoupons_crossWordL_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open scoped BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

/-- **The passage of the strand through a word, from the left**: at the output `y' ++ [j]` (the word, then the colour
leaving at the right) and the input `i :: y` (the colour entering at the left, then the word), the block
`h^Y_(j i)(y', y)` read in `ℂ`. -/
def crossGL (s : Bool) (Y : Word) (o i : List ℕ) : ℂ :=
  (routeLetters X).K.complexEmbedding
    (wordBlock (routeTable X R).q ((routeTable X R).pass s) Y (o.getD Y.length 0) (i.headD 0) (o.take Y.length)
      i.tail)

/-- **The crossing with one letter from the left has the entries of its key.** -/
theorem crossOneL_mapRep (s c inv : Bool) (y : Letter) {e : OExpr (plusRD X R ex).signature _ _}
    (he : crossOneL X R ex s c inv y = some e) :
    MapRep (plusDataAt X R ex).R.letterDim (plusDataAt X R ex).matC e
      (fun o i => (routeLetters X).K.complexEmbedding (crossEntry (routeTable X R) s c false inv y o i)) := by
  unfold crossOneL at he
  split_ifs at he with h
  obtain rfl := Option.some.inj he
  have hk : keyAt X R ex (.cross s c false inv y)
      (plusWords (routeTable X R) (routeKeyData X R) (.cross s c false inv y)).1
      (plusWords (routeTable X R) (routeKeyData X R) (.cross s c false inv y)).2 = some (keyCoupon X R ex _ h) := by
    unfold keyAt
    rw [dif_pos ⟨h, rfl⟩]
  exact (mapRep_castSource _ _ _).mpr ((mapRep_castTarget _ _ _).mpr
    ((mapRep_castTarget _ _ _).mpr ((mapRep_castSource _ _ _).mpr (keyAt_mapRep X R ex hk))))

theorem crossGL_nil (s : Bool) (a b : ℕ) : crossGL X R s [] [a] [b] = if [a] = [b] then 1 else 0 := by
  unfold crossGL
  by_cases h : a = b
  · subst h; simp [wordBlock]
  · have h' : ¬ a = b := h
    simp [wordBlock, h']

set_option maxHeartbeats 800000 in
/-- **The crossing of the dual colour with a word from the left is the passage of the strand through the word**, read
in `ℂ`. -/
theorem crossWordL_dual_mapRep (s : Bool) : ∀ (Y : Word), (∀ a ∈ Y, a.1 ∈ (routeTable X R).oldLetters) →
    (∀ a ∈ Y, a.1 ∈ (routeKeyData X R).names) → ∀ {e : OExpr (plusRD X R ex).signature _ _},
    crossWordL X R ex s true false Y = some e →
    MapRep (plusDataAt X R ex).R.letterDim (plusDataAt X R ex).matC e (crossGL X R s Y)
  | [], _, _, e, he => by
      have hA : (colourAt X R s true).1 ∈ (routeKeyData X R).names := by
        obtain ⟨hL, hR, -⟩ := routeNames_phys X R
        cases s <;> assumption
      have f1 : ∀ a ∈ [colourAt X R s true], a.1 ∈ (routeKeyData X R).names := fun a ha => by
        rw [List.mem_singleton.mp ha]; exact hA
      simp only [crossWordL, Option.some.injEq] at he
      subst he
      refine (mapRep_castTarget _ _ _).mpr (mapRep_valid X R ex (U := [colourAt X R s true])
        (V := [colourAt X R s true]) f1 f1 (mapRep_id _) fun o i vo vi => ?_)
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (valid_length vo)
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (valid_length vi)
      rw [crossGL_nil]
  | y :: Y, hold, hname, e, he => by
      simp only [crossWordL, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
      obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := he
      have ih := crossWordL_dual_mapRep s Y (fun a ha => hold a (List.mem_cons_of_mem _ ha))
        (fun a ha => hname a (List.mem_cons_of_mem _ ha)) he₂
      have h₁ := crossOneL_mapRep X R ex s true false y he₁
      have hA : (colourAt X R s true).1 ∈ (routeKeyData X R).names := by
        obtain ⟨hL, hR, -⟩ := routeNames_phys X R
        cases s <;> assumption
      have fi : ∀ a ∈ colourAt X R s true :: y :: Y, a.1 ∈ (routeKeyData X R).names := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hA
        · exact hname a ha
      have fo : ∀ a ∈ y :: Y ++ [colourAt X R s true], a.1 ∈ (routeKeyData X R).names := by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hname a ha
        · rw [List.mem_singleton.mp ha]; exact hA
      have fm : ∀ a ∈ y :: colourAt X R s true :: Y, a.1 ∈ (routeKeyData X R).names := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hname _ List.mem_cons_self
        · rcases List.mem_cons.mp ha with rfl | ha
          · exact hA
          · exact hname a (List.mem_cons_of_mem _ ha)
      refine (mapRep_castSource _ _ _).mpr ((mapRep_castTarget _ _ _).mpr
        (mapRep_valid X R ex (U := colourAt X R s true :: y :: Y) (V := y :: Y ++ [colourAt X R s true]) fi fo
          (mapRep_comp (mapRep_tensor h₁ (mapRep_id _))
            ((mapRep_castSource _ _ _).mpr (mapRep_tensor (mapRep_id _) ih))) fun o i vo vi => ?_))
      rw [show [plusLo X R ex y, plusLo X R ex (colourAt X R s true)] ++ Y.map (plusLo X R ex) =
        (y :: colourAt X R s true :: Y).map (plusLo X R ex) from rfl, lsum_plus X R ex _ fm]
      obtain ⟨i0, yi, iY, rfl, hi0, hyi, viY⟩ : ∃ i0 yi iY, i = i0 :: yi :: iY ∧
          i0 < (routeTable X R).alphabet.dim (colourAt X R s true).1 ∧ yi < (routeTable X R).alphabet.dim y.1 ∧
          Valid (routeTable X R).alphabet.dim Y iY := by
        cases vi with
        | cons h t =>
          cases t with
          | cons h' t' => exact ⟨_, _, _, rfl, h, h', t'⟩
      obtain ⟨u, jl, rfl, vu, vj⟩ := valid_append_iff.mp vo
      obtain ⟨j, rfl⟩ : ∃ j, jl = [j] := List.length_eq_one_iff.mp (valid_length vj)
      obtain ⟨yo, oY, rfl, hyo, voY⟩ : ∃ yo oY, u = yo :: oY ∧ yo < (routeTable X R).alphabet.dim y.1 ∧
          Valid (routeTable X R).alphabet.dim Y oY := by
        cases vu with
        | cons h t => exact ⟨_, _, rfl, h, t⟩
      have loY : oY.length = Y.length := valid_length voY
      simp only [sumOver, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, List.take_succ_cons,
        List.take_zero, List.drop_succ_cons, List.drop_zero, List.cons_append, List.length_map]
      have inner : ∀ (m0 k0 : ℕ), sumOver (routeTable X R).alphabet.dim Y (fun l =>
          ((if [yo] = [m0] then 1 else 0) * crossGL X R s Y (oY ++ [j]) (k0 :: l)) *
            ((routeLetters X).K.complexEmbedding (crossEntry (routeTable X R) s true false false y [m0, k0] [i0, yi]) *
              (if l = iY then 1 else 0))) =
          (if [yo] = [m0] then 1 else 0) * crossGL X R s Y (oY ++ [j]) (k0 :: iY) *
            (routeLetters X).K.complexEmbedding (crossEntry (routeTable X R) s true false false y [m0, k0] [i0, yi]) := by
        intro m0 k0
        rw [← sumOver_delta_l _ Y iY viY (fun l =>
          (if [yo] = [m0] then 1 else 0) * crossGL X R s Y (oY ++ [j]) (k0 :: l) *
            (routeLetters X).K.complexEmbedding (crossEntry (routeTable X R) s true false false y [m0, k0] [i0, yi]))]
        refine sumOver_congr _ Y fun l _ => ?_
        by_cases hl : l = iY
        · subst hl; simp
        · have hl' : ¬ iY = l := fun e => hl e.symm
          simp [hl, hl']
      simp only [inner]
      rw [Finset.sum_eq_single ⟨yo, hyo⟩ (fun m _ hm => by
        have : ¬ [yo] = [m.val] := fun e => hm (Fin.ext (List.cons.inj e).1.symm)
        simp [this]) (by simp)]
      simp only [ite_true, one_mul]
      have hdA : (routeTable X R).alphabet.dim (colourAt X R s true).1 = (routeTable X R).q :=
        (routeTable X R).dim_strand s
      have hy := hold y List.mem_cons_self
      unfold crossGL
      have hgd : (oY ++ [j]).getD Y.length 0 = j := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), loY, Nat.sub_self]; rfl
      have htk : (oY ++ [j]).take Y.length = oY := by rw [← loY, List.take_left]
      simp only [List.headD_cons, List.tail_cons, List.length_cons, List.getD_cons_succ, hgd,
        List.take_succ_cons, htk, wordBlock, map_sum, map_mul]
      rw [Fin.sum_univ_eq_sum_range (fun x => (routeLetters X).K.complexEmbedding
          (wordBlock (routeTable X R).q ((routeTable X R).pass s) Y j x oY iY) *
          (routeLetters X).K.complexEmbedding (crossEntry (routeTable X R) s true false false y [yo, x] [i0, yi])),
        Fin.sum_univ_eq_sum_range (fun x => (routeLetters X).K.complexEmbedding ((routeTable X R).pass s y x i0 yo yi) *
          (routeLetters X).K.complexEmbedding (wordBlock (routeTable X R).q ((routeTable X R).pass s) Y j x oY iY)),
        hdA]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_comm]
      congr 2
      show (routeTable X R).pass s (dualLetter y) i0 x yi yo = _
      exact (routeTable X R).mate s y hy i0 x yi yo

set_option hygiene false in
local notation "𝐋" => routeLifted (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (routePerm X)

set_option maxHeartbeats 400000 in
/-- **The crossing of a colour from the left with one old letter** has its crossing coupon as its only coupon. -/
theorem allCoupons_crossOneL_of (p : Fin (plusRD X R ex).signature.coupons → Prop)
    (hp : ∀ (s c : Bool) (y : Letter) (h : PlusKey.cross s c false false y ∈ plusKeysAt X R ex),
      y.1 ∈ (routeLetters X).oldLetters → p (keyCoupon X R ex _ h)) (s c : Bool) {y : Letter}
    (hy : y.1 ∈ (routeLetters X).oldLetters) {e₁ : OExpr (plusRD X R ex).signature
      [plusLo X R ex (colourAt X R s c), plusLo X R ex y] [plusLo X R ex y, plusLo X R ex (colourAt X R s c)]}
    (he₁ : crossOneL X R ex s c false y = some e₁) : Expr.AllCoupons p e₁ := by
  unfold crossOneL at he₁
  split_ifs at he₁ with h
  obtain rfl := Option.some.inj he₁
  unfold keyExpr
  rw [allCoupons_castSource, allCoupons_castTarget, allCoupons_castTarget, allCoupons_castSource]
  exact hp s c y h hy

set_option maxHeartbeats 400000 in
/-- **The coupons of the crossing of a colour from the left with a word of old letters** are its crossings with the
letters. -/
theorem allCoupons_crossWordL_of (p : Fin (plusRD X R ex).signature.coupons → Prop)
    (hp : ∀ (s c : Bool) (y : Letter) (h : PlusKey.cross s c false false y ∈ plusKeysAt X R ex),
      y.1 ∈ (routeLetters X).oldLetters → p (keyCoupon X R ex _ h)) (s c : Bool) :
    ∀ (Y : Word), (∀ a ∈ Y, a.1 ∈ (routeLetters X).oldLetters) →
      ∀ e, crossWordL X R ex s c false Y = some e → Expr.AllCoupons p e := by
  intro Y
  induction Y with
  | nil =>
      intro _ e he
      obtain rfl := Option.some.inj he
      exact (allCoupons_castTarget p _ _).mpr trivial
  | cons y Y ih =>
      intro hY e he
      obtain ⟨e₁, he₁, rest⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨e₂, he₂, rfl⟩ := Option.map_eq_some_iff.mp rest
      refine (allCoupons_castSource p _ _).mpr ((allCoupons_castTarget p _ _).mpr ?_)
      refine ⟨⟨allCoupons_crossOneL_of X R ex p hp s c (hY y List.mem_cons_self) he₁, trivial⟩, ?_⟩
      exact (allCoupons_castSource p _ _).mpr
        ⟨trivial, ih (fun a ha => hY a (List.mem_cons_of_mem _ ha)) e₂ he₂⟩

/-- **The crossing of a colour from the left with a word of old letters is plain.** -/
theorem plainAt_crossWordL (s c : Bool) (Y : Word) (hY : ∀ a ∈ Y, a.1 ∈ (routeLetters X).oldLetters) {e}
    (he : crossWordL X R ex s c false Y = some e) :
    PlainAt (𝐋).dim (𝐋).σ ((𝐋).passage (plusTD_laws X R ex)) (plusRD X R ex).signatureMat e :=
  (plainAt_of_coupons _ _ _ _ _ (allCoupons_crossWordL_of X R ex _
    (fun s c y h hy => plusPlainCoupon_cross' X R ex s c false y hy h) s c Y hY e he)).2

/-- **The crossing of a colour from the right with a word of old letters is plain.** -/
theorem plainAt_crossWordR (s c : Bool) (Y : Word) (hY : ∀ a ∈ Y, a.1 ∈ (routeLetters X).oldLetters) {e}
    (he : crossWordR X R ex s c false Y = some e) :
    PlainAt (𝐋).dim (𝐋).σ ((𝐋).passage (plusTD_laws X R ex)) (plusRD X R ex).signatureMat e :=
  (plainAt_of_coupons _ _ _ _ _ (allCoupons_crossWordR_of X R ex _
    (fun s c y h hy => plusPlainCoupon_cross' X R ex s c true y hy h) s c Y hY e he)).2

end SymPlGH.Paper.Section14Record

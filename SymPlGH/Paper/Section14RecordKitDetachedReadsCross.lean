module

public import SymPlGH.Paper.Section14RecordPlusDatumReadings

/-!
# The crossings of the expansion read as passages of the strand

The crossing of the colour wire `A` of a side with a word `Y` from its right, `Y A → A Y`, is the plane expression of
the crossings with the letters of `Y`, the last first (`crossWordR`). Read in `ℂ` it is the passage of the strand
through `Y`: at the colour `b` entering from the right and `a` leaving at the left, it is the block
`h^Y_(b a)` of the strand of the side at the index lists of `Y` (`crossWordR_mapRep`).

Section 14.10 ('The expansion of the closed diagram').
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

/-- **The passage of the strand through a word, from the right**: at the output `a :: y'` (the colour leaving at the
left, then the word) and the input `y ++ [b]` (the word, then the colour entering at the right), the block
`h^Y_(b a)(y', y)` read in `ℂ`. -/
def crossG (s : Bool) (Y : Word) (o i : List ℕ) : ℂ :=
  (routeLetters X).K.complexEmbedding
    (wordBlock (routeTable X R).q ((routeTable X R).pass s) Y (i.getD Y.length 0) (o.headD 0) o.tail
      (i.take Y.length))

/-- **The crossing with one letter from the right has the entries of its key.** -/
theorem crossOneR_mapRep (s c inv : Bool) (y : Letter) {e : OExpr (plusRD X R ex).signature _ _}
    (he : crossOneR X R ex s c inv y = some e) :
    MapRep (plusDataAt X R ex).R.letterDim (plusDataAt X R ex).matC e
      (fun o i => (routeLetters X).K.complexEmbedding (crossEntry (routeTable X R) s c true inv y o i)) := by
  unfold crossOneR at he
  split_ifs at he with h
  obtain rfl := Option.some.inj he
  have hk : keyAt X R ex (.cross s c true inv y) (plusWords (routeTable X R) (routeKeyData X R) (.cross s c true inv y)).1
      (plusWords (routeTable X R) (routeKeyData X R) (.cross s c true inv y)).2 = some (keyCoupon X R ex _ h) := by
    unfold keyAt
    rw [dif_pos ⟨h, rfl⟩]
  exact (mapRep_castSource _ _ _).mpr ((mapRep_castTarget _ _ _).mpr
    ((mapRep_castTarget _ _ _).mpr ((mapRep_castSource _ _ _).mpr (keyAt_mapRep X R ex hk))))

/-- Sums over the assignments of words of names of the expansion. -/
theorem lsum_plus (W : Word) (hW : ∀ a ∈ W, a.1 ∈ (routeKeyData X R).names) (H : List ℕ → ℂ) :
    lsum (plusRD X R ex).letterDim (W.map (plusLo X R ex)) H = sumOver (routeTable X R).alphabet.dim W H :=
  sum_idxList W (plus_fits X R ex hW) H

/-- A function of index lists represents an expression when it agrees, at the valid index lists, with one that
does. -/
theorem mapRep_valid {U V : Word} (hU : ∀ a ∈ U, a.1 ∈ (routeKeyData X R).names)
    (hV : ∀ a ∈ V, a.1 ∈ (routeKeyData X R).names) {e : OExpr (plusRD X R ex).signature (U.map (plusLo X R ex))
      (V.map (plusLo X R ex))} {G G' : List ℕ → List ℕ → ℂ}
    (h : MapRep (plusRD X R ex).letterDim (plusDataAt X R ex).matC e G)
    (same : ∀ o i, Valid (routeTable X R).alphabet.dim V o → Valid (routeTable X R).alphabet.dim U i →
      G o i = G' o i) :
    MapRep (plusRD X R ex).letterDim (plusDataAt X R ex).matC e G' :=
  h.congr fun y x => same _ _ (valid_idxList V (plus_fits X R ex hV) y) (valid_idxList U (plus_fits X R ex hU) x)

theorem crossG_nil (s : Bool) (a b : ℕ) : crossG X R s [] [a] [b] =
    if [a] = [b] then 1 else 0 := by
  unfold crossG
  by_cases h : a = b
  · subst h; simp [wordBlock]
  · have h' : ¬ b = a := fun e => h e.symm
    simp [wordBlock, h, h']

set_option maxHeartbeats 800000 in
/-- **The crossing with a word from the right is the passage of the strand through the word**, read in `ℂ`. -/
theorem crossWordR_mapRep (s : Bool) : ∀ (Y : Word), (∀ a ∈ Y, a.1 ∈ (routeTable X R).oldLetters) →
    (∀ a ∈ Y, a.1 ∈ (routeKeyData X R).names) → ∀ {e : OExpr (plusRD X R ex).signature _ _},
    crossWordR X R ex s false false Y = some e →
    MapRep (plusDataAt X R ex).R.letterDim (plusDataAt X R ex).matC e (crossG X R s Y)
  | [], _, _, e, he => by
      have hA : (colourAt X R s false).1 ∈ (routeKeyData X R).names := by
        obtain ⟨hL, hR, -⟩ := routeNames_phys X R
        cases s <;> assumption
      have f1 : ∀ a ∈ [colourAt X R s false], a.1 ∈ (routeKeyData X R).names := fun a ha => by
        rw [List.mem_singleton.mp ha]; exact hA
      simp only [crossWordR, Option.some.injEq] at he
      subst he
      refine (mapRep_castSource _ _ _).mpr (mapRep_valid X R ex (U := [colourAt X R s false])
        (V := [colourAt X R s false]) f1 f1 (mapRep_id _) fun o i vo vi => ?_)
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (valid_length vo)
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (valid_length vi)
      rw [crossG_nil]
  | y :: Y, hold, hname, e, he => by
      simp only [crossWordR, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
      obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := he
      have ih := crossWordR_mapRep s Y (fun a ha => hold a (List.mem_cons_of_mem _ ha))
        (fun a ha => hname a (List.mem_cons_of_mem _ ha)) he₂
      have h₁ := crossOneR_mapRep X R ex s false false y he₁
      have hA : (colourAt X R s false).1 ∈ (routeKeyData X R).names := by
        obtain ⟨hL, hR, -⟩ := routeNames_phys X R
        cases s <;> assumption
      have fo : ∀ a ∈ colourAt X R s false :: y :: Y, a.1 ∈ (routeKeyData X R).names := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hA
        · exact hname a ha
      have fi : ∀ a ∈ y :: Y ++ [colourAt X R s false], a.1 ∈ (routeKeyData X R).names := by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hname a ha
        · rw [List.mem_singleton.mp ha]; exact hA
      have fm : ∀ a ∈ y :: colourAt X R s false :: Y, a.1 ∈ (routeKeyData X R).names := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hname _ List.mem_cons_self
        · rcases List.mem_cons.mp ha with rfl | ha
          · exact hA
          · exact hname a (List.mem_cons_of_mem _ ha)
      refine (mapRep_castSource _ _ _).mpr ((mapRep_castTarget _ _ _).mpr
        (mapRep_valid X R ex (U := y :: Y ++ [colourAt X R s false]) (V := colourAt X R s false :: y :: Y) fi fo
          (mapRep_comp (mapRep_tensor (mapRep_id _) ih)
            ((mapRep_castSource _ _ _).mpr (mapRep_tensor h₁ (mapRep_id _)))) fun o i vo vi => ?_))
      rw [show [plusLo X R ex y] ++ (colourAt X R s false :: Y).map (plusLo X R ex) =
        (y :: colourAt X R s false :: Y).map (plusLo X R ex) from rfl, lsum_plus X R ex _ fm]
      obtain ⟨u, bl, rfl, vu, vb⟩ := valid_append_iff.mp vi
      obtain ⟨b, rfl⟩ : ∃ b, bl = [b] := List.length_eq_one_iff.mp (valid_length vb)
      obtain ⟨yi, iY, rfl, hyi, viY⟩ : ∃ yi iY, u = yi :: iY ∧ yi < (routeTable X R).alphabet.dim y.1 ∧
          Valid (routeTable X R).alphabet.dim Y iY := by
        cases vu with
        | cons h t => exact ⟨_, _, rfl, h, t⟩
      obtain ⟨a, yo, oY, rfl, -, hyo, voY⟩ : ∃ a yo oY, o = a :: yo :: oY ∧
          a < (routeTable X R).alphabet.dim (colourAt X R s false).1 ∧ yo < (routeTable X R).alphabet.dim y.1 ∧
          Valid (routeTable X R).alphabet.dim Y oY := by
        cases vo with
        | cons h t =>
          cases t with
          | cons h' t' => exact ⟨_, _, _, rfl, h, h', t'⟩
      have liY : iY.length = Y.length := valid_length viY
      simp only [sumOver, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, List.take_succ_cons,
        List.take_zero, List.drop_succ_cons, List.drop_zero, List.cons_append]
      have hgd : (iY ++ [b]).getD Y.length 0 = b := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), liY, Nat.sub_self]; rfl
      have htk : (iY ++ [b]).take Y.length = iY := by rw [← liY, List.take_left]
      have inner : ∀ (i0 x0 : ℕ), sumOver (routeTable X R).alphabet.dim Y (fun l =>
          ((routeLetters X).K.complexEmbedding (crossEntry (routeTable X R) s false true false y [a, yo] [i0, x0]) *
            (if oY = l then 1 else 0)) * ((if [i0] = [yi] then 1 else 0) * crossG X R s Y (x0 :: l) (iY ++ [b]))) =
          (routeLetters X).K.complexEmbedding (crossEntry (routeTable X R) s false true false y [a, yo] [i0, x0]) *
            ((if [i0] = [yi] then 1 else 0) * crossG X R s Y (x0 :: oY) (iY ++ [b])) := by
        intro i0 x0
        rw [← sumOver_delta_l _ Y oY voY (fun l =>
          (routeLetters X).K.complexEmbedding (crossEntry (routeTable X R) s false true false y [a, yo] [i0, x0]) *
            ((if [i0] = [yi] then 1 else 0) * crossG X R s Y (x0 :: l) (iY ++ [b])))]
        exact sumOver_congr _ Y fun l _ => by ring
      simp only [inner]
      rw [Finset.sum_eq_single ⟨yi, hyi⟩ (fun m _ hm => by
        have : ¬ [m.val] = [yi] := fun e => hm (Fin.ext (List.cons.inj e).1)
        simp [this]) (by simp)]
      simp only [ite_true, one_mul]
      have hdA : (routeTable X R).alphabet.dim (colourAt X R s false).1 = (routeTable X R).q :=
        (routeTable X R).dim_strand s
      have hy := hold y List.mem_cons_self
      unfold crossG
      simp only [List.headD_cons, List.tail_cons, List.length_cons, List.getD_cons_succ, hgd,
        List.take_succ_cons, htk, wordBlock, map_sum, map_mul]
      rw [Fin.sum_univ_eq_sum_range (fun x => (routeLetters X).K.complexEmbedding
          (crossEntry (routeTable X R) s false true false y [a, yo] [yi, x]) *
          (routeLetters X).K.complexEmbedding (wordBlock (routeTable X R).q ((routeTable X R).pass s) Y b x oY iY)),
        Fin.sum_univ_eq_sum_range (fun x => (routeLetters X).K.complexEmbedding ((routeTable X R).pass s y x a yo yi) *
          (routeLetters X).K.complexEmbedding (wordBlock (routeTable X R).q ((routeTable X R).pass s) Y b x oY iY)),
        hdA]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 2
      show (routeTable X R).pass s (dualLetter y) a x yi yo = _
      exact (routeTable X R).mate s y hy a x yi yo

/-- **The bounded read of the colour beside an identity has the entries of the identity.** -/
theorem mapRep_boundedRead_tensor (s : Bool) (Y : Word) :
    MapRep (plusDataAt X R ex).R.letterDim (plusDataAt X R ex).matC
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (boundedRead (S := (plusRD X R ex).signature)
        (plusLo X R ex (colourAt X R s false))) (SymPlGH.Evaluation.Odd.Record.Expr.id (Y.map (plusLo X R ex))))
      fun o i => if o = i then 1 else 0 := by
  intro y x
  have hv := congrFun (congrFun (value_boundedRead_tensor (S := (plusRD X R ex).signature)
    (plusDataAt X R ex).R.letterDim (plusDataAt X R ex).matC (plusLo X R ex (colourAt X R s false))
    (Y.map (plusLo X R ex))) y) x
  erw [hv, Matrix.one_apply]
  by_cases h : y = x
  · subst h
    exact (if_pos rfl).trans (if_pos rfl).symm
  · exact (if_neg h).trans (if_neg (fun e => h ((idxList_eq_iff _ _ y x).mp e))).symm

/-- **The read crossing of a side at a word followed by the colour wire is the crossing from the right**, read as the
passage of the strand. -/
theorem crossTableS_mapRep (s s' : Bool) (Y : Word) (hold : ∀ a ∈ Y, a.1 ∈ (routeTable X R).oldLetters)
    (hname : ∀ a ∈ Y, a.1 ∈ (routeKeyData X R).names)
    {e : OExpr (plusRD X R ex).signature ((Y ++ [colourAt X R s false]).map (plusLo X R ex))
      ((colourAt X R s false :: Y).map (plusLo X R ex))}
    (he : crossTableS X R ex s' (Y ++ [colourAt X R s false]) (colourAt X R s false :: Y) = some e) :
    MapRep (plusDataAt X R ex).R.letterDim (plusDataAt X R ex).matC e (crossG X R s Y) := by
  unfold crossTableS at he
  split_ifs at he with h
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
  have hl := h.1.1
  rw [List.dropLast_concat] at hl
  have hc := List.append_cancel_left hl
  simp only [List.cons.injEq, and_true] at hc
  obtain ⟨hs, -⟩ := Prod.mk.inj hc
  have hss : s' = s := by
    by_contra hne
    have := routeStrands_ne X R
    cases s <;> cases s' <;> simp_all [PhysicalLabels.strand, colourAt, colourLetter]
  subst hss
  unfold crossReadR at he'
  obtain ⟨e'', he'', rfl⟩ := Option.map_eq_some_iff.mp he'
  have hm := crossWordR_mapRep X R ex s' _ (by rw [List.dropLast_concat]; exact hold)
    (by rw [List.dropLast_concat]; exact hname) he''
  refine (mapRep_castSource _ _ _).mpr ((mapRep_castTarget _ _ _).mpr
    ((mapRep_comp_delta hm (mapRep_boundedRead_tensor X R ex s' _)).congr fun y x => ?_))
  simp only [List.dropLast_concat]

/-- **The table of the crossings at a word followed by the colour wire is the crossing from the right**, read as the
passage of the strand. -/
theorem crossTable_mapRep (s : Bool) (Y : Word) (hold : ∀ a ∈ Y, a.1 ∈ (routeTable X R).oldLetters)
    (hname : ∀ a ∈ Y, a.1 ∈ (routeKeyData X R).names)
    {e : OExpr (plusRD X R ex).signature ((Y ++ [colourAt X R s false]).map (plusLo X R ex))
      ((colourAt X R s false :: Y).map (plusLo X R ex))}
    (he : crossTable X R ex (Y ++ [colourAt X R s false]) (colourAt X R s false :: Y) = some e) :
    MapRep (plusDataAt X R ex).R.letterDim (plusDataAt X R ex).matC e (crossG X R s Y) := by
  unfold crossTable at he
  cases h1 : crossTableS X R ex false (Y ++ [colourAt X R s false]) (colourAt X R s false :: Y) with
  | some e1 =>
      rw [h1, Option.orElse_some] at he
      cases he
      exact crossTableS_mapRep X R ex s false Y hold hname h1
  | none =>
      rw [h1, Option.orElse_none] at he
      exact crossTableS_mapRep X R ex s true Y hold hname he

/-- **The table of the crossings has the crossing from the right** at a word of old letters followed by the colour
wire. -/
theorem crossTable_isSome (s : Bool) (Y : Word) (hold : ∀ a ∈ Y, a.1 ∈ (routeTable X R).oldLetters) :
    (crossTable X R ex (Y ++ [colourAt X R s false]) (colourAt X R s false :: Y)).isSome := by
  have hY' : ∀ a ∈ Y, a.1 ∈ (routeKeyData X R).names := fun a ha => routeNames_old X R _ (hold a ha)
  have hS : (crossTableS X R ex s (Y ++ [colourAt X R s false]) (colourAt X R s false :: Y)).isSome := by
    unfold crossTableS
    rw [dif_pos (by simpa using hold), Option.isSome_map, List.dropLast_concat]
    exact crossReadR_isSome X R ex s Y hY'
  unfold crossTable
  cases h0 : crossTableS X R ex false (Y ++ [colourAt X R s false]) (colourAt X R s false :: Y) with
  | some e0 => rfl
  | none =>
      cases s
      · rw [h0] at hS; exact absurd hS (by simp)
      · simpa using hS

end SymPlGH.Paper.Section14Record

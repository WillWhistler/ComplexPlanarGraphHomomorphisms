module

public import SymPlGH.Paper.Section14RecordKitDetachedReadsTree
public import SymPlGH.Paper.Section14RecordKitValues
public import SymPlGH.Paper.Section14RecordDetachedReversed
public import SymPlGH.Paper.Section14RecordKitCorrespondBoxes

/-!
# The maps `φ_ψ` of Lemma 14.22 read as the expansion

At a bank wire type the box of a detached tree, the candidate of the completion of the island seen from the face
(`detachedMapR`), is the expansion of the map `φ_ψ` in the local tensors of the catalogue (`PlusCatalogue.phiV`): the
inclusion of the bank wire into the matrices `[A^∨, A]` of the colour wire (the closure of the chart of the vacuum),
the tree hung from the equality tensor of one leg, the leg `A` passing the string of the tree, and the pairing of the
two legs (`detachedReads`). The chart reads the inclusion, the strip of the strand through the contour string reads the
crossings, and the vector of the tree reads the tree.

Lemma 14.22 and Section 14.10 ('The expansion of the closed diagram').
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
  SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open scoped BigOperators

section Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {wk : ℕ → Word}

/-- **The strings of the ports of a list of items spell the string of the items.** -/
theorem portWords_flatten (hwl : ∀ a, Cat.wl a = wholeWord wk a) :
    ∀ l : List Item, (Cat.portWords ws l).flatten = Cat.flatW (itemsWord ws l)
  | [] => rfl
  | it :: l => by
      have ih := portWords_flatten hwl l
      simp only [PlusCatalogue.portWords, List.flatMap_cons, List.flatten_append] at ih ⊢
      rw [ih]
      simp only [itemsWord, List.flatMap_cons, flatW_append]
      congr 1
      cases it with
      | node i b =>
          cases b
          · simp [Item.word]
          · simp [Item.word, flatW_dual hwl]
      | wire a =>
          simp [Item.word, PlusCatalogue.flatW, List.flatten, List.map_map]
          induction Cat.wl a with
          | nil => rfl
          | cons x xs ih => simp [ih]

end Generic

/-- Sums over the assignments of a word for two dimensions that agree on its letters. -/
theorem sumOver_dim_congr {K : Type} [AddCommMonoid K] (d d' : ℕ → ℕ) :
    ∀ (W : Word), (∀ a ∈ W, d a.1 = d' a.1) → ∀ f : List ℕ → K, sumOver d W f = sumOver d' W f
  | [], _, _ => rfl
  | a :: W, h, f => by
      simp only [sumOver]
      rw [Fin.sum_univ_eq_sum_range (fun i => sumOver d W fun l => f (i :: l)),
        Fin.sum_univ_eq_sum_range (fun i => sumOver d' W fun l => f (i :: l)), h a List.mem_cons_self]
      exact Finset.sum_congr rfl fun i _ =>
        sumOver_dim_congr d d' W (fun b hb => h b (List.mem_cons_of_mem _ hb)) _

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

local notation "𝕋" => routeTable X (routeTyping X)
local notation "κR" => routeKeyData X (routeTyping X)
local notation "𝒞" => plusCatalogue X B V

/-- **The equality tensor of the colour of a side with one leg is the vector `1`.** -/
theorem reading_eqOne (s : Bool) {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : (𝒞).eqOne s = some k) :
    NVal.EqOn (𝕋).alphabet.dim (couponVal (P := plusDataAt X (routeTyping X) (kitExtra X B V)) k [] [kitColour X s])
      ⟨[], [kitColour X s], fun _ _ => 1⟩ := by
  have h' : oldAt X (routeTyping X) (kitExtra X B V) (.one (kitColour X s)) [] [kitColour X s] = some k := h
  have hw := oldAt_words X (routeTyping X) (kitExtra X B V) h'
  have hm := oldAt_mapRep X (routeTyping X) (kitExtra X B V) h'
  have hn := kitColour_name X s
  have h2 : ∀ a ∈ [kitColour X s], a.1 ∈ (κR).names := fun a ha => by
    rw [List.mem_singleton.mp ha]; exact hn
  refine ⟨rfl, rfl, fun o i ho hi => ?_⟩
  have e1 := datumFun_eq_of_mapRep (lo := plusLo X (routeTyping X) (kitExtra X B V)) (D := (𝕋).alphabet.dim) _
    hw.1 hw.2 (plus_fits X (routeTyping X) (kitExtra X B V) (W := []) (fun a ha => absurd ha List.not_mem_nil))
    (plus_fits X (routeTyping X) (kitExtra X B V) h2) hm o i ho hi
  simp only [couponVal]
  erw [e1]
  show (routeLetters X).K.complexEmbedding 1 = 1
  exact map_one _

/-- **The crossing of the colour wire with a list of strings from the right is the passage of the strand through
their concatenation.** -/
theorem crossLeftV_eqOn (s : Bool) (Ys : List Word) (hold : ∀ a ∈ Ys.flatten, a.1 ∈ (𝕋).oldLetters) :
    NVal.EqOn (𝕋).alphabet.dim ((𝒞).crossLeftV (𝕋).alphabet.dim s false Ys)
      ⟨Ys.flatten ++ [kitColour X s], kitColour X s :: Ys.flatten, crossG X (routeTyping X) s Ys.flatten⟩ := by
  have hdA : (𝕋).alphabet.dim (kitColour X s).1 = (𝕋).q := (𝕋).dim_strand s
  have hsrc : ((𝒞).crossLeftV (𝕋).alphabet.dim s false Ys).src = Ys.flatten ++ [kitColour X s] := by
    show ((𝒞).crossLeftRevV (𝕋).alphabet.dim s false Ys.reverse).src = _
    rw [crossLeftRevV_src, List.reverse_reverse, plusCatalogue_colourLetter]
  have htgt : ((𝒞).crossLeftV (𝕋).alphabet.dim s false Ys).tgt = kitColour X s :: Ys.flatten := by
    show ((𝒞).crossLeftRevV (𝕋).alphabet.dim s false Ys.reverse).tgt = _
    rw [crossLeftRevV_tgt, List.reverse_reverse, plusCatalogue_colourLetter]
  refine ⟨hsrc, htgt, fun o i vo vi => ?_⟩
  rw [htgt] at vo
  rw [hsrc] at vi
  obtain ⟨a, O, rfl, ha, vO⟩ : ∃ a O, o = a :: O ∧ a < (𝕋).alphabet.dim (kitColour X s).1 ∧
      Valid (𝕋).alphabet.dim Ys.flatten O := by
    cases vo with
    | cons h t => exact ⟨_, _, rfl, h, t⟩
  obtain ⟨u, bl, rfl, vu, vb⟩ := valid_append_iff.mp vi
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (valid_length vb)
  have hb : b < (𝕋).q := by rw [← hdA]; cases vb with | cons h _ => exact h
  have hrr : Ys.reverse.reverse.flatten = Ys.flatten := by rw [List.reverse_reverse]
  show ((𝒞).crossLeftRevV (𝕋).alphabet.dim s false Ys.reverse).f ([a] ++ O) (u ++ [b]) = _
  rw [crossLeftRevV_f X B V s Ys.reverse (by rw [hrr]; exact hold) (by rw [hrr]; exact vO) (by rw [hrr]; exact vu)
    (by rw [← hdA]; exact ha) hb, hrr]
  unfold crossG
  have lu := valid_length vu
  have hgd : (u ++ [b]).getD Ys.flatten.length 0 = b := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), lu, Nat.sub_self]; rfl
  have htk : (u ++ [b]).take Ys.flatten.length = u := by rw [← lu, List.take_left]
  simp only [List.headD_cons, List.tail_cons, hgd, htk]

/-- The bank wire types are the bank blocks of the vacua. -/
theorem bankWires_bankBlock {w : ℕ} (hw : w ∈ bankWires X) :
    ∃ s0 ω, ω ∈ (𝕋).vacua s0 ∧ w = bankBlock s0 ω := by
  rcases List.mem_append.mp hw with h | h
  · obtain ⟨ω, hω, rfl⟩ := List.mem_map.mp h
    exact ⟨false, ω, hω, rfl⟩
  · obtain ⟨ω, hω, rfl⟩ := List.mem_map.mp h
    exact ⟨true, ω, hω, rfl⟩

/-- The catalogue puts a bank wire type on the side of its bank. -/
theorem side_bankBlock (s0 : Bool) {ω : ℕ} (hω : ω ∈ (𝕋).vacua s0) :
    (plusCatalogue X (routeBlocks X) (routeBanks X)).side (bankBlock s0 ω, false) = s0 := by
  show decide (bankBlock s0 ω ∈ (routeBanks X).banks true) = s0
  cases s0
  · rw [decide_eq_false_iff_not]
    intro h
    obtain ⟨ω', -, e⟩ := List.mem_map.mp h
    have h1 := (bankBlock_digits true ω').2.2
    rw [e, (bankBlock_digits false ω).2.2] at h1
    exact absurd h1 (by simp)
  · exact decide_eq_true (List.mem_map_of_mem hω)

theorem plusCatalogue_wl_whole (a : Letter) :
    (plusCatalogue X (routeBlocks X) (routeBanks X)).wl a = wholeWord (routeBlocks X).wl a := by
  obtain ⟨c, _ | _⟩ := a <;> rfl

set_option maxHeartbeats 3200000 in
/-- **The maps `φ_ψ` of Lemma 14.22 read as the expansion** (`DetachedReads`). -/
theorem detachedReads : DetachedReads X := by
  intro ws t w hw l tm hl hs ht hv
  obtain ⟨s0, ω, hω, rfl⟩ := bankWires_bankBlock X hw
  have hside := side_bankBlock X s0 hω
  rw [hside] at hs hv
  obtain ⟨-, hd2, hd3⟩ := bankBlock_digits s0 ω
  obtain ⟨hts, htt, htf⟩ := treeV_reads X (routeBlocks X) (routeBanks X) ws s0 t tm hv
  have hYf : ((plusCatalogue X (routeBlocks X) (routeBanks X)).portWords ws (dualItems l)).flatten = tm.tgt := by
    rw [portWords_flatten _ ws (plusCatalogue_wl_whole X),
      treeV_tgt_dual (plusCatalogue_wl_whole X) s0 t tm l hs hv hl]
  set Ys := (plusCatalogue X (routeBlocks X) (routeBanks X)).portWords ws (dualItems l) with hYs
  have hold : ∀ a ∈ Ys.flatten, a.1 ∈ (𝕋).oldLetters := by
    rw [hYs, portWords_flatten _ ws (plusCatalogue_wl_whole X)]
    exact flatW_old X (routeBlocks X) (routeBanks X) _
  have hb : bankBlock s0 ω ∈ (routeBanks X).banks s0 := List.mem_map_of_mem hω
  obtain ⟨ki, hki⟩ := Option.isSome_iff_exists.mp
    (plusCatalogue_inclusion_isSome X (routeBlocks X) (routeBanks X) s0 hb)
  obtain ⟨ko, hko⟩ := Option.isSome_iff_exists.mp (plusCatalogue_eqOne_isSome X (routeBlocks X) (routeBanks X) s0)
  obtain ⟨kt, hkt⟩ := Option.isSome_iff_exists.mp (plusCatalogue_eqTwo_isSome X (routeBlocks X) (routeBanks X) s0)
  have hdA : (𝕋).alphabet.dim (kitColour X s0).1 = (𝕋).q := (𝕋).dim_strand s0
  have hdA' : (𝕋).alphabet.dim (colourAt X (routeTyping X) s0 true).1 = (𝕋).q := (𝕋).dim_strand s0
  have eInc := reading_inclusion X (routeBlocks X) (routeBanks X) s0 (bankBlock s0 ω) hki
  have eOne := reading_eqOne X (routeBlocks X) (routeBanks X) s0 hko
  have eTwo := reading_eqTwo X (routeBlocks X) (routeBanks X) s0 hkt
  have eCr := crossLeftV_eqOn X (routeBlocks X) (routeBanks X) s0 Ys hold
  have eTm : NVal.EqOn (𝕋).alphabet.dim tm ⟨[kitColour X s0], Ys.flatten, tm.f⟩ :=
    ⟨hts, hYf.symm, fun _ _ _ _ => rfl⟩
  have eId := idPortsV_eqOn (d := (𝕋).alphabet.dim) Ys
  have E := NVal.EqOn.comp eInc (NVal.EqOn.comp (NVal.EqOn.tensor (NVal.EqOn.refl (NVal.idOn
      [colourAt X (routeTyping X) s0 true])) (NVal.EqOn.tensor (NVal.EqOn.comp eOne eTm (by simp [couponVal, hts]))
        (NVal.EqOn.refl (NVal.idOn [kitColour X s0]))))
      (NVal.EqOn.comp (NVal.EqOn.tensor (NVal.EqOn.refl (NVal.idOn [colourAt X (routeTyping X) s0 true])) eCr)
        (NVal.EqOn.tensor eTwo eId)
        (by simp [NVal.tensor, NVal.idOn, couponVal, eCr.2.1, idPortsV_src]))
      (by simp [NVal.tensor, NVal.idOn, NVal.comp, couponVal, eCr.1, hYf, hts]))
    (by simp [NVal.tensor, NVal.idOn, NVal.comp, couponVal, hts, plusCatalogue_colourLetter])
  intro o i vo vi
  rw [one_mul, RingHom.id_apply]
  simp only [PlusCatalogue.phiV, hside, hki, hko, hkt, optVal]
  -- the indices of the expansion
  have hsrc : (detachedMapR X t ws (bankBlock s0 ω)).src = [(bankBlock s0 ω, false)] := rfl
  rw [hsrc] at vi ⊢
  obtain ⟨i0, rfl⟩ := List.length_eq_one_iff.mp (valid_length vi)
  have bw : (routeBanks X).BankWord [(bankBlock s0 ω, false)] := by
    intro M hM
    rw [List.mem_singleton.mp hM]
    exact ⟨rfl, s0, hb⟩
  have hwlb : (routeBlocks X).wl (bankBlock s0 ω) = [((routeExtraction X).vacLetter ω, true)] := routeWl_bank hω
  have hI : expandI (𝕋).alphabet.dim (routeBlocks X).wl [(bankBlock s0 ω, false)] [i0] = [i0] := by
    simp [expandI, wholeIdx, hwlb, SymPlGH.Decision.Even.Cert.dimsOf, unflat_single]
  rw [hI]
  set O := expandI (𝕋).alphabet.dim (routeBlocks X).wl (detachedMapR X t ws (bankBlock s0 ω)).tgt o with hO
  have vO : Valid (𝕋).alphabet.dim Ys.flatten O := by
    have := valid_expandI (dimE := (𝕋).alphabet.dim) (wl := (routeBlocks X).wl) vo
    rw [ht] at this
    rw [hO, ht, hYs, portWords_flatten _ ws (plusCatalogue_wl_whole X), flatW_expand]
    exact this
  have vI : Valid (𝕋).alphabet.dim (flatLetter (routeBlocks X).wl (bankBlock s0 ω, false)) [i0] := by
    have := valid_expandI (dimE := (𝕋).alphabet.dim) (wl := (routeBlocks X).wl) vi
    rw [hI] at this
    simpa [expandW, wholeWord, flatLetter] using this
  refine Eq.trans ?_ (E.2.2 O [i0] (by simpa [NVal.comp, NVal.tensor, couponVal, idPortsV_tgt] using vO) vI).symm
  refine Eq.trans ?_ (phiShape_f (𝕋).alphabet.dim _ _ _ _ _ _ _ _ _ (by rw [hdA', hdA]) (fun c vc => rfl)
    (fun x y _ _ => by simp) vO).symm
  -- the inclusion is the chart
  have hvac : (routeBanks X).vacOf (bankBlock s0 ω) = ω := hd2
  have hinc : ∀ a b : ℕ, (𝕋).alphabet.coupon ((𝕋).islandLabel (IslandShape.cl ((𝕋).L.strand s0) 0
      ((routeIslands X s0).chart ((routeBanks X).vacOf (bankBlock s0 ω))))) ((routeBlocks X).wl (bankBlock s0 ω))
      [colourAt X (routeTyping X) s0 true, colourAt X (routeTyping X) s0 false] [a, b] [i0] =
      (𝕋).old.coupon ((routeIslands X s0).chart ω) [] (chartWord (𝕋) (routeExtraction X) s0 ω) [i0, a, b] [] := by
    intro a b
    rw [hvac, hwlb, (𝕋).alphabet_coupon_islandLabel]
    have e := (𝕋).islandCloseEntry s0 ((routeExtraction X).vacLetter ω) _ ((routeIslands X s0).chartMem ω hω) i0 a b
    exact e
  -- the tree is the vector of the tree
  have htree : ∀ u, Valid (𝕋).alphabet.dim Ys.flatten u →
      (sumOver (𝕋).alphabet.dim [kitColour X s0] fun c => tm.f u c) =
        (routeLetters X).K.complexEmbedding ((detachedG X s0 t ws).psi (𝕋) s0 u) := by
    intro u vu
    have vu' : Valid (𝕋).alphabet.dim tm.tgt u := hYf ▸ vu
    simp only [sumOver, GTree.psi, map_sum]
    rw [Fin.sum_univ_eq_sum_range (fun c => tm.f u [c]),
      Fin.sum_univ_eq_sum_range (fun c => (routeLetters X).K.complexEmbedding ((detachedG X s0 t ws).state (𝕋) s0 u c)),
      hdA]
    exact Finset.sum_congr rfl fun c hc => htf u c vu' (Finset.mem_range.mp hc)
  -- the string of the tree and its index list
  have hgw : Ys.flatten = (detachedG X s0 t ws).word := hYf.trans htt
  have hgold : ∀ a ∈ (detachedG X s0 t ws).word, a.1 ∈ (𝕋).oldLetters := hgw ▸ hold
  have lO : O.length = (detachedG X s0 t ws).word.length := by rw [← hgw]; exact valid_length vO
  -- the right-hand side as a sum over the colours of the two legs
  have hsingle : ∀ (a : Letter) (f : List ℕ → ℂ), sumOver (𝕋).alphabet.dim [a] f =
      ∑ i ∈ Finset.range ((𝕋).alphabet.dim a.1), f [i] := by
    intro a f
    simp only [sumOver]
    exact Fin.sum_univ_eq_sum_range (fun i => f [i]) _
  rw [hsingle, hdA']
  simp only [hsingle, hdA]
  -- the left-hand side: the candidate of the island
  have hO' : O = wireIdx (routeBlocks X) ((t.toCTree ws nm0).word (Ks (routeBlocks X) s0)) o.reverse := by
    have lo : o.reverse.length = ((t.toCTree ws nm0).word (Ks (routeBlocks X) s0)).length := by
      have := valid_length vo
      rw [List.length_reverse, this]
      show (WordNode.dualWord ((t.toCTree ws nm0).word (Ks (routeBlocks X) (sideOf (bankBlock s0 ω / 4))))).length = _
      rw [hd3, SymPlGH.Record.Direct.length_dualWord]
    rw [hO, wireIdx, ← expandI_old X]
    show expandI (𝕋).alphabet.dim (routeBlocks X).wl (WordNode.dualWord ((t.toCTree ws nm0).word
      (Ks (routeBlocks X) (sideOf (bankBlock s0 ω / 4))))) o = _
    rw [hd3, ← Section14RecordKit.expandI_dualWord _ _ lo, List.reverse_reverse]
  show (routeLetters X).K.complexEmbedding (islandCandidate (𝕋) (routeExtraction X) (sideOf (bankBlock s0 ω / 4))
    (routeIslands X (sideOf (bankBlock s0 ω / 4))).chart 1 (bankBlock s0 ω / 4 / 2)
    (detachedG X (sideOf (bankBlock s0 ω / 4)) t ws).word
    ((detachedG X (sideOf (bankBlock s0 ω / 4)) t ws).psi (𝕋) (sideOf (bankBlock s0 ω / 4))) ([i0].headD 0)
    (wireIdx (routeBlocks X) ((t.toCTree ws nm0).word (Ks (routeBlocks X) (sideOf (bankBlock s0 ω / 4))))
      o.reverse)) = _
  rw [hd3, hd2, ← hO']
  simp only [islandCandidate, one_mul, List.headD_cons, map_sum, map_mul]
  rw [Finset.sum_comm]
  rw [Fin.sum_univ_eq_sum_range (fun z => ∑ x : Fin (𝕋).q, (routeLetters X).K.complexEmbedding
      ((𝕋).old.coupon ((routeIslands X s0).chart ω) [] (chartWord (𝕋) (routeExtraction X) s0 ω) [i0, z, x.val] []) *
      (routeLetters X).K.complexEmbedding (sumOver (𝕋).old.dim (detachedG X s0 t ws).word fun y' =>
        wordBlock (𝕋).q ((𝕋).pass s0) (detachedG X s0 t ws).word x.val z O y' *
          (detachedG X s0 t ws).psi (𝕋) s0 y'))]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Fin.sum_univ_eq_sum_range (fun x => (routeLetters X).K.complexEmbedding
      ((𝕋).old.coupon ((routeIslands X s0).chart ω) [] (chartWord (𝕋) (routeExtraction X) s0 ω) [i0, z, x] []) *
      (routeLetters X).K.complexEmbedding (sumOver (𝕋).old.dim (detachedG X s0 t ws).word fun y' =>
        wordBlock (𝕋).q ((𝕋).pass s0) (detachedG X s0 t ws).word x z O y' *
          (detachedG X s0 t ws).psi (𝕋) s0 y'))]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [show [z] ++ [x] = [z, x] from rfl, hinc z x]
  congr 1
  rw [map_sumOver, sumOver_dim_congr _ (𝕋).alphabet.dim _ (fun a ha => ((𝕋).dim_old (hgold a ha)).symm), ← hgw]
  refine sumOver_congr _ _ fun u vu => ?_
  have h2 : ∑ c ∈ Finset.range (𝕋).q, tm.f u [c] =
      (routeLetters X).K.complexEmbedding ((detachedG X s0 t ws).psi (𝕋) s0 u) := by
    rw [← hdA, ← hsingle]; exact htree u vu
  rw [h2, map_mul]
  congr 1
  unfold crossG
  have lu : u.length = Ys.flatten.length := valid_length vu
  have hgd : (u ++ [x]).getD Ys.flatten.length 0 = x := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), lu, Nat.sub_self]; rfl
  have htk : (u ++ [x]).take Ys.flatten.length = u := by rw [← lu, List.take_left]
  simp only [List.singleton_append, List.headD_cons, List.tail_cons]
  rw [hgd, htk, hgw]



end SymPlGH.Paper.Section14Record

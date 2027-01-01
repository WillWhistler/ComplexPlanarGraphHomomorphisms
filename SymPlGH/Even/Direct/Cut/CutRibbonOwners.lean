module

public import SymPlGH.Even.Direct.Cut.CutRibbonJoins
public import SymPlGH.Even.Direct.Elim.ElimOwnerLifts

/-!
# The target ends of the owners at the lifts of their port positions

Lemma 14.23 (an owner recipe has empty source and target equal to the concatenation of its ordered
port words), at the typed datum (Lemma 14.24: a letter of a cup is read forward at its first end and
dualized at its second; Lemma 13.25).

The output of the expression of an owner recipe reads, at every target end, the letter of its word there, dualized at
the second end of a letter of a cup (`getElem?_outLettersC_tgtEnds`). The place of a position of a port in the word of
a row is read at the permutation of the letters of the port before it times the lift of the port
(`placeLift_rowWord_port`). So the lift of the forward end of the letter at a target end of an owner, read at the right
lift of its vertex, gives the letter of the end the sort that the lift of its port position gives the letter of the
port word there (`ownerEnd_atPort`): at a forward end the two lifts are one and the letters are one, at a dual end the
lift of the forward end is the port lift moved back by the letter, and the dual law of the sorts applies.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section TargetLetters

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {NT : NodeTables R₀.signature} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)}

/-- **The second end of a dual letter is forward**: at a letter of a cup or a cap the two ends read their letter one
forward and one dualized. -/
theorem endDual_flip : ∀ (r : Recipe) (e : (ℕ × ℕ) × Bool), endDual r e = true → endDual r (e.1, !e.2) = false
  | .coupon _ _ _, _, h => by simp [endDual] at h
  | .identity _, _, h => by simp [endDual] at h
  | .cup _, e, h => by simp [endDual] at h ⊢; exact h
  | .cap _, e, h => by simp [endDual] at h ⊢; exact h
  | .comp f g, e, h => by
      by_cases hf : e.1.1 ∈ f.addresses
      · simp only [endDual, hf, ↓reduceIte] at h ⊢; exact endDual_flip f e h
      · simp only [endDual, hf, ↓reduceIte] at h ⊢; exact endDual_flip g e h
  | .tensor f g, e, h => by
      by_cases hf : e.1.1 ∈ f.addresses
      · simp only [endDual, hf, ↓reduceIte] at h ⊢; exact endDual_flip f e h
      · simp only [endDual, hf, ↓reduceIte] at h ⊢; exact endDual_flip g e h

/-- **The output of the expression of a recipe reads the letters of its target ends** (Lemma 14.24): at every target
end the letter of its word there, dualized at the second end of a letter of a cup. -/
theorem getElem?_outLettersC_tgtEnds (ws0 : WordProgram) : ∀ r : Recipe, r.addresses.Nodup →
    (∀ a ∈ r.addresses, (ws.word (ra a)).length = (ws0.word a).length) → RecipeWordsC X ws NT ra cutsAt r →
    ∀ k < (Expr.tgtPos ws0 r).length,
      (outLettersC X ws (recipeC NT ws ra cutsAt r))[k]? =
        some (X.letterOf (if endDual r ((Expr.tgtEnds ws0 r).getD k ((0, 0), false)) then
          dualLetter ((ws.word (ra ((Expr.tgtEnds ws0 r).getD k ((0, 0), false)).1.1)).getD
            ((Expr.tgtEnds ws0 r).getD k ((0, 0), false)).1.2 (0, false))
          else (ws.word (ra ((Expr.tgtEnds ws0 r).getD k ((0, 0), false)).1.1)).getD
            ((Expr.tgtEnds ws0 r).getD k ((0, 0), false)).1.2 (0, false)))
  | .coupon l s t, _, hlen, h, k, hk => by
      have hk' : k < (ws0.word t).length := by simpa [Expr.tgtPos, Expr.length_posWord] using hk
      have hk2 : k < (ws.word (ra t)).length := by rw [hlen t (by simp [Expr.addresses])]; exact hk'
      rw [tgtEnds_coupon_getD ws0 l s t k hk']
      simp only [recipeC, translateRecipeCut]
      rw [h.2]
      simp [endDual, List.getElem?_map, List.getElem?_eq_getElem hk2]
  | .identity w, _, hlen, _, k, hk => by
      have hk' : k < (ws0.word w).length := by simpa [Expr.tgtPos, Expr.length_posWord] using hk
      have hk2 : k < (ws.word (ra w)).length := by rw [hlen w (by simp [Expr.addresses])]; exact hk'
      have he : (Expr.tgtEnds ws0 (.identity w)).getD k ((0, 0), false) = ((w, k), true) := by
        simp [Expr.tgtEnds, Expr.tgtPos, Expr.posWord, List.getD_eq_getElem?_getD, hk']
      rw [he]
      simp [recipeC, translateRecipeCut, outLettersC, portWordAt, endDual, List.getElem?_map,
        List.getElem?_eq_getElem hk2]
  | .cup w, _, hlen, _, k, hk => by
      have hn := hlen w (by simp [Expr.addresses])
      have hk' : k < 2 * (ws0.word w).length := by
        simp only [Expr.tgtPos, List.length_append, List.length_map, List.length_reverse,
          Expr.length_posWord] at hk
        omega
      rw [tgtEnds_cup_getD ws0 hk']
      have hout : outLettersC X ws (recipeC NT ws ra cutsAt (.cup w)) =
          (ws.word (ra w) ++ WordNode.dualWord (ws.word (ra w))).map X.letterOf := by
        simp [recipeC, translateRecipeCut, outLettersC, portWordAt]
      rw [hout]
      by_cases h1 : k < (ws0.word w).length
      · have h2 : k < (ws.word (ra w)).length := by rw [hn]; exact h1
        simp only [h1, ↓reduceIte, endDual, Bool.not_true, Bool.false_eq_true]
        rw [List.getElem?_map, List.getElem?_append_left h2, List.getElem?_eq_getElem h2,
          List.getD_eq_getElem _ _ h2]
        rfl
      · have h2 : 2 * (ws0.word w).length - 1 - k < (ws.word (ra w)).length := by rw [hn]; omega
        simp only [h1, ↓reduceIte, endDual, Bool.not_false]
        have hl : (ws.word (ra w)).length ≤ k := by rw [hn]; omega
        have hk3 : k - (ws.word (ra w)).length < (WordNode.dualWord (ws.word (ra w))).length := by
          simp [WordNode.dualWord]; omega
        rw [List.getElem?_map, List.getElem?_append_right hl, List.getElem?_eq_getElem hk3,
          List.getD_eq_getElem _ _ h2]
        simp only [WordNode.dualWord, List.getElem_map, List.getElem_reverse, Option.map_some, Option.some.injEq]
        have e : (ws.word (ra w)).length - 1 - (k - (ws.word (ra w)).length) =
            2 * (ws0.word w).length - 1 - k := by rw [hn]; omega
        simp only [e]
  | .cap _, _, _, _, k, hk => by simp [Expr.tgtPos] at hk
  | .comp f g, hnd, hlen, h, k, hk => by
      have hk' : k < (Expr.tgtEnds ws0 g).length := by simpa [Expr.tgtEnds, Expr.tgtPos] using hk
      have hmem : ((Expr.tgtEnds ws0 g).getD k ((0, 0), false)).1.1 ∈ g.addresses := by
        refine addr_of_tgtEnds (ws0 := ws0) ?_
        rw [List.getD_eq_getElem _ _ hk']
        exact List.getElem_mem hk'
      have hnf : ((Expr.tgtEnds ws0 g).getD k ((0, 0), false)).1.1 ∉ f.addresses := fun hf =>
        List.disjoint_of_nodup_append hnd hf hmem
      have ht : Expr.tgtEnds ws0 (.comp f g) = Expr.tgtEnds ws0 g := rfl
      rw [ht]
      simp only [endDual, hnf, ↓reduceIte]
      simp only [recipeC, translateRecipeCut, outLettersC]
      exact getElem?_outLettersC_tgtEnds ws0 g (List.nodup_append.mp hnd).2.1
        (fun a ha => hlen a (List.mem_append_right _ ha)) h.2 k hk
  | .tensor f g, hnd, hlen, h, k, hk => by
      have hlf := length_outLettersC_recipeC (X := X) (NT := NT) (cutsAt := cutsAt) ws0 f
        (fun a ha => hlen a (List.mem_append_left _ ha)) h.1
      have ht : Expr.tgtEnds ws0 (.tensor f g) = Expr.tgtEnds ws0 f ++ Expr.tgtEnds ws0 g := by
        simp [Expr.tgtEnds, Expr.tgtPos]
      have hlt : (Expr.tgtEnds ws0 f).length = (Expr.tgtPos ws0 f).length := by simp [Expr.tgtEnds]
      rw [ht]
      simp only [recipeC, translateRecipeCut, outLettersC]
      by_cases h1 : k < (Expr.tgtPos ws0 f).length
      · rw [List.getD_append _ _ _ _ (by rw [hlt]; exact h1), List.getElem?_append_left (by rw [hlf]; exact h1)]
        have hmem : ((Expr.tgtEnds ws0 f).getD k ((0, 0), false)).1.1 ∈ f.addresses := by
          refine addr_of_tgtEnds (ws0 := ws0) ?_
          rw [List.getD_eq_getElem _ _ (by rw [hlt]; exact h1)]
          exact List.getElem_mem _
        simp only [endDual, hmem, ↓reduceIte]
        exact getElem?_outLettersC_tgtEnds ws0 f (List.nodup_append.mp hnd).1
          (fun a ha => hlen a (List.mem_append_left _ ha)) h.1 k h1
      · have hk2 : k - (Expr.tgtPos ws0 f).length < (Expr.tgtPos ws0 g).length := by
          simp only [Expr.tgtPos, List.length_append] at hk
          omega
        rw [List.getD_append_right _ _ _ _ (by rw [hlt]; omega), hlt,
          List.getElem?_append_right (by rw [hlf]; omega), hlf]
        have hk3 : k - (Expr.tgtPos ws0 f).length < (Expr.tgtEnds ws0 g).length := by
          simpa [Expr.tgtEnds] using hk2
        have hmem : ((Expr.tgtEnds ws0 g).getD (k - (Expr.tgtPos ws0 f).length) ((0, 0), false)).1.1 ∈
            g.addresses := by
          refine addr_of_tgtEnds (ws0 := ws0) ?_
          rw [List.getD_eq_getElem _ _ hk3]
          exact List.getElem_mem _
        have hnf : ((Expr.tgtEnds ws0 g).getD (k - (Expr.tgtPos ws0 f).length) ((0, 0), false)).1.1 ∉
            f.addresses := fun hf => List.disjoint_of_nodup_append hnd hf hmem
        simp only [endDual, hnf, ↓reduceIte]
        exact getElem?_outLettersC_tgtEnds ws0 g (List.nodup_append.mp hnd).2.1
          (fun a ha => hlen a (List.mem_append_right _ ha)) h.2 _ hk2

end TargetLetters

section RowPlaces

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram} {addr : ℕ → ℕ}

/-- **The place of a position of a port in the word of its row** (Lemma 13.25): read at the right lift `ρ`, the
permutation of the letters of the port before the position times the left lift of the rest of the row. -/
theorem placeLift_rowWord_port {row : List (ℕ × Bool)} {k i : ℕ} (hk : k < row.length)
    (hi : i ≤ (portWordLetters X ws addr (row.getD k (0, false))).length) (ρ : H) :
    placeLift T.σ (rowWordLetters X ws addr row) ρ ((rowWordLetters X ws addr (row.take k)).length + i) =
      wordPerm T.σ ((portWordLetters X ws addr (row.getD k (0, false))).take i) *
        rowPortLift T X ws addr row ρ k := by
  have hd : row.drop k = row.getD k (0, false) :: row.drop (k + 1) := by
    rw [List.getD_eq_getElem _ _ hk, List.drop_eq_getElem_cons hk]
  rw [show rowWordLetters X ws addr row = rowWordLetters X ws addr (row.take k) ++ rowWordLetters X ws addr (row.drop k)
    by rw [← rowWordLetters_append, List.take_append_drop], placeLift_append_right]
  unfold placeLift rowPortLift
  rw [hd, rowWordLetters_cons, List.take_append_of_le_length hi]

end RowPlaces

namespace CutGraph

section OwnerEnds

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  {X : CompressedExpansion R.signature} {NT : NodeTables R.signature} {T : ReplayTable K} {Dd : ReplayDeco}
  {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool}
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {p : MacroState}
  {RT : RecordDatum L} {H : Type} [Group H] {TL : LiftedLetters RT R.letters H}

/-- The letter at an end of an owner is the letter of the word of its address there. -/
theorem endLetter_own (x : ℕ × ℕ) (b : Bool) :
    (endLetter Dd p (.own x b)).1 = ((Dd.words p).word (Dd.raOf p x.1)).getD x.2 (0, false) := by
  have hws : ∀ a, ((Dd.prog p).word a).map Prod.fst = (Dd.words p).word a := fun a =>
    word_eraseDecorated (Dd.prog p) a
  have h := map_fst_decoWordAt (P := Dd.prog p) (ws := Dd.words p) hws (Dd.raOf p x.1) true
  show ((decoWordAt (Dd.prog p) (Dd.raOf p x.1) true).getD x.2 ((0, false), (0, 0), [])).1 = _
  have key : ∀ (l : List DecoLetter) (j : ℕ) (d : DecoLetter), (l.getD j d).1 = (l.map Prod.fst).getD j d.1 := by
    intro l j d
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases l[j]? <;> rfl
  rw [key, h]
  rfl

/-- **The lift of the forward end of the letter at a target end of an owner reads the letter of the end at the lift of
its port position** (`EndAtPort` at the owners; Lemmas 13.25 and 14.24): the recipe of the owner outputting the word of
its row, its words of the lengths of the words of the state, at the right lift of its vertex. -/
theorem ownerEnd_atPort (hF : PortFacts listOne tsrc p)
    (hmate : ∀ x : Letter, TL.σ (X.letterOf (dualLetter x)) = (TL.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x : Letter, RT.letterSort (TL.lo (TL.σ (X.letterOf x)) (X.letterOf (dualLetter x))) =
      RT.letterSort (TL.lo 1 (X.letterOf x)))
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R.letters) (u : H), RT.letterSort (TL.lo l₁ a) = RT.letterSort (TL.lo l₂ b) →
      RT.letterSort (TL.lo (l₁ * u) a) = RT.letterSort (TL.lo (l₂ * u) b))
    (hlenW : ∀ v < p.1.2.2.length, ∀ k < (vertexAt p v).2.length,
      (portWordAt (Dd.words p) (portAt (Dd.addrOf p) (portOf p v k))).length = portLen p (portOf p v k))
    {v : ℕ} (hv : v < p.1.2.2.length) {r : Recipe} (hr : (vertexAt p v).1 = .inr r)
    (hout : outLettersC X (Dd.words p) (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r) =
      rowWordLetters X (Dd.words p) (Dd.addrOf p) (vertexAt p v).2)
    (hlen : ∀ a ∈ r.addresses, ((Dd.words p).word (Dd.raOf p a)).length = (p.1.1.word a).length)
    (hw : RecipeWordsC X (Dd.words p) NT (Dd.raOf p) (Dd.cutsAt p) r)
    {lam : CEnd → H}
    (hlam : ∀ x b, ownerOf p x.1 = some (v, r) → lam (.own x b) =
      endLift TL X (Dd.words p) NT (Dd.raOf p) (Dd.cutsAt p) r
        (vertexLift X NT T Dd hpos transportLabel coreOf rail p TL v) (x, if endDual r (x, b) then !b else b))
    {k i : ℕ} (hk : k < (vertexAt p v).2.length) (hi : i < portLen p (portOf p v k)) :
    RT.letterSort (TL.lo (lam (exposedEnd p v k i)) (X.letterOf (endLetter Dd p (exposedEnd p v k i)).1)) =
      RT.letterSort (TL.lo (portPlaceLift TL X (Dd.words p) (Dd.addrOf p)
          (vertexPortLift X NT T Dd hpos transportLabel coreOf rail p TL) (portOf p v k) i)
        (X.letterOf ((portWordAt (Dd.words p) (portAt (Dd.addrOf p) (portOf p v k))).getD i (0, false)))) := by
  set row := (vertexAt p v).2 with hrowd
  set ρ := vertexLift X NT T Dd hpos transportLabel coreOf rail p TL v
  set W := portWordAt (Dd.words p) (portAt (Dd.addrOf p) (portOf p v k)) with hWd
  obtain ⟨hlt, hx⟩ := exposedEnd_owner hF hv hr hk hi
  set m := portOffset p v k + i with hm
  set E := (Expr.tgtEnds p.1.1 r)[m] with hE
  rw [hx]
  have hmem : E ∈ Expr.tgtEnds p.1.1 r := List.getElem_mem hlt
  obtain ⟨w, hwa, hxw⟩ := List.mem_flatMap.mp (Expr.mem_positions_of_tgtEnds p.1.1 hmem)
  obtain ⟨hxw1, hxw2⟩ := (Expr.mem_posWord p.1.1).mp hxw
  have haddr : E.1.1 ∈ r.addresses := by rw [hxw1]; exact hwa
  have hown : ownerOf p E.1.1 = some (v, r) := ownerOf_vertex hF.addrs hv hr haddr
  have hnd := addresses_nodup_of_owner hF hv hr
  have hj : E.1.2 < ((Dd.words p).word (Dd.raOf p E.1.1)).length := by
    rw [hlen _ haddr, hxw1]; exact hxw2
  have hmt : m < (Expr.tgtPos p.1.1 r).length := by simpa [Expr.tgtEnds] using hlt
  have hgetD : (Expr.tgtEnds p.1.1 r).getD m ((0, 0), false) = E := List.getD_eq_getElem _ _ hlt
  have hiW : i < W.length := by rw [hWd, hlenW v hv k hk]; exact hi
  have hoff : (rowWordLetters X (Dd.words p) (Dd.addrOf p) (row.take k)).length = portOffset p v k := by
    unfold portOffset
    simp only [rowWordLetters, rowWord, List.length_map, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro q hq
    obtain ⟨k', hk', e⟩ := List.getElem_of_mem (List.mem_of_mem_take hq)
    have h2 := hlenW v hv k' hk'
    have h3 : portOf p v k' = q := by
      rw [← e]
      exact List.getD_eq_getElem _ _ hk'
    rw [h3] at h2
    exact h2
  have hm' : m = (rowWordLetters X (Dd.words p) (Dd.addrOf p) (row.take k)).length + i := by rw [hoff]
  -- the lift of the end at its place in the output of the recipe
  have hplace : endLift TL X (Dd.words p) NT (Dd.raOf p) (Dd.cutsAt p) r ρ E =
      portPlaceLift TL X (Dd.words p) (Dd.addrOf p)
        (vertexPortLift X NT T Dd hpos transportLabel coreOf rail p TL) (portOf p v k) i := by
    have h1 := endLift_tgtEnds (T := TL) (X := X) (ws := Dd.words p) (NT := NT) (ra := Dd.raOf p)
      (cutsAt := Dd.cutsAt p) p.1.1 r hnd hlen hw ρ m hmt
    rw [hgetD] at h1
    rw [h1, hout, hm', placeLift_rowWord_port hk (by
      show i ≤ (W.map X.letterOf).length
      rw [List.length_map]; omega) ρ]
    unfold portPlaceLift vertexPortLift
    rw [portVertex_eq hF.ports hv hk]
    rfl
  -- the letter of the port word at the position
  have hletter : X.letterOf (W.getD i (0, false)) =
      X.letterOf (if endDual r E then dualLetter (((Dd.words p).word (Dd.raOf p E.1.1)).getD E.1.2 (0, false))
        else ((Dd.words p).word (Dd.raOf p E.1.1)).getD E.1.2 (0, false)) := by
    have h1 := getElem?_outLettersC_tgtEnds (X := X) (ws := Dd.words p) (NT := NT) (ra := Dd.raOf p)
      (cutsAt := Dd.cutsAt p) p.1.1 r hnd hlen hw m hmt
    rw [hgetD, hout] at h1
    have hd : row.drop k = portOf p v k :: row.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons hk, portOf, ← hrowd, List.getD_eq_getElem]
    have hsplit : rowWordLetters X (Dd.words p) (Dd.addrOf p) row =
        rowWordLetters X (Dd.words p) (Dd.addrOf p) (row.take k) ++
          (W.map X.letterOf ++ rowWordLetters X (Dd.words p) (Dd.addrOf p) (row.drop (k + 1))) := by
      conv_lhs => rw [← List.take_append_drop k row]
      rw [rowWordLetters_append, hd, rowWordLetters_cons]
    rw [hsplit, hm', List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa using hiW), List.getElem?_map, List.getElem?_eq_getElem hiW] at h1
    rw [List.getD_eq_getElem _ _ hiW]
    exact Option.some.inj h1
  rw [endLetter_own, hletter, hlam _ _ hown]
  cases hd : endDual r E
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact congrArg (fun l => RT.letterSort (TL.lo l _)) hplace
  · simp only [↓reduceIte]
    have hflip := endDual_flip r E hd
    have hdl := endLift_letter_dual (T := TL) (X := X) (ws := Dd.words p) (NT := NT) (ra := Dd.raOf p)
      (cutsAt := Dd.cutsAt p) hmate r ρ E.1 E.2 haddr hj hd hflip
    rw [show ((E.1, E.2) : (ℕ × ℕ) × Bool) = E from rfl, hplace] at hdl
    set y := ((Dd.words p).word (Dd.raOf p E.1.1)).getD E.1.2 (0, false) with hy
    have hy' : ((Dd.words p).word (Dd.raOf p E.1.1))[E.1.2] = y := by rw [hy, List.getD_eq_getElem _ _ hj]
    rw [hy'] at hdl
    have hlam' : endLift TL X (Dd.words p) NT (Dd.raOf p) (Dd.cutsAt p) r ρ (E.1, !E.2) =
        (TL.σ (X.letterOf y))⁻¹ * portPlaceLift TL X (Dd.words p) (Dd.addrOf p)
          (vertexPortLift X NT T Dd hpos transportLabel coreOf rail p TL) (portOf p v k) i := by
      rw [hdl]; group
    rw [hlam']
    have h0 := hsortR _ _ _ _ (portPlaceLift TL X (Dd.words p) (Dd.addrOf p)
      (vertexPortLift X NT T Dd hpos transportLabel coreOf rail p TL) (portOf p v k) i) (hdual (dualLetter y))
    rw [hmate y, one_mul, show dualLetter (dualLetter y) = y by simp [dualLetter]] at h0
    exact h0

end OwnerEnds

end CutGraph

end SymPlGH.Record.Direct

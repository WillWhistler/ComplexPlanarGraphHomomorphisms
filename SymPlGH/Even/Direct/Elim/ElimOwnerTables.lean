module

public import SymPlGH.Even.Direct.Elim.ElimOwnerAnchors
public import SymPlGH.Even.Direct.Elim.ElimFollow
public import SymPlGH.Even.Direct.TD.TDRouteLifts

/-!
# The values of the tables of an owner at the lifts of their readers

Lemmas 14.34 and 14.37, at the typed datum (Lemmas 13.25 and 14.37).

The turn coordinates of a table node are the reader slots of its entry (`nodeSlotLifts_table`), and the table node of
a table coupon of a recipe follows the readers of its read inputs (`getD_slotLiftsC_couponExpr`). A value reading the
letters of an entry that reads one run from the left lift of its output is typed at the lifts of the readers when it is
typed at that lift (`typedSelLH_of_runAt`); the selection of segments of one letter each is typed at a lift exactly
when every segment types its port at the place of its letter times its member (`typedSelH_segSel_iff`). An island leaf
reads every letter of its target word four times, forward at the lift before the letter and dualized at the lift after
it, so its value is typed at the lifts of its readers when every segment of its target types its port at the place of
its letter (`typedSelLH_leafTableVal`). So the values of a transport, an island strip and an island leaf are typed at
the lifts of their turn coordinates when the segments they read type their ports at the places of their letters in the
target (`typedSelLH_transportVal`, `typedSelLH_stripVal`, `typedSelLH_leafVal`), as the outer end of an output letter
typed by its value does (`endTyped_coupon_tgt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The table nodes -/

section Nodes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The table node of a table coupon of a recipe follows the word nodes of the readers of its read inputs**, its
fresh readers after it. -/
theorem getD_slotLiftsC_couponExpr (wp : CExpr R₀.signature → List ℕ) (outP : CExpr R₀.signature → H)
    (NT : NodeTables R₀.signature) {l : ℕ} (hl : NT.listOne l = true) (a b : ℕ) (ρ : H) :
    (slotLiftsC T X ws wp outP ρ (couponExpr NT ws l a b)).getD (inWords NT ws l a b) [] =
      nodeSlotLifts T X ws wp ρ (.table l (a, false) (b, false)) := by
  have htab : (slotLiftsC T X ws wp outP ρ (tableExpr NT ws l a b)).getD 0 [] =
      nodeSlotLifts T X ws wp ρ (.table l (a, false) (b, false)) := by
    unfold tableExpr
    cases freshReadOf NT ws l a b with
    | none => rfl
    | some r =>
        show (slotLiftsC T X ws wp outP ρ (.table l (a, false) (b, false)) ++
          slotLiftsC T X ws wp outP ρ r).getD 0 [] = _
        rfl
  cases hi : inReadOf NT ws l a b with
  | none => rw [couponExpr_of_noIn hl hi, inWords_of_none hi, htab]
  | some ri =>
      rw [couponExpr_of_in hl hi, show inWords NT ws l a b = wordCount ri by simp [inWords, hi]]
      have hlen : (slotLiftsC T X ws wp outP ρ ri).length = wordCount ri := by
        rw [length_slotLiftsC, nWord_eq_wordCount]
      have e := getD_append_length_add (slotLiftsC T X ws wp outP ρ ri)
        (slotLiftsC T X ws wp outP ρ (tableExpr NT ws l a b)) [] 0
      rw [Nat.add_zero, hlen] at e
      show (slotLiftsC T X ws wp outP ρ ri ++ slotLiftsC T X ws wp outP ρ (tableExpr NT ws l a b)).getD
        (wordCount ri) [] = _
      rw [e, htab]

/-- **The turn coordinates of a table node are the reader slots of its entry**, so their lifts are the lifts of the
readers of the entry. -/
theorem nodeSlotLifts_table
    (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]) {l : ℕ}
    {s t : ℕ × Bool} {e : OExpr R₀.signature ((portWordAt ws s).map X.letterOf) ((portWordAt ws t).map X.letterOf)}
    (he : X.table l (portWordAt ws s) (portWordAt ws t) = some e) (ρ : H) :
    nodeSlotLifts T X ws (turnCoords X letterCup ws) ρ (.table l s t) = T.readLifts ρ e := by
  have hE : CExpr.expandVars X ws (.table l s t) = some (⟨_, _, e⟩, []) := by
    simp only [CExpr.expandVars, he, Option.map_some]
  exact nodeSlotLifts_eq_readLifts hE (by simp only [turnCoords, he])

end Nodes

/-! ## Values at the lifts of the readers -/

section Values

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H) (P : DecoProgram)

/-- **A value reading the letters of an entry that reads one run from the left lift of its output is typed at the lifts
of the readers** when it is typed at the left lift of the output. -/
theorem typedSelLH_of_runAt {u v : List (Fin R₀.letters)} {e : OExpr R₀.signature u v} (hrun : ReadsInRunAt T e)
    (V : DecoSel R₀ H) (hlet : decoSelLetters lo P V = Expr.readLetters e) (ρ : H)
    (h : TypedSelH T lo st tw P V (leftLift T.σ v ρ)) : TypedSelLH T lo st tw P V (T.readLifts ρ e) := by
  rw [hrun ρ]
  refine typedSelLH_of_typedSelH T lo st tw P V _ _ (fun k hk => ?_) h
  rw [hlet] at hk ⊢
  exact getD_runLifts_map T.σ _ _ k hk

/-- **The selection of segments of one letter each is typed at a lift exactly when every segment types its port at
the place of its letter times its member.** -/
theorem typedSelH_segSel_iff (l : List (ℕ × Bool × Bool × ℕ)) (ms : List H) (hms : ms.length = l.length)
    (hone : ∀ s ∈ l, P.len s.1 = 1) (l₀ : H) :
    TypedSelH T lo st tw P (segSel l ms) l₀ ↔ ∀ i < l.length, TypesPort T lo st tw P ((segPairs l).getD i (0, false))
      (wordPerm T.σ ((segsLetters lo P (segPairs l)).take i) * l₀ * ms.getD i 1) := by
  rw [segSel_eq_pairs, typedSelH_segs T lo st tw P _ _ _ (by simp [segPairs, hms])]
  simp only [SegTyped, segsLetters_take_one lo P l hone]
  constructor
  · intro h i hi
    exact h i (by simpa [segPairs] using hi)
  · intro h i hi
    exact h i (by simpa [segPairs] using hi)

variable (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)

include hmate in
/-- **The value of a leaf is typed at the lifts of its readers** (Lemma 14.37): the readers of a leaf on the word `Z`
from a lift, the segments of its target spelling `Z` one letter each, when every segment types its port at the place
of its letter in `Z` times its member. -/
theorem typedSelLH_leafTableVal : ∀ (l : List (ℕ × Bool × Bool × ℕ)) (Z : Word) (ms : List H) (m : H),
    ms.length = l.length → (∀ s ∈ l, P.len s.1 = 1) → segsLetters lo P (segPairs l) = Z.map lo →
    (∀ i < l.length, TypesPort T lo st tw P ((segPairs l).getD i (0, false))
      (wordPerm T.σ ((Z.map lo).take i) * m * ms.getD i 1)) →
    TypedSelLH T lo st tw P (leafTableVal l ms) (leafLiftsL m (Z.map fun y => T.σ (lo y)))
  | [], _, [], _, _, _, _, _ => trivial
  | [], _, _ :: _, _, h, _, _, _ => by simp at h
  | _ :: _, _, [], _, h, _, _, _ => by simp at h
  | s :: l, [], g :: ms, m, _, hone, hspell, _ => by
      have h1 : (segLetters lo P (s.1, s.2.1)).length = 1 := by
        simp only [segLetters, List.length_map, length_decoWordAt]
        exact hone s List.mem_cons_self
      have := congrArg List.length hspell
      simp only [segPairs, List.map_cons, segsLetters_cons, List.length_append, h1, List.map_nil,
        List.length_nil] at this
      omega
  | s :: l, y :: Z, g :: ms, m, hms, hone, hspell, h => by
      have h1 : (segLetters lo P (s.1, s.2.1)).length = 1 := by
        simp only [segLetters, List.length_map, length_decoWordAt]
        exact hone s List.mem_cons_self
      have hsp : segLetters lo P (s.1, s.2.1) ++ segsLetters lo P (segPairs l) = lo y :: Z.map lo := by
        simpa [segPairs, segsLetters_cons] using hspell
      have hy : segLetters lo P (s.1, s.2.1) = [lo y] := by
        have := congrArg (List.take 1) hsp
        rwa [List.take_left' h1] at this
      have hrest : segsLetters lo P (segPairs l) = Z.map lo := by
        have := congrArg (List.drop 1) hsp
        rwa [List.drop_left' h1] at this
      have h0 := h 0 (by simp)
      simp only [segPairs, List.map_cons, List.getD_cons_zero, List.take_zero, wordPerm_nil, one_mul,
        List.getD_cons_zero] at h0
      have hflip : TypesPort T lo st tw P (s.1, !s.2.1) (T.σ (lo y) * m * g) := by
        have e : T.σ (lo y) * m * g = wordPerm T.σ (segLetters lo P (s.1, s.2.1)) * (m * g) := by
          rw [hy, wordPerm_cons, wordPerm_nil, one_mul, mul_assoc]
        rw [e]
        exact (typesPort_flip T lo st tw P hmate (s.1, s.2.1) (m * g)).mpr h0
      have ih := typedSelLH_leafTableVal l Z ms (T.σ (lo y) * m) (by simpa using hms)
        (fun s' hs' => hone s' (List.mem_cons_of_mem _ hs')) hrest (fun i hi => by
          have := h (i + 1) (by simpa using hi)
          simp only [segPairs, List.map_cons, List.getD_cons_succ, List.take_succ_cons, wordPerm_cons,
            List.map_cons] at this
          rw [mul_assoc (wordPerm T.σ _)] at this
          simpa [segPairs, mul_assoc] using this)
      have hlen : ∀ (j : ℕ) (b : Bool) (g' : H),
          (decoSelLetters lo P (DecoSel.ref (R := R₀) j g' b)).length = P.len j := by
        intro j b g'
        simp only [decoSelLetters, List.length_map, length_decoWordAt]
      have hsl : P.len s.1 = 1 := hone s List.mem_cons_self
      simp only [leafTableVal, leafSegs, leafMems, List.flatMap_cons, dualSegs, List.map_cons, List.map_nil,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, segSel,
        List.zipWith_cons_cons, catSels, List.map_cons, leafLiftsL] at ih ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [TypedSelLH] using h0
      · simp only [TypedSelLH, hlen, hsl, List.drop_one, List.tail_cons, List.headD_cons]
        exact hflip
      · simp only [TypedSelLH, hlen, hsl, List.drop_one, List.tail_cons, List.headD_cons]
        exact hflip
      · simp only [TypedSelLH, hlen, hsl, List.drop_one, List.tail_cons, List.headD_cons]
        exact h0
      · simp only [hlen, hsl, List.drop_one, List.tail_cons]
        exact ih

/-- The leaf members commute with mapping. -/
theorem leafMems_map {G G' : Type} (f : G → G') (ms : List G) : (leafMems ms).map f = leafMems (ms.map f) := by
  simp [leafMems, List.map_flatMap, List.flatMap_map]

end Values

/-! ## The kinds of tables -/

section Kinds

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (outP : CExpr R₀.signature → H)

/-- **The outer end of an output letter of a coupon is typed** when the segment of the letter types its port at the
place of the letter in the target of the coupon times the value. -/
theorem endTyped_coupon_tgt (l s t : ℕ) (ρ u : H) (i : ℕ) :
    EndTyped T X ws NT ra cutsAt st tw P segs (.coupon l s t) ρ u ((t, i), true) ↔
      TypesPort T X.letterOf st tw P (((segs (ra t)).getD i (0, false, false, 0)).1,
        ((segs (ra t)).getD i (0, false, false, 0)).2.1)
        (placeLift T.σ ((ws.word (ra t)).map X.letterOf) ρ i * u) := by
  have hW : outLettersC X ws (.identity (ra t, false) : CExpr R₀.signature) = (ws.word (ra t)).map X.letterOf := by
    simp [outLettersC, portWordAt]
  unfold EndTyped endPort
  simp only [endDual, Bool.false_eq_true, ↓reduceIte, endLift, hW]

variable {T X ws NT ra cutsAt st tw P segs}

/-- **The value of a transport is typed at the lifts of its turn coordinates** (Lemma 14.37): its entry reads one run
from the left lift of its output, its value the segment of the new current under its member, typed at that lift. -/
theorem typedSelLH_transportVal {l s t : ℕ} (hl : NT.listOne l = true)
    {e : OExpr R₀.signature ((portWordAt ws (ra s, false)).map X.letterOf)
      ((portWordAt ws (ra t, false)).map X.letterOf)}
    (he : X.table l (portWordAt ws (ra s, false)) (portWordAt ws (ra t, false)) = some e) (hrun : ReadsInRunAt T e)
    (σ₀ : ℕ × Bool × Bool × ℕ) (m : H)
    (hlet : decoSelLetters X.letterOf P (segSel (R := R₀) [σ₀] [m]) = Expr.readLetters e) (ρ : H)
    (h : TypesPort T X.letterOf st tw P (σ₀.1, σ₀.2.1) (leftLift T.σ ((ws.word (ra t)).map X.letterOf) ρ * m)) :
    TypedSelLH T X.letterOf st tw P (segSel [σ₀] [m])
      ((slotLiftsC T X ws (turnCoords X letterCup ws) outP ρ (couponExpr NT ws l (ra s) (ra t))).getD
        (inWords NT ws l (ra s) (ra t)) []) := by
  rw [getD_slotLiftsC_couponExpr T X ws _ outP NT hl, nodeSlotLifts_table T X ws letterCup he]
  refine typedSelLH_of_runAt T X.letterOf st tw P hrun _ hlet ρ ?_
  rw [show portWordAt ws (ra t, false) = ws.word (ra t) from rfl]
  show TypesPort T X.letterOf st tw P (σ₀.1, σ₀.2.1) (leftLift T.σ ((ws.word (ra t)).map X.letterOf) ρ * m) ∧ True
  exact ⟨h, trivial⟩

/-- **The value of an island strip is typed at the lifts of its turn coordinates** (Lemma 14.37): its entry
reads one run from the left lift of its output, the far word and its dual; the target segments are those of the far
word, of the source and of the dual of the far word, one letter each, spelling the target, the source of permutation
one; each segment of the far word and of its dual types its port at the place of its letter in the target times its
member. -/
theorem typedSelLH_stripVal {l s t : ℕ} (hl : NT.listOne l = true)
    {e : OExpr R₀.signature ((portWordAt ws (ra s, false)).map X.letterOf)
      ((portWordAt ws (ra t, false)).map X.letterOf)}
    (he : X.table l (portWordAt ws (ra s, false)) (portWordAt ws (ra t, false)) = some e) (hrun : ReadsInRunAt T e)
    (σs A : List (ℕ × Bool × Bool × ℕ)) (ms₁ ms₂ : List H) (hms₁ : ms₁.length = σs.length)
    (hms₂ : ms₂.length = σs.length) (hone : ∀ x ∈ σs ++ (A ++ dualSegs σs), P.len x.1 = 1)
    (hspell : segsLetters X.letterOf P (segPairs (σs ++ (A ++ dualSegs σs))) = (ws.word (ra t)).map X.letterOf)
    (hA : wordPerm T.σ (segsLetters X.letterOf P (segPairs A)) = 1)
    (hlet : decoSelLetters X.letterOf P (.cat (segSel (R := R₀) σs ms₁) (segSel (dualSegs σs) ms₂)) =
      Expr.readLetters e) (ρ : H)
    (h₁ : ∀ i < σs.length, TypesPort T X.letterOf st tw P ((segPairs σs).getD i (0, false))
      (placeLift T.σ ((ws.word (ra t)).map X.letterOf) ρ i * ms₁.getD i 1))
    (h₂ : ∀ i < σs.length, TypesPort T X.letterOf st tw P ((segPairs (dualSegs σs)).getD i (0, false))
      (placeLift T.σ ((ws.word (ra t)).map X.letterOf) ρ (σs.length + A.length + i) * ms₂.getD i 1)) :
    TypedSelLH T X.letterOf st tw P (.cat (segSel σs ms₁) (segSel (dualSegs σs) ms₂))
      ((slotLiftsC T X ws (turnCoords X letterCup ws) outP ρ (couponExpr NT ws l (ra s) (ra t))).getD
        (inWords NT ws l (ra s) (ra t)) []) := by
  rw [getD_slotLiftsC_couponExpr T X ws _ outP NT hl, nodeSlotLifts_table T X ws letterCup he]
  refine typedSelLH_of_runAt T X.letterOf st tw P hrun _ hlet ρ ?_
  rw [show portWordAt ws (ra t, false) = ws.word (ra t) from rfl]
  set W := (ws.word (ra t)).map X.letterOf with hWdef
  have hone₁ : ∀ x ∈ σs, P.len x.1 = 1 := fun x hx => hone x (List.mem_append_left _ hx)
  have honeA : ∀ x ∈ A, P.len x.1 = 1 := fun x hx => hone x (List.mem_append_right _ (List.mem_append_left _ hx))
  have hone₂ : ∀ x ∈ dualSegs σs, P.len x.1 = 1 :=
    fun x hx => hone x (List.mem_append_right _ (List.mem_append_right _ hx))
  have hlen : ∀ (l' : List (ℕ × Bool × Bool × ℕ)), (∀ x ∈ l', P.len x.1 = 1) →
      (segsLetters X.letterOf P (segPairs l')).length = l'.length := by
    intro l' h'
    induction l' with
    | nil => rfl
    | cons x l' ih =>
        have e : segPairs (x :: l') = (x.1, x.2.1) :: segPairs l' := rfl
        rw [e, segsLetters_cons, List.length_append, ih (fun y hy => h' y (List.mem_cons_of_mem _ hy)),
          List.length_cons]
        simp only [segLetters, List.length_map, length_decoWordAt]
        rw [h' x List.mem_cons_self]
        omega
  have hsp : segsLetters X.letterOf P (segPairs σs) ++ (segsLetters X.letterOf P (segPairs A) ++
      segsLetters X.letterOf P (segPairs (dualSegs σs))) = W := by
    rw [← hspell]
    simp [segPairs, segsLetters_append]
  set Lσ := segsLetters X.letterOf P (segPairs σs) with hLσ
  set LA := segsLetters X.letterOf P (segPairs A) with hLA
  set Ld := segsLetters X.letterOf P (segPairs (dualSegs σs)) with hLd
  have hl₁ : Lσ.length = σs.length := hlen σs hone₁
  have hlA : LA.length = A.length := hlen A honeA
  show TypedSelH T X.letterOf st tw P (segSel σs ms₁) (leftLift T.σ W ρ) ∧
    TypedSelH T X.letterOf st tw P (segSel (dualSegs σs) ms₂)
      (wordPerm T.σ (decoSelLetters X.letterOf P (segSel (R := R₀) σs ms₁)) * leftLift T.σ W ρ)
  refine ⟨(typedSelH_segSel_iff T X.letterOf st tw P σs ms₁ hms₁ hone₁ _).mpr fun i hi => ?_,
    (typedSelH_segSel_iff T X.letterOf st tw P (dualSegs σs) ms₂ (by simp [dualSegs, hms₂]) hone₂ _).mpr
      fun i hi => ?_⟩
  · have e₁ : wordPerm T.σ (Lσ.take i) * leftLift T.σ W ρ = placeLift T.σ W ρ i := by
      unfold placeLift
      rw [← hsp, List.take_append_of_le_length (by omega)]
    rw [e₁]
    exact h₁ i hi
  · have hi' : i < σs.length := by simpa [dualSegs] using hi
    have e₂ : wordPerm T.σ (Ld.take i) * (wordPerm T.σ (decoSelLetters X.letterOf P (segSel (R := R₀) σs ms₁)) *
        leftLift T.σ W ρ) = placeLift T.σ W ρ (σs.length + A.length + i) := by
      have hL : (segDecoWord P σs).map (fun t => X.letterOf t.1) = Lσ := by
        rw [hLσ, segsLetters_segPairs, List.map_map, Function.comp_def]
      rw [decoSelLetters_segSel X.letterOf P σs ms₁ hms₁.symm, hL]
      unfold placeLift
      rw [← hl₁, ← hlA, Nat.add_assoc, ← hsp, List.take_length_add_append, List.take_length_add_append,
        wordPerm_append, wordPerm_append, hA, mul_one, mul_assoc]
    rw [e₂]
    exact h₂ i hi'

/-- **The value of an island leaf is typed at the lifts of its turn coordinates** (Lemma 14.37): its entry reads the
lifts of a leaf on its target word, whose segments, one letter each, spell it; each segment types its port at the place
of its letter in the target times its member. -/
theorem typedSelLH_leafVal (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) {l s t : ℕ}
    (hl : NT.listOne l = true)
    {e : OExpr R₀.signature ((portWordAt ws (ra s, false)).map X.letterOf)
      ((portWordAt ws (ra t, false)).map X.letterOf)}
    (he : X.table l (portWordAt ws (ra s, false)) (portWordAt ws (ra t, false)) = some e)
    (hleaf : ∀ ρ : H, T.readLifts ρ e = leafLiftsL (leftLift T.σ ((ws.word (ra t)).map X.letterOf) ρ)
      ((ws.word (ra t)).map fun y => T.σ (X.letterOf y)))
    (B : List (ℕ × Bool × Bool × ℕ)) (ms : List H) (hms : ms.length = B.length) (hone : ∀ x ∈ B, P.len x.1 = 1)
    (hspell : segsLetters X.letterOf P (segPairs B) = (ws.word (ra t)).map X.letterOf) (ρ : H)
    (h : ∀ i < B.length, TypesPort T X.letterOf st tw P ((segPairs B).getD i (0, false))
      (placeLift T.σ ((ws.word (ra t)).map X.letterOf) ρ i * ms.getD i 1)) :
    TypedSelLH T X.letterOf st tw P (leafTableVal B ms)
      ((slotLiftsC T X ws (turnCoords X letterCup ws) outP ρ (couponExpr NT ws l (ra s) (ra t))).getD
        (inWords NT ws l (ra s) (ra t)) []) := by
  rw [getD_slotLiftsC_couponExpr T X ws _ outP NT hl, nodeSlotLifts_table T X ws letterCup he, hleaf ρ]
  refine typedSelLH_leafTableVal T X.letterOf st tw P hmate B (ws.word (ra t)) ms _ hms hone hspell
    fun i hi => ?_
  have e₁ : wordPerm T.σ (((ws.word (ra t)).map X.letterOf).take i) *
      leftLift T.σ ((ws.word (ra t)).map X.letterOf) ρ = placeLift T.σ ((ws.word (ra t)).map X.letterOf) ρ i := rfl
  rw [e₁]
  exact h i hi

end Kinds

end SymPlGH.Record.Direct

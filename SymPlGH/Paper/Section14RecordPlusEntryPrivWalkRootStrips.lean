module

public import SymPlGH.Even.Direct.TD.TDOracleRuns
public import SymPlGH.Even.Direct.RouteStrip.RouteStripRefAt
public import SymPlGH.Even.Direct.StripTurnsDiag
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkPairs
public import SymPlGH.Even.Direct.Route.RouteOracleExt
public import SymPlGH.Even.Direct.RouteStrip.RouteStripRefWords

/-!
# The typed value of a strip read by reference

The value of a strip names the run of one node `j` of the decorated program and the run of its genuine dual, each
followed by the empty word, the empty word first at an empty node. Typed at the running lifts of its letters from a
lift, it is the strip value (`stripVal`) of one typed copy of the node, read forward and then backward under one member
(`typedSelL_stripRefs`): the copy at the lift, or at `1` when the node has no letter, the second run being read from
the lift after the letters of the node. So the typed value is read by reference at the strip (`StripRefAt`) and is the
strip pair of the typed node (`StripPairW`), the conditions of the oracle at the strips.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)

/-- **The value of a strip at the node `j`** with members `m`: the run of the node and the run of its genuine dual,
each followed by the empty word, the empty word first at an empty node. -/
def stripRefsAt (j m : ℕ) : DecoSel R₀ ℕ :=
  if P.len j = 0 then .cat (.lit []) (.cat (.ref j m true) (.cat (.ref j m false) (.lit [])))
  else .cat (.cat (.ref j m true) (.lit [])) (.cat (.ref j m false) (.lit []))

/-- The copies of a node in the typed decorated program have the length of the node. -/
theorem len_typedDecoProgram_typedAddr (j : ℕ) (l : H) :
    (typedDecoProgram T lo tl P).len (typedAddr j l) = P.len j := by
  have h := congrArg List.length (decoWordAt_typedDecoProgram (T := T) (lo := lo) (tl := tl) P j true l)
  rw [length_typedDecoPortWord_eq] at h
  simpa only [typedDecoPort, if_true, length_decoWordAt] using h

/-- **The value of a strip typed at the running lifts of its letters is the strip value of one typed copy of its
node**, read forward and then backward under one member: the copy at the lift, or at `1`
when the node has no letter. -/
theorem typedSelL_stripRefs (j m : ℕ) (val : ℕ → RT.Perms) (ls : List H) (ρ : H)
    (hls : ls.take (decoSelLetters lo P (stripRefsAt P j m : DecoSel R₀ ℕ)).length =
      runLifts ρ ((decoSelLetters lo P (stripRefsAt P j m : DecoSel R₀ ℕ)).map T.σ)) :
    typedSelL T lo hreaders P ((stripRefsAt P j m : DecoSel R₀ ℕ).map val) ls =
      stripVal ((typedDecoProgram T lo tl P).len (typedAddr j (refLiftZ P j true ρ))) (typedAddr j (refLiftZ P j true ρ))
        (val m) true (typedAddr j (refLiftZ P j true ρ)) (val m) false := by
  rw [typedSelL_eq_typedSelZ T lo hreaders P _ ls ρ (by rw [decoSelLetters_map]; exact hls),
    len_typedDecoProgram_typedAddr]
  unfold stripRefsAt stripVal
  by_cases h0 : P.len j = 0
  · have hw : P.word j = [] := List.eq_nil_of_length_eq_zero h0
    simp only [h0, ↓reduceIte, DecoSel.map, typedSelZ, refLiftZ, length_decoWordAt, typedDecoPort, hw, List.map_nil,
      wordPerm_nil, inv_one, one_mul, ite_self, LiftedLetters.selWord]
  · have h1 : (P.word j).length ≠ 0 := h0
    simp only [h0, ↓reduceIte, DecoSel.map, typedSelZ, refLiftZ, typedDecoPort, decoSelLetters,
      decoWordAt, Bool.false_eq_true, LiftedLetters.selWord]
    have h2 : (List.map DecoLetter.dual (List.reverse (P.word j))).length ≠ 0 := by simpa using h1
    simp only [h1, h2, ↓reduceIte, List.map_nil, List.append_nil, inv_mul_cancel_left]

/-- The untyped letters of a typed word read through a reading of the typed letters by their untyped letters. -/
theorem map_typedWordAt_of {α : Type} (wl : Letter → α) (f : Letter → α) (hwl : ∀ y l, wl (tl y l) = f y) :
    ∀ (w : Word) (l : H), (typedWordAt T lo tl w l).map wl = w.map f
  | [], _ => rfl
  | x :: w, l => by
      rw [typedWordAt_cons, List.map_cons, List.map_cons, hwl, map_typedWordAt_of wl f hwl w]

/-- **The strip word of a typed copy of a node** read through a reading of the typed letters by their untyped letters
is the word of the node, read forward. -/
theorem stripWord_typedAddr (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) {α : Type} (wl : Letter → α)
    (f : Letter → α) (hwl : ∀ y l, wl (tl y l) = f y) (j : ℕ) (l : H) :
    SymPlGH.Evaluation.Odd.Record.stripWord (typedDecoProgram T lo tl P) wl (typedAddr j l) true =
      (P.word j).map fun t => f t.1 := by
  unfold SymPlGH.Evaluation.Odd.Record.stripWord
  have h := decoWordAt_typedDecoProgram (T := T) (lo := lo) (tl := tl) P j true l
  simp only [typedDecoPort, ite_true, typedDecoPortWord] at h
  rw [h]
  have e1 : (typedDecoWord T lo tl P j l).map (fun t => wl t.1) = ((typedDecoWord T lo tl P j l).map Prod.fst).map wl := by
    rw [List.map_map]; rfl
  have e2 : (P.word j).map (fun t => f t.1) = ((P.word j).map Prod.fst).map f := by
    rw [List.map_map]; rfl
  rw [e1, e2, map_fst_typedDecoWord hmate hdual P j l, map_typedWordAt_of T lo tl wl f hwl]

variable {T lo tl hreaders P} in
/-- **The typed value of a strip at running lifts is read by reference** (the condition `StripRefAt` of
the oracle at a strip), when the strip word of the entry is the word of the node read through the untyped letters. -/
theorem stripRefAt_stripRefs (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) {n : ℕ} {S : CouponSignature n}
    (ws : WordProgram) {α : Type} (wl : Letter → α) (f : Letter → α) (hwl : ∀ y l, wl (tl y l) = f y)
    (stripL : ℕ → Bool) (stripOf : ℕ → Word → Word → Option (List α)) (l₀ : ℕ) (s t : ℕ × Bool)
    (j m : ℕ) (val : ℕ → RT.Perms) (ls : List H) (ρ : H)
    (hls : ls.take (decoSelLetters lo P (stripRefsAt P j m : DecoSel R₀ ℕ)).length =
      runLifts ρ ((decoSelLetters lo P (stripRefsAt P j m : DecoSel R₀ ℕ)).map T.σ))
    (hof : stripL l₀ = true → stripOf l₀ (portWordAt ws s) (portWordAt ws t) = some ((P.word j).map fun t => f t.1)) :
    StripRefAt (S := S) ws (typedDecoProgram T lo tl P) wl stripL stripOf (.table l₀ s t)
      (typedSelL T lo hreaders P ((stripRefsAt P j m : DecoSel R₀ ℕ).map val) ls) := by
  intro hl
  refine ⟨typedAddr j (refLiftZ P j true ρ), true, val m, val m, ?_, ?_⟩
  · exact typedSelL_stripRefs T lo tl hreaders P j m val ls ρ hls
  · rw [hof hl, stripWord_typedAddr T lo tl P hmate hdual wl f hwl]

variable {T lo tl hreaders P} in
/-- **The typed value of a strip at running lifts is the strip pair of a typed node** (the condition
`StripPairW` of the oracle at a strip), at a reading with dual starts, when the target of the entry is two node words
longer than its source. -/
theorem stripPairW_stripRefs {n : ℕ} {S : CouponSignature n} (ws : WordProgram) (D : DecoReading RT)
    (hD : DualStarts D) (stripL : ℕ → Bool) (l₀ : ℕ) (s t : ℕ × Bool) (j m : ℕ) (val : ℕ → RT.Perms) (ls : List H)
    (ρ : H)
    (hls : ls.take (decoSelLetters lo P (stripRefsAt P j m : DecoSel R₀ ℕ)).length =
      runLifts ρ ((decoSelLetters lo P (stripRefsAt P j m : DecoSel R₀ ℕ)).map T.σ))
    (hlen : stripL l₀ = true → 2 * P.len j + (portWordAt ws s).length = (portWordAt ws t).length) :
    StripPairW (S := S) ws stripL (.table l₀ s t)
      (DecoSel.den (typedDecoProgram T lo tl P) D
        (typedSelL T lo hreaders P ((stripRefsAt P j m : DecoSel R₀ ℕ).map val) ls)) := by
  intro hl
  refine ⟨typedDecoProgram T lo tl P, D, typedAddr j (refLiftZ P j true ρ), val m, hD, ?_, ?_⟩
  · rw [typedSelL_stripRefs T lo tl hreaders P j m val ls ρ hls]
    unfold stripVal
    split_ifs <;> simp [DecoSel.den]
  · rw [len_typedDecoProgram_typedAddr]
    exact hlen hl


section Route

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e names dimOf)
  {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  {RT : RecordDatum L} {G : Type} [Group G] [Fintype G] (TL : LiftedLetters RT (C.datum f conj).letters G)
  (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = (C.datum f conj).readerCount a) (ws : WordProgram)
  (P : DecoProgram) (turns : List (ℕ × DecoSel (C.datum f conj) ℕ)) (val : ℕ → RT.Perms)
  (isLeaf : ℕ → Bool) (c : CExpr (C.datum f conj).signature) (tl : Letter → G → Letter)

local notation "𝒳" => C.routeExpansion f conj rail table

local notation "𝒸" => letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))

/-- **The oracle of the base of the route is read by reference at the strips and is their strip pair** (the conditions `StripRefAt` and `StripPairW` of the oracle), when the leaves are no strips, the entries of the
table off the leaves read one run and the leaves read their leaf lifts, the turn coordinates carry the readers of the
letters of the values and the table values off the strips refer to one letter, and the value of every strip is the
strip value of a node whose word, read through the untyped letters, is the strip word of the entry and whose target is
two node words longer than its source. -/
theorem stripShapes_routeOracleExt (stripL : ℕ → Bool) (hleaf : ∀ l, isLeaf l = true → stripL l = false)
    (hmate : ∀ y, TL.σ ((𝒳).letterOf (dualLetter y)) = (TL.σ ((𝒳).letterOf y))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ ((𝒳).letterOf x) * l) = dualLetter (tl x l))
    (htab : ∀ l u v e, table l u v = some e →
      (isLeaf l = false → ReadsInRunAt TL e) ∧ (isLeaf l = true → ∃ Z, LeafReads TL (𝒳).letterOf e Z))
    {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ} (hE : CExpr.expandVars 𝒳 ws c = some (E, ps))
    (hlet : WordNodesFit TL 𝒳 ws (fun _ J off => NodeLetterFit 𝒳 ws (turnCoords 𝒳 𝒸 ws) turns P J off) 1 c 0)
    (hone : WordNodesFit TL 𝒳 ws (fun _ J off => ∀ l s t, J = .table l s t → stripL l = false →
      RefsOneLetter P ((turns.lookup off).getD (.lit []))) 1 c 0)
    {α : Type} (wl : Letter → α) (fw : Letter → α) (hwl : ∀ y l, wl (tl y l) = fw y)
    (stripOf : ℕ → Word → Word → Option (List α))
    (hst : WordNodesFit TL 𝒳 ws (fun _ J off => ∀ l s t, J = .table l s t → stripL l = true → ∃ j,
      turns.lookup off = some (stripRefsAt P j off) ∧
      stripOf l (portWordAt ws s) (portWordAt ws t) = some ((P.word j).map fun t => fw t.1) ∧
      2 * P.len j + (portWordAt ws s).length = (portWordAt ws t).length) 1 c 0)
    (D : DecoReading RT) (hD : DualStarts D) :
    ShapesAt (R := C.datum f conj) (fun J off => StripRefAt ws (typedDecoProgram TL (𝒳).letterOf tl P) wl stripL
      stripOf J (routeOracleExt C f conj rail table TL hreaders₀ ws P turns val isLeaf c off)) c 0 ∧
    WordNodesFit TL 𝒳 ws (fun _ J off => StripPairW ws stripL J
      (DecoSel.den (typedDecoProgram TL (𝒳).letterOf tl P) D
        (tdOracleL TL (𝒳).letterOf hreaders₀ P (tableOracle turns val)
          (slotLiftsC TL 𝒳 ws (turnCoords 𝒳 𝒸 ws) (EvenProg.outPC TL 𝒳 ws) 1 c) off))) 1 c 0 := by
  have hcapP : ∀ w, wordPerm TL.σ ((WordNode.dualWord w ++ w).map (𝒳).letterOf) = 1 := fun w => by
    rw [List.map_append, wordPerm_append, wordPerm_dualWord (T := TL) (lo := (𝒳).letterOf) hmate w, mul_inv_cancel]
  have hone' : WordNodesFit TL 𝒳 ws (fun _ J off => leafFlagOf isLeaf J = true →
      RefsOneLetter P ((turns.lookup off).getD (.lit []))) 1 c 0 := by
    refine WordNodesFit.mono (fun _ J off h hJ => ?_) 1 c 0 hone
    cases J
    case table l s t => exact h l s t rfl (hleaf l hJ)
    all_goals simp [leafFlagOf] at hJ
  have hN := wordNodesFit_routeNodeLifts TL 𝒳 ws P turns val isLeaf 𝒸
    (letterCapOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) rail (fun _ => rfl)
    (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a) (fun a => readSlots_letterCapOf _ _ a) hcapP htab c 1 0
    hE hlet hone'
  have hL := wordNodesFit_nodeSlotLifts 𝒳 ws (turnCoords 𝒳 𝒸 ws) (T := TL)
    (slotLiftsC TL 𝒳 ws (turnCoords 𝒳 𝒸 ws) (EvenProg.outPC TL 𝒳 ws) 1 c) (nWord c) c 1 0
    (fun k _ => by rw [Nat.zero_add]) (by omega)
  have W := WordNodesFit.and 1 c 0 (WordNodesFit.and 1 c 0 hN hL) hst
  -- at one word node
  have node : ∀ ρ J off, ((RouteNodeLifts TL 𝒳 ws (turnCoords 𝒳 𝒸 ws) P turns val isLeaf ρ J off ∧
      ((slotLiftsC TL 𝒳 ws (turnCoords 𝒳 𝒸 ws) (EvenProg.outPC TL 𝒳 ws) 1 c).getD off [] =
        nodeSlotLifts TL 𝒳 ws (turnCoords 𝒳 𝒸 ws) ρ J ∧ off < nWord c)) ∧
      (∀ l s t, J = .table l s t → stripL l = true → ∃ j, turns.lookup off = some (stripRefsAt P j off) ∧
        stripOf l (portWordAt ws s) (portWordAt ws t) = some ((P.word j).map fun t => fw t.1) ∧
        2 * P.len j + (portWordAt ws s).length = (portWordAt ws t).length)) →
      StripRefAt ws (typedDecoProgram TL (𝒳).letterOf tl P) wl stripL stripOf J
          (routeOracleExt C f conj rail table TL hreaders₀ ws P turns val isLeaf c off) ∧
        StripPairW ws stripL J (DecoSel.den (typedDecoProgram TL (𝒳).letterOf tl P) D
          (tdOracleL TL (𝒳).letterOf hreaders₀ P (tableOracle turns val)
            (slotLiftsC TL 𝒳 ws (turnCoords 𝒳 𝒸 ws) (EvenProg.outPC TL 𝒳 ws) 1 c) off)) := by
    intro ρ J off ⟨⟨hrl, hls, hoff⟩, hJ⟩
    cases J with
    | table l s t =>
        by_cases hl : stripL l = true
        · obtain ⟨j, hlk, hof, hlen⟩ := hJ l s t rfl hl
          have hlf : leafFlagOf isLeaf (CExpr.table l s t : CExpr (C.datum f conj).signature) = false := by
            show isLeaf l = false
            cases h : isLeaf l
            · rfl
            · exact absurd hl (by rw [hleaf l h]; simp)
          have hrun := hrl.2 hlf
          rw [hlk, Option.getD_some] at hrun
          have hO : routeOracleExt C f conj rail table TL hreaders₀ ws P turns val isLeaf c off =
              typedSelL TL (𝒳).letterOf hreaders₀ P ((stripRefsAt P j off : DecoSel (C.datum f conj) ℕ).map val)
                (nodeSlotLifts TL 𝒳 ws (turnCoords 𝒳 𝒸 ws) ρ (.table l s t)) := by
            rw [routeOracleExt_of_lt C f conj rail table TL hreaders₀ ws P turns val isLeaf c hoff]
            unfold tdOracleL tableOracle
            rw [hlk, Option.getD_some, hls]
          have hO' : tdOracleL TL (𝒳).letterOf hreaders₀ P (tableOracle turns val)
              (slotLiftsC TL 𝒳 ws (turnCoords 𝒳 𝒸 ws) (EvenProg.outPC TL 𝒳 ws) 1 c) off =
              typedSelL TL (𝒳).letterOf hreaders₀ P ((stripRefsAt P j off : DecoSel (C.datum f conj) ℕ).map val)
                (nodeSlotLifts TL 𝒳 ws (turnCoords 𝒳 𝒸 ws) ρ (.table l s t)) := by
            unfold tdOracleL tableOracle
            rw [hlk, Option.getD_some, hls]
          refine ⟨?_, ?_⟩
          · rw [hO]
            exact stripRefAt_stripRefs (fun y => hmate y) hdual ws wl fw hwl stripL stripOf l s t j off val _ _ hrun
              (fun _ => hof)
          · rw [hO']
            exact stripPairW_stripRefs ws D hD stripL l s t j off val _ _ hrun (fun _ => hlen)
        · exact ⟨fun h => absurd h hl, fun h => absurd h hl⟩
    | identity _ => exact ⟨trivial, trivial⟩
    | cup _ => exact ⟨trivial, trivial⟩
    | cap _ => exact ⟨trivial, trivial⟩
    | occ _ => exact ⟨trivial, trivial⟩
    | read _ => exact ⟨trivial, trivial⟩
    | select _ => exact ⟨trivial, trivial⟩
    | comp _ _ => exact ⟨trivial, trivial⟩
    | tensor _ _ => exact ⟨trivial, trivial⟩
  exact ⟨shapesAt_of_wordNodesFit TL 𝒳 ws (fun ρ J off h => (node ρ J off h).1) 1 c 0 W,
    WordNodesFit.mono (fun ρ J off h => (node ρ J off h).2) 1 c 0 W⟩

end Route

end SymPlGH.Record.Direct

module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsPorts
public import SymPlGH.Paper.Section14RecordPlusEntryValuesStart

/-!
# The values of the steps of the chains read off the leaves (Section 14.10, Lemma 14.47; Lemma 14.37)

The value of a step of a chain of occurrences (`Record.stepVal`) and of a step of a chain of one letter
(`Record.stepPairOne`) is read off the leaves of `D⁺` with their regions (`emitT`): at a band of the composite `i` the
product carried by the leaf of the region `i` that holds the letter (`bandValC`, from `pathV`), at a crossing the change
of lift of the letter at the leaf, from the permutations of the prefixes of the words of the leaf (`leafPre`,
`crossValC`). These are `stepValC_eq` and `stepPairC_eq`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner (WordNode)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-! ## The prefixes of the words of a leaf -/

section LeafPre

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- The permutation of the first `j` letters of the input (or the output) of a coupon. -/
def cPre (isOut : Bool) (k j : ℕ) : H :=
  if h : k < R₀.signature.coupons then
    wordPerm T.σ (((if isOut then R₀.signature.output ⟨k, h⟩ else R₀.signature.input ⟨k, h⟩)).take j)
  else 1

/-- The permutation of the letters of a list of letter tokens. -/
def letterToksPerm : List CToken → H
  | [] => 1
  | t :: rest => letterToksPerm rest * (List.ofFn T.σ).getD t.2.1 1

/-- The permutation of the first `j` letters of the concatenation of two port words. -/
def catPre (p q : ℕ × Bool) (j : ℕ) : H :=
  if j ≤ (portWordAt ws p).length then ppre T X ws p.1 p.2 j
  else ppre T X ws q.1 q.2 (j - (portWordAt ws p).length) * ppre T X ws p.1 p.2 (portWordAt ws p).length

/-- **The permutation of the first `j` letters of the input (`isOut = false`) or of the output of a leaf**, from its
tokens. -/
def leafPre (isOut : Bool) (ts : List CToken) (j : ℕ) : H :=
  match ts with
  | (0, k, _, _) :: _ => cPre T isOut k j
  | (1, a, _, _) :: _ => if j = 0 then 1 else (List.ofFn T.σ).getD a 1
  | (2, _, s, t) :: _ => if isOut then ppre T X ws t.1 t.2 j else ppre T X ws s.1 s.2 j
  | (3, _, w, _) :: _ => ppre T X ws w.1 w.2 j
  | (4, _, w, _) :: _ => if isOut then catPre T X ws w (w.1, !w.2) j else 1
  | (5, _, w, _) :: _ => if isOut then 1 else catPre T X ws (w.1, !w.2) w j
  | (6, _, _, _) :: rest => letterToksPerm T (rest.take j)
  | _ => 1

/-- The length of the output of a leaf from its tokens. -/
def outLenOfToks (ts : List CToken) : ℕ :=
  match ts with
  | (0, k, _, _) :: _ => if h : k < R₀.signature.coupons then (R₀.signature.output ⟨k, h⟩).length else 0
  | (1, _, _, _) :: _ => 1
  | (2, _, _, t) :: _ => (portWordAt ws t).length
  | (3, _, w, _) :: _ => (portWordAt ws w).length
  | (4, _, w, _) :: _ => (portWordAt ws w).length + (portWordAt ws w).length
  | (6, _, _, _) :: rest => rest.length
  | _ => 0

theorem letterToksPerm_letters : ∀ (ls : List (Fin R₀.letters)) (j : ℕ),
    letterToksPerm T ((ls.map CExpr.letterTok).take j) = wordPerm T.σ (ls.take j)
  | [], j => by simp [letterToksPerm]
  | a :: ls, 0 => by simp [letterToksPerm]
  | a :: ls, j + 1 => by
      simp only [List.map_cons, List.take_succ_cons, letterToksPerm, wordPerm_cons, letterToksPerm_letters ls j, CExpr.letterTok,
        getD_ofFn_fin]

theorem ppre_eq (q : ℕ × Bool) (j : ℕ) : ppre T X ws q.1 q.2 j = wordPerm T.σ (((portWordAt ws q).map X.letterOf).take j) := rfl

theorem catPre_eq (p q : ℕ × Bool) (j : ℕ) :
    catPre T X ws p q j = wordPerm T.σ (((portWordAt ws p ++ portWordAt ws q).map X.letterOf).take j) := by
  unfold catPre
  rw [List.map_append, take_append_perm, List.length_map, ppre_eq, ppre_eq, ppre_eq]
  split_ifs
  · rfl
  · rw [List.take_of_length_le (l := (portWordAt ws p).map X.letterOf) (by simp)]

/-- **The prefixes of the words of a leaf are read off its tokens.** -/
theorem leafPre_spec (j : ℕ) : ∀ c : CExpr R₀.signature, (∀ f g, c ≠ .comp f g) → (∀ f g, c ≠ .tensor f g) →
    leafPre T X ws false c.tokens j = wordPerm T.σ ((inLettersC X ws c).take j) ∧
      leafPre T X ws true c.tokens j = wordPerm T.σ ((outLettersC X ws c).take j)
  | .occ k, _, _ => by simp [CExpr.tokens, leafPre, cPre, inLettersC, outLettersC, k.isLt]
  | .read a, _, _ => by
      cases j <;> simp [CExpr.tokens, leafPre, inLettersC, outLettersC, getD_ofFn_fin]
  | .select ls, _, _ => by
      simp only [CExpr.tokens, leafPre, inLettersC, outLettersC, letterToksPerm_letters, and_self]
  | .table _ s t, _, _ => by simp [CExpr.tokens, leafPre, inLettersC, outLettersC, ppre_eq]
  | .identity w, _, _ => by simp [CExpr.tokens, leafPre, inLettersC, outLettersC, ppre_eq]
  | .cup w, _, _ => by
      simp only [CExpr.tokens, leafPre, ite_true, Bool.false_eq_true, ite_false, inLettersC, outLettersC,
        catPre_eq, portWordAt_flipU, List.map_nil, List.take_nil, wordPerm_nil, true_and]
  | .cap w, _, _ => by
      simp only [CExpr.tokens, leafPre, ite_true, Bool.false_eq_true, ite_false, inLettersC, outLettersC,
        catPre_eq, portWordAt_flipU, List.map_nil, List.take_nil, wordPerm_nil, and_true]
  | .comp f g, h, _ => absurd rfl (h f g)
  | .tensor f g, _, h => absurd rfl (h f g)

theorem outLenOfToks_leaf : ∀ c : CExpr R₀.signature, (∀ f g, c ≠ .comp f g) → (∀ f g, c ≠ .tensor f g) →
    outLenOfToks (R₀ := R₀) ws c.tokens = (outLettersC X ws c).length
  | .occ k, _, _ => by simp [CExpr.tokens, outLenOfToks, outLettersC, k.isLt]
  | .read _, _, _ => rfl
  | .select ls, _, _ => by simp [CExpr.tokens, outLenOfToks, outLettersC]
  | .table _ _ _, _, _ => by simp [CExpr.tokens, outLenOfToks, outLettersC]
  | .identity _, _, _ => by simp [CExpr.tokens, outLenOfToks, outLettersC]
  | .cup _, _, _ => by simp [CExpr.tokens, outLenOfToks, outLettersC, length_dualWord]
  | .cap _, _, _ => by simp [CExpr.tokens, outLenOfToks, outLettersC]
  | .comp f g, h, _ => absurd rfl (h f g)
  | .tensor f g, _, h => absurd rfl (h f g)

end LeafPre

/-! ## The values of the steps -/

section StepVals

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act R₀.readerCount hreaders τ) (X : CompressedExpansion R₀.signature) (ws : WordProgram) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

local notation "VV" => RT.Perms ⋊[actHom hτ.act hτ.mul] H

/-- **The value of a band**, read off the leaves with their regions: at a composite of the expression (`i < nc`) the
product carried by the leaf of its region holding the letter `k`; past the composites, from the leaves of the whole
expression read on the text tuple after its variables (`lv₀`). -/
def bandValC (lv lv₀ : List (LeafE H VV)) (nc i k : ℕ) : VV :=
  if i < nc then (cumLookup (lv.filterMap (selRegion hτ ws (some i))) k).getD 1
  else (cumLookup (lv₀.filterMap (selRegion hτ ws none)) k).getD 1

theorem pathV_of_ge (y : List (Fin d)) : ∀ (ρ : H) (c : CExpr R₀.signature) (vb k : ℕ), inLen ws c ≤ k →
    pathV hτ code (inPC T X ws) (outPC T X ws) ws y ρ c vb k = 1
  | ρ, .tensor f g, vb, k, h => by
      simp only [inLen] at h
      simp only [pathV, show ¬ k < inLen ws f by omega, ite_false]
      exact pathV_of_ge y ρ g _ _ (by omega)
  | ρ, .comp f g, vb, k, h => by
      simp only [inLen] at h
      simp only [pathV]
      exact pathV_of_ge y ρ f vb k h
  | _, .occ _, _, _, _ | _, .read _, _, _, _ | _, .select _, _, _, _ | _, .table _ _ _, _, _, _
  | _, .identity _, _, _, _ | _, .cup _, _, _, _ | _, .cap _, _, _, _ => rfl

theorem cumLookup_getD (y : List (Fin d)) (ρ : H) (vb : ℕ) (c : CExpr R₀.signature) (k : ℕ) :
    (cumLookup (regionL hτ code (inPC T X ws) (outPC T X ws) ws y ρ vb 1 c) k).getD 1 =
      pathV hτ code (inPC T X ws) (outPC T X ws) ws y ρ c vb k := by
  rw [cumLookup_regionL]
  split_ifs with h
  · simp
  · simp [pathV_of_ge hτ X ws code y ρ c vb k (by omega)]

/-- **The value of a band is read off the leaves.** -/
theorem bandValC_eq (y : List (Fin d)) (c : CExpr R₀.signature) (i k : ℕ) :
    bandValC hτ ws (emitT hτ code (inPC T X ws) (outPC T X ws) y 1 0 0 none 1 0 c)
        (emitT hτ code (inPC T X ws) (outPC T X ws) (y.drop (nVars c)) 1 0 0 none 1 0 c) (nComps c) i k =
      let e := (compInfo (outP := outPC T X ws) 1 c 0 0).getD i (1, c, c, 0, 0)
      srcPair hτ code (inPC T X ws) (outPC T X ws) X ws e.1 (permLift (inPC T X ws e.2.2.1) e.1) e.2.2.1
        (e.2.2.2.1 + nVars e.2.1) y k := by
  unfold bandValC
  simp only []
  split_ifs with hi
  · have hl := length_compInfo (outPC T X ws) (1 : H) c 0 0
    obtain ⟨e, he⟩ : ∃ e, (compInfo (outP := outPC T X ws) 1 c 0 0)[i]? = some e :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hf := filterMap_emitT_compInfo hτ code (inPC T X ws) (outPC T X ws) ws y 1 0 0 none 1 0 c i e he
      (fun r hr => by simp at hr)
    rw [Nat.zero_add] at hf
    rw [hf, cumLookup_getD, List.getD_eq_getElem?_getD, he, Option.getD_some,
      srcPair_eq_pathV hτ code (inProgram := inPC T X ws) (outP := outPC T X ws) (fun s => rfl)]
  · have hl := length_compInfo (outPC T X ws) (1 : H) c 0 0
    rw [List.getD_eq_default _ _ (by omega)]
    have hf := filterMap_emitT_own hτ code (inPC T X ws) (outPC T X ws) ws (y.drop (nVars c)) 1 0 0 none 1 0 c
      (fun r hr => by simp at hr)
    rw [hf, ← regionL_drop hτ code (inPC T X ws) (outPC T X ws) ws y (nVars c), Nat.add_zero, cumLookup_getD]
    dsimp only
    rw [srcPair_eq_pathV hτ code (inProgram := inPC T X ws) (outP := outPC T X ws) (fun s => rfl), Nat.zero_add]

theorem not_binary_of_mem_leafInfo (outP : CExpr R₀.signature → H) : ∀ (ρ : H) (c : CExpr R₀.signature) (o : ℕ),
    ∀ e ∈ leafInfo (outP := outP) ρ c o, (∀ f g, e.2.1 ≠ .comp f g) ∧ (∀ f g, e.2.1 ≠ .tensor f g)
  | ρ, .comp f g, o, e, he => by
      simp only [leafInfo, List.mem_append] at he
      rcases he with h | h
      · exact not_binary_of_mem_leafInfo outP _ f _ e h
      · exact not_binary_of_mem_leafInfo outP _ g _ e h
  | ρ, .tensor f g, o, e, he => by
      simp only [leafInfo, List.mem_append] at he
      rcases he with h | h
      · exact not_binary_of_mem_leafInfo outP _ f _ e h
      · exact not_binary_of_mem_leafInfo outP _ g _ e h
  | _, .occ _, _, e, he | _, .read _, _, e, he | _, .select _, _, e, he | _, .table _ _ _, _, e, he
  | _, .identity _, _, e, he | _, .cup _, _, e, he | _, .cap _, _, e, he => by
      simp only [leafInfo, List.mem_singleton] at he
      subst he
      exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

/-- **The change of lift of a crossing at a leaf**, from its tokens and right lift: the letter `js` of the input at
its lift to the letter `jt` of the output at its lift. -/
def crossValC (ts : List CToken) (ρ : H) (js jt : ℕ) : VV :=
  liftPair hτ (leafPre T X ws false ts js * permLift (leafPre T X ws false ts (lenOfToks (R₀ := R₀) ws ts)) ρ)
    (leafPre T X ws true ts jt * permLift (leafPre T X ws true ts (outLenOfToks (R₀ := R₀) ws ts)) ρ)

theorem crossValC_leaf (ℓ : CExpr R₀.signature) (hc : ∀ f g, ℓ ≠ .comp f g) (ht : ∀ f g, ℓ ≠ .tensor f g)
    (ρ : H) (js jt : ℕ) :
    crossValC hτ X ws ℓ.tokens ρ js jt =
      liftPair hτ (wordPerm T.σ ((inLettersC X ws ℓ).take js) * permLift (inPC T X ws ℓ) ρ)
        (wordPerm T.σ ((outLettersC X ws ℓ).take jt) * permLift (outPC T X ws ℓ) ρ) := by
  unfold crossValC
  rw [(leafPre_spec T X ws js ℓ hc ht).1, (leafPre_spec T X ws jt ℓ hc ht).2,
    (leafPre_spec T X ws _ ℓ hc ht).1, (leafPre_spec T X ws _ ℓ hc ht).2, lenOfToks_leaf ws ℓ hc ht,
    outLenOfToks_leaf X ws ℓ hc ht, ← length_inLettersC X ws ℓ, List.take_length, List.take_length]
  rfl

/-- The leaf of a number among the leaves with their regions: its tokens and right lift. -/
def leafOfNum (lv : List (LeafE H VV)) (o : ℕ) : Option (List CToken × H) :=
  (lv.find? fun le => le.1 == o).map fun le => (le.2.2.2.2, le.2.1)

theorem leafOfNum_emitT (y : List (Fin d)) (c : CExpr R₀.signature) (o : ℕ) :
    leafOfNum hτ (emitT hτ code (inPC T X ws) (outPC T X ws) y 1 0 0 none 1 0 c) o =
      ((leafInfo (outP := outPC T X ws) 1 c 0).find? fun e => e.1 == o).map fun e => (e.2.1.tokens, e.2.2) := by
  have hm := map_emitT hτ code (inPC T X ws) (outPC T X ws) y 1 0 0 none 1 0 c
  have h1 := congrArg (fun l : List (ℕ × List CToken × H) => (l.find? fun e => e.1 == o).map fun e => e.2) hm
  simp only [List.find?_map] at h1
  unfold leafOfNum
  simpa [Function.comp_def, Option.map_map] using h1

end StepVals

/-! ## The values of the steps of `D⁺` -/

section RecordSteps

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

local notation "VG" => RT.Perms ⋊[actHom hτ.act hτ.mul] G

/-- **The value of a step of a chain of occurrences of the node `Q`**, from the leaves with their regions, the number
of composites and the witness `sd` of the step from `B` to `B'`. -/
def stepValC (X : CompressedExpansion P.R.signature) (ws : WordProgram) (lv lv₀ : List (LeafE G VG)) (nc Q : ℕ)
    (sd : Option StepData) (B B' : OccBlock) : VG :=
  match sd with
  | some (.band i k fwd) => let v := bandValC hτ ws lv lv₀ nc i k; if fwd then v else v⁻¹
  | some (.cross o fwd) =>
      match leafOfNum hτ lv o with
      | some (ts, ρ) =>
          let S := if fwd then B else B'
          let T' := if fwd then B' else B
          let v := crossValC hτ X ws ts ρ (blockLetter ws Q S 0).2
            ((blockLetter ws Q T' 0).2 - lenOfToks (R₀ := P.R) ws ts)
          if fwd then v else v⁻¹
      | none => 1
  | none => 1

/-- **The value of a step of a chain of one letter**, from the leaves with their regions and the number of
composites. -/
def stepPairC (X : CompressedExpansion P.R.signature) (ws : WordProgram) (lv lv₀ : List (LeafE G VG)) (nc : ℕ) :
    FlowStep × Bool → VG
  | (.band i k, dir) => let v := bandValC hτ ws lv lv₀ nc i k; if dir then v else v⁻¹
  | (.cross o j, dir) =>
      match leafOfNum hτ lv o with
      | some (ts, ρ) => let v := crossValC hτ X ws ts ρ (j - 1) j; if dir then v else v⁻¹
      | none => 1
  | (.read _, _) => 1

/-- The leaves of `D⁺` with their regions, at the text tuple `y`. -/
abbrev Record.plusLeaves (r : Record) (y : List (Fin d)) : List (LeafE G VG) :=
  emitT hτ code (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) y 1 0 0 none 1 0
    (Record.plusD Cat K r)

theorem leafAt_eq_leafOf (r : Record) (y : List (Fin d)) (o : ℕ) :
    (leafOfNum hτ (Record.plusLeaves Cat K TL hτ code r y) o) =
      (leafAt TL (Record.tws Cat K r) (Record.plusD Cat K r) o).map fun e => (e.1.tokens, e.2) := by
  unfold leafAt
  rw [leafOfNum_emitT, Option.map_map]
  rfl

theorem leafAt_leaf {r : Record} {o : ℕ} {ℓ : CExpr P.R.signature} {ρ : G}
    (h : leafAt TL (Record.tws Cat K r) (Record.plusD Cat K r) o = some (ℓ, ρ)) :
    (∀ f g, ℓ ≠ .comp f g) ∧ (∀ f g, ℓ ≠ .tensor f g) := by
  unfold leafAt at h
  obtain ⟨e, he, hee⟩ := Option.map_eq_some_iff.mp h
  have := not_binary_of_mem_leafInfo (outPC TL P.X (Record.tws Cat K r)) 1 (Record.plusD Cat K r) 0 e
    (List.mem_of_find?_eq_some he)
  rw [hee] at this
  exact this

/-- **The value of a step of a chain of occurrences is read off the leaves** (`Record.stepVal`). -/
theorem stepValC_eq (r : Record) (y : List (Fin d)) (Q : ℕ) (B B' : OccBlock) :
    stepValC TL hτ P.X (Record.tws Cat K r) (Record.plusLeaves Cat K TL hτ code r y)
        (Record.plusLeaves Cat K TL hτ code r (y.drop (nVars (Record.plusD Cat K r)))) (nComps (Record.plusD Cat K r))
        Q (Record.occStepData Cat K r Q B B') B B' =
      Record.stepVal Cat K TL hτ code r y Q B B' := by
  unfold Record.stepVal stepValC
  cases hsd : Record.occStepData Cat K r Q B B' with
  | none => rfl
  | some sd =>
      cases sd with
      | band i k fwd =>
          simp only []
          rw [bandValC_eq hτ P.X (Record.tws Cat K r) code y (Record.plusD Cat K r) i k]
      | cross o fwd =>
          simp only []
          rw [leafAt_eq_leafOf]
          cases hl : leafAt TL (Record.tws Cat K r) (Record.plusD Cat K r) o with
          | none => rfl
          | some e =>
              obtain ⟨ℓ, ρ⟩ := e
              obtain ⟨hc, ht⟩ := leafAt_leaf Cat K TL hl
              simp only [Option.map_some]
              rw [crossValC_leaf hτ P.X (Record.tws Cat K r) ℓ hc ht, lenOfToks_leaf _ ℓ hc ht,
                ← length_inLettersC P.X (Record.tws Cat K r) ℓ]

/-- **The value of a step of a chain of one letter is read off the leaves** (`Record.stepPairOne`). -/
theorem stepPairC_eq (r : Record) (y : List (Fin d)) (st : FlowStep × Bool) :
    stepPairC TL hτ P.X (Record.tws Cat K r) (Record.plusLeaves Cat K TL hτ code r y)
        (Record.plusLeaves Cat K TL hτ code r (y.drop (nVars (Record.plusD Cat K r)))) (nComps (Record.plusD Cat K r))
        st =
      Record.stepPairOne Cat K TL hτ code r y st := by
  obtain ⟨st, dir⟩ := st
  cases st with
  | band i k =>
      simp only [stepPairC, Record.stepPairOne, bandPair]
      rw [bandValC_eq hτ P.X (Record.tws Cat K r) code y (Record.plusD Cat K r) i k]
  | cross o j =>
      simp only [stepPairC, Record.stepPairOne]
      rw [leafAt_eq_leafOf]
      cases hl : leafAt TL (Record.tws Cat K r) (Record.plusD Cat K r) o with
      | none => rfl
      | some e =>
          obtain ⟨ℓ, ρ⟩ := e
          obtain ⟨hc, ht⟩ := leafAt_leaf Cat K TL hl
          simp only [Option.map_some]
          rw [crossValC_leaf hτ P.X (Record.tws Cat K r) ℓ hc ht]
  | read o => rfl

end RecordSteps

end SymPlGH.Paper.Section14Record

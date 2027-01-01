module

public import SymPlGH.Even.Direct.Lifted.LiftedElimRouteTD
public import SymPlGH.Even.Direct.Typed.TypedSelLifts
public import SymPlGH.Even.Direct.TD.TDCarriedTyping
public import SymPlGH.Even.Direct.Elim.ElimMemberData
public import SymPlGH.Even.Direct.Cut.CutRunLetters

/-!
# The typed oracle of the route is the oracle of a state read at the lifts

Lemma 14.37, read
at the typed datum (Lemmas 14.34 and 14.37).

The typed oracle of the route reads the untyped oracle table at the values of the group words, typed at the lifts of
the turn coordinates of its word nodes (`tdOracleL` over `slotLiftsC`). The lifts of the turn coordinates of the word
node at a key are those of the word node read at its right lift in the recursion of the lifts (Lemma 14.34)
(`getD_slotLiftsC_wordLiftAtL`), so the typed oracle is the oracle of a state read at the lifts (`nodeOL`) by the
reader that types a term at the lifts of the turn coordinates of its word node (`den_tdOracleL_eq_nodeOL`), when the
table read at the values of the group words is the oracle of the state. The turn tuples of two oracles agreeing at the
keys of an expression are equal (`oracleTurns_den_congr`), so the turn tuple of the typed oracle is the turn tuple read
at the lifts (`oracleTurns_tdOracleL_eq`).

The read cups and read caps are read by the members, from the left lifts of their words (`cupCapReader`,
`cupCapLift`): these are the readers of `WordLiftsL` (`wordLiftsL_cupCapReader`). A term typed at the lifts of its
letters, without repeated reference and with its letters at the running lifts from a lift, has its typed term read at
the typed reading equal to the term read by the members from that lift (`den_typedSelL_eq_den`, from
`readWord_memberRef`). So at the typed datum the typed oracle is the oracle of a state read at the lifts with the read
cups and read caps read by the members (`tdWordReader`, `den_tdOracleL_eq_nodeOL_td`, `oracleTurns_tdOracleL_eq_td`),
when the values of the oracle table are typed at the lifts of the turn coordinates (`TypedRefsL`, Lemma 14.37)
and the values at the read cups and read caps have their letters at the running lifts of their turn coordinates
(`CupCapFollows`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

/-! ## Turn tuples of oracles agreeing at the keys -/

section Congr

variable {R : RecordDatum L} {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d) {n : ℕ} {S : CouponSignature n}

/-- **The turn tuple read from an oracle depends only on the selected words at the keys of the expression.** -/
theorem oracleTurns_den_congr {A A' : SelAlg R} {O : ℕ → A.Sel} {O' : ℕ → A'.Sel} :
    ∀ (c : CExpr S) (off : ℕ), (∀ k, off ≤ k → k < off + nWord c → A.den (O k) = A'.den (O' k)) →
      oracleTurns hr A O c off = oracleTurns hr A' O' c off
  | .comp f g, off, h => by
      simp only [oracleTurns]
      rw [oracleTurns_den_congr f off fun k h1 h2 => h k h1 (by simp only [nWord]; omega),
        oracleTurns_den_congr g _ fun k h1 h2 => h k (by omega) (by simp only [nWord]; omega)]
  | .tensor f g, off, h => by
      simp only [oracleTurns]
      rw [oracleTurns_den_congr f off fun k h1 h2 => h k h1 (by simp only [nWord]; omega),
        oracleTurns_den_congr g _ fun k h1 h2 => h k (by omega) (by simp only [nWord]; omega)]
  | .table _ _ _, off, h => by simp only [oracleTurns, h off le_rfl (by simp [nWord])]
  | .identity _, off, h => by simp only [oracleTurns, h off le_rfl (by simp [nWord])]
  | .cup _, off, h => by simp only [oracleTurns, h off le_rfl (by simp [nWord])]
  | .cap _, off, h => by simp only [oracleTurns, h off le_rfl (by simp [nWord])]
  | .occ _, _, _ => rfl
  | .read _, _, _ => rfl
  | .select _, _, _ => rfl

end Congr

/-! ## The lifts of the turn coordinates at a key -/

section SlotLifts

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (wp : CExpr R₀.signature → List ℕ)
  (outP : CExpr R₀.signature → H)

/-- **The lifts of the turn coordinates at a key are those of its word node at its right lift.** -/
theorem getD_slotLiftsC_wordLiftAtL : ∀ (ρ : H) (c : CExpr R₀.signature) (k : ℕ), k < nWord c →
    (slotLiftsC T X ws wp outP ρ c).getD k [] = wordLiftAtL outP (nodeSlotLifts T X ws wp) ρ c k
  | ρ, .comp f g, k, hk => by
      simp only [slotLiftsC, wordLiftAtL]
      rw [List.getD_eq_getElem?_getD]
      by_cases hf : k < wordCount f
      · simp only [hf, ↓reduceIte]
        rw [List.getElem?_append_left (by rw [length_slotLiftsC, nWord_eq_wordCount]; exact hf),
          ← List.getD_eq_getElem?_getD, getD_slotLiftsC_wordLiftAtL ρ f k (by rw [nWord_eq_wordCount]; exact hf)]
      · simp only [hf, ↓reduceIte]
        rw [List.getElem?_append_right (by rw [length_slotLiftsC, nWord_eq_wordCount]; omega),
          length_slotLiftsC, ← List.getD_eq_getElem?_getD, ← nWord_eq_wordCount,
          getD_slotLiftsC_wordLiftAtL ρ g _ (by have := nWord_eq_wordCount f; simp only [nWord] at hk; omega)]
  | ρ, .tensor f g, k, hk => by
      simp only [slotLiftsC, wordLiftAtL]
      rw [List.getD_eq_getElem?_getD]
      by_cases hf : k < wordCount f
      · simp only [hf, ↓reduceIte]
        rw [List.getElem?_append_left (by rw [length_slotLiftsC, nWord_eq_wordCount]; exact hf),
          ← List.getD_eq_getElem?_getD, getD_slotLiftsC_wordLiftAtL _ f k (by rw [nWord_eq_wordCount]; exact hf)]
        rfl
      · simp only [hf, ↓reduceIte]
        rw [List.getElem?_append_right (by rw [length_slotLiftsC, nWord_eq_wordCount]; omega),
          length_slotLiftsC, ← List.getD_eq_getElem?_getD, ← nWord_eq_wordCount,
          getD_slotLiftsC_wordLiftAtL ρ g _ (by have := nWord_eq_wordCount f; simp only [nWord] at hk; omega)]
  | _, .table _ _ _, k, hk => by
      obtain rfl : k = 0 := by simp only [nWord] at hk; omega
      rfl
  | _, .identity _, k, hk => by
      obtain rfl : k = 0 := by simp only [nWord] at hk; omega
      rfl
  | _, .cup _, k, hk => by
      obtain rfl : k = 0 := by simp only [nWord] at hk; omega
      rfl
  | _, .cap _, k, hk => by
      obtain rfl : k = 0 := by simp only [nWord] at hk; omega
      rfl
  | _, .occ _, _, hk => absurd hk (by simp [nWord])
  | _, .read _, _, hk => absurd hk (by simp [nWord])
  | _, .select _, _, hk => absurd hk (by simp [nWord])

/-- The datum of the word node at a key, through a map of the data of the word nodes. -/
theorem wordLiftAtL_map {Λ Λ' : Type} (wl : H → CExpr R₀.signature → Λ) (F : Λ → Λ') :
    ∀ (ρ : H) (c : CExpr R₀.signature) (k : ℕ),
      wordLiftAtL outP (fun ρ J => F (wl ρ J)) ρ c k = F (wordLiftAtL outP wl ρ c k)
  | ρ, .comp f g, k => by
      simp only [wordLiftAtL]
      split_ifs
      · exact wordLiftAtL_map wl F ρ f k
      · exact wordLiftAtL_map wl F ρ g _
  | ρ, .tensor f g, k => by
      simp only [wordLiftAtL]
      split_ifs
      · exact wordLiftAtL_map wl F _ f k
      · exact wordLiftAtL_map wl F ρ g _
  | _, .table _ _ _, _ => rfl
  | _, .identity _, _ => rfl
  | _, .cup _, _ => rfl
  | _, .cap _, _ => rfl
  | _, .occ _, _ => rfl
  | _, .read _, _ => rfl
  | _, .select _, _ => rfl

/-- **The right lift and the word node of a key.** -/
def keyNodeL (ρ : H) (c : CExpr R₀.signature) (k : ℕ) : H × CExpr R₀.signature :=
  wordLiftAtL outP (fun ρ J => (ρ, J)) ρ c k

/-- The datum of the word node at a key is the datum of its right lift and word node. -/
theorem wordLiftAtL_keyNodeL {Λ : Type} (wl : H → CExpr R₀.signature → Λ) (ρ : H) (c : CExpr R₀.signature)
    (k : ℕ) : wordLiftAtL outP wl ρ c k = wl (keyNodeL outP ρ c k).1 (keyNodeL outP ρ c k).2 :=
  wordLiftAtL_map outP (fun ρ J => (ρ, J)) (fun p => wl p.1 p.2) ρ c k

end SlotLifts

/-! ## The typed oracle at the lifts -/

section Bridge

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H] (T : LiftedLetters RT R₀.letters H)
  (lo : Letter → Fin R₀.letters) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (P : DecoProgram) (PT : DecoProgram) (DT : DecoReading RT)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (wp : CExpr R₀.signature → List ℕ)
  (outP : CExpr R₀.signature → H) (mr : MemberReading R₀ RT) (proj : mr.M → RT.Perms)

/-- **The reader that types a term at the lifts of the turn coordinates of its word node** at a right lift, its members
read through `proj`, and reads it at the typed reading. -/
def typedSlotReader (ρ : H) (J : CExpr R₀.signature) (σ : DecoSel R₀ mr.M) : SelWord RT :=
  DecoSel.den PT DT (typedSelL T lo hreaders P (σ.map proj) (nodeSlotLifts T X ws wp ρ J))

/-- **The typed oracle of the route is the oracle of a state read at the lifts** (Lemmas 14.34 and 14.37): at every key
of its expression, when the oracle table read at the values of the group words is the oracle of the state. -/
theorem den_tdOracleL_eq_nodeOL (Tm : List (ℕ × DecoSel R₀ ℕ)) (val : ℕ → mr.M) (leaf fr : ℕ → mr.M)
    (x : NodeWG R₀.signature R₀) (hTm : ∀ k, ((Tm.lookup k).getD (.lit [])).map val = nodeO leaf fr x k)
    (k : ℕ) (hk : k < nWord x.1) :
    DecoSel.den PT DT (tdOracleL T lo hreaders P (tableOracle Tm (fun m => proj (val m)))
        (slotLiftsC T X ws wp outP 1 x.1) k) =
      nodeOL mr outP (typedSlotReader T lo hreaders P PT DT X ws wp mr proj) 1 leaf fr x k := by
  have e : ∀ σ : DecoSel R₀ ℕ, σ.map (fun m => proj (val m)) = (σ.map val).map proj := by
    intro σ
    induction σ with
    | lit _ => rfl
    | ref _ _ _ => rfl
    | cat x y hx hy => simp only [DecoSel.map, hx, hy]
    | dupRef _ _ _ _ => rfl
  simp only [nodeOL, tdOracleL, tableOracle]
  rw [getD_slotLiftsC_wordLiftAtL T X ws wp outP 1 x.1 k hk, e, hTm k]
  exact (wordLiftAtL_map outP (nodeSlotLifts T X ws wp)
    (fun ls => DecoSel.den PT DT (typedSelL T lo hreaders P ((nodeO leaf fr x k).map proj) ls)) 1 x.1 k).symm.trans
    (wordLiftAtL_map outP (typedSlotReader T lo hreaders P PT DT X ws wp mr proj) (fun g => g (nodeO leaf fr x k))
      1 x.1 k)

variable {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)

end Bridge

/-! ## The readers of the cups and caps by the members -/

section CupCap

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] (mr : MemberReading R₀ RT) (P : DecoProgram)
  (cl : H → CExpr R₀.signature → mr.Lift) (wt : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT)

/-- **The reader reading the cups and caps by the members**: a read cup or a read cap read by the reading of the
members from the lift `cl` of its word node, every other word node by `wt`. -/
def cupCapReader (lam : H) : CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT
  | .cup q => mr.den P (cl lam (.cup q))
  | .cap q => mr.den P (cl lam (.cap q))
  | J => wt lam J

omit [Group H] in
/-- The reader of the cups and caps by the members reads the empty word as empty when `wt` does. -/
theorem cupCapReader_lit (hw : ∀ lam J, wt lam J (.lit []) = []) (lam : H) (J : CExpr R₀.signature) :
    cupCapReader mr P cl wt lam J (.lit []) = [] := by
  cases J with
  | cup _ => rfl
  | cap _ => rfl
  | _ => exact hw _ _

variable (outP : CExpr R₀.signature → H) (pl : H → ℕ × Bool → mr.Lift) (addr : ℕ → ℕ)

/-- **The readers of the cups and caps by the members are those of `WordLiftsL`**, when the lift of a read cup at the
flipped end of a port and of the read cap at the port is the lift of the flipped end ending at the left lift of the
port. -/
theorem wordLiftsL_cupCapReader
    (hcl : ∀ (lam : H) (q : ℕ × Bool),
      cl lam (.cup ((portAt addr q).1, !(portAt addr q).2)) = pl (permLift (portPermL outP addr q) lam) (q.1, !q.2) ∧
        cl lam (.cap (portAt addr q)) = pl (permLift (portPermL outP addr q) lam) (q.1, !q.2)) :
    WordLiftsL P mr outP (cupCapReader mr P cl wt) pl addr := fun lam q => by
  refine ⟨?_, ?_⟩
  · show mr.den P _ = _
    rw [(hcl lam q).1]
  · show mr.den P _ = _
    rw [(hcl lam q).2]

end CupCap

/-! ## The lift of a cup or cap from its right lift -/

section CupCapLift

variable {R₀ : RecordDatum L} {H : Type} [Group H] (outP : CExpr R₀.signature → H)

/-- **The lift a read cup or read cap is read from**: the left lift of its word, the second port of the word read
from the left lift of the first. -/
def cupCapLift (lam : H) : CExpr R₀.signature → H
  | .cup q => permLift (outP (.identity q)) (permLift (outP (.identity (q.1, !q.2))) lam)
  | .cap q => permLift (outP (.identity (q.1, !q.2))) (permLift (outP (.identity q)) lam)
  | _ => lam

/-- At the ports read from the left lifts of their words, the lift of a read cup or read cap is that of
`WordLiftsL`. -/
theorem cupCapLift_ports (addr : ℕ → ℕ) (lam : H) (q : ℕ × Bool) :
    cupCapLift outP lam (.cup ((portAt addr q).1, !(portAt addr q).2)) =
        permLift (portPermL outP addr (q.1, !q.2)) (permLift (portPermL outP addr q) lam) ∧
      cupCapLift outP lam (.cap (portAt addr q)) =
        permLift (portPermL outP addr (q.1, !q.2)) (permLift (portPermL outP addr q) lam) := by
  refine ⟨?_, rfl⟩
  simp only [cupCapLift, Bool.not_not]
  rfl

end CupCapLift

/-! ## A typed term read along its running lifts is read by the members -/

section TDRead

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)

local notation "𝕄" => RT.Perms ⋊[actHom hτ.act hτ.mul] H
local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ

omit [Fintype H] in
/-- The letters of a term read by the members are its letters. -/
theorem termLetters_eq_decoSelLetters {G : Type} (rd : MemberReading R₀ RT) :
    ∀ σ : DecoSel R₀ G, rd.termLetters P σ = decoSelLetters rd.lo P σ
  | .lit _ => rfl
  | .ref _ _ _ => rfl
  | .cat x y => by
      simp only [MemberReading.termLetters, decoSelLetters, termLetters_eq_decoSelLetters rd x,
        termLetters_eq_decoSelLetters rd y]
  | .dupRef _ _ _ _ => rfl

omit [Fintype H] in
/-- The typed selected word of a list headed by `s0` starts with the retyped letter of `s0`. -/
theorem selWordL_cons_headD (s0 : Σ a : Fin R₀.letters, Fin (R₀.readerCount a)) (s : SelWord R₀) (ls : List H) :
    T.selWordL R₀.readerCount hreaders (s0 :: s) ls =
      ⟨T.lo (ls.headD 1) s0.1, finCongr (hreaders (ls.headD 1) s0.1).symm s0.2⟩ ::
        T.selWordL R₀.readerCount hreaders s ls.tail := by
  cases ls with
  | nil => simp only [LiftedLetters.selWordL, List.mapIdx_cons]; rfl
  | cons l ls => simp only [LiftedLetters.selWordL, List.mapIdx_cons]; rfl

/-- **An explicit word typed at the running lifts of its letters is read by the members.** -/
theorem selWordL_eq_readLits : ∀ (s : SelWord R₀) (ls : List H) (l0 : H),
    (∀ i < s.length, ls.getD i 1 = wordPerm T.σ ((s.map Sigma.fst).take i) * l0) →
      T.selWordL R₀.readerCount hreaders s ls = (𝓡).readLits l0 s
  | [], _, _, _ => rfl
  | s0 :: s, ls, l0, h => by
      have h0 : ls.headD 1 = l0 := by
        have := h 0 (by simp)
        cases ls <;> simpa using this
      have ht : ∀ i < s.length, ls.tail.getD i 1 = wordPerm T.σ ((s.map Sigma.fst).take i) * (T.σ s0.1 * l0) := by
        intro i hi
        have := h (i + 1) (by simp; omega)
        cases ls with
        | nil => simpa [wordPerm_cons, mul_assoc] using this
        | cons l ls => simpa [wordPerm_cons, mul_assoc] using this
      rw [selWordL_cons_headD, selWordL_eq_readLits s ls.tail _ ht, h0]
      rfl

/-- **A typed term read along the running lifts of its letters is the term read by the members** (Lemma 14.34): typed at
the lifts of its letters (`TypedSelLM`), without repeated reference, its letters at the running lifts from `l0`, the
typed term of a term with members at the lifts, read at the typed reading, is the term read by the members from `l0`. -/
theorem den_typedSelL_eq_den [RT.PrincipalReaders] (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) :
    ∀ (σ : DecoSel R₀ 𝕄) (ls : List H) (l0 : H), EvenProg.NoDupRef σ → TypedSelLM hτ st pv P (lo := lo) σ ls →
      (∀ i < (decoSelLetters lo P σ).length, ls.getD i 1 = wordPerm T.σ ((decoSelLetters lo P σ).take i) * l0) →
      DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ)
          (typedSelL T lo hreaders P (σ.map fun x => x.left) ls) = (𝓡).den P l0 σ
  | .lit s, ls, l0, _, _, h => selWordL_eq_readLits T lo tl loT hτ pv D₀ untyped hcount P κ s ls l0 fun i hi => by
      simpa [decoSelLetters] using h i (by simpa [decoSelLetters] using hi)
  | .ref j x b, ls, l0, _, hty, h => by
      by_cases he : (decoWordAt P j b).length = 0
      · have h₁ : typedDecoPortWord T lo tl P j b (refLiftL P j b ls) = [] :=
          List.eq_nil_of_length_eq_zero (by rw [length_typedDecoPortWord_eq]; exact he)
        have h₂ : decoWordAt P j b = [] := List.eq_nil_of_length_eq_zero he
        simp only [DecoSel.map, typedSelL, DecoSel.den_ref, decoWordAt_typedDecoProgram, h₁, List.map_nil]
        show [] = (𝓡).readWord l0 x (decoWordAt P j b)
        rw [h₂]
        rfl
      · have hl : refLiftL P j b ls = l0 := by
          have h0 := h 0 (by simp only [decoSelLetters, List.length_map]; omega)
          simp only [refLiftL, he, ↓reduceIte]
          cases ls <;> simpa using h0
        have hty' : TypesPort T lo st (fun h => (pv h).right) P (j, b) (l0 * x.right) := by
          have h0 := h 0 (by simp only [decoSelLetters, List.length_map]; omega)
          have e : ls.headD 1 = l0 := by cases ls <;> simpa using h0
          rw [← e]
          exact hty
        have hRW := readWord_memberRef hτ pv I.pos I.lo_tl I.mate I.dual I.sortDual D₀ untyped hcount P κ st
          I.typed j b l0 x hty'
        show DecoSel.den _ _ (.ref (typedDecoPort T lo P (j, b) (refLiftL P j b ls)).1 x.left
          (typedDecoPort T lo P (j, b) (refLiftL P j b ls)).2) = (𝓡).readWord l0 x (decoWordAt P j b)
        rw [hl, hRW]
        rfl
  | .cat x y, ls, l0, hnd, hty, h => by
      obtain ⟨hx, hy⟩ := hty
      have hlx : ∀ i < (decoSelLetters lo P x).length,
          ls.getD i 1 = wordPerm T.σ ((decoSelLetters lo P x).take i) * l0 := by
        intro i hi
        have := h i (by simp only [decoSelLetters, List.length_append]; omega)
        simpa [decoSelLetters, List.take_append_of_le_length hi.le] using this
      have hly : ∀ i < (decoSelLetters lo P y).length,
          (ls.drop (decoSelLetters lo P x).length).getD i 1 =
            wordPerm T.σ ((decoSelLetters lo P y).take i) * (wordPerm T.σ (decoSelLetters lo P x) * l0) := by
        intro i hi
        have := h ((decoSelLetters lo P x).length + i) (by simp only [decoSelLetters, List.length_append]; omega)
        simp only [decoSelLetters, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, wordPerm_append] at this
        rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD, this, mul_assoc]
      simp only [DecoSel.map, typedSelL, DecoSel.den_cat, decoSelLetters_map]
      rw [den_typedSelL_eq_den I x ls l0 hnd.1 hx hlx,
        den_typedSelL_eq_den I y _ _ hnd.2 hy hly]
      show _ = (𝓡).den P l0 x ++ (𝓡).den P ((𝓡).after l0 ((𝓡).termLetters P x)) y
      refine congrArg ((𝓡).den P l0 x ++ ·) ?_
      rw [termLetters_eq_decoSelLetters]
      exact congrArg (fun l => (𝓡).den P l y) (after_tdMemberReading hτ pv l0 (decoSelLetters lo P x)).symm
  | .dupRef _ _ _ _, _, _, hnd, _, _ => absurd hnd id

variable (X : CompressedExpansion R₀.signature) (ws : WordProgram) (wp : CExpr R₀.signature → List ℕ)
  (outP : CExpr R₀.signature → H)

/-- **The reader of the word nodes at the typed datum**: the read cups and read caps by the members from the left lifts
of their words, every other word node by the typed oracle at the lifts of its turn coordinates. -/
def tdWordReader : H → CExpr R₀.signature → DecoSel R₀ 𝕄 → SelWord RT :=
  cupCapReader 𝓡 P (fun lam J => (cupCapLift outP lam J : H))
    (typedSlotReader T lo hreaders P (typedDecoProgram T lo tl P)
      (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ) X ws wp 𝓡 fun x => x.left)

/-- **A read cup or read cap has its letters at the running lifts of its turn coordinates**: its value has no repeated
reference, and the turn coordinates of the word node read at `lam` are at the running lifts of the letters of the value
from the left lift of its word. -/
def CupCapFollows (lam : H) (J : CExpr R₀.signature) (σ : DecoSel R₀ ℕ) : Prop :=
  match J with
  | .cup _ | .cap _ => EvenProg.NoDupRef σ ∧ ∀ i < (decoSelLetters lo P σ).length,
      (nodeSlotLifts T X ws wp lam J).getD i 1 = wordPerm T.σ ((decoSelLetters lo P σ).take i) * cupCapLift outP lam J
  | _ => True

variable {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)

end TDRead

end SymPlGH.Record.Direct

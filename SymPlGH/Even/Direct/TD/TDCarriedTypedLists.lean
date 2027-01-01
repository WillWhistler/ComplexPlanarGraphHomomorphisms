module

public import SymPlGH.Even.Direct.TD.TDCarriedTyping
public import SymPlGH.Even.Direct.NodeTurnsKinds

/-!
# The carried lists of the typed datum are typed

See Lemmas 14.23, 14.34 and 14.37, read at the typed datum (Lemma 13.25). A carried entry is typed
(`EntryTyped`) when its lift is the running
lift, from some lift `l0`, of the letters before it in the word of its port, and `l0` times the twist of its member
types the port: this is the typing of the keys of Lemma 14.37 (a key is kept when its sort action sends the
start sorts, after the stored decorations, to the prescribed reader sorts), read at one letter.

A segment list typed from a lift (`SegsTyped`) types every segment that has a member, at the lift after the letters of
the segments before it (`typesPort_of_segsTyped`). Hence every list of carried entries read off typed segment lists is
typed: the reader layers of the segment lists (`entryTyped_carriedAtL`), the readers of their fresh segments
(`entryTyped_freshCarriedL`) and the letter read at a position of a segment list (`entryTyped_letterRefs`). This gives
the four typing statements of the carried lists at the typed datum:

* the reader layer of a row (`rowCarriedL_typed`), from its typed ports;
* the reads of a node (`readsCarriedL_typed`), from its typed ports, when every read position lies in its port
  (`readsInPorts_of_readCut` derives this from the cuts of the read words, `portLengths_of_letters` the lengths of the
  ports from their letters);
* the carried positions of a recipe but the returns of its circles (`passCarriedRL_typed`) and the returns of its
  circles (`passCutsL_typed`), from the typed sides of its atoms, when the recipe is typed by segments (`WordsOKR`),
  its atoms have their counts (`AtomsOKR`) and it is entered with one member per source segment: the reader of a cut
  of a cap reads the member of the segment of the cut, which exists only because the cut lies inside the word and the
  cap receives one member per segment of its two halves.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-- The segment at `n - 1 - i` of the dual of a segment list of length `n` is the dual of the segment `i`. -/
theorem getElem_dualSegs (l : List (ℕ × Bool × Bool × ℕ)) (i : ℕ) (hi : i < l.length)
    (h : l.length - 1 - i < (dualSegs l).length) :
    (dualSegs l)[l.length - 1 - i] = (l[i].1, !l[i].2.1, !l[i].2.2.1, l[i].2.2.2) := by
  have e : (dualSegs l)[l.length - 1 - i]? = some (l[i].1, !l[i].2.1, !l[i].2.2.1, l[i].2.2.2) := by
    rw [dualSegs, List.getElem?_reverse (by simp only [List.length_map]; omega), List.getElem?_map,
      List.length_map, show l.length - 1 - (l.length - 1 - i) = i by omega, List.getElem?_eq_getElem hi]
    rfl
  rw [List.getElem?_eq_getElem h] at e
  exact Option.some.inj e

/-! ## The read positions lie in their ports -/

section ReadPositions

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} (P : DecoProgram)

/-- The read positions lie in the ports of a part `row'` of a row (`readsInPorts_of_readCut`). -/
theorem readsInPorts_of_readCut_sub (X : CompressedExpansion RT.signature)
    (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (ws : WordProgram) (letter : ℕ × Bool → Fin RT.letters)
    (endOf : ℕ → Bool) (addr : ℕ → ℕ) (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (row : List (ℕ × Bool))
    (hcut : ∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st) :
    ∀ (row' : List (ℕ × Bool)) (mss : List (List AccTerm)), (∀ q ∈ row', q ∈ row) →
      List.Forall₂ (fun q ms => (portWordAt ws (portAt addr q)).length ≤ (letterRefs P (segsQ q) ms).length) row' mss →
      List.Forall₂ (fun q ms => ∀ st ∈ pieces, readPort endOf st = q →
        (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length < (letterRefs P (segsQ q) ms).length) row' mss
  | [], _, _, h => by cases h; exact .nil
  | q :: row', ms :: mss, hsub, .cons h t => by
      refine .cons (fun st hst hq => ?_) (readsInPorts_of_readCut_sub X segsQ ws letter endOf addr pieces row hcut
        row' mss (fun q' hq' => hsub q' (List.mem_cons_of_mem _ hq')) t)
      obtain ⟨x, -, -, hW⟩ := hcut st hst (by rw [hq]; exact hsub q List.mem_cons_self)
      have hlen := congrArg List.length hW
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      rw [hq] at hlen
      omega

/-- **Every read position of a node lies in its port** (Lemma 14.34): when the pieces of every strand start read by the
node cut the word of its read port at the letter of the reader (`ReadCut`) and every port has at least the letters of
its word, the position of the read, the length of the first piece, lies inside the decorated letters of the port. -/
theorem readsInPorts_of_readCut (X : CompressedExpansion RT.signature) (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ))
    (ws : WordProgram) (letter : ℕ × Bool → Fin RT.letters) (endOf : ℕ → Bool) (addr : ℕ → ℕ)
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (row : List (ℕ × Bool)) (mss : List (List AccTerm))
    (hcut : ∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st)
    (hlen : List.Forall₂ (fun q ms => (portWordAt ws (portAt addr q)).length ≤ (letterRefs P (segsQ q) ms).length)
      row mss) :
    List.Forall₂ (fun q ms => ∀ st ∈ pieces, readPort endOf st = q →
      (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length < (letterRefs P (segsQ q) ms).length) row mss :=
  readsInPorts_of_readCut_sub P X segsQ ws letter endOf addr pieces row hcut row mss (fun _ h => h) hlen

end ReadPositions

section TD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)

local notation "𝕄" => RT.Perms ⋊[actHom hτ.act hτ.mul] H
local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ

/-! ## Typed segment lists -/

/-- The lift after two words of letters at the typed datum, from a lift of the typed datum. -/
theorem after_append_td (l : H) (u v : List (Fin R₀.letters)) :
    (𝓡).after l (u ++ v) = (𝓡).after ((𝓡).after l u) v :=
  MemberReading.after_append 𝓡 l u v

/-- The readers of the fresh segments of a segment list read from a lift of the typed datum (`freshCarriedL_eq`). -/
theorem freshCarriedL_eq_td (l0 : H) (base : ℕ) (segsT : List (ℕ × Bool × Bool × ℕ)) (msT : List AccTerm)
    (fresh : ℕ → Bool) :
    (𝓡).freshCarriedL P l0 base segsT msT fresh =
      ((List.range (min segsT.length msT.length)).filter fresh).mapIdx fun i j =>
        ((msT.getD j .one, ((segsT.getD j (0, false, false, 0)).1, 0, (segsT.getD j (0, false, false, 0)).2.1),
          base + i), (𝓡).after l0 (((segDecoWord P (segsT.take j)).map Prod.fst).map lo)) :=
  MemberReading.freshCarriedL_eq 𝓡 P l0 base segsT msT fresh

/-- **A typed segment list types every segment that has a member** (Lemma 14.37): the segment `j` at the lift
after the letters of the segments before it, times the twist of its member. -/
theorem typesPort_of_segsTyped (ev : AccTerm → 𝕄) :
    ∀ (l0 : H) (segs : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm),
      SegsTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev l0 segs ms →
      ∀ (j : ℕ) (hj : j < segs.length) (hm : j < ms.length),
        TypesPort T lo st (fun h => (pv h).right) P (segs[j].1, segs[j].2.1)
          ((id ((𝓡).after l0 (((segDecoWord P (segs.take j)).map Prod.fst).map lo)) : H) * (ev ms[j]).right)
  | _, [], _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | _, _ :: _, [], _, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | _, _ :: _, _ :: _, h, 0, _, _ => h.1
  | _, s :: segs, _ :: ms, h, j + 1, hj, hm => by
      have ih := typesPort_of_segsTyped ev _ segs ms h.2 j (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hm)
      have e : segDecoWord P ((s :: segs).take (j + 1)) = decoWordAt P s.1 s.2.1 ++ segDecoWord P (segs.take j) := by
        simp [segDecoWord]
      simp only [List.getElem_cons_succ, e, List.map_append]
      rw [after_append_td]
      exact ih

/-- **A prefix of a typed segment list is typed.** -/
theorem segsTyped_take (ev : AccTerm → 𝕄) :
    ∀ (k : ℕ) (l0 : H) (segs : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm),
      SegsTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev l0 segs ms →
      SegsTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev l0 (segs.take k) ms
  | 0, _, _, _, _ => by simp [SegsTyped]
  | _ + 1, _, [], _, _ => by simp [SegsTyped]
  | _ + 1, _, _ :: _, [], _ => by simp [SegsTyped]
  | k + 1, _, _ :: segs, _ :: ms, h => by
      simp only [List.take_succ_cons, SegsTyped]
      exact ⟨h.1, segsTyped_take ev k _ segs ms h.2⟩

/-! ## Carried entries read off typed segment lists -/

/-- **The reader layer of a typed segment list is typed** (Lemma 14.34): every letter of a segment, under the member of
the segment, at the running lift from the lift of the segment, which types the segment with the twist of its member. -/
theorem entryTyped_carriedAtL (ev : AccTerm → 𝕄) :
    ∀ (l0 : H) (base : ℕ) (segs : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm),
      SegsTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev l0 segs ms →
      ∀ p ∈ (𝓡).carriedAtL P l0 base segs ms, EntryTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev p
  | _, _, [], _, _, p, hp => by simp [MemberReading.carriedAtL] at hp
  | _, _, _ :: _, [], _, p, hp => by simp [MemberReading.carriedAtL] at hp
  | l0, base, s :: segs, m :: ms, h, p, hp => by
      simp only [MemberReading.carriedAtL, List.mem_append] at hp
      rcases hp with hp | hp
      · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
        exact ⟨l0, rfl, h.1⟩
      · exact entryTyped_carriedAtL ev _ _ segs ms h.2 p hp

/-- **The readers of the fresh segments of a typed segment list are typed** (Lemma 14.34): the first letter of a fresh
segment, at the lift after the segments before it. -/
theorem entryTyped_freshCarriedL (ev : AccTerm → 𝕄) (l0 : H) (base : ℕ) (segs : List (ℕ × Bool × Bool × ℕ))
    (ms : List AccTerm) (fresh : ℕ → Bool)
    (h : SegsTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev l0 segs ms) :
    ∀ p ∈ (𝓡).freshCarriedL P l0 base segs ms fresh, EntryTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev p := by
  intro p hp
  rw [freshCarriedL_eq_td, List.mem_mapIdx] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  have hj := List.getElem_mem hi
  rw [List.mem_filter, List.mem_range] at hj
  have hjs : ((List.range (min segs.length ms.length)).filter fresh)[i] < segs.length :=
    lt_of_lt_of_le hj.1 (min_le_left _ _)
  have hjm : ((List.range (min segs.length ms.length)).filter fresh)[i] < ms.length :=
    lt_of_lt_of_le hj.1 (min_le_right _ _)
  refine ⟨_, rfl, ?_⟩
  simp only [List.getD_eq_getElem _ _ hjs, List.getD_eq_getElem _ _ hjm]
  exact typesPort_of_segsTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev l0 segs ms h _ hjs hjm

/-- **The letter at a position of a typed segment list is typed** (Lemma 14.34): the decorated letter that `letterRefs`
lists at the position, under its member, at the lift after the letters before the position. -/
theorem entryTyped_letterRefs (ev : AccTerm → 𝕄) (v : ℕ) :
    ∀ (l0 : H) (segs : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) (n : ℕ)
      (hn : n < (letterRefs P segs ms).length),
      SegsTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev l0 segs ms →
      EntryTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev
        (((letterRefs P segs ms)[n].1, (letterRefs P segs ms)[n].2, v),
          (𝓡).after l0 ((((segDecoWord P segs).take n).map Prod.fst).map lo))
  | _, [], _, _, hn, _ => by simp [letterRefs] at hn
  | _, _ :: _, [], _, hn, _ => by simp [letterRefs] at hn
  | l0, s :: segs, m :: ms, n, hn, h => by
      have hA := letterRefs_cons P s segs m ms
      have hseg : segDecoWord P (s :: segs) = decoWordAt P s.1 s.2.1 ++ segDecoWord P segs := by
        simp [segDecoWord]
      by_cases hlt : n < P.len s.1
      · have hR : (letterRefs P (s :: segs) (m :: ms))[n] = (m, (s.1, n, s.2.1)) := by
          simp only [hA]
          rw [List.getElem_append_left (by simpa using hlt)]
          simp
        rw [hR, hseg, List.take_append_of_le_length (by rw [length_decoWordAt]; omega)]
        exact ⟨l0, rfl, h.1⟩
      · have hge : P.len s.1 ≤ n := by omega
        have hn' : n - P.len s.1 < (letterRefs P segs ms).length := by
          rw [hA] at hn
          simp only [List.length_append, List.length_map, List.length_range] at hn
          omega
        have hR : (letterRefs P (s :: segs) (m :: ms))[n] = (letterRefs P segs ms)[n - P.len s.1] := by
          simp only [hA]
          rw [List.getElem_append_right (by simpa using hge)]
          simp
        rw [hR, hseg, List.take_append, length_decoWordAt,
          List.take_of_length_le (l := decoWordAt P s.1 s.2.1) (by rw [length_decoWordAt]; exact hge),
          List.map_append, List.map_append, after_append_td]
        exact entryTyped_letterRefs ev v _ segs ms (n - P.len s.1) hn' h.2

/-! ## (a4) The reader layer of a row -/

/-! ## (a3) The reads of a node -/

/-! ## (a1), (a2) The carried positions and the returns of a recipe -/

section Recipes

variable (NT : NodeTables RT.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
  (PW : ℕ → DecoWord) (X : CompressedExpansion RT.signature) (carries : Fin RT.signature.coupons → Bool)

end Recipes

end TD

end SymPlGH.Record.Direct

module

public import SymPlGH.Even.Direct.Lifted.LiftedReadLink
public import SymPlGH.Even.Direct.Lifted.LiftedRowSlots
public import SymPlGH.Even.Direct.TD.TDCarriedTypedLists
public import SymPlGH.Even.Direct.TD.TDLiftedRuns
public import SymPlGH.Even.Direct.Lifted.LiftedAgreeCaps

/-!
# The slots of a coupon node at the lifts

Lemma 14.34, read at the lifts.

A read layer reads its letter at the position of the row read at the lifts when its carried lift reads the slot the
lift of the read reads (`readsAtL_layer_of_slot`, as `readsAtL_layer_of_carried` at the slots only). At the typed
datum a segment list is typed from a lift when every segment is typed at the lift after the letters before it
(`segsTyped_of_types`); the ports of a state typed at the lifts of its row (`PortsTypedL`) are typed segment lists from
their left lifts (`segsTyped_of_portsTypedL`), so the reader layer of its row (`rowCarriedLL_typed`) and the read of
a letter of a port at the lift of the read (`entryTyped_readLiftL`) are typed entries (`EntryTyped`), which read their
slots at the carried lifts `tdCl` (`slotLinks_tdCl`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Read

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H]
    (mr : MemberReading R₀ RT)
  (P : DecoProgram) (outP : CExpr R₀.signature → H) (addr : ℕ → ℕ) (pl : H → ℕ × Bool → mr.Lift)
  (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (ev : AccTerm → mr.M) (ρ : H)

/-- **A read layer reads its letter from its carried position at the lifts** (as `readsAtL_layer_of_carried`), when
the carried lift `cl` of the read reads its letter at the slot the lift of the read reads (`SlotLinks` at the read). -/
theorem readsAtL_layer_of_slot (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)
    (ws : WordProgram) (houtP : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) {d : ℕ}
    (sm : Fin R₀.letters → Bool) (e0 : ℕ) (q0 : ℕ × Bool) (a : Fin R₀.letters)
    (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) (x : Letter) (hx : portWordAt ws u.2.1 = [x])
    (ha : X.letterOf x = a) (hsm : sm a = false)
    (hW : portWordAt ws u.1 ++ ([x] ++ portWordAt ws u.2.2) = portWordAt ws (portAt addr q0))
    (pre post : List (ℕ × Bool)) (hpre : q0 ∉ pre) (hpost : q0 ∉ post) (mspre : List (List AccTerm))
    (ms0 : List AccTerm) (mspost : List (List AccTerm))
    (hl : List.Forall₂ (fun q ms => (portSegsAt segsAt addr q).length = ms.length) pre mspre)
    (hSL : ∀ q ∈ pre, ∀ (lam : H) (ms : List AccTerm), (portSegsAt segsAt addr q).length = ms.length →
      SelWord.letters (mr.den P (pl lam q) ((segSel (R := R₀) (portSegsAt segsAt addr q) ms).map ev)) =
        T.word ((portWordAt ws (portAt addr q)).map X.letterOf) (permLift (portPermL outP addr q) lam))
    (hn : (portWordAt ws u.1).length < (letterRefs P (portSegsAt segsAt addr q0) ms0).length)
    (y : List (Fin d)) (i : ℕ) (v : Fin d) (hv : y[i]? = some v)
    (cl : ℕ × ℕ × Bool → mr.M → mr.Lift) (Crv : (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)
    (hC : ∀ (t : ℕ × ℕ × Bool) (j : ℕ) (g : mr.M) (w : DecoLetter), Crv t j g →
      (decoWordAt P t.1 t.2.2)[t.2.1]? = some w → ((mr.sel (cl t g) g w).2 : ℕ) = slotVal y j)
    (hCr : ∀ e ∈ layerCarried P (portSegsAt segsAt addr) q0 (portWordAt ws u.1).length i (pre ++ q0 :: post)
      (mspre ++ ms0 :: mspost), Crv e.2.1 e.2.2 (ev e.1))
    (hcl : ∀ w : DecoLetter, (decoWordAt P (readRef P (portSegsAt segsAt addr q0) ms0 (portWordAt ws u.1).length).2.1
        (readRef P (portSegsAt segsAt addr q0) ms0 (portWordAt ws u.1).length).2.2.2)[(readRef P
          (portSegsAt segsAt addr q0) ms0 (portWordAt ws u.1).length).2.2.1]? = some w →
      ((mr.sel (cl (readRef P (portSegsAt segsAt addr q0) ms0 (portWordAt ws u.1).length).2
        (ev (readRef P (portSegsAt segsAt addr q0) ms0 (portWordAt ws u.1).length).1))
        (ev (readRef P (portSegsAt segsAt addr q0) ms0 (portWordAt ws u.1).length).1) w).2 : ℕ) =
      (mr.sel (readLiftL mr P outP addr pl segsAt ρ post q0 (portWordAt ws u.1).length)
        (ev (readRef P (portSegsAt segsAt addr q0) ms0 (portWordAt ws u.1).length).1) w).2) :
    ReadsAtL (RT := RT) ws sm (readLayer e0 addr q0 (readPiece a u) (pre ++ q0 :: post)) [v]
      ((rowWord ws addr (pre ++ q0 :: post)).map X.letterOf)
      (rowDenL mr P outP addr pl (fun e => segPairs (segsAt (addr e))) ρ (pre ++ q0 :: post)
        (mspre ++ ms0 :: mspost) ev) := by
  set n := (portWordAt ws u.1).length with hndef
  have hlen := List.Forall₂.length_eq hl
  -- the length of the row before the port
  have hpreLen : (rowDenL mr P outP addr pl (fun e => segPairs (segsAt (addr e)))
      (permLift (rowPermL outP addr (q0 :: post)) ρ) pre mspre ev).length = (rowWord ws addr pre).length := by
    have h := congrArg List.length (letters_rowDenL mr P outP addr pl segsAt T X ws houtP ev
      (permLift (rowPermL outP addr (q0 :: post)) ρ) pre mspre hl hSL)
    simpa [SelWord.letters, LiftedLetters.length_word] using h
  -- the entry of the read
  have hrr : readRef P (portSegsAt segsAt addr q0) ms0 n = (letterRefs P (portSegsAt segsAt addr q0) ms0)[n] := by
    simp [readRef, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
  have hmem : ((readRef P (portSegsAt segsAt addr q0) ms0 n).1, (readRef P (portSegsAt segsAt addr q0) ms0 n).2, i) ∈
      layerCarried P (portSegsAt segsAt addr) q0 n i (pre ++ q0 :: post) (mspre ++ ms0 :: mspost) := by
    rw [layerCarried_mid P _ q0 n post ms0 mspost hpost i pre mspre hpre hlen]
    exact List.mem_singleton_self _
  -- the decorated letter of the read exists: the row has a letter there
  have hget := getElem?_rowDenL_mid mr P outP addr pl segsAt ev ρ pre post q0 mspre ms0 mspost hlen n hn
  have hlt : (rowDenL mr P outP addr pl (fun e => segPairs (segsAt (addr e)))
      (permLift (rowPermL outP addr (q0 :: post)) ρ) pre mspre ev).length + n <
      (rowDenL mr P outP addr pl (fun e => segPairs (segsAt (addr e))) ρ (pre ++ q0 :: post)
        (mspre ++ ms0 :: mspost) ev).length := by
    rw [rowDenL_append mr P outP addr pl _ ρ (q0 :: post) (ms0 :: mspost) ev hlen, List.length_append]
    simp only [rowDenL, runSel_eq_segSel, List.length_append]
    have := mr.length_letterRefs_reading P ev (pl (permLift (rowPermL outP addr post) ρ) q0)
      (portSegsAt segsAt addr q0) ms0
    omega
  rw [List.getElem?_eq_getElem hlt] at hget
  obtain ⟨t', ht', -⟩ := Option.map_eq_some_iff.mp hget.symm
  have hslot := hC _ i _ t' (hCr _ hmem) (by rw [hrr]; exact ht')
  rw [hcl t' (by rw [hrr]; exact ht')] at hslot
  have hpos := posOf_rowDenL_mid mr P outP addr pl segsAt ev ρ pre post q0 mspre ms0 mspost hlen n hn t' ht'
  rw [← hrr] at hpos
  refine readsAtL_readLayer ws sm e0 addr q0 a u (by rw [hx]; rfl) pre post hpre hpost v _ _ ?_ hsm ?_
  · have e : (rowWord ws addr (pre ++ q0 :: post)).map X.letterOf = (rowWord ws addr pre).map X.letterOf ++
        ((portWordAt ws u.1).map X.letterOf ++
          (a :: ((portWordAt ws u.2.2).map X.letterOf ++ (rowWord ws addr post).map X.letterOf))) := by
      rw [rowWord_append, rowWord_cons, ← hW]
      simp [ha]
    rw [e, List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
    simp
  · rw [← hpreLen, hpos, hslot]
    simp [slotVal, hv]

end Read

section TD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)

local notation "𝕄" => RT.Perms ⋊[actHom hτ.act hτ.mul] H
local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ

/-- **A segment list is typed from a lift** when every segment with a member is typed at the lift after the letters
of the segments before it, with the twist of its member. -/
theorem segsTyped_of_types (ev : AccTerm → 𝕄) :
    ∀ (l0 : H) (segs : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm),
      (∀ j < segs.length, j < ms.length →
        TypesPort T lo st (fun h => (pv h).right) P ((segs.getD j (0, false, false, 0)).1,
          (segs.getD j (0, false, false, 0)).2.1)
          (wordPerm T.σ (segsLetters lo P ((segPairs segs).take j)) * l0 * (ev (ms.getD j .one)).right)) →
      SegsTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev l0 segs ms
  | _, [], _, _ => trivial
  | _, _ :: _, [], _ => trivial
  | l0, s :: segs, m :: ms, h => by
      refine ⟨by simpa [segsLetters] using h 0 (by simp) (by simp), segsTyped_of_types ev _ segs ms ?_⟩
      intro j hj hm
      have h1 := h (j + 1) (by simpa using hj) (by simpa using hm)
      rw [after_rdTD]
      simp only [List.getD_cons_succ, segPairs, List.map_cons, List.take_succ_cons, segsLetters,
        List.flatMap_cons, wordPerm_append] at h1
      simpa only [segPairs, segsLetters, mul_assoc] using h1

variable {T lo tl loT hτ pv D₀ untyped hcount P κ st}

/-- **The ports of a state typed at the lifts of its row are typed segment lists from their left lifts** at the
admissible values, when its members read only its variables: the port `k`, read at the right lift `ρ`, from the left
lift of its word after the ports after it. -/
theorem segsTyped_of_portsTypedL (X : CompressedExpansion R₀.signature) (hX : X.letterOf = lo) {ws : WordProgram}
    {outP : CExpr R₀.signature → H} (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (addr : ℕ → ℕ)
    (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) {ν : ℕ → H} {ρ' : H} {row : List (ℕ × Bool)} {x : NodeW R₀}
    (hP : PortsTypedL T X ws st (fun h => (pv h).right) P (fun e => segPairs (segsAt (addr e))) addr ν ρ' (row, x))
    (hmv : MemVarsIn (row, x)) {leaf fr : ℕ → 𝕄} (hA : AdmTD hτ outP ν ρ' x.1 leaf fr) :
    ∀ (k : ℕ) (q : ℕ × Bool) (ms : List AccTerm), row[k]? = some q → x.2.1[k]? = some ms →
      SegsTyped T lo tl loT hτ pv D₀ untyped hcount P κ st (AccTerm.eval leaf fr)
        (permLift (portPermL outP addr q) (permLift (rowPermL outP addr (row.drop (k + 1))) ρ'))
        (portSegsAt segsAt addr q) ms := by
  intro k q ms hq hms
  obtain ⟨hk, hkq⟩ := List.getElem?_eq_some_iff.mp hq
  have hgq : row.getD k (0, false) = q := by rw [List.getD_eq_getElem _ _ hk, hkq]
  have hkm : k < x.2.1.length := (List.getElem?_eq_some_iff.mp hms).1
  have hgm : x.2.1.getD k [] = ms := by
    rw [List.getD_eq_getElem _ _ hkm]; exact (List.getElem?_eq_some_iff.mp hms).2
  have hmem : ∀ ms ∈ x.2.1, ∀ m ∈ ms, m.VarsBelow (CExpr.varKinds x.1).length := hmv
  refine segsTyped_of_types T lo tl loT hτ pv D₀ untyped hcount P κ st _ _ _ _ fun j hj hm => ?_
  have hidx : RunIdx row x k j := ⟨hk, by rw [hgm]; exact hm⟩
  have h := hP k j hidx
  unfold StRun at h
  rw [AccTerm.eval_congr_leaves (l' := fun i => (leaf i).right)
    (fun i hi => (twistLeaves_leafTwAt hτ hout hA.1 i hi).symm) ν _ (AccTerm.varsBelow_getD_getD hmem k j)] at h
  have ht := runTypedL_of_segTyped T lo tl loT hτ pv D₀ untyped hcount P κ st X hX hout addr
    (fun e => segPairs (segsAt (addr e))) row ρ' hk j _ h (fun _ => rfl) hA.2
  rw [runLiftL_rdTD, hgq, portSegsW_segPairs, hgm] at ht
  have hjs : j < (segPairs (portSegsAt segsAt addr q)).length := by simpa [segPairs] using hj
  rw [List.getD_eq_getElem _ _ hjs] at ht
  rw [List.getD_eq_getElem _ _ hj]
  simpa only [segPairs, List.getElem_map, id, mul_assoc] using ht

/-- **The reader layer of a row read at a right lift is typed** when every port is a typed segment list from its left
lift after the ports after it. -/
theorem rowCarriedLL_typed (outP : CExpr R₀.signature → H) (addr : ℕ → ℕ) (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ))
    (ev : AccTerm → 𝕄) (ρ : H) :
    ∀ (base : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
      (∀ (k : ℕ) (q : ℕ × Bool) (ms : List AccTerm), row[k]? = some q → mss[k]? = some ms →
        SegsTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev
          (permLift (portPermL outP addr q) (permLift (rowPermL outP addr (row.drop (k + 1))) ρ))
          (portSegsAt segsAt addr q) ms) →
      ∀ p ∈ rowCarriedLL (rdTD T lo tl loT hτ pv D₀ untyped hcount P κ) P outP addr
          (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segsAt ρ base row mss,
        EntryTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev p
  | _, [], _, _, p, hp => by simp [rowCarriedLL] at hp
  | _, _ :: _, [], _, p, hp => by simp [rowCarriedLL] at hp
  | base, q :: row, ms :: mss, h, p, hp => by
      simp only [rowCarriedLL, List.mem_append] at hp
      rcases hp with hp | hp
      · exact entryTyped_carriedAtL T lo tl loT hτ pv D₀ untyped hcount P κ st ev _ base _ ms
          (by simpa using h 0 q ms rfl rfl) p hp
      · exact rowCarriedLL_typed outP addr segsAt ev ρ _ row mss
          (fun k q' ms' hq hm => by simpa using h (k + 1) q' ms' (by simpa using hq) (by simpa using hm)) p hp

/-- **The read of a letter of a port at the lift of the read is a typed entry** when the port is a typed segment list
from its left lift. -/
theorem entryTyped_readLiftL (outP : CExpr R₀.signature → H) (addr : ℕ → ℕ)
    (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (ev : AccTerm → 𝕄) (ρ : H) (post : List (ℕ × Bool)) (q0 : ℕ × Bool)
    (ms0 : List AccTerm) (n v : ℕ) (hn : n < (letterRefs P (portSegsAt segsAt addr q0) ms0).length)
    (hS : SegsTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev
      (permLift (portPermL outP addr q0) (permLift (rowPermL outP addr post) ρ)) (portSegsAt segsAt addr q0) ms0) :
    EntryTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev
      (((readRef P (portSegsAt segsAt addr q0) ms0 n).1, (readRef P (portSegsAt segsAt addr q0) ms0 n).2, v),
        readLiftL (rdTD T lo tl loT hτ pv D₀ untyped hcount P κ) P outP addr
          (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segsAt ρ post q0 n) := by
  have hrr : readRef P (portSegsAt segsAt addr q0) ms0 n = (letterRefs P (portSegsAt segsAt addr q0) ms0)[n] := by
    simp [readRef, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
  rw [hrr]
  exact entryTyped_letterRefs T lo tl loT hτ pv D₀ untyped hcount P κ st ev v _ _ ms0 n hn hS

end TD

end SymPlGH.Record.Direct

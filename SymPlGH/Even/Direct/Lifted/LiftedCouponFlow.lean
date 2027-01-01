module

public import SymPlGH.Even.Direct.Lifted.LiftedCouponSlots
public import SymPlGH.Even.Direct.Lifted.LiftedElimCarriedTD

/-!
# A coupon node reads the slots of its row at the lifts

Lemma 14.34, read at the typed datum at the lifts (Lemmas 14.34 and 14.37).

A coupon node with no input whose output is the word of its row has one variable per letter of its output after the
occurrence and one variable per read layer (`nVars_withReads_one`), and the carried positions of each read layer lie
among the carried positions of its reads at the base of the layer (`mem_readsCarried_layer`). When its ports are typed
segment lists from their left lifts at a right lift, at a reading of its variables whose carried positions hold at the
typed datum, the tuple after the occurrence variable holds the slots of the row read at the lifts and every read layer
reads its letter at the position of the row there (`couponFlowL_td`): the carried positions read their slots at the
carried lifts `tdCl` (`carriedSlotsL_td`), which read the slots of the lifts of their letters (`slotLinks_tdCl`,
`rowCarriedLL_typed`, `entryTyped_readLiftL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Blocks

/-- Blocks of one entry each, indexed by a list without repetitions. -/
theorem flatMap_take_one_drop_idxOf {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (fl : List α) (z : List β), fl.Nodup → z.length = fl.length →
      fl.flatMap (fun a => (z.drop (fl.idxOf a)).take 1) = z
  | [], z, _, hz => by simpa using (List.length_eq_zero_iff.mp hz).symm
  | a :: fl, [], _, hz => by simp at hz
  | a :: fl, b :: z, hnd, hz => by
      obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons, List.idxOf_cons_self, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.singleton_append, List.cons.injEq, true_and]
      have e : (fl.flatMap fun x => ((b :: z).drop ((a :: fl).idxOf x)).take 1) =
          fl.flatMap fun x => (z.drop (fl.idxOf x)).take 1 := by
        refine List.flatMap_congr fun x hx => ?_
        have hxa : x ≠ a := fun h => ha (h ▸ hx)
        rw [List.idxOf_cons_ne _ (Ne.symm hxa), List.drop_succ_cons]
      rw [e]
      exact flatMap_take_one_drop_idxOf fl z hnd' (by simpa using hz)

end Blocks

section Reads

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (P : DecoProgram)
  (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (ws : WordProgram) (letter : ℕ × Bool → Fin R₀.letters)
  (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm))

/-- **A node with its reads has one variable per read layer** when every read port occurs once in the row. -/
theorem nVars_withReads_one (hcount : ∀ q ∈ row, row.count q = 1) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R₀.signature),
      nVars (withReads letter endOf e0 addr row pieces c) =
        nVars c + (pieces.filter fun st => decide (readPort endOf st ∈ row)).length
  | [], c => rfl
  | st :: rest, c => by
      by_cases h : readPort endOf st ∈ row
      · have e : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
            (.comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row)) := by
          simp [withReads, h]
        rw [e, nVars_withReads_one hcount rest, List.filter_cons_of_pos (by simpa using h), List.length_cons]
        have hl : nVars (readLayer (S := R₀.signature) e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) =
            1 := by
          unfold readPieceOf
          rw [nVars_readLayer_count]
          exact hcount _ h
        simp only [nVars, CExpr.varKinds, List.length_append] at hl ⊢
        omega
      · have e : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest c := by
          simp [withReads, h]
        rw [e, nVars_withReads_one hcount rest, List.filter_cons_of_neg (by simpa using h)]

/-- **The carried positions of a read layer are carried positions of the reads** of the node, at the base of the
layer: the variables of the node before it and one per earlier read layer. -/
theorem mem_readsCarried_layer (hcount : ∀ q ∈ row, row.count q = 1) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R₀.signature) (st : StrandStart × (ℕ × ℕ × ℕ)),
      st ∈ pieces → readPort endOf st ∈ row → (pieces.filter fun st => decide (readPort endOf st ∈ row)).Nodup →
      ∀ e ∈ layerCarried P segsQ (readPort endOf st) (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length
          (nVars c + (pieces.filter fun st => decide (readPort endOf st ∈ row)).idxOf st) row mss,
        e ∈ readsCarried P segsQ ws letter endOf e0 addr row mss pieces c
  | [], _, _, hst, _, _, _, _ => absurd hst List.not_mem_nil
  | st' :: rest, c, st, hst, hin, hnd, e, he => by
      by_cases h' : readPort endOf st' ∈ row
      · rw [List.filter_cons_of_pos (by simpa using h')] at hnd he
        simp only [readsCarried, h', ↓reduceIte, List.mem_append]
        by_cases hs : st = st'
        · subst hs
          left
          simpa using he
        · right
          have hst' : st ∈ rest := (List.mem_cons.mp hst).resolve_left hs
          rw [List.idxOf_cons_ne _ (Ne.symm hs)] at he
          refine mem_readsCarried_layer hcount rest _ st hst' hin (List.nodup_cons.mp hnd).2 e ?_
          have hl : nVars (readLayer (S := R₀.signature) e0 addr (readPort endOf st') (readPieceOf letter endOf st')
              row) = 1 := by
            unfold readPieceOf
            rw [nVars_readLayer_count]
            exact hcount _ h'
          have e2 : nVars (CExpr.comp c (readLayer e0 addr (readPort endOf st') (readPieceOf letter endOf st') row)) =
              nVars c + 1 := by
            simp only [nVars, CExpr.varKinds, List.length_append] at hl ⊢
            omega
          rw [e2]
          simpa [Nat.add_assoc, Nat.add_comm 1] using he
      · rw [List.filter_cons_of_neg (by simpa using h')] at hnd he
        simp only [readsCarried, h', ↓reduceIte]
        have hs : st ≠ st' := fun e => h' (e ▸ hin)
        exact mem_readsCarried_layer hcount rest c st ((List.mem_cons.mp hst).resolve_left hs) hin hnd e he

end Reads

section TD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d)

local notation "𝕄" => RT.Perms ⋊[actHom hτ.act hτ.mul] H
local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ

include hr in
/-- **A coupon node reads the slots of its row at a right lift** (Lemmas 14.34 and 14.37): a coupon with no input whose
output is the word of its row, its ports occurring once and its start pieces at most once each, every port a typed
segment list from its left lift with the typed word of its letters there, at a reading of its variables whose carried
positions hold at the typed datum: the tuple after the occurrence variable holds the slots of the row read at the lifts,
and the read layer of every start piece reads its letter at the position of the row (the slot part of
`stateOK_couponL`). -/
theorem couponFlowL_td (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) (X : CompressedExpansion R₀.signature)
    {ws : WordProgram} {outP : CExpr R₀.signature → H}
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (addr : ℕ → ℕ)
    (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (rd : ℕ × Bool → List Bool) (row : List (ℕ × Bool))
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ)
    (k : Fin R₀.signature.coupons) (hin : R₀.signature.input k = [])
    (houtk : R₀.signature.output k = (rowWord ws addr row).map X.letterOf) (hnd : row.Nodup)
    (hpnd : (pieces.filter fun st => decide (readPort endOf st ∈ row)).Nodup)
    (hpieces : ∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st)
    (sm : Fin R₀.letters → Bool) (hsm : ∀ a ∈ R₀.signature.output k, sm a = false) (ρ : H) (leaf fr : ℕ → 𝕄) (y : List
    (Fin d))
    (hSL : ∀ q ∈ row, ∀ (lam : H) (ms : List AccTerm), (portSegsAt segsAt addr q).length = ms.length →
      SelWord.letters ((𝓡).den P ((permLift (portPermL outP addr q) lam : H))
        ((segSel (R := R₀) (portSegsAt segsAt addr q) ms).map (AccTerm.eval leaf fr))) =
        T.word ((portWordAt ws (portAt addr q)).map X.letterOf) (permLift (portPermL outP addr q) lam))
    (hT : ∀ (kk : ℕ) (q : ℕ × Bool) (ms : List AccTerm), row[kk]? = some q →
      (couponMembers segsAt addr rd row)[kk]? = some ms →
      SegsTyped T lo tl loT hτ pv D₀ untyped hcount P κ st (AccTerm.eval leaf fr)
        (permLift (portPermL outP addr q) (permLift (rowPermL outP addr (row.drop (kk + 1))) ρ))
        (portSegsAt segsAt addr q) ms)
    (hR : VarReadsL outP (VarReadTD hτ code) ρ leaf (withReads letter endOf e0 addr row pieces (occExpr k)) y)
    (hC : ∀ e ∈ carriedAt P 1 (row.flatMap (portSegsAt segsAt addr)) (couponMembers segsAt addr rd row).flatten ++
        readsCarried P (portSegsAt segsAt addr) ws letter endOf e0 addr row (couponMembers segsAt addr rd row) pieces
          (occExpr k),
      VarCarriedL (d := d) outP (SlotAtTD T lo hτ pv D₀ P st d) ρ
        (withReads letter endOf e0 addr row pieces (occExpr k)) y e.2.1 e.2.2 (e.1.eval leaf fr)) :
    ∃ (yk : Fin d) (yo : List (Fin d)) (Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d)),
      y = (yk :: yo) ++ (pieces.filter fun st => decide (readPort endOf st ∈ row)).flatMap Y ∧
      SlotsOf (ls := R₀.signature.output k) yo
        (rowDenL 𝓡 P outP addr (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H))
          (fun e => segPairs (segsAt (addr e))) ρ row (couponMembers segsAt addr rd row) (AccTerm.eval leaf fr)) ∧
      ∀ st ∈ pieces, readPort endOf st ∈ row →
        (Y st).length =
          nVars (readLayer (S := R₀.signature) e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) ∧
        ReadsAtL ws sm (readLayer (S := R₀.signature) e0 addr (readPort endOf st) (readPieceOf letter endOf st) row)
          (Y st) (R₀.signature.output k)
          (rowDenL 𝓡 P outP addr (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H))
            (fun e => segPairs (segsAt (addr e))) ρ row (couponMembers segsAt addr rd row) (AccTerm.eval leaf fr)) := by
  set fl := pieces.filter fun st => decide (readPort endOf st ∈ row) with hfl
  set mss := couponMembers segsAt addr rd row with hmss
  set n := (R₀.signature.output k).length with hn
  have hcnt : ∀ q ∈ row, row.count q = 1 := fun q hq => List.count_eq_one_of_mem hnd hq
  have hnv0 : nVars (occExpr (S := R₀.signature) k) = 1 + n := by
    simp [occExpr, nVars, CExpr.varKinds, hin]
    omega
  have hylen : y.length = 1 + n + fl.length := by
    rw [hR.1, nVars_withReads_one _ _ _ _ _ hcnt, hnv0]
  have hl : List.Forall₂ (fun q ms => (portSegsAt segsAt addr q).length = ms.length) row mss :=
    (forall₂_couponMembers segsAt addr rd row).imp fun {_ _} h => h.symm
  have hCS := carriedSlotsL_td (d := d) (hcount := hcount) I outP
  -- the slots of the row
  have hlink := slotLinks_tdCl T lo tl loT hτ pv D₀ untyped hcount P κ st I (AccTerm.eval leaf fr)
    (rowCarriedLL 𝓡 P outP addr (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segsAt
      ρ 1 row mss) (rowCarriedLL_typed outP addr segsAt (AccTerm.eval leaf fr) ρ 1 row mss hT)
  have hy := rowSlots_of_carried 𝓡 P outP addr
    (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segsAt (AccTerm.eval leaf fr) ρ y 1
    row mss hl (fun t g => (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ t g : H))
    (fun t i g => VarCarriedL (d := d) outP (SlotAtTD T lo hτ pv D₀ P st d) ρ
      (withReads letter endOf e0 addr row pieces (occExpr k)) y t i g)
    (fun t i g u h hu => hCS ρ _ y t i g u h hu) (fun e he => hC e (List.mem_append_left _ he))
    (fun p hp t' ht' => hlink p hp t' ht')
  have hletters := letters_rowDenL 𝓡 P outP addr
    (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segsAt T X ws hout
    (AccTerm.eval leaf fr) ρ row mss hl hSL
  have hrlen : (rowDenL 𝓡 P outP addr (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H))
      (fun e => segPairs (segsAt (addr e))) ρ row mss (AccTerm.eval leaf fr)).length = n := by
    have h := congrArg List.length hletters
    simp only [SelWord.letters, List.length_map, LiftedLetters.length_word] at h
    rw [h, hn, houtk, List.length_map]
  have hSO := slotsOf_rowDenL 𝓡 P outP addr
    (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segsAt T hreaders hr X ws hout
    (AccTerm.eval leaf fr) ρ y 1 row mss _ houtk hl hSL (by rw [hrlen, hylen]; omega) hy
  rw [hrlen] at hSO
  obtain ⟨a0, y', rfl⟩ : ∃ a0 y', y = a0 :: y' := List.exists_cons_of_length_pos (by omega)
  have hy'len : (y'.drop n).length = fl.length := by
    simp only [List.length_drop]
    simp only [List.length_cons] at hylen
    omega
  refine ⟨a0, y'.take n, fun st => ((y'.drop n).drop (fl.idxOf st)).take 1, ?_, ?_, ?_⟩
  · rw [flatMap_take_one_drop_idxOf fl (y'.drop n) hpnd hy'len, List.cons_append, List.take_append_drop]
  · simpa only [List.drop_one, List.tail_cons] using hSO
  · intro sp hst hin'
    beta_reduce
    have hstf : sp ∈ fl := List.mem_filter.mpr ⟨hst, by simpa using hin'⟩
    have hidx : fl.idxOf sp < fl.length := List.idxOf_lt_length_of_mem hstf
    -- the layer has one variable
    have hlay1 : nVars (readLayer (S := R₀.signature) e0 addr (readPort endOf sp) (readPieceOf letter endOf sp) row)
        = 1 := by
      unfold readPieceOf
      rw [nVars_readLayer_count]
      exact hcnt _ hin'
    -- the variable of the layer
    have hilt : fl.idxOf sp < (y'.drop n).length := by rw [hy'len]; exact hidx
    have hY1 : ((y'.drop n).drop (fl.idxOf sp)).take 1 = [(y'.drop n)[fl.idxOf sp]] := by
      rw [List.drop_eq_getElem_cons hilt, List.take_succ_cons, List.take_zero]
    refine ⟨by rw [hY1, hlay1]; rfl, ?_⟩
    rw [hY1]
    -- the row around the port
    obtain ⟨pre, post, hrow⟩ := List.append_of_mem hin'
    have hnd' : (pre ++ (readPort endOf sp) :: post).Nodup := hrow ▸ hnd
    have hpre : (readPort endOf sp) ∉ pre := fun h => (List.nodup_append.mp hnd').2.2 (readPort endOf sp) h (readPort
        endOf sp) List.mem_cons_self rfl
    have hpost : (readPort endOf sp) ∉ post := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1
    have hlen := List.Forall₂.length_eq hl
    have hplt : pre.length < mss.length := by rw [← hlen, hrow]; simp
    set mspre := mss.take pre.length with hmspre
    set ms0 := mss[pre.length] with hms0
    set mspost := mss.drop (pre.length + 1) with hmspost
    have hmsseq : mss = mspre ++ ms0 :: mspost := by
      rw [hmspre, hms0, hmspost, ← List.drop_eq_getElem_cons hplt, List.take_append_drop]
    have hlpre : List.Forall₂ (fun q ms => (portSegsAt segsAt addr q).length = ms.length) pre mspre := by
      have h := List.forall₂_take pre.length hl
      rwa [hrow, List.take_left' rfl] at h
    have hl0 : (portSegsAt segsAt addr (readPort endOf sp)).length = ms0.length := by
      have h := List.forall₂_drop pre.length hl
      rw [hrow, List.drop_left' rfl, List.drop_eq_getElem_cons hplt] at h
      exact (List.forall₂_cons.mp h).1
    -- the cut of the read
    obtain ⟨x, hx, ha, hW⟩ := hpieces sp hst hin'
    -- the lengths of the port
    have hn0 : (portWordAt ws (readPorts sp.2 (endOf sp.2.2.1)).1).length < (letterRefs P (portSegsAt segsAt addr
        (readPort endOf sp)) ms0).length := by
      have h1 := hSL (readPort endOf sp) hin' (permLift (rowPermL outP addr post) ρ) ms0 hl0
      have h2 := congrArg List.length h1
      simp only [SelWord.letters, List.length_map, LiftedLetters.length_word] at h2
      rw [(𝓡).length_letterRefs_reading P (AccTerm.eval leaf fr) ((permLift (portPermL outP addr (readPort endOf sp))
        (permLift (rowPermL outP addr post) ρ) : H)) (portSegsAt segsAt addr (readPort endOf sp)) ms0, h2, ← hW]
      simp
    -- the index of the read variable
    set i := 1 + n + fl.idxOf sp with hi
    have hb : n + fl.idxOf sp < y'.length := by
      have := hilt
      simp only [List.length_drop] at this
      omega
    have hvi : (a0 :: y')[i]? = some ((y'.drop n)[fl.idxOf sp]) := by
      rw [hi, show 1 + n + fl.idxOf sp = (n + fl.idxOf sp) + 1 by omega, List.getElem?_cons_succ,
        List.getElem_drop, List.getElem?_eq_getElem hb]
    -- the carried positions of the layer
    have hCr : ∀ e ∈ layerCarried P (portSegsAt segsAt addr) (readPort endOf sp) (portWordAt ws (readPorts sp.2
        (endOf sp.2.2.1)).1).length i (pre ++ (readPort endOf sp) :: post)
        (mspre ++ ms0 :: mspost),
        VarCarriedL (d := d) outP (SlotAtTD T lo hτ pv D₀ P st d) ρ
          (withReads letter endOf e0 addr row pieces (occExpr k)) (a0 :: y') e.2.1 e.2.2 (e.1.eval leaf fr) := by
      intro e he
      rw [← hrow, ← hmsseq] at he
      refine hC e (List.mem_append_right _ ?_)
      refine mem_readsCarried_layer P (portSegsAt segsAt addr) ws letter endOf e0 addr row mss hcnt pieces _ sp hst
        hin' hpnd e ?_
      rw [hnv0]
      exact he
    -- the slot links at the read
    have hS0 := hT pre.length (readPort endOf sp) ms0 (by rw [hrow]; simp) (List.getElem?_eq_getElem hplt)
    have hdrop : (pre ++ readPort endOf sp :: post).drop (pre.length + 1) = post := by simp
    rw [hrow, hdrop] at hS0
    have hlinkR := slotLinks_tdCl T lo tl loT hτ pv D₀ untyped hcount P κ st I (AccTerm.eval leaf fr)
      [(((readRef P (portSegsAt segsAt addr (readPort endOf sp)) ms0 (portWordAt ws (readPorts sp.2 (endOf
          sp.2.2.1)).1).length).1,
        (readRef P (portSegsAt segsAt addr (readPort endOf sp)) ms0 (portWordAt ws (readPorts sp.2 (endOf
            sp.2.2.1)).1).length).2, i),
        readLiftL 𝓡 P outP addr (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segsAt
          ρ post (readPort endOf sp) (portWordAt ws (readPorts sp.2 (endOf sp.2.2.1)).1).length)]
      (fun p hp => by
        rw [List.mem_singleton] at hp
        subst hp
        exact entryTyped_readLiftL outP addr segsAt (AccTerm.eval leaf fr) ρ post (readPort endOf sp) ms0 _ i hn0 hS0)
    have hR' := readsAtL_layer_of_slot 𝓡 P outP addr
      (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segsAt (AccTerm.eval leaf fr) ρ T
      X ws hout sm e0 (readPort endOf sp) _ (readPorts sp.2 (endOf sp.2.2.1)) x hx ha.symm
      (hsm _ (by
        rw [ha, houtk]
        exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_, hin', by rw [← hW]; simp⟩))) hW pre post hpre
          hpost mspre ms0 mspost hlpre
      (fun q hq => hSL q (hrow ▸ List.mem_append_left _ hq)) hn0 (a0 :: y') i _ hvi
      (fun t g => (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ t g : H))
      (fun t j g => VarCarriedL (d := d) outP (SlotAtTD T lo hτ pv D₀ P st d) ρ
        (withReads letter endOf e0 addr row pieces (occExpr k)) (a0 :: y') t j g)
      (fun t j g w h hw => hCS ρ _ _ t j g w h hw) hCr
      (fun w hw => hlinkR _ List.mem_cons_self w hw)
    rw [← hrow, ← hmsseq, ← houtk] at hR'
    exact hR'

end TD

end SymPlGH.Record.Direct

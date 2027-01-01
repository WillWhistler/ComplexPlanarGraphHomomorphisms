module

public import SymPlGH.Even.Direct.Lifted.LiftedCouponFlow

/-!
# The reads of a node read the positions of its row at the lifts

Lemma 14.34, read at the typed datum at the lifts (Lemmas 14.34 and 14.37).

A node with its reads has, after the variables of its expression, one variable per read layer
(`nVars_withReads_one`), and the carried positions of each read layer lie among the carried positions of its reads
(`mem_readsCarried_layer`). When its ports are typed segment lists from their left lifts at a right lift and its read
letters are unsummed, at a reading of its variables whose carried positions of the reads hold at the typed datum, the
tuple splits after the variables of its expression into one variable per read layer, and every read layer reads its
letter at the position of the row there (`nodeReadsL_td`): the carried position of the read holds the slot of the
lift of the read (`slotLinks_tdCl`, `entryTyped_readLiftL`, `readsAtL_layer_of_slot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section TD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)
  {d : ℕ} (code : RT.Perms ↪ Fin d)

local notation "𝕄" => RT.Perms ⋊[actHom hτ.act hτ.mul] H
local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ

/-- **The reads of a node read the positions of its row at a right lift** (Lemma 14.34): at a node with expression `c`
and its reads, its ports occurring once and its start pieces at most once each, every port a typed segment list from its
left lift at its members with the typed word of its letters there, its row letters unsummed, at a reading of its
variables whose carried positions of the reads hold at the typed datum: the tuple is the variables of `c` followed by
one block per read layer, and the read layer of every start piece reads its letter at the position of the row (the read
part of `stateOK_ownerFL`). -/
theorem nodeReadsL_td (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) (X : CompressedExpansion R₀.signature)
    {ws : WordProgram} {outP : CExpr R₀.signature → H}
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (addr : ℕ → ℕ)
    (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (row : List (ℕ × Bool))
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ)
    (c : CExpr R₀.signature) (mss : List (List AccTerm))
    (hl : List.Forall₂ (fun q ms => (portSegsAt segsAt addr q).length = ms.length) row mss) (hnd : row.Nodup)
    (hpnd : (pieces.filter fun st => decide (readPort endOf st ∈ row)).Nodup)
    (hpieces : ∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st)
    (sm : Fin R₀.letters → Bool) (hsm : ∀ a ∈ (rowWord ws addr row).map X.letterOf, sm a = false) (ρ : H)
    (leaf fr : ℕ → 𝕄) (y : List (Fin d))
    (hSL : ∀ q ∈ row, ∀ (lam : H) (ms : List AccTerm), (portSegsAt segsAt addr q).length = ms.length →
      SelWord.letters ((𝓡).den P ((permLift (portPermL outP addr q) lam : H))
        ((segSel (R := R₀) (portSegsAt segsAt addr q) ms).map (AccTerm.eval leaf fr))) =
        T.word ((portWordAt ws (portAt addr q)).map X.letterOf) (permLift (portPermL outP addr q) lam))
    (hT : ∀ (kk : ℕ) (q : ℕ × Bool) (ms : List AccTerm), row[kk]? = some q → mss[kk]? = some ms →
      SegsTyped T lo tl loT hτ pv D₀ untyped hcount P κ st (AccTerm.eval leaf fr)
        (permLift (portPermL outP addr q) (permLift (rowPermL outP addr (row.drop (kk + 1))) ρ))
        (portSegsAt segsAt addr q) ms)
    (hR : VarReadsL outP (VarReadTD hτ code) ρ leaf (withReads letter endOf e0 addr row pieces c) y)
    (hC : ∀ e ∈ readsCarried P (portSegsAt segsAt addr) ws letter endOf e0 addr row mss pieces c,
      VarCarriedL (d := d) outP (SlotAtTD T lo hτ pv D₀ P st d) ρ
        (withReads letter endOf e0 addr row pieces c) y e.2.1 e.2.2 (e.1.eval leaf fr)) :
    ∃ Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d),
      y = y.take (nVars c) ++ (pieces.filter fun st => decide (readPort endOf st ∈ row)).flatMap Y ∧
      ∀ st ∈ pieces, readPort endOf st ∈ row →
        (Y st).length =
          nVars (readLayer (S := R₀.signature) e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) ∧
        ReadsAtL ws sm (readLayer (S := R₀.signature) e0 addr (readPort endOf st) (readPieceOf letter endOf st) row)
          (Y st) ((rowWord ws addr row).map X.letterOf)
          (rowDenL 𝓡 P outP addr (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H))
            (fun e => segPairs (segsAt (addr e))) ρ row mss (AccTerm.eval leaf fr)) := by
  set fl := pieces.filter fun st => decide (readPort endOf st ∈ row) with hfl
  set n := nVars c with hn
  have hcnt : ∀ q ∈ row, row.count q = 1 := fun q hq => List.count_eq_one_of_mem hnd hq
  have hylen : y.length = n + fl.length := by
    rw [hR.1, nVars_withReads_one _ _ _ _ _ hcnt]
  have hCS := carriedSlotsL_td (d := d) (hcount := hcount) I outP
  have hy'len : (y.drop n).length = fl.length := by
    simp only [List.length_drop]
    omega
  refine ⟨fun st => ((y.drop n).drop (fl.idxOf st)).take 1, ?_, ?_⟩
  · rw [flatMap_take_one_drop_idxOf fl (y.drop n) hpnd hy'len, List.take_append_drop]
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
    have hilt : fl.idxOf sp < (y.drop n).length := by rw [hy'len]; exact hidx
    have hY1 : ((y.drop n).drop (fl.idxOf sp)).take 1 = [(y.drop n)[fl.idxOf sp]] := by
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
    set i := n + fl.idxOf sp with hi
    have hb : n + fl.idxOf sp < y.length := by
      have := hilt
      simp only [List.length_drop] at this
      omega
    have hvi : y[i]? = some ((y.drop n)[fl.idxOf sp]) := by
      rw [hi, List.getElem_drop, List.getElem?_eq_getElem hb]
    -- the carried positions of the layer
    have hCr : ∀ e ∈ layerCarried P (portSegsAt segsAt addr) (readPort endOf sp) (portWordAt ws (readPorts sp.2
        (endOf sp.2.2.1)).1).length i (pre ++ (readPort endOf sp) :: post)
        (mspre ++ ms0 :: mspost),
        VarCarriedL (d := d) outP (SlotAtTD T lo hτ pv D₀ P st d) ρ
          (withReads letter endOf e0 addr row pieces c) y e.2.1 e.2.2 (e.1.eval leaf fr) := by
      intro e he
      rw [← hrow, ← hmsseq] at he
      exact hC e (mem_readsCarried_layer P (portSegsAt segsAt addr) ws letter endOf e0 addr row mss hcnt pieces _ sp
        hst hin' hpnd e he)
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
        rw [ha]
        exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_, hin', by rw [← hW]; simp⟩))) hW pre post hpre
          hpost mspre ms0 mspost hlpre
      (fun q hq => hSL q (hrow ▸ List.mem_append_left _ hq)) hn0 y i _ hvi
      (fun t g => (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ t g : H))
      (fun t j g => VarCarriedL (d := d) outP (SlotAtTD T lo hτ pv D₀ P st d) ρ
        (withReads letter endOf e0 addr row pieces c) y t j g)
      (fun t j g w h hw => hCS ρ _ _ t j g w h hw) hCr
      (fun w hw => hlinkR _ List.mem_cons_self w hw)
    rw [← hrow, ← hmsseq] at hR'
    exact hR'

end TD

end SymPlGH.Record.Direct

module

public import SymPlGH.Even.Direct.Lifted.LiftedOwnerRowTD

/-!
# The readers of the pieces of a table read the positions of its sides at the lifts

Lemma 14.34, read at the lifts.

The readers of the fresh pieces of a word read their letters at the positions of a selected word
(`readsAtL_freshPieces`) when the variable of every fresh piece holds the position at the offset of the piece, the
pieces read being one letter each and read off the summed letters: a fresh piece reads its one letter
(`readsAtL_freshPiece`), the other pieces read nothing, and the side by side readers split the tuple, the letters and
the word at the lengths of the pieces. At a side of a table whose fresh pieces lie at the offsets of its fresh segments
of one letter, the variables of the readers holding the slots of the carried positions at their lifts are the positions
of the side (`readsAtL_freshSide`). So the readers of every table of list `1` of a recipe in
order read the positions of its source and its target (`tableReadsL_td`, `atAtomsL_tableReadsL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Pieces

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {d : ℕ} (ws : WordProgram)
  (sm : Fin R₀.letters → Bool) (X : CompressedExpansion R₀.signature) (rl : Letter → Fin R₀.letters)

/-- **The reader of one piece reads its letter at the position of a selected word**: nothing at a piece that is not
fresh, its one letter, unsummed, at the position `0` held by its variable at a fresh piece. -/
theorem readsAtL_freshPiece (hrl : ∀ a, rl a = X.letterOf a) (b : Bool) (c : ℕ)
    (hone : b = true → (ws.word c).length = 1) (y : List (Fin d)) (A : SelWord RT)
    (hpos : b = true → y[0]?.map Fin.val = some (RT.posOf A 0))
    (hsm : CExpr.ReadsUnsummed X ws sm (freshPiece (S := R₀.signature) rl ws b c)) :
    ReadsAtL ws sm (freshPiece (S := R₀.signature) rl ws b c) y ((ws.word c).map X.letterOf) A := by
  cases b with
  | false => simp [freshPiece, ReadsAtL]
  | true =>
      obtain ⟨x, hx⟩ : ∃ x, ws.word c = [x] := List.length_eq_one_iff.mp (hone rfl)
      have ha : rl ((ws.word c).headD (0, false)) = X.letterOf x := by rw [hx, hrl]; rfl
      simp only [freshPiece, ↓reduceIte, ReadsAtL]
      refine ⟨trivial, ?_, ?_, ?_⟩
      · rw [ha, hx]
        rfl
      · have h : sm (rl ((ws.word c).headD (0, false))) = false := hsm.2.1
        rw [ha] at h ⊢
        exact h
      · have h0 : nVars (CExpr.identity (S := R₀.signature) (c, false)) = 0 := by simp [nVars, CExpr.varKinds]
        rw [h0, List.drop_zero, List.head?_eq_getElem?]
        exact hpos rfl

/-- **The readers of the fresh pieces read their letters at the positions of a selected word**
(Section 12): when every fresh piece is one letter, the tuple has one variable per fresh piece holding the position at
the offset of the piece, and the letters there are unsummed. -/
theorem readsAtL_freshPieces (hrl : ∀ a, rl a = X.letterOf a) :
    ∀ (fl : List Bool) (ps : List ℕ) (r : CExpr R₀.signature), fl.length = ps.length →
      tensorList (List.zipWith (freshPiece rl ws) fl ps) = some r →
      (∀ (j c : ℕ), ps[j]? = some c → fl.getD j false = true → (ws.word c).length = 1) →
      ∀ (y : List (Fin d)) (A : SelWord RT),
        y.length = (freshOffsets (ps.map fun c => (ws.word c).length) fl 0).length →
        (∀ (i k : ℕ), (freshOffsets (ps.map fun c => (ws.word c).length) fl 0)[i]? = some k →
          y[i]?.map Fin.val = some (RT.posOf A k)) →
        CExpr.ReadsUnsummed X ws sm r →
        ReadsAtL ws sm r y ((ps.flatMap ws.word).map X.letterOf) A
  | [], [], _, _, h, _, _, _, _, _, _ => by simp [tensorList] at h
  | [], _ :: _, _, hl, _, _, _, _, _, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _, _, _, _, _, _ => by simp at hl
  | [b], [c], r, _, h, hone, y, A, _, hpos, hsm => by
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, tensorList, Option.some.injEq] at h
      subst h
      have hfo : freshOffsets ([c].map fun c => (ws.word c).length) [b] 0 = if b then [0] else [] := by
        cases b <;> rfl
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine readsAtL_freshPiece ws sm X rl hrl b c (fun hb => hone 0 c rfl (by simp [hb])) y A
        (fun hb => hpos 0 0 (by rw [hfo, hb]; rfl)) hsm
  | [_], _ :: _ :: _, _, hl, _, _, _, _, _, _, _ => by simp at hl
  | _ :: _ :: _, [_], _, hl, _, _, _, _, _, _, _ => by simp at hl
  | b :: b' :: fl, c :: c' :: ps, r, hl, h, hone, y, A, hy, hpos, hsm => by
      simp only [List.zipWith_cons_cons] at h
      unfold tensorList at h
      cases hr' : tensorList (freshPiece rl ws b' c' :: List.zipWith (freshPiece rl ws) fl ps) with
      | none => rw [hr'] at h; simp at h
      | some r' =>
          rw [hr'] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          set m := (ws.word c).length with hm
          set O' := freshOffsets ((c' :: ps).map fun c => (ws.word c).length) (b' :: fl) 0 with hO'
          have hO : freshOffsets ((c :: c' :: ps).map fun c => (ws.word c).length) (b :: b' :: fl) 0 =
              (if b then [0] else []) ++ O'.map (· + m) := by
            rw [List.map_cons, freshOffsets_cons]
          have hlen0 : (if b then [0] else ([] : List ℕ)).length = (if b then 1 else 0) := by cases b <;> rfl
          have hnf : nVars (freshPiece (S := R₀.signature) rl ws b c) = (if b then 1 else 0) :=
            nVars_freshPiece rl ws b c
          have hin : inLen ws (freshPiece (S := R₀.signature) rl ws b c) = m := inLen_freshPiece ws rl b c
          have hu : ((c :: c' :: ps).flatMap ws.word).map X.letterOf =
              (ws.word c).map X.letterOf ++ ((c' :: ps).flatMap ws.word).map X.letterOf := by
            simp only [List.flatMap_cons, List.map_append]
          have hum : ((ws.word c).map X.letterOf).length = m := by simp [hm]
          have hylen : y.length = (if b then 1 else 0) + O'.length := by
            rw [hy, hO, List.length_append, List.length_map, hlen0]
          simp only [ReadsAtL]
          rw [hnf, hin, hu, List.take_left' hum, List.drop_left' hum]
          refine ⟨?_, ?_⟩
          · -- the first piece
            refine readsAtL_freshPiece ws sm X rl hrl b c (fun hb => hone 0 c rfl (by simp [hb])) _ _
              (fun hb => ?_) hsm.1
            · have h0 := hpos 0 0 (by rw [hO, hb]; rfl)
              have hm1 : 0 < m := by rw [hm, hone 0 c rfl (by simp [hb])]; omega
              have hn1 : 0 < (if b then 1 else 0) := by simp [hb]
              rw [List.getElem?_take_of_lt hn1, h0]
              simp only [RecordDatum.posOf, List.getElem?_take_of_lt hm1]
          · -- the other pieces
            refine readsAtL_freshPieces hrl (b' :: fl) (c' :: ps) r' (by simpa using hl)
              (by simp only [List.zipWith_cons_cons]; exact hr') (fun j c'' hj hf => hone (j + 1) c'' hj hf)
              _ _ (by rw [List.length_drop, hylen, Nat.add_sub_cancel_left]) (fun i k hik => ?_) hsm.2
            · have hfull : (freshOffsets ((c :: c' :: ps).map fun c => (ws.word c).length) (b :: b' :: fl) 0)[
                  (if b then 1 else 0) + i]? = some (k + m) := by
                rw [hO, List.getElem?_append_right (by rw [hlen0]; omega), hlen0, Nat.add_sub_cancel_left,
                  List.getElem?_map, hik]
                rfl
              have h1 := hpos ((if b then 1 else 0) + i) (k + m) hfull
              rw [List.getElem?_drop, h1]
              simp only [RecordDatum.posOf, List.getElem?_drop, Nat.add_comm m k]

end Pieces

section Side

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} (rd : MemberReading R₀ RT) (P : DecoProgram)
  {d : ℕ} (ws : WordProgram) (sm : Fin R₀.letters → Bool) (X : CompressedExpansion R₀.signature)
  (rl : Letter → Fin R₀.letters)

/-- **The readers of the fresh pieces of a side of a table read the positions of its selected word at the lifts**
(Lemma 14.34): when the fresh pieces lie at the offsets of the fresh segments, the segments are
one letter each, and every fresh segment is carried at the variable of its reader with the slot of its letter at its
lift, the variables of the readers after `base` read the positions of the side. -/
theorem readsAtL_freshSide (hrl : ∀ a, rl a = X.letterOf a) (fl : List Bool) (ps : List ℕ) (r : CExpr R₀.signature)
    (hfl : fl.length = ps.length) (hr : tensorList (List.zipWith (freshPiece rl ws) fl ps) = some r)
    (hone : ∀ (j c : ℕ), ps[j]? = some c → fl.getD j false = true → (ws.word c).length = 1)
    (hRU : CExpr.ReadsUnsummed X ws sm r) (segsT : List (ℕ × Bool × Bool × ℕ)) (flS : List Bool)
    (h1 : ∀ σ ∈ segsT, P.len σ.1 = 1)
    (hoff : freshOffsets (ps.map fun c => (ws.word c).length) fl 0 =
      freshOffsets (segsT.map fun σ => P.len σ.1) flS 0)
    (ev : AccTerm → rd.M) (l0 : rd.Lift) (msT : List AccTerm) (hlen : segsT.length = msT.length)
    (y : List (Fin d)) (base : ℕ) (hy : base + nVars r ≤ y.length)
    (hC : ∀ p ∈ rd.freshCarriedL P l0 base segsT msT (fun j => flS.getD j false), ∃ t',
      (decoWordAt P p.1.2.1.1 p.1.2.1.2.2)[p.1.2.1.2.1]? = some t' ∧
        slotVal y p.1.2.2 = ((rd.sel p.2 (ev p.1.1) t').2 : ℕ)) :
    ReadsAtL (RT := RT) ws sm r ((y.drop base).take (nVars r)) ((ps.flatMap ws.word).map X.letterOf)
      (rd.den P l0 ((segSel (R := R₀) segsT msT).map ev)) := by
  have hnv := nVars_freshRead rl ws fl ps r hfl hr
  refine readsAtL_freshPieces ws sm X rl hrl fl ps r hfl hr hone _ _ ?_ (fun i k hik => ?_) hRU
  · rw [List.length_take, List.length_drop, ← hnv]
    omega
  · have hi : i < nVars r := by
      rw [hnv]
      exact (List.getElem?_eq_some_iff.mp hik).1
    rw [hoff] at hik
    obtain ⟨j, hj, hkj, hent⟩ := rd.freshCarriedL_of_offset P l0 base segsT msT flS hlen i k hik
    have hones : (segsT.map fun σ => P.len σ.1) = List.replicate segsT.length 1 :=
      List.eq_replicate_iff.mpr ⟨by simp, fun n hn => by
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hn
        exact h1 σ hσ⟩
    have hkj' : k = j := by
      rw [hkj, hones, List.take_replicate, List.sum_replicate, smul_eq_mul, mul_one]
      exact min_eq_left hj.le
    subst hkj'
    have hk := hj
    obtain ⟨t', ht', hsv⟩ := hC _ (List.mem_of_getElem? hent)
    have hσ : P.len (segsT.getD k (0, false, false, 0)).1 = 1 := by
      rw [List.getD_eq_getElem _ _ hk]
      exact h1 _ (List.getElem_mem hk)
    have hw := decoWordAt_segDecoLetter (P := P) hσ
    simp only [hw, List.getElem?_cons_zero, Option.some.injEq] at ht'
    subst ht'
    have hpos := rd.posOf_den_segSel_of_single P ev l0 segsT msT h1 hlen hk
    have hyi : base + i < y.length := by omega
    rw [List.getElem?_take_of_lt hi, List.getElem?_drop, List.getElem?_eq_getElem hyi, Option.map_some, hpos]
    congr 1
    have hsv' : slotVal y (base + i) = (y[base + i]'hyi).val := by
      simp [slotVal, List.getElem?_eq_getElem hyi]
    rw [← hsv', hsv]
    rfl

end Side

section TD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) {d : ℕ}
  (NT : NodeTables R₀.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (sm : Fin R₀.letters → Bool)

local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ
local notation "𝓅𝓁" => fun (lam : H) (q : ℕ × Bool) => (permLift (outP (CExpr.identity q)) lam : H)

/-- **The readers of a table of list `1` read the positions of its sides at its lift**
(Lemma 14.34): at a table whose fresh
pieces lie at the offsets of its fresh segments of one letter, its readers reading off the summed letters, with its
carried positions holding the slots of their letters at their lifts, the variables of the table split into those of the
readers of its read inputs, reading its source, and those of the readers of its fresh outputs, reading its target under
the members of its creator. -/
theorem tableReadsL_td (hrl : ∀ a, NT.readLetter a = X.letterOf a) (y : List (Fin d))
    (ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (ρ : H) (l s t offW offV : ℕ) (ms : List AccTerm)
    (hL : NT.listOne l = true) (hFA : FreshAligned NT ws P segs l (ra s) (ra t))
    (h1s : ∀ σ ∈ segs (ra s), P.len σ.1 = 1) (h1t : ∀ σ ∈ segs (ra t), P.len σ.1 = 1)
    (hms : ms.length = (segs (ra s)).length)
    (hcw : (cw (offW + inWords NT ws l (ra s) (ra t))).length = (segs (ra t)).length)
    (hRU : CExpr.ReadsUnsummed X ws sm (recipeC NT ws ra cutsAt (.coupon l s t)))
    (hCS : CarriedSlotsYL NT ws ra cutsAt segs cw cv 𝓡 P outP 𝓅𝓁 ev y ρ (.coupon l s t) offW offV ms)
    (hylen : offV + nVars (recipeC NT ws ra cutsAt (.coupon l s t)) ≤ y.length) :
    ∃ yi yf : List (Fin d), (y.drop offV).take (nVars (recipeC NT ws ra cutsAt (.coupon l s t))) = yi ++ yf ∧
      (∀ ri, inReadOf NT ws l (ra s) (ra t) = some ri → yi.length = nVars ri ∧
        ReadsAtL ws sm ri yi (sideLetters X ws (srcPorts ra (.coupon l s t)))
          (sideDenL 𝓡 P outP 𝓅𝓁 segs ρ (srcPorts ra (.coupon l s t)) ms ev)) ∧
      (inReadOf NT ws l (ra s) (ra t) = none → yi = []) ∧
      (∀ rf, freshReadOf NT ws l (ra s) (ra t) = some rf → yf.length = nVars rf ∧
        ReadsAtL ws sm rf yf (sideLetters X ws (tgtPorts ra (.coupon l s t)))
          (sideDenL 𝓡 P outP 𝓅𝓁 segs ρ (tgtPorts ra (.coupon l s t))
            (memOut NT ws ra cutsAt segs cw cv (.coupon l s t) offW offV ms) ev)) ∧
      (freshReadOf NT ws l (ra s) (ra t) = none → yf = []) := by
  have hc : recipeC NT ws ra cutsAt (.coupon l s t) = couponExpr NT ws l (ra s) (ra t) := rfl
  set iv := inVars NT ws l (ra s) (ra t) with hiv
  set fv := nVars (tableExpr NT ws l (ra s) (ra t)) with hfv
  have hnT : nVars (couponExpr NT ws l (ra s) (ra t)) = iv + fv := by
    cases hi : inReadOf NT ws l (ra s) (ra t) with
    | none => rw [couponExpr_of_noIn hL hi, hiv, inVars_of_none hi, Nat.zero_add]
    | some ri =>
        rw [couponExpr_of_in hL hi, hiv]
        simp [inVars, hi, nVars, CExpr.varKinds, hfv]
  have hfvv : ∀ rf, freshReadOf NT ws l (ra s) (ra t) = some rf → fv = nVars rf := by
    intro rf hf
    rw [hfv, tableExpr_of_some hf]
    simp [nVars, CExpr.varKinds]
  have hfv0 : freshReadOf NT ws l (ra s) (ra t) = none → fv = 0 := by
    intro hf
    rw [hfv, tableExpr_of_none hf]
    simp [nVars, CExpr.varKinds]
  rw [hc, hnT] at hylen
  have hRU' : CExpr.ReadsUnsummed X ws sm (tableExpr NT ws l (ra s) (ra t)) ∧
      ∀ ri, inReadOf NT ws l (ra s) (ra t) = some ri → CExpr.ReadsUnsummed X ws sm ri := by
    rw [hc] at hRU
    cases hi : inReadOf NT ws l (ra s) (ra t) with
    | none =>
        rw [couponExpr_of_noIn hL hi] at hRU
        exact ⟨hRU, fun _ h => by cases h⟩
    | some ri =>
        rw [couponExpr_of_in hL hi] at hRU
        exact ⟨hRU.2.1, fun _ h => by cases h; exact hRU.1⟩
  -- the carried positions of the table
  have hpass : passCarriedLL NT ws ra cutsAt segs cw cv 𝓡 P outP 𝓅𝓁 ρ (.coupon l s t) offW offV ms =
      (match inReadOf NT ws l (ra s) (ra t) with
        | some _ => (𝓡).freshCarriedL P (𝓅𝓁 ρ (ra s, false)) offV (segs (ra s)) ms
            (segInFresh NT segs l (ra s) (ra t))
        | none => []) ++
      (𝓡).freshCarriedL P (𝓅𝓁 ρ (ra t, false)) (offV + iv) (segs (ra t))
        (cw (offW + inWords NT ws l (ra s) (ra t))) (segFresh NT segs l (ra s) (ra t)) := by
    simp only [passCarriedLL, hL, ↓reduceIte]
    rfl
  have hside : ∀ (a : ℕ) (mt : List AccTerm), mt.length = (segs a).length →
      sideDenL 𝓡 P outP 𝓅𝓁 segs ρ [(a, false)] mt ev =
        (𝓡).den P (𝓅𝓁 ρ (a, false)) ((segSel (R := R₀) (segs a) mt).map ev) := by
    intro a mt hmt
    have hp : portSegsAt segs id (a, false) = segs a := by simp [portSegsAt]
    simp only [sideDenL, hp, rowPermL, permLift, inv_one, one_mul, List.append_nil, ← hmt, List.take_length]
  have hlet : ∀ a : ℕ, sideLetters X ws [(a, false)] = ((spinePieces ws a).flatMap ws.word).map X.letterOf := by
    intro a
    rw [flatMap_spinePieces]
    simp [sideLetters, portWordAt]
  refine ⟨(y.drop offV).take iv, (y.drop (offV + iv)).take fv, ?_, fun ri hi => ?_, fun hi => ?_, fun rf hf => ?_,
    fun hf => ?_⟩
  · rw [hc, hnT, List.take_add, List.drop_drop]
  · -- the readers of the read inputs
    have hiv' : iv = nVars ri := by rw [hiv]; simp [inVars, hi]
    refine ⟨by rw [List.length_take, List.length_drop]; omega, ?_⟩
    obtain ⟨-, -, htl⟩ := inReadOf_some hi
    have hisome : (inReadOf NT ws l (ra s) (ra t)).isSome := by rw [hi]; rfl
    rw [show srcPorts ra (.coupon l s t) = [(ra s, false)] from rfl, hlet, hside _ _ hms, hiv']
    refine readsAtL_freshSide 𝓡 P ws sm X NT.readLetter hrl (pieceInFlags NT ws l (ra s) (ra t))
      (spinePieces ws (ra s)) ri (by simp [pieceInFlags]) htl (fun j c hj hf => hFA.inPiece hisome j c hj hf)
      (hRU'.2 ri hi) (segs (ra s)) (segInFlags NT segs l (ra s) (ra t)) h1s (hFA.inOffsets hisome) ev _ ms hms.symm
      y offV (by omega) fun p hp => hCS p ?_
    rw [hpass]
    refine List.mem_append_left _ ?_
    simp only [hi]
    exact hp
  · -- no read inputs
    have hiv0 : iv = 0 := by rw [hiv]; exact inVars_of_none hi
    rw [hiv0, List.take_zero]
  · -- the readers of the fresh outputs
    obtain ⟨-, htl⟩ := freshReadOf_some hf
    have hfv' := hfvv rf hf
    refine ⟨by rw [List.length_take, List.length_drop]; omega, ?_⟩
    have hmo : memOut NT ws ra cutsAt segs cw cv (.coupon l s t) offW offV ms =
        cw (offW + inWords NT ws l (ra s) (ra t)) := by
      simp only [memOut, hL, ↓reduceIte]
    rw [show tgtPorts ra (.coupon l s t) = [(ra t, false)] from rfl, hlet, hmo, hside _ _ hcw]
    have hRUf : CExpr.ReadsUnsummed X ws sm rf := by
      have h := hRU'.1
      rw [tableExpr_of_some hf] at h
      exact h.2.1
    rw [hfv']
    refine readsAtL_freshSide 𝓡 P ws sm X NT.readLetter hrl (pieceFlags NT ws l (ra s) (ra t))
      (spinePieces ws (ra t)) rf hFA.flags htl (fun j c hj hf' => hFA.piece j c hj hf') hRUf (segs (ra t))
      (segFlags NT segs l (ra s) (ra t)) h1t hFA.offsets ev _ _ hcw.symm y (offV + iv) (by omega)
      fun p hp => hCS p ?_
    rw [hpass]
    exact List.mem_append_right _ hp
  · rw [hfv0 hf, List.take_zero]

/-- **The readers of a table of list `1` read the positions of its sides at its lift**: the variables of the table
split into those of the readers of its read inputs, reading its source, and those of the readers of its fresh outputs,
reading its target. -/
def TableReadsAtL (y : List (Fin d)) (ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (ρ : H) (r : Recipe)
    (offW offV : ℕ) (ms : List AccTerm) : Prop :=
  ∀ l s t, r = .coupon l s t → NT.listOne l = true →
    ∃ yi yf : List (Fin d), (y.drop offV).take (nVars (recipeC NT ws ra cutsAt r)) = yi ++ yf ∧
      (∀ ri, inReadOf NT ws l (ra s) (ra t) = some ri → yi.length = nVars ri ∧
        ReadsAtL ws sm ri yi (sideLetters X ws (srcPorts ra r)) (sideDenL 𝓡 P outP 𝓅𝓁 segs ρ (srcPorts ra r) ms ev)) ∧
      (inReadOf NT ws l (ra s) (ra t) = none → yi = []) ∧
      (∀ rf, freshReadOf NT ws l (ra s) (ra t) = some rf → yf.length = nVars rf ∧
        ReadsAtL ws sm rf yf (sideLetters X ws (tgtPorts ra r))
          (sideDenL 𝓡 P outP 𝓅𝓁 segs ρ (tgtPorts ra r) (memOut NT ws ra cutsAt segs cw cv r offW offV ms) ev)) ∧
      (freshReadOf NT ws l (ra s) (ra t) = none → yf = [])

/-- **The readers of the tables of list `1` of a recipe read the positions of their sides at their
lifts** (Lemma 14.34):
along a recipe in order whose tables have segments of one letter, whose readers read off the summed letters, whose
carried positions hold the slots of their letters at their lifts and whose tuple reaches past its variables, at every
table (`tableReadsL_td`). -/
theorem atAtomsL_tableReadsL (hrl : ∀ a, NT.readLetter a = X.letterOf a) (y : List (Fin d))
    (ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (carries : Fin R₀.signature.coupons → Bool) (O : ℕ → SelWord RT) (Q : H → CExpr R₀.signature → SelWord RT → Prop)
    (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
    (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop)
    (recipe : Recipe)
    (h1 : ∀ c ∈ recipeTriples recipe, (∀ σ ∈ segs (ra c.2.1), P.len σ.1 = 1) ∧ ∀ σ ∈ segs (ra c.2.2), P.len σ.1 = 1) :
    ∀ (ρ : H) (r : Recipe) (offW offV : ℕ) (ms : List AccTerm), (∀ c ∈ recipeTriples r, c ∈ recipeTriples recipe) →
      RecipeNodeOKL outP X ws letterCup carries NT ra cutsAt segs cw cv P O Q tabV rail TableOK ρ r offW offV ms →
      CarriedSlotsYL NT ws ra cutsAt segs cw cv 𝓡 P outP 𝓅𝓁 ev y ρ r offW offV ms →
      offV + nVars (recipeC NT ws ra cutsAt r) ≤ y.length →
      CExpr.ReadsUnsummed X ws sm (recipeC NT ws ra cutsAt r) →
      AtAtomsL outP NT ws ra cutsAt segs cw cv
        (TableReadsAtL T lo tl loT hτ pv D₀ untyped hcount P κ NT ws ra cutsAt segs cw cv outP X sm y ev)
        ρ r offW offV ms
  | ρ, .comp f g, offW, offV, ms, htr, hN, hCS, hl, hRU => by
      obtain ⟨hNf, hNg⟩ := recipeNodeOKL_comp outP X ws letterCup carries NT ra cutsAt segs cw cv P O Q tabV rail
        TableOK hN
      obtain ⟨hCf, hCg⟩ := carriedSlotsYL_comp NT ws ra cutsAt segs cw cv 𝓡 P outP 𝓅𝓁 ev y hCS
      have hn : nVars (recipeC NT ws ra cutsAt (.comp f g)) =
          nVars (recipeC NT ws ra cutsAt f) + nVars (recipeC NT ws ra cutsAt g) := nVars_comp_eq _ _
      exact ⟨atAtomsL_tableReadsL hrl y ev letterCup carries O Q tabV rail TableOK recipe h1 ρ f offW offV ms
          (fun c hc => htr c (List.mem_append_left _ hc)) hNf hCf (by omega) hRU.1,
        atAtomsL_tableReadsL hrl y ev letterCup carries O Q tabV rail TableOK recipe h1 ρ g _ _ _
          (fun c hc => htr c (List.mem_append_right _ hc)) hNg hCg (by omega) hRU.2.1⟩
  | ρ, .tensor f g, offW, offV, ms, htr, hN, hCS, hl, hRU => by
      obtain ⟨hNf, hNg⟩ := recipeNodeOKL_tensor outP X ws letterCup carries NT ra cutsAt segs cw cv P O Q tabV rail
        TableOK hN
      obtain ⟨hCf, hCg⟩ := carriedSlotsYL_tensor NT ws ra cutsAt segs cw cv 𝓡 P outP 𝓅𝓁 ev y hCS
      have hn : nVars (recipeC NT ws ra cutsAt (.tensor f g)) =
          nVars (recipeC NT ws ra cutsAt f) + nVars (recipeC NT ws ra cutsAt g) := nVars_tensor_eq _ _
      exact ⟨atAtomsL_tableReadsL hrl y ev letterCup carries O Q tabV rail TableOK recipe h1 _ f offW offV _
          (fun c hc => htr c (List.mem_append_left _ hc)) hNf hCf (by omega) hRU.1,
        atAtomsL_tableReadsL hrl y ev letterCup carries O Q tabV rail TableOK recipe h1 ρ g _ _ _
          (fun c hc => htr c (List.mem_append_right _ hc)) hNg hCg (by omega) hRU.2⟩
  | ρ, .coupon l s t, offW, offV, ms, htr, hN, hCS, hl, hRU => by
      intro l' s' t' he hL
      obtain ⟨rfl, rfl, rfl⟩ : l = l' ∧ s = s' ∧ t = t' := by simpa using he
      obtain ⟨-, ⟨-, -, -, hFA⟩, hA, hms⟩ := hN
      have hcw : (cw (offW + inWords NT ws l (ra s) (ra t))).length = (segs (ra t)).length := by
        simp only [AtomsOK, hL, ↓reduceIte] at hA
        exact hA.1
      obtain ⟨h1s, h1t⟩ := h1 (l, s, t) (htr _ (List.mem_singleton_self _))
      exact tableReadsL_td T lo tl loT hτ pv D₀ untyped hcount P κ NT ws ra cutsAt segs cw cv outP X sm hrl y ev ρ l
        s t offW offV ms hL (hFA hL) h1s h1t hms hcw hRU hCS hl
  | _, .identity _, _, _, _, _, _, _, _, _ => fun _ _ _ h => by cases h
  | _, .cup _, _, _, _, _, _, _, _, _ => fun _ _ _ h => by cases h
  | _, .cap _, _, _, _, _, _, _, _, _ => fun _ _ _ h => by cases h

end TD

end SymPlGH.Record.Direct

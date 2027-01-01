module

public import SymPlGH.Even.Direct.Lifted.LiftedOwnerAtomsTD
public import SymPlGH.Even.Direct.Lifted.LiftedReadLayer
public import SymPlGH.Even.Direct.Lifted.LiftedOwnerStateF
public import SymPlGH.Even.Direct.Elim.ElimEntryOwnerAtoms

/-!
# The read caps of an owner recipe flow at the typed datum off the cut pairs

Lemmas 14.34 and 14.37, read at the lifts.

A read cap reads its source, the dual half under the members arriving on it and the word half under its own. Off its
cuts the members of the two halves agree at every segment, so the dual half is the mirror of the word half there; at a
cut the segment is one letter, whose slot pair is a cut pair. So the positions of the source are diagonal off the cut
pairs (`turnDiagF_capMirror`, by the dual laws of the reading and `turnDiag_cap_segs_reading`). At the typed datum the
value of a read cap is its source read word by word (`oracle_cap_rdTD`); the reader of every cut reads the slot of its
letter, which is the slot its carried position holds (`readsAtL_cutLayer`), and the read cap flows off the cut pairs
(`recipeFlowsFL_readCap_td`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The mirror of a read cap -/

section Mirror

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} (rd : MemberReading R₀ RT) (P : DecoProgram)

/-- The lengths of dual segments are the reversed lengths. -/
theorem map_len_dualSegs (l : List (ℕ × Bool × Bool × ℕ)) :
    (dualSegs l).map (fun s => P.len s.1) = (l.map fun s => P.len s.1).reverse := by
  simp [dualSegs, List.map_reverse, Function.comp_def]

/-- The segment word has the total length of the segments. -/
theorem length_segDecoWord_lens (l : List (ℕ × Bool × Bool × ℕ)) :
    (segDecoWord P l).length = (l.map fun s => P.len s.1).sum :=
  SymPlGH.Record.Direct.length_segDecoWord_sum l

/-- **A read cap is diagonal off its cut pairs** (Section 12): its source read from one lift, the dual half
under `ms₁` and the word half under `ms₂`, has diagonal positions at every turn slot off the pairs `free`, when at every
segment off the cuts the members of the two halves agree and every cut is one letter whose turn slot is a pair. -/
theorem turnDiagF_capMirror (hD : rd.DualLaw) (hS : rd.StepDual) (ev : AccTerm → rd.M) (l0 : rd.Lift)
    (l : List (ℕ × Bool × Bool × ℕ)) (ms₁ ms₂ : List AccTerm) (h₁ : ms₁.length = l.length)
    (h₂ : ms₂.length = l.length) (cuts : List ℕ) (tb : ℕ) (free : List ℕ)
    (hcut : ∀ i ∈ cuts, i < l.length ∧ P.len (l.getD i (0, false, false, 0)).1 = 1 ∧
      tb + ((l.map fun s => P.len s.1).drop (i + 1)).sum ∈ free)
    (heq : ∀ i < l.length, i ∉ cuts → ev (ms₁.getD (l.length - 1 - i) .one) = ev (ms₂.getD i .one)) :
    TurnDiagF (segDecoWord P l).length tb free
      (RT.posOf (rd.den P l0 ((segSel (R := R₀) (dualSegs l ++ l) (ms₁ ++ ms₂)).map ev))) := by
  classical
  set n := l.length with hn
  set msd : List AccTerm := (List.range n).map fun j =>
    if n - 1 - j ∈ cuts then ms₂.getD (n - 1 - j) .one else ms₁.getD j .one with hmsd
  have hlD : (dualSegs l).length = n := by simp [dualSegs, hn]
  have hmsdl : msd.length = n := by simp [hmsd]
  have hmsdg : ∀ j < n, msd.getD j .one =
      if n - 1 - j ∈ cuts then ms₂.getD (n - 1 - j) .one else ms₁.getD j .one := by
    intro j hj
    simp [hmsd, List.getD_eq_getElem?_getD, hj]
  have hrev : ∀ j < n, ms₂.reverse.getD j .one = ms₂.getD (n - 1 - j) .one := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega), h₂]
  -- the dual half under the mirrored members is the mirror of the word half
  have hmir : rd.den P l0 ((segSel (R := R₀) (dualSegs l) msd).map ev) =
      rd.den P l0 ((segSel (R := R₀) (dualSegs l) ms₂.reverse).map ev) := by
    refine rd.den_segSel_congr_words P ev l0 _ _ _ (by rw [hmsdl, hlD]) (by simp [h₂, hlD]) fun j hj => ?_
    rw [hlD] at hj
    rw [hmsdg j hj, hrev j hj]
    split_ifs with hc
    · rfl
    · have e := heq (n - 1 - j) (by omega) hc
      rw [show n - 1 - (n - 1 - j) = j by omega] at e
      rw [e]
  have hTL : rd.termLetters P (segSel (R := R₀) (dualSegs l) ms₂.reverse) =
      rd.termLetters P (segSel (R := R₀) (dualSegs l) ms₁) := by
    rw [rd.termLetters_segSel P _ _ (by simp [h₂, hlD]), rd.termLetters_segSel P _ _ (by simp [h₁, hlD])]
  have hlenD : ∀ ms : List AccTerm, ms.length = n →
      (rd.den P l0 ((segSel (R := R₀) (dualSegs l) ms).map ev)).length = (segDecoWord P l).length := by
    intro ms hms
    rw [rd.length_den_segSel_reading P _ _ _ _ (by rw [hlD, hms]), segDecoWord_dualSegs, List.length_map,
      List.length_reverse]
  have hsplit := rd.den_segSel_append_reading P l0 (dualSegs l) l ms₁ ms₂ ev (by rw [hlD, h₁])
  have hdiag := rd.turnDiag_cap_segs_reading P hD hS l ms₂ ev h₂.symm l0 _
    (hlenD ms₂.reverse (by simp [h₂]))
  rw [rd.den_segSel_append_reading P l0 (dualSegs l) l ms₂.reverse ms₂ ev (by simp [h₂, hlD]), hTL] at hdiag
  rw [hsplit]
  refine turnDiagF_of hdiag (fun k hk hf => ?_) (fun k hk => ?_)
  · rw [posOf_append_left _ _ (by rw [hlenD ms₁ h₁]; exact hk),
      posOf_append_left _ _ (by rw [hlenD ms₂.reverse (by simp [h₂])]; exact hk), ← hmir]
    refine rd.posOf_den_segSel_congr_reading P ev l0 (dualSegs l) ms₁ msd (by rw [h₁, hlD]) (by rw [hmsdl, hlD]) k
      fun j hj hk1 hk2 => ?_
    rw [hlD] at hj
    rw [hmsdg j hj]
    split_ifs with hc
    · exfalso
      obtain ⟨-, hone, hfr⟩ := hcut (n - 1 - j) hc
      simp only [map_len_dualSegs, List.take_reverse, List.sum_reverse] at hk1 hk2
      have hlm : (l.map fun s => P.len s.1).length = n := by simp [hn]
      rw [hlm] at hk1 hk2
      have hlen1 : ((l.map fun s => P.len s.1).drop (n - (j + 1))).sum =
          P.len (l.getD (n - 1 - j) (0, false, false, 0)).1 + ((l.map fun s => P.len s.1).drop (n - j)).sum := by
        rw [show n - (j + 1) = n - 1 - j by omega, List.drop_eq_getElem_cons (by rw [hlm]; omega), List.sum_cons,
          show n - 1 - j + 1 = n - j by omega]
        simp [List.getD_eq_getElem?_getD, show n - 1 - j < l.length by omega]
      rw [hlen1, hone] at hk2
      rw [show n - 1 - j + 1 = n - j by omega] at hfr
      exact hf (by rw [show k = ((l.map fun s => P.len s.1).drop (n - j)).sum by omega]; exact hfr)
    · rfl
  · obtain ⟨k', rfl⟩ : ∃ k', k = (segDecoWord P l).length + k' := ⟨k - (segDecoWord P l).length, by omega⟩
    conv_lhs => rw [← hlenD ms₁ h₁, posOf_append_right]
    conv_rhs => rw [← hlenD ms₂.reverse (by simp [h₂]), posOf_append_right]

end Mirror

/-! ## The reader of a cut -/

section CutReader

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {d : ℕ} (ws : WordProgram) (sm : Fin R₀.letters → Bool)

/-- **The read layer of a cut reads its letter** at the position of the source after the dual half and the prefix. -/
theorem readsAtL_cutLayer (a : Fin R₀.letters) (A : ℕ) (t : ℕ × ℕ × ℕ)
    (hx : (portWordAt ws (t.2.1, false)).length = 1) (v : Fin d) (U : List (Fin R₀.letters)) (W : SelWord RT)
    (hU : U[(portWordAt ws (A, true)).length + (portWordAt ws (t.1, false)).length]? = some a) (hsm : sm a = false)
    (hv : v.val = RT.posOf W ((portWordAt ws (A, true)).length + (portWordAt ws (t.1, false)).length)) :
    ReadsAtL (RT := RT) ws sm (cutLayer (S := R₀.signature) a A t) [v] U W := by
  have hv0 : nVars (CExpr.identity (S := R₀.signature) (A, true)) = 0 := by simp [nVars, CExpr.varKinds]
  simp only [cutLayer, ReadsAtL, hv0, List.drop_zero, true_and]
  refine readsAtL_readPiece ws sm a _ hx _ _ _ ?_ hsm ?_
  · simpa [inLen, List.getElem?_drop] using hU
  · simp [inLen, RecordDatum.posOf, List.getElem?_drop, hv]

end CutReader

section TD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (sm : Fin R₀.letters → Bool) (free : List ℕ)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop)
  (wv : H → CExpr R₀.signature → DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H) → SelWord RT)
  (ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (y : List (Fin d)) (O : ℕ → SelWord RT)

local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ
local notation "𝓅𝓁" => fun (lam : H) (q : ℕ × Bool) => (permLift (outP (CExpr.identity q)) lam : H)

/-- **The value of a read cap off the rails read by the oracle at the typed datum is its source read word by word**:
the cap is read by the members from the left lift of its input word, which is the left lift of its source. -/
theorem oracle_cap_rdTD (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (hX : X.letterOf = lo)
    (hPW : ∀ a, (segDecoWord P (segs a)).map Prod.fst = ws.word a)
    (hwcap : ∀ lam q σ, wv lam (.cap q) σ = (𝓡).den P (cupCapLift outP lam (.cap q) : H) σ)
    {ρ : H} {w offW offV : ℕ} {ms : List AccTerm}
    (hO : RecipeOracleL outP ws NT ra cutsAt segs cw cv tabV rail wv ev O ρ (.cap w) offW offV ms)
    (hl : ms.length = ((Expr.cap w).segSrc segs ra).length)
    (hrw : railWord rail (portWordAt ws (ra w, false)) = false) :
    O (offW + 4 * (cutsAt w).length) =
      sideDenL 𝓡 P outP 𝓅𝓁 segs ρ [(ra w, true), (ra w, false)] ms ev := by
  have hc : recipeC NT ws ra cutsAt (.cap w) =
      cutCap (readLetterAt NT ws) (ra w) ((cutsAt w).map Prod.snd) := rfl
  have hwc : wordCount (recipeC NT ws ra cutsAt (.cap w)) = 4 * (cutsAt w).length + 1 := by
    simp only [recipeC, translateRecipeCut, wordCount_cutCap, List.length_map]
  rw [hO _ (by omega) (by omega), lookup_passTurns_cap NT ws ra cutsAt segs cw cv tabV rail w offW offV ms, hc,
    Nat.add_sub_cancel_left]
  have := wordLiftAtL_cutCap outP wv (readLetterAt NT ws) (ra w) ρ ((cutsAt w).map Prod.snd)
  rw [List.length_map] at this
  rw [this]
  simp only [hrw, Bool.false_eq_true, ↓reduceIte, Option.getD_some]
  rw [hwcap, sideDenL_rdTD T lo tl loT hτ pv D₀ untyped hcount P κ outP X ws segs ev hout hX hPW ρ _ _
    (by simpa [portSegsAt, dualSegs, Expr.segSrc] using hl.symm)]
  congr 1
  · simp [cupCapLift, rowPermL, portPermL, portAt, permLift, mul_inv_rev, mul_assoc]; rfl
  · simp [portSegsAt]; rfl

/-- **A read cap off the rails of an owner recipe flows off the cut pairs at the typed datum** (Lemmas 14.34 and 14.37):
its value is its source read word by word, with the typed letters of its input word at the left lift of its input, off
the summed letters, and diagonal off the cut pairs (`turnDiagF_capMirror`) when the members of its two halves agree off
its cuts (`hmir`) and every cut pair is among the pairs `free`; the reader of every cut reads the slot of its letter,
which its carried position holds. -/
theorem recipeFlowsFL_readCap_td (hact1 : ∀ t, act t 1 = 1) (hlt : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c)) (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (hX : X.letterOf = lo) (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (hrl : ∀ a, NT.readLetter a = X.letterOf a) (hPW : ∀ a, (segDecoWord P (segs a)).map Prod.fst = ws.word a)
    (hD : (𝓡).DualLaw) (hS : (𝓡).StepDual) (hw0 : ∀ lam J, wv lam J (.lit []) = [])
    (hwcap : ∀ lam q σ, wv lam (.cap q) σ = (𝓡).den P (cupCapLift outP lam (.cap q) : H) σ)
    {ρ : H} {w offW offV offT : ℕ} {ms : List AccTerm}
    (hO : RecipeOracleL outP ws NT ra cutsAt segs cw cv tabV rail wv ev O ρ (.cap w) offW offV ms)
    (hW : WordsOK NT ws ra cutsAt segs P X carries (.cap w))
    (hl : ms.length = ((Expr.cap w).segSrc segs ra).length)
    (hrw : railWord rail (portWordAt ws (ra w, false)) = false)
    (hun : ∀ a ∈ (WordNode.dualWord (portWordAt ws (ra w, false)) ++ portWordAt ws (ra w, false)).map X.letterOf,
      sm a = false)
    (hmir : ∀ i < (segs (ra w)).length, i ∉ (cutsAt w).map Prod.fst →
      ev ((ms.take (segs (ra w)).length).getD ((segs (ra w)).length - 1 - i) .one) =
        ev ((ms.drop (segs (ra w)).length).getD i .one))
    (hfree : ∀ c ∈ cutsAt w, offT + ((ws.word (ra w)).length - 1 - (ws.word c.2.1).length) ∈ free)
    (hy : CarriedSlotsYL NT ws ra cutsAt segs cw cv 𝓡 P outP 𝓅𝓁 ev y ρ (.cap w) offW offV ms)
    (hylen : offV + nVars (recipeC NT ws ra cutsAt (.cap w)) ≤ y.length) :
    RecipeFlowsFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free NT ra cutsAt segs
      cw cv 𝓡 P 𝓅𝓁 ev y O ρ (.cap w) offW offV offT ms := by
  obtain ⟨hWw, hWc⟩ := hW
  set n := (segs (ra w)).length with hn
  have hl' : ms.length = n + n := by simpa [Expr.segSrc, dualSegs, hn] using hl
  have hc : recipeC NT ws ra cutsAt (.cap w) =
      cutCap (readLetterAt NT ws) (ra w) ((cutsAt w).map Prod.snd) := rfl
  have hnv : nVars (recipeC NT ws ra cutsAt (.cap w)) = (cutsAt w).length := by
    rw [hc, nVars_cutCap, List.length_map]
  have hwc : wordCount (recipeC NT ws ra cutsAt (.cap w)) = 4 * (cutsAt w).length + 1 := by
    simp only [recipeC, translateRecipeCut, wordCount_cutCap, List.length_map]
  -- the word of the cap and its letters
  have hWlen : (segDecoWord P (segs (ra w))).length = (ws.word (ra w)).length := by
    rw [hWw, ← hws, List.length_map]
  have hlens : ((segs (ra w)).map fun s => P.len s.1).sum = (ws.word (ra w)).length := by
    rw [← length_segDecoWord_lens, hWlen]
  have hsrcL : sideLetters X ws (srcPorts ra (.cap w)) =
      (WordNode.dualWord (portWordAt ws (ra w, false)) ++ portWordAt ws (ra w, false)).map X.letterOf := by
    simp [sideLetters, srcPorts, portWordAt]
  have hval := oracle_cap_rdTD T lo tl loT hτ pv D₀ untyped hcount P κ outP X ws NT ra cutsAt segs cw cv tabV rail wv
    ev O hout hX hPW hwcap hO hl hrw
  -- the source read word by word, from one lift
  have hlift : (permLift (rowPermL outP id [(ra w, true), (ra w, false)]) ρ : H) =
      permLift (inProgram (.cap (ra w, false))) ρ := by
    simp only [rowPermL, portPermL, portAt, one_mul, id]
    rw [hout, hout, hin]
    simp [outLettersC, inLettersC, portWordAt, wordPerm_append]
  have hflat : ([(ra w, true), (ra w, false)] : List (ℕ × Bool)).flatMap (portSegsAt segs id) =
      dualSegs (segs (ra w)) ++ segs (ra w) := by simp [portSegsAt]
  have hA1 : sideDenL 𝓡 P outP 𝓅𝓁 segs ρ [(ra w, true), (ra w, false)] ms ev =
      (𝓡).den P (permLift (inProgram (.cap (ra w, false))) ρ : H)
        ((segSel (R := R₀) (dualSegs (segs (ra w)) ++ segs (ra w)) ms).map ev) := by
    rw [sideDenL_rdTD T lo tl loT hτ pv D₀ untyped hcount P κ outP X ws segs ev hout hX hPW ρ _ _
      (by rw [hflat]; simp [dualSegs, hl', hn]), hflat]
    congr 1
  -- the source read port by port: the dual half, then the word half from the lift of its word
  have hA2 : sideDenL 𝓡 P outP 𝓅𝓁 segs ρ [(ra w, true), (ra w, false)] ms ev =
      (𝓡).den P (permLift (outP (.identity (ra w, true))) (permLift (outP (.identity (ra w, false))) ρ) : H)
          ((segSel (R := R₀) (dualSegs (segs (ra w))) (ms.take n)).map ev) ++
        (𝓡).den P (permLift (outP (.identity (ra w, false))) ρ : H)
          ((segSel (R := R₀) (segs (ra w)) (ms.drop n)).map ev) := by
    simp only [sideDenL, portSegsAt, ↓reduceIte, Bool.false_eq_true, id, List.append_nil]
    have e1 : (dualSegs (segs (ra w))).length = n := by simp [dualSegs, hn]
    rw [e1, List.take_of_length_le (show (ms.drop n).length ≤ n by simp; omega)]
    simp [rowPermL, portPermL, portAt, permLift]
  have hDl : ((𝓡).den P (permLift (outP (.identity (ra w, true))) (permLift (outP (.identity (ra w, false))) ρ) : H)
      ((segSel (R := R₀) (dualSegs (segs (ra w))) (ms.take n)).map ev)).length = (ws.word (ra w)).length := by
    erw [(𝓡).length_den_segSel_reading P _ _ _ _ (by simp [dualSegs, hn]; omega), segDecoWord_dualSegs,
      List.length_map, List.length_reverse, hWlen]
  have hlet : SelWord.letters (O (offW + 4 * (cutsAt w).length)) =
      T.word ((WordNode.dualWord (portWordAt ws (ra w, false)) ++ portWordAt ws (ra w, false)).map X.letterOf)
        (permLift (inProgram (.cap (ra w, false))) ρ) := by
    rw [hval, hA1]
    erw [letters_den_rdTD T lo tl loT hτ pv D₀ untyped hcount P κ hlt _ _ _ ev (by simp [dualSegs, hl', hn]),
      segDecoWord_append, segDecoWord_dualSegs, hWw, hX]
    congr 1
    simp [portWordAt, WordNode.dualWord, DecoLetter.dual, List.map_reverse, ← hws, Function.comp_def]
  -- the cap flows off the cut pairs
  have hdiag : TurnDiagF (portWordAt ws (ra w, false)).length offT free
      (RT.posOf (O (offW + 4 * (cutsAt w).length))) := by
    rw [hval, hA1, ← List.take_append_drop n ms]
    have hpw : (portWordAt ws (ra w, false)).length = (segDecoWord P (segs (ra w))).length := by
      rw [hWlen]; simp [portWordAt]
    rw [hpw]
    refine turnDiagF_capMirror 𝓡 P hD hS ev _ (segs (ra w)) (ms.take n) (ms.drop n) (by simp; omega)
      (by simp; omega) ((cutsAt w).map Prod.fst) offT free (fun i hi => ?_) hmir
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hi
    obtain ⟨hk, h1, h2, h3, h4⟩ := hWc c hcm
    have hone : P.len ((segs (ra w)).getD c.1 (0, false, false, 0)).1 = 1 := by
      have e := congrArg List.length h2
      rw [length_segDecoWord_lens, h4] at e
      simpa using e
    refine ⟨hk, hone, ?_⟩
    have hpre : (ws.word c.2.1).length = (((segs (ra w)).map fun s => P.len s.1).take c.1).sum := by
      rw [← hws, List.length_map, ← h1, length_segDecoWord_lens, List.map_take]
    have hsplit := List.sum_take_add_sum_drop ((segs (ra w)).map fun s => P.len s.1) c.1
    have hdrop : ((segs (ra w)).map fun s => P.len s.1).drop c.1 =
        P.len ((segs (ra w)).getD c.1 (0, false, false, 0)).1 ::
          ((segs (ra w)).map fun s => P.len s.1).drop (c.1 + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega), List.getElem_map, List.getD_eq_getElem _ _ hk]
    rw [hdrop, List.sum_cons, hone] at hsplit
    have e := hfree c hcm
    rw [show (ws.word (ra w)).length - 1 - (ws.word c.2.1).length =
      (((segs (ra w)).map fun s => P.len s.1).drop (c.1 + 1)).sum by omega] at e
    exact e
  have hcap : FlowAtFL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free ρ
      (.cap (ra w, false)) offT [] (oracleTurns hr (SelAlg.explicit RT) O (CExpr.cap (S := R₀.signature) (ra w, false))
        (offW + 4 * (cutsAt w).length))
      (sideLetters X ws (srcPorts ra (.cap w))) [] (sideDenL 𝓡 P outP 𝓅𝓁 segs ρ (srcPorts ra (.cap w)) ms ev) [] := by
    rw [hsrcL]
    exact flowAtFL_cap_read T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free hr
      (ra w, false) offT [] _ _ _ hun hlet (fun i _ => by rw [hval]; rfl) hdiag
  -- the readers of the cuts
  set ys : List (List (Fin d)) := ((y.drop offV).take (cutsAt w).length).map fun v => [v] with hys
  refine recipeFlowsFL_cutCap T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm NT ra
    cutsAt segs cw cv 𝓡 P 𝓅𝓁 ev y O free hact1 w offW offV offT ms ys [] ?_ (by simp [hys]; omega)
    (fun k h1 h2 => ?_) (fun i t yl hi hyl => ?_) hcap
  · rw [hnv, hys, List.append_nil]
    generalize (y.drop offV).take (cutsAt w).length = l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.flatten_cons, List.singleton_append, ← ih]
  · rw [hO k h1 (by omega), lookup_passTurns_cap_lt NT ws ra cutsAt segs cw cv tabV rail w offW offV ms h2]
    exact wordLiftAtL_lit_nil outP wv ev hw0 ρ _ _
  · obtain ⟨c, hci, rfl⟩ : ∃ c, (cutsAt w)[i]? = some c ∧ c.2 = t := by
      rw [List.getElem?_map] at hi
      cases h : (cutsAt w)[i]? with
      | none => simp [h] at hi
      | some c => exact ⟨c, rfl, by simpa [h] using hi⟩
    have hcm : c ∈ cutsAt w := List.mem_of_getElem? hci
    have hil : i < (cutsAt w).length := (List.getElem?_eq_some_iff.mp hci).1
    obtain ⟨hk, h1, h2, h3, h4⟩ := hWc c hcm
    -- the reader variable
    obtain ⟨v, hv, rfl⟩ : ∃ v, y[offV + i]? = some v ∧ yl = [v] := by
      rw [hys, List.getElem?_map, List.getElem?_take_of_lt hil, List.getElem?_drop] at hyl
      cases h : y[offV + i]? with
      | none => simp [h] at hyl
      | some v => exact ⟨v, rfl, by simpa [h] using hyl.symm⟩
    refine ⟨by simp [nVars, cutLayer, readPiece, CExpr.varKinds], ?_⟩
    -- the words of the cut
    have hx1 : (ws.word c.2.2.1).length = 1 := by rw [← hws, List.length_map, h4]
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hx1
    have hsegs : segs (ra w) = (segs (ra w)).take c.1 ++ [(segs (ra w)).getD c.1 (0, false, false, 0)] ++
        (segs (ra w)).drop (c.1 + 1) := by
      rw [List.getD_eq_getElem _ _ hk, List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hk,
        List.take_append_drop]
    have hWsplit : ws.word (ra w) = ws.word c.2.1 ++ [x] ++ ws.word c.2.2.2 := by
      rw [← hws, ← hWw, hsegs, segDecoWord_append, segDecoWord_append, h1, h2, h3, List.map_append, List.map_append,
        hws, hws, hws, hx]
    have hpre : (ws.word c.2.1).length = (((segs (ra w)).map fun s => P.len s.1).take c.1).sum := by
      rw [← hws, List.length_map, ← h1, length_segDecoWord_lens, List.map_take]
    rw [hsrcL]
    refine readsAtL_cutLayer ws sm _ (ra w) c.2 (by simp [portWordAt, hx]) v _ _ ?_ ?_ ?_
    · simp only [readLetterAt, portWordAt, Bool.false_eq_true, ↓reduceIte, hx, List.headD_cons, hrl, length_dualWord,
        List.map_append]
      rw [List.getElem?_append_right (by simp [length_dualWord])]
      simp only [length_dualWord, hWsplit, List.map_append, List.length_append, List.length_map, List.length_singleton]
      rw [show (ws.word c.2.1).length + 1 + (ws.word c.2.2.2).length + (ws.word c.2.1).length -
          ((ws.word c.2.1).length + 1 + (ws.word c.2.2.2).length) = ((ws.word c.2.1).map X.letterOf).length by
        simp, List.append_assoc, List.getElem?_append_right le_rfl]
      simp
    · simp only [readLetterAt, portWordAt, Bool.false_eq_true, ↓reduceIte, hx, List.headD_cons, hrl]
      refine hun _ (List.mem_map_of_mem (List.mem_append_right _ ?_))
      simp [portWordAt, hWsplit]
    · obtain ⟨t', ht', hsl⟩ := hy _ (List.mem_map.mpr ⟨(c, i), List.mem_zipIdx_iff_getElem?.mpr hci, rfl⟩)
      have hd0 : (ms.drop n).length = (segs (ra w)).length := by simp; omega
      have hpos := (𝓡).posOf_den_segSel_reading P ev (permLift (outP (.identity (ra w, false))) ρ : H) (segs (ra w))
        (ms.drop n) hd0.symm c.1 hk t' ht'
      have hlenW : (portWordAt ws (ra w, true)).length = (ws.word (ra w)).length := by
        simp [portWordAt, length_dualWord]
      simp only [portWordAt, Bool.false_eq_true, ↓reduceIte] at hlenW ⊢
      rw [show (WordNode.dualWord (ws.word (ra w))).length = (ws.word (ra w)).length from length_dualWord _,
        show srcPorts ra (Expr.cap w) = [(ra w, true), (ra w, false)] from rfl, hA2,
        posOf_append_right_of hDl, hpre]
      erw [hpos]
      simp only [slotVal, hv, Option.map_some, Option.getD_some] at hsl
      rw [hsl]

end TD

end SymPlGH.Record.Direct

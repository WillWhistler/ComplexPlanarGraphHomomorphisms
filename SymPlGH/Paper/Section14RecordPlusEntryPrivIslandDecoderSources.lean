module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandReadoutUnits
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintGoodRead
public import SymPlGH.Paper.Section14RecordZstarGateDecoders
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintFixed

/-!
# The sources of the reads of the decoders of an island core (Section 14.10, Lemma 14.47; Lemma 14.37)

The island sources of the decoders of an island core are those of the decoder `m` from the first variable of `m`
(`getElem?_decSrc`, `decSrc_getElem?_inv`); the listed readouts have distinct first variables
(`readoutUnits_fst_inj`); the decoders of an expression built from decoders read from the empty word
(`decGood_input`); the target letters of the legs of one letter are their letters `0` or `1` (`runTgt_readsAt_get`);
and the private colour at the target of an island core at an output of a listed readout is that of the reader of the
decoder of the readout with as many reads as the readout has outputs (`readout_holeColour_len`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Lists

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

theorem decOff_cons (d : Fin R₀.signature.coupons × ℕ) (D : List (Fin R₀.signature.coupons × ℕ)) (m : ℕ) :
    decOff (d :: D) (m + 1) = d.2 + 1 + decOff D m := by
  simp [decOff, List.take_succ_cons]

theorem decSrc_cons (R : List (ℕ × WrapUnit R₀.signature)) (base : ℕ) (d : Fin R₀.signature.coupons × ℕ) (D : List (Fin R₀.signature.coupons × ℕ)) :
    decSrc R base (d :: D) = decoderSrc R[base]? d.2 ++ decSrc R (base + 1) D := by
  rw [show d :: D = [d] ++ D from rfl, decSrc_append]
  simp [decSrc]

/-- **The island source of the read `q` of the decoder `m`**, from the first variable of `m`. -/
theorem getElem?_decSrc (R : List (ℕ × WrapUnit R₀.signature)) : ∀ (D : List (Fin R₀.signature.coupons × ℕ)) (base m q : ℕ)
    (du : Fin R₀.signature.coupons × ℕ), D[m]? = some du → q < 1 + du.2 →
      (decSrc R base D)[decOff D m + q]? = (decoderSrc R[base + m]? du.2)[q]?
  | [], _, _, _, _, h, _ => by simp at h
  | d :: D, base, 0, q, du, h, hq => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      have h0 : decOff (d :: D) 0 = 0 := by simp [decOff]
      rw [decSrc_cons, h0, Nat.zero_add, List.getElem?_append_left (by rw [length_decoderSrc]; exact hq)]
      simp
  | d :: D, base, m + 1, q, du, h, hq => by
      simp only [List.getElem?_cons_succ] at h
      rw [decSrc_cons, decOff_cons, List.getElem?_append_right (by rw [length_decoderSrc]; omega),
        length_decoderSrc, show d.2 + 1 + decOff D m + q - (1 + d.2) = decOff D m + q by omega,
        getElem?_decSrc R D (base + 1) m q du h hq, show base + 1 + m = base + (m + 1) by omega]

/-- **Every island source of the decoders is the source of a read of a decoder.** -/
theorem decSrc_getElem?_inv (R : List (ℕ × WrapUnit R₀.signature)) : ∀ (D : List (Fin R₀.signature.coupons × ℕ)) (base p : ℕ)
    (x : Option ℕ), (decSrc R base D)[p]? = some x →
      ∃ (m q : ℕ) (du : Fin R₀.signature.coupons × ℕ), D[m]? = some du ∧ q < 1 + du.2 ∧ p = decOff D m + q ∧
        (decoderSrc R[base + m]? du.2)[q]? = some x
  | [], _, _, _, h => by simp [decSrc] at h
  | d :: D, base, p, x, h => by
      rw [decSrc_cons] at h
      by_cases hp : p < 1 + d.2
      · rw [List.getElem?_append_left (by rw [length_decoderSrc]; exact hp)] at h
        exact ⟨0, p, d, rfl, hp, by simp [decOff], by simpa using h⟩
      · rw [List.getElem?_append_right (by rw [length_decoderSrc]; omega), length_decoderSrc] at h
        obtain ⟨m, q, du, h1, h2, h3, h4⟩ := decSrc_getElem?_inv R D (base + 1) _ x h
        refine ⟨m + 1, q, du, by simpa using h1, h2, by rw [decOff_cons]; omega, ?_⟩
        rw [show base + (m + 1) = base + 1 + m by omega]
        exact h4

theorem length_decSrc (R : List (ℕ × WrapUnit R₀.signature)) : ∀ (D : List (Fin R₀.signature.coupons × ℕ)) (base : ℕ),
    (decSrc R base D).length = (D.map fun u => u.2 + 1).sum
  | [], _ => by simp [decSrc]
  | d :: D, base => by
      rw [decSrc_cons, List.length_append, length_decoderSrc, length_decSrc R D]
      simp; omega

theorem readoutUnits_pairwise (fc : Fin R₀.signature.coupons → Bool) : ∀ (off : ℕ) (U : List (WrapUnit R₀.signature)),
    (readoutUnits fc off U).Pairwise (fun p q => p.1 < q.1)
  | _, [] => by simp [readoutUnits]
  | off, u :: U => by
      simp only [readoutUnits]
      refine List.pairwise_append.mpr ⟨?_, readoutUnits_pairwise fc _ U, fun p hp q hq => ?_⟩
      · split <;> simp
      · have hq' := (readoutUnits_bound (fc := fc) _ U q hq).1
        have := wrapUnit_nVars_pos u
        split at hp
        · simp at hp
        · simp only [List.mem_singleton] at hp
          subst hp
          simp only
          omega

/-- **The listed readouts have distinct first variables.** -/
theorem readoutUnits_fst_inj (fc : Fin R₀.signature.coupons → Bool) (off : ℕ) (U : List (WrapUnit R₀.signature)) {a b : ℕ}
    {p q : ℕ × WrapUnit R₀.signature} (ha : (readoutUnits fc off U)[a]? = some p) (hb : (readoutUnits fc off U)[b]? = some q)
    (he : p.1 = q.1) : a = b := by
  have hP := List.pairwise_iff_getElem.mp (readoutUnits_pairwise fc off U)
  obtain ⟨ha', rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hb', rfl⟩ := List.getElem?_eq_some_iff.mp hb
  rcases Nat.lt_trichotomy a b with h | h | h
  · have := hP a b ha' hb' h; omega
  · exact h
  · have := hP b a hb' ha' h; omega

/-- **The decoders of an expression built from decoders read from the empty word.** -/
theorem decGood_input : ∀ {c : CExpr R₀.signature}, DecGood c → ∀ (m : ℕ) (kd : Fin R₀.signature.coupons) (k : ℕ),
    (decoderUnits c)[m]? = some (kd, k) → R₀.signature.input kd = []
  | _, .comp (f := f) (g := g) hf hg hns, m, kd, k, h => by
      rw [decoderUnits_comp_ns g hns] at h
      rcases Nat.lt_or_ge m (decoderUnits f).length with hm | hm
      · rw [List.getElem?_append_left hm] at h; exact decGood_input hf m kd k h
      · rw [List.getElem?_append_right hm] at h; exact decGood_input hg _ kd k h
  | _, .tensor (f := f) (g := g) hf hg, m, kd, k, h => by
      have hd : decoderUnits (CExpr.tensor f g) = decoderUnits f ++ decoderUnits g := rfl
      rw [hd] at h
      rcases Nat.lt_or_ge m (decoderUnits f).length with hm | hm
      · rw [List.getElem?_append_left hm] at h; exact decGood_input hf m kd k h
      · rw [List.getElem?_append_right hm] at h; exact decGood_input hg _ kd k h
  | _, .atom _ _ hc ht, m, kd, k, h => by
      rw [decoderUnits_atom hc ht] at h; simp at h
  | _, .dec (k := k') (a := a) hk, m, kd, k, h => by
      rw [decoderUnits_decoderExpr] at h
      cases m with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hk
      | succ m => simp at h

end Lists

section Legs

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws₀ ws : WordProgram)

theorem chainFlags_readsAt_get (lg : ℕ → Letter → CExpr Q.R.signature) :
    ∀ (w : Word) (off o' : ℕ) (a : Letter), w[o']? = some a →
      (chainFlags (Cat.readsAt ws₀ lg off w)).getD o' false = isReadLeg (lg (off + o') a)
  | [], _, _, _, h => by simp at h
  | b :: w, off, 0, a, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [PlusCatalogue.readsAt, chainFlags]
  | b :: w, off, o' + 1, a, h => by
      simp only [List.getElem?_cons_succ] at h
      simp only [PlusCatalogue.readsAt, chainFlags, List.getD_cons_succ]
      rw [chainFlags_readsAt_get lg w (off + 1) o' a h, show off + 1 + o' = off + (o' + 1) by omega]

/-- **The target letter of a leg of one letter** is its letter `1` when it carries a variable, its letter `0`
otherwise. -/
theorem runTgt_readsAt_get (lg : ℕ → Letter → CExpr Q.R.signature) :
    ∀ (w : Word) (off o o' : ℕ) (a : Letter), (∀ o'' b, b ∈ w → PaintLegOne ws (lg o'' b)) → w[o']? = some a →
      ((runTgt ws (Cat.readsAt ws₀ lg off w) o)[o']?).map Prod.fst =
        some (o + o', if isReadLeg (lg (off + o') a) then 1 else 0)
  | [], _, _, _, _, _, h => by simp at h
  | b :: w, off, o, o', a, hl, h => by
      have hb := hl off b List.mem_cons_self
      have hlen : (runTgt ws (lg off b) o).length = 1 := paintLegOne_runTgt hb o
      have hlc : leafCount (lg off b) = 1 := by
        rcases hb with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨p, hc, -⟩ <;> rw [hc] <;> rfl
      simp only [PlusCatalogue.readsAt, runTgt]
      cases o' with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          rw [List.getElem?_append_left (by omega)]
          rcases hb with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨p, hc, hp⟩
          · simp [hc, runTgt, isReadLeg]
          · simp [hc, runTgt, isReadLeg]
          · simp [hc, runTgt, lettersAt, hp, isReadLeg]
      | succ o' =>
          simp only [List.getElem?_cons_succ] at h
          rw [List.getElem?_append_right (by omega), hlen, show o' + 1 - 1 = o' by omega,
            runTgt_readsAt_get lg w (off + 1) _ o' a (fun o'' c hc => hl o'' c (List.mem_cons_of_mem _ hc)) h, hlc,
            show off + 1 + o' = off + (o' + 1) by omega]
          congr 2
          omega

end Legs

section Read

variable {Q : PlusData} {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {X X' : CompressedExpansion Q.R.signature} {ws ws' : WordProgram}
  {letterCup' : ∀ a : Letter, OExpr Q.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {sm : Fin Q.R.letters → Bool}
  {tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)} {y' : List (Fin d)} {fc : Fin Q.R.signature.coupons → Bool}
  {c' : CExpr Q.R.signature}

set_option hygiene false in
local notation "𝐃" => privColour T code act (inPC T X' ws') (outPC T X' ws') sm X' ws' letterCup' passes' tabTurns' 1
  c' y'

/-- **The private colour at the target of the island core, at an output of a listed readout of the tree**, is the
private colour of a reader of the decoder of the readout carrying the variable of that output, the decoder having as
many reads as the readout has outputs. -/
theorem readout_holeColour_len (hactOne : ∀ t, act t 1 = 1) {e' body tm : CExpr Q.R.signature} {oE' iE' vbE' : ℕ}
    {ρE : H} {oB iB vbB : ℕ}
    (hE' : PosAtL (outPC T X' ws') 1 c' e' oE' iE' vbE' ρE)
    (hBd : PosAtL (outPC T X' ws') ρE e' body oB iB vbB ρE)
    (hP : ∀ q, holeBnd ws' e' oE' false q = ((runTgt ws' body (oE' + oB))[q]?).map Prod.fst)
    (leafL : ℕ → Bool) (hRM : ReadMatch ws ws' (outPC T X ws) fc (DecLeafOK ws' leafL) tm body)
    (hleafT : ∀ (p l : ℕ) (s t : ℕ × Bool) (j : ℕ), (p, CExpr.table l s t) ∈ leavesFrom c' 0 → leafL l = true →
      j < (portWordAt ws' t).length → passes' l s t j ∧ tableCont ws' s (portWordAt ws' s).length j = 1 + j)
    {ρ : H} {R : CExpr Q.R.signature} {oR iR vbR : ℕ} {ρR : H} {pR : ℕ} {u : WrapUnit Q.R.signature}
    (hT : TgtIn ws (outPC T X ws) tm ρ R oR iR vbR ρR pR) (hR : IsRU fc R u) {o : ℕ} (ho : o < u.2.2.length) :
    ∃ (m : ℕ) (kd : Fin Q.R.signature.coupons) (x₀ : ℕ × ℕ),
      (readoutUnits fc 0 (wrapUnits tm))[m]? = some (vbR, u) ∧
      (decoderUnits body)[m]? = some (kd, u.2.2.length) ∧
      (x₀, vbE' + vbB + decOff (decoderUnits body) m + (Q.R.signature.input kd).length + 1 + o) ∈
        varLetters c' 0 0 ∧
      holeColours T code act sm X' ws' letterCup' passes' tabTurns' c' y' e' oE' false (pR + o) = 𝐃 x₀ := by
  obtain ⟨m, hm, kd, pV, pw, pe, pa, l, p₁, p₀, oD, iD, vbD, hPos, hTa, hdu, hvb, hLG⟩ :=
    hRM.2.2.2.2 ρ R oR iR vbR ρR pR u hT hR
  obtain ⟨hV, he, hll, hout⟩ := hLG kd pV pw pe pa l p₁ p₀ rfl
  obtain ⟨hk, hko, hs, hkt⟩ := hout o ho
  obtain ⟨ρD, hPosL⟩ := hPos.exists_posAtL (outP := outPC T X' ws') ρE
  have hposF := (hE'.trans hBd).trans hPosL
  have hJ : (oE' + oB + oD + 10, (CExpr.table l p₁ p₀ : CExpr Q.R.signature)) ∈ leavesFrom c' 0 := by
    refine leavesFrom_posAt hposF.posAt _ ?_
    simp [decoderLeafC, leavesFrom, leafCount, decoderExpr]
  obtain ⟨hpass, hcont⟩ := hleafT _ l p₁ p₀ o hJ hll hkt
  obtain ⟨x₀, hx₀, hch, htr⟩ := decoderLeaf_chainS (T := T) (code := code) (act := act) (inProgram := inPC T X' ws')
    (X := X') (ws := ws') (letterCup := letterCup') (passes := passes') (sm := sm) (tabTurns := tabTurns') (y := y')
    hactOne hposF hV he hk hko hs hcont hkt hpass
  refine ⟨m, kd, x₀, hm, hdu, by rw [← hvb]; exact hx₀, ?_⟩
  have hD : (runTgt ws' (decoderLeafC kd pV pw pe pa l p₁ p₀) (oE' + oB + oD))[o]? =
      some ((oE' + oB + oD + 10, (portWordAt ws' p₁).length + o), false) := by
    simp [decoderLeafC, runTgt, leafCount, decoderExpr, List.getElem?_map, List.getElem?_range hkt]
  have hq := runTgt_tgtAt hTa (oE' + oB) o _ hD
  have hb : holeBnd ws' e' oE' false (pR + o) = some (oE' + oB + oD + 10, (portWordAt ws' p₁).length + o) := by
    rw [hP, hq]; rfl
  rw [holeColours_of hb, privColour_chain hch, htr, SiteColour.push_one]

end Read

end SymPlGH.Paper.Section14Record

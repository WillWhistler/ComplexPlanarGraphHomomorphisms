module

public import SymPlGH.Evaluation.Odd.Record.StrandTurnCoords
public import SymPlGH.Evaluation.Odd.Record.CompatSumBlind
public import SymPlGH.Even.Direct.TransportSel

/-!
# Diagonal strips, summed letters and the range of the text

Lemma 14.34 and Section 12, Lemma 14.23 with Lemma 13.23 (the diagonal law of the cups and
caps) and Lemma 14.37 (the physical letters of the island cores are summed, never selected).

The slots of a strip read the diagonal of its read cup (`CupDiagAt`, `StripDiag`, `StripVanish`); a reader at a slot
other than the selected position vanishes on the selection, as do the read cups and read caps off the diagonal
(`unitOf_readCup_eq`, `unitOf_readCap_eq`); an entry vanishes where its clause fails (`exprCompat_vanish`). The clauses
of a compressed expression read no summed letter (`CExpr.SumBlindC`, with its form at the caps). The internal turn
slots of a node (`internalIdx`) and the tuples of the text whose reader variables are slots of their letters
(`ReadsRange`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced ForcedR OExpr castTarget castSource Letter
  Word readsOn readsSlots readsPos wordCup wordCap readCup readCap wordCapAt railWord dualLetter portWordAt)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

section Compat

variable (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool)

/-- **The slots of a read cup of the word `w` are diagonal**: the reader layer on `w ++ wᵛ` read at the slots, its
positions diagonal of length `n` (Section 14). -/
def CupDiagAt (w : Word) (n : ℕ) (τ : List (Fin d)) : Prop :=
  match readsLabels ((w ++ WordNode.dualWord w).map X.letterOf) τ with
  | some ℓ => TurnDiag n (readsPos _ ℓ)
  | none => False

/-- **The slots of a strip read the diagonal of its read cup**: the strip word `w`, the first half of the target port
word, is read by the reader layer of its read cup in the order `w ++ wᵛ`, and the slots are diagonal (Section 14). -/
def StripDiag (t : ℕ × Bool) (τ : List (Fin d)) : Prop :=
  CupDiagAt X ((portWordAt ws t).take ((portWordAt ws t).length / 2)) ((portWordAt ws t).length / 2) τ

end Compat

section Vanish

variable {X : CompressedExpansion R.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool} {isStrip : ℕ → Bool}

/-- A reader at a slot other than the selected position vanishes on the selection. -/
theorem wordReader_mul_selAt (a : Fin R.letters) (i : Fin (R.readerCount a)) (p : ℕ → ℕ) (hp : p 0 ≠ i.val) :
    R.wordReader a i * R.selAt laws [a] p = 0 := by
  have hw : R.wordReader a i = firstOn (R.readerAt a i.val) Unit := by
    ext ⟨b, y, ⟨⟩⟩ ⟨c, z, ⟨⟩⟩
    simp [firstOn, RecordDatum.wordReader, RecordDatum.readerAt]
  rw [hw, SymPlGH.Record.Direct.selAt_single laws, firstOn_mul, R.readerAt_mul laws]
  ext p q
  simp [firstOn, Ne.symm hp]

variable (hF : ∀ a, Forced R laws (letterCup a)) (hFc : ∀ a, Forced R laws (letterCap a))

include hF in
/-- The unit of a read cup is the unit of the letter cup at the read positions. -/
theorem unitOf_readCup_eq (w : Word) (ℓ : Expr.Labels R.Perms R.readerCount (readCup X.letterOf letterCup w))
    (hc : R.ConsistentNode laws (readCup X.letterOf letterCup w) ℓ) :
    R.unitOf laws (readCup X.letterOf letterCup w) ℓ =
      atUnit (R.regAlgebra laws) (readCupT laws X.letterOf letterCup hF w (readsPos _ ℓ.2.2)) := by
  change atUnit _ (R.termOf laws (Expr.comp (wordCup X.letterOf letterCup w) (readsOn _)) ℓ) = _
  rw [RecordDatum.termOf_comp_of laws _ _ ℓ hc, RecordDatum.termOf_readsOn_of laws _ _ hc.2.1,
    SymPlGH.Record.Direct.forced_unique _ (forced_wordCup_of X.letterOf letterCup hF w) _ _ hc.1
      (exists_consistent_forced (laws := laws) _ (forced_wordCup_of X.letterOf letterCup hF w)).choose_spec]
  rfl

include hFc in
/-- The unit of a read cap is the unit of the letter cap at the read positions. -/
theorem unitOf_readCap_eq (w : Word) (ℓ : Expr.Labels R.Perms R.readerCount (readCap X.letterOf letterCap w))
    (hc : R.ConsistentNode laws (readCap X.letterOf letterCap w) ℓ) :
    R.unitOf laws (readCap X.letterOf letterCap w) ℓ =
      atUnit (R.regAlgebra laws) (readCapT laws X.letterOf letterCap hFc w (readsPos _ ℓ.2.1)) := by
  change atUnit _ (R.termOf laws (Expr.comp (readsOn _) (wordCap X.letterOf letterCap w)) ℓ) = _
  rw [RecordDatum.termOf_comp_of laws _ _ ℓ hc, RecordDatum.termOf_readsOn_of laws _ _ hc.1,
    SymPlGH.Record.Direct.forced_unique _ (forced_wordCap_of X.letterOf letterCap hFc w) _ _ hc.2.1
      (exists_consistent_forced (laws := laws) _ (forced_wordCap_of X.letterOf letterCap hFc w)).choose_spec]
  rfl

end Vanish

section Vanish2

variable {X : CompressedExpansion R.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool} {isStrip : ℕ → Bool}

/-- The first-factor action of zero is zero. -/
theorem onFirst_zero' {Y V V' : Type} [DecidableEq V'] :
    onFirst (0 : Matrix (R.Reg × V) (Y × R.Reg) L.K) V' = 0 := by
  ext p q
  simp [onFirst]

/-- The second-factor action of zero is zero. -/
theorem onSecond_zero' {Y B C : Type} [DecidableEq Y] :
    onSecond Y (0 : Matrix (R.Reg × B) (R.Reg × C) L.K) = 0 := by
  ext p q
  simp [onSecond]

/-- **Off the strands an entry vanishes on the selected input** (Lemmas 14.34 and 14.37): at a consistent labelling of
an expression whose coupons carry positions or are read at their output, lie in read blocks that vanish off their
diagonal or lie before a bounded read after occurrences, whose reader slots do not read its strands; the coupons
carrying positions keep the selected parts off the summed letters, and the compatibility reads no summed letter. At a
composite the image of the first arm splits over the selections of its output agreeing with its output positions off
the summed letters; the second arm vanishes on each of them, its compatibility being the same at all of them. -/
theorem exprCompat_vanish (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    {sm : Fin R.letters → Bool} (couponSel : CouponSelS laws sm couponOut carries) (hk : CouponFlowS sm couponOut) :
    ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v), Expr.VanishNodes laws carries e →
      Expr.SumBlind sm carries e →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount e) (su : SelWord R), su.letters = u → R.ConsistentNode laws e ℓ →
      ¬ ExprCompat laws couponOut carries e ℓ su → R.unitOf laws e ℓ * R.selAt laws u (R.posOf su) = 0
  | _, _, .coupon _, _, _, _, _, _, _, hn => absurd trivial hn
  | _, _, .id _, _, _, _, _, _, _, hn => absurd trivial hn
  | _, _, .read a, _, _, ℓ, su, _, hc, hn => by
      simp only [ExprCompat] at hn
      rw [R.unitOf_read laws a ℓ hc]
      exact wordReader_mul_selAt a ℓ.2 _ hn
  | _, _, .comp (u := u) (v := v) f g, hs, hb, ℓ, su, hsu, hc, hn => by
      by_cases hocc : Expr.occHead carries f = true ∧ Expr.IsReads g
      · simp only [ExprCompat, hocc, and_self, ↓reduceIte, ne_eq, not_not] at hn
        exact hn
      by_cases hcap : Expr.IsReads f ∧ Expr.IsCoupon g
      · simp only [ExprCompat, hocc, hcap, and_self, ↓reduceIte] at hn
        simp only [Expr.VanishNodes, hocc, hcap, and_self, ↓reduceIte] at hs
        exact hs ℓ su hsu hc hn
      by_cases hgate : readSlots f = [] ∧ Expr.IsGateReads g
      · simp only [ExprCompat, hocc, hcap, hgate, and_self, ↓reduceIte] at hn
        simp only [Expr.VanishNodes, hocc, hcap, hgate, and_self, ↓reduceIte] at hs
        exact hs ℓ su hsu hc hn
      by_cases hbd : Expr.BoundedAfter carries f g
      · simp only [ExprCompat, hocc, hcap, hgate, hbd, ↓reduceIte, not_true_eq_false] at hn
      simp only [ExprCompat, hocc, hcap, hgate, hbd, ↓reduceIte] at hn
      simp only [Expr.VanishNodes, hocc, hcap, hgate, hbd, ↓reduceIte] at hs
      simp only [Expr.SumBlind, hocc, hcap, hgate, hbd, ↓reduceIte] at hb
      obtain ⟨hsf, hvf, hvg⟩ := hs
      rw [R.unitOf_comp laws _ _ ℓ hc, Matrix.mul_assoc]
      by_cases hA : ExprCompat laws couponOut carries f ℓ.2.1 su
      · have hB : ¬ ExprCompat laws couponOut carries g ℓ.2.2 (outSel couponOut f ℓ.2.1 su) := fun hB => hn ⟨hA, hB⟩
        have hl1 := letters_outSel couponLetters f ℓ.2.1 su hsu
        have ks := keepsSelS_of_selNodes couponLetters couponSel hk f hsf ℓ.2.1 su hsu hc.1
        rw [sum_selAt_mul laws v (R.unitOf laws f ℓ.2.1 * R.selAt laws u (R.posOf su)), Matrix.mul_sum]
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hagr : AgreeS sm v (R.posOf (outSel couponOut f ℓ.2.1 su)) c.pos
        · -- the second arm vanishes on the selection of `c`, its compatibility being that at the output of the first
          have hBc : ¬ ExprCompat laws couponOut carries g ℓ.2.2 c.toSel := fun hc' =>
            hB (exprCompat_congr couponLetters hk g hb.2 ℓ.2.2 c.toSel _ (RecordDatum.SlotChoice.letters_toSel c) hl1
              (by rw [RecordDatum.SlotChoice.posOf_toSel]; exact hagr.symm) hc')
          have IHg := exprCompat_vanish couponLetters couponSel hk g hvg hb.2 ℓ.2.2 c.toSel
            (RecordDatum.SlotChoice.letters_toSel c) hc.2.1 hBc
          rw [RecordDatum.SlotChoice.posOf_toSel] at IHg
          rw [← Matrix.mul_assoc, IHg, Matrix.zero_mul]
        · rw [ks c.pos hagr, Matrix.mul_zero]
      · have IHf := exprCompat_vanish couponLetters couponSel hk f hvf hb.1 ℓ.2.1 su hsu hc.1 hA
        rw [IHf, Matrix.mul_zero]
  | _, _, .tensor (u := u) (u' := u') f g, hs, hb, ℓ, su, hsu, hc, hn => by
      simp only [ExprCompat] at hn
      have e₁ : SelWord.letters (su.take u.length) = u := by
        rw [SelWord.letters_take, hsu, List.take_left' rfl]
      have e₂ : SelWord.letters (su.drop u.length) = u' := by
        rw [SelWord.letters_drop, hsu, List.drop_left' rfl]
      have hm₁ : (SelWord.move (R.topLabel g ℓ.2.2) (su.take u.length)).letters = u := by
        rw [SelWord.letters_move, e₁]
      have key := R.tensorConj_selIn laws (wordPassage (R.refPassage laws) u) (R.slotNatural_wordPassage laws u)
        (h := R.topLabel g ℓ.2.2) (Z := R.termOf laws f ℓ.2.1) (X := R.termOf laws g ℓ.2.2)
        (Ts := R.selAt laws u (R.posOf (su.take u.length)))
        (Ths := R.selAt laws u (R.movePos (R.topLabel g ℓ.2.2) u (R.posOf (su.take u.length))))
        (St := R.selAt laws u' (R.posOf (su.drop u.length)))
        (R.selAt_rightLin laws u _) (R.selAt_slotAction laws _ u _) (fun x => R.term_twistedLeft laws g ℓ.2.2 x)
      rw [R.unitOf_tensor laws f g ℓ hc, posOf_split su hsu, R.selAt_append laws, Matrix.submatrix_mul_equiv, key]
      have hpm : R.posOf (SelWord.move (R.topLabel g ℓ.2.2) (su.take u.length)) =
          R.movePos (R.topLabel g ℓ.2.2) u (R.posOf (su.take u.length)) := by
        rw [posOf_move, e₁]
      by_cases hA : ExprCompat laws couponOut carries f ℓ.2.1 (SelWord.move (R.topLabel g ℓ.2.2) (su.take u.length))
      · have hB := fun hB => hn ⟨hA, hB⟩
        have IHg := exprCompat_vanish couponLetters couponSel hk g hs.2 hb.2 ℓ.2.2 _ e₂ hc.2.1 hB
        have IHg' : atUnit (R.regAlgebra laws) (R.termOf laws g ℓ.2.2) *
            R.selAt laws u' (R.posOf (su.drop u.length)) = 0 := IHg
        rw [IHg', onSecond_zero', Matrix.mul_zero, Matrix.zero_mul]
        ext p q
        simp
      · have IHf := exprCompat_vanish couponLetters couponSel hk f hs.1 hb.1 ℓ.2.1 _ hm₁ hc.1 hA
        rw [hpm] at IHf
        have IHf' : atUnit (R.regAlgebra laws) (R.termOf laws f ℓ.2.1) *
            R.selAt laws u (R.movePos (R.topLabel g ℓ.2.2) u (R.posOf (su.take u.length))) = 0 := IHf
        rw [IHf', Matrix.zero_mul, onFirst_zero', Matrix.zero_mul, Matrix.zero_mul]
        ext p q
        simp

variable (X ws carries isStrip) in
/-- **An expression blind to the summed letters** (Lemma 14.37): its readers, its reader layers and its caps whose
expansion reads slots read letters that are not summed (the genuine cap of a rail word reads none), the entries of its
tables off the strips are blind to the summed letters, and the leg of a decoder read at its output beside the identity
of its leg is a word of summed letters, a rail. -/
def CExpr.SumBlindC (sm : Fin R.letters → Bool) : CExpr R.signature → Prop
  | .occ _ => True
  | .read a => sm a = false
  | .select ls => ∀ a ∈ ls, sm a = false
  | .identity _ => True
  | .table l s t => isStrip l = false → ∀ (E : Σ u v, OExpr R.signature u v) (ps : List ℕ),
      CExpr.expandVars X ws (.table l s t) = some (E, ps) → Expr.SumBlind sm carries E.2.2
  | .cup _ => True
  | .cap q => ∀ e, X.cap (portWordAt ws q) = some e → readSlots e ≠ [] →
      ∀ a ∈ (WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf, sm a = false
  | .comp f g => CExpr.SumBlindC sm f ∧ CExpr.SumBlindC sm g ∧
      ∀ k ls w, f = .occ k → g = .tensor (.select ls) (.identity w) →
        ∀ a ∈ (portWordAt ws w).map X.letterOf, sm a = true
  | .tensor f g => CExpr.SumBlindC sm f ∧ CExpr.SumBlindC sm g

/-- **A cap whose turns are two per letter reads slots exactly when its word is nonempty.** -/
theorem turnCoords_cap_eq_nil_iff {q : ℕ × Bool}
    (hq : nTurns X ws letterCup (.cap q) = (portWordAt ws q).length + (portWordAt ws q).length) :
    turnCoords X letterCup ws (.cap q) = [] ↔ portWordAt ws q = [] := by
  have hl : (turnCoords X letterCup ws (.cap q)).length = (portWordAt ws q).length + (portWordAt ws q).length := hq
  rw [← List.length_eq_zero_iff, hl, ← List.length_eq_zero_iff (l := portWordAt ws q)]
  omega

/-- **Under the read form the turns of a cap are two per letter.** -/
theorem nTurns_cap_of_read {q : ℕ × Bool}
    (hcap : X.cap (portWordAt ws q) = some (readCap X.letterOf letterCap (portWordAt ws q)))
    (hFc : ∀ a, Forced R laws (letterCap a)) :
    nTurns X ws letterCup (.cap q) = (portWordAt ws q).length + (portWordAt ws q).length := by
  show (turnCoords X letterCup ws (.cap q)).length = _
  simp [turnCoords_cap_read_of (letterCup := letterCup) hcap hFc, SymPlGH.Record.Direct.length_readsSlots,
    SymPlGH.Record.Direct.length_dualWord]

/-- **A cap blind to the summed letters whose expansion reads slots reads letters that are not summed.** -/
theorem unsummed_of_sumBlindC_cap {q : ℕ × Bool} {sm : Fin R.letters → Bool}
    (hb : CExpr.SumBlindC X ws carries isStrip sm (.cap q)) (h0 : turnCoords X letterCup ws (.cap q) ≠ []) :
    ∀ a ∈ (WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf, sm a = false := by
  cases hX : X.cap (portWordAt ws q) with
  | none => exact absurd (by simp only [turnCoords, hX]) h0
  | some e => exact hb e hX (by rwa [turnCoords_cap_of hX] at h0)

/-- **A cap blind to the summed letters whose turns are two per letter reads letters that are not summed.** -/
theorem unsummed_of_sumBlindC_cap_turns {q : ℕ × Bool} {sm : Fin R.letters → Bool}
    (hq : nTurns X ws letterCup (.cap q) = (portWordAt ws q).length + (portWordAt ws q).length)
    (hb : CExpr.SumBlindC X ws carries isStrip sm (.cap q)) :
    ∀ a ∈ (WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf, sm a = false := by
  by_cases h0 : turnCoords X letterCup ws (.cap q) = []
  · have hw := (turnCoords_cap_eq_nil_iff hq).1 h0
    intro a ha
    have hl : ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf).length = 0 := by
      simp [SymPlGH.Record.Direct.length_dualWord, hw]
    exact absurd (List.length_pos_of_mem ha) (by omega)
  · exact unsummed_of_sumBlindC_cap hb h0

end Vanish2

/-! ## The closed expansion: compatibility from a nonzero record, and the uniqueness of the live labelling -/

section Live

variable {X : CompressedExpansion R.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool} {isStrip : ℕ → Bool}

variable (X ws letterCup) in
/-- **The internal turn slots of a node**: the indices, in its tuple of turn slots, of the reader slots of its table
entries that are not tied to a strand of a port (`intl l u v`, positions in `readSlots` of the entry). They are
summed variables of the entry. -/
def internalIdx (intl : ℕ → Word → Word → List ℕ) : CExpr R.signature → List ℕ
  | .comp f g => internalIdx intl f ++ (internalIdx intl g).map (· + nTurns X ws letterCup f)
  | .tensor f g => internalIdx intl f ++ (internalIdx intl g).map (· + nTurns X ws letterCup f)
  | .table l s t => intl l (portWordAt ws s) (portWordAt ws t)
  | _ => []

/-- **A tuple of the variables of an expression whose reader variables are slots of their letters.** -/
def ReadsRange (c : CExpr R.signature) (y : List (Fin d)) : Prop :=
  y.length = nVars c ∧
    ∀ (i : ℕ) (a : Fin R.letters), (CExpr.varKinds c)[i]? = some (some a) →
      ((y[i]?).map Fin.val).getD 0 < R.readerCount a

/-- The read range of a composite restricts to its left factor. -/
theorem readsRange_left {c f g : CExpr R.signature} (hk : CExpr.varKinds c = CExpr.varKinds f ++ CExpr.varKinds g)
    {y : List (Fin d)} (h : ReadsRange c y) : ReadsRange f (y.take (nVars f)) := by
  have hl : y.length = nVars f + nVars g := by rw [h.1]; simp [nVars, hk]
  refine ⟨by simp [hl], fun i a hi => ?_⟩
  have hi' : i < nVars f := (List.getElem?_eq_some_iff.mp hi).1
  rw [List.getElem?_take_of_lt hi']
  exact h.2 i a (by rw [hk, List.getElem?_append_left hi']; exact hi)

/-- The read range of a composite restricts to its right factor. -/
theorem readsRange_right {c f g : CExpr R.signature} (hk : CExpr.varKinds c = CExpr.varKinds f ++ CExpr.varKinds g)
    {y : List (Fin d)} (h : ReadsRange c y) : ReadsRange g (y.drop (nVars f)) := by
  have hl : y.length = nVars f + nVars g := by rw [h.1]; simp [nVars, hk]
  refine ⟨by simp [hl], fun i a hi => ?_⟩
  rw [List.getElem?_drop]
  exact h.2 _ a (by rw [hk, List.getElem?_append_right (by simp [nVars]),
    show nVars f + i - (CExpr.varKinds f).length = i by simp [nVars]]; exact hi)

/-- The reader variables of a tensor product split to its arms. -/
theorem readsRange_tensor {f g : CExpr R.signature} {y : List (Fin d)} (h : ReadsRange (.tensor f g) y) :
    ReadsRange f (y.take (nVars f)) ∧ ReadsRange g (y.drop (nVars f)) :=
  ⟨readsRange_left rfl h, readsRange_right rfl h⟩

/-- The reader variables of a composite split to its factors. -/
theorem readsRange_comp {f g : CExpr R.signature} {y : List (Fin d)} (h : ReadsRange (.comp f g) y) :
    ReadsRange f (y.take (nVars f)) ∧ ReadsRange g (y.drop (nVars f)) :=
  ⟨readsRange_left rfl h, readsRange_right rfl h⟩

/-- The reader variables of an expression with the variables of another. -/
theorem readsRange_same {c c' : CExpr R.signature} (hk : CExpr.varKinds c' = CExpr.varKinds c) {y : List (Fin d)}
    (h : ReadsRange c' y) : ReadsRange c (y.take (nVars c)) :=
  readsRange_left (g := .identity (0, false)) (by rw [hk]; simp [CExpr.varKinds]) h

end Live

end SymPlGH.Evaluation.Odd.Record

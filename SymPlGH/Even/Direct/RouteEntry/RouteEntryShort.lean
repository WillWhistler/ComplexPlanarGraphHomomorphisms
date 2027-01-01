module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntrySmall

/-!
# The short explicit outputs of the leaves and the facts of the environment of the walk at the relift

Lemma 14.37 (the bounds of the walk are taken in the size of its
environment), at the lifts of the letters (Section 14).

The explicit output of a leaf has the letters of its output word when its input has the letters of its input word
(`letters_outSelL`, `letters_outSelL_readsOn`, `letters_outSel`), so it is short where that output word is
(`leafShort_occ`, `leafShort_select`, `leafShort_table`); the retyping of an input keeps its untyped letters
(`letters_den_rtR`). The bound of the explicit words of the walk at the relift is taken at the constant
`K1 = tdCapK1R + KT`, `KT` a bound of the output words of the entries of the table (`tdCapLWK`, `tdWalkCapsRK`), at
turn terms of the oracle each a row of the table of the environment (`exists_otAt_of_range`). The
facts of the environment of the walk at a tuple (the table of the permutations of the words, the context, the
reading of the decorations and the slots) come from the base of the environment (`EnvBase`) at the typed program
(`tdEnvFacts_of_envBase`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB PB lensOf)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef SmallToks ntok)

/-! ## The explicit outputs of the leaves -/

section Short

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms) (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (ws : WordProgram) (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (code : RT.Perms ↪ Fin d)
  (lo : Letter → Fin R₀.letters) (P : DecoProgram)

local notation "AL" => liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons

/-- **A retyped input has the untyped letters of the input**, where retyping keeps the untyped selected words. -/
theorem letters_den_rtR (hact1 : ∀ g, act 1 g = g)
    (hrtD : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
      untypeSel readers un hun (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT lo P l σ)) =
        untypeSel readers un hun (DecoSel.den PT DT σ)) (ρ : H) (τ : (AL).Sel) :
    TSel.letters ((AL).den (rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ τ)) =
      TSel.letters ((AL).den τ) := by
  rw [den_rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P hact1 hrtD]

/-- **The output of an occurrence is short** on an input with the letters of the input word of its coupon, when the
coupons at the lifts output the letters of their output words and the output word of the coupon is short. -/
theorem leafShort_occ {stripL : ℕ → Bool} {LW : ℕ} (Or : ℕ → DecoSel RT RT.Perms)
    (couponLettersL : ∀ ρ k g (tu : TSel readers), TSel.letters tu = R₀.signature.input k →
      TSel.letters (couponOutL ρ k g tu) = R₀.signature.output k)
    (k : Fin R₀.signature.coupons) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AL).Sel)
    (hlet : TSel.letters ((AL).den σ) = R₀.signature.input k) (hlen : (R₀.signature.output k).length ≤ LW) :
    LeafShort laws T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut trLabel hr couponOutL
      code stripL LW Or (.occ k) y off ρ σ := by
  unfold LeafShort
  have h := congrArg List.length (couponLettersL ρ k (((y.head?).bind
    (SymPlGH.Evaluation.Odd.Record.Expr.decodePerm code)).getD 1) _ hlet)
  simp only [TSel.letters, List.length_map] at h
  omega

/-- **The output of a layer of readers is short** on an input with the letters of the layer, when the layer is
short. -/
theorem leafShort_select {stripL : ℕ → Bool} {LW : ℕ} (Or : ℕ → DecoSel RT RT.Perms) (ls : List (Fin R₀.letters))
    (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AL).Sel) (hlet : TSel.letters ((AL).den σ) = ls)
    (hlen : ls.length ≤ LW) :
    LeafShort laws T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut trLabel hr couponOutL
      code stripL LW Or (.select ls) y off ρ σ := by
  unfold LeafShort
  intro ℓ _
  have h := congrArg List.length (T.letters_outSelL_readsOn readers hreaders couponOutL ρ ls ℓ _ hlet)
  simp only [TSel.letters, List.length_map] at h
  omega

/-- **The output of a table entry through its typed image is short** on an input with the typed letters of its input
port word from its left lift, when the coupons of the typed datum output the letters of their output words and the
output port word of every entry of the table is short, at a strip entry at most the two runs of its oracle value and
the cap long. -/
theorem leafShort_table {stripL : ℕ → Bool} {LW : ℕ} (Or : ℕ → DecoSel RT RT.Perms)
    (couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
      (couponOut k g su).letters = RT.signature.output k)
    (l : ℕ) (a b : ℕ × Bool) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AL).Sel)
    (hlet : SelWord.letters (DecoSel.den PT DT σ.1) =
      T.word ((portWordAt ws a).map lo₀) (leftLift T.σ ((portWordAt ws a).map lo₀) ρ))
    (hlen : l ≠ trLabel → stripL l = false → ∀ e, table₀ l (portWordAt ws a) (portWordAt ws b) = some e →
      (portWordAt ws b).length ≤ LW)
    (hlenS : l ≠ trLabel → stripL l = true → ∀ e, table₀ l (portWordAt ws a) (portWordAt ws b) = some e →
      ∃ x y', Or off = .cat x y' ∧ (portWordAt ws b).length ≤ DecoSel.len PT x + DecoSel.len PT y' + LW) :
    LeafShort laws T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut trLabel hr couponOutL
      code stripL LW Or (.table l a b) y off ρ σ := by
  unfold LeafShort
  intro hne e hU ℓ he _
  have h := congrArg List.length (letters_outSel couponLetters (LiftedLetters.typedImage I ρ e hU) ℓ _ hlet)
  rw [T.length_word, List.length_map] at h
  simp only [List.length_map] at h
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · have := hlen hne hs e he
    omega
  · obtain ⟨x, y', hxy, hb⟩ := hlenS hne hs e he
    exact ⟨x, y', hxy, by omega⟩

end Short

/-! ## The caps of the walk at the relift with the output words of the table -/

section Caps

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : EvenProg.LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Fintype H] [DecidableEq H] (d : ℕ)
  (KT : ℕ)

local notation "EL" => EvenProg.WEnvL Tb Gl R₀ H d

/-- **The explicit words of the tokens of the walk at the relift at an environment**: three times its size and
`K1 = tdCapK1R + KT`, and `K0`, `KT` a bound of the output words of the entries of the table. -/
def tdCapLWK (e : EL) : ℕ :=
  3 * ((EvenProg.wenvLBits Tb LB Gl R₀ H d).size e + (tdCapK1R RT H + KT)) + tdCapK0 RT R₀

/-- **The caps of the walk at the relift at an environment with the output words of the table** (Section 14): at
`K0 = tdCapK0`, `K1 = tdCapK1R + KT`, the bounds `tdCapLWK`, `tdCapJBR`, `tdCapΩ` satisfy the hypotheses `hLW`, `hJB`,
`hKn` of the walk facts, the turn terms of the oracle, each a row of the table of the environment, are small, and the
explicit words of at most the size of the environment, the output words of the untyped coupons and the words of at
most `KT` letters are within `tdCapLWK` (`smallToks_otAt`, `orTab_size_le_envL`, `prog_length_le_envL`). -/
theorem tdWalkCapsRK [Nonempty H] (e : EL) {P : DecoProgram} {lens : List ℕ} {vals : List RT.Perms}
    (hctx : e.2.2.1.1.1 = (P, lens, vals)) (Or : ℕ → DecoSel RT RT.Perms)
    (hturns : ∀ off, ∃ o, EvenProg.otAt e.2.2.2.2.1 o = (Or off).tokens) :
    tdCapLWK Tb LB Gl R₀ H d KT e ≤ 3 * ((EvenProg.wenvLBits Tb LB Gl R₀ H d).size e + (tdCapK1R RT H + KT)) +
        tdCapK0 RT R₀ ∧
      Nat.size (tdCapJBR Tb LB Gl R₀ H d e) ≤ (EvenProg.wenvLBits Tb LB Gl R₀ H d).size e + (tdCapK1R RT H + KT) ∧
      tdCapΩ Tb LB Gl R₀ H d e + 6 * P.length + 3 ≤
        20 * ((EvenProg.wenvLBits Tb LB Gl R₀ H d).size e + (tdCapK1R RT H + KT)) + 6 ∧
      1 ≤ tdCapLWK Tb LB Gl R₀ H d KT e ∧
      (∀ off, SmallToks (tdCapLWK Tb LB Gl R₀ H d KT e) (tdCapJBR Tb LB Gl R₀ H d e) (Or off)) ∧
      (∀ off, ntok (Or off) ≤ tdCapΩ Tb LB Gl R₀ H d e) ∧
      (∀ k, (R₀.signature.output k).length ≤ tdCapLWK Tb LB Gl R₀ H d KT e) ∧
      (∀ n, n ≤ (EvenProg.wenvLBits Tb LB Gl R₀ H d).size e → n ≤ tdCapLWK Tb LB Gl R₀ H d KT e) ∧
      KT ≤ tdCapLWK Tb LB Gl R₀ H d KT e := by
  have hO := orTab_size_le_envL Tb LB Gl R₀ H d e
  have hP := prog_length_le_envL Tb LB Gl R₀ H d e hctx
  have hJB := size_tdCapJBR_le Tb LB Gl R₀ H d e
  have hOr : ∀ off, SmallToks ((EvenProg.otabBits RT).size e.2.2.2.2.1 + (EvenProg.tokBits RT).size
      (EvenProg.litTok [])) (2 ^ ((EvenProg.otabBits RT).size e.2.2.2.2.1 + (EvenProg.tokBits RT).size
        (EvenProg.litTok [])) - 1) (Or off) ∧ ntok (Or off) ≤ (EvenProg.otabBits RT).size e.2.2.2.2.1 + 1 :=
    fun off => by
      obtain ⟨o, ho⟩ := hturns off
      exact EvenProg.smallToks_otAt e.2.2.2.2.1 o (Or off) ho.symm
  refine ⟨le_rfl, by omega, ?_, ?_, fun off => (hOr off).1.mono ?_ ?_, fun off => (hOr off).2.trans ?_, fun k => ?_,
    fun n hn => ?_, ?_⟩
  · unfold tdCapΩ
    omega
  · unfold tdCapLWK tdCapK1R tdCapK1
    omega
  · unfold tdCapLWK tdCapK1R tdCapK1
    omega
  · calc 2 ^ ((EvenProg.otabBits RT).size e.2.2.2.2.1 + (EvenProg.tokBits RT).size (EvenProg.litTok [])) - 1
        ≤ tdCapJB Tb LB Gl R₀ H d e := by
          unfold tdCapJB tdCapK1
          exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (by omega)) 1
      _ ≤ tdCapJBR Tb LB Gl R₀ H d e := Nat.le_mul_of_pos_left _ Fintype.card_pos
  · unfold tdCapΩ
    omega
  · have := output_length_le_tdCapK0 RT R₀ k
    unfold tdCapLWK
    omega
  · unfold tdCapLWK
    omega
  · unfold tdCapLWK
    omega

end Caps

/-! ## The facts of the environment of the walk -/

section Env

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : EvenProg.LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H]
  (d : ℕ) (T : LiftedLetters RT R₀.letters H) (un : Fin RT.letters → Fin R₀.letters)
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) {d₀ : ℕ}
  (code₀ : R₀.Perms ↪ Fin d₀) (act : H → RT.Perms → RT.Perms) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) (D₀ : DecoReading R₀)
  (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a) (vz : ℕ → RT.Perms) (κ : ℕ → H)
  (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
  (hlo : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x)) (hunlo : ∀ l a, un (T.lo l a) = a)

include hmate hdual hlo hunlo in
/-- **The facts of the environment of the walk at a tuple** (Lemma 14.37): at the
environment of the leaves of an expression, a decorated program `P₀`, a tuple and a base that is the base of the
environment at the typed program of `P₀` and the typed reading (`EnvBase`, with the typed values of the decorations),
the table of the permutations of the words reads every reference of the typed program (`htab`), the context is the
typed program with its lengths and values (`hctx`), fits the reading (`hfits`), whose decorations are those values
(`hvals`), and the slots of the words are their slots at the reading (`hsl`, `hks`). -/
theorem tdEnvFacts_of_envBase (P₀ : DecoProgram) (c : CExpr R₀.signature) (y : List (Fin d))
    (b : EvenProg.TDBase Tb Gl) {e : EvenProg.WEnvL Tb Gl R₀ H d}
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {Ks : ℕ} {y' : List (Fin d)} {c' : CExpr RT.signature}
    (EB : EvenProg.EnvBase Tb Gl code y' c' (typedDecoProgram T X.letterOf tl P₀)
      (tdReading D₀ loT un hcount vz P₀ act κ) (lensOf (typedDecoProgram T X.letterOf tl P₀))
      (typedDecoVals vz P₀ act κ) Ks (EvenProg.tdEnv Tb Gl code (typedDecoProgram T X.letterOf tl P₀) c' y' b)) :
    TabReads T un (typedDecoProgram T X.letterOf tl P₀) (tdReading D₀ loT un hcount vz P₀ act κ) e.2.1.2 ∧
      e.2.2.1.1.1 = (typedDecoProgram T X.letterOf tl P₀, lensOf (typedDecoProgram T X.letterOf tl P₀),
        typedDecoVals vz P₀ act κ) ∧
      EvenProg.DCtx.Fits (typedDecoProgram T X.letterOf tl P₀, lensOf (typedDecoProgram T X.letterOf tl P₀),
        typedDecoVals vz P₀ act κ) (tdReading D₀ loT un hcount vz P₀ act κ) ∧
      (∀ k, (tdReading D₀ loT un hcount vz P₀ act κ).decoVal k = (typedDecoVals vz P₀ act κ).getD k 1) ∧
      (∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots =
        EvenProg.wordSlots Ks (tdReading D₀ loT un hcount vz P₀ act κ) ((typedDecoProgram T X.letterOf tl P₀).word j)) ∧
      1 ≤ Ks := by
  subst he
  rw [EvenProg.envLP_run]
  exact ⟨tabReads_typed T un X tl P₀ (tdReading D₀ loT un hcount vz P₀ act κ) hmate hdual hlo hunlo, EB.ctx, EB.fits,
    fun k => (typedDecoVals_getD vz P₀ act κ k).symm, EB.slots, EB.ks⟩

end Env

end SymPlGH.Record.Direct

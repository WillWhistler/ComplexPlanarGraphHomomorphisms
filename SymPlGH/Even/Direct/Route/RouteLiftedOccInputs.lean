module

public import SymPlGH.Even.Direct.Route.RouteLiftedNodeInputs
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLiftedRows

/-!
# The occurrence facts of the strands at the lifts and the node facts from the typed datum

Lemma 14.24 (the coupons carrying positions), Section 12 and Lemmas 14.36 and 14.37, read in the labelled frame of
Section 13.

The occurrences at the lifts output the untyped selected words of the outputs of their typed coupons on the typed
selected words of their inputs (`hco`, the coupon outputs at the lifts of the coupon outputs of the typed datum). So:

* `couponFlowSL_of_typed`: every occurrence carries the positions off the summed letters at the lifts where the typed
  coupons do, whatever its twist: the positions of a selected word are those of its typed selected word;
* `couponSelSL_of_typed`: the coupons carrying positions keep the selected parts off the summed letters at the lifts
  where their typed coupons do, the coupons carrying positions being untwisted (Section 13: the passages of the rails
  and the copies of the rail letters have `d_f = 1`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (OExpr)

namespace LiftedLetters

/-! ## The occurrences -/

section Occurrences

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (sm : Fin R₀.letters → Bool) (smT : Fin RT.letters → Bool)
  (hsm : ∀ l a, smT (T.lo l a) = sm a)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (laws : RT.Laws) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (B : H → Matrix RT.Reg RT.Reg L.K) (hB1 : B 1 = 1) (act : H → RT.Perms → RT.Perms) (hact : ∀ g, act 1 g = g)
  (couponOutT : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (hco : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
    couponOutT (I.coupon ρ k) g (T.selWord R₀.readerCount hreaders tu (leftLift T.σ (R₀.signature.input k) ρ)) =
      T.selWord R₀.readerCount hreaders (couponOutL ρ k g tu) (leftLift T.σ (R₀.signature.output k) ρ))
  (couponLettersL : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
    TSel.letters (couponOutL ρ k g tu) = R₀.signature.output k)

include hsm hco in
/-- **Every occurrence carries the positions off the summed letters at the lifts** where the typed coupons do
(Lemmas 14.36 and 14.37): the positions of a selected word at a lift are those of its typed selected
word, and agreement off
the summed letters on a typed word is agreement on its untyped word. -/
theorem couponFlowSL_of_typed (couponFlowT : CouponFlowS smT couponOutT) : CouponFlowSL sm couponOutL := by
  intro ρ k g tu tu' htu htu' ha
  have key := couponFlowT (I.coupon ρ k) g
    (T.selWord R₀.readerCount hreaders tu (leftLift T.σ (R₀.signature.input k) ρ))
    (T.selWord R₀.readerCount hreaders tu' (leftLift T.σ (R₀.signature.input k) ρ))
    ((T.letters_selWord R₀.readerCount hreaders tu _ htu).trans (I.input ρ k).symm)
    ((T.letters_selWord R₀.readerCount hreaders tu' _ htu').trans (I.input ρ k).symm)
    (by
      rw [I.input ρ k, T.posOf_selWord R₀.readerCount hreaders, T.posOf_selWord R₀.readerCount hreaders]
      exact (T.agreeS_word_iff sm smT hsm _ _ _ _).mpr ha)
  rw [hco ρ k g tu htu, hco ρ k g tu' htu', I.output ρ k, T.posOf_selWord R₀.readerCount hreaders,
    T.posOf_selWord R₀.readerCount hreaders] at key
  exact (T.agreeS_word_iff sm smT hsm _ _ _ _).mp key

omit [Group H] in
/-- **A coupon carrying positions keeps the selected parts off the summed letters** (`CouponSelS`). -/
theorem keepsSelS_coupon_of_couponSelS {carriesT : Fin RT.signature.coupons → Bool}
    (couponSelT : CouponSelS laws smT couponOutT carriesT) (k : Fin RT.signature.coupons) (hk : carriesT k = true) :
    KeepsSelS laws smT couponOutT (Expr.coupon k) :=
  fun ℓ su hsu hc => couponSelT k hk ℓ su hsu hc

include hsm hB1 hact hco couponLettersL in
/-- **The coupons carrying positions keep the selected parts off the summed letters at the lifts** where their typed
coupons do (Lemma 14.24 at the lifts): a coupon carrying positions is untwisted, its typed image is its typed coupon,
which carries positions too. -/
theorem couponSelSL_of_typed {carriesT : Fin RT.signature.coupons → Bool} (carries : Fin R₀.signature.coupons → Bool)
    (hcar : ∀ ρ k, carriesT (I.coupon ρ k) = carries k)
    (hcarU : ∀ k, carries k = true → Expr.Untwisted T.σ (Expr.coupon (S := R₀.signature) k))
    (couponSelT : CouponSelS laws smT couponOutT carriesT) :
    T.CouponSelSL laws sm hreaders couponOutL mat B act carries := by
  intro k hk ρ g tu htu hc
  have hU := hcarU k hk
  exact T.keepsSelSL_of_typed sm smT hsm I laws hreaders B hB1 act hact couponOutT couponOutL hco couponLettersL
    (Expr.coupon k) hU (fun ρ' => SymPlGH.Record.Direct.keepsSelS_of_sigma
      (SymPlGH.Record.Direct.sigma_typedImage_coupon I ρ' k hU)
      (keepsSelS_coupon_of_couponSelS smT laws couponOutT couponSelT _ ((hcar ρ' k).trans hk))) ρ g tu htu hc

end Occurrences

/-! ## The node facts of the strands at the lifts from the typed datum -/

section Assembly

open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram ForcedR Letter Word readCup readCap wordCapAt
  dualLetter railWord)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (sm : Fin R₀.letters → Bool) (smT : Fin RT.letters → Bool)
  (hsm : ∀ l a, smT (T.lo l a) = sm a)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (laws : RT.Laws) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (B : H → Matrix RT.Reg RT.Reg L.K) (hB1 : B 1 = 1) (act : H → RT.Perms → RT.Perms) (hact : ∀ g, act 1 g = g)
  (couponOutT : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (hco : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
    couponOutT (I.coupon ρ k) g (T.selWord R₀.readerCount hreaders tu (leftLift T.σ (R₀.signature.input k) ρ)) =
      T.selWord R₀.readerCount hreaders (couponOutL ρ k g tu) (leftLift T.σ (R₀.signature.output k) ρ))
  (couponLettersL : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
    TSel.letters (couponOutL ρ k g tu) = R₀.signature.output k)
  (carriesT : Fin RT.signature.coupons → Bool) (carries : Fin R₀.signature.coupons → Bool)
  (couponLettersT : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
    (couponOutT k g su).letters = RT.signature.output k)
  (couponSelT : CouponSelS laws smT couponOutT carriesT) (couponFlowT : CouponFlowS smT couponOutT)
  (hcar : ∀ ρ k, carriesT (I.coupon ρ k) = carries k)
  (hcarU : ∀ k, carries k = true → Expr.Untwisted T.σ (Expr.coupon (S := R₀.signature) k))
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (isStrip : ℕ → Bool)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] [])
  (rail : Letter → Bool) {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, R₀.readerCount a ≤ d)
  (hrT : ∀ a, RT.readerCount a ≤ d) (inProgram outP : CExpr R₀.signature → H)
  (hXU : ∀ l us vs e, X.table l us vs = some e → Expr.Untwisted T.σ e)
  (hXF : ∀ l us vs e, X.table l us vs = some e → ∀ ρ h, ForcedR RT laws (typedImage I ρ e h))
  (hXK : ∀ l us vs e, X.table l us vs = some e → ∀ ρ h, KeepsSelS laws smT couponOutT (typedImage I ρ e h))
  (hXV : ∀ l us vs e, X.table l us vs = some e → isStrip l = false → ∀ ρ h,
    Expr.VanishNodes laws carriesT (typedImage I ρ e h))
  (hXB : ∀ l us vs e, X.table l us vs = some e → isStrip l = false → Expr.SumBlind sm carries e → ∀ ρ h,
    Expr.SumBlind smT carriesT (typedImage I ρ e h))
  (hstripL : ∀ l, isStrip l = true → ∀ (s t : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws (.table l s t) = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2)
    (τ : List (Fin d)) (tu : TSel R₀.readerCount),
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat B act R₀.readerCount ρ E.2.2 ℓ →
    Agrees code hr E.2.2 ℓ (readSlots E.2.2) τ → tu.letters = E.1 → ¬ StripDiag X ws t τ →
    T.unitL laws mat B R₀.readerCount hreaders ρ E.2.2 ℓ * T.selAtL laws E.1 (leftLift T.σ E.1 ρ) tu.pos = 0)
  (hcupK : ∀ W e, X.cup W = some e → ∃ h : Expr.Untwisted T.σ e, ∀ ρ,
    KeepsSelS laws smT couponOutT (typedImage I ρ e h))
  (hcupU : ∀ w, Expr.Untwisted T.σ (readCup X.letterOf letterCup w))
  (hcupV : ∀ (w : Word) (ρ : H) (h : Expr.Untwisted T.σ (readCup X.letterOf letterCup w))
    (ℓT : Expr.Labels RT.Perms RT.readerCount (typedImage I ρ (readCup X.letterOf letterCup w) h))
    (τ : List (Fin d)), RT.ConsistentNode laws (typedImage I ρ (readCup X.letterOf letterCup w) h) ℓT →
    Agrees code hrT (typedImage I ρ (readCup X.letterOf letterCup w) h) ℓT
      (readSlots (typedImage I ρ (readCup X.letterOf letterCup w) h)) τ →
    ¬ TurnDiag w.length (slotPos τ) → RT.unitOf laws (typedImage I ρ (readCup X.letterOf letterCup w) h) ℓT = 0)
  (hcupF : ∀ (w : Word) (ρ : H) (h : Expr.Untwisted T.σ (readCup X.letterOf letterCup w)),
    ForcedR RT laws (typedImage I ρ (readCup X.letterOf letterCup w) h))
  (hcapRU : ∀ w, Expr.Untwisted T.σ (readCap X.letterOf letterCap w))
  (hcapV : ∀ (w : Word), railWord rail w = false → ∀ (ρ : H) (h : Expr.Untwisted T.σ (readCap X.letterOf letterCap w))
    (ℓT : Expr.Labels RT.Perms RT.readerCount (typedImage I ρ (readCap X.letterOf letterCap w) h))
    (τ : List (Fin d)), RT.ConsistentNode laws (typedImage I ρ (readCap X.letterOf letterCap w) h) ℓT →
    Agrees code hrT (typedImage I ρ (readCap X.letterOf letterCap w) h) ℓT
      (readSlots (typedImage I ρ (readCap X.letterOf letterCap w) h)) τ →
    ¬ TurnDiag w.length (slotPos τ) → RT.unitOf laws (typedImage I ρ (readCap X.letterOf letterCap w) h) ℓT = 0)
  (hcapU : ∀ w, Expr.Untwisted T.σ (wordCapAt X.letterOf letterCap rail w))
  (hcapF : ∀ (w : Word) (ρ : H) (h : Expr.Untwisted T.σ (wordCapAt X.letterOf letterCap rail w)),
    ForcedR RT laws (typedImage I ρ (wordCapAt X.letterOf letterCap rail w) h))
  (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
  (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
  (htop : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v}
    {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2),
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat B act R₀.readerCount ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1)

include hsm hB1 hact hco couponLettersL couponLettersT couponSelT couponFlowT hcar hcarU hXU hXF hXK hXV hXB hstripL
  hcupK hcupU hcupV hcupF hcapRU hcapV hcapU hcapF hinP houtP htop in
/-- **The node facts of the strands at the lifts** (`LiftedStrandInputs`; Lemmas 14.36 and 14.37 at the lifts, the
case `t = 1` of Section 13 at the untwisted nodes): at the table clause and output read through the typed images
(`liftTabC`, `liftTabF`), from the facts of the typed images of the untwisted table entries, read cups and caps (kept
selected parts, vanishing off the strands and off the diagonals, forced labels), the coupon laws of the typed datum,
the coupon outputs at the lifts fitting the typed ones (`hco`), the coupons carrying positions untwisted, and the laws
of the top labels (`htop`, `hinP`, `houtP`). -/
theorem liftedStrandInputs_of_typed :
    T.LiftedStrandInputs laws sm hreaders couponOutL mat B act X ws letterCup letterCap rail code hr carries isStrip
      inProgram outP (T.liftTabC I laws hreaders X ws isStrip couponOutT carriesT)
      (T.liftTabF I laws hreaders X ws couponOutL) where
  couponLetters := couponLettersL
  couponSel := T.couponSelSL_of_typed sm smT hsm I laws hreaders B hB1 act hact couponOutT couponOutL hco
    couponLettersL carries hcar hcarU couponSelT
  couponFlow := T.couponFlowSL_of_typed sm smT hsm I hreaders couponOutT couponOutL hco couponFlowT
  wordKeeps := T.liftWordKeeps sm smT hsm I laws hreaders B hB1 act hact couponOutT couponOutL hco couponLettersL X ws
    hXU hXK hcupK
  cupVanish := fun w ρ ℓ τ hc hy hn => T.unitL_eq_zero_of_slots I laws hreaders B hB1 act hact code hr hrT ρ
    (readCup X.letterOf letterCup w) (hcupU w) (fun τ => TurnDiag w.length (slotPos τ)) (hcupV w ρ (hcupU w)) ℓ τ hc
    hy hn
  capVanish := fun w hw ρ ℓ τ hc hy hn => T.unitL_eq_zero_of_slots I laws hreaders B hB1 act hact code hr hrT ρ
    (readCap X.letterOf letterCap w) (hcapRU w) (fun τ => TurnDiag w.length (slotPos τ)) (hcapV w hw ρ (hcapRU w)) ℓ
    τ hc hy hn
  cupLabels := fun w ρ ℓ ℓ' τ hc hc' hy hy' => T.labels_eq_of_slots I laws hreaders B hB1 act hact code hr hrT ρ
    (readCup X.letterOf letterCup w) (hcupU w) (hcupF w ρ (hcupU w)) ℓ ℓ' τ hc hc' hy hy'
  capLabels := fun w ρ ℓ ℓ' τ hc hc' hy hy' => T.labels_eq_of_slots I laws hreaders B hB1 act hact code hr hrT ρ
    (wordCapAt X.letterOf letterCap rail w) (hcapU w) (hcapF w ρ (hcapU w)) ℓ ℓ' τ hc hc' hy hy'
  tableVanish := fun l s t _ _ hE hbl ρ ℓ τ tu hc hy htu hn => T.liftTabC_vanish I laws hreaders B hB1 act hact code
    hr hrT hXU hXF couponLettersT smT couponSelT couponFlowT sm carries hXV hXB hstripL l s t hE hbl ρ ℓ τ tu hc hy htu
    hn
  tableCongr := fun l s t _ _ hE hbl ρ τ tu tu' htu htu' ha hC => T.liftTabC_congr I laws hreaders hXU couponLettersT
    smT couponFlowT sm hsm carries hXB l s t hE hbl ρ τ tu tu' htu htu' ha hC
  tableFlow := fun l s t _ _ hE ρ ℓ τ tu hc hy _ => T.liftTabF_flow I laws hreaders B hB1 act hact code hr hrT hXU hXF
    l s t hE ρ ℓ τ tu hc hy
  tableLabels := fun l s t _ _ hE ρ ℓ ℓ' τ hc hc' hy hy' => T.liftTab_labels I laws hreaders B hB1 act hact code hr
    hrT hXU hXF l s t hE ρ ℓ ℓ' τ hc hc' hy hy'
  top := fun c _ _ hE ρ ℓ y hc hy => topCL_spec code act inProgram outP ws hr
    (liftedSelLaws_lift (laws := laws) (A := B) (act := act) T R₀.readerCount hreaders mat couponOutL couponLettersL)
    hinP houtP htop c hE ρ ℓ y hc hy

end Assembly

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record

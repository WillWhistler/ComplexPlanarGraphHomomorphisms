module

public import SymPlGH.Evaluation.Odd.Record.LiftedStrandInputs
public import SymPlGH.Even.Direct.Typed.TypedImageSel
public import SymPlGH.Even.Direct.Typed.TypedWordNodes
public import SymPlGH.Even.Direct.EntryLinks
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStrandCompat
public import SymPlGH.Evaluation.Odd.Record.StrandTurnCoords
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandLive
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStrandNodes
public import SymPlGH.Even.Direct.ExprSigmaFacts

/-!
# The node facts of the strands at the lifts from the typed datum

Section 12 and Lemmas 14.36 and 14.37, read
in the labelled frame of Section 13.

An untwisted expression read at a right lift is an expression of the typed datum, its typed image (Section 13:
`t_f(ρ) = 1` when `d_f = 1`). Its value at the unit at the lift is the value of its typed image, renumbered by the
coordinates of the typed words (`liftUnitOf_typedImage`), its labels are consistent at the lift iff its typed labels are
(`liftConsistentNode_iff_typed`), and the readers of its words at a lift are those of the typed words (`selAtL`). So the
facts of the strands of the typed images give those of the untwisted expressions at the lifts (the case `t = 1`):

* `agreeS_word_iff`: on a typed word, agreement off the summed letters is agreement off the summed letters of its
  untyped word, when the typed summed letters are the summed letters of their untyped letters;
* `selMapSL_of_selMapS`: a map of the typed datum keeping the selected parts off the summed letters keeps them at the
  lifts, renumbered;
* `keepsSelSL_of_typed`: an untwisted expression whose typed image keeps the selected parts off the summed letters at
  every right lift keeps them at the lifts, when the typed coupons output the typed selected words of the coupon
  outputs at the lifts;
* `unitL_eq_zero_of_typed`, `unitL_mul_selAtL_eq_zero_of_typed`: the vanishing of the typed value, alone and on a
  selection;
* `typedLabel_injective`, `agrees_typedLabel_iff`: the typed labels determine the labels and agree with a tuple where
  the labels do.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (OExpr)

namespace LiftedLetters

/-! ## The transfer from the typed datum at the trivial twist -/

section Transfer

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (sm : Fin R₀.letters → Bool) (smT : Fin RT.letters → Bool)
  (hsm : ∀ l a, smT (T.lo l a) = sm a)

include hsm in
/-- **The summed letters of a typed word are those of its untyped word.** -/
theorem smT_word_getElem : ∀ (v : List (Fin R₀.letters)) (l : H) (k : ℕ) (hk : k < (T.word v l).length)
    (hk' : k < v.length), smT (T.word v l)[k] = sm v[k]
  | [], _, _, _, hk' => absurd hk' (Nat.not_lt_zero _)
  | a :: _, l, 0, _, _ => hsm l a
  | a :: v, l, k + 1, hk, hk' => by
      have hk₁ : k < (T.word v (T.σ a * l)).length := by
        simpa [LiftedLetters.word] using hk
      have hk₁' : k < v.length := by simpa using hk'
      simpa [LiftedLetters.word] using smT_word_getElem v (T.σ a * l) k hk₁ hk₁'

include hsm in
/-- **Agreement off the summed letters on a typed word is agreement off the summed letters on its untyped word.** -/
theorem agreeS_word_iff (v : List (Fin R₀.letters)) (l : H) (q r : ℕ → ℕ) :
    AgreeS smT (T.word v l) q r ↔ AgreeS sm v q r := by
  constructor
  · intro h k hk hs
    have hk' : k < (T.word v l).length := by rw [T.length_word]; exact hk
    exact h k hk' (by rw [T.smT_word_getElem sm smT hsm v l k hk' hk]; exact hs)
  · intro h k hk hs
    have hk' : k < v.length := by rw [← T.length_word v l]; exact hk
    exact h k hk' (by rw [← T.smT_word_getElem sm smT hsm v l k hk hk']; exact hs)

include hsm in
/-- **A map of the typed datum keeping the selected parts off the summed letters keeps them at the lifts**, read on the
coordinates of the untyped words (the readers of an untyped word at a lift are those of its typed word). -/
theorem selMapSL_of_selMapS (laws : RT.Laws) {u v : List (Fin R₀.letters)} (l l' : H)
    {X : Matrix (RT.Reg × WordIdx RT.letterDim (T.word v l')) (RT.Reg × WordIdx RT.letterDim (T.word u l)) L.K}
    {p q : ℕ → ℕ} (hX : SelMapS laws smT X p q) :
    T.SelMapSL laws sm (X.submatrix (renumRow (T.wordEquiv v l').symm) (renumRow (T.wordEquiv u l).symm)) l p l'
      q := by
  intro r hr
  have h0 := hX r (fun h => hr ((T.agreeS_word_iff sm smT hsm v l' q r).mp h))
  let ev : RT.Reg × WordIdx T.dim v ≃ RT.Reg × WordIdx RT.letterDim (T.word v l') :=
    (Equiv.refl RT.Reg).prodCongr (T.wordEquiv v l').symm
  let eu : RT.Reg × WordIdx T.dim u ≃ RT.Reg × WordIdx RT.letterDim (T.word u l) :=
    (Equiv.refl RT.Reg).prodCongr (T.wordEquiv u l).symm
  have hsv : T.selAtL laws v l' r = (RT.selAt laws (T.word v l') r).submatrix ev ev := rfl
  have hsu : T.selAtL laws u l p = (RT.selAt laws (T.word u l) p).submatrix eu eu := rfl
  have hY : X.submatrix (renumRow (T.wordEquiv v l').symm) (renumRow (T.wordEquiv u l).symm) = X.submatrix ev eu :=
    rfl
  rw [hsv, hsu, hY, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h0, Matrix.submatrix_zero]
  rfl

variable {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (laws : RT.Laws) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (B : H → Matrix RT.Reg RT.Reg L.K) (hB1 : B 1 = 1) (act : H → RT.Perms → RT.Perms) (hact : ∀ g, act 1 g = g)

include hB1 in
/-- **The value at the lifts of an untwisted expression vanishes where the value of its typed image does.** -/
theorem unitL_eq_zero_of_typed (ρ : H) {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v)
    (h : Expr.Untwisted T.σ e) (ℓ : Expr.Labels RT.Perms R₀.readerCount e)
    (h0 : RT.unitOf laws (typedImage I ρ e h) (typedLabel I R₀.readerCount hreaders ρ e h ℓ) = 0) :
    T.unitL laws mat B R₀.readerCount hreaders ρ e ℓ = 0 := by
  show RT.liftUnitOf laws T.dim T.σ (T.passage laws) mat B R₀.readerCount (T.liftedReader R₀.readerCount hreaders) ρ e
    ℓ = 0
  rw [liftUnitOf_typedImage I laws R₀.readerCount hreaders B hB1 ρ e h ℓ, h0, Matrix.submatrix_zero]
  rfl

include hB1 in
/-- **The value at the lifts of an untwisted expression vanishes on a selection at the left lift of its input** where
the value of its typed image vanishes on the selection of the typed word at the same positions. -/
theorem unitL_mul_selAtL_eq_zero_of_typed (ρ : H) {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v)
    (h : Expr.Untwisted T.σ e) (ℓ : Expr.Labels RT.Perms R₀.readerCount e) (p : ℕ → ℕ)
    (h0 : RT.unitOf laws (typedImage I ρ e h) (typedLabel I R₀.readerCount hreaders ρ e h ℓ) *
      RT.selAt laws (T.word u (leftLift T.σ u ρ)) p = 0) :
    T.unitL laws mat B R₀.readerCount hreaders ρ e ℓ * T.selAtL laws u (leftLift T.σ u ρ) p = 0 := by
  show RT.liftUnitOf laws T.dim T.σ (T.passage laws) mat B R₀.readerCount (T.liftedReader R₀.readerCount hreaders) ρ e
    ℓ * T.selAtL laws u (leftLift T.σ u ρ) p = 0
  let ev : RT.Reg × WordIdx T.dim v ≃ RT.Reg × WordIdx RT.letterDim (T.word v (leftLift T.σ v ρ)) :=
    (Equiv.refl RT.Reg).prodCongr (T.wordEquiv v (leftLift T.σ v ρ)).symm
  let eu : RT.Reg × WordIdx T.dim u ≃ RT.Reg × WordIdx RT.letterDim (T.word u (leftLift T.σ u ρ)) :=
    (Equiv.refl RT.Reg).prodCongr (T.wordEquiv u (leftLift T.σ u ρ)).symm
  have hsu : T.selAtL laws u (leftLift T.σ u ρ) p =
      (RT.selAt laws (T.word u (leftLift T.σ u ρ)) p).submatrix eu eu := rfl
  rw [liftUnitOf_typedImage I laws R₀.readerCount hreaders B hB1 ρ e h ℓ, hsu]
  change (RT.unitOf laws (typedImage I ρ e h) (typedLabel I R₀.readerCount hreaders ρ e h ℓ)).submatrix ev eu *
      (RT.selAt laws (T.word u (leftLift T.σ u ρ)) p).submatrix eu eu = 0
  rw [Matrix.submatrix_mul_equiv, h0, Matrix.submatrix_zero]
  rfl

/-- **The typed labels determine the labels.** -/
theorem typedLabel_injective (ρ : H) {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v)
    (h : Expr.Untwisted T.σ e) {ℓ ℓ' : Expr.Labels RT.Perms R₀.readerCount e}
    (he : typedLabel I R₀.readerCount hreaders ρ e h ℓ = typedLabel I R₀.readerCount hreaders ρ e h ℓ') : ℓ = ℓ' :=
  (typedLabels I R₀.readerCount hreaders ρ e h).injective he

/-- **The typed labels agree with a tuple where the labels do** (the typed labels have the code of the labels). -/
theorem agrees_typedLabel_iff {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, R₀.readerCount a ≤ d)
    (hrT : ∀ a, RT.readerCount a ≤ d) (ρ : H) {u v : List (Fin R₀.letters)} (e : OExpr R₀.signature u v)
    (h : Expr.Untwisted T.σ e) (ℓ : Expr.Labels RT.Perms R₀.readerCount e) (ps : List ℕ) (y : List (Fin d)) :
    Agrees code hrT (typedImage I ρ e h) (typedLabel I R₀.readerCount hreaders ρ e h ℓ) ps y ↔
      Agrees code hr e ℓ ps y := by
  unfold Agrees
  rw [SymPlGH.Record.Direct.encode_typedLabel I code R₀.readerCount hreaders hr hrT ρ e h ℓ]

variable (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (hco : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
    couponOut (I.coupon ρ k) g (T.selWord R₀.readerCount hreaders tu (leftLift T.σ (R₀.signature.input k) ρ)) =
      T.selWord R₀.readerCount hreaders (couponOutL ρ k g tu) (leftLift T.σ (R₀.signature.output k) ρ))
  (couponLettersL : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
    TSel.letters (couponOutL ρ k g tu) = R₀.signature.output k)

include hsm hB1 hact hco couponLettersL in
/-- **An untwisted expression keeps the selected parts off the summed letters at the lifts** when its typed image keeps
them at every right lift (Section 13 at `t = 1`): the typed image carries the consistent typed labels, outputs
the typed selected word of the output at the lifts on the typed selected word of the input, and its value is the value
at the lifts renumbered. -/
theorem keepsSelSL_of_typed {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v) (hU : Expr.Untwisted T.σ e)
    (hK : ∀ ρ, KeepsSelS laws smT couponOut (typedImage I ρ e hU)) :
    T.KeepsSelSL laws sm hreaders couponOutL mat B act e := by
  intro ρ ℓ tu htu hc
  have hc' := (liftConsistentNode_iff_typed I laws R₀.readerCount hreaders B hB1 act hact ρ e hU ℓ).mp hc
  have key := hK ρ (typedLabel I R₀.readerCount hreaders ρ e hU ℓ)
    (T.selWord R₀.readerCount hreaders tu (leftLift T.σ u ρ)) (T.letters_selWord R₀.readerCount hreaders tu _ htu) hc'
  rw [T.outSel_typedImage R₀.readerCount hreaders I couponOut couponOutL hco couponLettersL ρ e hU ℓ tu htu,
    T.posOf_selWord R₀.readerCount hreaders, T.posOf_selWord R₀.readerCount hreaders] at key
  show T.SelMapSL laws sm (RT.liftUnitOf laws T.dim T.σ (T.passage laws) mat B R₀.readerCount
    (T.liftedReader R₀.readerCount hreaders) ρ e ℓ) (leftLift T.σ u ρ) tu.pos (leftLift T.σ v ρ)
      (T.outSelL R₀.readerCount hreaders couponOutL ρ e ℓ tu).pos
  rw [liftUnitOf_typedImage I laws R₀.readerCount hreaders B hB1 ρ e hU ℓ]
  exact T.selMapSL_of_selMapS sm smT hsm laws _ _ key

end Transfer

/-! ## The table clause at the lifts -/

section Table

open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram portWordAt ForcedR)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (laws : RT.Laws) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)

/-- **The labels at a lift read from a tuple of slots** (Section 14 at the lifts): the labels whose typed labels are the
labels of the typed image read from the slots. -/
def liftSlotLabels (ρ : H) {u v : List (Fin R₀.letters)} (e : OExpr R₀.signature u v) (h : Expr.Untwisted T.σ e)
    {d : ℕ} (τ : List (Fin d)) : Option (Expr.Labels RT.Perms R₀.readerCount e) :=
  (slotLabels (laws := laws) (typedImage I ρ e h) τ).map
    (typedLabels (G := RT.Perms) I R₀.readerCount hreaders ρ e h).symm

variable (B : H → Matrix RT.Reg RT.Reg L.K) (hB1 : B 1 = 1) (act : H → RT.Perms → RT.Perms) (hact : ∀ g, act 1 g = g)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, R₀.readerCount a ≤ d) (hrT : ∀ a, RT.readerCount a ≤ d)

include hB1 hact hrT in
/-- **The labels at a lift read from the slots are the consistent labels reading them**, when the typed image is
forced up to its read layers (Sections 13 and 14). -/
theorem liftSlotLabels_eq (ρ : H) {u v : List (Fin R₀.letters)} (e : OExpr R₀.signature u v)
    (h : Expr.Untwisted T.σ e) (hF : ForcedR RT laws (typedImage I ρ e h))
    (ℓ : Expr.Labels RT.Perms R₀.readerCount e) (τ : List (Fin d))
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat B act R₀.readerCount ρ e ℓ)
    (hy : Agrees code hr e ℓ (readSlots e) τ) :
    T.liftSlotLabels I laws hreaders ρ e h τ = some ℓ := by
  have hc' := (liftConsistentNode_iff_typed I laws R₀.readerCount hreaders B hB1 act hact ρ e h ℓ).mp hc
  have hy' : Agrees code hrT (typedImage I ρ e h) (typedLabel I R₀.readerCount hreaders ρ e h ℓ)
      (readSlots (typedImage I ρ e h)) τ := by
    rw [SymPlGH.Record.Direct.readSlots_typedImage I ρ e h]
    exact (T.agrees_typedLabel_iff I hreaders code hr hrT ρ e h ℓ _ τ).mpr hy
  unfold liftSlotLabels
  rw [slotLabels_eq (typedImage I ρ e h) hF _ τ hc' (readVals_of_agrees code hrT _ _ τ hy')]
  exact congrArg some ((typedLabels (G := RT.Perms) I R₀.readerCount hreaders ρ e h).symm_apply_apply ℓ)

variable (X : CompressedExpansion R₀.signature) (ws : WordProgram) (isStrip : ℕ → Bool)
  (couponOutT : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (carriesT : Fin RT.signature.coupons → Bool)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)

open Classical in
/-- **The clause of an entry at the lifts** (Section 14 at the lifts, Lemma 13.25): an untwisted entry asks the
compatibility of its typed image at the labels read from the slots on the typed selected word of the input at the left
lift of its input word; a twisted or absent entry asks nothing. -/
def liftEntryC {u v : List (Fin R₀.letters)} (o : Option (OExpr R₀.signature u v)) (ρ : H) (τ : List (Fin d))
    (tu : TSel R₀.readerCount) : Prop :=
  match o with
  | some e =>
      if h : Expr.Untwisted T.σ e then
        match T.liftSlotLabels I laws hreaders ρ e h τ with
        | some ℓ => ExprCompat laws couponOutT carriesT (typedImage I ρ e h)
            (typedLabel I R₀.readerCount hreaders ρ e h ℓ) (T.selWord R₀.readerCount hreaders tu (leftLift T.σ u ρ))
        | none => False
      else True
  | none => True

open Classical in
/-- **The output of an entry at the lifts** (Section 14 at the lifts): the output selected word of an untwisted entry at
the labels read from the slots; otherwise the input. -/
def liftEntryF {u v : List (Fin R₀.letters)} (o : Option (OExpr R₀.signature u v)) (ρ : H) (τ : List (Fin d))
    (tu : TSel R₀.readerCount) : TSel R₀.readerCount :=
  match o with
  | some e =>
      if h : Expr.Untwisted T.σ e then
        match T.liftSlotLabels I laws hreaders ρ e h τ with
        | some ℓ => T.outSelL R₀.readerCount hreaders couponOutL ρ e ℓ tu
        | none => tu
      else tu
  | none => tu

/-- **The clause of a table at the lifts** (Section 14 at the lifts, Lemma 13.25): a strip reads its slots on the
diagonal of its read cup (`StripDiag`); another table asks the clause of its entry at the words of its ports. -/
def liftTabC (l : ℕ) (s t : ℕ × Bool) (ρ : H) (τ : List (Fin d)) (tu : TSel R₀.readerCount) : Prop :=
  if isStrip l then StripDiag X ws t τ
  else T.liftEntryC I laws hreaders couponOutT carriesT (X.table l (portWordAt ws s) (portWordAt ws t)) ρ τ tu

/-- **The output of a table at the lifts** (Section 14 at the lifts): the output of its entry at the words of its
ports. -/
def liftTabF (l : ℕ) (s t : ℕ × Bool) (ρ : H) (τ : List (Fin d)) (tu : TSel R₀.readerCount) :
    TSel R₀.readerCount :=
  T.liftEntryF I laws hreaders couponOutL (X.table l (portWordAt ws s) (portWordAt ws t)) ρ τ tu

variable {X ws isStrip couponOutT carriesT couponOutL}

/-- The expansion of a table node is its table entry. -/
theorem expandVars_table_inv {l : ℕ} {s t : ℕ × Bool} {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws (.table l s t) = some (E, ps)) :
    ∃ e, X.table l (portWordAt ws s) (portWordAt ws t) = some e ∧ E = ⟨_, _, e⟩ ∧ ps = [] := by
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
  obtain ⟨e, he, rfl, rfl⟩ := hE
  exact ⟨e, he, rfl, rfl⟩

variable (hXU : ∀ l us vs e, X.table l us vs = some e → Expr.Untwisted T.σ e)
  (hXF : ∀ l us vs e, X.table l us vs = some e → ∀ ρ h, ForcedR RT laws (typedImage I ρ e h))

include hB1 hact hrT hXU hXF in
/-- **The output of a table at the lifts is the output selected word of its entry** at a labelling consistent at the
lift whose slots are the tuple. -/
theorem liftTabF_flow (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws (.table l s t) = some (E, ps)) (ρ : H)
    (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2) (τ : List (Fin d)) (tu : TSel R₀.readerCount)
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat B act R₀.readerCount ρ E.2.2 ℓ)
    (hy : Agrees code hr E.2.2 ℓ (readSlots E.2.2) τ) :
    T.liftTabF I laws hreaders X ws couponOutL l s t ρ τ tu =
      T.outSelL R₀.readerCount hreaders couponOutL ρ E.2.2 ℓ tu := by
  obtain ⟨e, he, rfl, rfl⟩ := expandVars_table_inv hE
  have hU := hXU _ _ _ _ he
  have hsl := T.liftSlotLabels_eq I laws hreaders B hB1 act hact code hr hrT ρ e hU (hXF _ _ _ _ he ρ hU) ℓ τ hc hy
  unfold liftTabF liftEntryF
  simp only [he, hU, ↓reduceDIte, hsl]

include hreaders hB1 hact hrT hXU hXF in
/-- **The labels of a table entry at a lift are fixed by its slots.** -/
theorem liftTab_labels (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws (.table l s t) = some (E, ps)) (ρ : H)
    (ℓ ℓ' : Expr.Labels RT.Perms R₀.readerCount E.2.2) (τ : List (Fin d))
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat B act R₀.readerCount ρ E.2.2 ℓ)
    (hc' : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat B act R₀.readerCount ρ E.2.2 ℓ')
    (hy : Agrees code hr E.2.2 ℓ (readSlots E.2.2) τ) (hy' : Agrees code hr E.2.2 ℓ' (readSlots E.2.2) τ) :
    ℓ = ℓ' := by
  obtain ⟨e, he, rfl, rfl⟩ := expandVars_table_inv hE
  have hU := hXU _ _ _ _ he
  have h₁ := T.liftSlotLabels_eq I laws hreaders B hB1 act hact code hr hrT ρ e hU (hXF _ _ _ _ he ρ hU) ℓ τ hc hy
  have h₂ := T.liftSlotLabels_eq I laws hreaders B hB1 act hact code hr hrT ρ e hU (hXF _ _ _ _ he ρ hU) ℓ' τ hc' hy'
  exact Option.some.inj (h₁.symm.trans h₂)

variable (couponLettersT : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
    (couponOutT k g su).letters = RT.signature.output k)
  (smT : Fin RT.letters → Bool) (couponSelT : CouponSelS laws smT couponOutT carriesT)
  (couponFlowT : CouponFlowS smT couponOutT) (sm : Fin R₀.letters → Bool) (hsm : ∀ l a, smT (T.lo l a) = sm a)
  (carries : Fin R₀.signature.coupons → Bool)
  (hXV : ∀ l us vs e, X.table l us vs = some e → isStrip l = false → ∀ ρ h,
    Expr.VanishNodes laws carriesT (typedImage I ρ e h))
  (hXB : ∀ l us vs e, X.table l us vs = some e → isStrip l = false → Expr.SumBlind sm carries e → ∀ ρ h,
    Expr.SumBlind smT carriesT (typedImage I ρ e h))

include hsm hXU couponLettersT couponFlowT hXB in
/-- **The clause of a table at the lifts depends on the positions only off the summed letters**
(Lemmas 14.36 and 14.37), an
entry off the strips being blind to the summed letters. -/
theorem liftTabC_congr (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws (.table l s t) = some (E, ps))
    (hbl : isStrip l = false → Expr.SumBlind sm carries E.2.2) (ρ : H) (τ : List (Fin d))
    (tu tu' : TSel R₀.readerCount) (htu : tu.letters = E.1) (htu' : tu'.letters = E.1)
    (ha : AgreeS sm E.1 tu.pos tu'.pos)
    (hC : T.liftTabC I laws hreaders X ws isStrip couponOutT carriesT l s t ρ τ tu) :
    T.liftTabC I laws hreaders X ws isStrip couponOutT carriesT l s t ρ τ tu' := by
  obtain ⟨e, he, rfl, rfl⟩ := expandVars_table_inv hE
  unfold liftTabC liftEntryC at hC ⊢
  by_cases hst : isStrip l = true
  · rw [ite_eq_left hst] at hC ⊢
    exact hC
  · have hst' : isStrip l = false := by simpa using hst
    rw [ite_eq_right hst] at hC ⊢
    have hU := hXU _ _ _ _ he
    simp only [he, hU, ↓reduceDIte] at hC ⊢
    cases hsl : T.liftSlotLabels I laws hreaders ρ e hU τ with
    | none => simp only [hsl] at hC
    | some ℓ =>
        simp only [hsl] at hC ⊢
        refine exprCompat_congr couponLettersT couponFlowT (typedImage I ρ e hU)
          (hXB _ _ _ _ he hst' (hbl hst') ρ hU) _ _ _
          (T.letters_selWord R₀.readerCount hreaders tu _ htu) (T.letters_selWord R₀.readerCount hreaders tu' _ htu')
          ?_ hC
        rw [T.posOf_selWord R₀.readerCount hreaders, T.posOf_selWord R₀.readerCount hreaders]
        exact (T.agreeS_word_iff sm smT hsm _ _ _ _).mpr ha

variable (hstripL : ∀ l, isStrip l = true → ∀ (s t : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws (.table l s t) = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2)
    (τ : List (Fin d)) (tu : TSel R₀.readerCount),
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat B act R₀.readerCount ρ E.2.2 ℓ →
    Agrees code hr E.2.2 ℓ (readSlots E.2.2) τ → tu.letters = E.1 → ¬ StripDiag X ws t τ →
    T.unitL laws mat B R₀.readerCount hreaders ρ E.2.2 ℓ * T.selAtL laws E.1 (leftLift T.σ E.1 ρ) tu.pos = 0)

include hB1 hact hrT hXU hXF couponLettersT couponSelT couponFlowT hXV hXB hstripL in
/-- **A table at the lifts vanishes on the selection where its clause fails** (Section 14 at the lifts, the case
`t = 1` of Section 13): an untwisted entry off the strips vanishes where its typed image does, its typed image
vanishing off its strands (`exprCompat_vanish` at the typed datum). -/
theorem liftTabC_vanish (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws (.table l s t) = some (E, ps))
    (hbl : isStrip l = false → Expr.SumBlind sm carries E.2.2) (ρ : H)
    (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2) (τ : List (Fin d)) (tu : TSel R₀.readerCount)
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat B act R₀.readerCount ρ E.2.2 ℓ)
    (hy : Agrees code hr E.2.2 ℓ (readSlots E.2.2) τ) (htu : tu.letters = E.1)
    (hn : ¬ T.liftTabC I laws hreaders X ws isStrip couponOutT carriesT l s t ρ τ tu) :
    T.unitL laws mat B R₀.readerCount hreaders ρ E.2.2 ℓ * T.selAtL laws E.1 (leftLift T.σ E.1 ρ) tu.pos = 0 := by
  by_cases hst : isStrip l = true
  · refine hstripL l hst s t hE ρ ℓ τ tu hc hy htu ?_
    intro hd
    apply hn
    unfold liftTabC liftEntryC
    rw [ite_eq_left hst]
    exact hd
  · have hst' : isStrip l = false := by simpa using hst
    obtain ⟨e, he, rfl, rfl⟩ := expandVars_table_inv hE
    have hU := hXU _ _ _ _ he
    have hsl := T.liftSlotLabels_eq I laws hreaders B hB1 act hact code hr hrT ρ e hU (hXF _ _ _ _ he ρ hU) ℓ τ hc hy
    unfold liftTabC liftEntryC at hn
    rw [ite_eq_right hst] at hn
    simp only [he, hU, ↓reduceDIte, hsl] at hn
    have hc' := (liftConsistentNode_iff_typed I laws R₀.readerCount hreaders B hB1 act hact ρ e hU ℓ).mp hc
    have key := exprCompat_vanish couponLettersT couponSelT couponFlowT (typedImage I ρ e hU)
      (hXV _ _ _ _ he hst' ρ hU) (hXB _ _ _ _ he hst' (hbl hst') ρ hU) (typedLabel I R₀.readerCount hreaders ρ e hU ℓ)
      (T.selWord R₀.readerCount hreaders tu (leftLift T.σ _ ρ)) (T.letters_selWord R₀.readerCount hreaders tu _ htu)
      hc' hn
    rw [T.posOf_selWord R₀.readerCount hreaders] at key
    exact T.unitL_mul_selAtL_eq_zero_of_typed I laws hreaders B hB1 ρ e hU ℓ tu.pos key

end Table

/-! ## The word nodes and the turns at the lifts -/

section Nodes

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

/-- **A node with an empty output word keeps the selected parts off the summed letters at the lifts**: no selection of
the empty word differs from another. -/
theorem keepsSelSL_of_output_nil {u : List (Fin R₀.letters)} (e : Expr R₀.signature u []) :
    T.KeepsSelSL laws sm hreaders couponOutL mat B act e :=
  fun _ _ _ _ _ _ hr => absurd (fun k hk => absurd hk (Nat.not_lt_zero k)) hr

include hsm hB1 hact hco couponLettersL in
/-- **An identity keeps the selected parts off the summed letters at the lifts**: its typed image is the identity of
the typed word, which keeps them. -/
theorem keepsSelSL_id (w : List (Fin R₀.letters)) :
    T.KeepsSelSL laws sm hreaders couponOutL mat B act (Expr.id (S := R₀.signature) w) :=
  T.keepsSelSL_of_typed sm smT hsm I laws hreaders B hB1 act hact couponOutT couponOutL hco couponLettersL
    (Expr.id w) trivial (fun _ => keepsSelS_of_keepsSel (keepsSel_id _))

variable (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (hXU : ∀ l us vs e, X.table l us vs = some e → Expr.Untwisted T.σ e)
  (hXK : ∀ l us vs e, X.table l us vs = some e → ∀ ρ h, KeepsSelS laws smT couponOutT (typedImage I ρ e h))
  (hcupK : ∀ W e, X.cup W = some e → ∃ h : Expr.Untwisted T.σ e, ∀ ρ,
    KeepsSelS laws smT couponOutT (typedImage I ρ e h))

include hsm hB1 hact hco couponLettersL hXU hXK hcupK in
/-- **The expansion of every word node keeps the selected parts off the summed letters at the
lifts** (Lemmas 14.36 and 14.37 at the lifts): a table entry and a cup through their typed images,
an identity as the identity of its typed
word, a cap having no output letter. -/
theorem liftWordKeeps : ∀ c : CExpr R₀.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R₀.signature u v}
    {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) → T.KeepsSelSL laws sm hreaders couponOutL mat B act E.2.2
  | .table l s t, _, E, ps, hE => by
      obtain ⟨e, he, rfl, rfl⟩ := expandVars_table_inv hE
      exact T.keepsSelSL_of_typed sm smT hsm I laws hreaders B hB1 act hact couponOutT couponOutL hco couponLettersL
        e (hXU _ _ _ _ he) (fun ρ => hXK _ _ _ _ he ρ _)
  | .identity w, _, E, ps, hE => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      exact T.keepsSelSL_id sm smT hsm I laws hreaders B hB1 act hact couponOutT couponOutL hco couponLettersL _
  | .cup w, _, E, ps, hE => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e, he, rfl, rfl⟩ := hE
      obtain ⟨h, hk⟩ := hcupK _ e he
      exact T.keepsSelSL_of_typed sm smT hsm I laws hreaders B hB1 act hact couponOutT couponOutL hco couponLettersL
        e h hk
  | .cap w, _, E, ps, hE => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e, he, rfl, rfl⟩ := hE
      exact T.keepsSelSL_of_output_nil sm laws hreaders B act couponOutL e
  | .occ _, hw, _, _, _ => hw.elim
  | .read _, hw, _, _, _ => hw.elim
  | .select _, hw, _, _, _ => hw.elim
  | .comp _ _, hw, _, _, _ => hw.elim
  | .tensor _ _, hw, _, _, _ => hw.elim

variable (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] [])
  (rail : Letter → Bool) {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, R₀.readerCount a ≤ d)
  (hrT : ∀ a, RT.readerCount a ≤ d)

include hB1 hact in
/-- **An untwisted node vanishes at the lifts off a condition on its slots** where its typed image does at every
labelling consistent there agreeing with the slots (the case `t = 1` of Section 13). -/
theorem unitL_eq_zero_of_slots (ρ : H) {u v : List (Fin R₀.letters)} (e : OExpr R₀.signature u v)
    (h : Expr.Untwisted T.σ e) (P : List (Fin d) → Prop)
    (hV : ∀ (ℓT : Expr.Labels RT.Perms RT.readerCount (typedImage I ρ e h)) (τ : List (Fin d)),
      RT.ConsistentNode laws (typedImage I ρ e h) ℓT →
      Agrees code hrT (typedImage I ρ e h) ℓT (readSlots (typedImage I ρ e h)) τ → ¬ P τ →
        RT.unitOf laws (typedImage I ρ e h) ℓT = 0)
    (ℓ : Expr.Labels RT.Perms R₀.readerCount e) (τ : List (Fin d))
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat B act R₀.readerCount ρ e ℓ)
    (hy : Agrees code hr e ℓ (readSlots e) τ) (hn : ¬ P τ) :
    T.unitL laws mat B R₀.readerCount hreaders ρ e ℓ = 0 := by
  refine T.unitL_eq_zero_of_typed I laws hreaders B hB1 ρ e h ℓ (hV _ τ
    ((liftConsistentNode_iff_typed I laws R₀.readerCount hreaders B hB1 act hact ρ e h ℓ).mp hc) ?_ hn)
  rw [SymPlGH.Record.Direct.readSlots_typedImage I ρ e h]
  exact (T.agrees_typedLabel_iff I hreaders code hr hrT ρ e h ℓ _ τ).mpr hy

include hreaders hB1 hact hrT in
/-- **The labels of an untwisted node at a lift are fixed by its slots** when its typed image is forced up to its
read layers. -/
theorem labels_eq_of_slots (ρ : H) {u v : List (Fin R₀.letters)} (e : OExpr R₀.signature u v)
    (h : Expr.Untwisted T.σ e) (hF : ForcedR RT laws (typedImage I ρ e h))
    (ℓ ℓ' : Expr.Labels RT.Perms R₀.readerCount e) (τ : List (Fin d))
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat B act R₀.readerCount ρ e ℓ)
    (hc' : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat B act R₀.readerCount ρ e ℓ')
    (hy : Agrees code hr e ℓ (readSlots e) τ) (hy' : Agrees code hr e ℓ' (readSlots e) τ) : ℓ = ℓ' := by
  have ht : ∀ ℓ₀ : Expr.Labels RT.Perms R₀.readerCount e, Agrees code hr e ℓ₀ (readSlots e) τ →
      Agrees code hrT (typedImage I ρ e h) (typedLabel I R₀.readerCount hreaders ρ e h ℓ₀)
        (readSlots (typedImage I ρ e h)) τ := fun ℓ₀ hy₀ => by
    rw [SymPlGH.Record.Direct.readSlots_typedImage I ρ e h]
    exact (T.agrees_typedLabel_iff I hreaders code hr hrT ρ e h ℓ₀ _ τ).mpr hy₀
  exact T.typedLabel_injective I hreaders ρ e h (labels_eq_of_readSlots code hrT _ hF _ _ τ
    ((liftConsistentNode_iff_typed I laws R₀.readerCount hreaders B hB1 act hact ρ e h ℓ).mp hc)
    ((liftConsistentNode_iff_typed I laws R₀.readerCount hreaders B hB1 act hact ρ e h ℓ').mp hc') (ht ℓ hy)
    (ht ℓ' hy'))

end Nodes

/-! ## The read cups and caps at the lifts from the typed datum -/

section Turns

open SymPlGH.Record.Direct (CompressedExpansion Letter Word readCup readCap wordCapAt wordCup wordCap letterCupOf
  letterCapOf dualLetter railWord typedWordAt datumCup datumCap ForcedR Forced readsOn readsSlots MapRep cupRep capRep
  readsPos)
open SymPlGH.NativeOwner (WordNode)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {d : ℕ} (code : RT.Perms ↪ Fin d)
  (hrT : ∀ a, RT.readerCount a ≤ d)

/-- **A node vanishing off the diagonal of its slots** (Section 14): at every consistent labelling whose slots are a
tuple off the diagonal of the length `n`, its value at the unit vanishes. -/
def VanishOffDiag (laws : RT.Laws) (n : ℕ) (E : Σ u v, OExpr RT.signature u v) : Prop :=
  ∀ (ℓ : Expr.Labels RT.Perms RT.readerCount E.2.2) (τ : List (Fin d)), RT.ConsistentNode laws E.2.2 ℓ →
    Agrees code hrT E.2.2 ℓ (readSlots E.2.2) τ → ¬ TurnDiag n (slotPos τ) → RT.unitOf laws E.2.2 ℓ = 0

/-- **The positions read by a reader layer from its slots are the positions of the slots**, on the diagonal test. -/
theorem turnDiag_readsPos_iff {ls : List (Fin RT.letters)} {τ : List (Fin d)}
    {ℓ : Expr.Labels RT.Perms RT.readerCount (readsOn (S := RT.signature) ls)} (h : readsLabels ls τ = some ℓ)
    {n : ℕ} (hn : ls.length = n + n) : TurnDiag n (readsPos ls ℓ) ↔ TurnDiag n (slotPos τ) := by
  have key : ∀ k, k < n + n → readsPos ls ℓ k = slotPos τ k := fun k hk => by
    rw [readsPos_eq_slotVal h (by omega), SymPlGH.Record.Direct.slotVal_eq_getD]
    rfl
  constructor
  · intro hT k hk
    rw [← key k (by omega), ← key (n + n - 1 - k) (by omega)]
    exact hT k hk
  · intro hT k hk
    rw [key k (by omega), key (n + n - 1 - k) (by omega)]
    exact hT k hk

/-- Vanishing off the diagonal passes along an equality of expressions with words. -/
theorem vanishOffDiag_of_sigma {laws : RT.Laws} {n : ℕ} {E E' : Σ u v, OExpr RT.signature u v} (h : E = E')
    (hE : VanishOffDiag code hrT laws n E') : VanishOffDiag code hrT laws n E := by
  subst h
  exact hE

variable (laws : RT.Laws) (lo' : Letter → Fin RT.letters) (hd : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))

/-- The expansion with the letter map `lo'` and no entry (the letters of the read cups and caps of `lo'`). -/
def letterExpansion : CompressedExpansion RT.signature where
  letterOf := lo'
  table := fun _ _ _ => none
  cup := fun _ => none
  cap := fun _ => none

/-- **The read cup of a word vanishes off the diagonal of its slots** at the datum (Section 14 with
Section 14): its value
is the read term at the positions of its reader layer, read from the slots, and the read term vanishes off the
diagonal (`readCupT_eq_zero`). -/
theorem vanishOffDiag_readCup (hF : ∀ a, Forced RT laws (letterCupOf lo' hd a))
    (cups : ∀ a, MapRep RT.letterDim RT.signatureMat (letterCupOf lo' hd a) (cupRep 1))
    (hcupL : ∀ a (p : ℕ → ℕ), p 0 ≠ p 1 → readCupT laws lo' (letterCupOf lo' hd) hF [a] p = 0) (W : Word) :
    VanishOffDiag code hrT laws W.length ⟨_, _, readCup lo' (letterCupOf lo' hd) W⟩ := by
  intro ℓ τ hc hy hn
  have hy₁ := hy
  rw [readSlots_readCup lo' (letterCupOf lo' hd) hF W] at hy₁
  have hy' := agrees_readCup code hrT W ℓ τ hy₁
  have hc₂ : RT.ConsistentNode laws (readsOn (S := RT.signature) ((W ++ WordNode.dualWord W).map lo')) ℓ.2.2 :=
    hc.2.1
  have hl := readsLabels_eq code hrT _ ℓ.2.2 τ hc₂ hy'
  have hlen : ((W ++ WordNode.dualWord W).map lo').length = W.length + W.length := by
    simp [WordNode.dualWord]
  have hnT : ¬ TurnDiag W.length (readsPos _ ℓ.2.2) := fun h => hn ((turnDiag_readsPos_iff hl hlen).mp h)
  change RT.unitOf laws (readCup (letterExpansion lo').letterOf (letterCupOf lo' hd) W) ℓ = 0
  rw [unitOf_readCup_eq (X := letterExpansion lo') hF W ℓ hc]
  change atUnit (RT.regAlgebra laws) (readCupT laws lo' (letterCupOf lo' hd) hF W (readsPos _ ℓ.2.2)) = 0
  rw [readCupT_eq_zero laws lo' (letterCupOf lo' hd) hF cups hcupL W _ hnT]
  ext p q
  simp [atUnit]

/-- **The read cap of a word vanishes off the diagonal of its slots** at the datum (Section 14 with Section 14). -/
theorem vanishOffDiag_readCap (hFc : ∀ a, Forced RT laws (letterCapOf lo' hd a))
    (caps : ∀ a, MapRep RT.letterDim RT.signatureMat (letterCapOf lo' hd a) (capRep 1))
    (hcapL : ∀ a (p : ℕ → ℕ), p 0 ≠ p 1 → readCapT laws lo' (letterCapOf lo' hd) hFc [a] p = 0) (W : Word) :
    VanishOffDiag code hrT laws W.length ⟨_, _, readCap lo' (letterCapOf lo' hd) W⟩ := by
  intro ℓ τ hc hy hn
  have hy₁ := hy
  rw [readSlots_readCap lo' (letterCapOf lo' hd) hFc W] at hy₁
  have hy' := agrees_readCap code hrT W ℓ τ hy₁
  have hc₁ : RT.ConsistentNode laws (readsOn (S := RT.signature) ((WordNode.dualWord W ++ W).map lo')) ℓ.2.1 :=
    hc.1
  have hl := readsLabels_eq code hrT _ ℓ.2.1 τ hc₁ hy'
  have hlen : ((WordNode.dualWord W ++ W).map lo').length = W.length + W.length := by
    simp [WordNode.dualWord]
  have hnT : ¬ TurnDiag W.length (readsPos _ ℓ.2.1) := fun h => hn ((turnDiag_readsPos_iff hl hlen).mp h)
  change RT.unitOf laws (readCap (letterExpansion lo').letterOf (letterCapOf lo' hd) W) ℓ = 0
  rw [unitOf_readCap_eq (X := letterExpansion lo') hFc W ℓ hc]
  change atUnit (RT.regAlgebra laws) (readCapT laws lo' (letterCapOf lo' hd) hFc W (readsPos _ ℓ.2.1)) = 0
  rw [readCapT_eq_zero laws lo' (letterCapOf lo' hd) hFc caps hcapL W _ hnT]
  ext p q
  simp [atUnit]

/-- **The read cup of a word is forced up to its reader layer** (Section 14): a forced genuine cup read at its
output. -/
theorem forcedR_readCup (hF : ∀ a, Forced RT laws (letterCupOf lo' hd a)) (W : Word) :
    ForcedR RT laws (readCup lo' (letterCupOf lo' hd) W) := by
  rw [readCup.eq_1]
  exact Or.inr (Or.inl ⟨forced_wordCup_of (laws := laws) lo' (letterCupOf lo' hd) hF W,
    isReadLayer_readsOn _⟩)

/-- **The read cup of a word keeps the selected parts off the summed letters**: it ends with its reader layer. -/
theorem keepsSelS_readCup (sm : Fin RT.letters → Bool)
    {couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT}
    (couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
      (couponOut k g su).letters = RT.signature.output k) (W : Word) :
    KeepsSelS laws sm couponOut (readCup lo' (letterCupOf lo' hd) W) := by
  rw [readCup.eq_1]
  exact keepsSelS_of_keepsSel (keepsSel_comp_reads couponLetters _ _ (isReads_readsOn _))

end Turns

/-! ## The typed images of the read cups and caps -/

section TypedTurns

open SymPlGH.Record.Direct (Letter Word readCup readCap wordCapAt letterCupOf letterCapOf dualLetter railWord
  typedWordAt datumCup datumCap ForcedR Forced MapRep cupRep capRep)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] {T : LiftedLetters RT R₀.letters H}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (laws : RT.Laws) {lo : Letter → Fin R₀.letters} {lo' : Letter → Fin RT.letters}
  {tl : Letter → H → Letter} (hlo : ∀ x l, lo' (tl x l) = T.lo l (lo x))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hd₀ : ∀ a, lo (dualLetter a) = R₀.dual (lo a)) (hd : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hrT : ∀ a, RT.readerCount a ≤ d)

include hlo hmate hdual in
/-- **The typed image of the read cup of a word vanishes off the diagonal of its slots** (Section 14 at the lifts):
it is the read cup of the typed word. -/
theorem vanishOffDiag_typedReadCup (hcup : ∀ ρ a, I.coupon ρ (datumCup R₀ (lo a)) = datumCup RT (lo' (tl a ρ)))
    (hF : ∀ a, Forced RT laws (letterCupOf lo' hd a))
    (cups : ∀ a, MapRep RT.letterDim RT.signatureMat (letterCupOf lo' hd a) (cupRep 1))
    (hcupL : ∀ a (p : ℕ → ℕ), p 0 ≠ p 1 → readCupT laws lo' (letterCupOf lo' hd) hF [a] p = 0) (w : Word) (ρ : H)
    (h : Expr.Untwisted T.σ (readCup lo (letterCupOf lo hd₀) w)) :
    VanishOffDiag code hrT laws w.length ⟨_, _, typedImage I ρ (readCup lo (letterCupOf lo hd₀) w) h⟩ := by
  refine vanishOffDiag_of_sigma code hrT
    (SymPlGH.Record.Direct.typedImage_readCup hlo hmate hdual I hd₀ hd hcup w ρ h) ?_
  have key := vanishOffDiag_readCup code hrT laws lo' hd hF cups hcupL (typedWordAt T lo tl w ρ)
  rwa [SymPlGH.Record.Direct.length_typedWordAt] at key

include hlo hmate hdual in
/-- **The typed image of the read cap of a word vanishes off the diagonal of its slots** (Section 14 at the lifts). -/
theorem vanishOffDiag_typedReadCap
    (hcap : ∀ ρ a, I.coupon ρ (datumCap R₀ (lo a)) = datumCap RT (lo' (tl a ((T.σ (lo a))⁻¹ * ρ))))
    (hFc : ∀ a, Forced RT laws (letterCapOf lo' hd a))
    (caps : ∀ a, MapRep RT.letterDim RT.signatureMat (letterCapOf lo' hd a) (capRep 1))
    (hcapL : ∀ a (p : ℕ → ℕ), p 0 ≠ p 1 → readCapT laws lo' (letterCapOf lo' hd) hFc [a] p = 0) (w : Word) (ρ : H)
    (h : Expr.Untwisted T.σ (readCap lo (letterCapOf lo hd₀) w)) :
    VanishOffDiag code hrT laws w.length ⟨_, _, typedImage I ρ (readCap lo (letterCapOf lo hd₀) w) h⟩ := by
  refine vanishOffDiag_of_sigma code hrT
    (SymPlGH.Record.Direct.typedImage_readCap hlo hmate hdual I hd₀ hd hcap w ρ h) ?_
  have key := vanishOffDiag_readCap code hrT laws lo' hd hFc caps hcapL
    (typedWordAt T lo tl w (leftLift T.σ (w.map lo) ρ))
  rwa [SymPlGH.Record.Direct.length_typedWordAt] at key

include hlo hmate hdual in
/-- **The typed image of the read cup of a word is forced up to its reader layer.** -/
theorem forcedR_typedReadCup (hcup : ∀ ρ a, I.coupon ρ (datumCup R₀ (lo a)) = datumCup RT (lo' (tl a ρ)))
    (hF : ∀ a, Forced RT laws (letterCupOf lo' hd a)) (w : Word) (ρ : H)
    (h : Expr.Untwisted T.σ (readCup lo (letterCupOf lo hd₀) w)) :
    ForcedR RT laws (typedImage I ρ (readCup lo (letterCupOf lo hd₀) w) h) :=
  SymPlGH.Record.Direct.forcedR_of_sigma
    (SymPlGH.Record.Direct.typedImage_readCup hlo hmate hdual I hd₀ hd hcup w ρ h).symm
    (forcedR_readCup laws lo' hd hF _)

include hlo hmate hdual in
/-- **The typed image of the cap of a word is forced up to its reader layer**, read or unread. -/
theorem forcedR_typedWordCapAt
    (hcap : ∀ ρ a, I.coupon ρ (datumCap R₀ (lo a)) = datumCap RT (lo' (tl a ((T.σ (lo a))⁻¹ * ρ))))
    (hFc : ∀ a, Forced RT laws (letterCapOf lo' hd a)) {rail rail' : Letter → Bool}
    (hrail : ∀ x l, rail' (tl x l) = rail x) (w : Word) (ρ : H)
    (h : Expr.Untwisted T.σ (wordCapAt lo (letterCapOf lo hd₀) rail w)) :
    ForcedR RT laws (typedImage I ρ (wordCapAt lo (letterCapOf lo hd₀) rail w) h) :=
  SymPlGH.Record.Direct.forcedR_of_sigma
    (SymPlGH.Record.Direct.typedImage_wordCapAt hlo hmate hdual I hd₀ hd hcap hrail w ρ h).symm
    (SymPlGH.Record.Direct.forcedR_wordCapAt (lo := lo') (letterCap := letterCapOf lo' hd) (rail := rail')
      (laws := laws) hFc _)

include hlo hmate hdual hd in
/-- **The typed image of the read cup of a word keeps the selected parts off the summed letters.** -/
theorem keepsSelS_typedReadCup (hcup : ∀ ρ a, I.coupon ρ (datumCup R₀ (lo a)) = datumCup RT (lo' (tl a ρ)))
    (sm : Fin RT.letters → Bool) {couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT}
    (couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
      (couponOut k g su).letters = RT.signature.output k) (w : Word) (ρ : H)
    (h : Expr.Untwisted T.σ (readCup lo (letterCupOf lo hd₀) w)) :
    KeepsSelS laws sm couponOut (typedImage I ρ (readCup lo (letterCupOf lo hd₀) w) h) := by
  exact SymPlGH.Record.Direct.keepsSelS_of_sigma
    (SymPlGH.Record.Direct.typedImage_readCup hlo hmate hdual I hd₀ hd hcup w ρ h)
    (keepsSelS_readCup laws lo' hd sm couponLetters (typedWordAt T lo tl w ρ))

end TypedTurns

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record

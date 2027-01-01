module

public import SymPlGH.Evaluation.Odd.Record.CompatSumBlind
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLifted
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadTurnDiag
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadSlots
public import SymPlGH.Even.Direct.ReadCap
public import SymPlGH.Even.Direct.RailCap

/-!
# The node facts of the strands at the lifts

Section 12 (a nonzero record reads every strand at its carried position), Sections 12 and 14 (the diagonal law of the
read cups and caps), Section 14 (the physical letters of the island cores are summed, never selected), read in the
labelled frame of Section 14: an expression over the untyped datum `R₀` is read at a right lift through the lifted
letters `T` into the typed datum `RT`, a node with the resolution at its twist, the left word of a tensor product
passing at two lifts.

**Maps keeping the selected parts off the summed letters at lifts** (the lifted forms of the maps of `RowsSummed`):
a map keeps the selected parts off the summed letters (`LiftedLetters.SelMapSL`) when the image of its input selected
at a lift vanishes under every selection of its output, at the lift of the output, that differs from the target
positions at a letter that is not summed; a node keeps them (`LiftedLetters.KeepsSelSL`) when its value at the unit
does at every right lift and labelling consistent there, from its input positions to those of its output selected word
(`outSelL`); it carries the positions off the summed letters (`LiftedLetters.FlowRespSL`), or fixes them
(`LiftedLetters.FlowConstSL`); the coupons carrying positions keep the selected parts (`LiftedLetters.CouponSelSL`) and
every coupon carries the positions (`LiftedLetters.CouponFlowSL`).

**The node facts** (`LiftedLetters.LiftedStrandInputs`): at every right lift, for the occurrences the letters, the
selected parts and the positions of their output selected words; for the word nodes (tables, identities, cups, caps)
that their expansions keep the selected parts; for the read cups and read caps of a word that their values at the unit
vanish off the diagonal of their reader slots (Section 14) and that their labels are fixed by those slots; for the
tables, given the clause `tabC` an entry asks of its slots and input selected word and its output selected word `tabF`,
that its value at the unit vanishes on the selection when the clause fails, that the clause depends on the positions
only off the summed letters, that `tabF` is its output selected word and that its labels are fixed by its slots; and
the top labels read from the tuple (`topCL`). The slots of a node are its reader slots in the order of the code
(`readSlots`), the turn slots of the text.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram OExpr Letter Word readCup readCap wordCapAt
  dualLetter railWord)

namespace LiftedLetters

/-! ## Maps keeping the selected parts off the summed letters at lifts -/

section Maps

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (laws : RT.Laws) (sm : Fin R₀.letters → Bool)

/-- **A map keeps the selected parts off the summed letters at lifts** (Section 14 in the labelled frame): the image
of its input selected at the lift `l` and the positions `p` vanishes under every selection of its output at the lift
`l'` that differs from `q` at a letter that is not summed. -/
def SelMapSL {u v : List (Fin R₀.letters)} (X : Matrix (RT.Reg × WordIdx T.dim v) (RT.Reg × WordIdx T.dim u) L.K)
    (l : H) (p : ℕ → ℕ) (l' : H) (q : ℕ → ℕ) : Prop :=
  ∀ r : ℕ → ℕ, ¬ AgreeS sm v q r → T.selAtL laws v l' r * (X * T.selAtL laws u l p) = 0

variable (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K)
  (A : H → Matrix RT.Reg RT.Reg L.K) (act : H → RT.Perms → RT.Perms)

/-- **A node keeps the selected parts off the summed letters at lifts**: at every right lift, labelling consistent
there and input selected word, its value at the unit keeps the selected parts off the summed letters from the input
positions at the left lift of its input to the positions of its output selected word at the left lift of its output.
-/
def KeepsSelSL {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v) : Prop :=
  ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount e) (tu : TSel R₀.readerCount), tu.letters = u →
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ e ℓ →
    T.SelMapSL laws sm (T.unitL laws mat A R₀.readerCount hreaders ρ e ℓ) (leftLift T.σ u ρ) tu.pos
      (leftLift T.σ v ρ) (T.outSelL R₀.readerCount hreaders couponOutL ρ e ℓ tu).pos

/-- **A node carries the positions off the summed letters at lifts**: input selected words agreeing off the summed
letters have output selected words agreeing off the summed letters, at every right lift and consistent labelling. -/
def FlowRespSL {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v) : Prop :=
  ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount e),
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ e ℓ →
    ∀ tu tu' : TSel R₀.readerCount, tu.letters = u → tu'.letters = u → AgreeS sm u tu.pos tu'.pos →
      AgreeS sm v (T.outSelL R₀.readerCount hreaders couponOutL ρ e ℓ tu).pos
        (T.outSelL R₀.readerCount hreaders couponOutL ρ e ℓ tu').pos

/-- **A node fixes its output positions off the summed letters at lifts** whatever its input selected word. -/
def FlowConstSL {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v) : Prop :=
  ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount e),
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ e ℓ →
    ∀ tu tu' : TSel R₀.readerCount, tu.letters = u → tu'.letters = u →
      AgreeS sm v (T.outSelL R₀.readerCount hreaders couponOutL ρ e ℓ tu).pos
        (T.outSelL R₀.readerCount hreaders couponOutL ρ e ℓ tu').pos

/-- **The coupons carrying positions keep the selected parts off the summed letters at lifts.** -/
def CouponSelSL (carries : Fin R₀.signature.coupons → Bool) : Prop :=
  ∀ k, carries k = true → ∀ (ρ : H) (g : RT.Perms) (tu : TSel R₀.readerCount), tu.letters = R₀.signature.input k →
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ (Expr.coupon k) g →
    T.SelMapSL laws sm (T.unitL laws mat A R₀.readerCount hreaders ρ (Expr.coupon k) g)
      (leftLift T.σ (R₀.signature.input k) ρ) tu.pos (leftLift T.σ (R₀.signature.output k) ρ)
      (couponOutL ρ k g tu).pos

/-- **Every coupon carries the positions off the summed letters at lifts.** -/
def CouponFlowSL : Prop :=
  ∀ (ρ : H) k (g : RT.Perms) (tu tu' : TSel R₀.readerCount), tu.letters = R₀.signature.input k →
    tu'.letters = R₀.signature.input k → AgreeS sm (R₀.signature.input k) tu.pos tu'.pos →
      AgreeS sm (R₀.signature.output k) (couponOutL ρ k g tu).pos (couponOutL ρ k g tu').pos

end Maps

/-! ## Single node facts -/

section Facts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (laws : RT.Laws) (sm : Fin R₀.letters → Bool)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K)
  (A : H → Matrix RT.Reg RT.Reg L.K) (act : H → RT.Perms → RT.Perms)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] [])
  (rail : Letter → Bool) {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, R₀.readerCount a ≤ d)
  (carries : Fin R₀.signature.coupons → Bool) (isStrip : ℕ → Bool) (inProgram outP : CExpr R₀.signature → H)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)

/-- The coupons output their letters at every right lift (`LiftedStrandInputs.couponLetters`). -/
def CouponLettersL : Prop :=
  ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount), tu.letters = R₀.signature.input k →
    (couponOutL ρ k g tu).letters = R₀.signature.output k

/-- The expansions of the word nodes keep the selected parts off the summed letters at lifts
(`LiftedStrandInputs.wordKeeps`). -/
def WordKeepsL : Prop :=
  ∀ c : CExpr R₀.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → T.KeepsSelSL laws sm hreaders couponOutL mat A act E.2.2

/-- The labels of a read cup are fixed by its slots at every right lift (`LiftedStrandInputs.cupLabels`). -/
def CupLabelsL : Prop :=
  ∀ (w : Word) (ρ : H) (ℓ ℓ' : Expr.Labels RT.Perms R₀.readerCount (readCup X.letterOf letterCup w))
    (τ : List (Fin d)),
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ (readCup X.letterOf letterCup w)
      ℓ →
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ (readCup X.letterOf letterCup w)
      ℓ' →
    Agrees code hr (readCup X.letterOf letterCup w) ℓ (readSlots (readCup X.letterOf letterCup w)) τ →
    Agrees code hr (readCup X.letterOf letterCup w) ℓ' (readSlots (readCup X.letterOf letterCup w)) τ → ℓ = ℓ'

/-- The labels of the cap of a word are fixed by its slots at every right lift (`LiftedStrandInputs.capLabels`). -/
def CapLabelsL : Prop :=
  ∀ (w : Word) (ρ : H)
    (ℓ ℓ' : Expr.Labels RT.Perms R₀.readerCount (wordCapAt X.letterOf letterCap rail w)) (τ : List (Fin d)),
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ
      (wordCapAt X.letterOf letterCap rail w) ℓ →
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ
      (wordCapAt X.letterOf letterCap rail w) ℓ' →
    Agrees code hr (wordCapAt X.letterOf letterCap rail w) ℓ (readSlots (wordCapAt X.letterOf letterCap rail w)) τ →
    Agrees code hr (wordCapAt X.letterOf letterCap rail w) ℓ' (readSlots (wordCapAt X.letterOf letterCap rail w)) τ →
    ℓ = ℓ'

/-- The clause of a table depends on the positions only off the summed letters (`LiftedStrandInputs.tableCongr`). -/
def TableCongrL : Prop :=
  ∀ (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws (.table l s t) = some (E, ps) → (isStrip l = false → Expr.SumBlind sm carries E.2.2) →
    ∀ (ρ : H) (τ : List (Fin d))
    (tu tu' : TSel R₀.readerCount), tu.letters = E.1 → tu'.letters = E.1 → AgreeS sm E.1 tu.pos tu'.pos →
    tabC l s t ρ τ tu → tabC l s t ρ τ tu'

/-- The output of a table is the output selected word of its entry at every right lift
(`LiftedStrandInputs.tableFlow`). -/
def TableFlowL : Prop :=
  ∀ (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws (.table l s t) = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2)
    (τ : List (Fin d)) (tu : TSel R₀.readerCount),
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ →
    Agrees code hr E.2.2 ℓ (readSlots E.2.2) τ → tu.letters = E.1 →
    tabF l s t ρ τ tu = T.outSelL R₀.readerCount hreaders couponOutL ρ E.2.2 ℓ tu
/-- The labels of a table are fixed by its slots at every right lift (`LiftedStrandInputs.tableLabels`). -/
def TableLabelsL : Prop :=
  ∀ (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws (.table l s t) = some (E, ps) → ∀ (ρ : H)
    (ℓ ℓ' : Expr.Labels RT.Perms R₀.readerCount E.2.2) (τ : List (Fin d)),
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ →
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ' →
    Agrees code hr E.2.2 ℓ (readSlots E.2.2) τ → Agrees code hr E.2.2 ℓ' (readSlots E.2.2) τ → ℓ = ℓ'


/-- The top labels are read from the tuple at every right lift (`LiftedStrandInputs.top`). -/
def TopL : Prop :=
  ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2)
    (y : List (Fin d)),
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ →
    Agrees code hr E.2.2 ℓ ps y → topCL code act inProgram outP c y ρ = Expr.top E.2.2 ℓ

end Facts

/-! ## The node facts -/

section Inputs

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]

/-- **The positions read from a tuple of slots.** -/
def slotPos {d : ℕ} (τ : List (Fin d)) (k : ℕ) : ℕ := (τ.map Fin.val).getD k 0

variable (T : LiftedLetters RT R₀.letters H) (laws : RT.Laws) (sm : Fin R₀.letters → Bool)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K)
  (A : H → Matrix RT.Reg RT.Reg L.K) (act : H → RT.Perms → RT.Perms)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] [])
  (rail : Letter → Bool) {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, R₀.readerCount a ≤ d)
  (carries : Fin R₀.signature.coupons → Bool) (isStrip : ℕ → Bool) (inProgram outP : CExpr R₀.signature → H)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)

/-- **The node facts of the strands at the lifts** (Sections 12 and 14 in the labelled frame
of Section 14): the facts at the leaves of a compressed expression from which a nonzero lifted record reads
every strand at its carried position, at every right lift and every labelling consistent there. The table clause
`tabC` and the table output `tabF` are read at the label, the ports, the right lift, the slots and the input selected
word of a table node. -/
structure LiftedStrandInputs : Prop where
  /-- The output selected word of an occurrence has the output letters of its coupon. -/
  couponLetters : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount), tu.letters = R₀.signature.input k →
    (couponOutL ρ k g tu).letters = R₀.signature.output k
  /-- The occurrences carrying positions keep the selected parts off the summed letters. -/
  couponSel : T.CouponSelSL laws sm hreaders couponOutL mat A act carries
  /-- Every occurrence carries the positions off the summed letters. -/
  couponFlow : CouponFlowSL sm couponOutL
  /-- The expansion of every word node keeps the selected parts off the summed letters. -/
  wordKeeps : ∀ c : CExpr R₀.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → T.KeepsSelSL laws sm hreaders couponOutL mat A act E.2.2
  /-- **The read cup of a word vanishes off the diagonal of its slots** (Section 14). -/
  cupVanish : ∀ (w : Word) (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount (readCup X.letterOf letterCup w))
    (τ : List (Fin d)),
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ (readCup X.letterOf letterCup w)
      ℓ →
    Agrees code hr (readCup X.letterOf letterCup w) ℓ (readSlots (readCup X.letterOf letterCup w)) τ →
    ¬ TurnDiag w.length (slotPos τ) →
    T.unitL laws mat A R₀.readerCount hreaders ρ (readCup X.letterOf letterCup w) ℓ = 0
  /-- **The read cap of a word off the rails vanishes off the diagonal of its slots** (Section 14). -/
  capVanish : ∀ (w : Word), railWord rail w = false → ∀ (ρ : H)
    (ℓ : Expr.Labels RT.Perms R₀.readerCount (readCap X.letterOf letterCap w)) (τ : List (Fin d)),
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ (readCap X.letterOf letterCap w)
      ℓ →
    Agrees code hr (readCap X.letterOf letterCap w) ℓ (readSlots (readCap X.letterOf letterCap w)) τ →
    ¬ TurnDiag w.length (slotPos τ) →
    T.unitL laws mat A R₀.readerCount hreaders ρ (readCap X.letterOf letterCap w) ℓ = 0
  /-- **The labels of a read cup are fixed by its slots.** -/
  cupLabels : ∀ (w : Word) (ρ : H) (ℓ ℓ' : Expr.Labels RT.Perms R₀.readerCount (readCup X.letterOf letterCup w))
    (τ : List (Fin d)),
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ (readCup X.letterOf letterCup w)
      ℓ →
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ (readCup X.letterOf letterCup w)
      ℓ' →
    Agrees code hr (readCup X.letterOf letterCup w) ℓ (readSlots (readCup X.letterOf letterCup w)) τ →
    Agrees code hr (readCup X.letterOf letterCup w) ℓ' (readSlots (readCup X.letterOf letterCup w)) τ → ℓ = ℓ'
  /-- **The labels of the cap of a word are fixed by its slots** (none at a rail word, whose cap is forced). -/
  capLabels : ∀ (w : Word) (ρ : H)
    (ℓ ℓ' : Expr.Labels RT.Perms R₀.readerCount (wordCapAt X.letterOf letterCap rail w)) (τ : List (Fin d)),
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ
      (wordCapAt X.letterOf letterCap rail w) ℓ →
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ
      (wordCapAt X.letterOf letterCap rail w) ℓ' →
    Agrees code hr (wordCapAt X.letterOf letterCap rail w) ℓ (readSlots (wordCapAt X.letterOf letterCap rail w)) τ →
    Agrees code hr (wordCapAt X.letterOf letterCap rail w) ℓ' (readSlots (wordCapAt X.letterOf letterCap rail w)) τ →
    ℓ = ℓ'
  /-- **A table vanishes on the selection where its clause fails** (Lemma 14.34, the strips by Section 14), an entry off
  the strips being blind to the summed letters. -/
  tableVanish : ∀ (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws (.table l s t) = some (E, ps) → (isStrip l = false → Expr.SumBlind sm carries E.2.2) →
    ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2)
    (τ : List (Fin d)) (tu : TSel R₀.readerCount),
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ →
    Agrees code hr E.2.2 ℓ (readSlots E.2.2) τ → tu.letters = E.1 → ¬ tabC l s t ρ τ tu →
    T.unitL laws mat A R₀.readerCount hreaders ρ E.2.2 ℓ * T.selAtL laws E.1 (leftLift T.σ E.1 ρ) tu.pos = 0
  /-- **The clause of a table depends on the positions only off the summed letters**, an entry off the strips being
  blind to them. -/
  tableCongr : ∀ (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws (.table l s t) = some (E, ps) → (isStrip l = false → Expr.SumBlind sm carries E.2.2) →
    ∀ (ρ : H) (τ : List (Fin d))
    (tu tu' : TSel R₀.readerCount), tu.letters = E.1 → tu'.letters = E.1 → AgreeS sm E.1 tu.pos tu'.pos →
    tabC l s t ρ τ tu → tabC l s t ρ τ tu'
  /-- **The output of a table is the output selected word of its entry** at a labelling consistent at the lift whose
  slots are the tuple. -/
  tableFlow : ∀ (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws (.table l s t) = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2)
    (τ : List (Fin d)) (tu : TSel R₀.readerCount),
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ →
    Agrees code hr E.2.2 ℓ (readSlots E.2.2) τ → tu.letters = E.1 →
    tabF l s t ρ τ tu = T.outSelL R₀.readerCount hreaders couponOutL ρ E.2.2 ℓ tu
  /-- **The labels of a table entry are fixed by its slots.** -/
  tableLabels : ∀ (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws (.table l s t) = some (E, ps) → ∀ (ρ : H)
    (ℓ ℓ' : Expr.Labels RT.Perms R₀.readerCount E.2.2) (τ : List (Fin d)),
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ →
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ' →
    Agrees code hr E.2.2 ℓ (readSlots E.2.2) τ → Agrees code hr E.2.2 ℓ' (readSlots E.2.2) τ → ℓ = ℓ'
  /-- **The top label of a node is read from its tuple** (Section 14, `topCL`) at a labelling consistent at the
  lift whose selected labels are the tuple. -/
  top : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2)
    (y : List (Fin d)),
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ →
    Agrees code hr E.2.2 ℓ ps y → topCL code act inProgram outP c y ρ = Expr.top E.2.2 ℓ

end Inputs

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record

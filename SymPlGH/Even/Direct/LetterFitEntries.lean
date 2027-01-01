module

public import SymPlGH.Even.Direct.LetterFitBridge
public import SymPlGH.Even.Direct.RouteCore.RouteCoreSummed
public import SymPlGH.Even.Direct.Route.RouteTypedLinks

/-!
# The letters read by the entries of the route

Lemma 14.23 (the read cups and read caps of the words), Lemma 14.37 (the transport read at its new
current), Lemma 14.37 (the read gates of the strips of an island core).

The readers of these entries read, in order:
* the read cup of a word `w`, the letters of `w wᵛ` (`readLetters_readCup`); the read cap, those of `wᵛ w`
  (`readLetters_readCap`), and a genuine cap of a rail word none; so the expansion with unread rail caps has the cups
  and caps of the letter fit (`cupLetters_datumExpansionAt`, `capLettersRead_datumExpansionAt`);
* the transport read at the new current `N'` of a word, the letter of `N'` (`readLetters_transportRead`);
* the read gate of a word `W`, the far letters of `W` and the dual letters of `W` in reverse (`readLetters_readFold`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- An expression without read slots reads no letters. -/
alias readLetters_eq_nil_of_readSlots := SymPlGH.Record.Direct.readLetters_eq_nil

/-! ## Read cups and read caps -/

section Turns

variable (lo : Letter → Fin R.letters)

/-- **The read cup of a word reads the word and its dual**, its letter cups reading no slot. -/
theorem readLetters_readCup {letterCup : ∀ a : Letter, OExpr R.signature [] [lo a, lo (dualLetter a)]}
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (w : Word) :
    Expr.readLetters (readCup lo letterCup w) = (w ++ WordNode.dualWord w).map lo := by
  show Expr.readLetters (wordCup lo letterCup w) ++ Expr.readLetters (readsOn _) = _
  rw [readLetters_eq_nil_of_readSlots (readSlots_wordCup_of hcup_r w), readLetters_readsOn, List.nil_append]

/-- **The read cap of a word reads its dual and the word**, its letter caps reading no slot. -/
theorem readLetters_readCap {letterCap : ∀ a : Letter, OExpr R.signature [lo (dualLetter a), lo a] []}
    (hcapR : ∀ a, readSlots (letterCap a) = []) (w : Word) :
    Expr.readLetters (readCap lo letterCap w) = (WordNode.dualWord w ++ w).map lo := by
  show Expr.readLetters (readsOn _) ++ Expr.readLetters (wordCap lo letterCap w) = _
  rw [readLetters_eq_nil_of_readSlots (readSlots_wordCap_of hcapR w), readLetters_readsOn, List.append_nil]

variable (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo)))

/-- **The cups of the expansion with unread rail caps read the word and its dual.** -/
theorem cupLetters_datumExpansionAt : CupLetters (datumExpansionAt lo hdual rail table) := by
  intro w e he
  have he' : readCup lo (letterCupOf lo hdual) w = e := Option.some.inj he
  subst he'
  exact readLetters_readCup lo (readSlots_letterCupOf lo hdual) w

/-- **The caps of the expansion with unread rail caps that read slots read the dual of the word and the word**: a cap
reading a slot is a read cap. -/
theorem capLettersRead_datumExpansionAt : CapLettersRead (datumExpansionAt lo hdual rail table) := by
  intro w e he hne
  have he' : wordCapAt lo (letterCapOf lo hdual) rail w = e := Option.some.inj he
  subst he'
  unfold wordCapAt at hne ⊢
  split_ifs with hrw
  · rw [ite_eq_left hrw] at hne
    exact absurd (readSlots_wordCap_of (readSlots_letterCapOf lo hdual) w) hne
  · exact readLetters_readCap lo (readSlots_letterCapOf lo hdual) w

/-- A word cap without rails has two read slots per letter. -/
theorem readSlots_wordCapAt_length (w : Word) (hrw : railWord rail w = false) :
    (readSlots (wordCapAt lo (letterCapOf lo hdual) rail w)).length = w.length + w.length := by
  unfold wordCapAt
  rw [ite_eq_right (by simp [hrw] : ¬ railWord rail w = true)]
  show ((readSlots (readsOn (S := R.signature) ((WordNode.dualWord w ++ w).map lo))).map (· + 1) ++
    (readSlots (wordCap lo (letterCapOf lo hdual) w)).map _).length = _
  rw [readSlots_wordCap_of (readSlots_letterCapOf lo hdual) w, readSlots_readsOn]
  simp [length_readsSlots, length_dualWord]

/-- A word cap of a rail word has no read slots. -/
theorem readSlots_wordCapAt_rail (w : Word) (hrw : railWord rail w = true) :
    readSlots (wordCapAt lo (letterCapOf lo hdual) rail w) = [] := by
  unfold wordCapAt
  rw [ite_eq_left hrw]
  exact readSlots_wordCap_of (readSlots_letterCapOf lo hdual) w

end Turns

/-! ## The transport read -/

section Transport

variable (lo : Letter → Fin R.letters) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo x])

/-- **The transport read reads its new current**, at the bounded read of the running current. -/
theorem readLetters_transportRead (X : Word) (M : ℕ) :
    Expr.readLetters (transportRead lo cl tr tp tin tout X M) = [cl (trW tr X M)] := by
  show Expr.readLetters (transportFold lo cl tr tp tin tout X M) ++
    ((Expr.readLetters (Expr.id [cl (trW tr X M)]) ++ Expr.readLetters (Expr.read (S := R.signature) _)) ++
      Expr.readLetters (Expr.id (X.map lo))) = _
  rw [readLetters_transportFold]
  rfl

end Transport

/-! ## The read gates of the strips -/

section Strip

variable (far dualL : Fin R.letters → Fin R.letters)
  (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
  (gate : ∀ (a : Fin R.letters) (Q : List (Fin R.letters)),
    OExpr R.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))

/-- **The read gate of a word reads its far letters, then its dual letters in reverse**, when the gates read no slot. -/
theorem readLetters_readFold (hgR : ∀ a Q, readSlots (gate a Q) = []) (W Q : List (Fin R.letters)) :
    Expr.readLetters (readFold far dualL nextPort gate W Q) = W.map far ++ (W.map dualL).reverse := by
  show Expr.readLetters (castTarget _ (gateFold far dualL nextPort gate W Q)) ++
    (Expr.readLetters (readsOn (W.map far)) ++ (Expr.readLetters (Expr.id (innerPort nextPort W Q)) ++
      Expr.readLetters (readsOn (W.map dualL).reverse))) = _
  rw [readLetters_castTarget, readLetters_eq_nil_of_readSlots (readSlots_gateFold far dualL nextPort gate hgR W Q),
    readLetters_readsOn, readLetters_readsOn]
  rfl

end Strip

end SymPlGH.Record.Direct

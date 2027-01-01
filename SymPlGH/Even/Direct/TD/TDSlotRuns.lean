module

public import SymPlGH.Even.Direct.TD.TDOracleRuns
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkTableOK

/-!
# The readers of the entries on one run from the left lift of the output

Lemmas 14.34 and 14.37, at the typed datum (Lemma 14.24). An expression
reads one run from the left lift of its output (`ReadsInRunAt`) when, at every right lift, the lifts of its readers are
the running lifts of its read word from the left lift of its output word. Then the turn coordinates of a word node with
that expansion carry the running lifts of the letters of its value from the left lift of the node, and its value typed
at the lifts of its letters is the value typed from that lift (`typedSelL_eq_typedSelZ`).

These read one run from the left lift of the output: an expression without readers; the read cup of a word
(`readsInRunAt_readCup`); the cap of a word, the read cap of a word whose permutation with its dual is trivial
(`readsInRunAt_wordCapAt`); the read gate of a word subdivision whose inner port has the trivial permutation
(`readsInRunAt_readFold`: its far run ends where its dual run starts); the transport read
(`readsInRunAt_transportRead`); and an expression whose readers sit at the right lift on letters of trivial
permutation, as COPY on letters of trivial permutation (`readsInRunAt_of_const`, `readLifts_copyFoldOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Running lifts of letters of trivial permutation -/

section Trivial

variable {n : ℕ} {H : Type} [Group H] (σ : Fin n → H)

/-- The permutation of a word of letters with trivial lifts is trivial. -/
theorem wordPerm_eq_one_of_mem : ∀ (w : List (Fin n)), (∀ a ∈ w, σ a = 1) → wordPerm σ w = 1
  | [], _ => rfl
  | a :: w, h => by
      rw [wordPerm_cons, wordPerm_eq_one_of_mem w fun b hb => h b (List.mem_cons_of_mem a hb),
        h a List.mem_cons_self, mul_one]

/-- The running lifts of letters with trivial lifts are constant. -/
theorem runLifts_eq_const : ∀ (w : List (Fin n)) (l : H), (∀ a ∈ w, σ a = 1) →
    runLifts l (w.map σ) = w.map fun _ => l
  | [], _, _ => rfl
  | a :: w, l, h => by
      simp only [List.map_cons, runLifts, h a List.mem_cons_self, one_mul,
        runLifts_eq_const w l fun b hb => h b (List.mem_cons_of_mem a hb)]

end Trivial

/-! ## One run from the left lift of the output -/

section RunAt

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H)

/-- **The readers of an expression read one run from the left lift of its output** (Lemma 13.25): at every right lift
the lifts of its readers are the running lifts of its read word from the left lift of its output word. -/
def ReadsInRunAt {u v : List (Fin R₀.letters)} (e : OExpr R₀.signature u v) : Prop :=
  ∀ ρ : H, T.readLifts ρ e = runLifts (leftLift T.σ v ρ) ((Expr.readLetters e).map T.σ)

/-- An expression without read slots reads in one run. -/
theorem readsInRunAt_of_readSlots {u v : List (Fin R₀.letters)} {e : OExpr R₀.signature u v}
    (h : readSlots e = []) : ReadsInRunAt T e := fun ρ => by
  rw [readLifts_eq_nil T h, readLetters_eq_nil h]
  rfl

/-- **The read cup of a word reads one run from the left lift of its output.** -/
theorem readsInRunAt_readCup (lo : Letter → Fin R₀.letters)
    (letterCup : ∀ a : Letter, OExpr R₀.signature [] [lo a, lo (dualLetter a)]) (h : ∀ a, readSlots (letterCup a) = [])
    (w : Word) : ReadsInRunAt T (readCup lo letterCup w) := by
  intro ρ
  have h0 := readSlots_wordCup_of h w
  change T.readLifts ρ (wordCup lo letterCup w) ++ T.readLifts ρ (readsOn _) =
    runLifts _ ((Expr.readLetters (wordCup lo letterCup w) ++ Expr.readLetters (readsOn _)).map T.σ)
  rw [readLifts_eq_nil T h0, readLetters_eq_nil h0, T.readLifts_readsOn, readLetters_readsOn, List.nil_append,
    List.nil_append]

/-- **The cap of a word reads one run from the left lift of its output** when the permutation of the word with its
dual is trivial: the read cap from its right lift, the genuine cap of a rail word reads nothing. -/
theorem readsInRunAt_wordCapAt (lo : Letter → Fin R₀.letters)
    (letterCap : ∀ a : Letter, OExpr R₀.signature [lo (dualLetter a), lo a] []) (h : ∀ a, readSlots (letterCap a) = [])
    (rail : Letter → Bool) (w : Word) (hw : wordPerm T.σ ((WordNode.dualWord w ++ w).map lo) = 1) :
    ReadsInRunAt T (wordCapAt lo letterCap rail w) := by
  have h0 := readSlots_wordCap_of h w
  unfold wordCapAt
  split_ifs
  · exact readsInRunAt_of_readSlots T h0
  · intro ρ
    change T.readLifts ρ (readsOn _) ++ T.readLifts ρ (wordCap lo letterCap w) =
      runLifts (leftLift T.σ [] ρ) ((Expr.readLetters (readsOn _) ++ Expr.readLetters (wordCap lo letterCap w)).map
        T.σ)
    rw [readLifts_eq_nil T h0, readLetters_eq_nil h0, T.readLifts_readsOn, readLetters_readsOn, List.append_nil,
      List.append_nil, leftLift_nil]
    congr 1
    rw [leftLift, hw, inv_one, one_mul]

/-- **The read gate of a word subdivision reads one run from the left lift of its output** when its inner port has the
trivial permutation (Lemma 14.37): the dual run starts at the lift after the far run. -/
theorem readsInRunAt_readFold (far dualL : Fin R₀.letters → Fin R₀.letters)
    (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters))
    (gate : ∀ (a : Fin R₀.letters) (Q : List (Fin R₀.letters)),
      OExpr R₀.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))
    (hgR : ∀ a Q, readSlots (gate a Q) = []) (W Q : List (Fin R₀.letters))
    (hin : wordPerm T.σ (innerPort nextPort W Q) = 1) : ReadsInRunAt T (readFold far dualL nextPort gate W Q) := by
  intro ρ
  have h0 : readSlots (castTarget (stripOut_eq far dualL nextPort W Q (innerPort nextPort W Q))
      (gateFold far dualL nextPort gate W Q)) = [] := by
    rw [readSlots_castTarget, readSlots_gateFold far dualL nextPort gate hgR]
  change T.readLifts ρ (castTarget _ (gateFold far dualL nextPort gate W Q)) ++
      (T.readLifts _ (readsOn (W.map far)) ++ ([] ++ T.readLifts ρ (readsOn (W.map dualL).reverse))) =
    runLifts (leftLift T.σ (W.map far ++ (innerPort nextPort W Q ++ (W.map dualL).reverse)) ρ)
      ((Expr.readLetters (castTarget _ (gateFold far dualL nextPort gate W Q)) ++
        (Expr.readLetters (readsOn (W.map far)) ++ ([] ++ Expr.readLetters (readsOn (W.map dualL).reverse)))).map T.σ)
  rw [readLifts_eq_nil T h0, readLetters_eq_nil h0, T.readLifts_readsOn, T.readLifts_readsOn, readLetters_readsOn,
    readLetters_readsOn, List.nil_append, List.nil_append, List.nil_append, List.nil_append, runLifts_map_append,
    wordPerm_mul_leftLift_append, ← leftLift_append]
  congr 2
  rw [leftLift_append]
  simp [leftLift, hin]

/-- **The transport read reads one run from the left lift of its output** (Lemma 14.37): its one reader, on the new
current at the left end of the output. -/
theorem readsInRunAt_transportRead (lo : Letter → Fin R₀.letters) (cl : ℕ → Fin R₀.letters) (tr : Letter → ℕ → ℕ)
    (tp : Letter → ℕ → Fin R₀.signature.coupons)
    (tin : ∀ x M, R₀.signature.input (tp x M) = [lo x, cl M])
    (tout : ∀ x M, R₀.signature.output (tp x M) = [cl (tr x M), lo x]) (X : Word) (N : ℕ) :
    ReadsInRunAt T (transportRead lo cl tr tp tin tout X N) := by
  intro ρ
  have h0 := EvenProg.readSlots_transportFold lo cl tr tp tin tout X N
  change T.readLifts ρ (transportFold lo cl tr tp tin tout X N) ++
      (T.readLifts (leftLift T.σ (X.map lo) ρ) (boundedRead (cl (trW tr X N))) ++
        T.readLifts ρ (SymPlGH.Evaluation.Odd.Record.Expr.id (S := R₀.signature) (X.map lo))) =
    runLifts (leftLift T.σ (cl (trW tr X N) :: X.map lo) ρ)
      ((Expr.readLetters (transportFold lo cl tr tp tin tout X N) ++
        (Expr.readLetters (boundedRead (S := R₀.signature) (cl (trW tr X N))) ++
          Expr.readLetters (SymPlGH.Evaluation.Odd.Record.Expr.id (S := R₀.signature) (X.map lo)))).map T.σ)
  rw [readLifts_eq_nil T h0, readLetters_eq_nil h0]
  simp only [boundedRead, LiftedLetters.readLifts, Expr.readLetters, List.nil_append, List.append_nil,
    List.map_cons, List.map_nil, runLifts]
  rw [← leftLift_append]
  rfl

/-- **An expression whose readers sit at the right lift on letters of trivial permutation reads one run from the left
lift of its output**, when its output letters have the trivial permutation too. -/
theorem readsInRunAt_of_const {u v : List (Fin R₀.letters)} {e : OExpr R₀.signature u v}
    (hv : ∀ a ∈ v, T.σ a = 1) (hl : ∀ a ∈ Expr.readLetters e, T.σ a = 1)
    (hc : ∀ ρ, T.readLifts ρ e = (Expr.readLetters e).map fun _ => ρ) : ReadsInRunAt T e := fun ρ => by
  rw [hc ρ, show leftLift T.σ v ρ = ρ by simp [leftLift, wordPerm_eq_one_of_mem T.σ v hv],
    runLifts_eq_const T.σ _ ρ hl]

/-- **A coupon read at its output on letters of trivial permutation reads its readers at the right lift.** -/
theorem readLifts_couponRead (c : Fin R₀.signature.coupons) {u v : List (Fin R₀.letters)}
    (hin : R₀.signature.input c = u) (hout : R₀.signature.output c = v) (hv : ∀ a ∈ v, T.σ a = 1) (ρ : H) :
    T.readLifts ρ (couponRead c hin hout) = (Expr.readLetters (couponRead c hin hout)).map fun _ => ρ := by
  have h0 : readSlots (castTarget hout (castSource hin (SymPlGH.Evaluation.Odd.Record.Expr.coupon
      (S := R₀.signature) c))) = [] := by
    rw [readSlots_castTarget, readSlots_castSource]
    rfl
  change T.readLifts ρ (castTarget hout (castSource hin (SymPlGH.Evaluation.Odd.Record.Expr.coupon c))) ++
      T.readLifts ρ (readsOn v) =
    (Expr.readLetters (castTarget hout (castSource hin (SymPlGH.Evaluation.Odd.Record.Expr.coupon
      (S := R₀.signature) c))) ++ Expr.readLetters (readsOn (S := R₀.signature) v)).map fun _ => ρ
  rw [readLifts_eq_nil T h0, readLetters_eq_nil h0, T.readLifts_readsOn, readLetters_readsOn, List.nil_append,
    List.nil_append, show leftLift T.σ v ρ = ρ by simp [leftLift, wordPerm_eq_one_of_mem T.σ v hv],
    runLifts_eq_const T.σ v ρ hv]

variable (P : Fin R₀.letters → Prop) (oneE : ∀ a : Fin R₀.letters, P a → OExpr R₀.signature [] [a])
  (dupE : ∀ a b : Fin R₀.letters, P a → P b → OExpr R₀.signature [a] [a, b])

/-- **COPY on letters of trivial permutation reads its readers at the right lift** (Theorem 14.1),
when its unit states and
duplications do, and its read letters have the trivial permutation. -/
theorem readLifts_copyFoldOn (hP : ∀ a, P a → T.σ a = 1)
    (hone : ∀ a ha ρ, T.readLifts ρ (oneE a ha) = (Expr.readLetters (oneE a ha)).map fun _ => ρ)
    (hdup : ∀ a b ha hb ρ, T.readLifts ρ (dupE a b ha hb) = (Expr.readLetters (dupE a b ha hb)).map fun _ => ρ) :
    ∀ (W : List (Fin R₀.letters)) (hW : ∀ a ∈ W, P a) (ρ : H),
      T.readLifts ρ (copyFoldOn P oneE dupE W hW) = (Expr.readLetters (copyFoldOn P oneE dupE W hW)).map fun _ => ρ
  | [], _, _ => rfl
  | a :: W, hW, ρ => by
      have ha : P a := hW a List.mem_cons_self
      have aux : ∀ (W : List (Fin R₀.letters)) (hW : ∀ b ∈ W, P b),
          T.readLifts ρ (copyFoldAuxOn P oneE dupE a ha W hW) =
            (Expr.readLetters (copyFoldAuxOn P oneE dupE a ha W hW)).map fun _ => ρ := by
        intro W
        induction W with
        | nil => exact fun _ => hone a ha ρ
        | cons b W ih =>
            intro hW
            have hW' : ∀ c ∈ W, P c := fun c hc => hW c (List.mem_cons_of_mem b hc)
            have hl : leftLift T.σ W ρ = ρ := by
              simp [leftLift, wordPerm_eq_one_of_mem T.σ W fun c hc => hP c (hW' c hc)]
            change T.readLifts ρ (copyFoldAuxOn P oneE dupE a ha W hW') ++
                (T.readLifts (leftLift T.σ W ρ) (dupE a b ha (hW b List.mem_cons_self)) ++
                  T.readLifts ρ (SymPlGH.Evaluation.Odd.Record.Expr.id (S := R₀.signature) W)) =
              (Expr.readLetters (copyFoldAuxOn P oneE dupE a ha W hW') ++
                (Expr.readLetters (dupE a b ha (hW b List.mem_cons_self)) ++
                  Expr.readLetters (SymPlGH.Evaluation.Odd.Record.Expr.id (S := R₀.signature) W))).map fun _ => ρ
            rw [ih hW', hl, hdup]
            simp [LiftedLetters.readLifts, Expr.readLetters]
      exact aux W _

end RunAt

end SymPlGH.Record.Direct

module

public import SymPlGH.Evaluation.Odd.Record.TransportConst
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalWordNodes
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripRead
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal

/-!
# The transport read at its new current as a word node

Lemma 14.37 (the incoming `N` leg restricted at its own position, a bounded
operation), Theorem 14.1.

A table node of the transport label expands to the transport fold through `Y` of the current `N` followed by the
bounded read of the new current (`transportRead`). At the letter map ignoring the current this is the transport read
relative to the current (`heq_transportReadS_const`), whose rows are those of its fold at every output selected word
whose first letter is at the slot of the bounded read (`WordLines.fullRowOf_transportReadS`); its one turn slot is the
slot of the bounded read (`slotSel_transportReadS`). The handle of the node (`trBW`) is the transport handle with two
bounded ends of `TransportRows` at the slot of its turn, with the identities read off the leaves, the read cap of the
dual word through its expansion, and the mirror of the moved selection of `Y` on the dual word (`mirSel`); it
represents the rows of the node (`trBW_rep`, `trBF_rep`), the gates and caps at the currents being those of the letters
(`TransportConst`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open RecordDatum
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced OExpr Letter Word dualLetter trW transportFold
  transportLeaf transportRead boundedRead portWordAt cupRep capRep MapRep transportReadS transportFoldS foldWord
  foldDual foldWord_const foldDual_const length_foldWord heq_transportReadS_const readCap)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The turn slot of the transport read -/

section Slot

variable {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}

/-- **The selected letter of the turn slot agreeing with a consistent labelling of a transport read** is the new
current at the slot of the reader: the one reader slot of a transport read is that of its bounded read. The letter
transports are natural at the letters of the word, which satisfy `Q`. -/
theorem slotSel_transportReadS_of {d : ℕ} {Q : Letter → Prop}
    (natural : ∀ x, Q x → ∀ N, R.NaturalCoupon laws (tp x N)) (Y : Word) (N : ℕ) (hY : ∀ y ∈ Y, Q y)
    (ℓ : Expr.Labels R.Perms R.readerCount (transportReadS lo cl tr tp tin tout Y N)) (τ : List (Fin d))
    (hτ : readVals (transportReadS lo cl tr tp tin tout Y N) ℓ = τ.map Fin.val) :
    slotSel (cl (trW tr Y N)) τ = [⟨cl (trW tr Y N), ℓ.2.2.2.1.2.2.2⟩] := by
  have hv : readVals (transportReadS lo cl tr tp tin tout Y N) ℓ = [ℓ.2.2.2.1.2.2.2.val] := by
    have hF := readVals_forced (laws := laws) _
      (forced_transportFoldS_of (tin := tin) (tout := tout) natural Y N hY) ℓ.2.1
    unfold transportReadS boundedRead
    simp only [readVals, hF, List.nil_append, List.append_nil]
  rw [hv] at hτ
  match τ, hτ with
  | [j], hτ =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hτ
      have hj : j.val < R.readerCount (cl (trW tr Y N)) := by rw [← hτ]; exact ℓ.2.2.2.1.2.2.2.isLt
      simp only [slotSel, hj, ↓reduceDIte, List.cons.injEq, and_true]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hτ.symm))
  | [], hτ => simp at hτ
  | _ :: _ :: _, hτ => simp at hτ

end Slot

/-! ## The mirror of a selected word on the dual word -/

section Mirror

variable (lo : Letter → Fin R.letters)

/-- **The mirror of a selected word on `Y`** (Section 14): its selected letters read from the right, each carried to
the dual letter of the letter of `Y` at its place. -/
def mirSel (Y : Word) (s : SelWord R) : SelWord R :=
  List.zipWith (fun y x => curSel (lo (dualLetter y)) x) Y.reverse s.reverse

variable {lo}

/-- The current selection keeps the reader value. -/
theorem curSel_val (c : Fin R.letters) (x : Σ a : Fin R.letters, Fin (R.readerCount a)) :
    (curSel c x).2.val = x.2.val := by
  by_cases hx : x.2.val < R.readerCount c
  · have e : curSel c x = ⟨c, ⟨x.2.val, hx⟩⟩ := by simp [curSel, hx]
    rw [e]
  · have e : curSel c x = x := by simp [curSel, hx]
    rw [e]

/-- The letters of the current selections are the lowered dual letters. -/
theorem letters_zipWith_curSel : ∀ (Z : Word) (t : SelWord R), t.letters = Z.map lo →
    (∀ y ∈ Z, R.readerCount (lo (dualLetter y)) = R.readerCount (lo y)) →
    SelWord.letters (List.zipWith (fun y x => curSel (lo (dualLetter y)) x) Z t) = Z.map fun y => lo (dualLetter y)
  | [], [], _, _ => rfl
  | y :: Z, x :: t, h, hc => by
      simp only [SelWord.letters, List.map_cons, List.cons.injEq] at h
      have hx : R.readerCount (lo (dualLetter y)) = R.readerCount x.1 := by rw [hc y List.mem_cons_self, h.1]
      have IH := letters_zipWith_curSel Z t h.2 fun y' hy' => hc y' (List.mem_cons_of_mem y hy')
      simp only [SelWord.letters] at IH
      simp only [List.zipWith_cons_cons, SelWord.letters, List.map_cons, curSel_fst x hx, IH]
  | [], _ :: _, h, _ => by simp [SelWord.letters] at h
  | _ :: _, [], h, _ => by simp [SelWord.letters] at h

/-- The position at `k + 1` of `x :: t` is the position at `k` of `t`. -/
theorem posOf_cons_succ (x : Σ a : Fin R.letters, Fin (R.readerCount a)) (t : SelWord R) (k : ℕ) :
    R.posOf (x :: t) (k + 1) = R.posOf t k := by
  simp [RecordDatum.posOf]

/-- The positions of the current selections are those of `t`. -/
theorem posOf_zipWith_curSel (f : Letter → Fin R.letters) : ∀ (Z : Word) (t : SelWord R), Z.length = t.length →
    ∀ k, R.posOf (List.zipWith (fun y x => curSel (f y) x) Z t) k = R.posOf t k
  | [], [], _, _ => rfl
  | y :: Z, x :: t, _, 0 => by simp [RecordDatum.posOf, curSel_val]
  | y :: Z, x :: t, h, k + 1 => by
      simp only [List.zipWith_cons_cons, posOf_cons_succ]
      exact posOf_zipWith_curSel f Z t (by simpa using h) k
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

/-- **The mirror carries the dual letters of `Y`** when dual letters have as many slots as the letters. -/
theorem letters_mirSel (Y : Word) (hcount : ∀ y ∈ Y, R.readerCount (lo (dualLetter y)) = R.readerCount (lo y))
    (s : SelWord R) (hs : s.letters = Y.map lo) : (mirSel lo Y s).letters = (WordNode.dualWord Y).map lo := by
  rw [show (WordNode.dualWord Y).map lo = Y.reverse.map fun y => lo (dualLetter y) by
    simp [WordNode.dualWord, List.map_reverse, Function.comp_def]]
  refine letters_zipWith_curSel Y.reverse s.reverse ?_ fun y hy => hcount y (List.mem_reverse.mp hy)
  show List.map Sigma.fst s.reverse = List.map lo Y.reverse
  rw [List.map_reverse, List.map_reverse]
  exact congrArg List.reverse hs

/-- **The mirror of the first letters of a selected word is diagonal to them** (Section 14). -/
theorem turnDiag_mirSel (Y : Word) (s : SelWord R) (hs : Y.length ≤ s.length) :
    TurnDiag Y.length (R.appendPos (Y.map lo) (R.posOf s) (R.posOf (mirSel lo Y (s.take Y.length)))) := by
  intro k hk
  unfold RecordDatum.appendPos
  have hk1 : k < (Y.map lo).length := by simpa using hk
  have hk2 : ¬ (Y.length + Y.length - 1 - k < (Y.map lo).length) := by
    simp only [List.length_map]
    omega
  simp only [hk1, hk2, ↓reduceIte]
  unfold mirSel
  rw [posOf_zipWith_curSel _ _ _ (by simp only [List.length_reverse, List.length_take]; omega)]
  simp only [List.length_map]
  have hidx : Y.length + Y.length - 1 - k - Y.length = Y.length - 1 - k := by omega
  rw [hidx]
  have hlt : Y.length - 1 - k < (s.take Y.length).length := by
    simp only [List.length_take]
    omega
  unfold RecordDatum.posOf
  rw [List.getElem?_reverse hlt]
  have hidx2 : (s.take Y.length).length - 1 - (Y.length - 1 - k) = k := by
    simp only [List.length_take]
    omega
  rw [hidx2, List.getElem?_take_of_lt hk]

end Mirror

/-! ## The handle of a transport read -/

section Handle

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (lo : Letter → Fin R.letters) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (letterCap : ∀ a : Letter, OExpr R.signature [lo (dualLetter a), lo a] []) (hF : ∀ a, Forced R laws (letterCap a))
  (Pt : ProbeTables M hsize Λ val) (T : EvenTables M hsize Λ val) (Rd : ReadTables Pt T) (A : SelAlg R)
  (gateE : Letter → ℕ → R.Perms → Pt.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → Pt.Entry)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)

/-- **The handle of a transport read at its new current** (Lemma 14.37): at the selected letter of its turn
slot, the transport handle with two bounded ends, with the identities read off the leaves, the read cap of the dual
word through its expansion and the readers of the dual word at the mirror of the moved selection of `Y`. -/
def trBW {d : ℕ} (Y : Word) (N : ℕ) (τ : List (Fin d)) (h : R.Perms) (σ : A.Sel) (col : Fin M.blocks) : T.Entry :=
  match slotSel (cl (trW tr Y N)) τ with
  | [m] => trUE tr Pt T Rd A gateE idE Y N (idLeaf A T leaf (Y.map lo)) (idLeaf A T leaf [cl N])
      (idLeaf A T leaf (cl (trW tr Y N) :: Y.map lo))
      (capFallback lo letterCap hF A T couponOut carries leaf (WordNode.dualWord Y))
      (A.lit (mirSel lo Y (A.den (A.take Y.length (A.move h σ))))) h σ
      (A.cat (A.lit [m]) (A.take Y.length (A.move h σ))) col
  | _ => none

/-- **The handle of the transport read at a node of a word program**, at its source address: the travelling word is
the port word without its last letter, the current its last letter. -/
def trBF {d : ℕ} (ws : WordProgram) (s : ℕ × Bool) (τ : List (Fin d)) (h : R.Perms) (σ : A.Sel)
    (col : Fin M.blocks) : T.Entry :=
  trBW lo cl tr letterCap hF Pt T Rd A gateE idE couponOut carries leaf (portWordAt ws s).dropLast
    (lastCur (portWordAt ws s)) τ h σ col

end Handle

/-! ## The handle represents the rows -/

section Spec

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {lo : Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo x]}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [lo a, lo (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R.signature [lo (dualLetter a), lo a] []} {hF : ∀ a, Forced R laws (letterCap a)}
  {Pt : ProbeTables M hsize Λ val} {T : EvenTables M hsize Λ val} {Rd : ReadTables Pt T} {A : SelAlg R}
  {gateE : Letter → ℕ → R.Perms → Pt.LEntry}
  {idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → Pt.Entry}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R} {carries : Fin R.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry}

end Spec

/-! ## The transport nodes of a word program -/

section SpecNodes

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {X : CompressedExpansion R.signature} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x]}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {hF : ∀ a, Forced R laws (letterCap a)}
  {Pt : ProbeTables M hsize Λ val} {T : EvenTables M hsize Λ val} {Rd : ReadTables Pt T} {A : SelAlg R}
  {gateE : Letter → ℕ → R.Perms → Pt.LEntry}
  {idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → Pt.Entry}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R} {carries : Fin R.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry}
  {ws : WordProgram} {trLabel : ℕ}

end SpecNodes

end SymPlGH.Evaluation.Odd.Record

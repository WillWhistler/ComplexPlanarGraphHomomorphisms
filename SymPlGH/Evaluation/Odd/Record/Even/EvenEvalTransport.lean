module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalTransportFold

/-!
# The transport of a current through a word of the program, node by node

Section 14 (the transport `β_{X,M}` of a current through a whole word), Lemma 14.37.

The transport of the current `N` through `X₁ X₂` is the transport through `X₂` followed by the
transport of the running current `trW X₂ N` through `X₁` (`transportSplit`, of the same value as the
fold). Its entry is the composite step of two tensor steps (`trStep`):

* the identity of `X₁` beside the transport through `X₂`, at the input selected word cut at `|X₁|`;
* the transport through `X₁` of the running current beside the identity of `X₂`, at the output
  selected word of the first factor: the first `|X₁|` letters, then the carried slot of the current
  (`trOutA`), then the letters of `X₂`.

`trStep_rep` proves that this step represents the full row of the fold of the concatenation, from
representations of the four parts. The rows agree because the fold and its split are forced and have
the same value (`fullRowOf_forced_congr`, `value_transportFold_append'`). Their output selected words
agree by `outSel_transportFold`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced OExpr castTarget castSource Letter Word
  trW trW_append transportLeaf transportFold transportSplit transportSplitCore transportSplit_mid transportSplit_source
  transportSplit_target)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The carried slot of the current on a representation of selected words -/

/-- The output selected word of a transport on a representation: the slot of the current (the letter
after the first `n`) carried to the current `c`, then the first `n` letters. -/
def trOutA (A : SelAlg R) (c : Fin R.letters) (n : ℕ) (τ : A.Sel) : A.Sel :=
  A.cat (A.lit ((A.den (A.drop n τ)).map (curSel c))) (A.take n τ)

/-! ## Selected nodes of the fold -/

section Fold

variable {lo : Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo x]}

end Fold

/-! ## Splitting selected words -/

/-- A selected word over `w ++ [a]` splits off its last entry. -/
theorem selWord_split_last (s : SelWord R) (w : List (Fin R.letters)) (a : Fin R.letters)
    (h : s.letters = w ++ [a]) : ∃ (s' : SelWord R) (m : Σ b : Fin R.letters, Fin (R.readerCount b)),
      s = s' ++ [m] ∧ s'.letters = w ∧ m.1 = a := by
  obtain ⟨l₁, l₂, rfl, h1, h2⟩ := List.map_eq_append_iff.mp h
  obtain ⟨m, rfl, hm⟩ := List.map_eq_singleton_iff.mp h2
  exact ⟨l₁, m, rfl, h1, hm⟩

/-! ## Entry functions representing identities and transports -/

section Reps

variable (lo : Letter → Fin R.letters) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo x])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (A : SelAlg R) (T : EvenTables M hsize Λ val)

/-- **An entry function represents the identity of a word** of line letters at every consistent label,
twist, input selected word and column. -/
def IdRep (x : R.Perms → A.Sel → Fin M.blocks → T.Entry) (W : WordLines M) (w : List (Fin R.letters)) : Prop :=
  (∀ a ∈ w, M.isLine a) → ∀ (g : Expr.Labels R.Perms R.readerCount (Expr.id (S := R.signature) w)) (h h' : R.Perms),
    R.ConsistentNode laws (Expr.id w) g → h' = h → ∀ (σ : A.Sel) (su : SelWord R), A.den σ = su →
    ∀ (eu : su.letters = w) (sv : SelWord R) (ev : sv.letters = w) (c : Fin M.blocks), sv = SelWord.move h' su →
      T.Represents (x h σ c) (W.fullRowOf hsize (Expr.id w) g h' su sv eu ev c)

/-- **An entry function represents the transport of the current `N` through the word `X`** at every
consistent label, twist, input selected word and column, when the fold is a line expression. -/
def TrRep (x : R.Perms → A.Sel → Fin M.blocks → T.Entry) (W : WordLines M) (X : Word) (N : ℕ) : Prop :=
  LineExpr M (transportFold lo cl tr tp tin tout X N) →
  ∀ (ℓ : Expr.Labels R.Perms R.readerCount (transportFold lo cl tr tp tin tout X N)) (h h' : R.Perms),
    R.ConsistentNode laws (transportFold lo cl tr tp tin tout X N) ℓ → h' = h → ∀ (σ : A.Sel) (su : SelWord R),
    A.den σ = su → ∀ (eu : su.letters = X.map lo ++ [cl N]) (sv : SelWord R)
      (ev : sv.letters = cl (trW tr X N) :: X.map lo) (c : Fin M.blocks),
      sv = outSel couponOut (transportFold lo cl tr tp tin tout X N) ℓ (SelWord.move h' su) →
      T.Represents (x h σ c) (W.fullRowOf hsize (transportFold lo cl tr tp tin tout X N) ℓ h' su sv eu ev c)

/-- The transport representation is invariant under an equality of words. -/
theorem TrRep.congr {x : R.Perms → A.Sel → Fin M.blocks → T.Entry} {W : WordLines M} {X X' : Word} {N : ℕ}
    (hX : X = X') (h : TrRep lo cl tr tp tin tout couponOut A T x W X' N) :
    TrRep lo cl tr tp tin tout couponOut A T x W X N := by
  subst hX; exact h

/-- The identity representation is invariant under an equality of words. -/
theorem IdRep.congr {x : R.Perms → A.Sel → Fin M.blocks → T.Entry} {W : WordLines M} {w w' : List (Fin R.letters)}
    (hw : w = w') (h : IdRep A T x W w') : IdRep A T x W w := by
  subst hw; exact h

/-- **The entry of the transport through a concatenation** `X₁ X₂` (`|X₁| = nx`, `|X₂| = ny`, running current
`cur` between them): the composite step of the identity of `X₁` beside the transport through `X₂`, and the
transport through `X₁` beside the identity of `X₂`. -/
def trStep (nx ny cur : ℕ) (idx idy trX trY : R.Perms → A.Sel → Fin M.blocks → T.Entry)
    (h : R.Perms) (σ : A.Sel) (col : Fin M.blocks) : T.Entry :=
  T.compE (T.tensE (fun c₁ => idx (1 * h) (A.take nx σ) c₁) (trY h (A.drop nx σ) col))
    (fun c' => T.tensE
      (fun c₁ => trX (1 * 1)
        (A.take (nx + 1) (A.cat (A.take nx (A.move h σ)) (trOutA A (cl cur) ny (A.drop nx (A.move h σ))))) c₁)
      (idy 1 (A.drop (nx + 1) (A.cat (A.take nx (A.move h σ)) (trOutA A (cl cur) ny (A.drop nx (A.move h σ))))) c'))

variable {lo cl tr tp tin tout couponOut A T}

end Reps

/-! ## The transport handle by word node -/

section Handle

variable (lo : Letter → Fin R.letters) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo x])
  (ws : WordProgram) (A : SelAlg R) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)

variable (laws) in
open Classical in
/-- **The entry of a transport fold from its expansion**: the evaluator on the fold at its consistent
labelling (used at the letters and the empty word). -/
def trFallback (X : Word) (N : ℕ) (h : R.Perms) (σ : A.Sel) (col : Fin M.blocks) : T.Entry :=
  if hF : Forced R laws (transportFold lo cl tr tp tin tout X N) then
    T.evalE couponOut carries leaf (transportFold lo cl tr tp tin tout X N)
      (exists_consistent_forced (laws := laws) _ hF).choose h (A.den σ) col
  else none

variable (laws) in
/-- **The entry of the transport of the current `N` through the port word at an address and
orientation**, node by node (for Lemma 12.4): at a concatenation the transport step of the
identities and transports of the two parts (the running current between them is part of the key), at a
dual the child in the other orientation, otherwise the fold itself. -/
def trH (i : ℕ) (b : Bool) (N : ℕ) (h : R.Perms) (σ : A.Sel) (col : Fin M.blocks) : T.Entry :=
  match ws.getD i .empty with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            trStep cl A T (pw ws r true).length (pw ws l true).length (trW tr (pw ws l true) N)
              (idH lo ws A T leaf r true) (idH lo ws A T leaf l true)
              (fun h' σ' c' => trH r true (trW tr (pw ws l true) N) h' σ' c')
              (fun h' σ' c' => trH l true N h' σ' c') h σ col
          else
            trStep cl A T (pw ws l false).length (pw ws r false).length (trW tr (pw ws r false) N)
              (idH lo ws A T leaf l false) (idH lo ws A T leaf r false)
              (fun h' σ' c' => trH l false (trW tr (pw ws r false) N) h' σ' c')
              (fun h' σ' c' => trH r false N h' σ' c') h σ col
        else trFallback laws lo cl tr tp tin tout A T couponOut carries leaf (pw ws i b) N h σ col
      else trFallback laws lo cl tr tp tin tout A T couponOut carries leaf (pw ws i b) N h σ col
  | .dual j =>
      if _hj : j < i then trH j (!b) N h σ col
      else trFallback laws lo cl tr tp tin tout A T couponOut carries leaf (pw ws i b) N h σ col
  | _ => trFallback laws lo cl tr tp tin tout A T couponOut carries leaf (pw ws i b) N h σ col
termination_by i
decreasing_by all_goals assumption

variable {lo cl tr tp tin tout ws A T couponOut carries leaf}

end Handle

/-! ## The transport whose current is the last letter of a port word -/

section LastLetter

/-- The current of the last letter of a word. -/
def lastCur (w : Word) : ℕ := (w.getLast?.map Prod.fst).getD 0

/-- The last current of `Y ++ [(N, false)]` is `N`. -/
theorem lastCur_snoc (Y : Word) (N : ℕ) : lastCur (Y ++ [(N, false)]) = N := by
  simp [lastCur]

variable (lo : Letter → Fin R.letters) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo x])
  (ws : WordProgram) (A : SelAlg R) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)

/-- **The entry of the identity of a port word without its last letter**, node by node. -/
def idD (i : ℕ) (b : Bool) (h : R.Perms) (σ : A.Sel) (c : Fin M.blocks) : T.Entry :=
  match ws.getD i .empty with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            if (pw ws l true).length = 0 then idD r true h σ c
            else T.tensE (fun c₁ => idH lo ws A T leaf r true (1 * h) (A.take (pw ws r true).length σ) c₁)
              (idD l true h (A.drop (pw ws r true).length σ) c)
          else
            if (pw ws r false).length = 0 then idD l false h σ c
            else T.tensE (fun c₁ => idH lo ws A T leaf l false (1 * h) (A.take (pw ws l false).length σ) c₁)
              (idD r false h (A.drop (pw ws l false).length σ) c)
        else leaf (Expr.id ((pw ws i b).dropLast.map lo)) (1 : R.Perms) h (A.den σ) c
      else leaf (Expr.id ((pw ws i b).dropLast.map lo)) (1 : R.Perms) h (A.den σ) c
  | .dual j =>
      if _hj : j < i then idD j (!b) h σ c
      else leaf (Expr.id ((pw ws i b).dropLast.map lo)) (1 : R.Perms) h (A.den σ) c
  | _ => leaf (Expr.id ((pw ws i b).dropLast.map lo)) (1 : R.Perms) h (A.den σ) c
termination_by i
decreasing_by all_goals assumption

variable (laws) in
/-- **The entry of the transport through a port word of its last letter** (a current entering on the
right), node by node: at a concatenation whose second part is not empty the transport step of the
identity and the transport of the first part with the identity without the last letter and this handle
of the second part; otherwise the first part, the child, or the fold itself. -/
def trT (i : ℕ) (b : Bool) (h : R.Perms) (σ : A.Sel) (col : Fin M.blocks) : T.Entry :=
  match ws.getD i .empty with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            if (pw ws l true).length = 0 then trT r true h σ col
            else trStep cl A T (pw ws r true).length ((pw ws l true).dropLast.length)
              (trW tr (pw ws l true).dropLast (lastCur (pw ws l true)))
              (idH lo ws A T leaf r true) (idD lo ws A T leaf l true)
              (fun h' σ' c' => trH laws lo cl tr tp tin tout ws A T couponOut carries leaf r true
                (trW tr (pw ws l true).dropLast (lastCur (pw ws l true))) h' σ' c')
              (fun h' σ' c' => trT l true h' σ' c') h σ col
          else
            if (pw ws r false).length = 0 then trT l false h σ col
            else trStep cl A T (pw ws l false).length ((pw ws r false).dropLast.length)
              (trW tr (pw ws r false).dropLast (lastCur (pw ws r false)))
              (idH lo ws A T leaf l false) (idD lo ws A T leaf r false)
              (fun h' σ' c' => trH laws lo cl tr tp tin tout ws A T couponOut carries leaf l false
                (trW tr (pw ws r false).dropLast (lastCur (pw ws r false))) h' σ' c')
              (fun h' σ' c' => trT r false h' σ' c') h σ col
        else trFallback laws lo cl tr tp tin tout A T couponOut carries leaf (pw ws i b).dropLast
          (lastCur (pw ws i b)) h σ col
      else trFallback laws lo cl tr tp tin tout A T couponOut carries leaf (pw ws i b).dropLast
        (lastCur (pw ws i b)) h σ col
  | .dual j =>
      if _hj : j < i then trT j (!b) h σ col
      else trFallback laws lo cl tr tp tin tout A T couponOut carries leaf (pw ws i b).dropLast
        (lastCur (pw ws i b)) h σ col
  | _ => trFallback laws lo cl tr tp tin tout A T couponOut carries leaf (pw ws i b).dropLast
      (lastCur (pw ws i b)) h σ col
termination_by i
decreasing_by all_goals assumption

variable {lo cl tr tp tin tout ws A T couponOut carries leaf}

end LastLetter

end SymPlGH.Evaluation.Odd.Record

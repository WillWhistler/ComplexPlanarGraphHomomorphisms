module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkTabs
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLifted
public import SymPlGH.Even.Direct.LabelledTextLiftsProgram
public import SymPlGH.Evaluation.Odd.Record.Even.EvenOccurrenceScalars

/-!
# The occurrences at the lifts, by one finite table

Lemma 14.37, read at the lifts of the letters (Section 14). The row of an occurrence at the lifts is
a function of its coupon, its label, the right lift, the label of the
move of its input, the twist of its input line, its input selected word and the column: finitely many values for
inputs of a bounded length, twisted occurrences included. Where every such row is represented by an entry of the
tables under a condition `occOK` (`hrep`), an entry is chosen for each (`occTableL`, `occTableL_rep`); the evaluator at
the lifts reads an occurrence at the variable read (`occHL`), which represents the row of the occurrence at every
labelling agreeing with the tuple (`occHL_rep`). The columns and the output selected words of the occurrences are one
table on a finite set of keys, a program (`occTabPL`, `occTabPL_run`), whose column represents the row of the
occurrence (`occTabPL_rep`, the hypothesis `hleaf` of `evalOL_spec` at the occurrences). A row in the lines whose
scalar is a value of the ledger is represented by an entry (`exists_represents_of_inLines`), so `hrep` holds where the
rows of the occurrences are in the lines and their scalars are values of the ledger (`occRep_of_inLines`), in
particular where the ledger values contain the proportionality coefficients of the rows of the occurrences against the
representatives (`occRep_of_couponScales`; the tables of `exists_probeTablesWithCouponScales`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr finTypeBits liftBits)
open SymPlGH.Record.Direct.CompileProg (NB)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## Entries of the rows in the lines -/

section Represents

variable (T : EvenTables M hsize Λ val)

/-- **A row in the lines whose scalar is a value of the ledger is represented by an entry.** -/
theorem exists_represents_of_inLines {x : M.FullRow} (hx : InLines T.rep x)
    (hval : ∀ (c : L.K) (r : Fin T.n), c ≠ 0 → x = c • T.rep r → ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c) :
    ∃ e : T.Entry, T.Represents e x := by
  rcases hx with h0 | ⟨c, r, hc, hcr⟩
  · exact ⟨some none, by simp, by simp [EvenTables.entryVal, h0]⟩
  · obtain ⟨g, hg⟩ := hval c r hc hcr
    exact ⟨some (some (g, r)), by simp, by simp [EvenTables.entryVal, hg, hcr]⟩

end Represents

/-! ## The entries of the occurrences -/

section Occ

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}
  (T : EvenTables M hsize Λ val) (lift : Fin n → H)
  (mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a)))
  (outSelL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e →
    List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a)))
  (rowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tu tv : List (Σ a : Fin n, Fin (readers a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
      Fin M.blocks → M.FullRow)

/-- **The output selected word of an occurrence at a right lift**, at a label of its coupon, on its input moved by a
label at the left lift of its input. -/
def occOutL (k : Fin S.coupons) (g : R.Perms) (ρ : H) (h : R.Perms) (tu : List (Σ a : Fin n, Fin (readers a))) :
    List (Σ a : Fin n, Fin (readers a)) :=
  outSelL ρ (Expr.coupon k) g (mv h (leftLift lift (S.input k) ρ) tu)

variable (occOK : Fin S.coupons → R.Perms → H → R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → Prop)

variable (hrep : ∀ (k : Fin S.coupons) (g : R.Perms) (ρ : H) (h : R.Perms) (s : H)
  (tu : List (Σ a : Fin n, Fin (readers a))) (col : Fin M.blocks) (eu : tu.map Sigma.fst = S.input k)
  (ev : (occOutL lift mv outSelL k g ρ h tu).map Sigma.fst = S.output k), occOK k g ρ h s tu →
  ∃ x : T.Entry, T.Represents x (rowL ρ (Expr.coupon k) g h s tu (occOutL lift mv outSelL k g ρ h tu) eu ev col))

/-- **The rows of the occurrences are represented by entries** (the producer of `hrep`): where the row of an
occurrence is in the lines (`inLines_fullRowOfL` at the occurrences) and its scalar is a value of the ledger. -/
theorem occRep_of_inLines
    (hlines : ∀ (k : Fin S.coupons) (g : R.Perms) (ρ : H) (h : R.Perms) (s : H)
      (tu : List (Σ a : Fin n, Fin (readers a))) (col : Fin M.blocks) (eu : tu.map Sigma.fst = S.input k)
      (ev : (occOutL lift mv outSelL k g ρ h tu).map Sigma.fst = S.output k), occOK k g ρ h s tu →
      InLines T.rep (rowL ρ (Expr.coupon k) g h s tu (occOutL lift mv outSelL k g ρ h tu) eu ev col))
    (hscal : ∀ (k : Fin S.coupons) (g : R.Perms) (ρ : H) (h : R.Perms) (s : H)
      (tu : List (Σ a : Fin n, Fin (readers a))) (col : Fin M.blocks) (eu : tu.map Sigma.fst = S.input k)
      (ev : (occOutL lift mv outSelL k g ρ h tu).map Sigma.fst = S.output k), occOK k g ρ h s tu →
      ∀ (c : L.K) (r : Fin T.n), c ≠ 0 →
        rowL ρ (Expr.coupon k) g h s tu (occOutL lift mv outSelL k g ρ h tu) eu ev col = c • T.rep r →
          ∃ g' : Λ, ((val g' : L.Kˣ) : L.K) = c) :
    ∀ (k : Fin S.coupons) (g : R.Perms) (ρ : H) (h : R.Perms) (s : H)
      (tu : List (Σ a : Fin n, Fin (readers a))) (col : Fin M.blocks) (eu : tu.map Sigma.fst = S.input k)
      (ev : (occOutL lift mv outSelL k g ρ h tu).map Sigma.fst = S.output k), occOK k g ρ h s tu →
      ∃ x : T.Entry, T.Represents x (rowL ρ (Expr.coupon k) g h s tu (occOutL lift mv outSelL k g ρ h tu) eu ev col) :=
  fun k g ρ h s tu col eu ev hok =>
    exists_represents_of_inLines T (hlines k g ρ h s tu col eu ev hok) (hscal k g ρ h s tu col eu ev hok)

/-- **The rows of the occurrences are represented by entries when the ledger pays their coefficients** (Lemma 14.37,
the occurrence factors of the ledger): where the rows of the occurrences are in the lines and the ledger values contain
the proportionality coefficients of the rows of the occurrences against the representatives (the coverage of
`exists_probeTablesWithCouponScales`). -/
theorem occRep_of_couponScales (hpay : ∀ c ∈ couponScales rowL T.rep, ∃ a : Λ, ((val a : L.Kˣ) : L.K) = c)
    (hlines : ∀ (k : Fin S.coupons) (g : R.Perms) (ρ : H) (h : R.Perms) (s : H)
      (tu : List (Σ a : Fin n, Fin (readers a))) (col : Fin M.blocks) (eu : tu.map Sigma.fst = S.input k)
      (ev : (occOutL lift mv outSelL k g ρ h tu).map Sigma.fst = S.output k), occOK k g ρ h s tu →
      InLines T.rep (rowL ρ (Expr.coupon k) g h s tu (occOutL lift mv outSelL k g ρ h tu) eu ev col)) :
    ∀ (k : Fin S.coupons) (g : R.Perms) (ρ : H) (h : R.Perms) (s : H)
      (tu : List (Σ a : Fin n, Fin (readers a))) (col : Fin M.blocks) (eu : tu.map Sigma.fst = S.input k)
      (ev : (occOutL lift mv outSelL k g ρ h tu).map Sigma.fst = S.output k), occOK k g ρ h s tu →
      ∃ x : T.Entry, T.Represents x (rowL ρ (Expr.coupon k) g h s tu (occOutL lift mv outSelL k g ρ h tu) eu ev col) :=
  occRep_of_inLines T lift mv outSelL rowL occOK hlines fun k g ρ h s tu col eu ev _ c r hc e =>
    hpay c ⟨hc, _, mem_couponRows rowL k ρ g h s tu _ eu ev col, r, e⟩

open Classical in
/-- **The table of the occurrences at the lifts**: at every key where the input and output selected words are on the
words of the coupon and the condition `occOK` holds, an entry representing the row of the occurrence. -/
def occTableL (k : Fin S.coupons) (g : R.Perms) (ρ : H) (h : R.Perms) (s : H)
    (tu : List (Σ a : Fin n, Fin (readers a))) (col : Fin M.blocks) : T.Entry :=
  if eu : tu.map Sigma.fst = S.input k then
    if ev : (occOutL lift mv outSelL k g ρ h tu).map Sigma.fst = S.output k then
      if hok : occOK k g ρ h s tu then (hrep k g ρ h s tu col eu ev hok).choose else none
    else none
  else none

/-- The occurrence table at the lifts represents the occurrence of coupon `k` at the given labels and lifts. -/
theorem occTableL_rep (k : Fin S.coupons) (g : R.Perms) (ρ : H) (h : R.Perms) (s : H)
    (tu : List (Σ a : Fin n, Fin (readers a))) (col : Fin M.blocks) (eu : tu.map Sigma.fst = S.input k)
    (ev : (occOutL lift mv outSelL k g ρ h tu).map Sigma.fst = S.output k) (hok : occOK k g ρ h s tu) :
    T.Represents (occTableL T lift mv outSelL rowL occOK hrep k g ρ h s tu col)
      (rowL ρ (Expr.coupon k) g h s tu (occOutL lift mv outSelL k g ρ h tu) eu ev col) := by
  have e : occTableL T lift mv outSelL rowL occOK hrep k g ρ h s tu col = (hrep k g ρ h s tu col eu ev hok).choose := by
    simp [occTableL, eu, ev, hok]
  rw [e]
  exact (hrep k g ρ h s tu col eu ev hok).choose_spec

variable {d : ℕ} (code : R.Perms ↪ Fin d)

/-- **An occurrence at the variable read**: the entry at the label decoded from the variable. -/
def occHL (k : Fin S.coupons) (t : Option (Fin d)) (ρ : H) (h : R.Perms) (s : H)
    (tu : List (Σ a : Fin n, Fin (readers a))) (col : Fin M.blocks) : T.Entry :=
  match t.bind (Expr.decodePerm code) with
  | some g => occTableL T lift mv outSelL rowL occOK hrep k g ρ h s tu col
  | none => none

/-- **The occurrence read at the variable of a tuple represents its row** at every labelling agreeing with the tuple
where the condition `occOK` holds (the hypothesis `hleaf` of `evalOL_spec` at the occurrences). -/
theorem occHL_rep (hrL : ∀ a, readers a ≤ d) (X : CompressedExpansion S) (ws : SymPlGH.Record.Direct.WordProgram)
    (k : Fin S.coupons) {E : Σ u v, OExpr S u v} {ps : List ℕ} (hE : CExpr.expandVars X ws (.occ k) = some (E, ps))
    (ℓ : Expr.Labels R.Perms readers E.2.2) (y : List (Fin d)) (hy : Agrees code hrL E.2.2 ℓ ps y) (ρ : H)
    (h : R.Perms) (s : H) (tu : List (Σ a : Fin n, Fin (readers a))) (eu : tu.map Sigma.fst = E.1)
    (tv : List (Σ a : Fin n, Fin (readers a))) (ev : tv.map Sigma.fst = E.2.1) (col : Fin M.blocks)
    (htv : tv = outSelL ρ E.2.2 ℓ (mv h (leftLift lift E.1 ρ) tu))
    (hok : ∀ g, (y.head?).bind (Expr.decodePerm code) = some g → occOK k g ρ h s tu) :
    T.Represents (occHL T lift mv outSelL rowL occOK hrep code k y.head? ρ h s tu col)
      (rowL ρ E.2.2 ℓ h s tu tv eu ev col) := by
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
  obtain ⟨rfl, rfl⟩ := hE
  unfold Agrees at hy
  rcases hy with _ | ⟨hp, hrest⟩
  rcases hrest
  simp only [Expr.encode, List.getElem?_cons_zero, Option.some.injEq] at hp
  subst hp htv
  have hok' := hok ℓ (by simp [Expr.decodePerm_code])
  simp only [occHL, List.head?_cons, Option.bind_some, Expr.decodePerm_code]
  exact occTableL_rep T lift mv outSelL rowL occOK hrep k ℓ ρ h s tu col eu ev hok'

/-! ## The table of the occurrences -/

variable [Fintype H] [DecidableEq H] (LB : LedgerOps Λ)

variable (n readers) in
/-- The encoding of a selected letter, by its number. -/
abbrev slotLBits : BitEncoding (Σ a : Fin n, Fin (readers a)) := finTypeBits (Σ a : Fin n, Fin (readers a))

variable (R n readers d) in
/-- The encoding of a key of the table of the occurrences: a coupon number, the variable read, the right lift, the
label of the move, the twist and the input selected word. -/
abbrev occKeyLBits : BitEncoding (ℕ × Option (Fin d) × H × R.Perms × H × List (Σ a : Fin n, Fin (readers a))) :=
  prodBitEncoding NB (prodBitEncoding (optionBitEncoding (finBitEncoding d)) (prodBitEncoding (liftBits H)
    (prodBitEncoding permsBits (prodBitEncoding (liftBits H) (listBitEncoding (slotLBits n readers))))))

variable (H n readers d) in
/-- **The keys of the table of the occurrences**: the coupon numbers below `nc`, every variable read, right lift, label,
twist, and input of length at most `m`. -/
def occKeysL (nc m : ℕ) : List (ℕ × Option (Fin d) × H × R.Perms × H × List (Σ a : Fin n, Fin (readers a))) :=
  (List.range nc).flatMap fun k => (optVars d).flatMap fun t => (Finset.univ : Finset H).toList.flatMap fun ρ =>
    (MemoKey.permsList (R := R)).flatMap fun h => (Finset.univ : Finset H).toList.flatMap fun s =>
      (listsUpTo (Finset.univ : Finset (Σ a : Fin n, Fin (readers a))).toList m).map fun tu => (k, t, ρ, h, s, tu)

omit [Group H] [DecidableEq H] in
/-- The keys of an occurrence at the lifts lie in the list of occurrence keys. -/
theorem mem_occKeysL {nc m k : ℕ} (hk : k < nc) (t : Option (Fin d)) (ρ : H) (h : R.Perms) (s : H)
    {tu : List (Σ a : Fin n, Fin (readers a))} (htu : tu.length ≤ m) :
    (k, t, ρ, h, s, tu) ∈ occKeysL n H readers d (R := R) nc m := by
  simp only [occKeysL, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨k, hk, t, mem_optVars t, ρ, by simp, h, mem_permsList h, s, by simp, tu,
    mem_listsUpTo _ m tu htu (fun a _ => by simp), rfl⟩

/-- **The column and the output selected word of an occurrence** at a key. -/
def occValL (x : ℕ × Option (Fin d) × H × R.Perms × H × List (Σ a : Fin n, Fin (readers a))) :
    (Fin M.blocks → T.Entry) × List (Σ a : Fin n, Fin (readers a)) :=
  if hk : x.1 < S.coupons then
    (fun col => occHL T lift mv outSelL rowL occOK hrep code ⟨x.1, hk⟩ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
        x.2.2.2.2.2 col,
      occOutL lift mv outSelL ⟨x.1, hk⟩ ((x.2.1.bind (Expr.decodePerm code)).getD 1) x.2.2.1 x.2.2.2.1 x.2.2.2.2.2)
  else (noneCol T, [])

/-- **The table of the occurrences at the lifts**, for inputs of length at most `mI`, as a program. -/
def occTabPL (mI : ℕ) : Program (ℕ × Option (Fin d) × H × R.Perms × H × List (Σ a : Fin n, Fin (readers a)))
    ((Fin M.blocks → T.Entry) × List (Σ a : Fin n, Fin (readers a))) (occKeyLBits R n readers d)
    (prodBitEncoding (colBits T LB) (listBitEncoding (slotLBits n readers))) :=
  fixedFiniteValueTableProgram _ _ (occKeysL n H readers d (R := R) S.coupons mI)
    (occValL T lift mv outSelL rowL occOK hrep code) (noneCol T, [])

/-- The occurrence table program at the lifts looks up the table entry of a key. -/
theorem occTabPL_run (mI k : ℕ) (t : Option (Fin d)) (ρ : H) (h : R.Perms) (s : H)
    (tu : List (Σ a : Fin n, Fin (readers a))) (htu : tu.length ≤ mI) :
    (occTabPL T lift mv outSelL rowL occOK hrep code LB mI).run (k, t, ρ, h, s, tu) =
      occValL T lift mv outSelL rowL occOK hrep code (k, t, ρ, h, s, tu) := by
  by_cases hk : k < S.coupons
  · exact fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (mem_occKeysL hk t ρ h s htu)
  · rw [occTabPL, table_run_of_not_mem]
    · simp [occValL, hk]
    · intro hm
      simp only [occKeysL, List.mem_flatMap, List.mem_map, List.mem_range] at hm
      obtain ⟨k', hk', _, _, _, _, _, _, _, _, _, _, he⟩ := hm
      simp only [Prod.mk.injEq] at he
      omega

end Occ

end SymPlGH.Evaluation.Odd.Record.EvenProg

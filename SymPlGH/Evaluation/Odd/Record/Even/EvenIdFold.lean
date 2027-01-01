module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEntryOps
public import SymPlGH.Evaluation.Odd.Record.Even.EvenNodeSlots

/-!
# The identity along a term as a fold over its tokens

Lemma 14.37. The identity of a selected word kept as a term over the decorated
program (`idSelL`) reads the identities of the nodes in the memo table and is otherwise the tensor step along the
term. On the postfix tokens of the term it is a fold with a stack of columns (`idStep`): an explicit word pushes the
column of its identity leaf, a reference pushes the column of the identities of its node read in the tables of the
nodes (`lookCol`), and a concatenation replaces the two top columns by their tensor column (`tensCol`). The fold gives
the column of `idSelL` for every term without the slots of the duplications of COPY (`idFold_tokens`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (DecoProgram DecoNode Letter)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (T : EvenTables M hsize Λ val)

/-! ## The tables of the identities of the nodes -/

/-- The keys of the identities at a node: the accumulated member, the orientation and the twist. -/
abbrev IdKey (R : RecordDatum L) := R.Perms × Bool × R.Perms

/-- The number of keys of the identities at a node. -/
abbrev idKeyCard (R : RecordDatum L) : ℕ := Fintype.card (IdKey R)

/-- The keys of the identities at a node, enumerated. -/
def idKeyEquiv : IdKey R ≃ Fin (idKeyCard R) := Fintype.equivFin _

/-- The identities at a node: a column for every key. -/
abbrev IdTab := Fin (idKeyCard R) → Fin M.blocks → T.Entry

/-- The column of undefined entries. -/
def noneCol : Fin M.blocks → T.Entry := fun _ => none

/-- The column of the identities of the node `j` at a key, read from the tables of the nodes. -/
def lookCol (tabs : List (IdTab T)) (j : ℕ) (g : R.Perms) (b : Bool) (h : R.Perms) : Fin M.blocks → T.Entry :=
  (tabs.getD j fun _ => noneCol T) (idKeyEquiv (g, b, h))

/-- **The tables of the nodes read at the keys of the identities.** -/
def idLook (tabs : List (IdTab T)) : MemoKey R M.blocks → T.Entry
  | .idRef j g b h col => lookCol T tabs j g b h col
  | _ => none

/-- The tensor column of two columns: the tensor step of the first column with the second at every block. -/
def tensCol (x y : Fin M.blocks → T.Entry) : Fin M.blocks → T.Entry := fun col => T.tensE x (y col)

/-! ## The fold -/

/-- **One step of the identity along the tokens of a term**, on a stack of columns. -/
def idStep (leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry) (tabs : List (IdTab T)) (h : R.Perms)
    (st : List (Fin M.blocks → T.Entry)) (t : Tok R) : List (Fin M.blocks → T.Entry) :=
  if t.1 = 2 then tensCol T (st.getD 1 (noneCol T)) (st.getD 0 (noneCol T)) :: st.drop 2
  else if t.1 = 1 then
    (if t.2.2.1 < tabs.length then lookCol T tabs t.2.2.1 t.2.2.2.1 t.2.2.2.2 h else leafCol h []) :: st
  else if t.1 = 0 then leafCol h t.2.1 :: st
  else leafCol h [] :: st

/-- **The identity along a term** from its tokens: the top of the stack after the fold. -/
def idFold (leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry) (tabs : List (IdTab T)) (h : R.Perms)
    (ts : List (Tok R)) : Fin M.blocks → T.Entry :=
  (ts.foldl (idStep T leafCol tabs h) []).headD (noneCol T)

variable (P : DecoProgram) (D : DecoReading R)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)

/-- Off the program the identity of a node is the identity leaf of the empty word. -/
theorem idRefD_of_length_le {j : ℕ} (hj : P.length ≤ j) (g : R.Perms) (b : Bool) (h : R.Perms) (col : Fin M.blocks) :
    idRefD P D T leaf j g b h col = leaf (Expr.id (SelWord.letters ([] : SelWord R))) (1 : R.Perms) h [] col := by
  have hn : P.node j = .empty := by
    unfold DecoProgram.node
    exact List.getD_eq_default _ _ hj
  have hw : DecoSel.den P D (.ref j g b) = [] := by
    simp only [DecoSel.den, decoWordAt, DecoProgram.word_of_length_le P hj, List.reverse_nil, List.map_nil,
      ite_self]
  rw [idRefD, hn]
  dsimp only
  rw [hw]

/-- **The fold pushes the column of the identity of the term.** -/
theorem idStep_tokens (leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry)
    (hleaf : ∀ h s, leafCol h s = fun col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col)
    (tabs : List (IdTab T)) (hlen : tabs.length = P.length) (h : R.Perms) :
    ∀ σ : DecoSel R R.Perms, NoDupRef σ → ∀ st : List (Fin M.blocks → T.Entry),
      σ.tokens.foldl (idStep T leafCol tabs h) st =
        (fun col => idSelL P D T leaf tabs.length (idLook T tabs) σ h col) :: st
  | .lit s, _, st => by
      simp only [DecoSel.tokens, List.foldl_cons, List.foldl_nil, idStep]
      simp only [show (0 : ℕ) ≠ 2 from by decide, show (0 : ℕ) ≠ 1 from by decide, ↓reduceIte, hleaf]
      rfl
  | .ref j g b, _, st => by
      simp only [DecoSel.tokens, List.foldl_cons, List.foldl_nil, idStep]
      simp only [show (1 : ℕ) ≠ 2 from by decide, ↓reduceIte]
      congr 1
      funext col
      simp only [idSelL]
      split_ifs with hj
      · rfl
      · rw [idRefD_of_length_le T P D leaf (by omega) g b h col, hleaf]
  | .cat x y, hxy, st => by
      obtain ⟨hx, hy⟩ := hxy
      simp only [DecoSel.tokens, List.foldl_append, idStep_tokens leafCol hleaf tabs hlen h x hx,
        idStep_tokens leafCol hleaf tabs hlen h y hy, List.foldl_cons, List.foldl_nil, idStep, ↓reduceIte]
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
      congr 1

/-- **The identity along a term is the fold over its tokens.** -/
theorem idFold_tokens (leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry)
    (hleaf : ∀ h s, leafCol h s = fun col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col)
    (tabs : List (IdTab T)) (hlen : tabs.length = P.length) (h : R.Perms) (σ : DecoSel R R.Perms) (hσ : NoDupRef σ) :
    idFold T leafCol tabs h σ.tokens = fun col => idSelL P D T leaf tabs.length (idLook T tabs) σ h col := by
  unfold idFold
  rw [idStep_tokens T P D leaf leafCol hleaf tabs hlen h σ hσ []]
  rfl

/-! ## The fold as a program -/

section Program

open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Complexity.TM2ThreadedListFold

variable (LB : LedgerOps Λ)

/-- The encoding of the identities at a node. -/
abbrev idTabBits : BitEncoding (IdTab T) := finitePiBitEncoding fun _ => colBits T LB

/-- The encoding of the tables of the nodes. -/
abbrev tabsBits : BitEncoding (List (IdTab T)) := listBitEncoding (idTabBits T LB)

/-- The encoding of a stack of columns. -/
abbrev stackBits : BitEncoding (List (Fin M.blocks → T.Entry)) := listBitEncoding (colBits T LB)

/-- The environment of the fold: the tables of the nodes and the twist. -/
abbrev IdEnv := List (IdTab T) × R.Perms

/-- The encoding of the environment of the fold. -/
abbrev idEnvBits : BitEncoding (IdEnv T) := prodBitEncoding (tabsBits T LB) permsBits

/-- The state of the fold: the environment and the stack. -/
abbrev IdState := IdEnv T × List (Fin M.blocks → T.Entry)

/-- The encoding of the state of the fold. -/
abbrev idStateBits : BitEncoding (IdState T) := prodBitEncoding (idEnvBits T LB) (stackBits T LB)

/-- **The tensor column of two columns as a program.** -/
def tensColProgram : Program ((Fin M.blocks → T.Entry) × (Fin M.blocks → T.Entry)) (Fin M.blocks → T.Entry)
    (prodBitEncoding (colBits T LB) (colBits T LB)) (colBits T LB) :=
  colTableProgram T LB fun c => (tensEP T LB).comp ((projectFirst (colBits T LB) (colBits T LB)).fanout
    ((finitePiGet (fun _ => eBits T LB) c).comp (projectSecond (colBits T LB) (colBits T LB))))

/-- The tensor column program computes the tensor column. -/
@[simp] theorem tensColProgram_run (x y : Fin M.blocks → T.Entry) : (tensColProgram T LB).run (x, y) = tensCol T x y := by
  funext c
  simp [tensColProgram, tensCol]

/-- **The column of the identities of a node at a key, read from the tables, as a program.** -/
def lookColProgram : Program (List (IdTab T) × (ℕ × R.Perms × Bool × R.Perms)) (Fin M.blocks → T.Entry)
    (prodBitEncoding (tabsBits T LB) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding BB permsBits))))
    (colBits T LB) :=
  let I := prodBitEncoding (tabsBits T LB) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding BB permsBits)))
  let q : Program _ _ I _ := projectSecond (tabsBits T LB) _
  let tab : Program _ (IdTab T) I (idTabBits T LB) :=
    getDP ((projectFirst NB _).comp q) (projectFirst (tabsBits T LB) _) (fun _ => noneCol T)
  let key : Program _ (Fin (idKeyCard R)) I (finBitEncoding (idKeyCard R)) :=
    (ofFiniteDomain (prodBitEncoding permsBits (prodBitEncoding BB permsBits)) (finBitEncoding (idKeyCard R))
      (fun k => idKeyEquiv k)).comp ((projectSecond NB _).comp q)
  (selectFiniteProgram (finBitEncoding (idKeyCard R)) (idTabBits T LB) (colBits T LB)
    (fun i => finitePiGet (fun _ => colBits T LB) i) (noneCol T)).comp (key.fanout tab)

/-- The column lookup program reads the column of the identity tables. -/
@[simp] theorem lookColProgram_run (tabs : List (IdTab T)) (j : ℕ) (g : R.Perms) (b : Bool) (h : R.Perms) :
    (lookColProgram T LB).run (tabs, (j, g, b, h)) = lookCol T tabs j g b h := by
  simp [lookColProgram, lookCol]

variable (leafP : Program (R.Perms × SelWord R) (Fin M.blocks → T.Entry) (prodBitEncoding permsBits swBits)
  (colBits T LB))

/-- **One step of the identity along the tokens of a term as a program.** -/
def idStepProgram : Program (IdState T × Tok R) (IdState T) (prodBitEncoding (idStateBits T LB) (tokBits R))
    (idStateBits T LB) :=
  let X := prodBitEncoding (idStateBits T LB) (tokBits R)
  let s : Program _ (IdState T) X (idStateBits T LB) := projectFirst _ _
  let env : Program _ (IdEnv T) X (idEnvBits T LB) := (projectFirst _ _).comp s
  let tabs : Program _ (List (IdTab T)) X (tabsBits T LB) := (projectFirst _ _).comp env
  let hh : Program _ R.Perms X permsBits := (projectSecond _ _).comp env
  let st : Program _ (List (Fin M.blocks → T.Entry)) X (stackBits T LB) := (projectSecond _ _).comp s
  let t : Program _ (Tok R) X (tokBits R) := projectSecond _ _
  let emptyW : Program _ (SelWord R) X swBits := constant _ _ []
  let catB : Program _ (List (Fin M.blocks → T.Entry)) X (stackBits T LB) :=
    consP ((tensColProgram T LB).comp ((getDP (constant _ NB 1) st (noneCol T)).fanout (getDP (constant _ NB 0) st (noneCol T))))
      ((dropVariableFramedList (colBits T LB)).comp ((constant _ NB 2).fanout st))
  let refB : Program _ (List (Fin M.blocks → T.Entry)) X (stackBits T LB) :=
    consP (ifProgram (ltP (tokNode t) ((lengthFramedList (idTabBits T LB)).comp tabs))
      ((lookColProgram T LB).comp (tabs.fanout ((tokNode t).fanout ((tokMember t).fanout ((tokOrient t).fanout hh)))))
      (leafP.comp (hh.fanout emptyW))) st
  let litB : Program _ (List (Fin M.blocks → T.Entry)) X (stackBits T LB) := consP (leafP.comp (hh.fanout (tokSel t))) st
  let othB : Program _ (List (Fin M.blocks → T.Entry)) X (stackBits T LB) := consP (leafP.comp (hh.fanout emptyW)) st
  env.fanout (ifProgram (isNatProgram (tokTag t) 2) catB (ifProgram (isNatProgram (tokTag t) 1) refB (ifProgram (isNatProgram (tokTag t) 0) litB othB)))

variable {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry}

/-- The identity step program computes one identity step. -/
theorem idStepProgram_run (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s) (env : IdEnv T)
    (st : List (Fin M.blocks → T.Entry)) (t : Tok R) :
    (idStepProgram T LB leafP).run ((env, st), t) = (env, idStep T leafCol env.1 env.2 st t) := by
  obtain ⟨tabs, h⟩ := env
  simp only [idStepProgram, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, ifProgram_run,
    isNatProgram_run, tokTag_run, consP_run, getDP_run, constant_run, tensColProgram_run, dropVariableFramedList_run, ltP_run,
    tokNode_run, lengthFramedList_run, lookColProgram_run, tokMember_run, tokOrient_run, tokSel_run, hleafP, idStep]
  by_cases h2 : t.1 = 2
  · simp [h2]
  · by_cases h1 : t.1 = 1
    · by_cases hl : t.2.2.1 < tabs.length <;> simp [h1, hl]
    · by_cases h0 : t.1 = 0
      · simp [h0]
      · simp [h2, h1, h0]

/-- Folding the identity step program computes the identity fold. -/
theorem idStepProgram_foldl (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s) :
    ∀ (ts : List (Tok R)) (env : IdEnv T) (st : List (Fin M.blocks → T.Entry)),
      ts.foldl (fun s x => (idStepProgram T LB leafP).run (s, x)) (env, st) = (env, ts.foldl (idStep T leafCol env.1 env.2) st)
  | [], _, _ => rfl
  | t :: ts, env, st => by
      rw [List.foldl_cons, idStepProgram_run T LB leafP hleafP, idStepProgram_foldl hleafP ts env, List.foldl_cons]

/-- The first state of the fold: the environment and the empty stack. -/
def idInitProgram : Program (IdEnv T × List (Tok R)) (IdState T) (prodBitEncoding (idEnvBits T LB) (termBits R))
    (idStateBits T LB) :=
  (projectFirst (idEnvBits T LB) (termBits R)).fanout (constant _ (stackBits T LB) [])

/-- The reset state of the cap. -/
def idReset : IdState T := (([], 1), [])

/-- The constant of the cap of the fold, for identity leaves of weight at most `LK` times the size of the word and
one. -/
def idCap (LK : ℕ) : ℕ := 16 * ((M.blocks + 1) * (LB.sizeK + 1) * (3 * LK + tensW T LB + finK T + 8))

/-- **The identity along a term as a program**: a capped fold with one step per token. -/
def idFoldProgram (LK : ℕ) : Program (IdEnv T × List (Tok R)) (Fin M.blocks → T.Entry)
    (prodBitEncoding (idEnvBits T LB) (termBits R)) (colBits T LB) :=
  let top : Program (IdState T) (Fin M.blocks → T.Entry) (idStateBits T LB) (colBits T LB) :=
    getDP (constant _ NB 0) (projectSecond (idEnvBits T LB) (stackBits T LB)) (noneCol T)
  top.comp ((boundedFold (idStateBits T LB) (tokBits R) (idStepProgram T LB leafP) (idReset T) (idCap T LB LK) 2).comp
    ((idInitProgram T LB).fanout (projectSecond (idEnvBits T LB) (termBits R))))

/-! ### The states of the fold are small -/

/-- **The invariant of the fold** after `m` steps: at most `m` columns, each of weight at most `W + 2 m`. -/
def IdInv (W m : ℕ) (st : List (Fin M.blocks → T.Entry)) : Prop :=
  st.length ≤ m ∧ ∀ c ∈ st, cw T LB c ≤ W + 2 * m

/-- The column of `none` entries has weight `0`. -/
theorem cw_noneCol : cw T LB (noneCol T) = 0 := by
  unfold cw
  simp [noneCol, ew]

/-- The weight of the tensor column is at most two more than the largest of the weights of the
    columns and of the tensor table. -/
theorem cw_tensCol (x y : Fin M.blocks → T.Entry) :
    cw T LB (tensCol T x y) ≤ max (cw T LB x) (max (cw T LB y) (tensW T LB)) + 2 :=
  cw_le T LB fun c => (ew_tensE T LB x (y c)).trans (by have := ew_le_cw T LB y c; omega)

/-- The weight of a looked-up column is at most the encoding size of the tables. -/
theorem cw_lookCol_le (tabs : List (IdTab T)) (j : ℕ) (g : R.Perms) (b : Bool) (h : R.Perms) :
    cw T LB (lookCol T tabs j g b h) ≤ (tabsBits T LB).size tabs := by
  unfold lookCol
  by_cases hj : j < tabs.length
  · rw [List.getD_eq_getElem _ _ hj]
    refine (cw_le_size T LB _).trans ((finitePiBitEncoding_entry_size_le (fun _ => colBits T LB) _ _).trans ?_)
    exact elementSize_le_listBitEncodingSize (idTabBits T LB) (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (by omega)]
    simp [cw_noneCol]

variable {LK : ℕ}

/-- **One step keeps the invariant** with one more step. -/
theorem idStep_inv (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1))
    {tabs : List (IdTab T)} {h : R.Perms} {n W m : ℕ} (htabs : (tabsBits T LB).size tabs ≤ W)
    (hleafn : LK * (n + 3) ≤ W) (htensW : tensW T LB ≤ W) {st : List (Fin M.blocks → T.Entry)}
    (hst : IdInv T LB W m st) {t : Tok R} (ht : (tokBits R).size t ≤ n) :
    IdInv T LB W (m + 1) (idStep T leafCol tabs h st t) := by
  obtain ⟨hlen, hw⟩ := hst
  have hleaf : ∀ s : SelWord R, (swBits (R := R)).size s ≤ n + 2 → cw T LB (leafCol h s) ≤ W := by
    intro s hs
    have h1 := hleafW h s
    have h2 : LK * ((swBits (R := R)).size s + 1) ≤ LK * (n + 3) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hnil : cw T LB (leafCol h []) ≤ W := hleaf [] (by rw [swBits_nil]; omega)
  have hget : ∀ i, cw T LB (st.getD i (noneCol T)) ≤ W + 2 * m := by
    intro i
    by_cases hi : i < st.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact hw _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (by omega), cw_noneCol]
      omega
  unfold idStep
  split_ifs with h2 h1 hj h0
  · refine ⟨by simp only [List.length_cons, List.length_drop]; omega, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · have := cw_tensCol T LB (st.getD 1 (noneCol T)) (st.getD 0 (noneCol T))
      have := hget 1
      have := hget 0
      omega
    · have := hw c (List.mem_of_mem_drop hc)
      omega
  · refine ⟨by simp only [List.length_cons]; omega, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · have := cw_lookCol_le T LB tabs t.2.2.1 t.2.2.2.1 t.2.2.2.2 h
      omega
    · have := hw c hc
      omega
  · refine ⟨by simp only [List.length_cons]; omega, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · omega
    · have := hw c hc
      omega
  · refine ⟨by simp only [List.length_cons]; omega, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · have := hleaf t.2.1 (by have := swBits_tok_le t; omega)
      omega
    · have := hw c hc
      omega
  · refine ⟨by simp only [List.length_cons]; omega, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · omega
    · have := hw c hc
      omega

/-- The identity fold keeps the weights bounded. -/
theorem idFold_inv (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1))
    (tabs : List (IdTab T)) (h : R.Perms) {n W : ℕ} (htabs : (tabsBits T LB).size tabs ≤ W)
    (hleafn : LK * (n + 3) ≤ W) (htensW : tensW T LB ≤ W) :
    ∀ (ts : List (Tok R)), (∀ t ∈ ts, (tokBits R).size t ≤ n) → ∀ (m : ℕ) (st : List (Fin M.blocks → T.Entry)),
      IdInv T LB W m st → IdInv T LB W (m + ts.length) (ts.foldl (idStep T leafCol tabs h) st)
  | [], _, m, st, hst => hst
  | t :: ts, hts, m, st, hst => by
      rw [List.foldl_cons, List.length_cons, show m + (ts.length + 1) = m + 1 + ts.length by omega]
      exact idFold_inv hleafW tabs h htabs hleafn htensW ts (fun t' ht' => hts t' (List.mem_cons_of_mem t ht'))
        (m + 1) _ (idStep_inv T LB hleafW htabs hleafn htensW hst (hts t List.mem_cons_self))

/-- The arithmetic of the cap of the fold. -/
theorem idCap_arith {n B sK LK tW fK len W envS stS : ℕ} (hlen : len ≤ n) (hW : W ≤ LK * (n + 3) + n + tW + 2 * n)
    (henv : envS ≤ n) (hst : stS ≤ 2 * (len * (2 * (B * (2 * (sK * (W + 1)) + fK + 4) + 1) + 1) + 1)) :
    2 * envS + 1 + stS ≤ 16 * ((B + 1) * (sK + 1) * (3 * LK + tW + fK + 8)) * (n + 1) ^ 2 := by
  have h1 : W + 1 ≤ (3 * LK + tW + fK + 8) * (n + 1) := by
    have e : (3 * LK + tW + fK + 8) * (n + 1) = 3 * (LK * n) + 3 * LK + tW * n + tW + fK * n + fK + 8 * n + 8 := by
      ring
    have e2 : LK * (n + 3) = LK * n + 3 * LK := by ring
    rw [e]
    rw [e2] at hW
    omega
  have h2 : sK * (W + 1) ≤ (sK + 1) * ((3 * LK + tW + fK + 8) * (n + 1)) := Nat.mul_le_mul (Nat.le_succ _) h1
  generalize hY : (sK + 1) * ((3 * LK + tW + fK + 8) * (n + 1)) = Y at h2
  have hK3Y : fK + 4 ≤ Y := by
    have b : 3 * LK + tW + fK + 8 ≤ (3 * LK + tW + fK + 8) * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have c : (3 * LK + tW + fK + 8) * (n + 1) ≤ Y := by
      rw [← hY]; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h4 : B * (2 * (sK * (W + 1)) + fK + 4) ≤ B * (3 * Y) := Nat.mul_le_mul_left _ (by omega)
  have e4 : B * (3 * Y) = 3 * (B * Y) := by ring
  have h6 : 2 * (B * (2 * (sK * (W + 1)) + fK + 4) + 1) + 1 ≤ 6 * (B * Y + Y) := by omega
  have h7 : len * (2 * (B * (2 * (sK * (W + 1)) + fK + 4) + 1) + 1) ≤ n * (6 * (B * Y + Y)) :=
    Nat.mul_le_mul hlen h6
  have e5 : 16 * ((B + 1) * (sK + 1) * (3 * LK + tW + fK + 8)) * (n + 1) ^ 2 = 16 * (n * (B * Y + Y)) +
      16 * (B * Y + Y) := by
    rw [← hY]; ring
  have e6 : n * (6 * (B * Y + Y)) = 6 * (n * (B * Y + Y)) := by ring
  have h8 : n ≤ n * (B * Y + Y) := Nat.le_mul_of_pos_right _ (by omega)
  rw [e5]
  omega

/-- **The identity along a term as a program is the fold** on every input. -/
theorem idFoldProgram_run (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1))
    (tabs : List (IdTab T)) (h : R.Perms) (ts : List (Tok R)) :
    (idFoldProgram T LB leafP LK).run ((tabs, h), ts) = idFold T leafCol tabs h ts := by
  have e1 : (idFoldProgram T LB leafP LK).run ((tabs, h), ts) =
      (((boundedFold (idStateBits T LB) (tokBits R) (idStepProgram T LB leafP) (idReset T) (idCap T LB LK) 2).run
        ((((tabs, h), []), ts))).2).getD 0 (noneCol T) := rfl
  rw [e1, boundedFold_run, idStepProgram_foldl T LB leafP hleafP]
  · unfold idFold
    cases ts.foldl (idStep T leafCol tabs h) [] <;> rfl
  · intro consumed remaining hsplit
    set n := (prodBitEncoding (idStateBits T LB) (listBitEncoding (tokBits R))).size ((((tabs, h), []), ts))
    have hst : stateAfter (idStepProgram T LB leafP).run (((tabs, h), [])) consumed =
        ((tabs, h), consumed.foldl (idStep T leafCol tabs h) []) := idStepProgram_foldl T LB leafP hleafP consumed _ _
    rw [hst]
    have en : n = 2 * (2 * (2 * (tabsBits T LB).size tabs + 1 + (permsBits (R := R)).size h) + 1 +
        (stackBits T LB).size []) + 1 + (termBits R).size ts := by
      simp only [n, prodBitEncoding_size]
    have htabs : (tabsBits T LB).size tabs ≤ n := by omega
    have htsn : (termBits R).size ts ≤ n := by omega
    have hts : ∀ t ∈ ts, (tokBits R).size t ≤ n := fun t ht =>
      (elementSize_le_listBitEncodingSize (tokBits R) ht).trans htsn
    have hlen : consumed.length ≤ n := by
      have h1 := congrArg List.length hsplit
      simp only [List.length_append] at h1
      have h2 := length_le_listBitEncodingSize (tokBits R) ts
      have : (listBitEncoding (tokBits R)).size ts = (termBits R).size ts := rfl
      omega
    have hcons : ∀ t ∈ consumed, (tokBits R).size t ≤ n := fun t ht =>
      hts t (by rw [hsplit]; exact List.mem_append_left _ ht)
    have inv := idFold_inv T LB (W := LK * (n + 3) + n + tensW T LB) hleafW tabs h (by omega) (by omega)
      (by omega) consumed hcons 0 [] ⟨by simp, by simp⟩
    rw [Nat.zero_add] at inv
    obtain ⟨hl, hw⟩ := inv
    generalize consumed.foldl (idStep T leafCol tabs h) [] = stk at hl hw
    have hcol : ∀ c ∈ stk, (colBits T LB).size c ≤ 2 * (M.blocks * (2 * (LB.sizeK *
        ((LK * (n + 3) + n + tensW T LB + 2 * n) + 1)) + finK T + 4) + 1) := by
      intro c hc
      refine (col_size_le T LB c).trans ?_
      have h1 := hw c hc
      have h2 : LB.sizeK * (cw T LB c + 1) ≤ LB.sizeK * ((LK * (n + 3) + n + tensW T LB + 2 * n) + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have h3 := Nat.mul_le_mul_left M.blocks (show 2 * (LB.sizeK * (cw T LB c + 1)) + finK T + 4 ≤
        2 * (LB.sizeK * ((LK * (n + 3) + n + tensW T LB + 2 * n) + 1)) + finK T + 4 by omega)
      omega
    have hstk := listBitEncoding_size_le (colBits T LB) stk _ hcol
    have esz : (idStateBits T LB).size ((tabs, h), stk) = 2 * (2 * (tabsBits T LB).size tabs + 1 +
        (permsBits (R := R)).size h) + 1 + (stackBits T LB).size stk := by
      simp only [prodBitEncoding_size]
    have henv : 2 * (tabsBits T LB).size tabs + 1 + (permsBits (R := R)).size h ≤ n := by omega
    rw [esz]
    exact idCap_arith (hl.trans hlen) (by omega) henv hstk

end Program

end SymPlGH.Evaluation.Odd.Record.EvenProg

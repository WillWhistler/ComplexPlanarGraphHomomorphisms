module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenTablePass

/-!
# The identities of the nodes as one pass

See Section 28. The identities of the nodes of the decorated program (`idRefD`) are the
keys of the memo table of the lowest rank: the identity of a node reads only the identities of the nodes before it
(`idRefStep`, `idRefD_eq_step`). One pass over the nodes appends, at every node, the column of its identity at every
accumulated member, orientation and twist (`idTabsUpTo_spec`); as a program it is a table pass whose entries are a
tensor step of two columns read from the tables, one column read from the tables, or the identity leaf of the at most
one letter of a word node (`idPassProgram`, `idPassP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (DecoProgram DecoNode DecoLetter DecoWord Letter)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (T : EvenTables M hsize Λ val)

/-! ## The model -/

section Model

variable (P : DecoProgram) (D : DecoReading R)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)

/-- **The step of the identity of a node** (Lemma 14.37): `idRefD` at the node `j`, reading the identities of the nodes
before it through `look`. -/
def idRefStep (look : ℕ → R.Perms → Bool → R.Perms → Fin M.blocks → T.Entry) (j : ℕ) (g : R.Perms) (b : Bool)
    (h : R.Perms) (col : Fin M.blocks) : T.Entry :=
  match P.node j with
  | .cat l r =>
      if _hl : l < j then
        if _hr : r < j then
          if b then T.tensE (fun c₁ => look l g true (1 * h) c₁) (look r g true h col)
          else T.tensE (fun c₁ => look r g false (1 * h) c₁) (look l g false h col)
        else look l g b h col
      else if _hr : r < j then look r g b h col
      else leaf (Expr.id (SelWord.letters (DecoSel.den P D (.ref j g b)))) (1 : R.Perms) h
        (DecoSel.den P D (.ref j g b)) col
  | .dual i =>
      if _hi : i < j then look i g (!b) h col
      else leaf (Expr.id (SelWord.letters (DecoSel.den P D (.ref j g b)))) (1 : R.Perms) h
        (DecoSel.den P D (.ref j g b)) col
  | .deco k i =>
      if _hi : i < j then look i (g * D.decoVal k) b h col
      else leaf (Expr.id (SelWord.letters (DecoSel.den P D (.ref j g b)))) (1 : R.Perms) h
        (DecoSel.den P D (.ref j g b)) col
  | _ => leaf (Expr.id (SelWord.letters (DecoSel.den P D (.ref j g b)))) (1 : R.Perms) h
      (DecoSel.den P D (.ref j g b)) col

/-- The identity of a reference is one identity step. -/
theorem idRefD_eq_step (j : ℕ) (g : R.Perms) (b : Bool) (h : R.Perms) (col : Fin M.blocks) :
    idRefD P D T leaf j g b h col =
      idRefStep T P D leaf (fun i g b h c => idRefD P D T leaf i g b h c) j g b h col := by
  rw [idRefD]
  rfl

/-- The step reads `look` only at the nodes before `j`. -/
theorem idRefStep_congr {look look' : ℕ → R.Perms → Bool → R.Perms → Fin M.blocks → T.Entry} (j : ℕ)
    (hag : ∀ i, i < j → look i = look' i) (g : R.Perms) (b : Bool) (h : R.Perms) (col : Fin M.blocks) :
    idRefStep T P D leaf look j g b h col = idRefStep T P D leaf look' j g b h col := by
  unfold idRefStep
  split <;> (try split_ifs) <;> simp_all

/-- The identities of the node `j` from the tables of the nodes before it. -/
def idTabOf (tabs : List (IdTab T)) (j : ℕ) : IdTab T := fun k col =>
  idRefStep T P D leaf (fun i g b h c => lookCol T tabs i g b h c) j (idKeyEquiv.symm k).1
    (idKeyEquiv.symm k).2.1 (idKeyEquiv.symm k).2.2 col

/-- **The tables of the identities of the first `m` nodes.** -/
def idTabsUpTo : ℕ → List (IdTab T)
  | 0 => []
  | m + 1 => idTabsUpTo m ++ [idTabOf T P D leaf (idTabsUpTo m) m]

/-- Looking up an earlier table is unchanged by appending a table. -/
theorem lookCol_append (tabs : List (IdTab T)) (x : IdTab T) {i : ℕ} (hi : i < tabs.length) (g : R.Perms) (b : Bool)
    (h : R.Perms) : lookCol T (tabs ++ [x]) i g b h = lookCol T tabs i g b h := by
  simp only [lookCol, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Looking up the appended last table reads it at the key `(g, b, h)`. -/
theorem lookCol_last (tabs : List (IdTab T)) (x : IdTab T) (g : R.Perms) (b : Bool) (h : R.Perms) :
    lookCol T (tabs ++ [x]) tabs.length g b h = x (idKeyEquiv (g, b, h)) := by
  simp [lookCol, List.getD_eq_getElem?_getD]

/-- **The pass gives the identities of the nodes** (Lemma 14.37). -/
theorem idTabsUpTo_spec : ∀ m : ℕ, (idTabsUpTo T P D leaf m).length = m ∧
    ∀ i, i < m → ∀ g b h, lookCol T (idTabsUpTo T P D leaf m) i g b h = fun col => idRefD P D T leaf i g b h col
  | 0 => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | m + 1 => by
      obtain ⟨hlen, hval⟩ := idTabsUpTo_spec m
      refine ⟨by simp [idTabsUpTo, hlen], fun i hi g b h => ?_⟩
      simp only [idTabsUpTo]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [lookCol_append T _ _ (by omega)]
        exact hval i hi g b h
      · have hl2 := lookCol_last T (idTabsUpTo T P D leaf i) (idTabOf T P D leaf (idTabsUpTo T P D leaf i) i) g b h
        rw [hlen] at hl2
        rw [hl2]
        funext col
        simp only [idTabOf, Equiv.symm_apply_apply]
        rw [idRefD_eq_step]
        exact idRefStep_congr T P D leaf _ (fun j hj => by funext g b h c; rw [hval j hj g b h]) g b h col

end Model

/-! ## The word nodes have at most one letter -/

section Short

variable (P : DecoProgram)

/-- **A node whose references are not before it has at most one letter.** -/
theorem len_le_one_of_late (j : ℕ) (hlate : match P.node j with
    | .cat l r => ¬ l < j ∧ ¬ r < j
    | .dual i => ¬ i < j
    | .deco _ i => ¬ i < j
    | _ => True) : P.len j ≤ 1 := by
  unfold DecoProgram.len
  rw [DecoProgram.word_eq_node]
  revert hlate
  cases P.node j with
  | empty => intro _; simp [DecoNode.read]
  | letter p => intro _; simp [DecoNode.read]
  | cat l r => intro h; simp [DecoNode.read, h.1, h.2]
  | dual i => intro h; simp [DecoNode.read, h]
  | deco k i => intro h; simp [DecoNode.read, h]

end Short

/-! ## The pass as a program -/

section Program

open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run decoCodeProgram decoCodeProgram_run)
open SymPlGH.Record.Direct (decoNodeBits decoNodeCode)

variable (LB : LedgerOps Λ)

/-- The context of the pass of the identities: the values of the decorations and the slot data of the nodes. -/
abbrev ICtx (R : RecordDatum L) := List R.Perms × List (NodeSlots R)

/-- The encoding of the context of the pass of the identities. -/
abbrev ictxBits : BitEncoding (ICtx R) := prodBitEncoding (listBitEncoding permsBits) (listBitEncoding nodeSlotsBits)

/-- The product of two members as a program. -/
def permMulProgram : Program (R.Perms × R.Perms) R.Perms (prodBitEncoding permsBits permsBits) permsBits :=
  ofFiniteDomain _ _ fun p => p.1 * p.2

/-- The permutation product program multiplies its two inputs. -/
@[simp] theorem permMulProgram_run (g h : R.Perms) : (permMulProgram (R := R)).run (g, h) = g * h := rfl

/-- **The entry of the identity of a node at a key and a block**, read from the tables, the values of the
decorations and the slot data (the model of the program). -/
def idEntryRaw (leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry) (vals : List R.Perms)
    (sl : List (NodeSlots R)) (tabs : List (IdTab T)) (n : DecoNode) (g : R.Perms) (b : Bool) (h : R.Perms)
    (col : Fin M.blocks) : T.Entry :=
  let j := tabs.length
  let leafE := leafCol h (denToks sl [(1, [], j, g, b)]) col
  match n with
  | .cat l r =>
      if l < j then
        if r < j then
          if b then T.tensE (lookCol T tabs l g true (1 * h)) (lookCol T tabs r g true h col)
          else T.tensE (lookCol T tabs r g false (1 * h)) (lookCol T tabs l g false h col)
        else lookCol T tabs l g b h col
      else if r < j then lookCol T tabs r g b h col else leafE
  | .dual i => if i < j then lookCol T tabs i g (!b) h col else leafE
  | .deco k i => if i < j then lookCol T tabs i (g * vals.getD k 1) b h col else leafE
  | _ => leafE

variable (leafP : Program (R.Perms × SelWord R) (Fin M.blocks → T.Entry) (prodBitEncoding permsBits swBits)
  (colBits T LB))

/-- **The entry of the identity of the next node at a key and a block, as a program.** -/
def idEntryProgram (key : IdKey R) (col : Fin M.blocks) :
    Program (CellIn (ICtx R) DecoNode T (idKeyCard R)) T.Entry
      (cellInBits T LB ictxBits decoNodeBits (idKeyCard R)) (eBits T LB) :=
  let X := cellInBits T LB (ictxBits (R := R)) decoNodeBits (idKeyCard R)
  let g := key.1
  let b := key.2.1
  let h := key.2.2
  let ctx : Program _ (ICtx R) X ictxBits := (projectFirst _ _).comp (projectFirst _ _)
  let vals : Program _ (List R.Perms) X (listBitEncoding permsBits) := (projectFirst _ _).comp ctx
  let sl : Program _ (List (NodeSlots R)) X (listBitEncoding nodeSlotsBits) := (projectSecond _ _).comp ctx
  let tabs : Program _ (List (IdTab T)) X (listBitEncoding (tabBits T LB (idKeyCard R))) :=
    (projectSecond _ _).comp (projectFirst _ _)
  let jj : Program _ ℕ X NB := (lengthFramedList _).comp tabs
  let node : Program _ DecoNode X decoNodeBits := projectSecond _ _
  let code := decoCodeProgram.comp node
  let tag : Program _ ℕ X NB := (projectFirst NB _).comp code
  let a1 : Program _ ℕ X NB := (projectFirst NB _).comp ((projectSecond NB _).comp code)
  let a2 : Program _ ℕ X NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code))
  let colAt (i : Program _ ℕ X NB) (gg : Program _ R.Perms X permsBits) (bb : Bool) (hh : R.Perms) :
      Program _ (Fin M.blocks → T.Entry) X (colBits T LB) :=
    (lookColProgram T LB).comp (tabs.fanout (i.fanout (gg.fanout ((constant _ BB bb).fanout (constant _ permsBits hh)))))
  let entryAt (i : Program _ ℕ X NB) (gg : Program _ R.Perms X permsBits) (bb : Bool) (hh : R.Perms) :
      Program _ T.Entry X (eBits T LB) :=
    (finitePiGet (fun _ => eBits T LB) col).comp (colAt i gg bb hh)
  let gC : Program _ R.Perms X permsBits := constant _ _ g
  let leafE : Program _ T.Entry X (eBits T LB) :=
    (finitePiGet (fun _ => eBits T LB) col).comp (leafP.comp ((constant _ permsBits h).fanout (denToksProgram.comp
      ((singleProgram (mkTok (constant _ NB 1) (constant _ _ []) jj gC (constant _ BB b))).fanout sl))))
  let catBoth : Program _ T.Entry X (eBits T LB) :=
    if b then (tensEP T LB).comp ((colAt a1 gC true (1 * h)).fanout (entryAt a2 gC true h))
    else (tensEP T LB).comp ((colAt a2 gC false (1 * h)).fanout (entryAt a1 gC false h))
  ifProgram (isNatProgram tag 2)
    (ifProgram (ltP a1 jj) (ifProgram (ltP a2 jj) catBoth (entryAt a1 gC b h)) (ifProgram (ltP a2 jj) (entryAt a2 gC b h) leafE))
    (ifProgram (isNatProgram tag 3) (ifProgram (ltP a1 jj) (entryAt a1 gC (!b) h) leafE)
      (ifProgram (isNatProgram tag 4) (ifProgram (ltP a2 jj) (entryAt a2 (permMulProgram.comp (gC.fanout (getDP a1 vals 1))) b h) leafE)
        leafE))

variable {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry}

/-- The identity entry program computes the identity entry. -/
theorem idEntryProgram_run (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s) (vals : List R.Perms)
    (sl : List (NodeSlots R)) (tabs : List (IdTab T)) (n : DecoNode) (key : IdKey R) (col : Fin M.blocks) :
    (idEntryProgram T LB leafP key col).run (((vals, sl), tabs), n) =
      idEntryRaw T leafCol vals sl tabs n key.1 key.2.1 key.2.2 col := by
  obtain ⟨g, b, h⟩ := key
  have hl : ∀ x, (lengthFramedList (tabBits T LB (idKeyCard R))).run x = x.length := fun x =>
    lengthFramedList_run _ x
  cases n with
  | empty => simp [idEntryProgram, idEntryRaw, decoNodeCode, hleafP]
  | letter p =>
      obtain ⟨⟨x, o⟩, ⟨y, z⟩⟩ := p
      simp [idEntryProgram, idEntryRaw, decoNodeCode, hleafP]
  | cat l r =>
      simp only [idEntryProgram, idEntryRaw, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
        decoCodeProgram_run, decoNodeCode, ltP_run, hl, Program.fanout_run, constant_run, lookColProgram_run,
        finitePiGet_run, decide_true, ↓reduceIte, hleafP, denToksProgram_run, singleProgram_run, mkTok_run]
      by_cases h1 : l < tabs.length <;> by_cases h2 : r < tabs.length <;> cases b <;>
        simp [h1, h2, tensEP_run, decoNodeCode]
  | dual i =>
      simp only [idEntryProgram, idEntryRaw, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
        decoCodeProgram_run, decoNodeCode, ltP_run, hl, Program.fanout_run, constant_run, lookColProgram_run,
        finitePiGet_run, hleafP, denToksProgram_run, singleProgram_run, mkTok_run]
      by_cases h1 : i < tabs.length <;> simp [h1]
  | deco k i =>
      simp only [idEntryProgram, idEntryRaw, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
        decoCodeProgram_run, decoNodeCode, ltP_run, hl, Program.fanout_run, constant_run, lookColProgram_run,
        finitePiGet_run, hleafP, denToksProgram_run, singleProgram_run, mkTok_run, getDP_run, permMulProgram_run]
      by_cases h1 : i < tabs.length <;> simp [h1]

variable (P : DecoProgram) (D : DecoReading R)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)

/-- **The model of the program is the step of the identity** at the node after the tables. -/
theorem idEntryRaw_eq (hleafCol : ∀ h s, leafCol h s = fun col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col)
    {K : ℕ} (hK : 1 ≤ K) (vals : List R.Perms) (hvals : ∀ k, D.decoVal k = vals.getD k 1)
    (sl : List (NodeSlots R)) (hsl : ∀ j, sl.getD j emptySlots = wordSlots K D (P.word j))
    (tabs : List (IdTab T)) (g : R.Perms) (b : Bool) (h : R.Perms) (col : Fin M.blocks) :
    idEntryRaw T leafCol vals sl tabs (P.node tabs.length) g b h col =
      idRefStep T P D leaf (fun i g b h c => lookCol T tabs i g b h c) tabs.length g b h col := by
  have hden : ∀ j, P.len j ≤ 1 → denToks sl [(1, [], j, g, b)] = DecoSel.den P D (.ref j g b) := fun j hj =>
    denToks_tokens K P D sl hsl (.ref j g b) (show P.len j ≤ K by omega)
  have hlate := len_le_one_of_late P tabs.length
  unfold idEntryRaw idRefStep
  revert hlate
  cases P.node tabs.length with
  | empty => intro hlate; simp only [hden _ (hlate trivial), hleafCol]
  | letter p => intro hlate; simp only [hden _ (hlate trivial), hleafCol]
  | cat l r =>
      intro hlate
      by_cases h1 : l < tabs.length <;> by_cases h2 : r < tabs.length
      · cases b <;> simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        rw [hden _ (hlate ⟨h1, h2⟩), hleafCol]
  | dual i =>
      intro hlate
      by_cases h1 : i < tabs.length
      · simp [h1]
      · simp only [h1, ↓reduceIte, ↓reduceDIte]
        rw [hden _ (hlate h1), hleafCol]
  | deco k i =>
      intro hlate
      by_cases h1 : i < tabs.length
      · simp [h1, hvals]
      · simp only [h1, ↓reduceIte, ↓reduceDIte]
        rw [hden _ (hlate h1), hleafCol]

/-! ### The weights of the entries -/

/-- Looked-up columns of bounded tables are bounded. -/
theorem cw_lookCol_W {W : ℕ} {tabs : List (IdTab T)} (htabs : TabsW T LB (idKeyCard R) W tabs) (i : ℕ)
    (g : R.Perms) (b : Bool) (h : R.Perms) : cw T LB (lookCol T tabs i g b h) ≤ W := by
  unfold lookCol
  by_cases hi : i < tabs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact cw_le T LB fun col => htabs _ (List.getElem_mem hi) _ col
  · rw [List.getD_eq_default _ _ (by omega)]
    simp [cw_noneCol]

/-- The selected word of a reference token is at most as long as the slot data is large. -/
theorem denToks_ref_length_le (sl : List (NodeSlots R)) (j : ℕ) (g : R.Perms) (b : Bool) :
    (denToks sl [(1, [], j, g, b)]).length ≤ (listBitEncoding (nodeSlotsBits (R := R))).size sl := by
  simp only [denToks, List.flatMap_cons, List.flatMap_nil, List.append_nil, denTok,
    show (1 : ℕ) ≠ 0 from by decide, ↓reduceIte]
  have key : ∀ ns : NodeSlots R, (nodeSlotsBits (R := R)).size ns ≤ (listBitEncoding (nodeSlotsBits (R := R))).size sl →
      (match ns.1 with
        | some p => (if b = true then p.1 else p.2).map (DecoSel.moveSlot g)
        | none => []).length ≤ (listBitEncoding (nodeSlotsBits (R := R))).size sl := by
    intro ns hns
    obtain ⟨bs, f, d⟩ := ns
    rcases bs with _ | ⟨w1, w2⟩
    · simp
    · simp only [List.length_map]
      have h1 := length_le_listBitEncodingSize (slotBits (R := R)) w1
      have h2 := length_le_listBitEncodingSize (slotBits (R := R)) w2
      have hle : (listBitEncoding (slotBits (R := R))).size w1 + (listBitEncoding (slotBits (R := R))).size w2 ≤
          (nodeSlotsBits (R := R)).size (some (w1, w2), f, d) := by
        simp only [nodeSlotsBits, swPairBits, swBits, prodBitEncoding_size, optionBitEncoding_size_some]
        omega
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  by_cases hj : j < sl.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact key _ (elementSize_le_listBitEncodingSize _ (List.getElem_mem hj))
  · rw [List.getD_eq_default _ _ (by omega)]
    simp [emptySlots]

variable {LK : ℕ}

/-- **The entries of the pass weigh at most two more than the entries they read or a base linear in the
input.** -/
theorem ew_idEntryRaw (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1))
    (vals : List R.Perms) (sl : List (NodeSlots R)) (tabs : List (IdTab T)) (n : DecoNode) (W : ℕ)
    (htabs : TabsW T LB (idKeyCard R) W tabs) (g : R.Perms) (b : Bool) (h : R.Perms) (col : Fin M.blocks) :
    ew T LB (idEntryRaw T leafCol vals sl tabs n g b h col) ≤
      max W ((LK * (2 * slotK R + 4) + tensW T LB) *
        ((ictxBits (R := R)).size (vals, sl) + (decoNodeBits).size n + 1)) + 2 := by
  set A := LK * (2 * slotK R + 4) + tensW T LB
  have hc : (listBitEncoding (nodeSlotsBits (R := R))).size sl ≤ (ictxBits (R := R)).size (vals, sl) := by
    simp only [ictxBits, prodBitEncoding_size]; omega
  have hlook : ∀ i g b h col, ew T LB (lookCol T tabs i g b h col) ≤ W := fun i g b h col =>
    (ew_le_cw T LB _ col).trans (cw_lookCol_W T LB htabs i g b h)
  have hleaf : ∀ j : ℕ, ew T LB (leafCol h (denToks sl [(1, [], j, g, b)]) col) ≤
      A * ((ictxBits (R := R)).size (vals, sl) + (decoNodeBits).size n + 1) := by
    intro j
    have h1 := (ew_le_cw T LB _ col).trans (hleafW h (denToks sl [(1, [], j, g, b)]))
    have h2 := sw_size_le (R := R) (K := (listBitEncoding (nodeSlotsBits (R := R))).size sl)
      (denToks_ref_length_le sl j g b)
    have h3 : LK * ((swBits (R := R)).size (denToks sl [(1, [], j, g, b)]) + 1) ≤
        LK * ((2 * slotK R + 4) * ((listBitEncoding (nodeSlotsBits (R := R))).size sl + 1)) := by
      refine Nat.mul_le_mul_left _ ?_
      have e : (2 * slotK R + 4) * ((listBitEncoding (nodeSlotsBits (R := R))).size sl + 1) =
          2 * ((listBitEncoding (nodeSlotsBits (R := R))).size sl * (slotK R + 1)) +
            2 * (listBitEncoding (nodeSlotsBits (R := R))).size sl + 2 * slotK R + 4 := by ring
      omega
    have h4 : LK * ((2 * slotK R + 4) * ((listBitEncoding (nodeSlotsBits (R := R))).size sl + 1)) ≤
        A * ((ictxBits (R := R)).size (vals, sl) + (decoNodeBits).size n + 1) := by
      have e : LK * ((2 * slotK R + 4) * ((listBitEncoding (nodeSlotsBits (R := R))).size sl + 1)) =
          (LK * (2 * slotK R + 4)) * ((listBitEncoding (nodeSlotsBits (R := R))).size sl + 1) := by ring
      rw [e]
      exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have hT : tensW T LB ≤ A * ((ictxBits (R := R)).size (vals, sl) + (decoNodeBits).size n + 1) := by
    have : tensW T LB ≤ A := by omega
    exact this.trans (Nat.le_mul_of_pos_right _ (by omega))
  have htens : ∀ (x : Fin M.blocks → T.Entry) (y : T.Entry), cw T LB x ≤ W → ew T LB y ≤ W →
      ew T LB (T.tensE x y) ≤ max W (A * ((ictxBits (R := R)).size (vals, sl) + (decoNodeBits).size n + 1)) + 2 := by
    intro x y hx hy
    have := ew_tensE T LB x y
    omega
  unfold idEntryRaw
  cases n with
  | cat l r =>
      dsimp only
      split_ifs
      · exact htens _ _ (cw_lookCol_W T LB htabs _ _ _ _) (hlook _ _ _ _ _)
      · exact htens _ _ (cw_lookCol_W T LB htabs _ _ _ _) (hlook _ _ _ _ _)
      · have := hlook l g b h col; omega
      · have := hlook r g b h col; omega
      · have := hleaf tabs.length; omega
  | dual i =>
      dsimp only
      split_ifs
      · have := hlook i g (!b) h col; omega
      · have := hleaf tabs.length; omega
  | deco k i =>
      dsimp only
      split_ifs
      · have := hlook i (g * vals.getD k 1) b h col; omega
      · have := hleaf tabs.length; omega
  | empty => have := hleaf tabs.length; dsimp only; omega
  | letter p => have := hleaf tabs.length; dsimp only; omega

/-- **The pass of the identities as a program.** -/
def idPassProgram (LK : ℕ) : Program (ICtx R × List DecoNode) (List (IdTab T))
    (prodBitEncoding ictxBits (listBitEncoding decoNodeBits)) (listBitEncoding (tabBits T LB (idKeyCard R))) :=
  tablePassProgram T LB ictxBits decoNodeBits (idKeyCard R) (fun k col => idEntryProgram T LB leafP (idKeyEquiv.symm k) col)
    ([], []) (LK * (2 * slotK R + 4) + tensW T LB)

/-- Folding the identity pass computes the identities of the nodes. -/
theorem idPass_foldl (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafCol : ∀ h s, leafCol h s = fun col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col)
    {K : ℕ} (hK : 1 ≤ K) (vals : List R.Perms) (hvals : ∀ k, D.decoVal k = vals.getD k 1)
    (sl : List (NodeSlots R)) (hsl : ∀ j, sl.getD j emptySlots = wordSlots K D (P.word j)) :
    ∀ m, m ≤ P.length → (List.take m P).foldl (passModel T LB ictxBits decoNodeBits (idKeyCard R)
      (fun k col => idEntryProgram T LB leafP (idKeyEquiv.symm k) col) (vals, sl)) [] = idTabsUpTo T P D leaf m
  | 0, _ => rfl
  | m + 1, hm => by
      rw [List.take_add_one, List.foldl_append, idPass_foldl hleafP hleafCol hK vals hvals sl hsl m (by omega),
        List.getElem?_eq_getElem (by omega)]
      simp only [Option.toList_some, List.foldl_cons, List.foldl_nil, passModel, idTabsUpTo]
      congr 1
      refine congrArg (fun x => [x]) ?_
      have hlen := (idTabsUpTo_spec T P D leaf m).1
      have hnode : P[m]'(by omega) = P.node (idTabsUpTo T P D leaf m).length := by
        rw [hlen]
        simp [DecoProgram.node, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show m < P.length by omega)]
      funext k col
      rw [hnode, idEntryProgram_run T LB leafP hleafP, idEntryRaw_eq T P D leaf hleafCol hK vals hvals sl hsl]
      simp only [idTabOf, hlen]

/-- **The pass of the identities as a program gives the identities of the nodes** (Lemma 14.37). -/
theorem idPassP_run (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafCol : ∀ h s, leafCol h s = fun col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col)
    (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1))
    {K : ℕ} (hK : 1 ≤ K) (vals : List R.Perms) (hvals : ∀ k, D.decoVal k = vals.getD k 1)
    (sl : List (NodeSlots R)) (hsl : ∀ j, sl.getD j emptySlots = wordSlots K D (P.word j)) :
    (idPassProgram T LB leafP LK).run ((vals, sl), P) = idTabsUpTo T P D leaf P.length := by
  unfold idPassProgram
  rw [tablePassProgram_run]
  · have := idPass_foldl T LB leafP P D leaf hleafP hleafCol hK vals hvals sl hsl P.length le_rfl
    rwa [List.take_length] at this
  · intro c tabs e W htabs k col
    obtain ⟨vals', sl'⟩ := c
    rw [idEntryProgram_run T LB leafP hleafP]
    exact ew_idEntryRaw T LB hleafW vals' sl' tabs e W htabs _ _ _ col

end Program

end SymPlGH.Evaluation.Odd.Record.EvenProg

module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenMemoHandle

/-!
# The memo table of the even evaluator

Lemma 14.37.

The keyed handles of the decorated word program (`idRefD`, `readCupM`, `readCapM`, `trTM`, `trHM`) are the values of one
memo table. Its keys (`MemoKey`) are the node, the orientation, the accumulated member, the twist and the column (and
for a transport of a current also the current and the selected letter of the current). The step at a key (`memoStep`)
reads the table only at keys of smaller rank (`memoStep_congr`): the identities of the nodes come first, node by node,
then the other keys, node by node. So the table is the fold of the step over the keys in the order of their rank
(`memoFill_eq`). The keys whose node is in the program and whose current is in a finite set `G` closed under the
transports are listed in that order (`memoKeys`, of length `n · (10 p² B + 4 |G| p² s B)` for `n` nodes, `p` members of
the slot permutations, `B` blocks and `s` selected letters, `length_memoKeys`), and the fold over them gives the keyed
handles (`memoTable_eq`).

The word handle reading the table (`memoHOT`: every keyed handle read at its key, a read cup or cap of a list of
segments as the split steps of the keys of its segments, a transport with two bounded ends with the identities and the
read caps of its segments read at their keys (`trUL`, `capsCL`), a strip as the read cup beside the identity and the
passage of its rail) is the memoised word handle `memoHO` (`memoHOT_table`), so `memoEntry_eq` holds with the table.
The transports of the last letter of a port and of a current are keyed both for the transport coupons and for the rail
coupons of the strips (`rail`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced ForcedR OExpr Letter Word readsOn readsSlots
  wordCup wordCap readCup readCap dualLetter portWordAt cupRep capRep DecoProgram DecoNode eraseDecorated trW
  transportFold)

set_option hygiene false in
/-- Discharge the conditions that the children of a node precede it and that the currents stay in the set of
currents. -/
macro "memo_disch" : tactic =>
  `(tactic| repeat'
    (first
      | assumption
      | apply hGW
      | apply hlast))

/-! ## The fold of a step over keys in the order of their rank -/

section Fill

variable {α β : Type}

end Fill

/-! ## The keys and the step -/

/-- **The keys of the memo table** (for Lemma 12.4): the identity of a node, the read cup and read cap of a port, the
transport of the last letter of a port (by the transport coupons, or by the rail coupons of the strips when `rail`), at
an accumulated member, a twist and a column; the transport of a current through
a port also at the current and the selected letter of the current. -/
inductive MemoKey {L : ExactFieldPresentation} (R : RecordDatum L) (B : ℕ) : Type where
  | idRef (j : ℕ) (g : R.Perms) (b : Bool) (h : R.Perms) (col : Fin B)
  | cup (j : ℕ) (b : Bool) (g h : R.Perms) (col : Fin B)
  | cap (j : ℕ) (b : Bool) (g h : R.Perms) (col : Fin B)
  | trT (rail : Bool) (i : ℕ) (b : Bool) (g h : R.Perms) (col : Fin B)
  | trH (rail : Bool) (i : ℕ) (b : Bool) (N : ℕ) (g : R.Perms)
      (cs : Σ a : Fin R.letters, Fin (R.readerCount a)) (h : R.Perms)
      (col : Fin B)

namespace MemoKey

variable {L : ExactFieldPresentation} {R : RecordDatum L} {B : ℕ}

/-- The node of a key. -/
def node : MemoKey R B → ℕ
  | idRef j _ _ _ _ => j
  | cup j _ _ _ _ => j
  | cap j _ _ _ _ => j
  | trT _ i _ _ _ _ => i
  | trH _ i _ _ _ _ _ _ => i

/-- **The rank of a key** in a program of `n` nodes: the identities first, node by node, then the other keys, node by
node. -/
def rank (n : ℕ) : MemoKey R B → ℕ
  | idRef j _ _ _ _ => j
  | cup j _ _ _ _ => n + j
  | cap j _ _ _ _ => n + j
  | trT _ i _ _ _ _ => n + i
  | trH _ i _ _ _ _ _ _ => n + i

/-- **A key of the table**: its node is in the program and its current, if any, is in `G`. -/
def Good (n : ℕ) (G : Finset ℕ) : MemoKey R B → Prop
  | trH _ i _ N _ _ _ _ => i < n ∧ N ∈ G
  | k => k.node < n

end MemoKey

section Step

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (X : CompressedExpansion R.signature) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x])
  (P : DecoProgram) (D : DecoReading R)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] [])
  (hF : ∀ a, Forced R laws (letterCap a)) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)
  (rr : Fin R.letters) (kc : Letter → Fin R.signature.coupons)
  (tinS : ∀ x M, R.signature.input ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) = [X.letterOf x, rr])
  (toutS : ∀ x M, R.signature.output
      ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) = [rr, X.letterOf x])

/-- **The identity along a term, reading the identities of the nodes of a program of `n` nodes in the table** (a node
off the program is empty, its identity is read directly). -/
def idSelL (n : ℕ) (look : MemoKey R M.blocks → T.Entry) : DecoSel R R.Perms → R.Perms → Fin M.blocks → T.Entry
  | .lit s, h, col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col
  | .ref j g b, h, col => if j < n then look (.idRef j g b h col) else idRefD P D T leaf j g b h col
  | .cat x y, h, col => T.tensE (fun c₁ => idSelL n look x (1 * h) c₁) (idSelL n look y h col)
  | .dupRef t j g b, h, col => leaf (Expr.id (SelWord.letters (DecoSel.den P D (.dupRef t j g b)))) (1 : R.Perms) h
      (DecoSel.den P D (.dupRef t j g b)) col

/-- The identity handle reading the table. -/
def idSelF (n : ℕ) (look : MemoKey R M.blocks → T.Entry) : R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry :=
  fun h σ col => idSelL P D T leaf n look σ h col

variable (laws) in
/-- **The value of a key**: the keyed handle it names. -/
def evalKey : MemoKey R M.blocks → T.Entry
  | .idRef j g b h col => idRefD P D T leaf j g b h col
  | .cup j b g h col => readCupM X.letterOf letterCup P D T couponOut carries leaf letterH
      (fun h' σ' c' => idSelD P D T leaf σ' h' c') j b g h col
  | .cap j b g h col => readCapM X.letterOf letterCap hF P D T couponOut carries leaf
      (fun h' σ' c' => idSelD P D T leaf σ' h' c') j b g h col
  | .trT false i b g h col => trTM laws X.letterOf cl tr tp tin tout P D T couponOut carries leaf
      (fun h' σ' c' => idSelD P D T leaf σ' h' c') i b g h col
  | .trT true i b g h col => trTM laws X.letterOf (fun _ => rr) (fun _ M => M) (fun z _ => kc z) tinS toutS P D T
      couponOut carries leaf (fun h' σ' c' => idSelD P D T leaf σ' h' c') i b g h col
  | .trH false i b N g cs h col => trHM laws X.letterOf cl tr tp tin tout P D T couponOut carries leaf
      (fun h' σ' c' => idSelD P D T leaf σ' h' c') i b N g cs h col
  | .trH true i b N g cs h col => trHM laws X.letterOf (fun _ => rr) (fun _ M => M) (fun z _ => kc z) tinS toutS P D T
      couponOut carries leaf (fun h' σ' c' => idSelD P D T leaf σ' h' c') i b N g cs h col

variable (laws) in
/-- The step at the transport of the last letter of a port, by the coupons given, reading the table at the keys of the
coupons named by `rail`. -/
def trTStepL (n : ℕ) (rail : Bool) (look : MemoKey R M.blocks → T.Entry) (i : ℕ) (b : Bool) (g h : R.Perms)
    (col : Fin M.blocks) : T.Entry :=
  match P.node i with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            if P.len l = 0 then look (.trT rail r true g h col)
            else
              match lastSel P D l g false with
              | some cs =>
                  trStep cl (decoAlg P D) T (P.len r) (pw (eraseDecorated P) l true).dropLast.length
                    (trW tr (pw (eraseDecorated P) l true).dropLast (lastCur (pw (eraseDecorated P) l true)))
                    (idSelF P D T leaf n look) (idSelF P D T leaf n look)
                    (fun h' _ c' => look (.trH rail r true
                      (trW tr (pw (eraseDecorated P) l true).dropLast (lastCur (pw (eraseDecorated P) l true)))
                      (h * g) (nextCur (cl (trW tr (pw (eraseDecorated P) l true).dropLast
                        (lastCur (pw (eraseDecorated P) l true)))) h cs) h' c'))
                    (fun h' _ c' => look (.trT rail l true g h' c')) h (.ref i g false) col
              | none => none
          else
            if P.len r = 0 then look (.trT rail l false g h col)
            else
              match lastSel P D r g true with
              | some cs =>
                  trStep cl (decoAlg P D) T (P.len l) (pw (eraseDecorated P) r false).dropLast.length
                    (trW tr (pw (eraseDecorated P) r false).dropLast (lastCur (pw (eraseDecorated P) r false)))
                    (idSelF P D T leaf n look) (idSelF P D T leaf n look)
                    (fun h' _ c' => look (.trH rail l false
                      (trW tr (pw (eraseDecorated P) r false).dropLast (lastCur (pw (eraseDecorated P) r false)))
                      (h * g) (nextCur (cl (trW tr (pw (eraseDecorated P) r false).dropLast
                        (lastCur (pw (eraseDecorated P) r false)))) h cs) h' c'))
                    (fun h' _ c' => look (.trT rail r false g h' c')) h (.ref i g true) col
              | none => none
        else look (.trT rail l b g h col)
      else if _hr : r < i then look (.trT rail r b g h col)
      else trFallback laws X.letterOf cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
        (pw (eraseDecorated P) i b).dropLast (lastCur (pw (eraseDecorated P) i b)) h (.ref i g (!b)) col
  | .dual j =>
      if _hj : j < i then look (.trT rail j (!b) g h col)
      else trFallback laws X.letterOf cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
        (pw (eraseDecorated P) i b).dropLast (lastCur (pw (eraseDecorated P) i b)) h (.ref i g (!b)) col
  | .deco k j =>
      if _hj : j < i then look (.trT rail j b (g * D.decoVal k) h col)
      else trFallback laws X.letterOf cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
        (pw (eraseDecorated P) i b).dropLast (lastCur (pw (eraseDecorated P) i b)) h (.ref i g (!b)) col
  | _ => trFallback laws X.letterOf cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
      (pw (eraseDecorated P) i b).dropLast (lastCur (pw (eraseDecorated P) i b)) h (.ref i g (!b)) col

variable (laws) in
/-- The step at the transport of a current through a port, by the coupons given, reading the table at the keys of the
coupons named by `rail`. -/
def trHStepL (n : ℕ) (rail : Bool) (look : MemoKey R M.blocks → T.Entry) (i : ℕ) (b : Bool) (N : ℕ) (g : R.Perms)
    (cs : Σ a : Fin R.letters, Fin (R.readerCount a)) (h : R.Perms) (col : Fin M.blocks) : T.Entry :=
  match P.node i with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            trStep cl (decoAlg P D) T (P.len r) (P.len l) (trW tr (pw (eraseDecorated P) l true) N)
              (idSelF P D T leaf n look) (idSelF P D T leaf n look)
              (fun h' _ c' => look (.trH rail r true (trW tr (pw (eraseDecorated P) l true) N) (h * g)
                (nextCur (cl (trW tr (pw (eraseDecorated P) l true) N)) h cs) h' c'))
              (fun h' _ c' => look (.trH rail l true N g cs h' c')) h (trIn i true g cs) col
          else
            trStep cl (decoAlg P D) T (P.len l) (P.len r) (trW tr (pw (eraseDecorated P) r false) N)
              (idSelF P D T leaf n look) (idSelF P D T leaf n look)
              (fun h' _ c' => look (.trH rail l false (trW tr (pw (eraseDecorated P) r false) N) (h * g)
                (nextCur (cl (trW tr (pw (eraseDecorated P) r false) N)) h cs) h' c'))
              (fun h' _ c' => look (.trH rail r false N g cs h' c')) h (trIn i false g cs) col
        else look (.trH rail l b N g cs h col)
      else if _hr : r < i then look (.trH rail r b N g cs h col)
      else trFallback laws X.letterOf cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
        (pw (eraseDecorated P) i b) N h (trIn i b g cs) col
  | .dual j =>
      if _hj : j < i then look (.trH rail j (!b) N g cs h col)
      else trFallback laws X.letterOf cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
        (pw (eraseDecorated P) i b) N h (trIn i b g cs) col
  | .deco k j =>
      if _hj : j < i then look (.trH rail j b N (g * D.decoVal k) cs h col)
      else trFallback laws X.letterOf cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
        (pw (eraseDecorated P) i b) N h (trIn i b g cs) col
  | _ => trFallback laws X.letterOf cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
      (pw (eraseDecorated P) i b) N h (trIn i b g cs) col

variable (laws) in
/-- **The step at a key**: the definition of its keyed handle, reading the keys of the children and the identities of
the nodes in the table. -/
def memoStep (n : ℕ) (k : MemoKey R M.blocks) (look : MemoKey R M.blocks → T.Entry) : T.Entry :=
  match k with
  | .idRef j g b h col =>
      match P.node j with
      | .cat l r =>
          if _hl : l < j then
            if _hr : r < j then
              if b then T.tensE (fun c₁ => look (.idRef l g true (1 * h) c₁)) (look (.idRef r g true h col))
              else T.tensE (fun c₁ => look (.idRef r g false (1 * h) c₁)) (look (.idRef l g false h col))
            else look (.idRef l g b h col)
          else if _hr : r < j then look (.idRef r g b h col)
          else leaf (Expr.id (SelWord.letters (DecoSel.den P D (.ref j g b)))) (1 : R.Perms) h
            (DecoSel.den P D (.ref j g b)) col
      | .dual i =>
          if _hi : i < j then look (.idRef i g (!b) h col)
          else leaf (Expr.id (SelWord.letters (DecoSel.den P D (.ref j g b)))) (1 : R.Perms) h
            (DecoSel.den P D (.ref j g b)) col
      | .deco k i =>
          if _hi : i < j then look (.idRef i (g * D.decoVal k) b h col)
          else leaf (Expr.id (SelWord.letters (DecoSel.den P D (.ref j g b)))) (1 : R.Perms) h
            (DecoSel.den P D (.ref j g b)) col
      | _ => leaf (Expr.id (SelWord.letters (DecoSel.den P D (.ref j g b)))) (1 : R.Perms) h
          (DecoSel.den P D (.ref j g b)) col
  | .cup j b g h col =>
      match P.node j with
      | .cat l r =>
          if _hl : l < j then
            if _hr : r < j then
              if b then
                readCupStep (decoAlg P D) T (P.len r) (P.len l) (fun h' _ c' => look (.cup r true g h' c'))
                  (fun h' _ c' => look (.cup l true g h' c')) (idSelF P D T leaf n look) (idSelF P D T leaf n look) h
                  (cupSel (j, true) g) col
              else
                readCupStep (decoAlg P D) T (P.len l) (P.len r) (fun h' _ c' => look (.cup l false g h' c'))
                  (fun h' _ c' => look (.cup r false g h' c')) (idSelF P D T leaf n look) (idSelF P D T leaf n look) h
                  (cupSel (j, false) g) col
            else look (.cup l b g h col)
          else if _hr : r < j then look (.cup r b g h col)
          else readCupL X.letterOf letterCup (decoAlg P D) T couponOut carries leaf letterH
              (pw (eraseDecorated P) j b) h
            (cupSel (j, b) g) col
      | .dual i =>
          if _hi : i < j then look (.cup i (!b) g h col)
          else readCupL X.letterOf letterCup (decoAlg P D) T couponOut carries leaf letterH
              (pw (eraseDecorated P) j b) h
            (cupSel (j, b) g) col
      | .deco k i =>
          if _hi : i < j then look (.cup i b (g * D.decoVal k) h col)
          else readCupL X.letterOf letterCup (decoAlg P D) T couponOut carries leaf letterH
              (pw (eraseDecorated P) j b) h
            (cupSel (j, b) g) col
      | _ => readCupL X.letterOf letterCup (decoAlg P D) T couponOut carries leaf letterH (pw (eraseDecorated P) j b) h
          (cupSel (j, b) g) col
  | .cap j b g h col =>
      match P.node j with
      | .cat l r =>
          if _hl : l < j then
            if _hr : r < j then
              if b then
                readCapStep (decoAlg P D) T (P.len r) (P.len l) (fun h' _ _ c' => look (.cap r true g h' c'))
                  (fun h' _ _ c' => look (.cap l true g h' c')) (idSelF P D T leaf n look) (idSelF P D T leaf n look) h
                  (capSel (j, true) (h⁻¹ * g)) (capSel (j, true) g) col
              else
                readCapStep (decoAlg P D) T (P.len l) (P.len r) (fun h' _ _ c' => look (.cap l false g h' c'))
                  (fun h' _ _ c' => look (.cap r false g h' c')) (idSelF P D T leaf n look) (idSelF P D T leaf n look) h
                  (capSel (j, false) (h⁻¹ * g)) (capSel (j, false) g) col
            else look (.cap l b g h col)
          else if _hr : r < j then look (.cap r b g h col)
          else capFallback X.letterOf letterCap hF (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) j b) h
            (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col
      | .dual i =>
          if _hi : i < j then look (.cap i (!b) g h col)
          else capFallback X.letterOf letterCap hF (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) j b) h
            (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col
      | .deco k i =>
          if _hi : i < j then look (.cap i b (g * D.decoVal k) h col)
          else capFallback X.letterOf letterCap hF (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) j b) h
            (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col
      | _ => capFallback X.letterOf letterCap hF (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) j b) h
          (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col
  | .trT rail i b g h col =>
      match rail with
      | false => trTStepL laws X cl tr tp tin tout P D T couponOut carries leaf n false look i b g h col
      | true => trTStepL laws X (fun _ => rr) (fun _ M => M) (fun z _ => kc z) tinS toutS P D T couponOut carries leaf
          n true look i b g h col
  | .trH rail i b N g cs h col =>
      match rail with
      | false => trHStepL laws X cl tr tp tin tout P D T couponOut carries leaf n false look i b N g cs h col
      | true => trHStepL laws X (fun _ => rr) (fun _ M => M) (fun z _ => kc z) tinS toutS P D T couponOut carries leaf
          n true look i b N g cs h col

/-- The identity handle reading the values of the keys is the identity of the decorated program. -/
theorem idSelF_evalKey (n : ℕ) :
    idSelF P D T leaf n (evalKey laws X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf
        letterH rr kc tinS toutS) =
      fun h' σ' c' => idSelD P D T leaf σ' h' c' := by
  funext h σ col
  unfold idSelF
  induction σ generalizing h col with
  | lit s => rfl
  | ref j g b =>
      simp only [idSelL]
      split_ifs <;> rfl
  | cat x y ihx ihy =>
      simp only [idSelL, idSelD]
      simp only [ihx, ihy]
  | dupRef t j g b => rfl

/-- The identity of a selection at an evaluated key. -/
theorem idSelL_evalKey (n : ℕ) (σ : DecoSel R R.Perms) (h : R.Perms) (c : Fin M.blocks) :
    idSelL P D T leaf n (evalKey laws X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf
        letterH rr kc tinS toutS) σ h c =
      idSelD P D T leaf σ h c :=
  congrFun (congrFun (congrFun (idSelF_evalKey X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf
    letterH rr kc tinS toutS n) h) σ) c

/-- **The step at a key, reading the values of the keys, is the value of the key.** -/
theorem memoStep_evalKey (n : ℕ) (k : MemoKey R M.blocks) :
    memoStep laws X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS toutS n k
        (evalKey laws X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf
            letterH rr kc tinS toutS) =
      evalKey laws X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf
          letterH rr kc tinS toutS k := by
  cases k with
  | idRef j g b h col =>
      unfold memoStep
      rw [show evalKey laws X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS
          toutS (.idRef j g b h col) = idRefD P D T leaf j g b h col from rfl, idRefD]
      rfl
  | cup j b g h col =>
      unfold memoStep
      rw [idSelF_evalKey]
      rw [show evalKey laws X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS
          toutS (.cup j b g h col) = readCupM X.letterOf letterCup P D T couponOut carries leaf letterH
            (fun h' σ' c' => idSelD P D T leaf σ' h' c') j b g h col from rfl, readCupM]
      rfl
  | cap j b g h col =>
      unfold memoStep
      rw [idSelF_evalKey]
      rw [show evalKey laws X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS
          toutS (.cap j b g h col) = readCapM X.letterOf letterCap hF P D T couponOut carries leaf
            (fun h' σ' c' => idSelD P D T leaf σ' h' c') j b g h col from rfl, readCapM]
      rfl
  | trT rail i b g h col =>
      cases rail
      · unfold memoStep trTStepL
        rw [idSelF_evalKey]
        rw [show evalKey laws X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS
            toutS (.trT false i b g h col) =
          trTM laws X.letterOf cl tr tp tin tout P D T couponOut carries leaf
              (fun h' σ' c' => idSelD P D T leaf σ' h' c') i b g h col from rfl, trTM]
        rfl
      · unfold memoStep trTStepL
        rw [idSelF_evalKey]
        rw [show evalKey laws X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS
            toutS (.trT true i b g h col) =
          trTM laws X.letterOf (fun _ => rr) (fun _ M => M) (fun z _ => kc z) tinS toutS P D T couponOut carries leaf
              (fun h' σ' c' => idSelD P D T leaf σ' h' c') i b g h col from rfl, trTM]
        rfl
  | trH rail i b N g cs h col =>
      cases rail
      · unfold memoStep trHStepL
        rw [idSelF_evalKey]
        rw [show evalKey laws X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS
            toutS (.trH false i b N g cs h col) =
          trHM laws X.letterOf cl tr tp tin tout P D T couponOut carries leaf
              (fun h' σ' c' => idSelD P D T leaf σ' h' c') i b N g cs h col from rfl, trHM]
        rfl
      · unfold memoStep trHStepL
        rw [idSelF_evalKey]
        rw [show evalKey laws X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS
            toutS (.trH true i b N g cs h col) =
          trHM laws X.letterOf (fun _ => rr) (fun _ M => M) (fun z _ => kc z) tinS toutS P D T couponOut carries leaf
              (fun h' σ' c' => idSelD P D T leaf σ' h' c') i b N g cs h col from rfl, trHM]
        rfl

/-- The currents of a finite set closed under the transports stay in it along a word. -/
theorem trW_mem {G : Finset ℕ} (hG : ∀ x N, N ∈ G → tr x N ∈ G) : ∀ (w : Word) (N : ℕ), N ∈ G → trW tr w N ∈ G
  | [], _, hN => hN
  | x :: w, N, hN => hG x _ (trW_mem hG w N hN)

/-- The identity handle reads the table only at the identities of the nodes of the program. -/
theorem idSelF_congr {n : ℕ} {f f' : MemoKey R M.blocks → T.Entry}
    (hag : ∀ x g b h c, x < n → f (.idRef x g b h c) = f' (.idRef x g b h c)) :
    idSelF P D T leaf n f = idSelF P D T leaf n f' := by
  funext h σ col
  unfold idSelF
  induction σ generalizing h col with
  | lit s => rfl
  | ref j g b =>
      simp only [idSelL]
      split_ifs with hj
      · exact hag j g b h col hj
      · rfl
  | cat x y ihx ihy =>
      simp only [idSelL]
      simp only [ihx, ihy]
  | dupRef t j g b => rfl

set_option linter.unusedSimpArgs false in
/-- The step at the transport of the last letter reads the table only at the children, the identities of the nodes, and
currents in `G`. -/
theorem trTStepL_congr (n : ℕ) (G : Finset ℕ) (hG : ∀ x N, N ∈ G → tr x N ∈ G) (rail : Bool) (i : ℕ) (b : Bool)
    (g h : R.Perms) (col : Fin M.blocks) {f f' : MemoKey R M.blocks → T.Entry}
    (hlast : ∀ x, x < i → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ G)
    (hrecT : ∀ x, x < i → ∀ b' g' h' c', f (.trT rail x b' g' h' c') = f' (.trT rail x b' g' h' c'))
    (hrecH : ∀ x, x < i → ∀ b' N', N' ∈ G → ∀ g' cs' h' c',
      f (.trH rail x b' N' g' cs' h' c') = f' (.trH rail x b' N' g' cs' h' c'))
    (hid : ∀ x g' b' h' c', x < n → f (.idRef x g' b' h' c') = f' (.idRef x g' b' h' c')) :
    trTStepL laws X cl tr tp tin tout P D T couponOut carries leaf n rail f i b g h col =
      trTStepL laws X cl tr tp tin tout P D T couponOut carries leaf n rail f' i b g h col := by
  have hGW : ∀ w N, N ∈ G → trW tr w N ∈ G := fun w N hN => trW_mem tr hG w N hN
  unfold trTStepL
  rw [idSelF_congr P D T leaf hid]
  split <;> (try split_ifs) <;> (try split) <;>
    first
    | rfl
    | simp (disch := memo_disch) only [hrecT, hrecH]

set_option linter.unusedSimpArgs false in
/-- The step at the transport of a current reads the table only at the children, the identities of the nodes, and
currents in `G`. -/
theorem trHStepL_congr (n : ℕ) (G : Finset ℕ) (hG : ∀ x N, N ∈ G → tr x N ∈ G) (rail : Bool) (i : ℕ) (b : Bool)
    (N : ℕ) (g : R.Perms) (cs : Σ a : Fin R.letters, Fin (R.readerCount a)) (h : R.Perms) (col : Fin M.blocks)
    {f f' : MemoKey R M.blocks → T.Entry} (hN : N ∈ G)
    (hrecH : ∀ x, x < i → ∀ b' N', N' ∈ G → ∀ g' cs' h' c',
      f (.trH rail x b' N' g' cs' h' c') = f' (.trH rail x b' N' g' cs' h' c'))
    (hid : ∀ x g' b' h' c', x < n → f (.idRef x g' b' h' c') = f' (.idRef x g' b' h' c')) :
    trHStepL laws X cl tr tp tin tout P D T couponOut carries leaf n rail f i b N g cs h col =
      trHStepL laws X cl tr tp tin tout P D T couponOut carries leaf n rail f' i b N g cs h col := by
  have hGW : ∀ w N, N ∈ G → trW tr w N ∈ G := fun w N hN => trW_mem tr hG w N hN
  unfold trHStepL
  rw [idSelF_congr P D T leaf hid]
  split <;> (try split_ifs) <;>
    first
    | rfl
    | simp (disch := memo_disch) only [hrecH]

end Step

/-! ## The keys of the table in the order of their rank -/

namespace MemoKey

variable {L : ExactFieldPresentation} {R : RecordDatum L} (B : ℕ)

/-- The members of the slot permutations, listed. -/
def permsList : List R.Perms := (Finset.univ : Finset R.Perms).toList

/-- The selected letters, listed. -/
def slotsList : List (Σ a : Fin R.letters, Fin (R.readerCount a)) :=
  (Finset.univ : Finset (Σ a : Fin R.letters, Fin (R.readerCount a))).toList

/-- The other keys at a node, with currents in `G`. -/
def restKeys (G : Finset ℕ) (j : ℕ) : List (MemoKey R B) :=
  ([false, true].flatMap fun b => (permsList (R := R)).flatMap fun g => (permsList (R := R)).flatMap fun h =>
    (List.finRange B).flatMap fun c => [cup j b g h c, cap j b g h c, trT false j b g h c, trT true j b g h c]) ++
  ([false, true].flatMap fun rail => [false, true].flatMap fun b => G.toList.flatMap fun N =>
    (permsList (R := R)).flatMap fun g => (slotsList (R := R)).flatMap fun cs => (permsList (R := R)).flatMap fun h =>
      (List.finRange B).map fun c => trH rail j b N g cs h c)

variable {B}

end MemoKey

section Table

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (X : CompressedExpansion R.signature) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x])
  (P : DecoProgram) (D : DecoReading R)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] [])
  (hF : ∀ a, Forced R laws (letterCap a)) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)
  (rr : Fin R.letters) (kc : Letter → Fin R.signature.coupons)
  (tinS : ∀ x M, R.signature.input ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) = [X.letterOf x, rr])
  (toutS : ∀ x M, R.signature.output
      ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) = [rr, X.letterOf x])

end Table

/-! ## The word handle reading the table -/

section Pass

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d)
  (X : CompressedExpansion R.signature) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x])
  (P : DecoProgram) (D : DecoReading R)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] [])
  (hF : ∀ a, Forced R laws (letterCap a)) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry) (trLabel : ℕ)
  (rr : Fin R.letters) (kc : Letter → Fin R.signature.coupons)
  (tinS : ∀ x M, R.signature.input ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) = [X.letterOf x, rr])
  (toutS : ∀ x M, R.signature.output
      ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) = [rr, X.letterOf x])
  (isStrip : ℕ → Bool) (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt T)
  (gateE : Letter → ℕ → R.Perms → Pt.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → Pt.Entry)

/-- **The strip reading the table**: the read cup at its key, then the identity of the reference beside the transport of
the last letter at its key. -/
def stripL (n : ℕ) (look : MemoKey R M.blocks → T.Entry) (j : ℕ) (b : Bool) (g h : R.Perms)
    (col : Fin M.blocks) : T.Entry :=
  T.compE (look (.cup j b g h col))
    (fun c' => T.tensE (fun c₁ => idSelL P D T leaf n look (.ref j g (!b)) (1 * 1) c₁) (look (.trT true j (!b) g 1 c')))

/-- **The read cup of a list of segments reading the table** (Lemma 14.37): the read cup of every segment at its key. -/
def cupsL (n : ℕ) (look : MemoKey R M.blocks → T.Entry) :
    List (ℕ × Bool × R.Perms) → R.Perms → Fin M.blocks → T.Entry
  | [], h, col => readCupL X.letterOf letterCup (decoAlg P D) T couponOut carries leaf letterH [] h (cupSegs []) col
  | [k], h, col => look (.cup k.1 k.2.1 k.2.2 h col)
  | k :: k' :: ks, h, col =>
      readCupStep (decoAlg P D) T (P.len k.1) (segWord P (k' :: ks)).length
        (fun h' _ c' => look (.cup k.1 k.2.1 k.2.2 h' c')) (fun h' _ c' => cupsL n look (k' :: ks) h' c')
        (idSelF P D T leaf n look) (idSelF P D T leaf n look) h (cupSegs (k :: k' :: ks)) col

/-- **The read cap of a list of segments reading the table** (Lemma 14.37): the read cap of every segment at its key. -/
def capsL (n : ℕ) (look : MemoKey R M.blocks → T.Entry) :
    List (ℕ × Bool × R.Perms) → R.Perms → Fin M.blocks → T.Entry
  | [], h, col => capFallback X.letterOf letterCap hF (decoAlg P D) T couponOut carries leaf [] h
      (DecoSel.move h⁻¹ (capSegs [])) (capSegs []) col
  | [k], h, col => look (.cap k.1 k.2.1 k.2.2 h col)
  | k :: k' :: ks, h, col =>
      readCapStep (decoAlg P D) T (P.len k.1) (segWord P (k' :: ks)).length
        (fun h' _ _ c' => look (.cap k.1 k.2.1 k.2.2 h' c')) (fun h' _ _ c' => capsL n look (k' :: ks) h' c')
        (idSelF P D T leaf n look) (idSelF P D T leaf n look) h (DecoSel.move h⁻¹ (capSegs (k :: k' :: ks)))
        (capSegs (k :: k' :: ks)) col

open Classical in
/-- **The read cap of a list of segments reading the table at its slots and inputs**, and through its expansion
elsewhere (`readCapsC` reading the table). -/
def capsCL (n : ℕ) (look : MemoKey R M.blocks → T.Entry) (ks : List (ℕ × Bool × R.Perms)) (h : R.Perms)
    (σ τ : (decoAlg P D).Sel) (col : Fin M.blocks) : T.Entry :=
  if (decoAlg P D).den τ = (decoAlg P D).den (capSegs ks) ∧
      (decoAlg P D).den σ = (decoAlg P D).den (DecoSel.move h⁻¹ (capSegs ks)) then
    capsL X P D letterCap hF T couponOut carries leaf n look ks h col
  else capFallback X.letterOf letterCap hF (decoAlg P D) T couponOut carries leaf (segWord P ks) h σ τ col

/-- **The transport with two bounded ends reading the table** (Lemma 14.37): `trUD` with the identities and
the read caps of the segments read at their keys. -/
def trUL (n : ℕ) (look : MemoKey R M.blocks → T.Entry) (i : ℕ) (b : Bool) (g h : R.Perms)
    (m : Σ a : Fin R.letters, Fin (R.readerCount a)) (col : Fin M.blocks) : T.Entry :=
  unbendE (decoAlg P D) T (pw (eraseDecorated P) i b).dropLast.length (idSelF P D T leaf n look)
    (fun h' σ' c' => bentED tr Pt T Rd P D gateE idE (lastCur (pw (eraseDecorated P) i b))
      (trSegs P D i b (h * g)).reverse (idSelF P D T leaf n look) m h' σ' c')
    (fun h' σ' τ' c' => capsCL X P D letterCap hF T couponOut carries leaf n look
      (trCapKeys (trSegs P D i b (h * g))) h' σ' τ' c')
    (idSelF P D T leaf n look)
    ((decoAlg P D).cat (trYD P D i b g h) ((decoAlg P D).cat (trMirD P D i b g h) (trOutD P D i b g h m)))
    ((decoAlg P D).cat (trYD P D i b g h) (trMirD P D i b g h))
    h (show (decoAlg P D).Sel from DecoSel.ref i g (!b)) col

/-- Reading the values of the keys, the read cup of a list of segments reading the table is the keyed read cup. -/
theorem cupsL_evalKey (n : ℕ) : ∀ (ks : List (ℕ × Bool × R.Perms)) (h : R.Perms) (col : Fin M.blocks),
    cupsL X P D letterCup T couponOut carries leaf letterH n
        (evalKey laws X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS toutS)
        ks h col =
      readCupsM X.letterOf letterCup P D T couponOut carries leaf letterH (fun h' σ' c' => idSelD P D T leaf σ' h' c')
        ks h col
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | k :: k' :: ks, h, col => by
      simp only [cupsL, readCupsM, idSelF_evalKey X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries
        leaf letterH rr kc tinS toutS n, cupsL_evalKey n (k' :: ks)]
      rfl

/-- Reading the values of the keys, the read cap of a list of segments reading the table is the keyed read cap. -/
theorem capsL_evalKey (n : ℕ) : ∀ (ks : List (ℕ × Bool × R.Perms)) (h : R.Perms) (col : Fin M.blocks),
    capsL X P D letterCap hF T couponOut carries leaf n
        (evalKey laws X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS toutS)
        ks h col =
      readCapsM X.letterOf letterCap hF P D T couponOut carries leaf (fun h' σ' c' => idSelD P D T leaf σ' h' c')
        ks h col
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | k :: k' :: ks, h, col => by
      simp only [capsL, readCapsM, idSelF_evalKey X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries
        leaf letterH rr kc tinS toutS n, capsL_evalKey n (k' :: ks)]
      rfl

end Pass

end SymPlGH.Evaluation.Odd.Record

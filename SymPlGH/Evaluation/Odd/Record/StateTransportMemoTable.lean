module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenMemoCost
public import SymPlGH.Evaluation.Odd.Record.StateTransportMemo

/-!
# The memo table with the transports read relative to the current

Lemma 14.34 (a handle is computed with memoisation by node,
orientation, finite gate data and the accumulated member of `G`, Lemma 14.23), Lemmas 14.37 and 13.25.

The memo table of `EvenMemoCost` with the transports read relative to the current (the state, `trHMS`, `trTMS`): the
keys are the same (`MemoKey`, the current of a transport of a current being the state), and the transports by the
transport coupons and by the rail coupons of the strips are two state transports (`lo cl tr tp` and `lr clr trr tpr`).
The step at a key (`memoStepS`) is the value of the key at the values of the keys (`memoStepS_evalKey`) and reads the
table only at keys of smaller rank (`memoStepS_congr`); so the fold of the step over the keys in the order of their rank
holds the keyed handles (`memoTableS_eq`, `tableLookS_eq`). At letter maps ignoring the current, with the rail transport
of `EvenMemoCost` (one rail letter, the state fixed), the step and the values of the keys are `memoStep` and `evalKey`
(`memoStepS_const`, `evalKeyS_const`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced OExpr Letter Word dualLetter DecoProgram
  DecoNode eraseDecorated trW)

/-! ## The steps at the transports by the transport coupons -/

section Step

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (X : CompressedExpansion R.signature) (lo : ℕ → Letter → Fin R.letters) (cl : ℕ → Fin R.letters)
  (tr : Letter → ℕ → ℕ) (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x])
  (P : DecoProgram) (D : DecoReading R)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] [])
  (hF : ∀ a, Forced R laws (letterCap a)) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)
  (lr : ℕ → Letter → Fin R.letters) (clr : ℕ → Fin R.letters) (trr : Letter → ℕ → ℕ)
  (tpr : Letter → ℕ → Fin R.signature.coupons)
  (tinr : ∀ x M, R.signature.input (tpr x M) = [lr M x, clr M])
  (toutr : ∀ x M, R.signature.output (tpr x M) = [clr (trr x M), lr M x])

variable (laws) in
/-- **The value of a key** with the transports by the transport coupons read relative to the state: the keyed handle it
names. -/
def evalKeyS : MemoKey R M.blocks → T.Entry
  | .idRef j g b h col => idRefD P D T leaf j g b h col
  | .cup j b g h col => readCupM X.letterOf letterCup P D T couponOut carries leaf letterH
      (fun h' σ' c' => idSelD P D T leaf σ' h' c') j b g h col
  | .cap j b g h col => readCapM X.letterOf letterCap hF P D T couponOut carries leaf
      (fun h' σ' c' => idSelD P D T leaf σ' h' c') j b g h col
  | .trT false i b g h col => trTMS laws lo cl tr tp tin tout P D T couponOut carries leaf
      (fun h' σ' c' => idSelD P D T leaf σ' h' c') i b g h col
  | .trT true i b g h col => trTMS laws lr clr trr tpr tinr toutr P D T couponOut carries leaf
      (fun h' σ' c' => idSelD P D T leaf σ' h' c') i b g h col
  | .trH false i b N g cs h col => trHMS laws lo cl tr tp tin tout P D T couponOut carries leaf
      (fun h' σ' c' => idSelD P D T leaf σ' h' c') i b N g cs h col
  | .trH true i b N g cs h col => trHMS laws lr clr trr tpr tinr toutr P D T couponOut carries leaf
      (fun h' σ' c' => idSelD P D T leaf σ' h' c') i b N g cs h col

variable (laws) in
/-- The step at the transport of the last letter of a port, its state, reading the table at the keys of the coupons
named by `rail`. -/
def trTStepLS (n : ℕ) (rail : Bool) (look : MemoKey R M.blocks → T.Entry) (i : ℕ) (b : Bool) (g h : R.Perms)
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
      else trFallbackS laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
        (pw (eraseDecorated P) i b).dropLast (lastCur (pw (eraseDecorated P) i b)) h (.ref i g (!b)) col
  | .dual j =>
      if _hj : j < i then look (.trT rail j (!b) g h col)
      else trFallbackS laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
        (pw (eraseDecorated P) i b).dropLast (lastCur (pw (eraseDecorated P) i b)) h (.ref i g (!b)) col
  | .deco k j =>
      if _hj : j < i then look (.trT rail j b (g * D.decoVal k) h col)
      else trFallbackS laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
        (pw (eraseDecorated P) i b).dropLast (lastCur (pw (eraseDecorated P) i b)) h (.ref i g (!b)) col
  | _ => trFallbackS laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
      (pw (eraseDecorated P) i b).dropLast (lastCur (pw (eraseDecorated P) i b)) h (.ref i g (!b)) col

variable (laws) in
/-- The step at the transport of a state through a port, reading the table at the keys of the coupons named by
`rail`. -/
def trHStepLS (n : ℕ) (rail : Bool) (look : MemoKey R M.blocks → T.Entry) (i : ℕ) (b : Bool) (N : ℕ) (g : R.Perms)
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
      else trFallbackS laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
        (pw (eraseDecorated P) i b) N h (trIn i b g cs) col
  | .dual j =>
      if _hj : j < i then look (.trH rail j (!b) N g cs h col)
      else trFallbackS laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
        (pw (eraseDecorated P) i b) N h (trIn i b g cs) col
  | .deco k j =>
      if _hj : j < i then look (.trH rail j b N (g * D.decoVal k) cs h col)
      else trFallbackS laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
        (pw (eraseDecorated P) i b) N h (trIn i b g cs) col
  | _ => trFallbackS laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
      (pw (eraseDecorated P) i b) N h (trIn i b g cs) col

variable (laws) in
/-- **The step at a key** with the transports by the transport coupons read relative to the state: the definition of
its keyed handle, reading the keys of the children and the identities of the nodes in the table. -/
def memoStepS (n : ℕ) (k : MemoKey R M.blocks) (look : MemoKey R M.blocks → T.Entry) : T.Entry :=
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
            (pw (eraseDecorated P) j b) h (cupSel (j, b) g) col
      | .dual i =>
          if _hi : i < j then look (.cup i (!b) g h col)
          else readCupL X.letterOf letterCup (decoAlg P D) T couponOut carries leaf letterH
            (pw (eraseDecorated P) j b) h (cupSel (j, b) g) col
      | .deco k i =>
          if _hi : i < j then look (.cup i b (g * D.decoVal k) h col)
          else readCupL X.letterOf letterCup (decoAlg P D) T couponOut carries leaf letterH
            (pw (eraseDecorated P) j b) h (cupSel (j, b) g) col
      | _ => readCupL X.letterOf letterCup (decoAlg P D) T couponOut carries leaf letterH
          (pw (eraseDecorated P) j b) h (cupSel (j, b) g) col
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
                  (fun h' _ _ c' => look (.cap r false g h' c')) (idSelF P D T leaf n look) (idSelF P D T leaf n look)
                  h (capSel (j, false) (h⁻¹ * g)) (capSel (j, false) g) col
            else look (.cap l b g h col)
          else if _hr : r < j then look (.cap r b g h col)
          else capFallback X.letterOf letterCap hF (decoAlg P D) T couponOut carries leaf
            (pw (eraseDecorated P) j b) h (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col
      | .dual i =>
          if _hi : i < j then look (.cap i (!b) g h col)
          else capFallback X.letterOf letterCap hF (decoAlg P D) T couponOut carries leaf
            (pw (eraseDecorated P) j b) h (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col
      | .deco k i =>
          if _hi : i < j then look (.cap i b (g * D.decoVal k) h col)
          else capFallback X.letterOf letterCap hF (decoAlg P D) T couponOut carries leaf
            (pw (eraseDecorated P) j b) h (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col
      | _ => capFallback X.letterOf letterCap hF (decoAlg P D) T couponOut carries leaf
          (pw (eraseDecorated P) j b) h (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col
  | .trT rail i b g h col =>
      match rail with
      | false => trTStepLS laws lo cl tr tp tin tout P D T couponOut carries leaf n false look i b g h col
      | true => trTStepLS laws lr clr trr tpr tinr toutr P D T couponOut carries leaf n true look i b g h col
  | .trH rail i b N g cs h col =>
      match rail with
      | false => trHStepLS laws lo cl tr tp tin tout P D T couponOut carries leaf n false look i b N g cs h col
      | true => trHStepLS laws lr clr trr tpr tinr toutr P D T couponOut carries leaf n true look i b N g cs h col

/-- The identity handle reading the values of the keys is the identity of the decorated program. -/
theorem idSelF_evalKeyS (n : ℕ) :
    idSelF P D T leaf n (evalKeyS laws X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf
      letterH lr clr trr tpr tinr toutr) = fun h' σ' c' => idSelD P D T leaf σ' h' c' := by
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

/-- **The step at a key, reading the values of the keys, is the value of the key.** -/
theorem memoStepS_evalKey (n : ℕ) (k : MemoKey R M.blocks) :
    memoStepS laws X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr
        tinr toutr n k (evalKeyS laws X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH
          lr clr trr tpr tinr toutr) =
      evalKeyS laws X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr
        tinr toutr k := by
  cases k with
  | idRef j g b h col =>
      unfold memoStepS
      rw [show evalKeyS laws X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr
        trr tpr tinr toutr (.idRef j g b h col) = idRefD P D T leaf j g b h col from rfl, idRefD]
      rfl
  | cup j b g h col =>
      unfold memoStepS
      rw [idSelF_evalKeyS]
      rw [show evalKeyS laws X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr
        trr tpr tinr toutr (.cup j b g h col) = readCupM X.letterOf letterCup P D T couponOut carries leaf letterH
          (fun h' σ' c' => idSelD P D T leaf σ' h' c') j b g h col from rfl, readCupM]
      rfl
  | cap j b g h col =>
      unfold memoStepS
      rw [idSelF_evalKeyS]
      rw [show evalKeyS laws X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr
        trr tpr tinr toutr (.cap j b g h col) = readCapM X.letterOf letterCap hF P D T couponOut carries leaf
          (fun h' σ' c' => idSelD P D T leaf σ' h' c') j b g h col from rfl, readCapM]
      rfl
  | trT rail i b g h col =>
      cases rail
      · unfold memoStepS trTStepLS
        rw [idSelF_evalKeyS]
        rw [show evalKeyS laws X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr
          trr tpr tinr toutr (.trT false i b g h col) = trTMS laws lo cl tr tp tin tout P D T couponOut carries leaf
            (fun h' σ' c' => idSelD P D T leaf σ' h' c') i b g h col from rfl, trTMS]
        rfl
      · unfold memoStepS trTStepLS
        rw [idSelF_evalKeyS]
        rw [show evalKeyS laws X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr
          trr tpr tinr toutr (.trT true i b g h col) = trTMS laws lr clr trr tpr tinr toutr P D T couponOut carries
            leaf (fun h' σ' c' => idSelD P D T leaf σ' h' c') i b g h col from rfl, trTMS]
        rfl
  | trH rail i b N g cs h col =>
      cases rail
      · unfold memoStepS trHStepLS
        rw [idSelF_evalKeyS]
        rw [show evalKeyS laws X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr
          trr tpr tinr toutr (.trH false i b N g cs h col) = trHMS laws lo cl tr tp tin tout P D T couponOut carries
            leaf (fun h' σ' c' => idSelD P D T leaf σ' h' c') i b N g cs h col from rfl, trHMS]
        rfl
      · unfold memoStepS trHStepLS
        rw [idSelF_evalKeyS]
        rw [show evalKeyS laws X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr
          trr tpr tinr toutr (.trH true i b N g cs h col) = trHMS laws lr clr trr tpr tinr toutr P D T couponOut
            carries leaf (fun h' σ' c' => idSelD P D T leaf σ' h' c') i b N g cs h col from rfl, trHMS]
        rfl

set_option linter.unusedSimpArgs false in
/-- The step at the transport of the last letter reads the table only at the children, the identities of the nodes, and
states in `G`. -/
theorem trTStepLS_congr (n : ℕ) (G : Finset ℕ) (hG : ∀ x N, N ∈ G → tr x N ∈ G) (rail : Bool) (i : ℕ) (b : Bool)
    (g h : R.Perms) (col : Fin M.blocks) {f f' : MemoKey R M.blocks → T.Entry}
    (hlast : ∀ x, x < i → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ G)
    (hrecT : ∀ x, x < i → ∀ b' g' h' c', f (.trT rail x b' g' h' c') = f' (.trT rail x b' g' h' c'))
    (hrecH : ∀ x, x < i → ∀ b' N', N' ∈ G → ∀ g' cs' h' c',
      f (.trH rail x b' N' g' cs' h' c') = f' (.trH rail x b' N' g' cs' h' c'))
    (hid : ∀ x g' b' h' c', x < n → f (.idRef x g' b' h' c') = f' (.idRef x g' b' h' c')) :
    trTStepLS laws lo cl tr tp tin tout P D T couponOut carries leaf n rail f i b g h col =
      trTStepLS laws lo cl tr tp tin tout P D T couponOut carries leaf n rail f' i b g h col := by
  have hGW : ∀ w N, N ∈ G → trW tr w N ∈ G := fun w N hN => trW_mem tr hG w N hN
  unfold trTStepLS
  rw [idSelF_congr P D T leaf hid]
  split <;> (try split_ifs) <;> (try split) <;>
    first
    | rfl
    | simp (disch := memo_disch) only [hrecT, hrecH]

set_option linter.unusedSimpArgs false in
/-- The step at the transport of a state reads the table only at the children, the identities of the nodes, and states
in `G`. -/
theorem trHStepLS_congr (n : ℕ) (G : Finset ℕ) (hG : ∀ x N, N ∈ G → tr x N ∈ G) (rail : Bool) (i : ℕ) (b : Bool)
    (N : ℕ) (g : R.Perms) (cs : Σ a : Fin R.letters, Fin (R.readerCount a)) (h : R.Perms) (col : Fin M.blocks)
    {f f' : MemoKey R M.blocks → T.Entry} (hN : N ∈ G)
    (hrecH : ∀ x, x < i → ∀ b' N', N' ∈ G → ∀ g' cs' h' c',
      f (.trH rail x b' N' g' cs' h' c') = f' (.trH rail x b' N' g' cs' h' c'))
    (hid : ∀ x g' b' h' c', x < n → f (.idRef x g' b' h' c') = f' (.idRef x g' b' h' c')) :
    trHStepLS laws lo cl tr tp tin tout P D T couponOut carries leaf n rail f i b N g cs h col =
      trHStepLS laws lo cl tr tp tin tout P D T couponOut carries leaf n rail f' i b N g cs h col := by
  have hGW : ∀ w N, N ∈ G → trW tr w N ∈ G := fun w N hN => trW_mem tr hG w N hN
  unfold trHStepLS
  rw [idSelF_congr P D T leaf hid]
  split <;> (try split_ifs) <;>
    first
    | rfl
    | simp (disch := memo_disch) only [hrecH]

end Step

/-! ## The table -/

section Table

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (X : CompressedExpansion R.signature) (lo : ℕ → Letter → Fin R.letters) (cl : ℕ → Fin R.letters)
  (tr : Letter → ℕ → ℕ) (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x])
  (P : DecoProgram) (D : DecoReading R)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] [])
  (hF : ∀ a, Forced R laws (letterCap a)) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)
  (lr : ℕ → Letter → Fin R.letters) (clr : ℕ → Fin R.letters) (trr : Letter → ℕ → ℕ)
  (tpr : Letter → ℕ → Fin R.signature.coupons)
  (tinr : ∀ x M, R.signature.input (tpr x M) = [lr M x, clr M])
  (toutr : ∀ x M, R.signature.output (tpr x M) = [clr (trr x M), lr M x])

end Table

/-! ## At a letter map ignoring the current -/

section Const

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
  (tinS : ∀ x M, R.signature.input ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) =
    [X.letterOf x, rr])
  (toutS : ∀ x M, R.signature.output ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) =
    [rr, X.letterOf x])

end Const

end SymPlGH.Evaluation.Odd.Record

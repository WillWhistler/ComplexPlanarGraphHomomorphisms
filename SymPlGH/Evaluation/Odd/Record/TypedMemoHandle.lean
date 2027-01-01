module

public import SymPlGH.Evaluation.Odd.Record.StateTransportMemoTable
public import SymPlGH.Evaluation.Odd.Record.Even.EvenMemoHandle
public import SymPlGH.Even.Direct.Typed.TypedWordNodes

/-!
# The word handle at the typed datum

See Section 14.

At the lifts of the letters the evaluator runs on the untyped text, and a word node read at a right lift `ρ` is the
typed image of its expansion (`LiftedLetters.typedImage`), an expression of the typed datum. Its handle reads a
decorated word program `P'` of typed letters with a reading `D'` of the typed datum, the oracle values being selections
over `P'` (`memoHOS`):
* an identity along its input (`idSelD`);
* a read cup or read cap at the keys of the segments of its oracle value (`readCupsM`, `readCapsM`), over the genuine
  cups and caps of the typed letters;
* a transport at the key of its decorated input word, moved back by the twist, and the selected letter of the bounded
  read at its oracle value, with two bounded ends (`trUD`): the unbending of the bent transport of the current through
  the travelling word, its gates read off the probe tables, and the read cap of the travelling word against its dual
  word by the keys of the segments;
* any other table entry through the typed image of its entry at the slots of its oracle value (`kfValT`).
The strips sit inside the island cores and are not read by this handle.

Where the oracle values have their shapes at the typed datum (`TurnLettersT`, `OracleShapeT`), the inputs of the read
caps and transports are their oracle words moved back by the twist (`InputCT`), and at every transport node the port
word of the key is a travelling word followed by the current, whose transport read is the typed image of the entry and
whose cap against the dual word is the genuine cap of the typed dual word (`TransportNodeT`), the handle represents the
full rows of the typed images (`memoHOS_rep`, the condition `TypedHandleRepOn`; `memoHOS_rep_out` with the leaves
represented only at their output words on line letters) and gives their output selected words
(`memoHoutS`, `memoHoutS_spec`: at a transport the new current at the slot of the bounded read, then the travelling
letters at their positions). The handle reading the memo table of the state transport (`memoHOTS`, the transports
reading the identities and read caps of their segments at their keys) is the handle at the values of the keys and at
the filled table (`memoHOTS_evalKeyS`, `memoHOTS_table`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced ForcedR OExpr Letter Word dualLetter
  DecoProgram eraseDecorated portWordAt readCup readCap wordCup wordCap readsOn readsSlots cupRep capRep datumExpansion
  letterCupOf letterCapOf datumCup datumCap typedWordAt transportReadS transportFoldS trW foldWord foldWordR foldDual
  unbendCap reverse_foldWord length_foldWord dualWord_dualWord length_typedWordAt length_dualWord typedImage_readCup
  typedImage_readCap typedImage_wordCup arity_typedImage readSlots_typedImage)

/-! ## Words and expressions -/

section Words

variable {n m : ℕ}

/-- **The slots of a layer of readers depend only on the length of its word.** -/
theorem readsSlots_of_length : ∀ (u : List (Fin n)) (v : List (Fin m)), u.length = v.length →
    readsSlots u = readsSlots v
  | [], [], _ => rfl
  | _ :: u, _ :: v, h => by
      simp only [readsSlots, readsSlots_of_length u v (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **The letters at the steps of the bent transport are the letters of the transport**: the letter at every gate, read
at its current, is a letter of the word before the current. -/
theorem mem_foldWord_of_mem_trSteps (lo : ℕ → Letter → Fin n) (tr : Letter → ℕ → ℕ) (Y : Word) (N : ℕ)
    {s : ℕ × Letter} (hs : s ∈ trSteps tr Y N) : lo s.1 s.2 ∈ foldWord lo tr Y N := by
  have e : (trSteps tr Y N).map (fun s => lo s.1 s.2) = (foldWord lo tr Y N).reverse := by
    rw [reverse_foldWord]
    unfold trSteps foldWordR
    rw [PortNest.lettersAt_map]
  have h : lo s.1 s.2 ∈ (foldWord lo tr Y N).reverse := e ▸ List.mem_map_of_mem hs
  exact List.mem_reverse.mp h

variable {S : CouponSignature n}

/-- The words and the expression of an equality of expressions with their words. -/
theorem sigma_word_parts {u v u' v' : List (Fin n)} {e : OExpr S u v} {e' : OExpr S u' v'}
    (h : (⟨u, v, e⟩ : Σ u v, OExpr S u v) = ⟨u', v', e'⟩) : u = u' ∧ v = v' ∧ HEq e e' := by
  cases h
  exact ⟨rfl, rfl, HEq.rfl⟩

end Words

/-- **Agreement passes along an equality of expressions and labels across equal words.** -/
theorem agrees_heq {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (code : R.Perms ↪ Fin d)
    (hr : ∀ a, R.readerCount a ≤ d) {u u' v v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    {e : OExpr R.signature u v} {e' : OExpr R.signature u' v'} (he : HEq e e')
    {ℓ : Expr.Labels R.Perms R.readerCount e} {ℓ' : Expr.Labels R.Perms R.readerCount e'} (hℓ : HEq ℓ ℓ')
    (ps : List ℕ) (y : List (Fin d)) : Agrees code hr e ℓ ps y ↔ Agrees code hr e' ℓ' ps y := by
  subst hu hv
  cases he
  cases hℓ
  rfl

/-! ## The read cups and caps of segment lists reading the values of the keys -/

section Keys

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
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt T) (gateE : Letter → ℕ → R.Perms → Pt.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → Pt.Entry)

/-- Reading the values of the keys read relative to the state, the read cup of a list of segments reading the table is
the keyed read cup. -/
theorem cupsL_evalKeyS (n : ℕ) : ∀ (ks : List (ℕ × Bool × R.Perms)) (h : R.Perms) (col : Fin M.blocks),
    cupsL X P D letterCup T couponOut carries leaf letterH n
        (evalKeyS laws X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr
          tinr toutr) ks h col =
      readCupsM X.letterOf letterCup P D T couponOut carries leaf letterH (fun h' σ' c' => idSelD P D T leaf σ' h' c')
        ks h col
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | k :: k' :: ks, h, col => by
      simp only [cupsL, readCupsM, idSelF_evalKeyS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries
        leaf letterH lr clr trr tpr tinr toutr n, cupsL_evalKeyS n (k' :: ks)]
      rfl

/-- Reading the values of the keys read relative to the state, the read cap of a list of segments reading the table is
the keyed read cap. -/
theorem capsL_evalKeyS (n : ℕ) : ∀ (ks : List (ℕ × Bool × R.Perms)) (h : R.Perms) (col : Fin M.blocks),
    capsL X P D letterCap hF T couponOut carries leaf n
        (evalKeyS laws X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr
          tinr toutr) ks h col =
      readCapsM X.letterOf letterCap hF P D T couponOut carries leaf (fun h' σ' c' => idSelD P D T leaf σ' h' c')
        ks h col
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | k :: k' :: ks, h, col => by
      simp only [capsL, readCapsM, idSelF_evalKeyS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries
        leaf letterH lr clr trr tpr tinr toutr n, capsL_evalKeyS n (k' :: ks)]
      rfl

/-- Reading the values of the keys read relative to the state, the read cap of the segments at its slots and inputs
reading the table is `readCapsC`. -/
theorem capsCL_evalKeyS (n : ℕ) :
    capsCL X P D letterCap hF T couponOut carries leaf n
        (evalKeyS laws X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr
          tinr toutr) =
      readCapsC X.letterOf letterCap hF P D T couponOut carries leaf (fun h' σ' c' => idSelD P D T leaf σ' h' c') := by
  funext ks h σ τ col
  unfold capsCL readCapsC
  rw [capsL_evalKeyS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr
    tinr toutr n]

/-- Reading the values of the keys read relative to the state, the transport with two bounded ends reading the table
is the decorated transport `trUD`. -/
theorem trUL_evalKeyS (n : ℕ) :
    trUL X tr P D letterCap hF T couponOut carries leaf Pt Rd gateE idE n
        (evalKeyS laws X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr
          tinr toutr) =
      trUD X.letterOf letterCap hF tr Pt T Rd P D gateE idE couponOut carries leaf := by
  funext i b g h m col
  unfold trUL trUD
  rw [idSelF_evalKeyS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr clr trr tpr
    tinr toutr n, capsCL_evalKeyS X lo cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH lr
    clr trr tpr tinr toutr n]
  rfl

end Keys

/-! ## The handle -/

section Handle

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {H : Type} [Group H]
  (TL : LiftedLetters R R₀.letters H)
  {mat : ∀ k, Matrix (WordIdx TL.dim (R₀.signature.output k)) (WordIdx TL.dim (R₀.signature.input k)) L.K}
  (I : TL.CouponImage mat) (lo₀ : Letter → Fin R₀.letters) (hd₀ : ∀ a, lo₀ (dualLetter a) = R₀.dual (lo₀ a))
  (tl : Letter → H → Letter) (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (ws : WordProgram) (lo' : Letter → Fin R.letters) (hd' : ∀ a, lo' (dualLetter a) = R.dual (lo' a))
  (hF' : ∀ a, Forced R laws (letterCapOf lo' hd' a)) (P' : DecoProgram) (D' : DecoReading R)
  (T : EvenTables M hsize Λ val) (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (letterH : Letter → R.Perms → (decoAlg P' D').Sel → Fin M.blocks → T.Entry)
  (lo : ℕ → Letter → Fin R.letters) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x])
  (trLabel : ℕ) {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d)
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt T) (gateE : Letter → ℕ → R.Perms → Pt.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → Pt.Entry)
  (capG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [lo N y, lo (tr y N) (dualLetter y)] [])

variable (laws) in
open Classical in
/-- **The entry of a table entry through its typed image** at a right lift, at the slots `τ` and the input `su`: the
evaluator on the typed image at its consistent labelling with these slot values. -/
def kfValT (l : ℕ) (u v : Word) (ρ : H) (τ : List (Fin d)) (h : R.Perms) (su : SelWord R) (col : Fin M.blocks) :
    T.Entry :=
  match table₀ l u v with
  | some e =>
      if hU : Expr.Untwisted TL.σ e then
        match slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU) τ with
        | some ℓ => T.evalE couponOut carries leaf (LiftedLetters.typedImage I ρ e hU) ℓ h su col
        | none => none
      else none
  | none => none

variable (laws) in
open Classical in
/-- **The output of a table entry through its typed image** at a right lift, at the slots `τ`. -/
def kfOutT (l : ℕ) (u v : Word) (ρ : H) (τ : List (Fin d)) (σ : (decoAlg P' D').Sel) : (decoAlg P' D').Sel :=
  match table₀ l u v with
  | some e =>
      if hU : Expr.Untwisted TL.σ e then
        match slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU) τ with
        | some ℓ => (decoAlg P' D').lit
            (outSel couponOut (LiftedLetters.typedImage I ρ e hU) ℓ ((decoAlg P' D').den σ))
        | none => σ
      else σ
  | none => σ

/-- **The transport of a key with two bounded ends at the slot of its bounded read** (Section 14): `trUD` at the
selected letter of the turn slots `τ` at the new current of the port word of the key. -/
def trUDS (i : ℕ) (b : Bool) (g : R.Perms) (τ : List (Fin d)) (h : R.Perms) (col : Fin M.blocks) : T.Entry :=
  match slotSel (cl (trW tr (pw (eraseDecorated P') i b).dropLast (lastCur (pw (eraseDecorated P') i b)))) τ with
  | [m] => trUD lo' (letterCapOf lo' hd') hF' tr Pt T Rd P' D' gateE idE couponOut carries leaf i b g h m col
  | _ => none

/-- **The transport of a key reading the table** (Lemma 14.37): `trUL` at the slot of its bounded read. -/
def trULS (n : ℕ) (look : MemoKey R M.blocks → T.Entry) (i : ℕ) (b : Bool) (g : R.Perms) (τ : List (Fin d))
    (h : R.Perms) (col : Fin M.blocks) : T.Entry :=
  match slotSel (cl (trW tr (pw (eraseDecorated P') i b).dropLast (lastCur (pw (eraseDecorated P') i b)))) τ with
  | [m] => trUL (datumExpansion lo' hd' fun _ _ _ => none) tr P' D' (letterCapOf lo' hd') hF' T couponOut carries leaf
      Pt Rd gateE idE n look i b g h m col
  | _ => none

variable (laws) in
/-- **The word handle at the typed datum** (Lemma 14.37 and Section 14) of a word node of the
untyped text at a right lift: an identity along its input, a read cup or read cap at the keys of the segments of its
oracle value, a transport at the key of its decorated input word, moved back by the twist, and the selected letter of
the bounded read at its oracle value, with two bounded ends, the other table entries through their typed images. -/
def memoHOS (Or Ir : ℕ → DecoSel R R.Perms) (c : CExpr R₀.signature) (ρ : H) (off : ℕ) (h : R.Perms)
    (σ : (decoAlg P' D').Sel) (col : Fin M.blocks) : T.Entry :=
  match c with
  | .identity _ => idSelD P' D' T leaf σ h col
  | .cup _ => readCupsM lo' (letterCupOf lo' hd') P' D' T couponOut carries leaf letterH
      (fun h' σ' c' => idSelD P' D' T leaf σ' h' c') (cupSegKeys (Or off)) h col
  | .cap _ => readCapsM lo' (letterCapOf lo' hd') hF' P' D' T couponOut carries leaf
      (fun h' σ' c' => idSelD P' D' T leaf σ' h' c') (capSegKeys (Or off)) h col
  | .table l s t =>
      if l = trLabel then
        match Ir off with
        | .ref i g fb => trUDS lo' hd' hF' P' D' T couponOut carries leaf cl tr Pt Rd gateE idE i (!fb) (h⁻¹ * g)
            (selTurns hr (DecoSel.den P' D' (Or off))) h col
        | _ => none
      else kfValT laws TL I lo₀ table₀ T couponOut carries leaf l (portWordAt ws s) (portWordAt ws t) ρ
        (selTurns hr (DecoSel.den P' D' (Or off))) h (DecoSel.den P' D' σ) col
  | _ => none

variable (laws) in
/-- **The output selected words of the word nodes at the typed datum**: the input at an identity, the oracle value at
a read cup, the empty word at a read cap, the new current at the slot of the bounded read followed by the travelling
letters at a transport, the output of the typed image of its entry at another table entry. -/
def memoHoutS (Or Ir : ℕ → DecoSel R R.Perms) (c : CExpr R₀.signature) (ρ : H) (off : ℕ) (σ : (decoAlg P' D').Sel) :
    (decoAlg P' D').Sel :=
  match c with
  | .identity _ => σ
  | .cup _ => Or off
  | .cap _ => (decoAlg P' D').lit []
  | .table l s t =>
      if l = trLabel then
        match Ir off with
        | .ref i _ fb => trOutB (decoAlg P' D') (cl (trW tr (pw (eraseDecorated P') i (!fb)).dropLast
            (lastCur (pw (eraseDecorated P') i (!fb))))) (pw (eraseDecorated P') i (!fb)).dropLast.length
            (selTurns hr (DecoSel.den P' D' (Or off))) σ
        | _ => σ
      else kfOutT laws TL I lo₀ table₀ P' D' couponOut l (portWordAt ws s) (portWordAt ws t) ρ
        (selTurns hr (DecoSel.den P' D' (Or off))) σ
  | _ => σ

variable (laws) in
/-- **The word handle at the typed datum reading the memo table** (Lemma 14.37): `memoHOS` with every keyed handle read
at its key, the transports reading the identities and read caps of their segments at their keys. -/
def memoHOTS (n : ℕ) (look : MemoKey R M.blocks → T.Entry) (Or Ir : ℕ → DecoSel R R.Perms) (c : CExpr R₀.signature)
    (ρ : H) (off : ℕ) (h : R.Perms) (σ : (decoAlg P' D').Sel) (col : Fin M.blocks) : T.Entry :=
  match c with
  | .identity _ => idSelL P' D' T leaf n look σ h col
  | .cup _ => cupsL (datumExpansion lo' hd' fun _ _ _ => none) P' D' (letterCupOf lo' hd') T couponOut carries leaf
      letterH n look (cupSegKeys (Or off)) h col
  | .cap _ => capsL (datumExpansion lo' hd' fun _ _ _ => none) P' D' (letterCapOf lo' hd') hF' T couponOut carries leaf
      n look (capSegKeys (Or off)) h col
  | .table l s t =>
      if l = trLabel then
        match Ir off with
        | .ref i g fb => trULS lo' hd' hF' P' D' T couponOut carries leaf cl tr Pt Rd gateE idE n look i (!fb)
            (h⁻¹ * g) (selTurns hr (DecoSel.den P' D' (Or off))) h col
        | _ => none
      else kfValT laws TL I lo₀ table₀ T couponOut carries leaf l (portWordAt ws s) (portWordAt ws t) ρ
        (selTurns hr (DecoSel.den P' D' (Or off))) h (DecoSel.den P' D' σ) col
  | _ => none

/-- **The oracle value of a read cup or read cap has the letters of its typed reader layer**: at a read cup the typed
word of the port at the right lift followed by its genuine dual, at a read cap the genuine dual of the typed word of the
port at its left lift followed by that word. -/
def TurnLettersT (c : CExpr R₀.signature) (ρ : H) (σt : DecoSel R R.Perms) : Prop :=
  match c with
  | .cup q => SelWord.letters (DecoSel.den P' D' σt) =
      (typedWordAt TL lo₀ tl (portWordAt ws q) ρ ++ WordNode.dualWord (typedWordAt TL lo₀ tl (portWordAt ws q) ρ)).map
        lo'
  | .cap q => SelWord.letters (DecoSel.den P' D' σt) =
      (WordNode.dualWord (typedWordAt TL lo₀ tl (portWordAt ws q) (leftLift TL.σ ((portWordAt ws q).map lo₀) ρ)) ++
        typedWordAt TL lo₀ tl (portWordAt ws q) (leftLift TL.σ ((portWordAt ws q).map lo₀) ρ)).map lo'
  | _ => True

/-- **The shapes of the oracle values at the typed datum** (Lemma 14.34): at a read cup the segments
of its value make up
the typed word of its port at the right lift, at a read cap the typed word of its port at its left lift; a table entry
is not a strip, and at a transport the decorated input word is a reference `ref i g fb` whose port word is the typed
source port word at its left lift. -/
def OracleShapeT (isStrip : ℕ → Bool) (Ir : ℕ → DecoSel R R.Perms) (c : CExpr R₀.signature) (ρ : H) (off : ℕ)
    (σt : DecoSel R R.Perms) : Prop :=
  match c with
  | .cup q => ∃ ks, σt = cupSegs ks ∧ segWord P' ks = typedWordAt TL lo₀ tl (portWordAt ws q) ρ
  | .cap q => ∃ ks, σt = capSegs ks ∧
      segWord P' ks = typedWordAt TL lo₀ tl (portWordAt ws q) (leftLift TL.σ ((portWordAt ws q).map lo₀) ρ)
  | .table l s _ => isStrip l = false ∧ (l = trLabel → ∃ i g fb, Ir off = .ref i g fb ∧
      pw (eraseDecorated P') i (!fb) =
        typedWordAt TL lo₀ tl (portWordAt ws s) (leftLift TL.σ ((portWordAt ws s).map lo₀) ρ))
  | _ => True

/-- **The inputs of the read caps and transports are their oracle words moved back by the twist.** -/
def InputCT (Or Ir : ℕ → DecoSel R R.Perms) (c : CExpr R₀.signature) (off : ℕ) (h : R.Perms)
    (σ : DecoSel R R.Perms) : Prop :=
  match c with
  | .cap _ => DecoSel.den P' D' σ = SelWord.move h⁻¹ (DecoSel.den P' D' (Or off))
  | .table l _ _ => l = trLabel → DecoSel.den P' D' σ = SelWord.move h⁻¹ (DecoSel.den P' D' (Ir off))
  | _ => True

/-- **A transport node at the typed datum** (Section 14): the port word of the key `(i, b)` is a travelling
word `Y` followed by the current `N`, the letters of `Y` satisfy `Q`, the transport read of `N` through `Y` is the
expression `E`, and the cap of `Y` against its dual word is the genuine cap of the dual word of `Y` over the typed
letters. -/
def TransportNodeT (Q : Letter → Prop) (i : ℕ) (b : Bool) (E : Σ u v, OExpr R.signature u v) : Prop :=
  ∃ (Y : Word) (N : ℕ), pw (eraseDecorated P') i b = Y ++ [(N, false)] ∧ (∀ y ∈ Y, Q y) ∧
    (⟨_, _, transportReadS lo cl tr tp tin tout Y N⟩ : Σ u v, OExpr R.signature u v) = E ∧
    (⟨_, _, wordCap lo' (letterCapOf lo' hd') (WordNode.dualWord Y)⟩ : Σ u v, OExpr R.signature u v) =
      ⟨_, _, unbendCap lo tr capG Y N⟩

variable (laws) in
/-- **A handle represents the typed images of the word nodes** (Lemma 13.25; the condition of `memoHO_rep` at the
typed datum): at every word node of the untyped text with an expansion, every right lift at which the expansion is
untwisted, every consistent labelling of its typed image whose turn slots are read from the oracle value, every input
satisfying `C` and every column. -/
def TypedHandleRepOn (code : R.Perms ↪ Fin d) (W : WordLines M) (Or : ℕ → DecoSel R R.Perms)
    (Q : CExpr R₀.signature → H → ℕ → Prop)
    (C : CExpr R₀.signature → H → ℕ → R.Perms → (decoAlg P' D').Sel → Prop)
    (HO : CExpr R₀.signature → H → ℕ → R.Perms → (decoAlg P' D').Sel → Fin M.blocks → T.Entry) : Prop :=
  ∀ c : CExpr R₀.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars (datumExpansion lo₀ hd₀ table₀) ws c = some (E, ps) →
    ∀ (ρ : H) (hU : Expr.Untwisted TL.σ E.2.2)
      (ℓ : Expr.Labels R.Perms R.readerCount (LiftedLetters.typedImage I ρ E.2.2 hU)),
      R.ConsistentNode laws (LiftedLetters.typedImage I ρ E.2.2 hU) ℓ →
      LineExpr M (LiftedLetters.typedImage I ρ E.2.2 hU) → ∀ off : ℕ, Q c ρ off →
      Agrees code hr (LiftedLetters.typedImage I ρ E.2.2 hU) ℓ
        (turnCoords (datumExpansion lo₀ hd₀ table₀) (letterCupOf lo₀ hd₀) ws c)
        (selTurns hr (DecoSel.den P' D' (Or off))) →
      ∀ (h : R.Perms) (σ : (decoAlg P' D').Sel) (su : SelWord R), (decoAlg P' D').den σ = su → C c ρ off h σ →
      ∀ (eu : su.letters = TL.word E.1 (leftLift TL.σ E.1 ρ)) (sv : SelWord R)
        (ev : sv.letters = TL.word E.2.1 (leftLift TL.σ E.2.1 ρ)) (col : Fin M.blocks),
        sv = outSel couponOut (LiftedLetters.typedImage I ρ E.2.2 hU) ℓ (SelWord.move h su) →
        T.Represents (HO c ρ off h σ col)
          (W.fullRowOf hsize (LiftedLetters.typedImage I ρ E.2.2 hU) ℓ h su sv eu ev col)

end Handle

/-! ## The turn coordinates of the typed word nodes -/

section Coords

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] {TL : LiftedLetters R R₀.letters H}
  {mat : ∀ k, Matrix (WordIdx TL.dim (R₀.signature.output k)) (WordIdx TL.dim (R₀.signature.input k)) L.K}
  {I : TL.CouponImage mat} {lo₀ : Letter → Fin R₀.letters} {hd₀ : ∀ a, lo₀ (dualLetter a) = R₀.dual (lo₀ a)}
  {tl : Letter → H → Letter} {table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))}
  {ws : WordProgram} {lo' : Letter → Fin R.letters} {hd' : ∀ a, lo' (dualLetter a) = R.dual (lo' a)}

/-- **The turn coordinates of a read cup are those of the read cup of its typed word** at the right lift. -/
theorem turnCoords_cup_typed (hlo : ∀ x l, lo' (tl x l) = TL.lo l (lo₀ x))
    (hmate : ∀ x, TL.σ (lo₀ (dualLetter x)) = (TL.σ (lo₀ x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (lo₀ x) * l) = dualLetter (tl x l))
    (hcup : ∀ ρ a, I.coupon ρ (datumCup R₀ (lo₀ a)) = datumCup R (lo' (tl a ρ))) (q : ℕ × Bool) (ρ : H)
    (hU : Expr.Untwisted TL.σ (readCup lo₀ (letterCupOf lo₀ hd₀) (portWordAt ws q))) :
    turnCoords (datumExpansion lo₀ hd₀ table₀) (letterCupOf lo₀ hd₀) ws (.cup q) =
      (readsSlots ((typedWordAt TL lo₀ tl (portWordAt ws q) ρ ++
          WordNode.dualWord (typedWordAt TL lo₀ tl (portWordAt ws q) ρ)).map lo')).map
        (· + (1 + Expr.arity (wordCup lo' (letterCupOf lo' hd') (typedWordAt TL lo₀ tl (portWordAt ws q) ρ)))) := by
  have hsw := typedImage_wordCup hlo hmate hdual I hd₀ hd' hcup (portWordAt ws q) ρ hU.1
  have ha := congrArg (fun p : Σ u v, OExpr R.signature u v => Expr.arity p.2.2) hsw
  simp only [arity_typedImage] at ha
  show (readsSlots ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map lo₀)).map
      (· + (1 + Expr.arity (wordCup lo₀ (letterCupOf lo₀ hd₀) (portWordAt ws q)))) = _
  rw [ha]
  congr 1
  exact readsSlots_of_length _ _ (by simp [length_typedWordAt, length_dualWord])

/-- **The turn coordinates of a read cap are those of the read cap of its typed word** at its left lift. -/
theorem turnCoords_cap_typed (q : ℕ × Bool) (ρ : H) :
    turnCoords (datumExpansion lo₀ hd₀ table₀) (letterCupOf lo₀ hd₀) ws (.cap q) =
      (readsSlots ((WordNode.dualWord
          (typedWordAt TL lo₀ tl (portWordAt ws q) (leftLift TL.σ ((portWordAt ws q).map lo₀) ρ)) ++
        typedWordAt TL lo₀ tl (portWordAt ws q) (leftLift TL.σ ((portWordAt ws q).map lo₀) ρ)).map lo')).map
        (· + 1) := by
  have hcap : ∀ a, readSlots (letterCapOf lo₀ hd₀ a) = [] := fun a => by
    rw [letterCapOf, readSlots_castTarget, readSlots_castSource]
    rfl
  show readSlots (readCap lo₀ (letterCapOf lo₀ hd₀) (portWordAt ws q)) = _
  rw [readSlots_readCap_of hcap]
  congr 1
  exact readsSlots_of_length _ _ (by simp [length_typedWordAt, length_dualWord])

/-- The turn coordinates of a table entry are the reader slots of its entry. -/
theorem turnCoords_table_typed (l : ℕ) (s t : ℕ × Bool)
    (e : OExpr R₀.signature ((portWordAt ws s).map lo₀) ((portWordAt ws t).map lo₀))
    (he : table₀ l (portWordAt ws s) (portWordAt ws t) = some e) :
    turnCoords (datumExpansion lo₀ hd₀ table₀) (letterCupOf lo₀ hd₀) ws (.table l s t) = readSlots e :=
  turnCoords_table (X := datumExpansion lo₀ hd₀ table₀) (letterCup := letterCupOf lo₀ hd₀) l s t e he

end Coords

/-! ## The representation -/

section Rep

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {H : Type} [Group H]
  {TL : LiftedLetters R R₀.letters H}
  {mat : ∀ k, Matrix (WordIdx TL.dim (R₀.signature.output k)) (WordIdx TL.dim (R₀.signature.input k)) L.K}
  {I : TL.CouponImage mat} {lo₀ : Letter → Fin R₀.letters} {hd₀ : ∀ a, lo₀ (dualLetter a) = R₀.dual (lo₀ a)}
  {tl : Letter → H → Letter} {table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))}
  {ws : WordProgram} {lo' : Letter → Fin R.letters} {hd' : ∀ a, lo' (dualLetter a) = R.dual (lo' a)}
  {hF' : ∀ a, Forced R laws (letterCapOf lo' hd' a)} {P' : DecoProgram} {D' : DecoReading R}
  {T : EvenTables M hsize Λ val} {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry}
  {letterH : Letter → R.Perms → (decoAlg P' D').Sel → Fin M.blocks → T.Entry}
  {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}
  {trLabel : ℕ} {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  {Pt : ProbeTables M hsize Λ val} {Rd : ReadTables Pt T} {gateE : Letter → ℕ → R.Perms → Pt.LEntry}
  {idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → Pt.Entry}
  {cupG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [] [lo (tr y N) (dualLetter y), lo N y]}
  {capG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [lo N y, lo (tr y N) (dualLetter y)] []}

/-- **The word handle at the typed datum represents the typed images of the word nodes** (Lemma 14.37 and Section 14),
where the oracle values have their letters and shapes and the inputs of the read caps and
transports are their oracle words moved back by the twist: the identities by the identity handle, the read cups and
caps by the read cups and caps of the segments of their typed words, the other table entries by the evaluator on their
typed images, and the transports by the transport with two bounded ends at the slot of the bounded read. At a transport
node the port word of the key is a travelling word `Y` of letters of `Q`, at which the letter transports are natural,
followed by the current `N` whose transport read is the typed image of the entry and whose cap against its dual word is
the genuine cap of the typed dual word (`TransportNodeT`); the transports are read under the specifications of the
probe and read-off tables, the banks of the levels of the nested subdivisions, the laws of the cups of the gates and of
the caps of the letters at their currents, the cups of the gates at line letters and the caps of the duals of line
letters being line expressions, and when dual letters read the same slots as the letters (`hDs`), the program reads
the typed letters (`hDlo`) and the leaves represent their full rows at their output words on line letters. The gate
entries are specified at the letters of `Q`, the letters the transports travel through. -/
theorem memoHOS_rep_out_on (W : WordLines M) (ML : MultLines M hsize)
    (hlo : ∀ x l, lo' (tl x l) = TL.lo l (lo₀ x)) (hmate : ∀ x, TL.σ (lo₀ (dualLetter x)) = (TL.σ (lo₀ x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (lo₀ x) * l) = dualLetter (tl x l))
    (hcup : ∀ ρ a, I.coupon ρ (datumCup R₀ (lo₀ a)) = datumCup R (lo' (tl a ρ)))
    (hcap : ∀ ρ a, I.coupon ρ (datumCap R₀ (lo₀ a)) = datumCap R (lo' (tl a ((TL.σ (lo₀ a))⁻¹ * ρ))))
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (couponSel : CouponSelL laws couponOut carries M.isLine)
    (hFcup : ∀ a, Forced R laws (letterCupOf lo' hd' a))
    (cups : ∀ a, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (letterCupOf lo' hd' a) (cupRep 1))
    (hsel : ∀ a, Expr.SelNodes carries (letterCapOf lo' hd' a))
    (caps : ∀ a, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (letterCapOf lo' hd' a) (capRep 1))
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      R.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines T.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hleaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      e.IsLeaf carries → R.ConsistentNode laws e ℓ → LineExpr M e → sv = outSel couponOut e ℓ (SelWord.move h su) →
      T.Represents (leaf e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hletter : ∀ a, ReadCupRep (laws := laws) (hsize := hsize) lo' (letterCupOf lo' hd') (decoAlg P' D') T couponOut
      (letterH a) W [a])
    (isStrip : ℕ → Bool)
    (forcedT : ∀ l, l ≠ trLabel → isStrip l = false → ∀ (u v : Word) (e : OExpr R₀.signature (u.map lo₀) (v.map lo₀)),
      table₀ l u v = some e → ∀ (ρ : H) (hU : Expr.Untwisted TL.σ e),
        ForcedR R laws (LiftedLetters.typedImage I ρ e hU))
    (selT : ∀ l, l ≠ trLabel → isStrip l = false → ∀ (u v : Word) (e : OExpr R₀.signature (u.map lo₀) (v.map lo₀)),
      table₀ l u v = some e → ∀ (ρ : H) (hU : Expr.Untwisted TL.σ e),
        Expr.SelNodes carries (LiftedLetters.typedImage I ρ e hU))
    {Q : Letter → Prop} (natural : ∀ x, Q x → ∀ N, R.NaturalCoupon laws (tp x N))
    (keeps : TransportKeepsS couponOut lo cl tp)
    (hFcupG : ∀ N y, Forced R laws (cupG N y)) (hFcapG : ∀ N y, Forced R laws (capG N y))
    (cupsG : ∀ N y, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (cupG N y) (cupRep 1))
    (capsG : ∀ N y, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (capG N y) (capRep 1))
    (hcapT : ∀ N y (p : ℕ → ℕ), p 0 ≠ p 1 → pieceCapT laws lo tr capG hFcapG N y p = 0)
    (hdimG : ∀ (y : Letter) (N : ℕ), R.letterDim (lo (tr y N) (dualLetter y)) = R.letterDim (lo N y))
    (hcupL : ∀ s : ℕ × Letter, M.isLine (lo s.1 s.2) → LineExpr M (cupG s.1 s.2))
    (hcapL : ∀ a : Letter, M.isLine (lo' a) → LineExpr M (letterCapOf lo' hd' (dualLetter a)))
    (hgateE : ∀ (y : Letter), Q y → ∀ (M' : ℕ) (h : R.Perms)
      (ℓg : Expr.Labels R.Perms R.readerCount (trGate lo cl tr tp tin tout cupG y M')),
      R.ConsistentNode laws (trGate lo cl tr tp tin tout cupG y M') ℓg →
      Pt.LRepresents (gateE y M' h) ([lo (tr y M') (dualLetter y)] ++ ([cl (tr y M')] ++ [lo M' y]))
        (ML.lmat (trGate lo cl tr tp tin tout cupG y M') ℓg h))
    (hidE : ∀ (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (t : R.Perms) (c : Fin M.blocks),
      Pt.Represents (idE s t c) (ML.prow (Expr.id [s.1]) 1 t [s] rfl c))
    (hreadT : ∀ (x : Σ a : Fin R.letters, Fin (R.readerCount a)) (c' : Fin M.blocks) (r : Fin Pt.n),
      InLines T.rep (M.readRow hsize [x] rfl c' (Pt.rep r)))
    (hSB : ∀ (Y : Word) (N : ℕ), PortNest.StripBank (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr
      (portW := fun M => [cl M]) (trGate lo cl tr tp tin tout cupG) ML Pt Y.reverse N
      (Expr.id [cl (innerPort tr Y.reverse N)]) 1)
    (hDs : ∀ (g : R.Perms) (t : SymPlGH.Record.Direct.DecoLetter),
      ((D'.selOf g (SymPlGH.Record.Direct.DecoLetter.dual t)).2 : ℕ) = (D'.selOf g t).2)
    (hDlo : ∀ x, D'.lo x = lo' x)
    (htrans : ∀ (s t : ℕ × Bool) (e : OExpr R₀.signature ((portWordAt ws s).map lo₀) ((portWordAt ws t).map lo₀)),
      table₀ trLabel (portWordAt ws s) (portWordAt ws t) = some e → ∀ (ρ : H) (hU : Expr.Untwisted TL.σ e) (i : ℕ)
        (fb : Bool), pw (eraseDecorated P') i (!fb) =
          typedWordAt TL lo₀ tl (portWordAt ws s) (leftLift TL.σ ((portWordAt ws s).map lo₀) ρ) →
        TransportNodeT lo' hd' P' lo cl tr tp tin tout capG Q i (!fb) ⟨_, _, LiftedLetters.typedImage I ρ e hU⟩)
    (Or Ir : ℕ → DecoSel R R.Perms) :
    TypedHandleRepOn laws TL I lo₀ hd₀ table₀ ws P' D' T couponOut hr code W Or
      (fun c ρ off => TurnLettersT TL lo₀ tl ws lo' P' D' c ρ (Or off) ∧
        OracleShapeT TL lo₀ tl ws P' trLabel isStrip Ir c ρ off (Or off))
      (fun c _ off h σ => InputCT P' D' trLabel Or Ir c off h σ)
      (memoHOS laws TL I lo₀ table₀ ws lo' hd' hF' P' D' T couponOut carries leaf letterH cl tr trLabel hr Pt Rd gateE
        idE Or Ir) := by
  have hid : ∀ w, IdRep (decoAlg P' D') T (fun h σ c => idSelD P' D' T leaf σ h c) W w :=
    idRep_idSelD_out W hbank hleaf
  intro c hw E ps hE ρ hU ℓ hc hl off hq hwa h σ su hσ hC eu sv ev col hsv
  match c, hw, hE, hq, hwa, hC with
  | .identity q, _, hE, _, _, _ =>
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      exact hid _ hl ℓ h h hc rfl σ su hσ eu sv ev col hsv
  | .cup q, _, hE, hq, hwa, _ =>
      obtain ⟨hlet, ks, hσt, hpw⟩ := hq
      simp only [CExpr.expandVars, datumExpansion, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      obtain ⟨hu, hv, hqq⟩ :=
        sigma_word_parts (typedImage_readCup hlo hmate hdual I hd₀ hd' hcup (portWordAt ws q) ρ hU)
      obtain ⟨ℓ', hℓ, hcons, houtS⟩ := labels_heq (laws := laws) (couponOut := couponOut) hu hv hqq ℓ
      rw [fullRowOf_heq W hu hv hqq hℓ]
      have hwa' := (agrees_heq code hr hu hv hqq hℓ _ _).mp hwa
      rw [turnCoords_cup_typed (table₀ := table₀) (hd' := hd') hlo hmate hdual hcup q ρ hU] at hwa'
      have rep := ReadCupRep.congr lo' (letterCupOf lo' hd') (decoAlg P' D') T couponOut hpw.symm
        (readCupsC_rep_out W couponLetters couponSel hFcup cups hbank hleaf hletter hid ks)
      have hτ := den_eq_readCup (X := datumExpansion lo' hd' fun _ _ _ => none) (A := decoAlg P' D') code hr
        couponLetters _ ℓ' (hcons.mp hc) (Or off) hlet hwa'
      have k := rep ((lineExpr_heq (M := M) hu hv hqq).mp hl) ℓ' h h (hcons.mp hc) rfl (Or off) hτ su (eu.trans hu)
        sv (ev.trans hv) col (hsv.trans (houtS _))
      unfold readCupsC at k
      beta_reduce at k
      rw [hσt] at k
      simp only [↓reduceIte] at k
      change T.Represents (readCupsM lo' (letterCupOf lo' hd') P' D' T couponOut carries leaf letterH
        (fun h' σ' c' => idSelD P' D' T leaf σ' h' c') (cupSegKeys (Or off)) h col) _
      rw [hσt, cupSegKeys_cupSegs]
      exact k
  | .cap q, _, hE, hq, hwa, hin =>
      obtain ⟨hlet, ks, hσt, hpw⟩ := hq
      simp only [CExpr.expandVars, datumExpansion, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      obtain ⟨hu, hv, hqq⟩ :=
        sigma_word_parts (typedImage_readCap hlo hmate hdual I hd₀ hd' hcap (portWordAt ws q) ρ hU)
      obtain ⟨ℓ', hℓ, hcons, houtS⟩ := labels_heq (laws := laws) (couponOut := couponOut) hu hv hqq ℓ
      rw [fullRowOf_heq W hu hv hqq hℓ]
      have hwa' := (agrees_heq code hr hu hv hqq hℓ _ _).mp hwa
      rw [turnCoords_cap_typed (hd₀ := hd₀) (table₀ := table₀) (TL := TL) (tl := tl) (lo' := lo') q ρ] at hwa'
      have rep := ReadCapRep.congr lo' (letterCapOf lo' hd') (decoAlg P' D') T couponOut hpw.symm
        (readCapsC_rep_out (hF := hF') W couponLetters couponSel hsel caps hbank hleaf hid ks)
      have hτ := den_eq_readCap (X := datumExpansion lo' hd' fun _ _ _ => none) (A := decoAlg P' D')
        (couponOut := couponOut) code hr _ ℓ' (hcons.mp hc) (Or off) hlet hwa' su (eu.trans hu)
      have k := rep ((lineExpr_heq (M := M) hu hv hqq).mp hl) ℓ' h h (hcons.mp hc) rfl σ su hσ (eu.trans hu) (Or off)
        hτ sv (ev.trans hv) col (hsv.trans (houtS _))
      unfold readCapsC at k
      beta_reduce at k
      have hd2 : (decoAlg P' D').den σ = (decoAlg P' D').den (DecoSel.move h⁻¹ (capSegs ks)) := by
        change DecoSel.den P' D' σ = DecoSel.den P' D' (DecoSel.move h⁻¹ (capSegs ks))
        rw [show DecoSel.den P' D' σ = SelWord.move h⁻¹ (DecoSel.den P' D' (Or off)) from hin, hσt,
          DecoSel.den_move]
      rw [hσt] at k
      simp only [hd2, and_true, ↓reduceIte] at k
      change T.Represents (readCapsM lo' (letterCapOf lo' hd') hF' P' D' T couponOut carries leaf
        (fun h' σ' c' => idSelD P' D' T leaf σ' h' c') (capSegKeys (Or off)) h col) _
      rw [hσt, capSegKeys_capSegs]
      exact k
  | .table l s t, _, hE, hq, hwa, hin =>
      obtain ⟨-, hstrip, hshape⟩ := hq
      simp only [CExpr.expandVars, datumExpansion, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e, he', rfl, rfl⟩ := hE
      have hcoord : turnCoords (datumExpansion lo₀ hd₀ table₀) (letterCupOf lo₀ hd₀) ws (.table l s t) =
          readSlots (LiftedLetters.typedImage I ρ e hU) :=
        (turnCoords_table_typed (hd₀ := hd₀) l s t e he').trans (readSlots_typedImage I ρ e hU).symm
      rw [hcoord] at hwa
      have hvals := readVals_of_agrees code hr _ ℓ _ hwa
      by_cases hl' : l = trLabel
      · obtain ⟨i, g, fb, hIr, hpw⟩ := hshape hl'
        have htr : table₀ trLabel (portWordAt ws s) (portWordAt ws t) = some e := hl' ▸ he'
        obtain ⟨Y, N, hpwY, hYQ, hsig, hcapS⟩ := htrans s t e htr ρ hU i fb hpw
        -- the transport read at the node, and the slot of its bounded read
        obtain ⟨hu, hv, hqq⟩ := sigma_word_parts hsig.symm
        obtain ⟨ℓ', hℓ, hcons, houtE⟩ := labels_heq (laws := laws) (couponOut := couponOut) hu hv hqq ℓ
        have hlines := lineExpr_heq (M := M) hu hv hqq
        rw [fullRowOf_heq W hu hv hqq hℓ]
        have hslot : slotSel (cl (trW tr Y N)) (selTurns hr (DecoSel.den P' D' (Or off))) =
            [⟨cl (trW tr Y N), ℓ'.2.2.2.1.2.2.2⟩] :=
          slotSel_transportReadS_of natural Y N hYQ ℓ' _ ((readVals_heq hu hv hqq hℓ).symm.trans hvals)
        have hY : (pw (eraseDecorated P') i (!fb)).dropLast = Y := by rw [hpwY, List.dropLast_concat]
        have hN : lastCur (pw (eraseDecorated P') i (!fb)) = N := by rw [hpwY, lastCur_snoc]
        change T.Represents (if l = trLabel then _ else _) _
        rw [ite_eq_left hl', hIr]
        dsimp only
        unfold trUDS
        rw [hY, hN, hslot]
        dsimp only
        -- the input at the key, and the output: the new current at the slot of the reader, then the moved `Y`
        have hd : DecoSel.den P' D' (.ref i (h⁻¹ * g) (!!fb)) = su := by
          rw [← hσ]
          change _ = DecoSel.den P' D' σ
          rw [hin hl', hIr, Bool.not_not, DecoSel.den_ref, DecoSel.den_ref, D'.move_map_selOf]
        have hcF := hcons.mp hc
        have hFold := forced_transportFoldS_of (laws := laws) (tin := tin) (tout := tout) natural
        have lenY : (foldWord lo tr Y N).length = Y.length := length_foldWord lo tr Y N
        have hmove : (SelWord.move h su).letters = foldWord lo tr Y N ++ [cl N] := by
          rw [SelWord.letters_move, eu.trans hu]
        obtain ⟨sY, m₀, hsu, hsY, hm₀⟩ := selWord_split_last (SelWord.move h su) _ _ hmove
        have lsY : sY.length = Y.length := by rw [← lenY, ← hsY, SelWord.letters, List.length_map]
        have hsvE : sv = ⟨cl (trW tr Y N), ℓ'.2.2.2.1.2.2.2⟩ :: (SelWord.move h su).take Y.length := by
          rw [hsv, houtE, outSel_transportReadS, hsu, outSel_transportFoldS_drop_of couponLetters keeps hFold Y N hYQ
            ℓ'.2.1 hcF.1 sY m₀ hsY hm₀, ← lsY, List.take_left' rfl]
        have hout : (decoAlg P' D').den (trOutD P' D' i (!fb) (h⁻¹ * g) h ⟨cl (trW tr Y N), ℓ'.2.2.2.1.2.2.2⟩) =
            sv := by
          change ⟨cl (trW tr Y N), ℓ'.2.2.2.1.2.2.2⟩ ::
            DecoSel.den P' D' (DecoSel.take P' D' _ (DecoSel.move h (DecoSel.ref i (h⁻¹ * g) (!!fb)))) = sv
          rw [DecoSel.den_take, DecoSel.den_move, hd, hpwY, List.dropLast_concat, hsvE]
        -- the rows of the transport read are those of its fold
        rw [W.fullRowOf_transportReadS Y N ℓ' hcF h su sv (eu.trans hu) (ev.trans hv) (by rw [hsvE]; rfl) col]
        -- the typed letters of `Y`, the dual word read by the program, and the lines along `Y`
        have hlF : LineExpr M (transportFoldS lo cl tr tp tin tout Y N) := (hlines.mp hl).1
        have hio := LineExpr.letters hlF
        obtain ⟨hcw, -, hcq⟩ := sigma_word_parts hcapS
        have hcw' : Y.map lo' ++ (WordNode.dualWord Y).map lo' = foldWord lo tr Y N ++ foldDual lo tr Y N := by
          have e := hcw
          rw [dualWord_dualWord, List.map_append] at e
          exact e
        obtain ⟨hYw, hYd'⟩ := List.append_inj hcw' (by rw [List.length_map, lenY])
        have hYd : (WordNode.dualWord Y).map D'.lo = foldDual lo tr Y N := by
          rw [← hYd']
          exact List.map_congr_left fun x _ => hDlo x
        have hYl : ∀ y ∈ Y, M.isLine (lo' y) := fun y hy =>
          hio.1 _ (List.mem_append_left _ (by rw [← hYw]; exact List.mem_map_of_mem hy))
        have hcapY : ∀ a ∈ WordNode.dualWord Y, LineExpr M (letterCapOf lo' hd' a) := by
          intro a ha
          have ha' : dualLetter a ∈ Y := by
            simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
            obtain ⟨⟨y1, y2⟩, hy, hya⟩ := ha
            rw [← hya]
            simpa [dualLetter] using hy
          have e : dualLetter (dualLetter a) = a := by simp [dualLetter]
          exact e ▸ hcapL _ (hYl _ ha')
        have hcupY : ∀ s ∈ trSteps tr Y N, LineExpr M (cupG s.1 s.2) := fun s hs =>
          hcupL s (hio.1 _ (List.mem_append_left _ (mem_foldWord_of_mem_trSteps lo tr Y N hs)))
        -- the read caps of the segments of the key represent the cap of `Y` against its dual word
        have hks : segWord P' (trCapKeys (trSegs P' D' i (!fb) (h * (h⁻¹ * g)))) = WordNode.dualWord Y := by
          rw [segWord_trCapKeys, segWord_trSegs, hpwY, List.dropLast_concat]
        have hrc := CapRowsRep.transfer hcw hcq (capRowsRep_of_readCapRep (WordNode.dualWord Y)
          ((lineExpr_readCap lo' (letterCapOf lo' hd') _).mpr hcapY)
          (ReadCapRep.congr lo' (letterCapOf lo' hd') (decoAlg P' D') T couponOut hks.symm
            (readCapsC_rep_out (hF := hF') W couponLetters couponSel hsel caps hbank hleaf hid _)))
        have hcapU : LineExpr M (unbendCap lo tr capG Y N) :=
          (lineExpr_of_heq hcw rfl hcq).mp ((lineExpr_wordCap lo' (letterCapOf lo' hd') _).mpr hcapY)
        exact trUD_rep_of_out_on W ML couponLetters hFcupG hFcapG natural cupsG capsG hcapT hdimG hgateE hidE hreadT
          hbank hleaf hDs i (!fb) Y N hpwY hYQ hYd hlF hcupY hcapU (hSB Y N) (h⁻¹ * g) h hrc ℓ'.2.1 hcF.1 su hd
          (eu.trans hu) _ sv hout (ev.trans hv) col
      · change T.Represents (if l = trLabel then _ else _) _
        rw [ite_eq_right hl']
        subst hσ
        unfold kfValT
        rw [he']
        simp only [hU, ↓reduceDIte]
        rw [slotLabels_eq _ (forcedT l hl' hstrip _ _ e he' ρ hU) ℓ _ hc hvals]
        exact EvenTables.evalE_spec_out W couponLetters couponSel hbank hleaf _ ℓ (selT l hl' hstrip _ _ e he' ρ hU)
          hc hl h _ eu sv hsv ev col

variable (hd') in
include hd' in
/-- **The output selected words of the word nodes at the typed datum** (Lemma 14.37 and Section 14) are the output
selections of the typed images, where the oracle values have their letters and shapes: at a
transport the new current at the slot of the bounded read, then the travelling letters at their positions, which the
transport keeps; the travelling letters satisfy `Q`, at which the letter transports are natural. -/
theorem memoHoutS_spec
    (hlo : ∀ x l, lo' (tl x l) = TL.lo l (lo₀ x)) (hmate : ∀ x, TL.σ (lo₀ (dualLetter x)) = (TL.σ (lo₀ x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (lo₀ x) * l) = dualLetter (tl x l))
    (hcup : ∀ ρ a, I.coupon ρ (datumCup R₀ (lo₀ a)) = datumCup R (lo' (tl a ρ)))
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (isStrip : ℕ → Bool)
    (forcedT : ∀ l, l ≠ trLabel → isStrip l = false → ∀ (u v : Word) (e : OExpr R₀.signature (u.map lo₀) (v.map lo₀)),
      table₀ l u v = some e → ∀ (ρ : H) (hU : Expr.Untwisted TL.σ e),
        ForcedR R laws (LiftedLetters.typedImage I ρ e hU))
    {Q : Letter → Prop} (natural : ∀ x, Q x → ∀ N, R.NaturalCoupon laws (tp x N))
    (keeps : TransportKeepsS couponOut lo cl tp)
    (htrans : ∀ (s t : ℕ × Bool) (e : OExpr R₀.signature ((portWordAt ws s).map lo₀) ((portWordAt ws t).map lo₀)),
      table₀ trLabel (portWordAt ws s) (portWordAt ws t) = some e → ∀ (ρ : H) (hU : Expr.Untwisted TL.σ e) (i : ℕ)
        (fb : Bool), pw (eraseDecorated P') i (!fb) =
          typedWordAt TL lo₀ tl (portWordAt ws s) (leftLift TL.σ ((portWordAt ws s).map lo₀) ρ) →
        TransportNodeT lo' hd' P' lo cl tr tp tin tout capG Q i (!fb) ⟨_, _, LiftedLetters.typedImage I ρ e hU⟩)
    (Or Ir : ℕ → DecoSel R R.Perms) :
    ∀ c : CExpr R₀.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (datumExpansion lo₀ hd₀ table₀) ws c = some (E, ps) →
      ∀ (ρ : H) (hU : Expr.Untwisted TL.σ E.2.2)
        (ℓ : Expr.Labels R.Perms R.readerCount (LiftedLetters.typedImage I ρ E.2.2 hU)),
        R.ConsistentNode laws (LiftedLetters.typedImage I ρ E.2.2 hU) ℓ → ∀ off : ℕ,
        TurnLettersT TL lo₀ tl ws lo' P' D' c ρ (Or off) ∧
          OracleShapeT TL lo₀ tl ws P' trLabel isStrip Ir c ρ off (Or off) →
        Agrees code hr (LiftedLetters.typedImage I ρ E.2.2 hU) ℓ
          (turnCoords (datumExpansion lo₀ hd₀ table₀) (letterCupOf lo₀ hd₀) ws c)
          (selTurns hr (DecoSel.den P' D' (Or off))) →
        ∀ (σ : (decoAlg P' D').Sel) (su : SelWord R), (decoAlg P' D').den σ = su →
          su.letters = TL.word E.1 (leftLift TL.σ E.1 ρ) →
          (decoAlg P' D').den (memoHoutS laws TL I lo₀ table₀ ws P' D' couponOut cl tr trLabel hr Or Ir c ρ off σ) =
            outSel couponOut (LiftedLetters.typedImage I ρ E.2.2 hU) ℓ su := by
  intro c hw E ps hE ρ hU ℓ hc off hq hwa σ su hσ eu
  match c, hw, hE, hq, hwa with
  | .identity q, _, hE, _, _ =>
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      exact hσ
  | .cup q, _, hE, hq, hwa =>
      obtain ⟨hlet, -⟩ := hq
      simp only [CExpr.expandVars, datumExpansion, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      obtain ⟨hu, hv, hqq⟩ :=
        sigma_word_parts (typedImage_readCup hlo hmate hdual I hd₀ hd' hcup (portWordAt ws q) ρ hU)
      obtain ⟨ℓ', hℓ, hcons, houtS⟩ := labels_heq (laws := laws) (couponOut := couponOut) hu hv hqq ℓ
      have hwa' := (agrees_heq code hr hu hv hqq hℓ _ _).mp hwa
      rw [turnCoords_cup_typed (table₀ := table₀) (hd' := hd') hlo hmate hdual hcup q ρ hU] at hwa'
      have hsu : su = [] := List.map_eq_nil_iff.mp (eu.trans hu)
      subst hsu
      rw [houtS]
      exact den_eq_readCup (X := datumExpansion lo' hd' fun _ _ _ => none) (A := decoAlg P' D') code hr couponLetters
        _ ℓ' (hcons.mp hc) (Or off) hlet hwa'
  | .cap q, _, hE, _, _ =>
      simp only [CExpr.expandVars, datumExpansion, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      show (decoAlg P' D').den ((decoAlg P' D').lit []) = _
      rw [(decoAlg P' D').den_lit]
      exact (outSel_nil_target couponLetters _ _ su eu).symm
  | .table l s t, _, hE, hq, hwa =>
      obtain ⟨-, hstrip, hshape⟩ := hq
      simp only [CExpr.expandVars, datumExpansion, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e, he', rfl, rfl⟩ := hE
      have hcoord : turnCoords (datumExpansion lo₀ hd₀ table₀) (letterCupOf lo₀ hd₀) ws (.table l s t) =
          readSlots (LiftedLetters.typedImage I ρ e hU) :=
        (turnCoords_table_typed (hd₀ := hd₀) l s t e he').trans (readSlots_typedImage I ρ e hU).symm
      rw [hcoord] at hwa
      have hvals := readVals_of_agrees code hr _ ℓ _ hwa
      by_cases hl' : l = trLabel
      · obtain ⟨i, g, fb, hIr, hpw⟩ := hshape hl'
        have htr : table₀ trLabel (portWordAt ws s) (portWordAt ws t) = some e := hl' ▸ he'
        obtain ⟨Y, N, hpwY, hYQ, hsig, -⟩ := htrans s t e htr ρ hU i fb hpw
        obtain ⟨hu, hv, hqq⟩ := sigma_word_parts hsig.symm
        obtain ⟨ℓ', hℓ, hcons, houtE⟩ := labels_heq (laws := laws) (couponOut := couponOut) hu hv hqq ℓ
        have hslot : slotSel (cl (trW tr Y N)) (selTurns hr (DecoSel.den P' D' (Or off))) =
            [⟨cl (trW tr Y N), ℓ'.2.2.2.1.2.2.2⟩] :=
          slotSel_transportReadS_of natural Y N hYQ ℓ' _ ((readVals_heq hu hv hqq hℓ).symm.trans hvals)
        have hY : (pw (eraseDecorated P') i (!fb)).dropLast = Y := by rw [hpwY, List.dropLast_concat]
        have hN : lastCur (pw (eraseDecorated P') i (!fb)) = N := by rw [hpwY, lastCur_snoc]
        change (decoAlg P' D').den (if l = trLabel then _ else _) = _
        rw [ite_eq_left hl', hIr]
        dsimp only
        rw [hY, hN, den_trOutB, hslot, hσ, houtE, outSel_transportReadS]
        have eu' : su.letters = foldWord lo tr Y N ++ [cl N] := eu.trans hu
        obtain ⟨sY, m, rfl, hsY, hm⟩ := selWord_split_last su _ _ eu'
        have lY : sY.length = Y.length := by
          rw [← length_foldWord lo tr Y N, ← hsY, SelWord.letters, List.length_map]
        rw [outSel_transportFoldS_drop_of couponLetters keeps (forced_transportFoldS_of (laws := laws) (tin := tin)
          (tout := tout) natural) Y N hYQ ℓ'.2.1 (hcons.mp hc).1 sY m hsY hm, ← lY, List.take_left' rfl]
        rfl
      · change (decoAlg P' D').den (if l = trLabel then _ else _) = _
        rw [ite_eq_right hl']
        subst hσ
        unfold kfOutT
        rw [he']
        simp only [hU, ↓reduceDIte]
        rw [slotLabels_eq _ (forcedT l hl' hstrip _ _ e he' ρ hU) ℓ _ hc hvals]
        exact (decoAlg P' D').den_lit _

/-- **Reading the values of the keys, the transport of a key reading the table is the transport of the key.** -/
theorem trULS_evalKeyS (n : ℕ) :
    trULS (d := d) lo' hd' hF' P' D' T couponOut carries leaf cl tr Pt Rd gateE idE n
        (evalKeyS laws (datumExpansion lo' hd' fun _ _ _ => none) lo cl tr tp tin tout P' D' (letterCupOf lo' hd')
          (letterCapOf lo' hd') hF' T couponOut carries leaf letterH lo cl tr tp tin tout) =
      trUDS (d := d) lo' hd' hF' P' D' T couponOut carries leaf cl tr Pt Rd gateE idE := by
  funext i b g τ h col
  unfold trULS trUDS
  rw [trUL_evalKeyS (datumExpansion lo' hd' fun _ _ _ => none) lo cl tr tp tin tout P' D' (letterCupOf lo' hd')
    (letterCapOf lo' hd') hF' T couponOut carries leaf letterH lo cl tr tp tin tout Pt Rd gateE idE n]
  rfl

/-- **Reading the values of the keys, the word handle reading the table is the word handle** at the typed datum, the
rail coupons of the strips read by the same state transport. -/
theorem memoHOTS_evalKeyS (n : ℕ) (Or Ir : ℕ → DecoSel R R.Perms) :
    memoHOTS laws TL I lo₀ table₀ ws lo' hd' hF' P' D' T couponOut carries leaf letterH cl tr trLabel hr Pt Rd gateE idE
        n (evalKeyS laws (datumExpansion lo' hd' fun _ _ _ => none) lo cl tr tp tin tout P' D' (letterCupOf lo' hd')
          (letterCapOf lo' hd') hF' T couponOut carries leaf letterH lo cl tr tp tin tout) Or Ir =
      memoHOS laws TL I lo₀ table₀ ws lo' hd' hF' P' D' T couponOut carries leaf letterH cl tr trLabel hr Pt Rd gateE
        idE Or Ir := by
  funext c ρ off h σ col
  cases c with
  | identity q =>
      exact congrFun (congrFun (congrFun (idSelF_evalKeyS (datumExpansion lo' hd' fun _ _ _ => none) lo cl tr tp tin
        tout P' D' (letterCupOf lo' hd') (letterCapOf lo' hd') hF' T couponOut carries leaf letterH lo cl tr tp tin
        tout n) h) σ) col
  | cup q =>
      exact cupsL_evalKeyS (datumExpansion lo' hd' fun _ _ _ => none) lo cl tr tp tin tout P' D' (letterCupOf lo' hd')
        (letterCapOf lo' hd') hF' T couponOut carries leaf letterH lo cl tr tp tin tout n (cupSegKeys (Or off)) h col
  | cap q =>
      exact capsL_evalKeyS (datumExpansion lo' hd' fun _ _ _ => none) lo cl tr tp tin tout P' D' (letterCupOf lo' hd')
        (letterCapOf lo' hd') hF' T couponOut carries leaf letterH lo cl tr tp tin tout n (capSegKeys (Or off)) h col
  | table l s t =>
      simp only [memoHOTS, memoHOS, trULS_evalKeyS (tp := tp) (tin := tin) (tout := tout) (letterH := letterH) n]
  | _ => rfl

end Rep

end SymPlGH.Evaluation.Odd.Record

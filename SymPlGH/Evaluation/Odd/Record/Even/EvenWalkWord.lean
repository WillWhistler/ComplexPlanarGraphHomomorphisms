module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkKeys
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkDen

/-!
# The memoised word handle at each kind of word node

See Section 12. At a word node the memoised handle reads:
a read cup or read cap the read cup or read cap of the segments of its oracle value at their keys, one key per
segment; a transport the transport with two bounded ends at the key of its decorated input word and the slot of its
turn; an identity the identity along its input; any other table entry (of kind F) its expansion at the slots of its
oracle value (`kfVal`). The output selected words: the oracle value at a read cup, the empty word at a read cap,
the input at an identity, the new current at the slot of the turn followed by the travelling word at a transport, the
strip output at a strip, the output of the expansion (`kfOut`) at the other table entries. The number of turn slots of
a table entry is that of its expansion (`kfTurns`). These are `memoHO_cup` … `memoHout_kf`, `turnLen_kf`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced OExpr Letter Word dualLetter DecoProgram
  DecoNode eraseDecorated portWordAt trW)
open SymPlGH.Record.Direct.CompileProg (NB BB)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The table entries through their expansions -/

section KindF

variable {d : ℕ} (X : CompressedExpansion R.signature) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)

variable (laws) in
/-- **The entry of a table entry through its expansion** at the slots `τ` and the input `su`. -/
def kfVal (l : ℕ) (u v : Word) (τ : List (Fin d)) (h : R.Perms) (su : SelWord R) (col : Fin M.blocks) : T.Entry :=
  match X.table l u v with
  | some e =>
      match slotLabels (laws := laws) e τ with
      | some ℓ => T.evalE couponOut carries leaf e ℓ h su col
      | none => none
  | none => none

variable (laws) in
/-- **The output of a table entry through its expansion** at the slots `τ` and the input `su`, when it is read. -/
def kfOut (l : ℕ) (u v : Word) (τ : List (Fin d)) (su : SelWord R) : Option (SelWord R) :=
  match X.table l u v with
  | some e => (slotLabels (laws := laws) e τ).map fun ℓ => outSel couponOut e ℓ su
  | none => none

/-- **The number of turn slots of a table entry**: the reader slots of its expansion. -/
def kfTurns (l : ℕ) (u v : Word) : ℕ :=
  match X.table l u v with
  | some e => (readSlots e).length
  | none => 0

/-- A tuple whose length differs from the number of reader slots reads no labels. -/
theorem slotLabels_none_of_length {u v : List (Fin R.letters)} (e : OExpr R.signature u v) (τ : List (Fin d))
    (hτ : τ.length ≠ (readSlots e).length) : slotLabels (laws := laws) e τ = none := by
  unfold slotLabels
  split_ifs with hex
  · exfalso
    obtain ⟨ℓ, -, hv⟩ := hex
    apply hτ
    have := congrArg List.length hv
    rw [length_readVals, List.length_map] at this
    exact this.symm
  · rfl

variable (ws : WordProgram) (A : SelAlg R)

/-- The fallback at a table node is the value of the finite table at the port words of its sides. -/
theorem slotFallback_table (l : ℕ) (s t : ℕ × Bool) (τ : List (Fin d)) (h : R.Perms) (σ : A.Sel)
    (col : Fin M.blocks) :
    slotFallback laws X ws A T couponOut carries leaf (.table l s t) τ h σ col =
      kfVal laws X T couponOut carries leaf l (portWordAt ws s) (portWordAt ws t) τ h (A.den σ) col := by
  unfold slotFallback kfVal
  simp only [CExpr.expandVars]
  cases X.table l (portWordAt ws s) (portWordAt ws t) with
  | none => rfl
  | some e =>
      simp only [Option.map_some]
      cases slotLabels (laws := laws) e τ <;> rfl

/-- The output of a table node is the literal of the output of the table entry at the denoted input, when there is
one. -/
theorem slotOut_table (l : ℕ) (s t : ℕ × Bool) (τ : List (Fin d)) (σ : A.Sel) :
    slotOut laws X ws A couponOut (.table l s t) τ σ =
      match kfOut laws X couponOut l (portWordAt ws s) (portWordAt ws t) τ (A.den σ) with
      | some w => A.lit w
      | none => σ := by
  unfold slotOut kfOut
  simp only [CExpr.expandVars]
  cases X.table l (portWordAt ws s) (portWordAt ws t) with
  | none => rfl
  | some e =>
      simp only [Option.map_some]
      cases slotLabels (laws := laws) e τ <;> rfl

end KindF

/-! ## The memoised handle and its outputs at the word nodes -/

section Handle

variable {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (X : CompressedExpansion R.signature) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x])
  (P : DecoProgram) (D : DecoReading R)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] [])
  (hF : ∀ a, Forced R laws (letterCap a)) (T : EvenTables M hsize Λ val)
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
  (Or Ir : ℕ → DecoSel R R.Perms)

/-- The memoised handle at a read cup is the read cup of the segments of its oracle value at their keys. -/
theorem memoHO_cup (q : ℕ × Bool) (off : ℕ) (h : R.Perms) (σ : DecoSel R R.Perms) (col : Fin M.blocks) :
    memoHO laws hr couponOut X cl tr P D letterCup letterCap hF T carries leaf letterH trLabel rr kc tinS
        toutS isStrip Pt Rd gateE idE Or Ir (.cup q) off h σ col =
      readCupsM X.letterOf letterCup P D T couponOut carries leaf letterH (fun h' σ' c' => idSelD P D T leaf σ' h' c')
        (cupSegKeys (Or off)) h col := rfl

/-- The memoised handle at a read cap is the read cap of the segments of its oracle value at their keys. -/
theorem memoHO_cap (q : ℕ × Bool) (off : ℕ) (h : R.Perms) (σ : DecoSel R R.Perms) (col : Fin M.blocks) :
    memoHO laws hr couponOut X cl tr P D letterCup letterCap hF T carries leaf letterH trLabel rr kc tinS
        toutS isStrip Pt Rd gateE idE Or Ir (.cap q) off h σ col =
      readCapsM X.letterOf letterCap hF P D T couponOut carries leaf (fun h' σ' c' => idSelD P D T leaf σ' h' c')
        (capSegKeys (Or off)) h col := rfl

/-- The memoised handle at an identity is the identity along its input. -/
theorem memoHO_id (q : ℕ × Bool) (off : ℕ) (h : R.Perms) (σ : DecoSel R R.Perms) (col : Fin M.blocks) :
    memoHO laws hr couponOut X cl tr P D letterCup letterCap hF T carries leaf letterH trLabel rr kc tinS
        toutS isStrip Pt Rd gateE idE Or Ir (.identity q) off h σ col = idSelD P D T leaf σ h col := rfl

/-- **The memoised handle at a table entry of kind F** is its expansion at the slots of its oracle value. -/
theorem memoHO_kf (l : ℕ) (hl : l ≠ trLabel) (hs : isStrip l = false) (s t : ℕ × Bool) (off : ℕ) (h : R.Perms)
    (σ : DecoSel R R.Perms) (col : Fin M.blocks) :
    memoHO laws hr couponOut X cl tr P D letterCup letterCap hF T carries leaf letterH trLabel rr kc tinS
        toutS isStrip Pt Rd gateE idE Or Ir (.table l s t) off h σ col =
      kfVal laws X T couponOut carries leaf l (portWordAt (eraseDecorated P) s) (portWordAt (eraseDecorated P) t)
        (selTurns hr (DecoSel.den P D (Or off))) h (DecoSel.den P D σ) col := by
  simp only [memoHO, hl, hs, ↓reduceIte, Bool.false_eq_true]
  unfold wordNodeHO
  simp only [wordNodeH]
  simp only [hl, ↓reduceIte]
  exact slotFallback_table X T couponOut carries leaf (eraseDecorated P) (decoAlg P D) l s t _ h σ col

/-- The output of a transport that is not a strip: the new current at the slot of its turn, then the travelling
word. -/
theorem memoHout_tr (hs : isStrip trLabel = false) (s t : ℕ × Bool) (off : ℕ) (σ : DecoSel R R.Perms) :
    memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or (.table trLabel s t) off σ =
      trOutB (decoAlg P D) (cl (trW tr (portWordAt (eraseDecorated P) s).dropLast
        (lastCur (portWordAt (eraseDecorated P) s)))) (portWordAt (eraseDecorated P) s).dropLast.length
        (selTurns hr (DecoSel.den P D (Or off))) σ := by
  simp only [memoHout, stripPort, hs, Bool.false_eq_true, ↓reduceIte, wordNodeOutO, wordNodeOut]
  rfl

/-- The output of a strip. -/
theorem memoHout_strip (l : ℕ) (hs : isStrip l = true) (s t : ℕ × Bool) (off : ℕ) (σ : DecoSel R R.Perms) :
    memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or (.table l s t) off σ =
      stripOutA (decoAlg P D) rr ((portWordAt (eraseDecorated P) t).length / 2) (Or off) := by
  simp only [memoHout, stripPort, hs, ↓reduceIte]

/-- The output of a table entry of kind F. -/
theorem memoHout_kf (l : ℕ) (hl : l ≠ trLabel) (hs : isStrip l = false) (s t : ℕ × Bool) (off : ℕ)
    (σ : DecoSel R R.Perms) :
    memoHout laws hr couponOut X cl tr P D trLabel rr isStrip Or (.table l s t) off σ =
      match kfOut laws X couponOut l (portWordAt (eraseDecorated P) s) (portWordAt (eraseDecorated P) t)
          (selTurns hr (DecoSel.den P D (Or off))) (DecoSel.den P D σ) with
      | some w => DecoSel.lit w
      | none => σ := by
  simp only [memoHout, stripPort, hs, Bool.false_eq_true, ↓reduceIte, wordNodeOutO, wordNodeOut, hl]
  exact slotOut_table X couponOut (eraseDecorated P) (decoAlg P D) l s t _ σ

end Handle

end SymPlGH.Evaluation.Odd.Record.EvenProg

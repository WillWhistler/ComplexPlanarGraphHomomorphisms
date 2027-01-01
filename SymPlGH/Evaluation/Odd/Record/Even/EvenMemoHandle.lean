module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenMemoStrip
public import SymPlGH.Evaluation.Odd.Record.Even.EvenDecoMemoSegs
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalTurnsOracle
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStrandCompat
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalOracle
public import SymPlGH.Evaluation.Odd.Record.TransportDeco
public import SymPlGH.Evaluation.Odd.Record.TransportWordNode

/-!
# The memoised word handle of the even evaluator

Lemma 14.37.

The evaluator `evalO` over the decorated word program `P` (selected words `decoAlg P D`) reads its word nodes through
`memoHO`:
* an identity along its input term (`idSelD`);
* a read cup at the keys of the segments of its oracle value `cupSegs ks`, one key per segment (`readCupsM`);
* a read cap at the keys of the segments of its oracle value `capSegs ks`, at the twist (`readCapsM`);
* a transport at the key of its decorated input word `ref i g fwd`, moved back by the twist, and the selected letter
  of the bounded read at its oracle value, with two bounded ends (`trUD`);
* a strip at the key of its oracle value `cupSel (j, b) g` (`stripM`), with output `stripOutA` of the oracle value;
* any other table entry (kind (F), of bounded size) through its expansion at the slots of its oracle value
  (`wordNodeHO`).

The oracle values have these shapes (`OracleShape`, and `StripShape` at the strips, part of the condition on the
oracle values), and the inputs of the read caps and transports are the oracle
words moved back by the twist (`InputC`). Under these conditions `memoHO` represents the full rows of the word nodes
(`memoHO_rep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced ForcedR OExpr Letter Word readsOn readsSlots
  wordCup wordCap readCup readCap dualLetter portWordAt cupRep capRep DecoProgram eraseDecorated trW transportFold
  transportFoldS foldWord foldDual foldWord_const foldDual_const length_foldWord)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Defs

variable (P : DecoProgram) (trLabel : ℕ)

variable (D : DecoReading R)

end Defs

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
  (rr : Fin R.letters) (k : Letter → Fin R.signature.coupons)
  (tinS : ∀ x M, R.signature.input ((fun z _ => k z : Letter → ℕ → Fin R.signature.coupons) x M) = [X.letterOf x, rr])
  (toutS : ∀ x M, R.signature.output ((fun z _ => k z : Letter → ℕ → Fin R.signature.coupons) x M) = [rr, X.letterOf x])
  (isStrip : ℕ → Bool)
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt T) (gateE : Letter → ℕ → R.Perms → Pt.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → Pt.Entry)

variable (laws) in
/-- **The memoised word handle** (Lemma 14.37): identities along their input, read cups, read
caps, transports and strips at the keys of their oracle words, a transport also at the selected letter of its bounded
read, the other table entries through their expansions. -/
def memoHO (Or Ir : ℕ → DecoSel R R.Perms) (c : CExpr R.signature) (off : ℕ) (h : R.Perms) (σ : (decoAlg P D).Sel)
    (col : Fin M.blocks) : T.Entry :=
  match c with
  | .identity _ => idSelD P D T leaf σ h col
  | .cup _ => readCupsM X.letterOf letterCup P D T couponOut carries leaf letterH
      (fun h' σ' c' => idSelD P D T leaf σ' h' c') (cupSegKeys (Or off)) h col
  | .cap _ => readCapsM X.letterOf letterCap hF P D T couponOut carries leaf
      (fun h' σ' c' => idSelD P D T leaf σ' h' c') (capSegKeys (Or off)) h col
  | .table l s t =>
      if l = trLabel then
        match Ir off, slotSel (cl (trW tr (portWordAt (eraseDecorated P) s).dropLast
            (lastCur (portWordAt (eraseDecorated P) s)))) (selTurns hr (DecoSel.den P D (Or off))) with
        | .ref i g fb, [m] => trUD X.letterOf letterCap hF tr Pt T Rd P D gateE idE couponOut carries leaf
            i (!fb) (h⁻¹ * g) h m col
        | _, _ => none
      else if isStrip l then
        match Or off with
        | .cat (.ref j g fb) _ => stripM laws X letterCup rr k tinS toutS P D T couponOut carries leaf letterH
            (fun h' σ' c' => idSelD P D T leaf σ' h' c') j (!fb) g h col
        | _ => none
      else wordNodeHO laws hr couponOut X (eraseDecorated P) letterCup letterCap hF (decoAlg P D) T carries leaf letterH
        trLabel (trBF X.letterOf cl tr letterCap hF Pt T Rd (decoAlg P D) gateE idE couponOut carries leaf
          (eraseDecorated P)) (.table l s t) (Or off) h σ col
  | _ => none

variable (laws) in
/-- **The output selected words of the word nodes** at the oracle values: at a strip `stripOutA` of its oracle
value. -/
def memoHout (Or : ℕ → DecoSel R R.Perms) (c : CExpr R.signature) (off : ℕ) (σ : (decoAlg P D).Sel) :
    (decoAlg P D).Sel :=
  match stripPort isStrip c with
  | some t => stripOutA (decoAlg P D) rr ((portWordAt (eraseDecorated P) t).length / 2) (Or off)
  | none => wordNodeOutO laws hr couponOut X cl tr (eraseDecorated P) (decoAlg P D) trLabel c (Or off) σ

end Handle

section Rep

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {X : CompressedExpansion R.signature} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x]}
  {P : DecoProgram} {D : DecoReading R}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {hF : ∀ a, Forced R laws (letterCap a)} {T : EvenTables M hsize Λ val}
  {carries : Fin R.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry}
  {letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry} {trLabel : ℕ}
  {rr : Fin R.letters} {k : Letter → Fin R.signature.coupons}
  {tinS : ∀ x M, R.signature.input ((fun z _ => k z : Letter → ℕ → Fin R.signature.coupons) x M) = [X.letterOf x, rr]}
  {toutS : ∀ x M, R.signature.output ((fun z _ => k z : Letter → ℕ → Fin R.signature.coupons) x M) = [rr, X.letterOf x]}
  {isStrip : ℕ → Bool}
  {Pt : ProbeTables M hsize Λ val} {Rd : ReadTables Pt T} {gateE : Letter → ℕ → R.Perms → Pt.LEntry}
  {idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → Pt.Entry}

end Rep

end SymPlGH.Evaluation.Odd.Record

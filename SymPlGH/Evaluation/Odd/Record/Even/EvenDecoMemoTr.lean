module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenDecoMemo
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalTransport

/-!
# The transports over the decorated program, by their memoisation keys

Section 14 (the transport of a current through a word) and Lemma 14.37 (a handle is computed with
memoisation by node, orientation, finite gate data and the accumulated member of `G`).

The transport of a current `N` through the port word `(i, b)` reads the decorated word of the port under an
accumulated member `g`, followed by the selected letter `cs` of the current (`trIn`). It is a function of the key
`(i, b, N, g, cs)`, the twist and the column (`trHM`): at a concatenation the transport step calls the key of the second
part with the same data and the key of the first part with the running current, the accumulated member multiplied by
the twist and the current's letter carried (`nextCur`); a decoration composes into `g`. The specification
(`trHC_rep`) is the representation of the transport (`TrRep`), through the handle reading a key at its input and the
fold elsewhere.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (DecoProgram DecoNode DecoLetter DecoWord Letter Word WordProgram OExpr Forced
  dualLetter portWordAt eraseDecorated trW transportFold)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-- **The input of a transport through a port**: the decorated word of the port, then the selected letter of the
current. -/
def trIn (i : ℕ) (b : Bool) (g : R.Perms) (cs : Σ a : Fin R.letters, Fin (R.readerCount a)) : DecoSel R R.Perms :=
  .cat (.ref i g (!b)) (.lit [cs])

/-- **The selected letter of the running current** after a transport: the current's letter moved by the twist and
carried to the new current. -/
def nextCur (c : Fin R.letters) (h : R.Perms) (cs : Σ a : Fin R.letters, Fin (R.readerCount a)) :
    Σ a : Fin R.letters, Fin (R.readerCount a) :=
  curSel c ⟨cs.1, R.readerAct h cs.1 cs.2⟩

section Defs

variable (lo : Letter → Fin R.letters) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo x])
  (P : DecoProgram) (D : DecoReading R) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (idF : R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)

variable (laws) in
/-- **The transport of a current through a port by its key** `(i, b, N, g, cs)` (Lemma 14.37). -/
def trHM (i : ℕ) (b : Bool) (N : ℕ) (g : R.Perms) (cs : Σ a : Fin R.letters, Fin (R.readerCount a)) (h : R.Perms)
    (col : Fin M.blocks) : T.Entry :=
  match P.node i with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            trStep cl (decoAlg P D) T (P.len r) (P.len l) (trW tr (pw (eraseDecorated P) l true) N) idF idF
              (fun h' _ c' => trHM r true (trW tr (pw (eraseDecorated P) l true) N) (h * g)
                (nextCur (cl (trW tr (pw (eraseDecorated P) l true) N)) h cs) h' c')
              (fun h' _ c' => trHM l true N g cs h' c') h (trIn i true g cs) col
          else
            trStep cl (decoAlg P D) T (P.len l) (P.len r) (trW tr (pw (eraseDecorated P) r false) N) idF idF
              (fun h' _ c' => trHM l false (trW tr (pw (eraseDecorated P) r false) N) (h * g)
                (nextCur (cl (trW tr (pw (eraseDecorated P) r false) N)) h cs) h' c')
              (fun h' _ c' => trHM r false N g cs h' c') h (trIn i false g cs) col
        else trHM l b N g cs h col
      else if _hr : r < i then trHM r b N g cs h col
      else trFallback laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) i b) N h
        (trIn i b g cs) col
  | .dual j =>
      if _hj : j < i then trHM j (!b) N g cs h col
      else trFallback laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) i b) N h
        (trIn i b g cs) col
  | .deco k j =>
      if _hj : j < i then trHM j b N (g * D.decoVal k) cs h col
      else trFallback laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) i b) N h
        (trIn i b g cs) col
  | _ => trFallback laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) i b) N h
      (trIn i b g cs) col
termination_by i
decreasing_by all_goals assumption

end Defs

section Inputs

variable {P : DecoProgram} (D : DecoReading R)

end Inputs

section Spec

variable {lo : Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo x]}
  {P : DecoProgram} {D : DecoReading R} {T : EvenTables M hsize Λ val}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry}
  {idF : R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry}

end Spec

/-! ## The transport of the last letter of a port through the rest -/

/-- The selected last letter of the decorated word of a node. -/
def lastSel (P : DecoProgram) (D : DecoReading R) (j : ℕ) (g : R.Perms) (b : Bool) :
    Option (Σ a : Fin R.letters, Fin (R.readerCount a)) :=
  (DecoSel.den P D (.ref j g b)).getLast?

section DefsT

variable (lo : Letter → Fin R.letters) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo x])
  (P : DecoProgram) (D : DecoReading R) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (idF : R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)

variable (laws) in
/-- **The transport of the last letter of a port through the rest, by its key** `(i, b, g)` (Lemma 14.37): its
input is the decorated word of the port under `g`. -/
def trTM (i : ℕ) (b : Bool) (g h : R.Perms) (col : Fin M.blocks) : T.Entry :=
  match P.node i with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            if P.len l = 0 then trTM r true g h col
            else
              match lastSel P D l g false with
              | some cs =>
                  trStep cl (decoAlg P D) T (P.len r) (pw (eraseDecorated P) l true).dropLast.length
                    (trW tr (pw (eraseDecorated P) l true).dropLast (lastCur (pw (eraseDecorated P) l true))) idF idF
                    (fun h' _ c' => trHM laws lo cl tr tp tin tout P D T couponOut carries leaf idF r true
                      (trW tr (pw (eraseDecorated P) l true).dropLast (lastCur (pw (eraseDecorated P) l true))) (h * g)
                      (nextCur (cl (trW tr (pw (eraseDecorated P) l true).dropLast
                        (lastCur (pw (eraseDecorated P) l true)))) h cs) h' c')
                    (fun h' _ c' => trTM l true g h' c') h (.ref i g false) col
              | none => none
          else
            if P.len r = 0 then trTM l false g h col
            else
              match lastSel P D r g true with
              | some cs =>
                  trStep cl (decoAlg P D) T (P.len l) (pw (eraseDecorated P) r false).dropLast.length
                    (trW tr (pw (eraseDecorated P) r false).dropLast (lastCur (pw (eraseDecorated P) r false))) idF idF
                    (fun h' _ c' => trHM laws lo cl tr tp tin tout P D T couponOut carries leaf idF l false
                      (trW tr (pw (eraseDecorated P) r false).dropLast
                          (lastCur (pw (eraseDecorated P) r false))) (h * g)
                      (nextCur (cl (trW tr (pw (eraseDecorated P) r false).dropLast
                        (lastCur (pw (eraseDecorated P) r false)))) h cs) h' c')
                    (fun h' _ c' => trTM r false g h' c') h (.ref i g true) col
              | none => none
        else trTM l b g h col
      else if _hr : r < i then trTM r b g h col
      else trFallback laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
          (pw (eraseDecorated P) i b).dropLast
        (lastCur (pw (eraseDecorated P) i b)) h (.ref i g (!b)) col
  | .dual j =>
      if _hj : j < i then trTM j (!b) g h col
      else trFallback laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
          (pw (eraseDecorated P) i b).dropLast
        (lastCur (pw (eraseDecorated P) i b)) h (.ref i g (!b)) col
  | .deco k j =>
      if _hj : j < i then trTM j b (g * D.decoVal k) h col
      else trFallback laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
          (pw (eraseDecorated P) i b).dropLast
        (lastCur (pw (eraseDecorated P) i b)) h (.ref i g (!b)) col
  | _ => trFallback laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
      (pw (eraseDecorated P) i b).dropLast
      (lastCur (pw (eraseDecorated P) i b)) h (.ref i g (!b)) col
termination_by i
decreasing_by all_goals assumption

end DefsT

section InputsT

variable {P : DecoProgram} (D : DecoReading R)

end InputsT

section SpecT

variable {lo : Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo x]}
  {P : DecoProgram} {D : DecoReading R} {T : EvenTables M hsize Λ val}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry}
  {idF : R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry}

end SpecT

end SymPlGH.Evaluation.Odd.Record

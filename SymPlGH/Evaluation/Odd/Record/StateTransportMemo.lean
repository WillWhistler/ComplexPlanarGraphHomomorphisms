module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenDecoMemoTr
public import SymPlGH.Evaluation.Odd.Record.StateTransportHandle
public import SymPlGH.Even.Direct.StateTransportTypedHandle

/-!
# The transports read relative to the current over the decorated program, by their keys

Lemmas 14.13, 14.34, 14.37, 13.25 and 14.36.

The transports by their keys over a decorated program (`EvenDecoMemoTr`), for a letter map that reads the current to
the right of the letter, the state:

* `trHMS`: the transport of a state through a port by its key `(i, b, N, g, cs)`;
* `trTMS`: the transport of the last letter of a port, its state, through the rest by its key `(i, b, g)`;
* at a letter map ignoring the current these are the transports `trHM`, `trTM` (`trHMS_const`, `trTMS_const`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (DecoProgram Letter eraseDecorated trW)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The transport of a state through a port -/

section DefsH

variable (lo : ℕ → Letter → Fin R.letters) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x])
  (P : DecoProgram) (D : DecoReading R) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (idF : R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)

variable (laws) in
/-- **The transport of a state through a port by its key** `(i, b, N, g, cs)` (Lemmas 14.13 and 14.34), the letters read
relative to the state. -/
def trHMS (i : ℕ) (b : Bool) (N : ℕ) (g : R.Perms) (cs : Σ a : Fin R.letters, Fin (R.readerCount a)) (h : R.Perms)
    (col : Fin M.blocks) : T.Entry :=
  match P.node i with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            trStep cl (decoAlg P D) T (P.len r) (P.len l) (trW tr (pw (eraseDecorated P) l true) N) idF idF
              (fun h' _ c' => trHMS r true (trW tr (pw (eraseDecorated P) l true) N) (h * g)
                (nextCur (cl (trW tr (pw (eraseDecorated P) l true) N)) h cs) h' c')
              (fun h' _ c' => trHMS l true N g cs h' c') h (trIn i true g cs) col
          else
            trStep cl (decoAlg P D) T (P.len l) (P.len r) (trW tr (pw (eraseDecorated P) r false) N) idF idF
              (fun h' _ c' => trHMS l false (trW tr (pw (eraseDecorated P) r false) N) (h * g)
                (nextCur (cl (trW tr (pw (eraseDecorated P) r false) N)) h cs) h' c')
              (fun h' _ c' => trHMS r false N g cs h' c') h (trIn i false g cs) col
        else trHMS l b N g cs h col
      else if _hr : r < i then trHMS r b N g cs h col
      else trFallbackS laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) i b) N h
        (trIn i b g cs) col
  | .dual j =>
      if _hj : j < i then trHMS j (!b) N g cs h col
      else trFallbackS laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) i b) N h
        (trIn i b g cs) col
  | .deco k j =>
      if _hj : j < i then trHMS j b N (g * D.decoVal k) cs h col
      else trFallbackS laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) i b) N h
        (trIn i b g cs) col
  | _ => trFallbackS laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) i b) N h
      (trIn i b g cs) col
termination_by i
decreasing_by all_goals assumption

end DefsH

/-! ## The transport of the last letter of a port, its state, through the rest -/

section DefsT

variable (lo : ℕ → Letter → Fin R.letters) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x])
  (P : DecoProgram) (D : DecoReading R) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (idF : R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)

variable (laws) in
/-- **The transport of the last letter of a port, its state, through the rest, by its key**
`(i, b, g)` (Lemmas 14.13 and 14.34): its input is the decorated word of the port under `g`, the
letters read relative to the state. -/
def trTMS (i : ℕ) (b : Bool) (g h : R.Perms) (col : Fin M.blocks) : T.Entry :=
  match P.node i with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            if P.len l = 0 then trTMS r true g h col
            else
              match lastSel P D l g false with
              | some cs =>
                  trStep cl (decoAlg P D) T (P.len r) (pw (eraseDecorated P) l true).dropLast.length
                    (trW tr (pw (eraseDecorated P) l true).dropLast (lastCur (pw (eraseDecorated P) l true))) idF idF
                    (fun h' _ c' => trHMS laws lo cl tr tp tin tout P D T couponOut carries leaf idF r true
                      (trW tr (pw (eraseDecorated P) l true).dropLast (lastCur (pw (eraseDecorated P) l true))) (h * g)
                      (nextCur (cl (trW tr (pw (eraseDecorated P) l true).dropLast
                        (lastCur (pw (eraseDecorated P) l true)))) h cs) h' c')
                    (fun h' _ c' => trTMS l true g h' c') h (.ref i g false) col
              | none => none
          else
            if P.len r = 0 then trTMS l false g h col
            else
              match lastSel P D r g true with
              | some cs =>
                  trStep cl (decoAlg P D) T (P.len l) (pw (eraseDecorated P) r false).dropLast.length
                    (trW tr (pw (eraseDecorated P) r false).dropLast (lastCur (pw (eraseDecorated P) r false))) idF idF
                    (fun h' _ c' => trHMS laws lo cl tr tp tin tout P D T couponOut carries leaf idF l false
                      (trW tr (pw (eraseDecorated P) r false).dropLast (lastCur (pw (eraseDecorated P) r false)))
                      (h * g) (nextCur (cl (trW tr (pw (eraseDecorated P) r false).dropLast
                        (lastCur (pw (eraseDecorated P) r false)))) h cs) h' c')
                    (fun h' _ c' => trTMS r false g h' c') h (.ref i g true) col
              | none => none
        else trTMS l b g h col
      else if _hr : r < i then trTMS r b g h col
      else trFallbackS laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
        (pw (eraseDecorated P) i b).dropLast (lastCur (pw (eraseDecorated P) i b)) h (.ref i g (!b)) col
  | .dual j =>
      if _hj : j < i then trTMS j (!b) g h col
      else trFallbackS laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
        (pw (eraseDecorated P) i b).dropLast (lastCur (pw (eraseDecorated P) i b)) h (.ref i g (!b)) col
  | .deco k j =>
      if _hj : j < i then trTMS j b (g * D.decoVal k) h col
      else trFallbackS laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
        (pw (eraseDecorated P) i b).dropLast (lastCur (pw (eraseDecorated P) i b)) h (.ref i g (!b)) col
  | _ => trFallbackS laws lo cl tr tp tin tout (decoAlg P D) T couponOut carries leaf
      (pw (eraseDecorated P) i b).dropLast (lastCur (pw (eraseDecorated P) i b)) h (.ref i g (!b)) col
termination_by i
decreasing_by all_goals assumption

end DefsT

/-! ## At a letter map ignoring the current -/

section Const

variable (lo₀ : Letter → Fin R.letters) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo₀ x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo₀ x])
  (P : DecoProgram) (D : DecoReading R) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (idF : R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)

end Const

end SymPlGH.Evaluation.Odd.Record

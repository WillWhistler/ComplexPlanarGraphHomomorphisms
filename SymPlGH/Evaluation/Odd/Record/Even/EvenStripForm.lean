module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeRows
public import SymPlGH.Evaluation.Odd.Record.CupWordTerm
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadCupSplit

/-!
# Word subdivisions on enlarged ports: the nested form of the letter updates

Lemma 14.37 (the one-letter strip step
`T := (I_(L') ⊗ t ⊗ I_(Lᵛ)) (D ⊗ I_(Lᵛ)) (I_P ⊗ coev_L) : P → L' Y Lᵛ`; up to the genuine
orientations every word subdivision is the composite of these steps over the
letters of `W` by the ordered passage rule and the nested cups of the word; at a word subdivision the enlarged map is
this step with `t` replaced by its enlargement and `D` by `D` composed with the inverse passage `r_L^(-1)` of the rail
through `L` and the mate of `r_(L')` through `L'ᵛ`).

A word subdivision on the word `W` around an enlarged child is written with the one-letter gates
`gate a P : portW P → [a'] (portW P') [aᵛ]` (`a' = far a`, `aᵛ = dualL a`, `P' = nextPort a P`). The letters of `W`
and the ports are of any types: a port `P` has the word `portW P`. The word subdivisions of an island core have letters
of the datum and ports that are words (`portW = id`); the bent transport of a current has letters of the program and
ports that are currents (Lemma 14.37).

* `gateFold W P`: the gate of the whole word, the one-letter gates nested over the letters;
* `outerIds W P C`: the identities of the outer words around a map `C` of the inner port, nested over the letters;
* `nestStrip W P C`: the nested subdivision, `(1_(a') ⊗ nestStrip W P' C ⊗ 1_(aᵛ)) ∘ gate a P`, read letter by letter.

`outerO_gateFoldO` proves that the gate of the word followed by the outer identities around the child is the nested
subdivision, as opened maps. The only rule used is that composing two maps placed between the same identities places
their composite there (`ocomp_sandwich`, from `RecordDatum.sandwich_mul`). No twist passes a map other than an identity.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {α π : Type}

open RecordDatum

namespace RecordDatum

variable (laws : R.Laws)

end RecordDatum

section Words

variable (far dualL : α → Fin R.letters) (nextPort : α → π → π)

/-- **The output word of a word subdivision** on the word `W` at the port `P` around the inner output `Y`. -/
def stripOut : List α → π → List (Fin R.letters) → List (Fin R.letters)
  | [], _, Y => Y
  | a :: W, P, Y => [far a] ++ (stripOut W (nextPort a P) Y ++ [dualL a])

/-- **The inner port** of a word subdivision on the word `W` at the port `P`. -/
def innerPort : List α → π → π
  | [], P => P
  | a :: W, P => innerPort W (nextPort a P)

/-- The output word of a word subdivision of `W` around `Y` is the far letters of `W`, then `Y`, then the reversed
dual letters of `W`. -/
theorem stripOut_eq : ∀ (W : List α) (P : π) (Y : List (Fin R.letters)),
    stripOut far dualL nextPort W P Y = W.map far ++ (Y ++ (W.map dualL).reverse)
  | [], _, Y => by simp [stripOut]
  | a :: W, P, Y => by
      simp only [stripOut, stripOut_eq W (nextPort a P) Y, List.map_cons, List.reverse_cons, List.cons_append,
        List.nil_append, List.append_assoc]

end Words

section Exprs

variable (far dualL : α → Fin R.letters) (nextPort : α → π → π) {portW : π → List (Fin R.letters)}
  (gate : ∀ (a : α) (P : π), Expr R.signature (portW P) ([far a] ++ (portW (nextPort a P) ++ [dualL a])))

/-- **The gate of a word subdivision**: the one-letter gates nested over the letters of the word. -/
def gateFold : (W : List α) → (P : π) →
    Expr R.signature (portW P) (stripOut far dualL nextPort W P (portW (innerPort nextPort W P)))
  | [], P => Expr.id (portW P)
  | a :: W, P => Expr.comp (gate a P)
      (Expr.tensor (Expr.id [far a]) (Expr.tensor (gateFold W (nextPort a P)) (Expr.id [dualL a])))

/-- **The nested word subdivision** around a map `C` of the inner port (Lemma 14.37, letter by letter). -/
def nestStrip : (W : List α) → (P : π) → {Y : List (Fin R.letters)} →
    Expr R.signature (portW (innerPort nextPort W P)) Y → Expr R.signature (portW P) (stripOut far dualL nextPort W P Y)
  | [], _, _, C => C
  | a :: W, P, _, C => Expr.comp (gate a P)
      (Expr.tensor (Expr.id [far a]) (Expr.tensor (nestStrip W (nextPort a P) C) (Expr.id [dualL a])))

end Exprs

section Opened

variable (laws : R.Laws) (far dualL : α → Fin R.letters) (nextPort : α → π → π) {portW : π → List (Fin R.letters)}
  (GT : ∀ (a : α) (P : π), R.OMap (portW P) ([far a] ++ (portW (nextPort a P) ++ [dualL a])))

/-- The identities of the outer words around an opened map of the inner port. -/
def outerO : (W : List α) → (P : π) → {Z Y : List (Fin R.letters)} → R.OMap Z Y →
    R.OMap (stripOut far dualL nextPort W P Z) (stripOut far dualL nextPort W P Y)
  | [], _, _, _, X => X
  | a :: W, P, _, _, X => otensor laws (oid laws [far a]) (otensor laws (outerO W (nextPort a P) X) (oid laws [dualL a]))

end Opened

section Terms

variable (laws : R.Laws) (far dualL : α → Fin R.letters) (nextPort : α → π → π) {portW : π → List (Fin R.letters)}
  (gate : ∀ (a : α) (P : π), Expr R.signature (portW P) ([far a] ++ (portW (nextPort a P) ++ [dualL a])))
  (GT : ∀ (a : α) (P : π), R.OMap (portW P) ([far a] ++ (portW (nextPort a P) ++ [dualL a])))

/-- The labels of the child inside the labels of a nested word subdivision. -/
def nestCLab : ∀ (W : List α) (P : π) {Y : List (Fin R.letters)}
    (C : Expr R.signature (portW (innerPort nextPort W P)) Y),
    Expr.Labels R.Perms R.readerCount (nestStrip far dualL nextPort gate W P C) →
      Expr.Labels R.Perms R.readerCount C
  | [], _, _, _, ℓ => ℓ
  | a :: W, P, _, C, ℓ => nestCLab W (nextPort a P) C ℓ.2.2.2.2.2.1

end Terms

end SymPlGH.Evaluation.Odd.Record

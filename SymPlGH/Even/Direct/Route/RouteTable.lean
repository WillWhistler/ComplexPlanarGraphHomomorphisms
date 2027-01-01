module

public import SymPlGH.Even.Direct.Route.RouteIndices
public import SymPlGH.Even.Direct.Route.RouteTransports
public import SymPlGH.Even.Direct.RailCopyOn
public import SymPlGH.Even.Direct.PhysicalEntries
public import SymPlGH.Even.Direct.Even.EvenRouteCompile
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalWordNodes

/-!
# The list-`1` table of the route

Lemma 14.34 (gates, passages, transports and junctions carry the list `1`), Section 14 (the transports and the strips)
and Theorem 14.1 (COPY of the rails).

Over the datum of the route, the list-`1` table (`routeTable`) has, at the transport label, the transport reads: the
folds of the letter transports, then the bounded read of the new current (`transportTableAt`, Lemma 14.37), at the
travelling words of old letters whose running currents are currents of the key data off the rails
(`TransportGuard` at `RouteKeyData.transportRail`: a transport moves currents (Section 14), and the
transport keys whose second key is no current are discarded
(Lemma 14.24)); at the COPY
label, from the empty word to a word of rail letters, the COPY fold of the datum (`copyAt`); at the two strip labels,
given strip entries. Its transport entries are those the evaluator reads (`routeTable_transport`,
`routeTable_transportTable`), and every entry is forced up to its reader layers (`routeTable_forcedR`) when the letter
transports, the COPY coupons of the rail letters and the strip entries are.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ}

namespace RouteCoupons

variable {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K) (nodup : κ.names.Nodup)

/-- The letter transports of the route as coupons of the signature. -/
def tp (x : Letter) (M : ℕ) : Fin (C.datum f conj).signature.coupons := C.tableCoupon f conj (H.transIdx x M)

/-- The inputs of a transport coupon are its letter and the current. -/
theorem tp_input (x : Letter) (M : ℕ) :
    (C.datum f conj).signature.input (H.tp f conj x M) = [C.lo x, C.lo (M, false)] :=
  H.transIdx_input x M

/-- The outputs of a transport coupon are the transported current and the letter. -/
theorem tp_output (x : Letter) (M : ℕ) :
    (C.datum f conj).signature.output (H.tp f conj x M) = [C.lo (routeTr κ x M, false), C.lo x] :=
  H.transIdx_output x M

/-- The letter transport of a letter and a current is that of their canonical letter and name. -/
theorem tp_canon (x : Letter) (M : ℕ) :
    H.tp f conj x M = H.tp f conj (canonLetter κ.names x) (canonName κ.names M) := by
  simp only [tp, transIdx, canonLetter_idem C.names_pos, canonName_idem C.names_pos]

/-- The transport fold of the route. -/
abbrev fold (X : Word) (M : ℕ) :=
  transportFold C.lo (fun M => C.lo (M, false)) (routeTr κ) (H.tp f conj) (H.tp_input f conj) (H.tp_output f conj) X M

/-- The transport read of the route (Lemma 14.37): the fold, then the bounded read of the new current. -/
abbrev trRead (X : Word) (M : ℕ) :=
  transportRead C.lo (fun M => C.lo (M, false)) (routeTr κ) (H.tp f conj) (H.tp_input f conj) (H.tp_output f conj) X M

/-- A datum letter is a rail letter of the name `A`. -/
def IsRailOn (A : ℕ) (j : Fin (2 * κ.names.length)) : Prop :=
  IsRail (κ := κ) j ∧ (nameLetterOf (κ := κ) j).1 = A

/-- **COPY of the datum on a word of rail letters of one strand** (Section 14): the COPY fold of the unit states
and duplications of the rail letters of the name `A`, coupons of the datum read at their output. -/
def copyRoute (A : ℕ) (W : List (Fin (C.datum f conj).letters)) (hW : ∀ j ∈ W, IsRailOn (κ := κ) A j) :
    SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature [] W :=
  copyFoldOn (IsRailOn (κ := κ) A)
    (fun j hj => couponRead (C.tableCoupon f conj (H.oneIdx j hj.1)) (H.oneIdx_input (f := f) (conj := conj) j hj.1)
      (H.oneIdx_output (f := f) (conj := conj) nodup j hj.1))
    (fun j j' hj hj' => couponRead (C.tableCoupon f conj (H.dupIdx j j' hj.1 hj'.1 (hj'.2.trans hj.2.symm)))
      (H.dupIdx_input (f := f) (conj := conj) nodup j j' hj.1 hj'.1 (hj'.2.trans hj.2.symm))
      (H.dupIdx_output (f := f) (conj := conj) nodup j j' hj.1 hj'.1 (hj'.2.trans hj.2.symm))) W hW

variable {f conj} in
/-- The name of the first letter of a word. -/
def railName (v : Word) : ℕ := (v.head?.map fun a => (nameLetterOf (κ := κ) (C.lo a)).1).getD 0

omit [StarRing L.K] in
/-- Rail letters of one name map to rail datum letters of that name. -/
theorem isRail_map {v : Word}
    (h : ∀ a ∈ v, nameLetterOf (κ := κ) (C.lo a) ∈ κ.railLetters ∧
      (nameLetterOf (κ := κ) (C.lo a)).1 = railName (C := C) v) :
    ∀ j ∈ v.map C.lo, IsRailOn (κ := κ) (railName (C := C) v) j := by
  intro j hj
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
  exact h a ha

/-- **COPY of the datum at a list-`1` entry** (Theorem 14.1): from the empty word to a word of rail letters. -/
def copyAt (rail : Letter → Bool) (u v : Word) :
    Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)) :=
  if h : u = [] ∧ v.all rail = true ∧ ∀ a ∈ v, nameLetterOf (κ := κ) (C.lo a) ∈ κ.railLetters ∧
      (nameLetterOf (κ := κ) (C.lo a)).1 = railName (C := C) v then
    some (castSource (by rw [h.1]; rfl) (H.copyRoute f conj nodup _ (v.map C.lo) (isRail_map h.2.2)))
  else none

/-- **The list-`1` table of the route** (Lemma 14.34): the transport folds at the transport label on the words guarded
at the currents of the key data off the rails, COPY of rail words at the COPY label, the strip entries at the strip
labels. -/
def routeTable (rail : Letter → Bool) (transportLabel : ℕ)
    (stripAt : Bool → (u v : Word) →
      Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
    (l : ℕ) (u v : Word) :
    Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)) :=
  if l = transportLabel then transportTableAt C.lo (routeTr κ) T.oldLetters (κ.transportRail rail) (H.tp f conj)
    (H.tp_input f conj) (H.tp_output f conj) u v
  else if l = T.L.copy then H.copyAt f conj nodup rail u v
  else if l = T.strip false then stripAt false u v
  else if l = T.strip true then stripAt true u v
  else none

variable (rail : Letter → Bool) (transportLabel : ℕ)
  (stripAt : Bool → (u v : Word) →
    Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))

/-- **The transport entry at the shape of a guarded word** (for Lemma 14.13): the transport read. -/
theorem routeTable_transport (X : Word) (M : ℕ)
    (hg : TransportGuard (routeTr κ) T.oldLetters (κ.transportRail rail) X M) :
    H.routeTable f conj nodup rail transportLabel stripAt transportLabel (X ++ [(M, false)])
      ((trW (routeTr κ) X M, false) :: X) = some (castSource List.map_append.symm (H.trRead f conj X M)) := by
  simp only [routeTable, ↓reduceIte]
  exact transportTableAt_word _ _ _ _ _ _ _ X M hg

/-- **Every transport entry of the table is a guarded transport read** (Section 14 and Lemma 14.37):
its travelling word is
old
and its running currents are currents of the key data off the rails. -/
theorem routeTable_transportGuard {u v : Word}
    {e : SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)}
    (he : H.routeTable f conj nodup rail transportLabel stripAt transportLabel u v = some e) :
    ∃ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] ∧ v = (trW (routeTr κ) Y N, false) :: Y ∧
      TransportGuard (routeTr κ) T.oldLetters (κ.transportRail rail) Y N ∧ HEq e (H.trRead f conj Y N) := by
  simp only [routeTable, ↓reduceIte] at he
  exact transportTableAt_guard _ _ _ _ _ _ _ he

/-- **Every transport entry is a transport read at a transport shape** (Section 14 and Lemma 14.37),
the form the evaluator
reads. -/
theorem routeTable_transportTable :
    TransportTableRead (C.routeExpansion f conj rail (H.routeTable f conj nodup rail transportLabel stripAt))
      (fun N => C.lo (N, false)) (routeTr κ) (H.tp f conj) (H.tp_input f conj) (H.tp_output f conj) transportLabel := by
  intro u v e he
  change H.routeTable f conj nodup rail transportLabel stripAt transportLabel u v = some e at he
  simp only [routeTable, ↓reduceIte] at he
  exact transportTableAt_shape _ _ _ _ _ _ _ he

/-- The route table at the copy label is the copy entry. -/
theorem routeTable_copy (hc : T.L.copy ≠ transportLabel) {u v : Word} {e} (he :
    H.routeTable f conj nodup rail transportLabel stripAt T.L.copy u v = some e) :
    H.copyAt f conj nodup rail u v = some e := by
  simpa [routeTable, hc] using he

end RouteCoupons

end SymPlGH.Record.Direct

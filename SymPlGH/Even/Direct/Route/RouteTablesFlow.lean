module

public import SymPlGH.Even.Direct.Table.TableFlowCore
public import SymPlGH.Even.Direct.NodeDecoState
public import SymPlGH.Even.Direct.RouteCore.RouteCoreKinds

/-!
# The tables of the route carry the decorations

Lemmas 14.34 and 14.37 (the transports; the coupons of the enlarged island recipe), Theorem 14.1 (COPY of a physical
strand).

The oracle value of a list-`1` coupon of the route (`routeTabVOf`) is read off its kind: at a transport the decorated
word of the new current under its member, at the strip of an island core a given value, at the leaf of an island core
the leaf value of its target (`leafTableVal`), and at every other table, whose target lies on the physical rails, the
first slots of the readers of its entry (`zeroSel`). Under the facts of the coupons of a state (`RouteCouponLaws`: the
entries, the segments of one letter with their words, the shapes of the transports and of the leaves, the summed
targets and the compatibility at the first slots), every table of every owner carries the decorations
(`tablesFlowDeco_route`), from the table rule at a transport (`tableFlow_transport`), at a leaf (`tableFlow_leaf`) and
at a table onto summed letters (`tableFlow_summed`), the strips given.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The tables of a recipe -/

section Triples

variable (NT : NodeTables R.signature) (ra : ℕ → ℕ) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
  (mem : ℕ × Bool × Bool × ℕ → AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm))
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop)

end Triples

/-! ## The oracle values of the tables of the route -/

section Values

variable (hpos : ∀ a, 0 < R.readerCount a)

/-- **The first slots at a word of letters.** -/
def zeroSel (w : List (Fin R.letters)) : SelWord R := w.map fun a => ⟨a, ⟨0, hpos a⟩⟩

/-- The letters of the zero selection are the word. -/
theorem letters_zeroSel (w : List (Fin R.letters)) : SelWord.letters (zeroSel hpos w) = w := by
  simp [zeroSel, SelWord.letters, Function.comp_def]

/-- The zero selection selects zero at every letter. -/
theorem vals_zeroSel (w : List (Fin R.letters)) : ((zeroSel hpos w).map fun x => x.2.val) = w.map fun _ => 0 := by
  simp [zeroSel, Function.comp_def]

variable (X : CompressedExpansion R.signature) (progOf : MacroState → DecoProgram) (addrOf : MacroState → ℕ → ℕ)
  (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ)) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)
  (slV : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm))

/-- **The oracle values of the tables of the route** (Lemmas 14.34 and 14.37): at a transport the
decorated word of its new current under its member; at the strip of an island core the value `slV`; at the leaf of an
island core the leaf value of its target; at every other table the first slots of the readers of its entry. -/
def routeTabVOf (p : MacroState) (v : MacroVertex) (l a b : ℕ) (msIn msOut : List AccTerm) :
    Option (DecoSel R AccTerm) :=
  if l = transportLabel then some (segSel [(segsAt p b).headD (0, false, false, 0)] [msOut.headD .one])
  else match coreOf l with
    | some (.sl _) => slV p v l a b msIn msOut
    | some (.dl _) => some (leafTableVal (segsAt p b) msOut)
    | _ => (X.table l (portWordAt (compressWords progOf addrOf p) (a, false))
        (portWordAt (compressWords progOf addrOf p) (b, false))).map fun e =>
          .lit (zeroSel hpos (SymPlGH.Evaluation.Odd.Record.Expr.readLetters e))

/-- The table value of the transport is its segment selection. -/
theorem routeTabVOf_transport (p : MacroState) (v : MacroVertex) {l : ℕ} (hl : l = transportLabel)
    (a b : ℕ) (msIn msOut : List AccTerm) :
    routeTabVOf hpos X progOf addrOf segsAt transportLabel coreOf slV p v l a b msIn msOut =
      some (segSel [(segsAt p b).headD (0, false, false, 0)] [msOut.headD .one]) := by
  simp [routeTabVOf, hl]

/-- The table value of a strip core is the strip value. -/
theorem routeTabVOf_sl (p : MacroState) (v : MacroVertex) {l : ℕ} (hl : l ≠ transportLabel) {s : Bool}
    (hk : coreOf l = some (.sl s)) (a b : ℕ) (msIn msOut : List AccTerm) :
    routeTabVOf hpos X progOf addrOf segsAt transportLabel coreOf slV p v l a b msIn msOut =
      slV p v l a b msIn msOut := by
  simp [routeTabVOf, hl, hk]

/-- The table value of a decoder leaf core is its value. -/
theorem routeTabVOf_dl (p : MacroState) (v : MacroVertex) {l : ℕ} (hl : l ≠ transportLabel) {s : Bool}
    (hk : coreOf l = some (.dl s)) (a b : ℕ) (msIn msOut : List AccTerm) :
    routeTabVOf hpos X progOf addrOf segsAt transportLabel coreOf slV p v l a b msIn msOut =
      some (leafTableVal (segsAt p b) msOut) := by
  simp [routeTabVOf, hl, hk]

/-- The table value of any other label is its summed value. -/
theorem routeTabVOf_summed (p : MacroState) (v : MacroVertex) {l : ℕ} (hl : l ≠ transportLabel)
    (hsl : ∀ s, coreOf l ≠ some (.sl s)) (hdl : ∀ s, coreOf l ≠ some (.dl s)) (a b : ℕ) (msIn msOut : List AccTerm)
    {e : OExpr R.signature ((portWordAt (compressWords progOf addrOf p) (a, false)).map X.letterOf)
      ((portWordAt (compressWords progOf addrOf p) (b, false)).map X.letterOf)}
    (he : X.table l (portWordAt (compressWords progOf addrOf p) (a, false))
      (portWordAt (compressWords progOf addrOf p) (b, false)) = some e) :
    routeTabVOf hpos X progOf addrOf segsAt transportLabel coreOf slV p v l a b msIn msOut =
      some (.lit (zeroSel hpos (SymPlGH.Evaluation.Odd.Record.Expr.readLetters e))) := by
  unfold routeTabVOf
  rw [ite_eq_right hl]
  split
  · rename_i s h; exact absurd h (hsl s)
  · rename_i s h; exact absurd h (hdl s)
  · rw [he]
    rfl

end Values

/-! ## The tables of the owners of a state -/

section Route

variable (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (progOf : MacroState → DecoProgram)
  (addrOf raOf : MacroState → ℕ → ℕ) (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ))
  (memOf : MacroState → MacroVertex → ℕ × Bool × Bool × ℕ → AccTerm)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (D : DecoReading R) (sm : Fin R.letters → Bool)
  (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)
  (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ) (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x])

/-- **The facts of a list-`1` coupon of the route at a state** (Theorem 14.1 and Lemmas 14.34 and 14.37): the
coupon is no plain strip and has an entry; its source and target segments are one letter each and spell the words at
their addresses; a transport moves the new current before its travelling word, an old word with a current off the
summed letters, by the transport read of the word; a leaf keeps the segments of its target between one before and one
after them, on letters not summed, with the slots, origins and links of a leaf, reading the letters of the leaf value
and compatible where its slots read the positions of their letters at the input; every other table but the strips has
its target on summed letters and is compatible where its readers read the first slots. -/
structure RouteCouponLaws (p : MacroState) (c : ℕ × ℕ × ℕ) : Prop where
  notStrip : isStrip c.1 = false
  entry : ∃ e, X.table c.1 (portWordAt (compressWords progOf addrOf p) (raOf p c.2.1, false))
    (portWordAt (compressWords progOf addrOf p) (raOf p c.2.2, false)) = some e
  segOne : ∀ s ∈ segsAt p (raOf p c.2.1) ++ segsAt p (raOf p c.2.2), (compressDeco progOf addrOf p).len s.1 = 1
  wordIn : segDecoWord (compressDeco progOf addrOf p) (segsAt p (raOf p c.2.1)) =
    (compressDeco progOf addrOf p).word (raOf p c.2.1)
  wordOut : segDecoWord (compressDeco progOf addrOf p) (segsAt p (raOf p c.2.2)) =
    (compressDeco progOf addrOf p).word (raOf p c.2.2)
  transport : c.1 = transportLabel → ∃ (Xs : List (ℕ × Bool × Bool × ℕ)) (μ ν : ℕ × Bool × Bool × ℕ) (Y : Word) (N : ℕ),
    segsAt p (raOf p c.2.1) = Xs ++ [μ] ∧ segsAt p (raOf p c.2.2) = ν :: Xs ∧
    (compressWords progOf addrOf p).word (raOf p c.2.1) = Y ++ [(N, false)] ∧
    (compressWords progOf addrOf p).word (raOf p c.2.2) = (trW tr Y N, false) :: Y ∧ Y ≠ [] ∧
    (∀ x ∈ (compressWords progOf addrOf p).word (raOf p c.2.1), sm (X.letterOf x) = false) ∧
    ∀ e, X.table c.1 (portWordAt (compressWords progOf addrOf p) (raOf p c.2.1, false))
      (portWordAt (compressWords progOf addrOf p) (raOf p c.2.2, false)) = some e →
        HEq e (transportRead X.letterOf cl tr tp tin tout Y N)
  leaf : c.1 ≠ transportLabel → ∀ s, coreOf c.1 = some (.dl s) → ∃ ρ ρ' : ℕ × Bool × Bool × ℕ,
    segsAt p (raOf p c.2.1) = ρ :: (segsAt p (raOf p c.2.2) ++ [ρ']) ∧
    (∀ x ∈ (compressWords progOf addrOf p).word (raOf p c.2.2), sm (X.letterOf x) = false) ∧
    ∀ e, X.table c.1 (portWordAt (compressWords progOf addrOf p) (raOf p c.2.1, false))
      (portWordAt (compressWords progOf addrOf p) (raOf p c.2.2, false)) = some e →
      (readSlots e).length = 4 * (segsAt p (raOf p c.2.2)).length ∧
      EntryLinks laws couponOut carries e (dlOrig (segsAt p (raOf p c.2.2)).length)
        (dlSteps (segsAt p (raOf p c.2.2)).length) ∧
      SymPlGH.Evaluation.Odd.Record.Expr.readLetters e =
        (segDecoWord (compressDeco progOf addrOf p) (leafSegs (segsAt p (raOf p c.2.2)))).map (fun t => D.lo t.1) ∧
      ∀ ℓ σ, SelWord.letters σ = (portWordAt (compressWords progOf addrOf p) (raOf p c.2.1, false)).map X.letterOf →
        R.ConsistentNode laws e ℓ →
        (∀ j < (segsAt p (raOf p c.2.2)).length, ∀ i < 4, (readVals e ℓ).getD (4 * j + i) 0 = R.posOf σ (j + 1)) →
        ExprCompat laws couponOut carries e ℓ σ
  summed : c.1 ≠ transportLabel → (∀ s, coreOf c.1 ≠ some (.sl s)) → (∀ s, coreOf c.1 ≠ some (.dl s)) →
    (∀ x ∈ (compressWords progOf addrOf p).word (raOf p c.2.2), sm (X.letterOf x) = true) ∧
    ∀ e, X.table c.1 (portWordAt (compressWords progOf addrOf p) (raOf p c.2.1, false))
      (portWordAt (compressWords progOf addrOf p) (raOf p c.2.2, false)) = some e →
      ∀ ℓ σ, R.ConsistentNode laws e ℓ → (∀ x ∈ readVals e ℓ, x = 0) → ExprCompat laws couponOut carries e ℓ σ

variable (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)
  (natural : ∀ x M, R.NaturalCoupon laws (tp x M)) (hpos : ∀ a, 0 < R.readerCount a)
  (slV : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm))

end Route

end SymPlGH.Record.Direct

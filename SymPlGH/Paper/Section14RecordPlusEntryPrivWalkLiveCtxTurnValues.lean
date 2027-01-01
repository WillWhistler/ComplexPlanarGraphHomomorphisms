module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootOracleStarts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootOracleTyped
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupValuePrograms
public import SymPlGH.Paper.Section14RecordPlusEntryTupleKindsFit

/-!
# The turn tuple of the oracle of the route at the marks of the variables (Section 14.10, Lemma 14.47;
Lemma 14.37)

The oracle of the base of the route (`routeOracleExt`) whose decorations take the values of the group words at given
leaves, whose members take the values past the decorations, whose twists are read off the typing table at the start
readers of the route (`kappaList` of `typesTab` at `routeStart`) and whose starts are read at the marks of the variables
(`marksReading` at `varMarks`) reads a turn tuple at the values of the products of the members and the decorations of
its slots, at the variables of the labels of its data (`svOf`), every reference slot accepted
(`turnValuesAt_routeOracleExt_marks`), as soon as the references are typed and the label of every reference datum is
the label `(v, 0)` of a reader variable `v` whose label in the tuple is a slot of the letter of the datum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e names dimOf)
  {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))

local notation "𝒳" => C.routeExpansion f conj rail table

variable {RT : RecordDatum L} {G : Type} [Group G] [Fintype G] (TL : LiftedLetters RT (C.datum f conj).letters G)
  (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = (C.datum f conj).readerCount a) (ws : WordProgram)
  (Pd : DecoProgram) (turns : List (ℕ × DecoSel (C.datum f conj) ℕ)) (isLeaf : ℕ → Bool)
  (c : CExpr (C.datum f conj).signature)
  {loT : Letter → Fin RT.letters} {A : G → Matrix RT.Reg RT.Reg L.K}
  {act : G → RT.Perms → RT.Perms} {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist TL A act (C.datum f conj).readerCount hreaders₀ τ)

/-- **The start variable of a reference datum labelled by a variable is the variable of its label**: at the marks of
the variables, the first mark of the label `(v, 0)` is at `v`. -/
theorem turnStartVar_varMarks {N : ℕ} (data : List (SlotDatum RT)) {m : ℕ} {dl : ℕ × DecoLetter}
    (hdm : data[m]? = some (.inl dl)) (h0 : dl.2.2.1.2 = 0) (hN : dl.2.2.1.1 < N) :
    turnStartVar (varMarks N) data m = svOf data m := by
  obtain ⟨k, x, ⟨v, i⟩, hs⟩ := dl
  simp only at h0 hN
  subst h0
  have hsv : svOf data m = v := by simp [svOf, hdm]
  rw [hsv]
  simp only [turnStartVar, hdm]
  rw [find?_varMarks N hN]
  rfl

/-- **The turn tuple of the oracle of the base of the route at the marks of the variables** (Lemma 14.47): with the decorations at the values of the group words `base` at the leaves `leaf`, the members at the
values past the first `M` addresses, the twists of the decorations read off the typing table at the start readers of
the route and the twists of the values, and the starts read at the marks of the `N` variables, the turn tuple read from
the oracle is at the values of the products of the members and the decorations of its slots, at the variables of the
labels of its data (`svOf`), with every reference slot accepted, when the references of the shifted table are typed at
the lifts of the turn coordinates, there is one datum per turn coordinate, and the label of every reference datum is
the label `(v, 0)` of a reader variable `v` of the closed expansion of `c` whose label in the tuple is a slot of the
letter of the datum. -/
theorem turnValuesAt_routeOracleExt_marks [RT.PrincipalReaders] {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
    (hpos : ∀ a, 0 < (C.datum f conj).readerCount a) {tl : Letter → G → Letter}
    (hlo : ∀ x l, loT (tl x l) = TL.lo l ((𝒳).letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ ((𝒳).letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (slot0 : (a : Fin (C.datum f conj).letters) → Fin ((C.datum f conj).readerCount a))
    (vals : ℕ → (C.datum f conj).Perms) (untyped : Fin RT.letters → Fin (C.datum f conj).letters)
    (hcount : ∀ a, (C.datum f conj).readerCount (untyped a) = RT.readerCount a)
    (base : List GroupWordNode) (hbase : base[0]? = some .one) (leaf : ℕ → RT.Perms × G) (M N : ℕ)
    (mk : StartMarks) (hmk : mk.1 = varMarks N)
    (htyped : TypedRefsL TL (𝒳).letterOf (routeStart TL (𝒳) ws c mk (labelDefault (𝒳) Pd))
      (fun h => (pairValue hτ.act hτ.mul base leaf h).right) Pd (renameMembers (· + M) turns)
      (routeSlotLifts C f conj rail table TL ws c) c)
    {E : OExpr (C.datum f conj).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (𝒳) ws c = some (⟨[], [], E⟩, ps)) (wc : List ℕ) (y : List (Fin d))
    (hlen : (turnDataL TL (𝒳).letterOf tl hreaders₀ (renameMembers (· + M) turns)
      (routeSlotLifts C f conj rail table TL ws c) Pd c 0).length = wc.length)
    (hlab : ∀ (m : ℕ) (dl : ℕ × DecoLetter), (turnDataL TL (𝒳).letterOf tl hreaders₀ (renameMembers (· + M) turns)
        (routeSlotLifts C f conj rail table TL ws c) Pd c 0)[m]? = some (.inl dl) →
      dl.2.2.1.2 = 0 ∧ dl.2.2.1.1 < N ∧
        (∃ (a : Fin (C.datum f conj).letters) (π : G),
          (CExpr.liftOffsets TL (𝒳) ws c)[dl.2.2.1.1]? = some (some a, π)) ∧
        ∃ v : Fin d, y[dl.2.2.1.1]? = some v ∧ v.val < (C.datum f conj).readerCount (untyped (loT dl.2.1))) :
    TurnValuesAt (TurnRefOK (fun _ => true) (turnDataL TL (𝒳).letterOf tl hreaders₀ (renameMembers (· + M) turns)
        (routeSlotLifts C f conj rail table TL ws c) Pd c 0)) (fun j => (TL.liftKinds 1 E).getD j .unit) wc ps
      (svOf (turnDataL TL (𝒳).letterOf tl hreaders₀ (renameMembers (· + M) turns)
        (routeSlotLifts C f conj rail table TL ws c) Pd c 0))
      (turnValue G τ base Pd (turnDataL TL (𝒳).letterOf tl hreaders₀ (renameMembers (· + M) turns)
        (routeSlotLifts C f conj rail table TL ws c) Pd c 0) leaf)
      (turnLit (turnDataL TL (𝒳).letterOf tl hreaders₀ (renameMembers (· + M) turns)
        (routeSlotLifts C f conj rail table TL ws c) Pd c 0)) y
      (oracleTurns hr (decoAlg (typedDecoProgram TL (𝒳).letterOf tl Pd)
          (tdReading (marksReading C.lo slot0 mk.1 y vals) loT untyped hcount
            (fun h => (pairValue hτ.act hτ.mul base leaf h).left) Pd act
            (fun i => (kappaList (typesTab TL (𝒳) (routeStart TL (𝒳) ws c mk (labelDefault (𝒳) Pd))
              (fun h => (pairValue hτ.act hτ.mul base leaf h).right) Pd)).getD i 1)))
        (routeOracleExt C f conj rail table TL hreaders₀ ws Pd turns
          (fun k => (pairValue hτ.act hτ.mul base leaf (k + M)).left) isLeaf c) c 0) := by
  refine turnValuesAt_routeOracleExt C f conj rail table TL hreaders₀ ws Pd turns isLeaf c hτ
    (routeStart TL (𝒳) ws c mk (labelDefault (𝒳) Pd)) hr hpos hlo hdual hsd (marksReading C.lo slot0 mk.1 y vals)
    untyped hcount base hbase leaf M _
    (fun i u hu => kappaList_types TL (𝒳) _ _ Pd i u hu) htyped _ wc ps _ y hlen (fun _ => true) ?_
  intro m dl hdm _
  obtain ⟨h0, hN, ⟨a, π, hoff⟩, v, hyv, hvlt⟩ := hlab m dl hdm
  have hsv := turnStartVar_varMarks (N := N) _ hdm h0 hN
  have key := hstart_marksReading TL (𝒳) ws (labelDefault (𝒳) Pd) hE mk C.lo slot0 vals loT untyped y _
    (fun _ => true) (fun m' dl' hdm' _ => by
      obtain ⟨h0', hN', ⟨a', π', hoff'⟩, v', hyv', hvlt'⟩ := hlab m' dl' hdm'
      have hl' : dl'.2.2.1 = (dl'.2.2.1.1, 0) := by rw [← h0']
      refine ⟨((dl'.2.2.1.1, 0), dl'.2.2.1.1), a', π', ?_, hoff', v', hyv', hvlt'⟩
      rw [hmk, hl', find?_varMarks N hN']) m dl hdm rfl
  rw [hmk, hsv] at key
  rw [hmk]
  exact key

end Route

end SymPlGH.Paper.Section14Record

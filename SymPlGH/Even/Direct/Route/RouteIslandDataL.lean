module

public import SymPlGH.Even.Direct.Route.RouteIslandCore
public import SymPlGH.Even.Direct.Even.EvenRouteCompile
public import SymPlGH.Even.Direct.Route.RouteProbeHypsL

/-!
# The strip data of the island cores of the route at the untyped datum

Lemma 14.37, read at the lifts of the letters
(Section 14).

The probe evaluator at the lifts reads the island cores of the route on the untyped expansion of the route
(`routeExpansion`) with the leaf entries kept on the words of the leaves (`RouteIslandC.keptTable`, as at the typed
datum), with the gate family of the strips of the data of the island cores (`RouteIslandC`). Its strip
hypotheses hold there with the ports of the strips the leg ports, crossed by words of good letters
(`RouteIslandC.LegOK`): every strip entry of the table is the read gate of its word (`RouteIslandC.hX_route`) at a leg
port with good letters (`RouteIslandC.hportX_route`), a good letter crossing a leg port leaves it a leg port of the same
length (`RouteIslandC.hport_route`, by `TypedGateLaws.fix`), and the outputs of the closure and local entries have at
most `K` letters (`RouteIslandC.hout_route`), and the leaf entries are on the words of the leaves
(`RouteIslandC.leafZs_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Strips

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)

/-- **The ports of the strips of the route**: a leg port, crossed by a word of good letters. -/
def LegOK (W Q : List (Fin (C.datum f conj).letters)) : Prop := D.leg Q ∧ ∀ a ∈ W, D.good a

/-- **A good letter crossing a leg port leaves a leg port of the same length** (`TypedGateLaws.fix`). -/
theorem hport_route : ∀ a W Q, D.LegOK (a :: W) Q →
    D.LegOK W (D.nextPort a Q) ∧ (D.nextPort a Q).length = Q.length := by
  intro a W Q h
  have hQ : D.nextPort a Q = Q := D.gateLaws.fix a Q h.1
  rw [hQ]
  exact ⟨⟨h.1, fun x hx => h.2 x (List.mem_cons_of_mem _ hx)⟩, rfl⟩

/-- **The table of the route with the leaf entries kept on the words of the leaves** (Lemma 14.37): the leaf
entries whose output word is among the words `Zs`, and every other entry (`Keep`, as at the typed datum). -/
def keptTable (l : ℕ) (us vs : Word) : Option (OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)) :=
  @ite _ (D.leafL l = true → vs ∈ D.Zs) (Classical.propDecidable _) (table l us vs) none

/-- A kept table is a table, with its output in the leaf words when the label is a leaf. -/
theorem keptTable_some {l : ℕ} {us vs : Word} {e' : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)}
    (h : D.keptTable l us vs = some e') : table l us vs = some e' ∧ (D.leafL l = true → vs ∈ D.Zs) := by
  unfold keptTable at h
  split_ifs at h with hk
  exact ⟨h, hk⟩

variable (railT : Letter → Bool)

/-- **Every strip entry of the table of the route is the read gate of its word** (Lemma 14.37). -/
theorem hX_route : ∀ l us vs e', D.stripL l = true →
    (C.routeExpansion f conj railT D.keptTable).table l us vs = some e' →
    ∃ W, D.stripOf l us vs = some W ∧
      ∃ hv : W.map D.far ++ (innerPort D.nextPort W (us.map (C.routeExpansion f conj railT D.keptTable).letterOf) ++
          (W.map D.dualL).reverse) =
          vs.map (C.routeExpansion f conj railT D.keptTable).letterOf,
        e' = castTarget hv (readFold D.far D.dualL D.nextPort D.gate W
          (us.map (C.routeExpansion f conj railT D.keptTable).letterOf)) := by
  intro l us vs e' hl he
  obtain ⟨W, -, hW, -, hv, he'⟩ := D.strip l us vs e' hl (D.keptTable_some he).1
  exact ⟨W, hW, hv, he'⟩

/-- **The strip entries of the table of the route are at leg ports, crossed by words of good letters.** -/
theorem hportX_route : ∀ l us vs e' W, D.stripL l = true →
    (C.routeExpansion f conj railT D.keptTable).table l us vs = some e' → D.stripOf l us vs = some W →
      D.LegOK W (us.map (C.routeExpansion f conj railT D.keptTable).letterOf) := by
  intro l us vs e' W hl he hW
  obtain ⟨W', hg, hW', hleg, -, -⟩ := D.strip l us vs e' hl (D.keptTable_some he).1
  obtain rfl : W' = W := Option.some.inj (hW'.symm.trans hW)
  exact ⟨hleg, hg⟩

/-- **The outputs of the closure and local entries of the table of the route have at most `K` letters.** -/
theorem hout_route : ∀ l us vs e', (D.closeL l || D.localL l) = true →
    (C.routeExpansion f conj railT D.keptTable).table l us vs = some e' → vs.length ≤ D.K :=
  fun l us vs e' hl he => D.hout l us vs e' hl (D.keptTable_some he).1

end RouteIslandC

end Strips


/-! ## The letters of the oracle values at the strips -/

section Letters

variable {L : ExactFieldPresentation} {R R₀ : RecordDatum L} {readers : Fin R₀.letters → ℕ}
  (PD : DecoProgram) (D : DecoReading R) (un : Fin R.letters → Fin R₀.letters)
  (hun : ∀ x, R.readerCount x = readers (un x))

/-- **The untyped letter of the dual of a decorated good letter is its dual letter** (`TypedGateLaws.dual_good`): when
the reading takes duals to duals and every datum letter it reads is the typed letter of its untyped letter at a lift. -/
theorem hdual_of_gateLaws {H : Type} [Group H] (T : LiftedLetters R R₀.letters H)
    {leg : List (Fin R₀.letters) → Prop} {good : Fin R₀.letters → Prop} {lineT : Fin R.letters → Bool}
    {far dualL : Fin R₀.letters → Fin R₀.letters}
    {nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)}
    {gate : ∀ (a : Fin R₀.letters) (Q : List (Fin R₀.letters)),
      OExpr R₀.signature Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    (hGL : TypedGateLaws T leg good lineT far dualL nextPort gate) (hunlo : ∀ l a, un (T.lo l a) = a)
    (hd : ∀ t : DecoLetter, D.lo (DecoLetter.dual t).1 = R.dual (D.lo t.1))
    (hrange : ∀ x, ∃ l, D.lo x = T.lo l (un (D.lo x))) :
    ∀ t : DecoLetter, good (un (D.lo t.1)) → un (D.lo (DecoLetter.dual t).1) = dualL (un (D.lo t.1)) := by
  intro t hg
  obtain ⟨l, hl⟩ := hrange t.1
  rw [hd, hl, hGL.dual_good l _ hg, hunlo, hunlo]

end Letters

end SymPlGH.Record.Direct

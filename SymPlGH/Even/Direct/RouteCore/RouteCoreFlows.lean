module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreProbe
public import SymPlGH.Even.Direct.StrandAgree
public import SymPlGH.Even.Direct.Route.RouteTies
public import SymPlGH.Even.Direct.EntryLinks

/-!
# The strands through the strip and leaf tables of the island cores

Lemma 14.34 (the position of a strand at a piece is its start variable carried along the strand),
Lemma 14.37.

A table off the plain strips satisfies the links of its entry (`tableAgree_of_entryLinks`): at a compatible reading its
turn slots are a consistent compatible labelling of its entry, and the carried positions at its output are the output
selected word of the entry (`compat_table_of`, `flowC_table_of`). So the links of the two entries of the island cores
(`EntryLinks`, module `EntryLinks`) are the links of their tables.

* A table whose entry is the read gate of a word (`readFold`: a gate fold without readers, then the readers of its far
  and dual words beside the identity of its inner port) has its far letters at their own turn slots, its dual letters
  at the turn slots after them and its inner port at the outputs of occurrences as origins (`readFoldOrig`), and the
  bend of every far letter to its dual letter as links (`readFoldSteps`, `tableAgree_readFold`). The strip tables of
  the island cores are such tables (`routeCoreTable_strip`), with the origins `slOrig` and the bends `slSteps`
  (`tableAgree_sl`).
* A table whose entry is the leaf of the left rail, the cups of the letters of its word occurrences, has every letter at
  the slot of its read cup as origin (`dlOrig`) and the strand of every letter through its slots to its letter at the
  input as links (`dlSteps`, `tableAgree_leaf`). The leaf tables of the island cores are such tables
  (`routeCoreTable_leaf`, `tableAgree_dl`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## Table nodes -/

section TableNode

variable {d : ℕ} {code : R.Perms ↪ Fin d} {laws : R.Laws} {X : CompressedExpansion R.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool} {isStrip : ℕ → Bool}
  {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
  {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}

/-- The expansion of a table node with an entry. -/
theorem expandVars_table_of {l : ℕ} {s t : ℕ × Bool}
    {e : OExpr R.signature ((portWordAt ws s).map X.letterOf) ((portWordAt ws t).map X.letterOf)}
    (he : X.table l (portWordAt ws s) (portWordAt ws t) = some e) :
    CExpr.expandVars X ws (.table l s t) = some (⟨_, _, e⟩, []) := by
  simp [CExpr.expandVars, he]

/-- **The turn slots of a table node are the reader slots of its entry.** -/
theorem nTurns_table_of {l : ℕ} {s t : ℕ × Bool}
    {e : OExpr R.signature ((portWordAt ws s).map X.letterOf) ((portWordAt ws t).map X.letterOf)}
    (he : X.table l (portWordAt ws s) (portWordAt ws t) = some e) :
    nTurns X ws letterCup (.table l s t) = (readSlots e).length := by
  simp [nTurns, wordCoords, turnCoords, he]

/-- The value of an origin at the slot values of a table is its value at the slots of the entry. -/
theorem val_eq_valE (τ : List (Fin d)) (σ : SelWord R) : ∀ o : PosSrc, o.val [] τ σ = o.valE (τ.map Fin.val) σ
  | .inp _ => rfl
  | .turn i => slotVal_eq_getD τ i
  | .var i => by
      show slotVal [] i = 0
      rw [slotVal_eq_getD]
      rfl
  | .occOut => rfl

end TableNode

/-! ## The read gate tables and the leaf tables -/

section TableAgree

variable {d : ℕ} {code : R.Perms ↪ Fin d} {laws : R.Laws} {X : CompressedExpansion R.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool} {isStrip : ℕ → Bool}
  {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
  {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}

end TableAgree

/-! ## The strip tables of the island cores -/

/-- **The origins at the output of a strip table of the island cores**, read off its ports: the far letters of its
target at their turn slots, its source (the leg port) at outputs of occurrences, the dual letters at the turn slots
after the far ones. -/
def slOrig (us vs : Word) : List PosSrc := readFoldOrig (RouteCoupons.farWordOf vs).length us.length

/-- **The links of a strip table of the island cores**, read off its target port: the bend of every far letter to its
dual letter. -/
def slSteps (vs : Word) : List (PosSrc × PosSrc) := readFoldSteps (RouteCoupons.farWordOf vs).length

section Strips

end Strips

/-! ## The leaf tables of the island cores -/

theorem castSource_castSource' {n : ℕ} {S : CouponSignature n} {u u' u'' v : List (Fin n)} (h₁ : u' = u'')
    (h₂ : u = u') (e : OExpr S u v) : castSource h₁ (castSource h₂ e) = castSource (h₂.trans h₁) e := by
  subst h₁ h₂
  rfl

section Leaves

variable [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  {f : ℂ → L.K} {conj : L.K →+* L.K} {nodup : κ.names.Nodup} {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ s z, (C.couponWords (rotIdx s z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)]}
  {rotOut : ∀ s z, (C.couponWords (rotIdx s z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z]}
  (chartAt : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (slAt : ∀ (s : Bool) (Y : Word), Option (OExpr (C.datum f conj).signature
    ((enlargedLegWord (T.L.strand s)).map C.lo)
    ((Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y)).map C.lo)))
  (clAt : Bool → ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (rail : Letter → Bool) (transportLabel : ℕ)
  (stripAt : Bool → (u v : Word) →
    Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (coreOf : ℕ → Option CoreKind)

/-- **Every leaf coupon of the table is the leaf of the left rail of its shore** with read cups and caps
(Lemma 14.37): at a leaf label of the island cores the entry of the table is the leaf on its output word, retyped
along its input word. -/
theorem routeCoreTable_leaf {l : ℕ} {s : Bool} (hl : coreOf l = some (.dl s)) :
    ∀ (us vs : Word) (e : OExpr (C.datum f conj).signature (us.map (loD C f conj)) (vs.map (loD C f conj))),
      (datumExpansion (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))
        (H.routeCoreTable f conj nodup chartAt slAt (dlAtOf C f conj T rotIdx rotIn rotOut) clAt rail transportLabel
          stripAt coreOf)).table l us vs = some e →
      ∃ hu : [loD C f conj (T.L.strand s, true)] ++ (vs.map (loD C f conj) ++ [loD C f conj (T.L.strand s, false)]) =
          us.map (loD C f conj),
        e = castSource hu (leafFold (loD C f conj) (T.L.strand s) (rotC C f conj T s (rotIdx s) (rotIn s) (rotOut s))
          (cupLR C f conj) (capLR C f conj) (capL C f conj (T.L.strand s, false)) vs) := by
  intro us vs e he
  change H.routeCoreTable f conj nodup chartAt slAt (dlAtOf C f conj T rotIdx rotIn rotOut) clAt rail transportLabel
    stripAt coreOf l us vs = some e at he
  rw [RouteCoupons.routeCoreTable_of_some H f conj nodup chartAt _ _ _ rail transportLabel stripAt coreOf hl] at he
  simp only [RouteCoupons.coreAt] at he
  by_cases h : us = [(T.L.strand s, true)] ++ (vs ++ [(T.L.strand s, false)])
  · rw [dite_eq_left h] at he
    obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨-, rfl⟩ := dlAtOf_eq he'
    exact ⟨_, castSource_castSource' _ _ _⟩
  · rw [dite_eq_right h] at he
    cases he

end Leaves

end SymPlGH.Record.Direct

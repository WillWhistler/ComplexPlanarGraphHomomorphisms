module

public import SymPlGH.Even.Direct.Route.RouteTableLifts

/-!
# The typed oracle table over the expansion of a table of the route

Lemma 14.37, at the typed datum (Section 14). Consider the
expansion of a route table in which each entry not at a leaf label reads one run from the left lift of its
output and each leaf reads the lifts of a leaf on its target word. There, at every offset, the typed oracle
table taken at the left lifts and the leaf flags contains the typed oracle at the lifts of the turn
coordinates (`otAt_tdOTabMix_routeExpansion`), provided that the dual letters carry the inverse permutations,
the turn coordinates carry the readers of the letters of the values, and the values of the table nodes away
from the strip labels have references of at most one letter, the leaf labels not being strip labels.
At the lifted letters of the route the dual letters have the inverse permutations under the mate law
(`routeLifted_σ_letterOf_dual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Over the expansion of a table of the route -/

section Expansion

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e names dimOf)
  {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))

local notation "𝒳" => C.routeExpansion f conj rail table

local notation "𝒸" => letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))

variable {RT : RecordDatum L} {G : Type} [Group G] (TL : LiftedLetters RT (C.datum f conj).letters G)

/-- **Over the expansion of a table of the route the typed oracle table at the left lifts and the leaf flags holds
the typed oracle at the lifts of the turn coordinates** (Lemma 14.37): when the entries of the table off the leaf
labels read one run from the left lift of their output and those at the leaf labels the lifts of a leaf on their
target words, the dual letters have the inverse permutations, the turn coordinates carry the readers of the letters
of the values (`NodeLetterFit`) and the values of the table nodes off the strip labels have references of at most
one letter, the leaf labels being no strip labels. -/
theorem otAt_tdOTabMix_routeExpansion [Fintype G] (isLeaf stripL : ℕ → Bool)
    (hleaf : ∀ l, isLeaf l = true → stripL l = false)
    (hmate : ∀ y, TL.σ ((𝒳).letterOf (dualLetter y)) = (TL.σ ((𝒳).letterOf y))⁻¹)
    (htab : ∀ l u v e, table l u v = some e →
      (isLeaf l = false → ReadsInRunAt TL e) ∧ (isLeaf l = true → ∃ Z, LeafReads TL (𝒳).letterOf e Z))
    (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = (C.datum f conj).readerCount a) (ws : WordProgram)
    (P : DecoProgram) (turns : List (ℕ × DecoSel (C.datum f conj) ℕ)) (val : ℕ → RT.Perms)
    (c : CExpr (C.datum f conj).signature) {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars 𝒳 ws c = some (E, ps))
    (hlet : WordNodesFit TL 𝒳 ws (fun _ J off => NodeLetterFit 𝒳 ws (turnCoords 𝒳 𝒸 ws) turns P J off) 1 c 0)
    (hone : WordNodesFit TL 𝒳 ws (fun _ J off => ∀ l s t, J = .table l s t → stripL l = false →
      RefsOneLetter P ((turns.lookup off).getD (.lit []))) 1 c 0) :
    ∀ off < nWord c,
      EvenProg.otAt (tdOTabMix TL (𝒳).letterOf hreaders₀ P (turns.map fun p => (p.1, p.2.map val))
          (wordLeftOffsets TL 𝒳 ws c) (wordLeafFlags isLeaf c)) off =
        (tdOracleL TL (𝒳).letterOf hreaders₀ P (tableOracle turns val)
          (slotLiftsC TL 𝒳 ws (turnCoords 𝒳 𝒸 ws) (EvenProg.outPC TL 𝒳 ws) 1 c) off).tokens := by
  have hcapP : ∀ w, wordPerm TL.σ ((WordNode.dualWord w ++ w).map (𝒳).letterOf) = 1 := fun w => by
    rw [List.map_append, wordPerm_append, wordPerm_dualWord (T := TL) (lo := (𝒳).letterOf) hmate w, mul_inv_cancel]
  have hone' : WordNodesFit TL 𝒳 ws (fun _ J off => leafFlagOf isLeaf J = true →
      RefsOneLetter P ((turns.lookup off).getD (.lit []))) 1 c 0 := by
    refine WordNodesFit.mono (fun _ J off h hJ => ?_) 1 c 0 hone
    cases J
    case table l s t => exact h l s t rfl (hleaf l hJ)
    all_goals simp [leafFlagOf] at hJ
  exact otAt_tdOTabMix_route TL 𝒳 ws _ hreaders₀ P turns val isLeaf c
    (wordNodesFit_routeNodeLifts TL 𝒳 ws P turns val isLeaf 𝒸
      (letterCapOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) rail (fun _ => rfl)
      (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a) (fun a => readSlots_letterCapOf _ _ a) hcapP htab c 1 0
      hE hlet hone')

end Expansion

/-! ## The dual letters at the lifted letters of the route -/

section Lifted

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {C : EvenDatumCore K' e names dimOf}
  {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K} {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)} {s : Letter → Equiv.Perm V}

end Lifted

end SymPlGH.Record.Direct

module

public import SymPlGH.Even.Direct.Route.RouteOracleExt
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkInst
public import SymPlGH.Even.Direct.Lifted.LiftedElimTensor

/-!
# The turns of the oracle of the base are slots of the readers of the kinds

The selected letters of a typed term read at a reading whose letters are the typed letters are the typed letters of
the data of its slots (`den_typedSelL_letters`); so the turn tuple of the typed oracle reads, turn by turn along the
turn data, a slot of the typed letter of the datum (`oracleTurns_tdOracleL_letters`). When the kinds fit at every word
node (`KindsFitC`), the kind of every turn coordinate is the reader of that typed letter, and every turn of the oracle
of the base of the route is a slot of the untyped letter of the reader at its coordinate
(`forall₂_kinds_routeOracleExt`): the hypothesis of the consistent completion of a tuple and the turns of the oracle
(`exists_consistent_agrees`), the field `hdef` of the root data of an entry.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- Two relations along a common list compose to the relation of the two other lists through it. -/
theorem forall₂_through {α β γ : Type} {R₁ : α → γ → Prop} {R₂ : β → γ → Prop} :
    ∀ {as : List α} {bs : List β} {cs : List γ}, List.Forall₂ R₁ as cs → List.Forall₂ R₂ bs cs →
      List.Forall₂ (fun a b => ∃ c, R₁ a c ∧ R₂ b c) as bs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h₁ t₁, .cons h₂ t₂ => .cons ⟨_, h₁, h₂⟩ (forall₂_through t₁ t₂)

section Letters

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (P : DecoProgram) (D : DecoReading RT) (hD : D.lo = loT) (val : ℕ → RT.Perms)

include hD in
/-- **The selected letters of a typed term are the typed letters of the data of its slots**, at a reading whose
letters are the typed letters. -/
theorem den_typedSelL_letters : ∀ (σ : DecoSel R₀ ℕ) (ls : List H),
    List.Forall₂ (fun (e : Σ a : Fin RT.letters, Fin (RT.readerCount a)) (sd : SlotDatum RT) => e.1 = slotLetter loT sd)
      (DecoSel.den (typedDecoProgram T lo tl P) D (typedSelL T lo hreaders₀ P (σ.map val) ls))
      (selDataL T lo tl hreaders₀ P σ ls)
  | .lit s, ls => by
      simp only [DecoSel.map, typedSelL, selDataL, DecoSel.den]
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun x _ => rfl
  | .ref j m b, ls => by
      by_cases he : (decoWordAt P j b).length = 0
      · have h₁ : typedDecoPortWord T lo tl P j b (refLiftL P j b ls) = [] :=
          List.eq_nil_of_length_eq_zero (by rw [length_typedDecoPortWord_eq]; exact he)
        have h₂ : typedDecoPortWord T lo tl P j b (ls.headD 1) = [] :=
          List.eq_nil_of_length_eq_zero (by rw [length_typedDecoPortWord_eq]; exact he)
        simp only [DecoSel.map, typedSelL, DecoSel.den_ref, decoWordAt_typedDecoProgram, selDataL, h₁, h₂,
          List.map_nil]
        exact List.Forall₂.nil
      · have hl : refLiftL P j b ls = ls.headD 1 := by
          unfold refLiftL
          exact ite_eq_right he
        simp only [DecoSel.map, typedSelL, hl, DecoSel.den_ref, decoWordAt_typedDecoProgram, selDataL]
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        refine List.forall₂_same.mpr fun t _ => ?_
        show D.lo t.1 = loT t.1
        rw [hD]
  | .cat x y, ls => by
      simp only [DecoSel.map, typedSelL, DecoSel.den_cat, selDataL, decoSelLetters_map]
      exact List.rel_append (den_typedSelL_letters x ls) (den_typedSelL_letters y _)
  | .dupRef _ _ _ _, _ => List.Forall₂.nil

variable (turns : List (ℕ × DecoSel R₀ ℕ)) (lifts : List (List H))

include hD in
/-- **The turn tuple of the typed oracle reads slots of the typed letters of the turn data**, turn by turn. -/
theorem oracleTurns_tdOracleL_letters {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) :
    ∀ (c : CExpr R₀.signature) (off : ℕ),
      List.Forall₂ (fun (t : Fin d) (sd : SlotDatum RT) =>
          ∃ e : Σ a : Fin RT.letters, Fin (RT.readerCount a), t.val = e.2.val ∧ e.1 = slotLetter loT sd)
        (oracleTurns hr (decoAlg (typedDecoProgram T lo tl P) D)
          (fun off => tdOracleL T lo hreaders₀ P (tableOracle turns val) lifts off) c off)
        (turnDataL T lo tl hreaders₀ turns lifts P c off) := by
  have word : ∀ off, List.Forall₂ (fun (t : Fin d) (sd : SlotDatum RT) =>
        ∃ e : Σ a : Fin RT.letters, Fin (RT.readerCount a), t.val = e.2.val ∧ e.1 = slotLetter loT sd)
      (selTurns hr (DecoSel.den (typedDecoProgram T lo tl P) D
        (tdOracleL T lo hreaders₀ P (tableOracle turns val) lifts off)))
      (selDataL T lo tl hreaders₀ P ((turns.lookup off).getD (.lit [])) (lifts.getD off [])) := by
    intro off
    have key := den_typedSelL_letters T lo tl loT hreaders₀ P D hD val ((turns.lookup off).getD (.lit []))
      (lifts.getD off [])
    unfold selTurns
    rw [List.forall₂_map_left_iff]
    exact key.imp fun e sd h => ⟨e, rfl, h⟩
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro off
      simp only [oracleTurns, turnDataL]
      exact List.rel_append (ihf off) (ihg _)
  | tensor f g ihf ihg =>
      intro off
      simp only [oracleTurns, turnDataL]
      exact List.rel_append (ihf off) (ihg _)
  | table _ _ _ => intro off; exact word off
  | identity _ => intro off; exact word off
  | cup _ => intro off; exact word off
  | cap _ => intro off; exact word off
  | occ _ => intro _; exact List.Forall₂.nil
  | read _ => intro _; exact List.Forall₂.nil
  | select _ => intro _; exact List.Forall₂.nil

end Letters

section Route

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e names dimOf)
  {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  {RT : RecordDatum L} {G : Type} [Group G] [Fintype G] (TL : LiftedLetters RT (C.datum f conj).letters G)
  (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = (C.datum f conj).readerCount a) (ws : WordProgram)
  (P : DecoProgram) (turns : List (ℕ × DecoSel (C.datum f conj) ℕ)) (val : ℕ → RT.Perms)
  (isLeaf : ℕ → Bool) (c : CExpr (C.datum f conj).signature) (tl : Letter → G → Letter) (loT : Letter → Fin RT.letters)

/-- **Every turn of the oracle of the base of the route is a slot of the untyped letter of the reader at its
coordinate** (the hypothesis of `exists_consistent_agrees`), when the kinds fit at every word node, at
a reading whose letters are the typed letters. -/
theorem forall₂_kinds_routeOracleExt {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) (D : DecoReading RT) (hD : D.lo = loT)
    {E : OExpr (C.datum f conj).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (C.routeExpansion f conj rail table) ws c = some (⟨[], [], E⟩, ps))
    (hfit : KindsFitC TL (C.routeExpansion f conj rail table) ws
      (turnCoords (C.routeExpansion f conj rail table)
        (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) ws)
      tl loT hreaders₀ turns P 1 c 0) :
    List.Forall₂ (fun p (u : Fin d) => ∃ a, (Expr.kindIdx E)[p]? = some a.succ ∧
        u.val < (C.datum f conj).readerCount a)
      (wordCoords ws (C.routeExpansion f conj rail table)
        (turnCoords (C.routeExpansion f conj rail table)
          (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) ws) c)
      (oracleTurns hr (decoAlg (typedDecoProgram TL (C.routeExpansion f conj rail table).letterOf tl P) D)
        (routeOracleExt C f conj rail table TL hreaders₀ ws P turns val isLeaf c) c 0) := by
  have hO := oracleTurns_congr (hr := hr) c 0 (A := decoAlg (typedDecoProgram TL (C.routeExpansion f conj rail table).letterOf
      tl P) D) (fun k _ hk => routeOracleExt_of_lt C f conj rail table TL hreaders₀ ws P turns val isLeaf c
      (off := k) (by omega))
  rw [hO]
  have hk := kinds_turnDataL TL (C.routeExpansion f conj rail table) ws _ tl loT hreaders₀ turns P
    (slotLiftsC TL (C.routeExpansion f conj rail table) ws
      (turnCoords (C.routeExpansion f conj rail table)
        (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) ws)
      (EvenProg.outPC TL (C.routeExpansion f conj rail table) ws) 1 c) c 1 0 hfit
    (fun k _ => by rw [Nat.zero_add]) hE
  have hl := oracleTurns_tdOracleL_letters TL (C.routeExpansion f conj rail table).letterOf tl loT hreaders₀ P D hD
    val turns (slotLiftsC TL (C.routeExpansion f conj rail table) ws
      (turnCoords (C.routeExpansion f conj rail table)
        (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) ws)
      (EvenProg.outPC TL (C.routeExpansion f conj rail table) ws) 1 c) hr c 0
  have h2 := forall₂_through hk hl
  refine forall₂_kinds_of_turnValuesAtK TL hreaders₀ (refOK := fun _ => False) (ps := ps) (sv := fun _ => 0)
    (V := fun _ => 1) (lit := fun _ => none) (y := []) E ⟨h2.length_eq.symm, fun m hm => ?_⟩
  obtain ⟨sd, hsd, ⟨e', hv, he'⟩⟩ := (List.forall₂_iff_get.mp h2).2 m hm (by rw [← h2.length_eq]; exact hm)
  refine ⟨_, e'.1, e'.2, List.getElem?_eq_getElem _, ?_, hv, ⟨fun _ h => (by cases h), fun _ (h : False) => h.elim⟩⟩
  simp only [List.get_eq_getElem] at hsd
  dsimp only
  rw [hsd, he']

end Route

end SymPlGH.Record.Direct

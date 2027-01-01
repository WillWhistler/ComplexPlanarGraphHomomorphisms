module

public import SymPlGH.Even.Direct.Route.RouteTermRoot

/-!
# The labels read from the oracle at the table entries of the walk at a tuple

Lemmas 14.36 and 14.37, at the typed datum, read in the labelled frame of
Lemma 14.24.

Where the condition of the walk at the typed datum holds at a table entry, the typed image of the entry has a
consistent labelling reading the turns of the oracle value (`routeQt_table_readVals`), so the labels of the typed
image read from the turns exist (`routeQt_slotLabels_isSome`): the labelling of the condition is
consistent at the lift, so its typed labelling is consistent on the typed image, and it agrees with the turns at the
turn coordinates of the entry, which are the reader slots of the typed image. So at four tuples where the condition
holds the four readings take the same branch at every table entry.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Tables

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms) (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters) (hd₀ : ∀ a, lo₀ (dualLetter a) = R₀.dual (lo₀ a))
  (rail : Letter → Bool) (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (ws : WordProgram) (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (code : RT.Perms ↪ Fin d)
  (A : H → Matrix RT.Reg RT.Reg L.K) (lo' : Letter → Fin RT.letters) (tl : Letter → H → Letter)
  (hrL : ∀ a, readers a ≤ d) (wp : CExpr R₀.signature → List ℕ)


omit [Fintype H] in
include hreaders in
/-- **At a table entry where the condition of the walk holds the typed image of the entry has a consistent labelling
reading the turns of the oracle value**: the labelling of the condition is consistent at the lift, hence its typed
labelling is consistent on the typed image (`liftConsistentNode_iff_typed`), and it agrees with the turns at the turn
coordinates of the entry, the reader slots of the typed image. -/
theorem routeQt_table_readVals (hA1 : A 1 = 1) (hact : ∀ g, act 1 g = g)
    (hwp : ∀ c, IsWordNode c → wp c = turnCoords (datumExpansionAt lo₀ hd₀ rail table₀) (letterCupOf lo₀ hd₀) ws c)
    (Or Ir : ℕ → DecoSel RT RT.Perms) {lab : ℕ} {a b : ℕ × Bool} {y : List (Fin d)} {off : ℕ} {ρ : H}
    (h : routeQt T readers act PT DT lo₀ hd₀ rail table₀ ws trLabel hr code A lo' tl hrL wp (laws := laws)
      (mat := mat) Or Ir (.table lab a b) y off ρ)
    (e : OExpr R₀.signature ((portWordAt ws a).map lo₀) ((portWordAt ws b).map lo₀)) (hU : Expr.Untwisted T.σ e)
    (he : table₀ lab (portWordAt ws a) (portWordAt ws b) = some e) :
    ∃ ℓ', RT.ConsistentNode laws (LiftedLetters.typedImage I ρ e hU) ℓ' ∧
      readVals (LiftedLetters.typedImage I ρ e hU) ℓ' = (selTurns hr (DecoSel.den PT DT (Or off))).map Fin.val := by
  obtain ⟨⟨E, ps, hE, ℓ, hc, -, hyw⟩, -⟩ := h
  have hw : IsWordNode (CExpr.table (S := R₀.signature) lab a b) := trivial
  have hnc : ∀ q, CExpr.table (S := R₀.signature) lab a b ≠ .cap q := fun q h => by cases h
  have hX := expandVars_datumExpansionAt_of_ne_cap lo₀ hd₀ rail table₀ ws hw hnc
  have hturn := turnCoords_datumExpansionAt (lo' := lo₀) (hdual := hd₀) (table := table₀) (ws := ws) rail hw hX
  rw [wordCoords_of_word ws _ wp hw, hwp _ hw, hturn, oracleTurns_of_word hr (decoAlg PT DT) Or hw off] at hyw
  have hE' : CExpr.expandVars (datumExpansion lo₀ hd₀ table₀) ws (.table lab a b) = some (E, ps) := hX ▸ hE
  simp only [CExpr.expandVars, datumExpansion, Option.map_eq_some_iff, Prod.mk.injEq] at hE'
  obtain ⟨e', he', rfl, rfl⟩ := hE'
  rw [he, Option.some.injEq] at he'
  subst he'
  have hcT := (LiftedLetters.liftConsistentNode_iff_typed I laws readers hreaders A hA1 act hact ρ e hU ℓ).mp hc
  have hagT := (agrees_typedLabel I code readers hreaders hrL hr ρ e hU ℓ _ _).mpr hyw
  have hcoord := (turnCoords_table_typed (hd₀ := hd₀) lab a b e he).trans (readSlots_typedImage I ρ e hU).symm
  rw [hcoord] at hagT
  exact ⟨_, hcT, readVals_of_agrees code hr _ _ _ hagT⟩

omit [Fintype H] in
include hreaders in
/-- **At a table entry where the condition of the walk holds the labels of the typed image of the entry read from the
turns of the oracle value exist** (`routeQt_table_readVals`). -/
theorem routeQt_slotLabels_isSome (hA1 : A 1 = 1) (hact : ∀ g, act 1 g = g)
    (hwp : ∀ c, IsWordNode c → wp c = turnCoords (datumExpansionAt lo₀ hd₀ rail table₀) (letterCupOf lo₀ hd₀) ws c)
    (Or Ir : ℕ → DecoSel RT RT.Perms) {lab : ℕ} {a b : ℕ × Bool} {y : List (Fin d)} {off : ℕ} {ρ : H}
    (h : routeQt T readers act PT DT lo₀ hd₀ rail table₀ ws trLabel hr code A lo' tl hrL wp (laws := laws)
      (mat := mat) Or Ir (.table lab a b) y off ρ)
    (e : OExpr R₀.signature ((portWordAt ws a).map lo₀) ((portWordAt ws b).map lo₀)) (hU : Expr.Untwisted T.σ e)
    (he : table₀ lab (portWordAt ws a) (portWordAt ws b) = some e) :
    (slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU)
      (selTurns hr (DecoSel.den PT DT (Or off)))).isSome = true := by
  obtain ⟨ℓ', hℓ'⟩ := slotLabels_isSome (laws := laws)
    (routeQt_table_readVals T readers hreaders act PT DT I lo₀ hd₀ rail table₀ ws trLabel hr code A lo' tl hrL wp hA1
      hact hwp Or Ir h e hU he)
  exact Option.isSome_iff_exists.mpr ⟨ℓ', hℓ'⟩

end Tables

section Addresses

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)

end Addresses

end SymPlGH.Record.Direct

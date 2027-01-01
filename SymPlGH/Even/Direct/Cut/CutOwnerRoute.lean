module

public import SymPlGH.Even.Direct.Cut.CutOwnerLifts
public import SymPlGH.Even.Direct.Cut.CutGraphUnique
public import SymPlGH.Even.Direct.Cut.CutRunData
public import SymPlGH.Even.Direct.Elim.ElimOwnerInLifts

/-!
# The ends of the owners of a terminal state typed by the cut graph

Lemmas 14.23 and 14.34, at the typed datum (Lemma 14.37).

At every leaf assignment the equations of the cut graph of a terminal state are solved by the values read off the
starting nodes at some assignment of frames (`pathSol_wOf_final`): the elimination pulls the unit frames of the final
node back to frames of the starting nodes, and the values read there solve the equations
(`pathSol_of_simFinal`). Every solution agrees with these values on the ends (`pathSol_unique`), so the member of a
solution at an end of an owner is the owner value of the end, read at the variables and the frames of its vertex. The
segment of a letter of an owner is a letter node, so the one-letter piece of an end carries no decoration, its start
is the start of the letter of the program at the end, and its letter is that letter, dualized at an end reading it
dualized. So an end of an owner typed in its recipe at its owner value is typed by every solution
(`endPuts_own_terminal`).

The source word of a transport is read at its input letter by letter, each letter at its first end, forward, under
the unit (`inputRead_item`). So the lifts of the places of the inputs give the read letters the sorts the lifts of
their ends give them as soon as the lift of the place `k` of the input of a transport is the lift of the end of the
letter `k` of its source (`inputLifts_of_ends`). The lift of the place `k` of a reference is the permutation of the
letters before it times the lift of the reference (`usedLifts_ref_getD`), and the lift of the end of the letter `k`
of the source of a coupon is the lift of the place `k` of the source word at the right lift of the coupon
(`cutLift_coupon_src`). A reference reading the source word of a transport, at the input lifts of the table node of
the transport in its compiled recipe, uses at its place `k` the lift of the end of the letter `k` of the source
(`usedLifts_coupon_src`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## The solution read off the starting nodes -/

section Final

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState) {G : Type} [Group G] (leaf : ℕ → G)

end Final

/-! ## The ends of the owners -/

section Owners

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)
  {RT : RecordDatum L} {H : Type} [Group H] (TL : LiftedLetters RT R.letters H)
  {tl : Letter → H → Letter} {loT : Letter → Fin RT.letters}

end Owners

/-! ## The lifts of the places of the inputs -/

section Inputs

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState)

variable {RT : RecordDatum L} {H : Type} [Group H] (TL : LiftedLetters RT R.letters H)

end Inputs

section RefLifts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (P : DecoProgram)

/-- **The lift of the place `k` of a reference** is the permutation of the letters of its word before the place times
the lift of the reference. -/
theorem usedLifts_ref_getD {M : Type} (j : ℕ) (x : M) (b : Bool) (ls : List H) {k : ℕ}
    (hk : k < (decoWordAt P j b).length) :
    (usedLifts T lo P (.ref j x b : DecoSel R₀ M) ls).getD k 1 =
      wordPerm T.σ ((((decoWordAt P j b).map Prod.fst).map lo).take k) * ls.headD 1 := by
  simp only [usedLifts, refLiftL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some]
  rw [ite_eq_right (by omega)]

end RefLifts

section CouponLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
  (NT : NodeTables R.signature) (Dd : ReplayDeco) (p : MacroState)
  {RT : RecordDatum L} {H : Type} [Group H] (TL : LiftedLetters RT R.letters H)

/-- **The lift of the end of a letter of the source of a coupon** of an owner recipe is the lift of its place in the
source word at the right lift of the coupon. -/
theorem cutLift_coupon_src (ρ : ℕ → H) (lt : ℕ → ℕ → ℕ → H) {s k v : ℕ} {r : Recipe}
    (hown : ownerOf p s = some (v, r)) (hnd : r.addresses.Nodup) {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r)
    (hs : c.2.1 = s) :
    cutLift X NT Dd p TL ρ lt (.own (s, k) false) =
      placeLift TL.σ (outLettersC X (Dd.words p) (.identity (Dd.raOf p s, false) : CExpr R.signature))
        (atomLift TL X (Dd.words p) NT (Dd.raOf p) (Dd.cutsAt p) r (ρ v) s) k := by
  have hd := endDual_coupon_atom r hnd c hc ((s, k), false) (Or.inl hs.symm)
  simp only [cutLift, hown, hd, Bool.false_eq_true, ↓reduceIte]
  rw [endLift_coupon_atom r hnd c hc (ρ v) ((s, k), false) (Or.inl hs.symm)]
  obtain ⟨l, s', t⟩ := c
  simp only at hs
  subst hs
  simp only [endLift]
  split_ifs with h
  · subst h
    rfl
  · rfl

/-- **A reference reading the source word of a transport at the input lifts of its table node uses the lifts of the
ends of the source letters** (Lemma 14.24): the input lift of the table node of a coupon of list `1` of an owner
recipe is the lift of the first place of its source word at the right lift of the coupon, and the lift of the end of
the letter `k` of the source is the permutation of the letters before it times that lift. -/
theorem usedLifts_coupon_src (ρ : ℕ → H) (lt : ℕ → ℕ → ℕ → H) {s v : ℕ} {r : Recipe}
    (hown : ownerOf p s = some (v, r)) (hnd : r.addresses.Nodup) {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r)
    (hs : c.2.1 = s) (hl : NT.listOne c.1 = true) {M : Type} (P' : DecoProgram) (j : ℕ) (x : M) (b : Bool)
    (hW : ((decoWordAt P' j b).map Prod.fst).map X.letterOf =
      outLettersC X (Dd.words p) (.identity (Dd.raOf p s, false) : CExpr R.signature))
    (ls : List H)
    (hls : ls = (inLiftsC (inPC TL X (Dd.words p)) (outPC TL X (Dd.words p)) (ρ v)
      (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r)).getD
        (atomWord (Dd.words p) NT (Dd.raOf p) (Dd.cutsAt p) r c.2.2 +
          inWords NT (Dd.words p) c.1 (Dd.raOf p c.2.1) (Dd.raOf p c.2.2)) [])
    {k : ℕ} (hk : k < (decoWordAt P' j b).length) :
    (usedLifts TL X.letterOf P' (.ref j x b : DecoSel R M) ls).getD k 1 =
      cutLift X NT Dd p TL ρ lt (.own (s, k) false) := by
  have hst : c.2.1 ≠ c.2.2 := recipeTriples_src_ne_tgt r hnd c hc
  rw [usedLifts_ref_getD TL X.letterOf P' j x b ls hk, cutLift_coupon_src X NT Dd p TL ρ lt hown hnd hc hs, hls,
    inLiftsC_table_atom r hnd hc hl (ρ v) false, hW, ← hs, atomLift_src_eq r hnd c hc (ρ v)]
  obtain ⟨l, s', t⟩ := c
  simp only at hst ⊢
  simp only [endLift, hst, ↓reduceIte, List.headD_cons, placeLift, List.take_zero]
  rw [wordPerm_nil, one_mul]

end CouponLifts

end CutGraph

end SymPlGH.Record.Direct

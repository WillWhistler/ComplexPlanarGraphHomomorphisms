module

public import SymPlGH.Even.Direct.CapsOffRailsRoute
public import SymPlGH.Even.Direct.RecipeCupsOff
public import SymPlGH.Even.Direct.RecipeReadsUnsummed
public import SymPlGH.Even.Direct.Route.RouteRailSummed
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandCompat

/-!
# The turn slots of the compressed expression of the route lie off the rails

Lemma 14.34: the physical rails are auxiliary letters. Their own data do not
create reader variables; the rails are never selected at a block, and a rail cap itself is unread
(Lemmas 14.36 and 14.37); Lemmas 14.23 and 14.37.

The rail flags of the turn coordinates of a compressed expression (`railMask`) mark the letters of the read cups and of
the caps reading slots that are rail letters. They are all off when the cups close words off the rails
(`CExpr.CupsOffRailsC`) and the caps reading slots read no summed letter, every rail letter being summed
(`railMask_eq_false`). The cups of a compiled expression are those of its recipes and of the rotations of its
elimination: the coupons, the compiled caps and the readers of the strand starts hold no cup
(`cupsOffRailsC_couponExpr`, `cupsOffRailsC_cutCap`, `cupsOffRailsC_withReads`), a rotation cups the word of a ribbon
(`cupsOffRailsC_rotNode`), so the compressed expression of a state has its cups off the rails when its owners have
and its ribbons are off the rails (`cupsOffRailsC_compressReplayC`). At the respelled terminal state of the route the
owners close words off the rails at their cups and the ribbons are old (`routeCompress_cupsOffRailsC`), so no turn
coordinate of the compressed expression of the route lies on a rail (`railMask_route_false`). A turn tuple agreeing
with another off the rail coordinates is then that tuple (`eq_of_railMask_false`), and compatibility passes to it
(`strandCompatibleCL_of_railMask_false`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## Cups off the rails -/

section Cups

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram) (rail : Letter → Bool)

end Cups

/-! ## The elimination of the drawing -/

section Elimination

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram) (rail : Letter → Bool) (e0 : ℕ) (addr : ℕ → ℕ)

end Elimination

/-! ## The compressed expression of a state -/

section State

variable {n : ℕ} {S : CouponSignature n} {K : Type} [Field K] [StarRing K]

end State

/-! ## The rail flags of the turn coordinates -/

section Mask

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]) (rail : Letter → Bool)

variable {X ws letterCup rail}

end Mask

/-! ## Compatibility at the tuple with reset rails -/

section Compat

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)

end Compat

/-! ## At the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **A rail of the route is a summed letter of the route datum** (Lemmas 14.36 and 14.37). -/
theorem routeSm_letterOf_rail (a : Letter) (ha : routeRail X a = true) :
    RouteCoupons.routeSm (routeKeyData X (routeTyping X)) ((routeEx X).letterOf a) = true := by
  unfold RouteCoupons.routeSm
  exact decide_eq_true (routeRailIn X (routeTyping X) a ha)

end Route

end SymPlGH.Record.Direct

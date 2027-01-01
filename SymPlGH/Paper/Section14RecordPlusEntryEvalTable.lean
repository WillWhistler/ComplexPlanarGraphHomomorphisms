module

public import SymPlGH.Paper.Section14RecordPlusEntryEvalForced
public import SymPlGH.Even.Direct.RouteCore.RouteCoreTyped
public import SymPlGH.Even.Direct.Route.RouteRailNatural
public import SymPlGH.Even.Direct.Route.RouteLiftedU

/-!
# The crossings of the expansion `D⁺` are untwisted (Section 14.10, proof of Lemma 14.23)

The colours and their duals have permutation one, so every crossing of a colour with a letter has the
same permutation of the lifts on its two words (`plusUntwisted_cross`), and every entry of the table of the crossings
is untwisted (`plusCrossTable_untwisted`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (routePerm X) (plusCore X R ex)



/-- Two letters, one of permutation one, have the same permutation in either order. -/
theorem wordPerm_swap_of_one {n : ℕ} {V : Type} [Group V] (σ : Fin n → V) (a b : Fin n) (ha : σ a = 1) :
    wordPerm σ [a, b] = wordPerm σ [b, a] := by
  simp only [wordPerm_cons, wordPerm_nil, ha, one_mul, mul_one]

/-- **The colours and their duals have permutation one**. -/
theorem plusSigma_colour (s c : Bool) : (𝐓𝐋𝐔).σ (plusLo X R ex (colourAt X R s c)) = 1 := by
  have hmem : (routeTable X R).L.strand s ∈ (routeKeyData X R).names := (routeStrand_names X R s).1
  rw [routeLifted_σ_lo_canon (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routePerm X) (plusCore X R ex)]
  have hc : canonLetter (routeKeyData X R).names (colourAt X R s c) = colourAt X R s c :=
    Prod.ext (canonName_of_mem hmem) rfl
  rw [hc]
  exact tablePerm_strand D DL DR C X.fixed X.finite s c

/-- **A crossing of a colour with a letter is untwisted**: the colour has permutation one. -/
theorem plusUntwisted_cross (s c dir inv : Bool) (y : Letter) (h : PlusKey.cross s c dir inv y ∈ plusKeysAt X R ex) :
    RouteUntwisted (plusTD X R ex) (plusCore X R ex) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (keyCoupon X R ex (.cross s c dir inv y) h) := by
  unfold RouteUntwisted
  have h1 := plusSigma_colour X R ex s c
  cases dir
  · have hw : plusWords (routeTable X R) (routeKeyData X R) (.cross s c false inv y) =
        ([colourAt X R s c, y], [y, colourAt X R s c]) := rfl
    rw [keyCoupon_input, keyCoupon_output, hw]
    exact wordPerm_swap_of_one _ _ _ h1
  · have hw : plusWords (routeTable X R) (routeKeyData X R) (.cross s c true inv y) =
        ([y, colourAt X R s c], [colourAt X R s c, y]) := rfl
    rw [keyCoupon_input, keyCoupon_output, hw]
    exact (wordPerm_swap_of_one _ _ _ h1).symm

/-- **Every entry of the table of the crossings is untwisted**. -/
theorem plusCrossTable_untwisted (u v : Word)
    {e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))}
    (he : crossTable X R ex u v = some e) : Expr.Untwisted (𝐓𝐋𝐔).σ e :=
  untwisted_of_forcedRBy (good := RouteUntwisted (plusTD X R ex) (plusCore X R ex) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X)) (fun _ h => h) e
    (forcedRBy_crossTable_of X R ex (fun s c dir y _ h => plusUntwisted_cross X R ex s c dir false y h) u v he)

end SymPlGH.Paper.Section14Record

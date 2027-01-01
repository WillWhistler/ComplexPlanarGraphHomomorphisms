module

public import SymPlGH.Paper.Section14RecordPlusEntryDecoLive
public import SymPlGH.Paper.Section14RecordPlusEntryEvalTableT
public import SymPlGH.Even.Direct.Route.RouteLiftCover

/-!
# The tuple and the turns determine a labelling of `D⁺` (Section 14.10, Lemma 14.47; Lemma 14.37)

Every label of the closed expansion `D⁺` is a variable (the label of an occurrence, the slot at the start of a run),
a turn slot of a word node (the reader slots of a read cup, of a read cap and of the colour read by a crossing entry of
the table), or fixed by consistency at its lift: the crossings of the colours with old letters are natural at every
lift (`plusTableT_forcedRByT`), and so are the genuine cups and caps of the letters. So two consistent labellings at
the root lift that agree with one tuple at the variables and with one list of turns at the turn coordinates are equal
(`plusTurnsDetermine`, the field `huniq` of the entry at a tuple).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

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
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (routePerm X) (plusCore X R ex)

/-- **The turn coordinates of the expansion `D⁺`**: the reader slots of its read cups after the genuine cups of the
letters, of its read caps and of the colours read by the entries of its table (`turnCoords`). -/
abbrev plusWp (ws : WordProgram) : CExpr (plusRD X R ex).signature → List ℕ :=
  turnCoords (plusX X R ex) (letterCupOf (R := plusRD X R ex) (plusLo X R ex)
    ((plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜))) ws

/-- **Every label of an expansion of `D⁺` is a variable, a turn slot or fixed by consistency** (Lemma 14.47;
Lemma 14.37), at every compressed expression, every word program and every lift. -/
theorem plusExpansion_cover (ws : WordProgram) (c : CExpr (plusRD X R ex).signature) (ρ : Equiv.Perm 𝐕)
    {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (E, ps)) :
    ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2 →
      (j ∈ ps ∨ j ∈ wordCoords ws (plusX X R ex) (plusWp X R ex ws) c) ∨
        (𝐓𝐋𝐔).FreeCoord (plusTD_laws X R ex) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) ρ E.2.2 j :=
  routeExpansion_cover (plusCore X R ex) (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusTD_laws X R ex) (plusTwist X R ex)
    (fun _ => false) (plusTableT X R ex) (plusCore_rangeSection X R ex) (plusTD_rangeSection X R ex)
    (tablePerm_dual D DL DR C X.fixed X.finite) (plusTwist_laws X R ex).one (plusTableT_forcedRByT X R ex) ws c ρ hE

/-- **The tuple and the turns determine a consistent labelling of `D⁺`** (`huniq`; Lemma 14.47, Lemma 14.37):
two labellings of the closed expansion consistent at the root lift, agreeing with one tuple at the variables and with
one list of turns at the turn coordinates, are equal. -/
theorem plusTurnsDetermine {d : ℕ} (readers : Fin (plusRD X R ex).letters → ℕ)
    (code : (plusTDatum X R ex).Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d)
    (act : Equiv.Perm 𝐕 → (plusTDatum X R ex).Perms → (plusTDatum X R ex).Perms) (ws : WordProgram)
    (c : CExpr (plusRD X R ex).signature) {e : OExpr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], e⟩, ps)) :
    TurnsDetermine code hrL (plusX X R ex) ws (plusWp X R ex ws) c e ps
      ((plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
        ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) act readers 1 e) :=
  fun ℓ ℓ' y τ hc hc' hy hy' hτ hτ' =>
    (𝐓𝐋𝐔).eq_of_cons_of_agrees code hrL 1 e ps (wordCoords ws (plusX X R ex) (plusWp X R ex ws) c)
      (plusExpansion_cover X R ex ws c 1 hE) ℓ ℓ' y τ hc hc' hy hy' hτ hτ'

end SymPlGH.Paper.Section14Record

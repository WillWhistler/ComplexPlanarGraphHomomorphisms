module

public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowDetermine
public import SymPlGH.Even.Direct.ConsistentCompletion
public import SymPlGH.Paper.Section14RecordPlusEntryCouponOutputs
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkDomain

/-!
# The oracle of `D⁺` is reached (Section 14.10, Lemma 14.47; Lemma 14.37)

A tuple of the domain of an entry and the turn tuple of a fitting oracle, whose values at the word nodes read the
letters of the readers there, have a common labelling of the closed expansion `D⁺`, consistent at the root lift
(`exists_consistent_agrees`): the prescribed member at every occurrence, the prescribed slot at every reader and at
every turn slot, and the list that consistency forces everywhere else. So the oracle is reached (`plusTurnsReached`,
the field `hdef` of the entry at a tuple).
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

/-- **The letters of the untyped datum of `D⁺` have readers.** -/
theorem plusRD_readerCount_pos (a : Fin (plusRD X R ex).letters) : 0 < (plusRD X R ex).readerCount a := by
  rw [← plusTD_readerCount_lifted X R ex 𝐟 𝐜 (routePerm X) 1 a]
  exact plusTD_readerCount_posT X R ex _

/-- **The oracle of `D⁺` is reached** (`hdef`; Lemma 14.47, Lemma 14.37): at a tuple of the domain, a fitting
oracle whose values at the word nodes read the letters of the readers there has a consistent labelling of the closed
expansion at the root lift agreeing with the tuple at the variables and with the oracle at the turn coordinates. -/
theorem plusTurnsReached {d : ℕ} (code : (plusTDatum X R ex).Perms ↪ Fin d)
    (hr : ∀ a, (plusTDatum X R ex).readerCount a ≤ d) (hrL : ∀ a, (plusRD X R ex).readerCount a ≤ d)
    (act : Equiv.Perm 𝐕 → (plusTDatum X R ex).Perms → (plusTDatum X R ex).Perms) (ws : WordProgram)
    (A : SelAlg (plusTDatum X R ex)) (tw : ℕ → A.Sel) (Q : CExpr (plusRD X R ex).signature → A.Sel → Prop)
    (c : CExpr (plusRD X R ex).signature) {e : OExpr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], e⟩, ps))
    (hfit : OracleFits (plusWp X R ex ws) A tw Q c 0)
    (hQ : ∀ g : CExpr (plusRD X R ex).signature, IsWordNode g → ∀ {E : Σ u v, OExpr (plusRD X R ex).signature u v}
      {qs : List ℕ}, CExpr.expandVars (plusX X R ex) ws g = some (E, qs) → ∀ σt : A.Sel,
        (A.den σt).length = (plusWp X R ex ws g).length → Q g σt →
        List.Forall₂ (fun p t => ∃ a, (Expr.kindIdx E.2.2)[p]? = some a.succ ∧ t.val < (plusRD X R ex).readerCount a)
          (plusWp X R ex ws g) (selTurns hr (A.den σt)))
    (z : Fin ps.length → Fin d)
    (hz : RouteDom (plusRD X R ex).readerCount code
      (fun k ρ => (plusTDatum X R ex).LiftNatural (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
        ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) ρ k)
      (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) c (List.ofFn z)) :
    TurnsReached code hr hrL (plusX X R ex) ws (plusWp X R ex ws) A tw c e ps
      ((plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
        ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) act
        (plusRD X R ex).readerCount 1 e) z :=
  exists_consistent_agrees (plusTDatum X R ex) (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X R ex))
    (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) act (plusRD X R ex).readerCount
    (plusRD_readerCount_pos X R ex) code hrL (plusX X R ex) ws (plusWp X R ex ws)
    (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (fun g _ _ hg => outPC_eq_wordPerm (𝐓𝐋𝐔) (plusX X R ex) ws g hg)
    (turnCoords_lt (fun _ => rfl)) (fun g _ => turnCoords_nodup (plusX X R ex) _ ws g) hE hz
    (forall₂_kindIdx_oracleTurns hr (plusX X R ex) ws (plusRD X R ex).readerCount (turnCoords_lt (fun _ => rfl)) hQ c hE 0
      hfit)

end SymPlGH.Paper.Section14Record

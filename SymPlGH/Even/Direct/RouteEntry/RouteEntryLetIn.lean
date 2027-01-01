module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryLeafShort
public import SymPlGH.Even.Direct.TD.TDWalkConds
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryAt

/-!
# The letters of the inputs of the leaves and blocks of the walk at the relift, and the outputs of the leaves

Lemmas 14.36 and 14.37, at the lifts of the letters (Section 14).

The condition of the walk at the relift at a leaf (`TDWalkC'`) and at a block (`TDWalkC`) asks the letters of the
input word of the node on its input (`LetIn`) and, outside the island cores, a condition at the node; where that
condition gives the expansion of the node, the leaf expands with the letters of its input word on its input
(`hletO_of_tdWalkC'`, `hletF₁_of_tdWalkC`), and at a block reading an occurrence by a layer of readers its input has
the input letters of the coupon and the layer is the output word of the coupon (`hletF₂_of_tdWalkC`): the premises of
`hshO_relift`, `hshF₁_relift`, `hshF₂_relift`. An output handle retyping its outputs outputs the output selections
where the handle does (`hout_rtOut`, from `den_rtOut`): the field `hout` of the facts of the evaluator at the handle
of the walk.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Relift

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (xl : Letter → Fin R₀.letters) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  {Am : H → Matrix RT.Reg RT.Reg L.K} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T Am act readers hreaders τ) (P₁ : DecoProgram) (D₀ : DecoReading R₀)
  (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a) (vz : ℕ → RT.Perms) (κ : ℕ → H)
  (hunlo : ∀ l a, un (T.lo l a) = a) (hlo : ∀ x l, loT (tl x l) = T.lo l (xl x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (xl x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (xl (dualLetter x)) = (T.σ (xl x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)
  {d : ℕ} (X : CompressedExpansion R₀.signature) (ws : WordProgram) (outP : CExpr R₀.signature → H)
  (carriesC : Fin R₀.signature.coupons → Bool) (isIslandC : CExpr R₀.signature → Bool) (y : List (Fin d))
  (c : CExpr R₀.signature)

local notation "PT" => typedDecoProgram T xl tl P₁
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT un hcount vz P₁ act κ
set_option quotPrecheck false in
local notation "ART" => liftSelReliftTD xl tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS
set_option quotPrecheck false in
local notation "HC" => refCons_typed T un xl tl P₁ (DT) hmate hdual
  (hlo : ∀ x l, (DT).lo (tl x l) = T.lo l (xl x)) hunlo
set_option quotPrecheck false in
/-- Retyping keeps the untyped selected words at the typed program. -/
local notation "RTD" => untypeSel_den_retypeRef xl tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual
set_option quotPrecheck false in
/-- The condition of the walk at the relift at a leaf. -/
local notation "CW'" => TDWalkC' T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (RTD) X ws outP
set_option quotPrecheck false in
/-- The condition of the walk at the relift at a block. -/
local notation "CW" => TDWalkC T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (RTD) X ws outP carriesC
  isIslandC

/-- **Under the condition of the walk at a leaf the leaf expands with the letters of its input word on its input**,
where the condition `Qo` at a node gives its expansion (the premise `hlet` of `hshO_relift`). -/
theorem hletO_of_tdWalkC' (Qo : CExpr R₀.signature → List (Fin d) → ℕ → H → Prop)
    (hexp : ∀ s y' off ρ, Qo s y' off ρ → ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X ws s = some (E, ps)) :
    ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → ∀ off ρ (τ' : (ART).Sel),
      CW' Qo s (EvenProg.yseg y v s) off ρ τ' → ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
        CExpr.expandVars X ws s = some (E, ps) ∧ TSel.letters ((ART).den τ') = E.1 := by
  intro s q v _ _ off ρ τ' hC
  obtain ⟨E, ps, hE⟩ := hexp s _ off ρ (NodesFit.here outP s _ off ρ hC.1)
  exact ⟨E, ps, hE, hC.2 hE⟩

/-- **Under the condition of the walk at a leaf block the block expands with the letters of its input word on its
input**, where the condition `Qt` at a node gives its expansion (the premise `hlet` of `hshF₁_relift`). -/
theorem hletF₁_of_tdWalkC (Qt Qb Qo : CExpr R₀.signature → List (Fin d) → ℕ → H → Prop)
    (hexp : ∀ s y' off ρ, Qt s y' off ρ → ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X ws s = some (E, ps)) :
    ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → EvenProg.BlockL carriesC isIslandC s →
      ∀ off ρ h t (σ : (ART).Sel), CW Qt Qb Qo s (EvenProg.yseg y v s) off ρ h t σ →
        ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
          CExpr.expandVars X ws s = some (E, ps) ∧ TSel.letters ((ART).den σ) = E.1 := by
  intro s q v _ _ _ off ρ h t σ hC
  obtain ⟨E, ps, hE⟩ := hexp s _ off ρ (NodesFitB.here outP isIslandC s _ off ρ hC.1)
  exact ⟨E, ps, hE, hC.2.2 hE⟩

/-- **Under the condition of the walk at a block reading an occurrence by a layer of readers, the input of the block
has the input letters of the coupon and the layer is the output word of the coupon**, where the condition `Qt` at a
node gives its expansion (the premise `hlet` of `hshF₂_relift`). -/
theorem hletF₂_of_tdWalkC (Qt Qb Qo : CExpr R₀.signature → List (Fin d) → ℕ → H → Prop)
    (hexp : ∀ s y' off ρ, Qt s y' off ρ → ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X ws s = some (E, ps)) :
    ∀ k ls q v, EvenProg.SubAt c 0 0 (.comp (.occ k) (.select ls)) q v → ∀ off ρ h t (σ : (ART).Sel),
      CW Qt Qb Qo (.comp (.occ k) (.select ls)) (EvenProg.yseg y v (.comp (.occ k) (.select ls))) off ρ h t σ →
        TSel.letters ((ART).den σ) = R₀.signature.input k ∧ ls = R₀.signature.output k := by
  intro k ls q v _ off ρ h t σ hC
  obtain ⟨E, ps, hE⟩ := hexp _ _ off ρ (NodesFitB.here outP isIslandC _ _ off ρ hC.1)
  have hL := hC.2.2 hE
  obtain ⟨u, w', w, e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv hE
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hf hg
  obtain ⟨hf1, -⟩ := hf
  obtain ⟨hg1, -⟩ := hg
  refine ⟨hL.trans (congrArg Sigma.fst hf1).symm, ?_⟩
  exact (congrArg Sigma.fst hg1).trans
    (congrArg (fun x : Σ u v, OExpr R₀.signature u v => x.2.1) hf1).symm

end Relift

section Hout

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {readers : Fin R₀.letters → ℕ}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a} {act : H → RT.Perms → RT.Perms}
  (xl : Letter → Fin R₀.letters) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  {Am : H → Matrix RT.Reg RT.Reg L.K} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T Am act readers hreaders τ) (P₁ : DecoProgram) (D₀ : DecoReading R₀)
  (un : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a) (vz : ℕ → RT.Perms) (κ : ℕ → H)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hlo : ∀ x l, loT (tl x l) = T.lo l (xl x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (xl x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (xl (dualLetter x)) = (T.σ (xl x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (wp : CExpr R₀.signature → List ℕ)
  {A : SelAlg RT} (Q : CExpr R₀.signature → A.Sel → Prop) (tw : ℕ → A.Sel)
  (Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → Prop)
  (outSelL : H → ∀ {u v : List (Fin R₀.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e →
    List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a)))

set_option quotPrecheck false in
local notation "ART" => liftSelReliftTD xl tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS

end Hout

end SymPlGH.Record.Direct

module

public import SymPlGH.Even.Direct.TD.TDWalkConds
public import SymPlGH.Even.Direct.RouteCore.RouteCoreRelift
public import SymPlGH.Even.Direct.LiftSelReliftCuts

/-!
# The re-lift of the outputs of the walk under the conditions of the walk

Lemmas 14.36 and 14.37, at the typed datum, read in the labelled frame of Lemmas 14.24 and 14.34. In
the relifting algebra at the typed decorated program (`liftSelReliftTD`), with the output handle retyping its
outputs (`rtOut`), the outputs of the first arms of the composites keep the re-lift of the inputs of the second arms
(`EvenProg.CompRelifts`, the premise `hone` of the walk) wherever the conditions of the walk at the typed datum flow
(`TDWalkC`, `TDWalkC'`) under the laws of the walk (`TDWalkLaws`): the condition `OK` of the re-lift is the condition of
the outputs (`TDOutOK`), passed to the arms of the composites and the tensor products (`tdOutOK_comp`,
`tdOutOK_tensor`), giving at the leaves the permutations of the output words (`tdOutOK_leafPerm`), and holding at the
first arm of every composite visited by the walk, whose output word is the input word of the second arm
(`tdWalk_flowOK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Relift

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (P : DecoProgram) (D₀ : DecoReading R₀) (untyped : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (vals : ℕ → RT.Perms) (κ : ℕ → H)
  (hun : ∀ x, RT.readerCount x = readers (untyped x)) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)

local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT untyped hcount vals P act κ
set_option quotPrecheck false in
local notation "ART" => liftSelReliftTD lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS
set_option quotPrecheck false in
local notation "HC" => refCons_typed T untyped lo tl P DT hmate hdual hlo hunlo
set_option quotPrecheck false in
local notation "HR" => untypeSel_den_retypeRef lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual
set_option quotPrecheck false in
local notation "HO" => rtOut lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS

variable {S : CouponSignature R₀.letters} {d : ℕ} (X : CompressedExpansion S) (ws : WordProgram)
  (code : RT.Perms ↪ Fin d) (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool)

include hτ in
/-- **Under the laws of the walk the outputs of the first arms of the composites keep the re-lift** (the premise `hone`
of the walk at the output handle `rtOut Hout` of the relifting algebra; Lemmas 14.34, 14.36 and 14.37), for the
conditions `TDWalkC` and `TDWalkC'` passed along the walk and any invariant of the terms. -/
theorem compRelifts_tdWalk [RT.PrincipalReaders] (Hout : CExpr S → List (Fin d) → ℕ → H → (ART).Sel → (ART).Sel)
    {Qt Qb Qo : CExpr S → List (Fin d) → ℕ → H → Prop}
    (W : TDWalkLaws T readers hreaders untyped hun act PT DT hunlo hS HC lo P HR X ws inProgram outP (HO Hout) Qt Qo)
    (Inv : (ART).Sel → Prop) :
    EvenProg.CompRelifts code act inProgram outP ws (ART) (HO Hout) carries isIslandC Inv
      (TDWalkC T readers hreaders untyped hun act PT DT hunlo hS HC lo P HR X ws outP carries isIslandC Qt Qb Qo)
      (TDWalkC' T readers hreaders untyped hun act PT DT hunlo hS HC lo P HR X ws outP Qo) T.σ :=
  compRelifts_rtOut lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS code inProgram outP ws Hout
    (TDOutOK T readers hreaders untyped hun act PT DT hunlo hS HC lo P HR X ws outP Qt Qo)
    (fun _ _ _ _ _ _ h => tdOutOK_comp W h) (fun _ _ _ _ _ _ h => tdOutOK_tensor W h _ _)
    (fun c hc y off ρ σ h => by
      rw [← den_rtOut lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS Hout c y off ρ σ]
      exact tdOutOK_leafPerm W hc h)
    carries isIslandC Inv _ _ T.σ (fun _ _ _ _ _ _ _ _ _ hi ho hF => tdWalk_flowOK W hi ho hF)

include hτ in
/-- **At a composite where the condition along the output holds, the output of the first arm keeps the re-lift** (the
field `hcQ` of the walk of a text of the route; Lemma 14.34), under the laws of the walk at the output handle
retyping
its outputs. -/
theorem compRelift_tdWalkC' [RT.PrincipalReaders] (Hout : CExpr S → List (Fin d) → ℕ → H → (ART).Sel → (ART).Sel)
    {Qt Qo : CExpr S → List (Fin d) → ℕ → H → Prop}
    (W : TDWalkLaws T readers hreaders untyped hun act PT DT hunlo hS HC lo P HR X ws inProgram outP (HO Hout) Qt Qo)
    {f g : CExpr S} {y : List (Fin d)} {off : ℕ} {ρ : H} {σ : (ART).Sel}
    (hJ : TDWalkC' T readers hreaders untyped hun act PT DT hunlo hS HC lo P HR X ws outP Qo (.comp f g) y off ρ σ) :
    (ART).move 1 (permLift (inProgram g) ρ) (outOL code act inProgram outP ws (ART) (HO Hout) f (y.take (nVars f)) off ρ
        ((ART).move 1 (permLift (inProgram f) ρ) σ)) =
      outOL code act inProgram outP ws (ART) (HO Hout) f (y.take (nVars f)) off ρ ((ART).move 1 (permLift (inProgram f) ρ) σ) := by
  have hO := tdOutOK_move (tdOutOK_of_tdWalkC' W hJ) 1 (permLift (inProgram f) ρ)
  obtain ⟨hOf, -, -⟩ := tdOutOK_comp (code := code) W hO
  obtain ⟨⟨E, ps, hE⟩, -, -⟩ := hO
  obtain ⟨u, v, w, e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv hE
  have hio : inProgram g = outP f := by rw [W.inP_eq g hg, W.outP_eq f hf]
  apply Subtype.ext
  rw [liftSelRelift_move_one_val _ _ _ _ _ _ _ _ _ _ _ _ _ _ (act_mul_of hτ.act), hio]
  exact retypeRef_outOL lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS code inProgram outP ws (HO Hout)
    (TDOutOK T readers hreaders untyped hun act PT DT hunlo hS HC lo P HR X ws outP Qt Qo)
    (fun _ _ _ _ _ _ h => tdOutOK_comp W h) (fun _ _ _ _ _ _ h => tdOutOK_tensor W h _ _)
    (fun c hc y off ρ σ h => retypeRef_rtOut lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS Hout
      c y off ρ σ (by
        rw [← den_rtOut lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS Hout c y off ρ σ]
        exact tdOutOK_leafPerm W hc h))
    f _ _ _ _ hOf

include hunlo hlo hdual hmate in
/-- **At a tensor product where the condition along the output holds, the moves at the arms are those of the inputs
of the arms** (the field `htQ` of the walk of a text of the route): the part of the moved input read by the left arm,
moved by the top label of the right arm, is its input moved by `1`, and the rest of the moved input is the input of
the right arm moved by `1`, in the relifting algebra. -/
theorem tensorMoves_tdWalkC' [RT.PrincipalReaders] {HoutL : CExpr S → List (Fin d) → ℕ → H → (ART).Sel → (ART).Sel}
    {Qt Qo : CExpr S → List (Fin d) → ℕ → H → Prop}
    (W : TDWalkLaws T readers hreaders untyped hun act PT DT hunlo hS HC lo P HR X ws inProgram outP HoutL Qt Qo)
    (hact1 : ∀ t, act t 1 = 1) (hact' : ∀ g, act 1 g = g)
    {f g : CExpr S} {y : List (Fin d)} {off : ℕ} {ρ : H} {σ : (ART).Sel}
    (hJ : TDWalkC' T readers hreaders untyped hun act PT DT hunlo hS HC lo P HR X ws outP Qo (.tensor f g) y off ρ σ) :
    (ART).move (topCL code act inProgram outP g (y.drop (nVars f)) ρ) (permLift (inProgram f) (permLift (outP g) ρ))
        ((ART).take (inLen ws f) ((ART).move 1 (permLift (inProgram (.tensor f g)) ρ) σ)) =
      (ART).move 1 (permLift (inProgram f) (permLift (outP g) ρ))
        ((ART).move (topCL code act inProgram outP g (y.drop (nVars f)) ρ * act (permTwist (inProgram g) (outP g) ρ) 1)
          (permLift (inProgram f) (permLift (outP g) ρ)) ((ART).take (inLen ws f) σ)) ∧
    (ART).drop (inLen ws f) ((ART).move 1 (permLift (inProgram (.tensor f g)) ρ) σ) =
      (ART).move 1 (permLift (inProgram g) ρ) ((ART).drop (inLen ws f) σ) := by
  constructor
  · rw [liftSelReliftTD_take_move lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS,
      liftSelReliftTD_move_move_lift lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS,
      liftSelReliftTD_move_move_lift lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS,
      hact1, mul_one, hact1, mul_one, inv_mul_cancel, hact', one_mul]
  · obtain ⟨E, ps, hE⟩ := W.expandsO _ y off ρ (NodesFit.here outP _ y off ρ hJ.1)
    obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_tensor_inv hE
    have hσu : ((ART).den σ).map Sigma.fst = u ++ u' := hJ.2 hE
    have hlen : inLen ws f = u.length := (inLen_spec X ws f hf).symm
    have e₀ : (((ART).den σ).take (inLen ws f)).map Sigma.fst = u := by
      rw [List.map_take, hσu, hlen, List.take_left' rfl]
    rw [liftSelReliftTD_drop_move lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS, e₀,
      W.inP_eq _ hE, W.inP_eq g hg]
    congr 1
    exact wordPerm_mul_leftLift_append T.σ u u' ρ

end Relift

end SymPlGH.Record.Direct

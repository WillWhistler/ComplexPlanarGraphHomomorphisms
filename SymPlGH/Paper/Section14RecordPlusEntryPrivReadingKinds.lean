module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingStartsKit
public import SymPlGH.Even.Direct.Route.RouteTDKappaP
public import SymPlGH.Even.Direct.Route.RouteEnvInCongr

/-!
# The kinds of the private copies of the reader variables (Section 14.10, Lemma 14.47; Lemma 14.37)

The kinds of the variables of a compressed expression (`CExpr.varKinds`) and the lifts of their readers (`varLifts`)
are read off the offsets of the lifts (`varKinds_eq_offsets`, `varLifts_eq_offsets`), and the kind at the lifts of the
coordinate of a variable of a closed expansion is the kind of its offset (`liftKind_var_offset`). So when the private
copies of the readers have the public start data (`PairLifts`), the private copy of a reader variable has at its
coordinate the kind of the public one (`liftKind_privCopy`, `liftKind_privVarOf`); at the kit this holds at the roots
of `D⁺` and its evaluation expression (`kit_liftKind_privVarOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)

section Generic

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

theorem selectOffsets_fst : ∀ ls : List (Fin R₀.letters), (selectOffsets T ls).map Prod.fst = ls.map some
  | [] => rfl
  | a :: w => by simp only [selectOffsets, List.map_cons, selectOffsets_fst w]

/-- **The kinds of the variables are the letters of their offsets.** -/
theorem varKinds_eq_offsets : ∀ c : CExpr R₀.signature,
    CExpr.varKinds c = (CExpr.liftOffsets T X ws c).map Prod.fst
  | .occ _ => rfl
  | .read _ => rfl
  | .select ls => (selectOffsets_fst T ls).symm
  | .comp f g => by
      simp only [CExpr.varKinds, CExpr.liftOffsets, List.map_append, varKinds_eq_offsets f, varKinds_eq_offsets g]
  | .tensor f g => by
      simp only [CExpr.varKinds, CExpr.liftOffsets, List.map_append, List.map_map, varKinds_eq_offsets f,
        varKinds_eq_offsets g]
      rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl

theorem getElem?_selectOffsets : ∀ (ls : List (Fin R₀.letters)) (j : ℕ) (hj : j < ls.length),
    (selectOffsets T ls)[j]? = some (some ls[j], (wordPerm T.σ (ls.drop j))⁻¹)
  | [], _, hj => absurd hj (by simp)
  | a :: w, 0, _ => rfl
  | a :: w, j + 1, hj => by
      simp only [selectOffsets, List.getElem?_cons_succ, List.getElem_cons_succ, List.drop_succ_cons]
      exact getElem?_selectOffsets w j (by simpa using hj)

theorem length_selectOffsets : ∀ ls : List (Fin R₀.letters), (selectOffsets T ls).length = ls.length
  | [] => rfl
  | a :: w => by simp [selectOffsets, length_selectOffsets w]

/-- **The lifts of the readers of the variables are the offsets of their lifts** times the right lift. -/
theorem varLifts_eq_offsets : ∀ (c : CExpr R₀.signature) (ρ : H),
    varLifts T (outPC T X ws) ρ c = (CExpr.liftOffsets T X ws c).map (fun x => x.1.map fun _ => x.2 * ρ)
  | .occ _, _ => rfl
  | .read a, ρ => by
      simp [varLifts, CExpr.liftOffsets, outPC, outLettersC, permLift, wordPerm]
  | .select ls, ρ => by
      apply List.ext_getElem?
      intro j
      simp only [varLifts, List.getElem?_map]
      rw [show CExpr.liftOffsets T X ws (.select ls) = selectOffsets T ls from rfl]
      by_cases hj : j < ls.length
      · rw [List.getElem?_range hj, getElem?_selectOffsets T ls j hj]
        simp only [Option.map_some, Option.some.injEq, outPC, outLettersC, permLift]
        have hsplit : wordPerm T.σ ls = wordPerm T.σ (ls.drop j) * wordPerm T.σ (ls.take j) := by
          conv_lhs => rw [← List.take_append_drop j ls]
          rw [wordPerm_append]
        rw [hsplit, mul_inv_rev, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by rw [length_selectOffsets]; omega)]
        rfl
  | .comp f g, ρ => by
      simp only [varLifts, CExpr.liftOffsets, List.map_append, varLifts_eq_offsets f ρ, varLifts_eq_offsets g ρ]
  | .tensor f g, ρ => by
      simp only [varLifts, CExpr.liftOffsets, List.map_append, List.map_map, varLifts_eq_offsets f,
        varLifts_eq_offsets g ρ]
      congr 1
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply, outPC, permLift, mul_assoc]
  | .table _ _ _, _ => rfl
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, _ => rfl

end Generic

section Kinds

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The kind at the lifts of the coordinate of a variable of a closed expansion is the kind of its offset.** -/
theorem liftKind_var_offset {c : CExpr R₀.signature} {e : OExpr R₀.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) {j : ℕ} {x : Option (Fin R₀.letters) × H}
    (hj : (CExpr.liftOffsets T X ws c)[j]? = some x) :
    (T.liftKinds 1 e).getD (ps.getD j 0) .unit = offsetKind T 1 x := by
  have hk := liftKinds_vars T X ws c 1 hE
  rw [liftVarKinds_eq_offsets] at hk
  have hj' : ((CExpr.liftOffsets T X ws c).map (offsetKind T 1))[j]? = some (offsetKind T 1 x) := by
    rw [List.getElem?_map, hj]; rfl
  obtain ⟨p, hp, hkp⟩ := forall₂_getElem? hk hj'
  have hps : ps.getD j 0 = p := by rw [List.getD_eq_getElem?_getD, hp, Option.getD_some]
  rw [hps, List.getD_eq_getElem?_getD, show (T.liftKinds 1 e)[p]? = some (offsetKind T 1 x) from hkp,
    Option.getD_some]

/-- **The private copy of a reader variable has the kind of the public one at its coordinate**, when the private
copies of the readers have the public start data, the private expansion having the letters of the public one. -/
theorem liftKind_privCopy (ws' : WordProgram) {d : ℕ} {c c' : CExpr R₀.signature}
    {s : List (Option ℕ) × List (Option (Fin d))} (hP : PairLifts T X ws ws' c c' s)
    {X' : CompressedExpansion R₀.signature} (hlo : X'.letterOf = X.letterOf)
    {e : OExpr R₀.signature [] []} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps))
    {e' : OExpr R₀.signature [] []} {ps' : List ℕ} (hE' : CExpr.expandVars X' ws' c' = some (⟨[], [], e'⟩, ps'))
    {j i : ℕ} (hj : s.1[j]? = some (some i)) (hi : i < nVars c) {b : Fin RT.letters}
    (hk : (T.liftKinds 1 e).getD (ps.getD i 0) .unit = .reader b) :
    (T.liftKinds 1 e').getD (ps'.getD j 0) .unit = .reader b := by
  have hlen : (CExpr.liftOffsets T X ws c).length = nVars c := by
    have := congrArg List.length (varKinds_eq_offsets T X ws c)
    simp only [List.length_map] at this
    unfold nVars; omega
  obtain ⟨x, hx⟩ : ∃ x, (CExpr.liftOffsets T X ws c)[i]? = some x :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hkx := liftKind_var_offset T X ws hE hx
  rw [hk] at hkx
  obtain ⟨o, π⟩ := x
  cases o with
  | none => simp [offsetKind] at hkx
  | some a =>
      simp only [offsetKind, LabShape.reader.injEq, mul_one] at hkx
      have hvk : (CExpr.varKinds c)[i]? = some (some a) := by
        rw [varKinds_eq_offsets T X ws c, List.getElem?_map, hx]; rfl
      obtain ⟨hvk', hvl⟩ := hP.2.2.2.2 j i a hj hvk
      have hl1 := hvl 1
      rw [varLifts_eq_offsets, varLifts_eq_offsets, List.getElem?_map, List.getElem?_map, hx] at hl1
      have hlen' : j < (CExpr.liftOffsets T X ws' c').length := by
        have := congrArg List.length (varKinds_eq_offsets T X ws' c')
        simp only [List.length_map] at this
        rw [← this]
        exact (List.getElem?_eq_some_iff.mp hvk').1
      obtain ⟨y, hy⟩ : ∃ y, (CExpr.liftOffsets T X ws' c')[j]? = some y := ⟨_, List.getElem?_eq_getElem hlen'⟩
      rw [hy] at hl1
      obtain ⟨o', π'⟩ := y
      have ho' : o' = some a := by
        have := hvk'
        rw [varKinds_eq_offsets T X ws' c', List.getElem?_map, hy] at this
        simpa using this
      subst ho'
      simp only [Option.map_some, Option.some.injEq, mul_one] at hl1
      rw [hl1] at hy
      have hy' : (CExpr.liftOffsets T X' ws' c')[j]? = some (some a, π) := by
        rw [liftOffsets_congr (X := X') (X' := X) hlo]; exact hy
      rw [liftKind_var_offset T X' ws' hE' hy']
      simp only [offsetKind, mul_one, hkx]

/-- **The private copy under the sources of a kept reader variable has the kind of the public one at its
coordinate.** -/
theorem liftKind_privVarOf (ws' : WordProgram) {d : ℕ} {c c' : CExpr R₀.signature}
    {s : List (Option ℕ) × List (Option (Fin d))} (hP : PairLifts T X ws ws' c c' s)
    {X' : CompressedExpansion R₀.signature} (hlo : X'.letterOf = X.letterOf)
    {e : OExpr R₀.signature [] []} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps))
    {e' : OExpr R₀.signature [] []} {ps' : List ℕ} (hE' : CExpr.expandVars X' ws' c' = some (⟨[], [], e'⟩, ps'))
    {v : ℕ} (hkept : some v ∈ s.1) (hv : v < nVars c) {b : Fin RT.letters}
    (hk : (T.liftKinds 1 e).getD (ps.getD v 0) .unit = .reader b) :
    (T.liftKinds 1 e').getD (ps'.getD (Record.privVarOf s.1 v) 0) .unit = .reader b :=
  liftKind_privCopy T X ws ws' hP hlo hE hE' (privVarOf_spec hkept) hv hk

end Kinds

/-! ## At the kit -/

section Kit

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
local notation "𝐁" => routeBlocks X
set_option hygiene false in
local notation "𝐕" => routeBanks X
set_option hygiene false in
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)

variable {RT : RecordDatum 𝐐.L} {H : Type} [Group H] (TL : LiftedLetters RT 𝐐.R.letters H) {d : ℕ}
  (c₁ : Fin d) (hσ : ∀ s c, TL.σ (𝐐.X.letterOf ((𝐂).colourLetter s c)) = 1)

include hσ in
/-- **At the kit the private copy of a kept reader variable of `D⁺` has at its coordinate in the evaluation expression
the kind of the public one** (the hypothesis `hkind` of `hpub_of_data`, at a start variable kept by the sites of the
comparison), over any private expansion with the letters of `D⁺`. -/
theorem kit_liftKind_privVarOf (K : RecordKit) (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (r : Record) (hb : Backward r.program) (more : WordProgram)
    (hmore : Record.evalProgram (𝐂) 𝐄 K r = (𝐂).plusProgram r.program ++ more) (Lt : ℕ → Prop)
    (hwt : r.WellTyped K) (hcov : r.Covered (𝐂) K)
    (hc : (((𝐂).plusFrom r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hc' : ((evalFrom (𝐂) 𝐄 K ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) r
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {e : OExpr 𝐐.R.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars 𝐐.X ((𝐂).plusProgram r.program) (Record.plusD (𝐂) K r) = some (⟨[], [], e⟩, ps))
    {X' : CompressedExpansion 𝐐.R.signature} (hlo : X'.letterOf = 𝐐.X.letterOf)
    {e' : OExpr 𝐐.R.signature [] []} {ps' : List ℕ}
    (hE' : CExpr.expandVars X' ((𝐂).plusProgram r.program ++ more)
      (Record.evalWith (𝐂) 𝐄 K (Record.runStarts (𝐂) K r) r).2 = some (⟨[], [], e'⟩, ps'))
    {v : ℕ} (hkept : some v ∈ (siteFrom 𝐐.X ((𝐂).plusProgram r.program) Lt (islandSitesB (kitForced X 𝐁 𝐕) c₁)
      (Record.plusD (𝐂) K r) (Record.evalWith (𝐂) 𝐄 K (Record.runStarts (𝐂) K r) r).2).1)
    (hv : v < nVars (Record.plusD (𝐂) K r)) {b : Fin RT.letters}
    (hk : (TL.liftKinds 1 e).getD (ps.getD v 0) .unit = .reader b) :
    (TL.liftKinds 1 e').getD (ps'.getD (Record.privVarOf (siteFrom 𝐐.X ((𝐂).plusProgram r.program) Lt
      (islandSitesB (kitForced X 𝐁 𝐕) c₁) (Record.plusD (𝐂) K r)
      (Record.evalWith (𝐂) 𝐄 K (Record.runStarts (𝐂) K r) r).2).1 v) 0) .unit = .reader b := by
  have hmemi : ∀ i t w, r.exprs.getD i (.cup 0) = .detached t w → (𝐂).NodeCovered r.program K (.detached t w) := by
    intro i t w hi
    have hlt : i < r.exprs.length := by
      by_contra h
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hi
      cases hi
    refine hcov _ ?_
    rw [← hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  have hP := pairLifts_siteFrom (𝐂) 𝐄 K TL r ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r))
    (islandSitesB (kitForced X 𝐁 𝐕) c₁) more Lt
    (fun i j o a => PlusCatalogue.pb_stdLegS _ _ i j o a) hwt hcov
    (fun i o a ha => ⟨legOne_stdLegS (𝐂) r.program _ _ i 0 o a, outLettersC_stdLegS (𝐂) r.program _ _ i 0 o a ha⟩)
    (fun i t s g _ => flatW_mem_letters (𝐂) (legWord r.program g))
    (fun i t w env c c'' hi h1 h2 hEc => by
      obtain ⟨⟨Ec, pc⟩, hEc'⟩ := Option.isSome_iff_exists.mp hEc
      exact kit_island_pairLifts X TL c₁ hσ K hK r hb more hmore env hi (hmemi i t w hi) h1 h2
        (letTyped_of_expandVars 𝐐.X ((𝐂).plusProgram r.program) c hEc'))
    (plusFrom_root_of_isSome (𝐂) K r _ hc) (evalFrom_root_of_isSome (𝐂) 𝐄 K r _ hc') (by rw [hE]; rfl)
  exact liftKind_privVarOf TL 𝐐.X ((𝐂).plusProgram r.program) ((𝐂).plusProgram r.program ++ more) hP hlo hE hE'
    hkept hv hk

end Kit

end SymPlGH.Paper.Section14Record

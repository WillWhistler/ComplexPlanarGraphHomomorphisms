module

public import SymPlGH.Paper.Section14WrapCrossBandRegroup
public import SymPlGH.Paper.Section14PlusDiscBandExpand
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesExpand
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesGate

/-!
# The expansion of a crossing wrap by a whole string (Lemma 14.51, a whole string wrapping a disc)

A construction (C2) of the family of discs with a port `p`, a string `Y` and a composite `χ` of crossings has the term
`(1_p ⊗ cup of Y) ∘ (χ ⊗ 1_{Y^∨}) ∘ (1_Y ⊗ T_{Δ'} ⊗ 1_{Y^∨})`. When its parts expand (the identity of the port to `eP`,
the nested cups of the leaves of `Y` to `cupE`, the identities of the leaves of `Y` and of `Y^∨` to `IL` and `IR`, the
crossings to `chiE`), the wrapped disc expands to an expression `ed` and the wrap expands to `wrapYE eP cupE IL IR chiE
ed` (`expandVars_wrap_parts`, with `wrapYE` of `Section14WrapCrossBandRegroup`).

* `expandVars_wrap_parts`: the expansion of a wrap from the expansions of its parts;
* `castSource_comp_gate`: a cast source moves to the first arm.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs

section Shapes

variable {n : ℕ} {S : CouponSignature n}

end Shapes

section Expand

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (Xe : CompressedExpansion P.R.signature)

set_option maxHeartbeats 4000000 in
/-- **The expansion of a crossing wrap (C2) by a string, from the expansions of its parts** (Lemma 14.51): when the
wrap expands, the identity of the port expanding to `eP`, the nested cups of the leaves of the string `Y` to `cupE`,
the identities of the leaves of `Y` and of `Y^∨` to `IL` and `IR`, and the crossings `χ` to `chiE` (from the port and
`Y` to `Y` and the string `up`), the wrapped disc expands to an expression `ed` from `up`, and the wrap expands to
`wrapYE eP cupE IL IR chiE ed`. -/
theorem expandVars_wrap_parts (port Y : Word) (chi : Term Letter (Section14Composite.Piece P))
    (d : Disc Letter (Section14Composite.Piece P)) {wP wP' Lw Rd Cw up : List (Fin P.R.letters)}
    {eP : OExpr P.R.signature wP wP'}
    (hP : CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws port)) =
      some (⟨_, _, eP⟩, []))
    {cupE : OExpr P.R.signature [] Cw}
    (hC : CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws Y)) =
      some (⟨_, _, cupE⟩, []))
    {IL : OExpr P.R.signature Lw Lw}
    (hL : CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws Y)) =
      some (⟨_, _, IL⟩, []))
    {IR : OExpr P.R.signature Rd Rd}
    (hR : CExpr.expandVars Xe (Cat.plusProgram ws)
      (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr (plusKinds Cat ws) Y))) = some (⟨_, _, IR⟩, []))
    {chiE : OExpr P.R.signature (wP' ++ Lw) (Lw ++ up)}
    (hchi : CExpr.expandVars Xe (Cat.plusProgram ws) (flatten Cat ws chi) = some (⟨_, _, chiE⟩, []))
    (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw)
    {u v : List (Fin P.R.letters)} {e' : OExpr P.R.signature u v} {ps' : List ℕ}
    (he : CExpr.expandVars Xe (Cat.plusProgram ws)
      (flatten Cat ws ((Disc.wrap port Y chi d).term (plusKinds Cat ws))) = some (⟨u, v, e'⟩, ps')) :
    ∃ (vd : List (Fin P.R.letters)) (ed : OExpr P.R.signature up vd) (pd : List ℕ),
      CExpr.expandVars Xe (Cat.plusProgram ws) (flatten Cat ws (d.term (plusKinds Cat ws))) =
        some (⟨up, vd, ed⟩, pd) ∧
      (⟨u, v, e'⟩ : Σ u v, OExpr P.R.signature u v) = ⟨_, _, wrapYE eP cupE IL IR chiE ed h₁⟩ := by
  have hT : flatten Cat ws ((Disc.wrap port Y chi d).term (plusKinds Cat ws)) =
      .comp (.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws port))
          (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws Y)))
        (.comp (.tensor (flatten Cat ws chi)
            (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr (plusKinds Cat ws) Y))))
          (.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws Y))
            (.tensor (flatten Cat ws (d.term (plusKinds Cat ws)))
              (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr (plusKinds Cat ws) Y)))))) := rfl
  rw [hT] at he
  obtain ⟨u₁, m₁, w₁, eA, eR, pA, pR, hA, hRr, -, -⟩ := expandVars_comp_inv he
  obtain ⟨m₁', m₂, w₂, eB, eW, pB, pW, hB, hW, -, -⟩ := expandVars_comp_inv hRr
  obtain ⟨a₁, b₁, a₂, b₂, eI, eT, pI, pT, hI, hTt, hEW, -⟩ := expandVars_tensor_inv hW
  obtain ⟨ud, vd, uy, vy, ed, eY, pd, pY, hd, hY, hET, -⟩ := expandVars_tensor_inv hTt
  replace hB := (expandVars_tensor_of hchi hR).symm.trans hB
  replace hI := hL.symm.trans hI
  replace hY := hR.symm.trans hY
  simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq] at hI hY hB
  obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hI
  obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hY
  obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hB
  have hW' := congrArg (fun E : Σ u v, OExpr P.R.signature u v => E.1) hEW
  have hT' := congrArg (fun E : Σ u v, OExpr P.R.signature u v => E.1) hET
  simp only at hW' hT'
  subst hT'
  have hud : ud = up := by
    have h := hW'
    simp only [List.append_assoc] at h
    exact (List.append_cancel_right (List.append_cancel_left h)).symm
  subst hud
  refine ⟨vd, ed, pd, hd, ?_⟩
  have hfwd := expandVars_comp_of (expandVars_tensor_of hP hC)
    (expandVars_comp_of (expandVars_tensor_of hchi hR) (expandVars_tensor_of hL (expandVars_tensor_of hd hR))
      (List.append_assoc Lw ud Rd).symm) h₁
  have he' := he.symm.trans hfwd
  simp only [Option.some.injEq, Prod.mk.injEq] at he'
  rw [he'.1]

/-- **The identities of a list of ports have no variable.** -/
theorem expandVars_idPorts_vars : ∀ (ps : List (ℕ × Bool)) {E : Σ u v, OExpr P.R.signature u v} {qs : List ℕ},
    CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.idPorts ws ps) = some (E, qs) → qs = []
  | [], _, _, h => by
      simp only [PlusCatalogue.idPorts, CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      exact h.2.symm
  | [_], _, _, h => by
      simp only [PlusCatalogue.idPorts, CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      exact h.2.symm
  | _ :: p' :: ps, _, _, h => by
      obtain ⟨_, _, _, _, _, _, pf, pg, hf, hg, -, rfl⟩ := expandVars_tensor_inv h
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hf
      rw [← hf.2, expandVars_idPorts_vars (p' :: ps) hg]
      rfl

/-- **The nested cups of a list of ports have no variable.** -/
theorem expandVars_cupPorts_vars : ∀ (ps : List (ℕ × Bool)) {E : Σ u v, OExpr P.R.signature u v} {qs : List ℕ},
    CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.cupPorts ws ps) = some (E, qs) → qs = []
  | [], _, _, h => by
      simp only [PlusCatalogue.cupPorts, CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      exact h.2.symm
  | [_], _, _, h => by
      simp only [PlusCatalogue.cupPorts, CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_, _, _, rfl⟩ := h
      rfl
  | p :: p' :: ps, _, _, h => by
      obtain ⟨_, _, _, _, _, pf, pg, hf, hg, -, rfl⟩ := expandVars_comp_inv h
      obtain ⟨_, _, _, _, _, _, pf', pg', hf', hg', -, rfl⟩ := expandVars_tensor_inv hg
      obtain ⟨_, _, _, _, _, _, pf'', pg'', hf'', hg'', -, rfl⟩ := expandVars_tensor_inv hg'
      have h1 : pf = [] := by
        simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hf
        obtain ⟨_, _, _, rfl⟩ := hf
        rfl
      have h2 : pf' = [] := by
        simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hf'
        exact hf'.2.symm
      have h3 : pg'' = [] := by
        simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hg''
        exact hg''.2.symm
      rw [h1, h2, h3, expandVars_cupPorts_vars (p' :: ps) hf'']
      rfl

end Expand

section Plus

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey) (Cat : PlusCatalogue (plusDataAt X R ex)) (ws : WordProgram)

/-- The word of the nested cups of the leaves of a string of listed letters with listed duals: the string and its
dual. -/
theorem plus_cupPorts_word (Y : List Letter) (hY : ∀ a ∈ Y, a ∈ Cat.letters ∧ dualLetter a ∈ Cat.letters)
    {Cw : List (Fin (plusRD X R ex).letters)} {cupE : OExpr (plusRD X R ex).signature [] Cw} {pC : List ℕ}
    (hC : CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws Y)) =
      some (⟨[], Cw, cupE⟩, pC)) :
    Cw = bandLeftW (plusLo X R ex) Y ++ bandRightW (fun x => plusLo X R ex (dualLetter x)) Y := by
  rcases Y with _ | ⟨y, Y⟩
  · have h0 := plus_idPorts_expand X R ex Cat ws [] (by simp)
    have h1 := hC.symm.trans h0
    simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq] at h1
    have e := congrArg Sigma.fst (eq_of_heq h1.1.2)
    simp only at e
    rw [e]
    rfl
  · have h0 := plus_cupPorts_expand X R ex Cat ws (y :: Y) (List.cons_ne_nil _ _) (fun a ha => (hY a ha).1)
    have h1 := hC.symm.trans h0
    simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq] at h1
    have e := congrArg Sigma.fst (eq_of_heq h1.1.2)
    simp only at e
    rw [e]
    exact (bandW_eq _ _ (y :: Y)).symm

set_option maxHeartbeats 4000000 in
/-- **The expansion of a crossing wrap (C2) of `D⁺` by a string of listed letters with listed duals** (Lemma 14.51):
when the wrap expands, the identity of the port, the nested cups of the string and the crossings expand (to `eP`,
`cupE`, `chiE`), the wrapped disc expands to an expression `ed`, and the wrap expands to `wrapYE eP cupE` with the
identities of the string and of its dual, the crossings `chiE` and `ed`. -/
theorem plusCross_expand (port Y : List Letter) (chi : Term Letter (Section14Composite.Piece (plusDataAt X R ex)))
    (hY : ∀ a ∈ Y, a ∈ Cat.letters ∧ dualLetter a ∈ Cat.letters)
    (d : Disc Letter (Section14Composite.Piece (plusDataAt X R ex)))
    {u v : List (Fin (plusRD X R ex).letters)} {e' : OExpr (plusRD X R ex).signature u v} {ps' : List ℕ}
    (he : CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws)
      (flatten Cat ws ((Disc.wrap port Y chi d).term (plusKinds Cat ws))) = some (⟨u, v, e'⟩, ps')) :
    ∃ (wP wP' Cw up vd : List (Fin (plusRD X R ex).letters)) (eP : OExpr (plusRD X R ex).signature wP wP')
      (cupE : OExpr (plusRD X R ex).signature [] Cw)
      (chiE : OExpr (plusRD X R ex).signature (wP' ++ bandLeftW (plusLo X R ex) Y)
        (bandLeftW (plusLo X R ex) Y ++ up))
      (ed : OExpr (plusRD X R ex).signature up vd) (pd : List ℕ)
      (h₁ : (wP' ++ bandLeftW (plusLo X R ex) Y) ++ bandRightW (fun x => plusLo X R ex (dualLetter x)) Y = wP' ++ Cw),
      CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (flatten Cat ws (d.term (plusKinds Cat ws))) =
          some (⟨up, vd, ed⟩, pd) ∧
        (∃ pP, CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws)
          (Cat.idPorts ws (Section14Composite.leafPorts Cat ws port)) = some (⟨_, _, eP⟩, pP)) ∧
        (∃ pC, CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws)
          (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws Y)) = some (⟨_, _, cupE⟩, pC)) ∧
        (∃ pχ, CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (flatten Cat ws chi) =
          some (⟨_, _, chiE⟩, pχ)) ∧
        (⟨u, v, e'⟩ : Σ u v, OExpr (plusRD X R ex).signature u v) =
          ⟨_, _, wrapYE eP cupE (idsE (bandLeftW (plusLo X R ex) Y))
            (idsE (bandRightW (fun x => plusLo X R ex (dualLetter x)) Y)) chiE ed h₁⟩ := by
  have hT : flatten Cat ws ((Disc.wrap port Y chi d).term (plusKinds Cat ws)) =
      .comp (.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws port))
          (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws Y)))
        (.comp (.tensor (flatten Cat ws chi)
            (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr (plusKinds Cat ws) Y))))
          (.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws Y))
            (.tensor (flatten Cat ws (d.term (plusKinds Cat ws)))
              (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr (plusKinds Cat ws) Y)))))) := rfl
  rw [hT] at he
  have hLd : ∀ a ∈ dualStr (plusKinds Cat ws) Y, a ∈ Cat.letters := by
    intro a ha
    simp only [dualStr, List.mem_reverse, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact (hY b hb).2
  have iL := plus_idPorts_expand X R ex Cat ws Y (fun a ha => (hY a ha).1)
  have iR := plus_idPorts_expand X R ex Cat ws _ hLd
  rw [plus_dualStr_map X R ex Cat ws Y] at iR
  obtain ⟨u₁, m₁, w₁, eA, eRr, pA, pRr, hA, hRr, hE1, -⟩ := expandVars_comp_inv he
  obtain ⟨m₁', m₂, w₂, eB, eW, pB, pW, hB, hW, hE2, -⟩ := expandVars_comp_inv hRr
  obtain ⟨a₁, b₁, a₂, b₂, eI, eT, pI, pT, hI, hTt, hEW, -⟩ := expandVars_tensor_inv hW
  obtain ⟨ud, vd, uy, vy, ed, eY, pd, pY, hd, hY', hET, -⟩ := expandVars_tensor_inv hTt
  obtain ⟨wa, wb, ra, rb, chiE, eR, pχ, pR, hχ, hR, hEB, -⟩ := expandVars_tensor_inv hB
  obtain ⟨wP, wP', c₁, Cw, eP, cupE, pP, pC, hP, hC, hEA, -⟩ := expandVars_tensor_inv hA
  have hc1 : c₁ = [] := by
    cases Y with
    | nil =>
        have h0 := plus_idPorts_expand X R ex Cat ws [] (by simp)
        have h1 := hC.symm.trans h0
        simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq] at h1
        exact h1.1.1
    | cons y Y =>
        have h0 := plus_cupPorts_expand X R ex Cat ws (y :: Y) (List.cons_ne_nil _ _) (fun a ha => (hY a ha).1)
        have h1 := hC.symm.trans h0
        simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq] at h1
        exact h1.1.1
  subst hc1
  have hCw := plus_cupPorts_word X R ex Cat ws Y hY hC
  replace hI := iL.symm.trans hI
  replace hY' := iR.symm.trans hY'
  replace hR := iR.symm.trans hR
  simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq] at hI hY' hR
  obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hI
  obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hY'
  obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hR
  have wA : m₁ = wP' ++ Cw := congrArg (fun E : Σ u v, OExpr (plusRD X R ex).signature u v => E.2.1) hEA
  have wR : m₁ = m₁' := congrArg (fun E : Σ u v, OExpr (plusRD X R ex).signature u v => E.1) hE2
  have wB1 : m₁ = wa ++ bandRightW (fun x => plusLo X R ex (dualLetter x)) Y :=
    wR.trans (congrArg (fun E : Σ u v, OExpr (plusRD X R ex).signature u v => E.1) hEB)
  have wB2 : m₂ = wb ++ bandRightW (fun x => plusLo X R ex (dualLetter x)) Y :=
    congrArg (fun E : Σ u v, OExpr (plusRD X R ex).signature u v => E.2.1) hEB
  have wW : m₂ = Y.map (plusLo X R ex) ++ a₂ :=
    congrArg (fun E : Σ u v, OExpr (plusRD X R ex).signature u v => E.1) hEW
  have wT : a₂ = ud ++ bandRightW (fun x => plusLo X R ex (dualLetter x)) Y :=
    congrArg (fun E : Σ u v, OExpr (plusRD X R ex).signature u v => E.1) hET
  subst hCw
  have hwb : wb = Y.map (plusLo X R ex) ++ ud := by
    have h := wB2.symm.trans (wW.trans (by rw [wT]))
    rw [← List.append_assoc] at h
    exact List.append_cancel_right h
  have hwa : wa = wP' ++ Y.map (plusLo X R ex) := by
    have h := wB1.symm.trans wA
    rw [← List.append_assoc] at h
    exact List.append_cancel_right h
  subst hwb hwa
  refine ⟨wP, wP', _, ud, vd, eP, cupE, chiE, ed, pd, List.append_assoc _ _ _, hd, ⟨pP, hP⟩, ⟨pC, hC⟩, ⟨pχ, hχ⟩, ?_⟩
  have hfwd := expandVars_comp_of (expandVars_tensor_of hP hC)
    (expandVars_comp_of (expandVars_tensor_of hχ iR) (expandVars_tensor_of iL (expandVars_tensor_of hd iR))
      (List.append_assoc (Y.map (plusLo X R ex)) ud (bandRightW (fun x => plusLo X R ex (dualLetter x)) Y)).symm)
    (List.append_assoc wP' (Y.map (plusLo X R ex)) (bandRightW (fun x => plusLo X R ex (dualLetter x)) Y))
  have he' := he.symm.trans hfwd
  simp only [Option.some.injEq, Prod.mk.injEq] at he'
  rw [he'.1]
  rfl

end Plus

end SymPlGH.Paper.Section14Record

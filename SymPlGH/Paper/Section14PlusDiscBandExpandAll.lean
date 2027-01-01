module

public import SymPlGH.Paper.Section14PlusDiscBandExpand

/-!
# The expansion of a wrap by a band, the empty band included (proof of Lemma 14.36)

As `Section14PlusDiscBandExpand`, for every string of listed letters, the empty one included: the nested cups of the
leaves of the empty band are the identity of the empty word (`plus_cupPorts_expand_all`), and the wrap by a band with
the empty port and no crossing expands to `plusBandX Xs ed` round the expansion `ed` of the wrapped disc
(`plusBand_expand_all`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open SymPlGH.Evaluation.Odd.Record

section Generic

variable {n : ℕ} {S S' : CouponSignature n} {ι : Type} {fa fb : ι → Fin n}

variable (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
  (hout : ∀ k, S'.output (f k) = S.output k)

end Generic

end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

variable (Cat : PlusCatalogue (plusDataAt X R ex)) (ws : WordProgram)


/-- **The expansion of the nested cups of the leaves of a band, the empty band included** is the nested read cups of its letters. -/
theorem plus_cupPorts_expand_all : ∀ Xs : List Letter, (∀ a ∈ Xs, a ∈ Cat.letters) →
    CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws Xs)) =
      some (⟨[], bandCupW (plusLo X R ex) (fun x => plusLo X R ex (dualLetter x)) Xs,
        bandCupE (plusRC X R ex) Xs⟩, [])
  | [], _ => expandVars_identity_of _ (by simp [portWordAt, PlusCatalogue.word_emptyAddr])
  | [x], h => plus_cup_expand X R ex Cat ws x (h x (by simp))
  | x :: x' :: Xs, h => by
      have iA := expandVars_identity_of (Xe := plusX X R ex) (wp := Cat.plusProgram ws) (Cat.leafAddr ws x, false)
        (w := [plusLo X R ex x]) (by rw [plus_portWord_leaf X R ex Cat ws x (h x (by simp))]; rfl)
      have iD := expandVars_identity_of (Xe := plusX X R ex) (wp := Cat.plusProgram ws) (Cat.leafAddr ws x, true)
        (w := [plusLo X R ex (dualLetter x)]) (by rw [plus_portWord_leafDual X R ex Cat ws x (h x (by simp))]; rfl)
      have ih := plus_cupPorts_expand_all (x' :: Xs) (fun b hb => h b (List.mem_cons_of_mem _ hb))
      exact expandVars_comp_of (plus_cup_expand X R ex Cat ws x (h x (by simp)))
        (expandVars_tensor_of iA (expandVars_tensor_of ih iD)) rfl



set_option maxHeartbeats 4000000 in
/-- **The expansion of a wrap (C2) of `D⁺` by a band with the empty port and no crossing, the empty band included** (Lemma 14.51, a whole
string wrapping a disc): for every string `Xs` of listed letters with listed duals, the wrapped disc expands to an
expression `ed` from the empty word, and the wrap expands to `plusBandX Xs ed`. -/
theorem plusBand_expand_all (Xs : List Letter)
    (hXs : ∀ a ∈ Xs, a ∈ Cat.letters ∧ dualLetter a ∈ Cat.letters)
    (d : Disc Letter (Section14Composite.Piece (plusDataAt X R ex)))
    {u v : List (Fin (plusRD X R ex).letters)} {e' : OExpr (plusRD X R ex).signature u v} {ps' : List ℕ}
    (he : CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws)
      (flatten Cat ws ((Disc.wrap [] Xs (.ident Xs) d).term (plusKinds Cat ws))) = some (⟨u, v, e'⟩, ps')) :
    ∃ (vd : List (Fin (plusRD X R ex).letters)) (ed : OExpr (plusRD X R ex).signature [] vd) (pd : List ℕ),
      CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (flatten Cat ws (d.term (plusKinds Cat ws))) =
        some (⟨[], vd, ed⟩, pd) ∧
      (⟨u, v, e'⟩ : Σ u v, OExpr (plusRD X R ex).signature u v) = ⟨[], _, plusBandX X R ex Xs ed⟩ := by
  have hT : flatten Cat ws ((Disc.wrap [] Xs (.ident Xs) d).term (plusKinds Cat ws)) =
      .comp (.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws []))
          (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws Xs)))
        (.comp (.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws Xs))
            (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr (plusKinds Cat ws) Xs))))
          (.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws Xs))
            (.tensor (flatten Cat ws (d.term (plusKinds Cat ws)))
              (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr (plusKinds Cat ws) Xs)))))) := rfl
  rw [hT] at he
  have hL : ∀ a ∈ Xs, a ∈ Cat.letters := fun a ha => (hXs a ha).1
  have hLd : ∀ a ∈ dualStr (plusKinds Cat ws) Xs, a ∈ Cat.letters := by
    intro a ha
    simp only [dualStr, List.mem_reverse, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact (hXs b hb).2
  have iE := plus_idPorts_expand X R ex Cat ws [] (by simp)
  have iL := plus_idPorts_expand X R ex Cat ws Xs hL
  have iR := plus_idPorts_expand X R ex Cat ws _ hLd
  have iC := plus_cupPorts_expand_all X R ex Cat ws Xs hL
  obtain ⟨u₁, m₁, w₁, eA, eR, pA, pR, hA, hR, -, -⟩ := expandVars_comp_inv he
  obtain ⟨m₁', m₂, w₂, eB, eW, pB, pW, hB, hW, -, -⟩ := expandVars_comp_inv hR
  obtain ⟨a₁, b₁, a₂, b₂, eI, eT, pI, pT, hI, hTt, hEW, -⟩ := expandVars_tensor_inv hW
  obtain ⟨ud, vd, uy, vy, ed, eY, pd, pY, hd, hY, hET, -⟩ := expandVars_tensor_inv hTt
  replace hB := (expandVars_tensor_of iL iR).symm.trans hB
  replace hI := iL.symm.trans hI
  replace hY := iR.symm.trans hY
  simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq] at hI hY hB
  obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hI
  obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hY
  obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hB
  have hW' := congrArg (fun E : Σ u v, OExpr (plusRD X R ex).signature u v => E.1) hEW
  have hT' := congrArg (fun E : Σ u v, OExpr (plusRD X R ex).signature u v => E.1) hET
  simp only at hW' hT'
  subst hT'
  have hud : ud = [] := by
    have h := congrArg List.length hW'
    simp only [List.length_append] at h
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hud
  refine ⟨vd, ed, pd, hd, ?_⟩
  have hrX := plus_dualStr_map X R ex Cat ws Xs
  have hh : bandLeftW (plusLo X R ex) Xs ++ (dualStr (plusKinds Cat ws) Xs).map (plusLo X R ex) =
      [] ++ bandCupW (plusLo X R ex) (fun x => plusLo X R ex (dualLetter x)) Xs := by
    rw [hrX]
    exact bandW_eq _ _ Xs
  have hfwd := expandVars_comp_of (expandVars_tensor_of iE iC)
    (expandVars_comp_of (expandVars_tensor_of iL iR) (expandVars_tensor_of iL (expandVars_tensor_of hd iR)) rfl) hh
  have he' := he.symm.trans hfwd
  simp only [Option.some.injEq, Prod.mk.injEq] at he'
  exact he'.1.trans (bandX_sigma_of_right (plusRC X R ex) Xs ed _ hrX hh)


end SymPlGH.Paper.Section14Record

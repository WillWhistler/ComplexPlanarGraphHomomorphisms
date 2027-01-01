module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2Cross
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapLive

/-!
# (14.wrap) at a crossing wrap by one letter from the range of its gate (Lemma 14.51)

In the proof of Lemma 14.51 the map `Ω` of a wrap is injective because the cup of a numbered letter, between a summand
and its image under the matching, is a nonzero multiple of an isometry, and the crossings of the letter with the colour
wires of the port are unitary and respect the numbered parts number by number. At a crossing wrap of `D⁺` by one letter
(`plusWrapPEM x eP rc χ ed`) the value at a station is `Ω` of the value of the wrapped disc
(`plusWrapP_rule2`); when the typed value of the gate covers the readers of its output that read the far letter at its
number moved back by the list of the wrapped disc and the dual letter at its number, `Ω` is injective on the space `𝓜`
of the station, so the value of the wrap does not vanish exactly when that of the wrapped disc does not
(`plusWrapP_ne_zero_iff_of_range`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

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

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

set_option maxHeartbeats 4000000 in
/-- **(14.wrap) at a crossing wrap by one letter, from the range of its gate** (Lemma 14.51): at consistent labels
`μ`, the letters of the front being lines and `c₂` the image of the station `c` under the matching of the dual letter
at its number `j`, when the typed value of the gate `plusWrapPG₁ x eP rc ; plusWrapPG₂ x chiE` covers the readers of
its output that read the letter at its number `i` moved back by the list of the wrapped disc and the dual letter at
`j`, the value of the wrap at `c` does not vanish exactly when the value of the wrapped disc at the lift moved back by
the dual letter and the station `c₂` does not. -/
theorem plusWrapP_ne_zero_iff_of_range {wP wP' : List (Fin (plusRD X R ex).letters)} (x : Letter)
    {up vd : List (Fin (plusRD X R ex).letters)} (eP : OExpr (plusRD X R ex).signature wP wP')
    (rc : OExpr (plusRD X R ex).signature [] [plusLo X R ex x, plusLo X R ex (dualLetter x)])
    (chiE : OExpr (plusRD X R ex).signature (wP' ++ [plusLo X R ex x]) ([plusLo X R ex x] ++ up))
    (ed : OExpr (plusRD X R ex).signature up vd) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (plusWrapPEM X R ex x eP rc chiE ed))
    (hc : (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) ρ
      (plusWrapPEM X R ex x eP rc chiE ed) μ)
    (i : Fin ((𝐫𝐝) (plusLo X R ex x))) (j : Fin ((𝐫𝐝) (plusLo X R ex (dualLetter x)))) (tX : TSel (𝐫𝐝))
    (htX : tX.letters = vd)
    (hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) ([⟨plusLo X R ex x, i⟩] ++ (tX ++ [⟨plusLo X R ex (dualLetter x), j⟩]))
      (leftLift (𝐓𝐋𝐔).σ ([plusLo X R ex x] ++ (vd ++ [plusLo X R ex (dualLetter x)])) ρ), (plusML X R ex).isLine y.1)
    (c c₂ : Fin (plusML X R ex).blocks)
    (hc₂ : (plusML X R ex).leftOf [wrapSlot (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫)
      (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) (plusLo X R ex (dualLetter x)) j] c = some c₂)
    (hgate : ∃ Z, (plusTDatum X R ex).selOn (plusTD_laws X R ex) _
        (WrapSelP (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) ρ up vd (plusLo X R ex x) (plusLo X R ex (dualLetter x)) i j
          (Expr.top ((plusRD X R ex).toMirrors ed) μ.2.2.2.2.2.2.2.1)) *
        ((𝐓𝐋𝐔).typedVal (plusTD_laws X R ex) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
          (leftLift (𝐓𝐋𝐔).σ (wP ++ []) ρ * 1) ρ
          (Expr.comp (plusWrapPG₁ X R ex x eP rc) (plusWrapPG₂ X R ex x chiE))
          (assocGateLabels (𝐓𝐋𝐔) (𝐫𝐝) (plusAct X R ex) ρ _ _ _ μ) 1 1 * Z) =
      (plusTDatum X R ex).selOn (plusTD_laws X R ex) _
        (WrapSelP (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) ρ up vd (plusLo X R ex x) (plusLo X R ex (dualLetter x)) i j
          (Expr.top ((plusRD X R ex).toMirrors ed) μ.2.2.2.2.2.2.2.1))) :
    stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
        (plusWrapPEM X R ex x eP rc chiE ed) μ
        ([⟨plusLo X R ex x, i⟩] ++ (tX ++ [⟨plusLo X R ex (dualLetter x), j⟩]))
        (wrapFront_letters (𝐫𝐝) _ _ i j tX htX) c ≠ 0 ↔
      stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
        (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ) ((plusRD X R ex).toMirrors ed) μ.2.2.2.2.2.2.2.1 tX htX
        c₂ ≠ 0 := by
  rw [plusWrapP_rule2 X R ex x eP rc chiE ed ρ μ hc i j tX htX hl c c₂ hc₂]
  have hinj := wrapMap_injOn_of_range (ML := plusMLs X R ex) (mat := 𝐦) (plusTwist_lawsAct X R ex) (plus_twistsLettersU X R ex)
    (plusTD_twistsReaders X R ex (routePerm X) (𝐫𝐝) (𝐡𝐫)) ρ _ _ i j tX htX _ _ hgate hl (plusML_row X R ex) c c₂ hc₂
  have hy := stationRow_mem_stationSpace (ML := plusMLs X R ex) (T := 𝐓𝐋𝐔) (mat := 𝐦) (hreaders := 𝐡𝐫)
    (plusTwist_lawsAct X R ex) (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] ρ)
    ((plusRD X R ex).toMirrors ed) μ.2.2.2.2.2.2.2.1 tX htX c₂
  exact ⟨fun h h0 => h (by rw [h0, map_zero]),
    fun h h0 => h (hinj hy (Submodule.zero_mem _) (h0.trans (map_zero _).symm))⟩

end SymPlGH.Paper.Section14Record

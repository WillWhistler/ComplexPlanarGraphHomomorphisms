module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC3RotatePlus
public import SymPlGH.Paper.Section14RulesPrinted

/-!
# Rule 3 at the pairing of a rotation of `D⁺` (Lemma 14.52, in the proof of Lemma 14.36)

A disc of the family of `D⁺` obtained by the pairing (C3) of a rotation has the term of the paired disc followed by the
cap of the leaf ports of a string `Y`, between the identities of the rest of the front. Its expansion is the expansion
`eD` of the term of the paired disc followed by the expanded pairing of the rotation (`expandVars_rotatePairing`), and
read in the signature with mirrors, at the coupon matrices with mirrors and at consistent labels, its value at every
station is `κ'` times the value of the paired disc at the numbers read by the readers of the pairing
(`stationRow_mirrors_rotate`), with the clauses of Lemma 14.52 at `D⁺` (`lemma_14_52_printed`).

* `plusDisc_rotate_rule3`: **Rule 3 at a pairing of a rotation of `D⁺`**, in the form of the labels with mirrors of a
  labelling of the expansion, with the set identity that the fold consumes.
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
/-- The datum letters of the duals of the letters of the expansion. -/
local notation "𝐡𝐝" => (plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)

variable (Cat : PlusCatalogue (plusDataAt X R ex)) (ws : WordProgram)

set_option maxHeartbeats 4000000 in
/-- **Rule 3 at a pairing of a rotation of `D⁺`** (Lemma 14.52, in the proof of Lemma 14.36): let the disc
`.pairing da Lw Yd Rw pp` of `D⁺` pair by the cap of the leaf ports of the listed string `Y`
(`pp.expr = Cat.capPorts ws (Section14Composite.leafPorts Cat ws Y)`), the strings `Lw`, `Rw` of the rest of the front listed, and let its
term expand to `E`. Then `E` is the expansion `eD` of the term of `da` followed by the expanded pairing of the rotation
of `Y` between the products of identities of `Lw`, `Rw`; and at every right offset, station, labelling `μ` of the
expansion whose labels with mirrors are consistent, and numbers `tw₁`, `tw₃` of `Lw`, `Rw` (a string of line letters with
`Y^∨ Y`), the numbers `twg` read by the readers of the pairing are a selection of `Y^∨ Y`, the value of the disc read with
mirrors is `κ'` times the value of `da` at the numbers `tw₁`, `twg`, `tw₃`; it does not vanish exactly where `κ' ≠ 0`
and the value of `da` does not vanish, and `κ' ≠ 0` where the two legs of every letter of `Y` carry the same number. -/
theorem plusDisc_rotate_rule3 (da : Disc Letter (Section14Composite.Piece (plusDataAt X R ex))) (Lw Yd Rw Y : Word)
    (pp : Section14Composite.Piece (plusDataAt X R ex)) (hpp : pp.expr = Cat.capPorts ws (Section14Composite.leafPorts Cat ws Y))
    (hL : Cat.Listed Lw) (hY : Cat.Listed Y) (hR : Cat.Listed Rw) {E : Σ u v, Expr (plusRD X R ex).signature u v}
    {ps : List ℕ}
    (he : CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws)
      (flatten Cat ws ((Disc.pairing da Lw Yd Rw pp).term (plusKinds Cat ws))) = some (E, ps)) :
    ∃ (u : List (Fin (plusRD X R ex).letters))
      (eD : Expr (plusRD X R ex).signature u (Lw.map (plusLo X R ex) ++
        (rotWord (plusRD X R ex) (plusLo X R ex) Y ++ Rw.map (plusLo X R ex)))) (pD : List ℕ),
      CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (flatten Cat ws (da.term (plusKinds Cat ws))) =
        some (⟨u, _, eD⟩, pD) ∧
      E = ⟨u, _, (rotTermE (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) (Lw.map (plusLo X R ex)) (Rw.map (plusLo X R ex)) Y eD)⟩ ∧
      ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (c : Fin (plusML X R ex).blocks)
        (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (rotTermE (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) (Lw.map (plusLo X R ex)) (Rw.map (plusLo X R ex)) Y eD))
        (tw₁ tw₃ : TSel (𝐫𝐝)) (h₁ : TSel.letters tw₁ = Lw.map (plusLo X R ex))
        (h₃ : TSel.letters tw₃ = Rw.map (plusLo X R ex)),
        (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
          ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) ρ
          ((plusRD X R ex).toMirrors (rotTermE (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) (Lw.map (plusLo X R ex)) (Rw.map (plusLo X R ex)) Y eD)) ((plusRD X R ex).labelsToMirrors _ μ) →
        (∀ a ∈ Lw.map (plusLo X R ex) ++ (rotWord (plusRD X R ex) (plusLo X R ex) Y ++ Rw.map (plusLo X R ex)), ∀ l,
          (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l a)) →
        ∃ hg : TSel.letters (rotTselM (R := plusTDatum X R ex) (readers := 𝐫𝐝) (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) Y ((plusRD X R ex).labelsToMirrors _ μ.2.2.2.2.2.1)) = rotWord (plusRD X R ex) (plusLo X R ex) Y,
          stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
            ((plusRD X R ex).toMirrors (rotTermE (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) (Lw.map (plusLo X R ex)) (Rw.map (plusLo X R ex)) Y eD))
            ((plusRD X R ex).labelsToMirrors _ μ) (tw₁ ++ tw₃) (by rw [tsel_letters_append, h₁, h₃]; rfl) c =
            capConst (plusMLs X R ex) (plusLoopCaps X R ex) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)
              (Y.map (plusLo X R ex)).reverse
              ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (rotTselM (R := plusTDatum X R ex) (readers := 𝐫𝐝) (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) Y ((plusRD X R ex).labelsToMirrors _ μ.2.2.2.2.2.1))
                (leftLift (𝐓𝐋𝐔).σ (rotWord (plusRD X R ex) (plusLo X R ex) Y)
                  (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)))
              (((plusML X R ex).leftOf ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw₃
                (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)) c).getD c) •
            stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ ((plusRD X R ex).toMirrors eD)
              ((plusRD X R ex).labelsToMirrors eD μ.2.1) (tw₁ ++ ((rotTselM (R := plusTDatum X R ex) (readers := 𝐫𝐝) (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) Y ((plusRD X R ex).labelsToMirrors _ μ.2.2.2.2.2.1)) ++ tw₃))
              (by rw [tsel_letters_append, tsel_letters_append, h₁, hg, h₃]) c ∧
          (stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
            ((plusRD X R ex).toMirrors (rotTermE (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) (Lw.map (plusLo X R ex)) (Rw.map (plusLo X R ex)) Y eD))
            ((plusRD X R ex).labelsToMirrors _ μ) (tw₁ ++ tw₃) (by rw [tsel_letters_append, h₁, h₃]; rfl) c ≠ 0 ↔
            capConst (plusMLs X R ex) (plusLoopCaps X R ex) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)
              (Y.map (plusLo X R ex)).reverse
              ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (rotTselM (R := plusTDatum X R ex) (readers := 𝐫𝐝) (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) Y ((plusRD X R ex).labelsToMirrors _ μ.2.2.2.2.2.1))
                (leftLift (𝐓𝐋𝐔).σ (rotWord (plusRD X R ex) (plusLo X R ex) Y)
                  (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)))
              (((plusML X R ex).leftOf ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw₃
                (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)) c).getD c) ≠ 0 ∧
            stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ ((plusRD X R ex).toMirrors eD)
              ((plusRD X R ex).labelsToMirrors eD μ.2.1) (tw₁ ++ ((rotTselM (R := plusTDatum X R ex) (readers := 𝐫𝐝) (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) Y ((plusRD X R ex).labelsToMirrors _ μ.2.2.2.2.2.1)) ++ tw₃))
              (by rw [tsel_letters_append, tsel_letters_append, h₁, hg, h₃]) c ≠ 0) ∧
          (LegsAgree (plusLoopCaps X R ex) (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)
              (Y.map (plusLo X R ex)).reverse
              ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (rotTselM (R := plusTDatum X R ex) (readers := 𝐫𝐝) (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) Y ((plusRD X R ex).labelsToMirrors _ μ.2.2.2.2.2.1))
                (leftLift (𝐓𝐋𝐔).σ (rotWord (plusRD X R ex) (plusLo X R ex) Y)
                  (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)))
              (((plusML X R ex).leftOf ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw₃
                (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)) c).getD c) →
            capConst (plusMLs X R ex) (plusLoopCaps X R ex) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)
              (Y.map (plusLo X R ex)).reverse
              ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (rotTselM (R := plusTDatum X R ex) (readers := 𝐫𝐝) (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) Y ((plusRD X R ex).labelsToMirrors _ μ.2.2.2.2.2.1))
                (leftLift (𝐓𝐋𝐔).σ (rotWord (plusRD X R ex) (plusLo X R ex) Y)
                  (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)))
              (((plusML X R ex).leftOf ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw₃
                (leftLift (𝐓𝐋𝐔).σ (Rw.map (plusLo X R ex)) ρ)) c).getD c) ≠ 0) := by
  have hcap : ∀ w, (plusX X R ex).cap w =
      some (readCap (plusLo X R ex) (letterCapOf (plusLo X R ex) (𝐡𝐝)) w) := fun w =>
    congrArg some (wordCapAt_noRail w)
  change CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws)
      (.comp (flatten Cat ws (da.term (plusKinds Cat ws))) (.tensor (flatten Cat ws (.ident Lw))
        (.tensor pp.expr (flatten Cat ws (.ident Rw))))) = some (E, ps) at he
  rw [hpp] at he
  obtain ⟨u, eD, pD, hD, hE⟩ := expandVars_rotatePairing Cat ws (𝐡𝐝) hcap _ Lw Y Rw hL hY hR he
  exact ⟨u, eD, pD, hD, hE, fun ρ c μ tw₁ tw₃ h₁ h₃ hc hl =>
    stationRow_mirrors_rotate (plusRD X R ex) (plusLo X R ex) (𝐡𝐝) (plusLoopCaps X R ex) (fun _ => rfl)
      (fun _ => rfl) (plusMLs X R ex) (lemma_14_52_printed X R ex).1 (plusTwist_lawsAct X R ex)
      (plus_twistsLettersU X R ex) ρ _ _ _ eD μ hc tw₁ tw₃ h₁ h₃ hl c⟩

end SymPlGH.Paper.Section14Record

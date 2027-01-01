module

public import SymPlGH.Paper.Section14PlusDiscFamilyAssocSim
public import SymPlGH.Paper.Section14RecordTableLedgerEntriesLifts
public import SymPlGH.Even.Direct.Even.EvenDatumPrincipal

/-!
# Regrouping the arms of a tensor on the disc side, at the lifts of `D⁺` (Section 14.10, Lemma 14.47)

At the lifts of the letters of `D⁺` the action of the twists on the slot permutations is the conjugation by the copy
permutations (`plusAct`): each action preserves products (`plusAct_mul`) and the actions compose (`plusAct_comp`);
the copy permutations are the actions of the twists on the global slots (`plusSlotTwist`) and the typed datum reads
its principal slots. So the matching of the parts of the two texts is unchanged by regrouping the arms of a tensor on
the side of the disc (`plusNodeSimS_assocD`, `plusNodeSim_assocD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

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

/-- **The action of a twist on the slot permutations preserves products.** -/
theorem plusAct_mul (t : Equiv.Perm (ClassVariant D DL DR C)) (g h : (plusTDatum X R ex).Perms) :
    plusAct X R ex t (g * h) = plusAct X R ex t g * plusAct X R ex t h :=
  copySlotConj_mul _ _ t g h

/-- **The actions of the twists on the slot permutations compose.** -/
theorem plusAct_comp (s t : Equiv.Perm (ClassVariant D DL DR C)) (g : (plusTDatum X R ex).Perms) :
    plusAct X R ex (s * t) g = plusAct X R ex s (plusAct X R ex t g) :=
  copySlotConj_comp _ _ s t g

variable {d : ℕ} {code : (plusTDatum X R ex).Perms ↪ Fin d} {Xc : CompressedExpansion (plusRD X R ex).signature}
  {ws : WordProgram} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {c c' : CExpr (plusRD X R ex).signature} {y y' : List (Fin d)}

/-- **Regrouping the arms of a tensor on the side of the disc, up to the cups placed later**, at the lifts of `D⁺`. -/
theorem plusNodeSimS_assocD (σ : ℕ → ℕ) (tT A B C' : CExpr (plusRD X R ex).signature) (oT oD vbT vbD : ℕ)
    (lT lD : Equiv.Perm (ClassVariant D DL DR C)) :
    NodeSimS (𝐓𝐋𝐔) code (plusAct X R ex) (inPC (𝐓𝐋𝐔) Xc ws) (outPC (𝐓𝐋𝐔) Xc ws) Xc ws passes lm U c c' y y' σ tT
        (.tensor (.tensor A B) C') oT oD vbT vbD lT lD ↔
      NodeSimS (𝐓𝐋𝐔) code (plusAct X R ex) (inPC (𝐓𝐋𝐔) Xc ws) (outPC (𝐓𝐋𝐔) Xc ws) Xc ws passes lm U c c' y y' σ tT
        (.tensor A (.tensor B C')) oT oD vbT vbD lT lD := by
  have : (plusTDatum X R ex).PrincipalReaders := EvenDatumCore.principalReaders (plusTD X R ex) _ _
  exact NodeSimS.assocD (plusSlotTwist X R ex) (plusAct_mul X R ex) (plusAct_comp X R ex) σ tT A B C' oT oD
    vbT vbD lT lD

/-- **Regrouping the arms of a tensor on the side of the disc**, at the lifts of `D⁺`. -/
theorem plusNodeSim_assocD (tT A B C' : CExpr (plusRD X R ex).signature) (oT oD vbT vbD : ℕ)
    (lT lD : Equiv.Perm (ClassVariant D DL DR C)) :
    NodeSim (𝐓𝐋𝐔) code (plusAct X R ex) (inPC (𝐓𝐋𝐔) Xc ws) (outPC (𝐓𝐋𝐔) Xc ws) Xc ws passes lm U c c' y y' tT
        (.tensor (.tensor A B) C') oT oD vbT vbD lT lD ↔
      NodeSim (𝐓𝐋𝐔) code (plusAct X R ex) (inPC (𝐓𝐋𝐔) Xc ws) (outPC (𝐓𝐋𝐔) Xc ws) Xc ws passes lm U c c' y y' tT
        (.tensor A (.tensor B C')) oT oD vbT vbD lT lD := by
  have : (plusTDatum X R ex).PrincipalReaders := EvenDatumCore.principalReaders (plusTD X R ex) _ _
  exact NodeSim.assocD (plusSlotTwist X R ex) (plusAct_mul X R ex) (plusAct_comp X R ex) tT A B C' oT oD
    vbT vbD lT lD

end SymPlGH.Paper.Section14Record

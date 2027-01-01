module

public import SymPlGH.Paper.Section14PlusTextDiscKeysE2
public import SymPlGH.Paper.Section14PlusTextDomainBlocks

/-!
# `Inv` of a closed text of the expansion, block by block (Lemma 14.36)

`Inv` of a closed text of the expansion is a condition on each block (`plusInv_iff_blocks`): at every occurrence the
block is a permitted list read through the twist of the occurrence (`OccBlockOK`), at every reader its leg is a slot of
the sort of its letter (`RdBlockOK`).

* `occBlockOK_congr`, `rdBlockOK_congr`: the conditions at equal data;
* `plusOcc_of_align`: occurrences with the same coupon and the same class of their node have the same permitted lists
  and twist.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation

attribute [local instance] Classical.propDecidable

theorem occBlockOK_congr {Lf : PlanarCounting.Statement.ExactFieldPresentation} {Rd : RecordDatum Lf} {q' : ℕ}
    {hq : Rd.slotWidth ≤ q'} {Φ : Finset Rd.sorts} {H : Type} {τ : H → Equiv.Perm (Σ s, Fin (Rd.slots s))}
    {G₁ G₂ : Set Rd.Perms} {t₁ t₂ : H} {h₁ : ∀ x, (τ t₁ x).1 ∈ Φ ↔ x.1 ∈ Φ} {h₂ : ∀ x, (τ t₂ x).1 ∈ Φ ↔ x.1 ∈ Φ}
    {b₁ b₂ : Fin Rd.slotWidth → Fin q'} (hG : G₁ = G₂) (ht : t₁ = t₂) (hb : b₁ = b₂)
    (h : OccBlockOK Rd hq Φ τ G₁ t₁ h₁ b₁) : OccBlockOK Rd hq Φ τ G₂ t₂ h₂ b₂ := by
  subst hG ht hb
  exact h

theorem rdBlockOK_congr {Lf : PlanarCounting.Statement.ExactFieldPresentation} {Rd : RecordDatum Lf} {q' : ℕ}
    {hq : Rd.slotWidth ≤ q'} {Φ : Finset Rd.sorts} {c₁ c₂ : Fin Φ.card} {b₁ b₂ : Fin 1 → Fin q'} (hc : c₁ = c₂)
    (hb : b₁ = b₂) (h : RdBlockOK Rd hq Φ c₁ b₁) : RdBlockOK Rd hq Φ c₂ b₂ := by
  subst hc hb
  exact h

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a

/-! ## `Inv`, block by block -/

section Blocks

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ}

/-- **The permitted lists of the occurrences of a closed text.** -/
abbrev plusOccPermitted (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)) :
    Fin (Fintype.card ((𝐓𝐋𝐔).OccVar E (CExpr.selectOf (plusX X R ex) ws hE))) → Set (plusTDatum X R ex).Perms :=
  occPermitted (𝐓𝐋𝐔) (plusX X R ex) ws (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) hE (plusML X R ex)
    (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)

/-- The block of a variable of a closed text at a tuple. -/
abbrev plusBlock (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)) (z : plusTextTupleOf hE)
    (v : Fin ps.length) : Fin (plusVarWidth hE v) → Fin (plusTDatum X R ex).slotWidth :=
  SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth hE) z v

/-- **`Inv` of a closed text is a condition on each block.** -/
theorem plusInv_iff_blocks (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps))
    (words : List GroupWordNode) (z : plusTextTupleOf hE) :
    plusInv (le_refl _) (plusX X R ex) ws hE words z ↔
      (∀ f, OccBlockOK (plusTDatum X R ex) (le_refl _) Finset.univ (plusTau X R ex) (plusOccPermitted hE f)
          (plusOccTwist (plusX X R ex) ws hE f) (fun _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))
          (fun i => plusBlock hE z ((𝐓𝐋𝐔).occIdx E (CExpr.selectOf (plusX X R ex) ws hE) f)
            (Fin.cast ((𝐓𝐋𝐔).textWidth_occ (plusTD_laws X R ex) (le_refl _) E _ f).symm i))) ∧
        ∀ r, RdBlockOK (plusTDatum X R ex) (le_refl _) Finset.univ
          ((plusTDatum X R ex).sortFrameCode Finset.univ
            ((plusTDatum X R ex).letterSort ((𝐓𝐋𝐔).rdLetter E (CExpr.selectOf (plusX X R ex) ws hE) r))
            (Finset.mem_univ _))
          (fun i => plusBlock hE z ((𝐓𝐋𝐔).rdIdx E (CExpr.selectOf (plusX X R ex) ws hE) r)
            (Fin.cast ((𝐓𝐋𝐔).textWidth_rd (plusTD_laws X R ex) (le_refl _) E _ r).symm i)) :=
  LiftedLetters.textDomain_iff_blocks (hq := le_refl _) (Φ := Finset.univ) (T := 𝐓𝐋𝐔) (laws := plusTD_laws X R ex)
    (E := E) (sel := CExpr.selectOf (plusX X R ex) ws hE) (τ' := plusTau X R ex) (words := words) (z := z) ..

end Blocks

/-- **The permitted lists and the twist of an occurrence are those of its coupon at the class of its node**: two
occurrences of closed texts with the same coupon and the same class have the same permitted lists and twist. -/
theorem plusOcc_of_align {wsT wsD : WordProgram} {cT cD : CExpr (plusRD X R ex).signature}
    {ET ED : Expr (plusRD X R ex).signature [] []} {psT psD : List ℕ}
    {hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT)}
    {hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)}
    {fD : Fin (Fintype.card ((𝐓𝐋𝐔).OccVar ED (CExpr.selectOf (plusX X R ex) wsD hD)))}
    {fT : Fin (Fintype.card ((𝐓𝐋𝐔).OccVar ET (CExpr.selectOf (plusX X R ex) wsT hT)))}
    (hk : occCoupon (𝐓𝐋𝐔) (plusX X R ex) wsD (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) wsD) hD fD =
      occCoupon (𝐓𝐋𝐔) (plusX X R ex) wsT (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) wsT) hT fT)
    (hc : (𝐓𝐋𝐔).nodeClassAt (plusML X R ex) ED
        (CExpr.selectOf (plusX X R ex) wsD hD ((𝐓𝐋𝐔).occIdx ED (CExpr.selectOf (plusX X R ex) wsD hD) fD) : ℕ) =
      (𝐓𝐋𝐔).nodeClassAt (plusML X R ex) ET
        (CExpr.selectOf (plusX X R ex) wsT hT ((𝐓𝐋𝐔).occIdx ET (CExpr.selectOf (plusX X R ex) wsT hT) fT) : ℕ)) :
    plusOccPermitted hD fD = plusOccPermitted hT fT ∧
      plusOccTwist (plusX X R ex) wsD hD fD = plusOccTwist (plusX X R ex) wsT hT fT := by
  refine ⟨?_, ?_⟩
  · unfold plusOccPermitted occPermitted
    rw [hk, hc]
  · unfold plusOccTwist occTwist
    rw [hk, hc]

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14LoopsStatement
public import SymPlGH.Paper.Section14RingExpansion
public import SymPlGH.Paper.Section14RecordPlusEntryLive
public import SymPlGH.Paper.Section14RecordPlusEntryTablesLines
public import SymPlGH.Paper.Section14TableRoot
public import SymPlGH.Paper.Section14LoopsRoot

/-!
# Lemma 14.49 at the expansion `D⁺`

The closed diagrams of the scheme of the paragraph 'The scheme' are the closed expressions over the signature of the
expansion `D⁺` of an instance (`routeSignatureM (plusCore X R ex)`), valued in its typed datum `plusTDatum X R ex`
with its laws, its lifted letters, its twists `plusTwist X R ex` (`plusTwist_lawsAct`, `plusTwistsLetters`), the
genuine cups and caps of its pair words (`plusLoopCaps X R ex`) and the Morita lines of its typed datum
(`plusML X R ex`), whose blocks are the simple summands. At these objects `loops_full_full` states Lemma 14.49 with
no further hypothesis.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LoopsBridge

open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Section14Record
open scoped BigOperators Kronecker ComplexOrder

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

/-- The lifts of the expansion. -/
local notation "𝐕" => ClassVariant D DL DR C
/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The typed datum of the expansion. -/
local notation "𝐑𝐃" => plusTDatum X R ex
/-- The laws of the typed datum of the expansion. -/
local notation "𝐥𝐰" => plusTD_laws X R ex
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The signature of the expansion. -/
local notation "𝐒" => routeSignatureM (plusCore X R ex) 𝐟 𝐜
/-- The matrices of the coupons of the expansion. -/
local notation "𝐦" => routeMatM (plusCore X R ex) 𝐟 𝐜
/-- The twists of the expansion. -/
local notation "𝐀" => plusTwist X R ex
/-- The genuine cups and caps of the expansion. -/
local notation "𝐊" => plusLoopCaps X R ex
/-- The Morita lines of the typed datum of the expansion. -/
local notation "𝐌" => plusML X R ex
/-- The lifted readers of the expansion. -/
local notation "𝚯" => (𝐓𝐋𝐔).liftedReader 𝐫𝐝 𝐡𝐫

/-- **Lemma 14.49 (Step 11: loops)**, as printed, at the expansion `D⁺`. Let `D` be a closed diagram of the scheme,
with its labels, and `W` a word whose string `S` is closed round `D` by its bend, the loops ending at the lift `ρ`.

* the part of `N ⊗ S` between `c` and `c'` gives the weight `m_{c c'} = n_{c'}^{-2} dim(part)` (`stringWeight`), a
  nonnegative real, nonzero exactly when the word joins `c` to `c'`;
* for every map `Ψ` of `N ⊗ S` commuting with both actions, the closure of `Ψ` by the cup and the pairing of `S`
  drawn round its left is the multiplication by an element of the centre whose scalar at `c'` is
  `n_{c'}^{-2} tr(Ψ on (N ⊗ S) · 1_{c'})` (14.closure);
* at labels with the list `1` at the root: `D` defines an element `ζ` of the centre of the algebra, with the scalar
  `ζ(c)` at every simple summand `c`; the enclosed diagram has at the summand `c'` the scalar `∑_c m_{c c'} ζ(c)`;
  if the letters of the string are given numbers, the part is that of the pure numbered string
  (`numbered_weight`), and the sum has the one term at the summand `c` that the matching assigns to `c'`, with a
  positive weight, and is zero when it assigns none; the enclosed diagram is the closure of the left multiplication
  by `ζ`;
* at labels with another list at the root, the labelled diagram vanishes (Lemma 14.45 (NR3)), at every lift, and so
  does every diagram enclosing it in the loops of a nonempty word, with numbers on its letters or without. -/
theorem loops_full_full (W : List (Fin (plusRD X R ex).letters)) (ρ : Equiv.Perm 𝐕) (Dg : Expr 𝐒 [] [])
    (ℓ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Dg) :
    (∀ c c', 0 ≤ (routeLetters X).K.complexEmbedding (stringWeight 𝐌 𝐓𝐋𝐔 W (leftLift (𝐓𝐋𝐔).σ W ρ) c c') ∧
      (stringWeight 𝐌 𝐓𝐋𝐔 W (leftLift (𝐓𝐋𝐔).σ W ρ) c c' ≠ 0 ↔ (𝐓𝐋𝐔).wordLinks 𝐌 W ρ c c')) ∧
    (∀ (l : Equiv.Perm 𝐕)
      (Ψ : Matrix ((𝐑𝐃).Reg × WordIdx (𝐓𝐋𝐔).dim W) ((𝐑𝐃).Reg × WordIdx (𝐓𝐋𝐔).dim W) (routeLetters X).K.K),
      (∀ x, (leftMulR ((𝐑𝐃).regAlgebra 𝐥𝐰) x ⊗ₖ
          (1 : Matrix (WordIdx (𝐓𝐋𝐔).dim W) (WordIdx (𝐓𝐋𝐔).dim W) (routeLetters X).K.K)) * Ψ =
        Ψ * (leftMulR ((𝐑𝐃).regAlgebra 𝐥𝐰) x ⊗ₖ
          (1 : Matrix (WordIdx (𝐓𝐋𝐔).dim W) (WordIdx (𝐓𝐋𝐔).dim W) (routeLetters X).K.K))) →
      RightLin ((𝐑𝐃).regAlgebra 𝐥𝐰) (wordPassageAt (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) W l)
        (wordPassageAt (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) W l) Ψ →
      wordLoopP (wordPassageAt (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) W l) Ψ =
          (𝐑𝐃).leftMul (wordLoopP (wordPassageAt (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) W l) Ψ *ᵥ (𝐑𝐃).unit) ∧
        (𝐑𝐃).IsCentral (wordLoopP (wordPassageAt (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) W l) Ψ *ᵥ (𝐑𝐃).unit) ∧
        ∀ c', (𝐌).coord (wordLoopP (wordPassageAt (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) W l) Ψ *ᵥ (𝐑𝐃).unit) c'
            ((𝐌).i0 c') ((𝐌).i0 c') =
          (((𝐌).size c' : (routeLetters X).K.K) ^ 2)⁻¹ *
            trace (Ψ * passRightAct ((𝐑𝐃).regAlgebra 𝐥𝐰) (wordPassageAt (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) W l)
              ((𝐌).blockUnit c'))) ∧
    (Expr.top Dg ℓ = 1 →
        (𝐑𝐃).IsCentral (twValue 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯 (leftLift (𝐓𝐋𝐔).σ W ρ) Dg ℓ) ∧
        (∀ c', twReadAt 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯 𝐌 c' ρ ((𝐊).loopU W Dg) ((𝐊).loopLU W ℓ) =
          ∑ c, stringWeight 𝐌 𝐓𝐋𝐔 W (leftLift (𝐓𝐋𝐔).σ W ρ) c c' *
            twReadAt 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯 𝐌 c (leftLift (𝐓𝐋𝐔).σ W ρ) Dg ℓ) ∧
        (∀ (pos : (i : Fin ((𝐓𝐋𝐔).word W (leftLift (𝐓𝐋𝐔).σ W ρ)).length) →
            Fin ((𝐑𝐃).readerCount (((𝐓𝐋𝐔).word W (leftLift (𝐓𝐋𝐔).σ W ρ)).get i))),
          (∀ x ∈ (𝐓𝐋𝐔).word W (leftLift (𝐓𝐋𝐔).σ W ρ), (𝐌).isLine x) → ∀ c',
          (∀ c, (𝐌).leftOf (selectedAt ((𝐓𝐋𝐔).word W (leftLift (𝐓𝐋𝐔).σ W ρ)) pos) c' = some c →
            twReadAt 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯 𝐌 c' ρ ((𝐊).loopS W Dg)
                ((𝐊).loopLS 𝐡𝐫 W (leftLift (𝐓𝐋𝐔).σ W ρ) pos ℓ) =
              numbered_weight 𝐌 𝐓𝐋𝐔 W (leftLift (𝐓𝐋𝐔).σ W ρ) pos c c' *
                twReadAt 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯 𝐌 c (leftLift (𝐓𝐋𝐔).σ W ρ) Dg ℓ ∧
            0 < (routeLetters X).K.complexEmbedding (numbered_weight 𝐌 𝐓𝐋𝐔 W (leftLift (𝐓𝐋𝐔).σ W ρ) pos c c')) ∧
          ((𝐌).leftOf (selectedAt ((𝐓𝐋𝐔).word W (leftLift (𝐓𝐋𝐔).σ W ρ)) pos) c' = none →
            twReadAt 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯 𝐌 c' ρ ((𝐊).loopS W Dg)
              ((𝐊).loopLS 𝐡𝐫 W (leftLift (𝐓𝐋𝐔).σ W ρ) pos ℓ) = 0)) ∧
        (∀ c', twReadAt 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯 𝐌 c' ρ ((𝐊).loopU W Dg) ((𝐊).loopLU W ℓ) =
          (𝐌).coord (wordLoopP (wordPassageAt (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) W (leftLift (𝐓𝐋𝐔).σ W ρ))
            (leftMulR ((𝐑𝐃).regAlgebra 𝐥𝐰) (twValue 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯 (leftLift (𝐓𝐋𝐔).σ W ρ) Dg ℓ) ⊗ₖ
              (1 : Matrix (WordIdx (𝐓𝐋𝐔).dim W) (WordIdx (𝐓𝐋𝐔).dim W) (routeLetters X).K.K)) *ᵥ (𝐑𝐃).unit)
            c' ((𝐌).i0 c') ((𝐌).i0 c'))) ∧
    (Expr.top Dg ℓ ≠ 1 →
      (∀ ρ' : Equiv.Perm 𝐕,
        Expr.readRoot (𝐑𝐃).comul (𝐑𝐃).root (𝐑𝐃).reading (twTerm 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯 ρ' Dg ℓ) = 0) ∧
      (W ≠ [] → ∀ c', twReadAt 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯 𝐌 c' ρ ((𝐊).loopU W Dg) ((𝐊).loopLU W ℓ) = 0 ∧
        ∀ pos : (i : Fin ((𝐓𝐋𝐔).word W (leftLift (𝐓𝐋𝐔).σ W ρ)).length) →
            Fin ((𝐑𝐃).readerCount (((𝐓𝐋𝐔).word W (leftLift (𝐓𝐋𝐔).σ W ρ)).get i)),
          twReadAt 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯 𝐌 c' ρ ((𝐊).loopS W Dg) ((𝐊).loopLS 𝐡𝐫 W (leftLift (𝐓𝐋𝐔).σ W ρ) pos ℓ) = 0)) := by
  have h1 := loops_full_core (hreaders := 𝐡𝐫) 𝐊 𝐌 (plusTwist_lawsAct X R ex) (plusTwistsLetters X R ex) W ρ (Expr.id [])
    (1 : (𝐑𝐃).Perms) rfl
  refine ⟨h1.2.2.1, h1.2.2.2.2.1, fun htop => ?_, fun htop => ⟨fun ρ' => ?_, fun hW c' => ⟨?_, fun pos => ?_⟩⟩⟩
  · have h := loops_full_core (hreaders := 𝐡𝐫) 𝐊 𝐌 (plusTwist_lawsAct X R ex) (plusTwistsLetters X R ex) W ρ Dg ℓ htop
    exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2⟩
  · exact RecordDatum.readRoot_liftTerm_twisted_eq_zero 𝐑𝐃 𝐥𝐰 (plusTwist_lawsAct X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage 𝐥𝐰) 𝐦 𝐫𝐝 𝚯 ρ' Dg ℓ htop
  · exact (𝐊).twReadAt_loopU_eq_zero (hreaders := 𝐡𝐫) 𝐌 (plusTwist_lawsAct X R ex) (plusTwistsLetters X R ex) W hW ρ
      Dg ℓ htop c'
  · exact (𝐊).twReadAt_loopS_eq_zero 𝐌 (plusTwist_lawsAct X R ex) (plusTwistsLetters X R ex) W hW ρ pos Dg ℓ htop c'

end SymPlGH.Paper.LoopsBridge

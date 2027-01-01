module

public import SymPlGH.Paper.Section14RecordPlusEntryDecoderLeafHalf
public import SymPlGH.Paper.Section14RecordPlusEntryIslandTreeLeaf

/-!
# The decoder leaf of the tree relation (Lemma 14.37, Section 14.10)

A listed readout with no absorbed crossing and the enlarged leaf of its decoder match as trees
(`matchAt_decoderLeaf`): the leaf node of the tree relation (`treeMatch_leaf`) with the halves related by the decoder
leaf on halves (`halfU_decoderLeaf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram castSource portWordAt Letter Word)
open scoped BigOperators Kronecker

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable {A : RegAlgebra Λ 𝕜} {dim : Fin n → ℕ} {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
  {Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜} {readers : Fin n → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜}
  {code : G ↪ Fin d} {hr : ∀ a, readers a ≤ d}
  {X Xe : CompressedExpansion S} {ws ws' : WordProgram} {fc : Fin S.coupons → Bool} {c₁ : Fin d} {aV a : Fin n}
  {R : ∀ v : List (Fin n), WordIdx dim v → WordIdx dim ([aV] ++ (v ++ [a])) → 𝕜} {cp : Expr S [aV] [a]}

/-- **The decoder leaf of the tree relation**: a listed readout with no absorbed crossing, with a chain of legs on its
target word, and the enlarged leaf of its decoder match as trees, when the decoder capped against `Aᵛ` has the value
of the readout after the identification (`hval`). -/
theorem matchAt_decoderLeaf (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (hσv : σ aV = 1) (hσa : σ a = 1) (lg : ℕ → Letter → CExpr S) (Zw : Word) (kr kd : Fin S.coupons)
    (pA pE pV pw pe p₁ p₀ : ℕ × Bool) (pa l : ℕ)
    (hpA : (portWordAt ws pA).map X.letterOf = [a]) (hpE : (portWordAt ws pE).map X.letterOf = [])
    (hpiece : ∀ o a', a' ∈ Zw → legPiece (lg o a') = true)
    (hlg : ∀ o a', a' ∈ Zw → LegExp X ws (lg o a') (X.letterOf a') (isReadLeg (lg o a')))
    (hkri : S.input kr = [a]) (hkro : S.output kr = Zw.map X.letterOf) (hfr : fc kr = false)
    (hpV : (portWordAt ws' pV).map Xe.letterOf = [aV]) (hpa : (portWordAt ws' (pa, false)).map Xe.letterOf = [a])
    (hpw : (portWordAt ws' pw).map Xe.letterOf = Zw.map X.letterOf)
    (hpe : (portWordAt ws' pe).map Xe.letterOf = [])
    (hkdi : S.input kd = []) (hkdo : S.output kd = Zw.map X.letterOf ++ [a])
    (Ecap : OExpr S [a, aV] []) (hcapX : CExpr.expandVars Xe ws' (.cap pV) = some (⟨[a, aV], [], Ecap⟩, []))
    (hcapP : PlainAt dim σ P mat Ecap) (capv : WordIdx dim [a] → WordIdx dim [aV] → 𝕜)
    (hcapv : ∀ x, Expr.value dim mat Ecap () x = capv (appendEquiv dim [a] [aV] x).1 (appendEquiv dim [a] [aV] x).2)
    (Edl : OExpr S ([aV] ++ (Zw.map X.letterOf ++ [a])) (Zw.map X.letterOf))
    (hdlX : CExpr.expandVars Xe ws' (.table l p₁ p₀) = some (⟨_, _, Edl⟩, []))
    (hdlP : PlainAt dim σ P mat Edl) (hdlv : ∀ o x, Expr.value dim mat Edl o x = R (Zw.map X.letterOf) o x)
    (hcp : PlainAt dim σ P mat cp)
    (hval : ∀ o v, ∑ x, capv x v * Expr.value dim mat (castSource hkdi (castTarget hkdo (Expr.coupon kd)))
        ((appendEquiv dim (Zw.map X.letterOf) [a]).symm (o, x)) () =
      ∑ y, Expr.value dim mat (castSource hkri (castTarget hkro (Expr.coupon kr))) o y * Expr.value dim mat cp y v) :
    TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp (readoutLeafC pA pE kr lg Zw)
      (decoderLeafC kd pV pw pe pa l p₁ p₀) := by
  obtain ⟨EF, psF, Ee, psE, hFX, hEX, hnone, hls, hlf, hbd, hro, hhalf⟩ :=
    halfU_decoderLeaf (A := A) (code := code) (hr := hr) (fc := fc) (c₁ := c₁) (R := R) complete readers_complete
      hσv hσa lg Zw kr kd pA pE pV pw pe p₁ p₀ pa l hpA hpE hpiece hlg hkri hkro hfr hpV hpa hpw hpe hkdi hkdo
      Ecap hcapX hcapP capv hcapv Edl hdlX hdlP hdlv hcp hval
  exact treeMatch_leaf EF psF hFX Ee psE hEX hnone hls hlf hbd hro hhalf

end SymPlGH.Paper.Section14Record

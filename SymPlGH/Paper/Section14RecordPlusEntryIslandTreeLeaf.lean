module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandTreeMatch
public import SymPlGH.Paper.Section14RecordPlusEntryBridgeReads

/-!
# The leaf node of the tree relation (Lemma 14.37, Section 14.10)

A listed readout of a detached tree and the enlarged leaf of its island core match as trees when their halves are
related at every tuple (`treeMatch_leaf`): a listed readout carries no forced label, so every tuple passes the forced
test, and the relation of the halves is the decoder step of `halfU_leaf_rail`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram castSource portWordAt)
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

/-- **The leaf node of the tree relation**: an expansion and an enlarged leaf with no forced label match as trees when
their island sites have the lengths of their variables and their halves are related at every tuple. -/
theorem treeMatch_leaf {F e : CExpr S} {Z : List (Fin n)} (EF : OExpr S [a] Z) (psF : List ℕ)
    (hFX : CExpr.expandVars X ws F = some (⟨[a], Z, EF⟩, psF))
    (Ee : OExpr S [aV, aV, a] Z) (psE : List ℕ) (hEX : CExpr.expandVars Xe ws' e = some (⟨[aV, aV, a], Z, Ee⟩, psE))
    (hnone : ∀ o ∈ (islandSites fc c₁ F e).2, o = none)
    (hls : (islandSites fc c₁ F e).1.length = psE.length) (hlf : (islandSites fc c₁ F e).2.length = psF.length)
    (hbd : ∀ s ∈ (islandSites fc c₁ F e).1, ∀ i ∈ s, i < psF.length)
    (hro : (readoutUnits fc 0 (wrapUnits F)).length = (decoderUnits e).length)
    (hhalf : ∀ y : List (Fin d), y.length = psF.length → ∀ ρ,
      halfU A dim σ P mat Pi readers Θ code hr ρ Ee (keptPos (islandSites fc c₁ F e).1 psE)
          (keptVals (islandSites fc c₁ F e).1 y) =
        railHalf σ P aV a (R Z) (Expr.value dim mat cp) ρ
          (halfU A dim σ P mat Pi readers Θ code hr (leftLift σ [a] ρ) EF psF y)) :
    TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp F e := by
  intro u v E ps hE
  rw [hFX] at hE
  simp only [Option.some.injEq, Prod.mk.injEq] at hE
  obtain ⟨hs, rfl⟩ := hE
  cases hs
  exact ⟨rfl, Ee, psE, hEX, hls, hlf, hbd, hro, fun y hy =>
    ⟨fun hno => absurd (forcedOK_of_none hnone y) hno, fun _ => hhalf y hy⟩⟩

end SymPlGH.Paper.Section14Record

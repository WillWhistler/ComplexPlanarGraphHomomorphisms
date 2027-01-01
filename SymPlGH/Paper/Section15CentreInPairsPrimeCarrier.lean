module

public import SymPlGH.Paper.Section15PairsOfLoopsLaws
public import SymPlGH.Paper.Section15LoopsSwapProj
public import SymPlGH.Paper.Section15LoopsSwapCross
public import SymPlGH.Paper.Section15CentreInPairsPrimeCopyReading

@[expose] public section

/-!
# Lemma 15.66: `J′` on the carriers of a fine cut

On the carriers of a fine cut the exchange `τ` of the strands is the carrier map `cExch false true`
(`FineCut.opens_tau`), and on the doubled wire it is the adjoint of the passage `U = c_{R,L}`
(`loopSwap_adj_eq_cExch`). So the projection `E_{J′}` of the pairs of loops with the two letters in the other order
is the range of the comparison code read through the exchange of the two letters of each factor:
`E_{J′} = σ^* E_J σ`, `σ = τ^* ⊗ τ^*`, on the carriers (`pairLoopsProj_false_eq_cJRangePrime`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker
open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Spaces.Pair

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d)

variable (d) in
/-- **The coordinates of the string `𝖢′ 𝖢′` of `J′`** as those of the pairs of carriers of `F_L F_R`. -/
abbrev pairCoordsPrime : stringWire d (pairWord false) ≃
    (FineProbeLabel S T false × FineProbeLabel S T true) × (FineProbeLabel S T false × FineProbeLabel S T true) :=
  (pairSplit d false).trans ((loopPair d false).prodCongr (loopPair d false))

/-- **The exchange of the two letters of each factor on the carriers**, `τ^* ⊗ τ^*`, from the pairs of host
carriers to `(F_L F_R)(F_L F_R)`. -/
def cPairExch : c.cHost ⊗ c.cHost ⟶
    c.cw (.tensor (.letter false) (.letter true)) ⊗ c.cw (.tensor (.letter false) (.letter true)) :=
  PassedCarrier.adj (c.cExch false true) ⊗ₘ PassedCarrier.adj (c.cExch false true)

/-- **The range of the comparison code read through the exchange of the letters**, `σ^* E_J σ`, `σ = τ^* ⊗ τ^*`. -/
def cJRangePrime : c.cw (.tensor (.letter false) (.letter true)) ⊗ c.cw (.tensor (.letter false) (.letter true)) ⟶
    c.cw (.tensor (.letter false) (.letter true)) ⊗ c.cw (.tensor (.letter false) (.letter true)) :=
  PassedCarrier.adj (cPairExch c) ≫ c.cJRange ≫ cPairExch c

/-- **The exchange of the strands on the carriers is the adjoint of the passage `U` on the doubled wire.** -/
theorem loopSwap_adj_eq_cExch :
    (loopSwap d)ᴴ = (PassedCarrier.mat (c.cExch false true)).submatrix (hostEquiv d) (loopPair d false) := by
  rw [← letterSwapAt_eq_loopSwap]
  ext ⟨t₁, t₂, ⟨⟩⟩ ⟨z₁, z₂, ⟨⟩⟩
  show finePass d false true (t₁, t₂) (z₁, z₂) * (1 : Matrix (stringWire d []) (stringWire d []) ℂ) () () =
    d.exch false true (t₁, t₂) (z₁, z₂)
  have h1 : (1 : Matrix (stringWire d []) (stringWire d []) ℂ) () () = 1 := Matrix.one_apply_eq _
  exact (congrArg (finePass d false true (t₁, t₂) (z₁, z₂) * ·) h1).trans (mul_one _)

theorem loopPairSwap_eq_cExch :
    loopPairSwap d = ((PassedCarrier.mat (c.cExch false true))ᴴ ⊗ₖ (PassedCarrier.mat (c.cExch false true))ᴴ).submatrix
      (pairCoordsPrime d) (pairCoords d) := by
  have hA : loopSwap d = ((PassedCarrier.mat (c.cExch false true))ᴴ).submatrix (loopPair d false) (hostEquiv d) := by
    have h := congrArg Matrix.conjTranspose (loopSwap_adj_eq_cExch c)
    rw [Matrix.conjTranspose_conjTranspose] at h
    exact h.trans (Matrix.conjTranspose_submatrix _ _ _)
  rw [loopPairSwap, hA]
  rfl

theorem conj_submatrix_equiv {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (A : Matrix α β ℂ)
    (N : Matrix β β ℂ) (e : γ ≃ α) (f : δ ≃ β) :
    A.submatrix e f * N.submatrix f f * (A.submatrix e f)ᴴ = (A * N * Aᴴ).submatrix e e := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- **The projection of the pairs of loops of `J′` on the carriers**: `E_{J′}` is the range of the comparison code
read through the exchange `σ = τ^* ⊗ τ^*` of the two letters of each factor: `E_{J′} = σ^* E_J σ`. -/
theorem pairLoopsProj_false_eq_cJRangePrime :
    pairLoopsProj d false =
      (PassedCarrier.mat (cJRangePrime c)).submatrix (pairCoordsPrime d) (pairCoordsPrime d) := by
  rw [loopPairSwap_pairLoopsProj, pairLoopsProj_eq_cJRange c, loopPairSwap_eq_cExch c]
  refine (conj_submatrix_equiv _ _ _ _).trans ?_
  rfl

/-- **`J′` opens to its carrier form**: the exchange `σ = τ^* ⊗ τ^*` of the letters (`hostPairExch`) opens to
`cPairExch`, and so `σ^* J σ`, `J` the range of the comparison code before the end cuts, opens to `cJRangePrime`. -/
theorem opens_jUncutRangePrime :
    c.Op (conjRange (D := BalObj.monoidalDagger (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass))
      (hostPairExch c.strands) c.vacuum.jUncutRange) (cJRangePrime c) := by
  have hσ : c.Op (hostPairExch c.strands) (cPairExch c) := Opens.tensor (Opens.adjoint c.opens_tau)
    (Opens.adjoint c.opens_tau)
  exact Opens.comp (Opens.adjoint hσ) (Opens.comp c.opens_jUncutRange hσ)

section Carried

open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} {d : FineCodeData X CR CL}
  {Y : Type} [Fintype Y] [DecidableEq Y] {m : Matrix Y (Y × Y) ℂ} {η : Matrix Y Unit ℂ}
  {r' : ℕ} {V' : Matrix Y (Fin r') ℂ} {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV' : CornerData (regularAlg m laws) V'} {hp' : V' * V'ᴴ ∈ regularAlg m laws}
  {Dl : Bool → OpenedLetterData laws std hV' hp'} {hk' : 0 < (cornerRefFrobenius hV').k}
  {c : FineCut d} {B : c.Bridge Dl hk'} (hB : c.Realizable B)
  (hmin : ∀ z, PassingProj m η laws (fun j => (Dl j).c) z → z * (V' * V'ᴴ) = V' * V'ᴴ ∨ z * (V' * V'ᴴ) = 0)

include hB hmin in
/-- `σ^* J σ` at the fine cut is realizable. -/
theorem nat_jUncutRangePrime :
    B.Nat (conjRange (D := BalObj.monoidalDagger (openedLetters (d.strandLetters c.R c.hV c.hp c.pass)))
      (hostPairExch c.strands) c.vacuum.jUncutRange) := by
  have hσ : B.Nat (hostPairExch c.strands) :=
    B.nat_tensorHom (B.nat_adjoint hB.tau) (B.nat_adjoint hB.tau)
  exact B.nat_comp (B.nat_adjoint hσ) (B.nat_comp (FineCut.carriedVacuum_data hB hmin).nat_jUncutRange hσ)

/-- **`J′` at the refined cut is the realization of `J′` at the fine cut**: `σ^* J σ`, `σ = τ^* ⊗ τ^*` the exchange of
the letters of the carried strands, is the realization of the same at the fine cut. -/
theorem carried_jUncutRangePrime :
    conjRange (D := BalObj.monoidalDagger (openedLetters Dl)) (hostPairExch (FineCut.carriedStrands hB))
        (FineCut.carriedVacuum hB hmin).jUncutRange =
      B.map (conjRange (D := BalObj.monoidalDagger (openedLetters (d.strandLetters c.R c.hV c.hp c.pass)))
        (hostPairExch c.strands) c.vacuum.jUncutRange) (nat_jUncutRangePrime hB hmin) := by
  rw [FineCut.carried_jUncutRange]
  have hσ : hostPairExch (FineCut.carriedStrands hB) =
      B.map (hostPairExch c.strands) (B.nat_tensorHom (B.nat_adjoint hB.tau) (B.nat_adjoint hB.tau)) := by
    show (BalObj.monoidalDagger (openedLetters Dl)).adjoint (B.map c.strands.τ hB.tau) ⊗ₘ
        (BalObj.monoidalDagger (openedLetters Dl)).adjoint (B.map c.strands.τ hB.tau) = _
    rw [B.fold_adjoint, B.fold_tensorHom]
    rfl
  unfold conjRange
  rw [hσ]
  erw [B.fold_adjoint, B.fold_comp, B.fold_comp]
  rfl

end Carried

section Refined

open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d)

set_option quotPrecheck false

set_option hygiene false in
local notation "AC" => (FineCut.centreCornerAt c).centreRefinedCut
  ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _)) (FineCut.summandBalanced c)

set_option hygiene false in
local notation "HB" => (FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _)

/-- **The object `J′` of Lemma 15.66 at the cut refined by the numbered centre and on the doubled wire**:
(1) on the string `𝖢′ 𝖢′` the projection `E_{J′}` of the pairs of loops with the letters in the other order is the
carrier map `σ^* E_J σ` (`cJRangePrime`) in the coordinates of the pairs of carriers of `F_L F_R`; (2) `σ^* J σ`,
`J` the range of the comparison code before the end cuts at the fine cut and `σ = τ^* ⊗ τ^*`, opens to it; (3) the
object `σ^* J σ` of the refined cut, whose COPY readings are those of `lemma_15_66_labels_of_copyReading_prime`, is
the realization of `σ^* J σ` at the fine cut. -/
theorem refined_jUncutRangePrime :
    pairLoopsProj d false =
        (PassedCarrier.mat (cJRangePrime c)).submatrix (pairCoordsPrime d) (pairCoordsPrime d) ∧
      c.Op (conjRange (D := BalObj.monoidalDagger (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass))
        (hostPairExch c.strands) c.vacuum.jUncutRange) (cJRangePrime c) ∧
      conjRange (D := BalObj.monoidalDagger (openedLetters (AC).Dl)) (hostPairExch (AC).Ks) (AC).W.jUncutRange =
        (FineCut.centreCornerAt c).bridge.map
          (conjRange (D := BalObj.monoidalDagger (openedLetters (d.strandLetters c.R c.hV c.hp c.pass)))
            (hostPairExch c.strands) c.vacuum.jUncutRange)
          (nat_jUncutRangePrime HB (FineCut.centreCornerAt c).hmin) :=
  ⟨pairLoopsProj_false_eq_cJRangePrime c, opens_jUncutRangePrime c,
    carried_jUncutRangePrime HB (FineCut.centreCornerAt c).hmin⟩

end Refined

end SymPlGH.Paper.Section15Steps

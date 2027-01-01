module

public import SymPlGH.Core.TwoCurrentChartProjection
public import SymPlGH.Core.UniformSplitAtomChart
public import SymPlGH.Problem.NativeFine.NativeFineRoundTrip
public import SymPlGH.Problem.NativeFine.NativeFineCodeTransport

/-!
# Paid inverse passages of the native fine code

Compress the original cable at its paid common projection.
The opposite compression is its adjoint by the actual round
trip. Both are placed on the original occupied cuts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeNeutralProbeFamily

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {Z : Type} {V : Z → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  [∀ j, Nonempty (V j)] [Nonempty (Fin l ⊕ Fin r)]
  (F : NativeNeutralProbeFamily R V) (i : Z)

local notation "emb" => P.field.complexEmbedding
local notation "Site" => V i
local notation "J" => F.chart i
local notation "Pair" => orderedProductChart J J
local notation "word" => neutralChannelWord (F.shore i)
local notation "site" => (fun _ : Fin 1 => F.shore i)
local notation "cross" => (NativeProbeExchange.exchange (F.exchange i i))
local notation "Id" => (1 : Matrix (V i) (V i) ℂ)

omit [Nonempty (Fin l ⊕ Fin r)] in
private theorem zeroAppend (n m : ℕ) :
    Fin.append (0 : Fin n → R.PortCurrent) (0 : Fin m → R.PortCurrent) = 0 := by
  funext i
  exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i

/-- The exact code-compressed self-cables are inverse unitaries
with both paid orientations in the original field. -/
theorem paid_selfCodeInverse
    {E : Matrix (Site × Site) (Site × Site) ℂ} (D : SplitExpectationModel Site E)
    (root : Fin D.blockCount) (rankOne : ∀ a, D.multiplicity a = 1)
    (uniform : ∀ a, D.size a = D.size root)
    (code : D.commutantChannel ∈ R.currentCodeMapBank word word 0 0 Pair Pair)
    (native : SupportedAnchoredExpectation (I := Site) R word 0 Pair E)
    (common : ∀ A, SupportedAnchoredExpectation (I := Site) R word 0 Pair A → E * A = E ∧ A * E = E)
    (real : ∀ x a, star (J x a) = J x a)
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ t, emb (conj t) = star (emb t))
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ j a, emb (P.leftFields.get (M.leftLabel j) a) = star (emb (P.leftFields.get j a)))
    (right : ∀ j b, emb (P.rightFields.get (M.rightLabel j) b) = star (emb (P.rightFields.get j b)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite) :
    let B := D.uniformAtomChart root
    let H := Pair * B
    let forward := restrictBetweenCurrentCharts B B (successiveCarrierPassage cross cross)
    let backward := (Id ⊗ₖ B)ᴴ * (successiveCablePassage cross cross * (B ⊗ₖ Id))
    forward ∈ R.currentCodeMapBank (Fin.append site word) (Fin.append word site)
      0 0 (orderedProductChart J H) (orderedProductChart H J) ∧
    backward ∈ R.currentCodeMapBank (Fin.append word site) (Fin.append site word)
      0 0 (orderedProductChart H J) (orderedProductChart J H) ∧
    forwardᴴ * forward = 1 ∧ forward * forwardᴴ = 1 ∧ backward = forwardᴴ ∧
    successiveCarrierPassage cross cross * (Id ⊗ₖ B) = (B ⊗ₖ Id) * forward ∧
    successiveCablePassage cross cross * (B ⊗ₖ Id) = (Id ⊗ₖ B) * backward := by
  intro B H forward backward
  let X := F.exchange i i
  let T := successiveCarrierPassage cross cross
  let U := successiveCablePassage cross cross
  let input := Id ⊗ₖ B
  let output := B ⊗ₖ Id
  let Q := D.commutantChannel
  have iso : Bᴴ * B = 1 := D.uniformAtomChart_isometry root rankOne uniform
  have projection : B * Bᴴ = Q := D.uniformAtomChart_projection root rankOne uniform
  have reflection : oppositeProbePassage X.exchange = X.exchange := by
    ext p q
    exact (probeExchange_reflection X.exchange X.iso X.coiso X.copyLeft X.copyRight p q).symm
  have read : mixedProbePassage X.exchange X.exchange = T := by
    change mixedProbePassage X.exchange X.exchange = successiveCarrierPassage X.exchange X.exchange
    rw [mixedProbePassage,reflection,successiveCarrierPassage]
  have raw := F.endomorphismPassage_transports_code i i D code M edge left right conj keep finite
  change mixedProbePassage X.exchange X.exchange * (Id ⊗ₖ Q) =
    (Q ⊗ₖ Id) * mixedProbePassage X.exchange X.exchange at raw
  rw [read] at raw
  have enterIso : inputᴴ * input = 1 := by
    simp only [input,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      Matrix.mul_one,iso,Matrix.one_kronecker_one]
  have tIso := (successiveCarrierPassage_unitary X.exchange X.exchange X.iso X.coiso X.iso X.coiso).1
  obtain ⟨slide,source,target,_⟩ := restrictBetweenCurrentCharts_of_projection B B
    (by convert iso) (by convert iso) T tIso (by simpa only [projection] using raw)
  have roundTrip : (U * T) * input = input := by
    ext p ⟨j,a⟩
    let v (x : Site) := Id x j
    have column : input.col (j,a) = (D.atomColumnLength root)⁻¹ •
        (fun q : Site × (Site × Site) => v q.1 * D.codeAtom a q.2.1 q.2.2) := by
      funext q
      change Id q.1 j * ((D.atomColumnLength root)⁻¹ * D.codeAtom a q.2.1 q.2.2) = _
      simp only [Pi.smul_apply,smul_eq_mul,v]
      ring
    have fixed := F.selfRoundTrip_fixesAtom i D rankOne native common real M conj keep edge left right finite a v
    change ((U * T) *ᵥ input.col (j,a)) p = input.col (j,a) p
    rw [column,Matrix.mulVec_smul,fixed]
  have returnProduct : backward * forward = 1 := by
    calc
      _ = inputᴴ * (U * (output * forward)) := by
        change (inputᴴ * (U * output)) * forward = _
        simp only [Matrix.mul_assoc]
      _ = inputᴴ * ((U * T) * input) := by rw [← slide,Matrix.mul_assoc]
      _ = _ := by rw [roundTrip,enterIso]
  have inverse : backward = forwardᴴ := by
    calc
      _ = (backward * forward) * forwardᴴ := by first | rw [Matrix.mul_assoc,target,Matrix.mul_one] | (rw [Matrix.mul_assoc, target]; dsimp only; rw [Matrix.mul_one])
      _ = _ := by rw [returnProduct,Matrix.one_mul]
  have returnSlide : U * output = input * backward := by
    calc
      _ = (U * (output * forward)) * forwardᴴ := by
        simp only [Matrix.mul_assoc,show forward * forwardᴴ = 1 from target,Matrix.mul_one]
      _ = input * backward := by rw [← slide,← Matrix.mul_assoc U,roundTrip,inverse]
  have pairIso := orderedProductChart_isometry J J (F.isometry i) (F.isometry i)
  have actual := F.paid_endomorphismPassage i i
  change mixedProbePassage X.exchange X.exchange ∈ R.currentCodeMapBank (Fin.append site word)
    (Fin.append word site) 0 0 (orderedProductChart J Pair) (orderedProductChart Pair J) at actual
  rw [read] at actual
  have codePlaced : B * Bᴴ ∈ R.currentCodeMapBank word word 0 0 Pair Pair := by
    rw [projection]
    exact code
  have paid := R.currentCodeMapBank_restrictCarrier
    (F.isometry i) (by convert pairIso) B T (F.wire i) codePlaced
    (by simpa only [zeroAppend] using actual)
  have forwardPaid : forward ∈ R.currentCodeMapBank (Fin.append site word) (Fin.append word site)
      0 0 (orderedProductChart J H) (orderedProductChart H J) := by
    simpa only [zeroAppend] using paid
  have backPaid := R.currentCodeMapBank_adjoint M edge left right conj keep forwardPaid
  rw [← inverse] at backPaid
  exact ⟨forwardPaid,backPaid,source,target,inverse,slide,returnSlide⟩

end SymPlGH.TwoSorted.NativeNeutralProbeFamily

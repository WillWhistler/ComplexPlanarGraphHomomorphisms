module

public import SymPlGH.Problem.Native.NativeLeftInverseSquareEnvelope
public import SymPlGH.Problem.NativeField.NativeFieldEnvelopeFactor
public import SymPlGH.Problem.Placed.PlacedFieldEnvelopeJoin
public import SymPlGH.Problem.EnvelopeDecoderScalar

/-!
# The mirrored decoder on the common right square word

The mixed reader on the exchanged palette keeps its literal
field charge. Its inverse square input uses the original
left-to-right source, so the sewn decoder returns a left
output over the same right square reference.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Classical Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (conj : P.field.K →+* P.field.K)
  (leftChart : FieldReaderClassChart conj (leftSquareRows P) q)
  (rightChart : FieldReaderClassChart conj (rightSquareRows P) q)
  [Fintype (FieldReaderClass (leftSquareRows P))]
  [Fintype (FieldReaderClass (rightSquareRows P))]
  {rows : Fin q → Fin q × Fin q → P.field.K} {mass : ℕ}
  (fieldChart : FieldReaderClassChart conj rows mass)
  [classFintype : Fintype (FieldReaderClass rows)]

local notation "embed" => P.field.complexEmbedding
local notation "h" => leftSquareFundamentalCurrent R
local notation "g" => inverseSquareFundamentalCurrent R
local notation "inverseL" => leftInverseSquareCarrierChart conj leftChart
local notation "chartR" => inverseSquareCarrierChart embed conj rightChart 1
local notation "fieldAt" => fieldClassInclusion fieldChart embed
local notation "leftSites[" m "]" => (fun _ : Fin m => false)
local notation "rightSites[" m "]" => (fun _ : Fin m => true)

private def recastInput {l r a b : ℕ} {Q : Presentation l r} {T : ResiduePalette Q}
    {u v : Fin a → Bool} {w : Fin b → Bool} {p s : Fin a → T.PortCurrent} {z : Fin b → T.PortCurrent}
    (G : MarkedRectangularOperator T u w p z) (word : u = v) (grade : p = s) :
    MarkedRectangularOperator T v w s z := by
  subst v s
  exact G

private theorem table_recastInput {l r a b : ℕ} {Q : Presentation l r} {T : ResiduePalette Q}
    {u v : Fin a → Bool} {w : Fin b → Bool} {p s : Fin a → T.PortCurrent} {z : Fin b → T.PortCurrent}
    (G : MarkedRectangularOperator T u w p z) (word : u = v) (grade : p = s) :
    (recastInput G word grade).table = G.table := by
  subst v s
  rfl

/-- The raw decoder of the exchanged palette gives a left decoder
on the fundamental right square word and the supplied occupied
right-host field chart. Its exact coefficients and all ordered
input slots survive the exchange; the unitary of the square word
is the class compression of the square source. -/
theorem exists_nativeLeftFieldDecoder_onEnvelope
    (order : 0 < q) (positiveMass : 0 < mass) (N : ℕ) (positive : 0 < N)
    (leftDivides : R.leftOrder ∣ 2*N) (periodic : ∀ x y, P.block x y ^ (2*N) = 1)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (k : ℕ) {p : Fin 1 → R.transpose.PortCurrent}
    (charge : p = (fun _ => (-(k • h)).swap))
    (F : MarkedRectangularOperator R.transpose rightControl leftOutputs p 0)
    (S : MarkedRectangularOperator R.transpose rightControl rightControl p p)
    (M : MarkedMirrorPlacement R)
    (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y))
    (scale : P.field.K)
    (read : ∀ y x, F.table (outputEmbedding q q x) (controlEmbedding q q y) = scale * rows y x)
    (target : Matrix (Fin q × Fin q) (FieldReaderClass rows) ℂ) (targetIso : targetᴴ*target=1)
    (Lf : ExactFieldPresentation) (sf : Lf.K) (sfLive : sf ≠ 0)
    (fieldRead : ((F.conjugate M.swapShores).table.submatrix (outputEmbedding q q) (controlEmbedding q q)).map embed *
        fieldAt = Lf.complexEmbedding sf • target)
    (Ld : ExactFieldPresentation) (d : Ld.K) (dLive : d ≠ 0)
    (decoder : Matrix (Fin q) (FieldReaderClass (leftSquareRows P) × FieldReaderClass rows) Ld.K)
    (decode : occupiedFieldDecoder S (placedReaderGram F M.swapShores) embed (inverseL k) fieldAt =
      Ld.complexEmbedding d • decoder.map Ld.complexEmbedding) :
    leftChart.width = rightChart.width ∧
    ∃ T : Matrix (FieldReaderClass (leftSquareRows P)) (FieldReaderClass (rightSquareRows P)) ℂ,
      Tᴴ*T=1 ∧ T*Tᴴ=1 ∧
      squareSourceMatrix embed = (Real.sqrt ((q*rightChart.width : ℕ) : ℝ) : ℂ) •
        (fieldClassInclusion leftChart embed * T * (chartR)ᴴ) ∧
      ∃ n : ℕ, n+1 ≤ N ∧ (n+1+k) % N = 0 ∧ (k % N = 0 → n+1 = N) ∧
        ∃ G : MarkedRectangularOperator R (Fin.append rightSites[n+1] rightSites[2]) leftSites[1]
            (Fin.append (fun _ => g) 0) 0,
          ∃ (L : ExactFieldPresentation) (e : Ld.K →ₐ[ℚ] L.K) (s : L.K),
            (∀ z, L.intoQbar (e z) = Ld.intoQbar z) ∧ s ≠ 0 ∧
            L.complexEmbedding s = star (
              ((Real.sqrt ((q*rightChart.width : ℕ) : ℝ) : ℂ)^(n+1) *
                (((q : ℂ)^(n+1) * (leftChart.width : ℂ)) * ((q : ℂ) * (leftChart.width : ℂ))^(n+1) *
                  ((Real.sqrt (leftChart.width : ℝ) : ℂ)⁻¹)^n)) * Lf.complexEmbedding sf) *
              Ld.complexEmbedding d ∧
            let U := repeatedClassInclusion (chartR*Tᴴ) (n+1) ⊗ₖ target
            let input := fun x : (Fin (n+1) → Fin q) × (Fin q × Fin q) =>
              Sum.swap ∘ Fin.append (Sum.inl ∘ x.1) (outputEmbedding q q x.2)
            Uᴴ*U=1 ∧ (G.table.submatrix (leftColourEmbedding q q) input).map embed =
              L.complexEmbedding s • (decoder.map Ld.complexEmbedding * Uᴴ) := by
  subst p
  obtain ⟨width,T,ti,tc,factor,family⟩ := exists_nativeLeftInverseSquareEnvelope conj leftChart rightChart
    order N positive leftDivides periodic compatible M edge left right
  obtain ⟨n,nLe,nResidue,nZero,A,Ls,es,sq,_,sqLive,sqScale,_,sqIso,sqRead⟩ := family k
  let Ms := M.swapShores
  let conjugate : P.transpose.field.K →+* P.transpose.field.K := conj
  let field : FieldReaderClassChart conjugate rows mass := fieldChart
  let reflectedFintype : Fintype (FieldReaderClass (K := P.transpose.field.K) rows) := classFintype
  let Q := A.swapShores
  let Y := repeatedClassInclusion (chartR*Tᴴ) (n+1)
  have squareRead : (Q.table.submatrix (fun x : Fin (n+1) → Fin q => Sum.inl ∘ x) (controlEmbedding q q)).map embed =
      Ls.complexEmbedding sq • (Y*(inverseL k)ᴴ) := by
    ext out x
    change embed (A.swapShores.table (Sum.swap ∘ Sum.inr ∘ out) (Sum.swap ∘ leftColourEmbedding q q x)) = _
    rw [A.table_swapShores]
    exact congrFun (congrFun sqRead out) x
  have readField : ((F.conjugate Ms).table.submatrix (outputEmbedding q q) (controlEmbedding q q)).map embed =
      Lf.complexEmbedding sf • (target*fieldAtᴴ) :=
    @table_placedFieldEnvelope_factor q q P.transpose R.transpose _ _ rows mass reflectedFintype
      F Ms conjugate compatible (fun y x => edge x y) right left field
      positiveMass scale read target (Lf.complexEmbedding sf) fieldRead
  have eRead (x y) := (congrArg embed (edge y x)).trans (compatible (P.block y x))
  have lRead (m x) := (congrArg embed (right m x)).trans (compatible (P.rightFields.get m x))
  have rRead (m y) := (congrArg embed (left m y)).trans (compatible (P.leftFields.get m y))
  let B := ((Q.parallel (F.conjugate Ms)).adjoint Ms).series (placedFieldDecoder S (placedReaderGram F Ms))
  have sewn := table_placedFieldDecoder_onEnvelope Q F S Ms embed eRead lRead rRead
    (fun x : Fin (n+1) → Fin q => Sum.inl ∘ x) (inverseL k) Y fieldAt target
    (Ls.complexEmbedding sq) (Lf.complexEmbedding sf) (Ld.complexEmbedding d) (decoder.map Ld.complexEmbedding)
    squareRead readField decode
  have inputWord : (fun i => !(Fin.append (fun j => !rightSites[n+1] j) leftOutputs) i) =
      Fin.append rightSites[n+1] rightSites[2] := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left,Fin.append_left]
      rfl
    · rw [Fin.append_right,Fin.append_right]
      rfl
  have inputGrade : (fun i : Fin (n+1+2) =>
      (Fin.append (fun _ : Fin (n+1) => (g).swap) (-(0 : Fin 2 → R.transpose.PortCurrent)) i).swap) =
      Fin.append (fun _ : Fin (n+1) => g) (0 : Fin 2 → R.PortCurrent) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact (congrArg Prod.swap (Fin.append_left (fun _ : Fin (n+1) => (g).swap)
        (-(0 : Fin 2 → R.transpose.PortCurrent)) j)).trans
        (Fin.append_left (fun _ : Fin (n+1) => g) (0 : Fin 2 → R.PortCurrent) j).symm
    · let swap (z : R.transpose.PortCurrent) : R.PortCurrent := z.swap
      let neutral := -(0 : Fin 2 → R.transpose.PortCurrent)
      have empty : swap (neutral j) = (0 : R.PortCurrent) := by
        dsimp only [neutral]
        rw [neg_zero,Pi.zero_apply]
        rfl
      have inField := congrArg swap (Fin.append_right (fun _ : Fin (n+1) => (g).swap) neutral j)
      have onRight : Fin.append (fun _ : Fin (n+1) => g) (0 : Fin 2 → R.PortCurrent) (Fin.natAdd (n+1) j) = 0 :=
        Fin.append_right _ _ j
      exact inField.trans (empty.trans onRight.symm)
  let G : MarkedRectangularOperator R (Fin.append rightSites[n+1] rightSites[2]) leftSites[1]
      (Fin.append (fun _ => g) 0) 0 := recastInput (T := R) B.swapShores inputWord inputGrade
  obtain ⟨L,e,s,preserve,live,scalar⟩ := Ls.exists_envelopeDecoderScalar Lf Ld sq sf d sqLive sfLive dLive
  refine ⟨width,T,ti,tc,factor,n,nLe,nResidue,nZero,G,L,e,s,preserve,live,?_,?_,?_⟩
  · rw [scalar,sqScale]
  · rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,sqIso,targetIso,Matrix.one_kronecker_one]
  · rw [scalar]
    ext y x
    let out := controlEmbedding q q y
    let input := Fin.append (Sum.inl ∘ x.1) (outputEmbedding q q x.2)
    have recast : G.table = B.swapShores.table := table_recastInput (T := R) B.swapShores inputWord inputGrade
    have pins : G.table (Sum.swap ∘ out) (Sum.swap ∘ input) = B.table out input :=
      (congrFun (congrFun recast _) _).trans (B.table_swapShores out input)
    exact (congrArg embed pins).trans (congrFun (congrFun sewn y) x)

end SymPlGH.TwoSorted.FieldReaderCycle

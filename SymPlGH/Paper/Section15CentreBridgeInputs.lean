module

public import SymPlGH.Paper.Section15CentreWire
public import SymPlGH.Paper.Section15ExtensionBridgeWord
public import SymPlGH.Evaluation.Odd.Fine.FineCutCarried

@[expose] public section

attribute [local simp] Function.swap

/-!
# The inputs of the word bridge along the chain of the centre-refined reference

* `FineCut.strandScalarClass c`: the maps of words of the fine strands natural for both strand
  passages of the cut, a class closed under the operations of the monoidal dagger category whose
  closed arrows are scalars (the closed arrows of the cut natural for both strands are scalars).
* `FineCut.strandLetters_eq`, `FineCut.fineRead_eq`: the opened fine strand letters are the opened
  letters of the strand carriers, and the reading of the fine cut is the balanced reading of them.
* `extLetters_toCarrier`: the opened carriers of opened letters give back the opened letters.
* `CentreStage.letter_tie`: at every stage of the tower, the passage of a letter through the stage is
  tied to its passage through the base reference along the column chain,
  `c_A (K ⊗ 1) = (1 ⊗ K) c₀`; read through the numbering of the centre-refined reference
  (`FineCentreWire.numStrandPass`, `FineCentreWire.numStrandPass_tie`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

section NaturalInv

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : MonoidalDagger C} (X : DetectorPassage d)

/-- The inverse of a natural isomorphism is natural. -/
theorem natural_inv_of_iso {T T' : C} (f : T ≅ T') (hf : X.Natural f.hom) : X.Natural f.inv := by
  unfold DetectorPassage.Natural at hf ⊢
  calc X.obj ◁ f.inv ≫ X.pass T = X.obj ◁ f.inv ≫ X.pass T ≫ f.hom ▷ X.obj ≫ f.inv ▷ X.obj := by
        rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
    _ = X.obj ◁ f.inv ≫ X.obj ◁ f.hom ≫ X.pass T' ≫ f.inv ▷ X.obj := by
        rw [← Category.assoc (X.pass T), ← hf, Category.assoc]
    _ = X.pass T' ≫ f.inv ▷ X.obj := by
        rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]

end NaturalInv

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : SymPlGH.Evaluation.Odd.Fine.FineCut d)

/-- **The opened fine strand letters are the opened letters of the strand carriers.** -/
theorem strandLetters_eq :
    openedLetters (d.strandLetters c.R c.hV c.hp c.pass) = carrierLetters c.R c.hV c.hp d.strandCarrier c.pass :=
  rfl

/-- **The reading of the fine cut is the balanced reading of the strand carriers.** -/
theorem fineRead_eq :
    d.fineRead c.R c.hV c.hp c.pass c.hk = balPositiveRead (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass) c.hk :=
  rfl

/-- **The class of maps of words natural for both strands of the fine cut**: closed under the operations of the
monoidal dagger category; its closed arrows are scalars. -/
def strandScalarClass : ScalarClass (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass) where
  N f := ∀ p, (c.crossings.toCutDetectors.X p).Natural f
  id X p := DetectorPassage.natural_id X
  comp hf hg p := DetectorPassage.natural_comp (hf p) (hg p)
  zero X Y p := DetectorPassage.natural_zero 
  add hf hg p := DetectorPassage.natural_add (hf p) (hg p)
  smul a _ hf p := DetectorPassage.natural_smul a (hf p)
  whiskerLeft X _ _ _ hf p := DetectorPassage.natural_whiskerLeft X (hf p)
  whiskerRight Y hf p := DetectorPassage.natural_whiskerRight (hf p) Y
  assoc X Y Z p := DetectorPassage.natural_associator X Y Z
  assoc_inv X Y Z p := natural_inv_of_iso _ (α_ X Y Z) (DetectorPassage.natural_associator X Y Z)
  leftUnitor X p := DetectorPassage.natural_leftUnitor X
  leftUnitor_inv X p := natural_inv_of_iso _ (λ_ X) (DetectorPassage.natural_leftUnitor X)
  rightUnitor X p := DetectorPassage.natural_rightUnitor X
  rightUnitor_inv X p := natural_inv_of_iso _ (ρ_ X) (DetectorPassage.natural_rightUnitor X)
  adjoint hf p := DetectorPassage.natural_adjoint (hf p)
  scalar z hz := c.crossings.scalar z hz

end FineCut

section Letters

variable {X₀ : Type} [Fintype X₀] [DecidableEq X₀] {m : Matrix X₀ (X₀ × X₀) ℂ} {η : Matrix X₀ Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1} {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X₀ (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}
  {L : Type}

/-- **The opened carriers of opened letters give back the opened letters.** -/
theorem extLetters_toCarrier (Dl : L → OpenedLetterData laws std hV hp) :
    extLetters (fun a => (Dl a).toCarrier) = openedLetters Dl :=
  rfl

end Letters

section Tie

variable {X₀ Y N : Type} [Fintype X₀] [DecidableEq X₀] [Fintype Y] [DecidableEq Y] [Fintype N] [DecidableEq N]

/-- **The successive passage of a letter through a reference and a passed algebra is tied to its passage
through the reference along `x ↦ x ⊗ ηN`**, when the unit of the algebra passes the letter. -/
theorem successive_extK_tie (c₁ : Matrix (Y × X₀) (X₀ × Y) ℂ) (t : Matrix (Y × N) (N × Y) ℂ)
    (ηN : Matrix N Unit ℂ) (ht : MatrixPassNatural unitCarrierPassage t ηN) :
    successiveCablePassage c₁ t *
        ((Matrix.of fun (p : X₀ × N) (x : X₀) => if p.1 = x then ηN p.2 () else 0) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ Matrix.of fun (p : X₀ × N) (x : X₀) => if p.1 = x then ηN p.2 () else 0) * c₁ := by
  ext ⟨y, x, n⟩ ⟨x₀, y₀⟩
  have hu := fun w => unitPoint_apply ht w n y₀
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply,
    successiveCablePassage, passageBlock, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc ∑ y_1, (∑ i, c₁ (y, x) (x₀, i) * t (i, n) (y_1, y₀)) * ηN y_1 ()
      = ∑ i, c₁ (y, x) (x₀, i) * ∑ y_1, ηN y_1 () * t (i, n) (y_1, y₀) := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [hu, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        try ring

end Tie

namespace CentreStage

variable {D : CentreTowerData}

/-- **The passage of a letter through a stage is tied to its passage through the base reference along the column
chain**: `c_A (K ⊗ 1) = (1 ⊗ K) c₀`. -/
theorem letter_tie : ∀ (n : ℕ) (a : D.L), (D.stage n).c a * ((D.stage n).chain.K ⊗ₖ (1 : Matrix (D.ℓ₀ a).Y (D.ℓ₀ a).Y ℂ)) =
      ((1 : Matrix (D.ℓ₀ a).Y (D.ℓ₀ a).Y ℂ) ⊗ₖ (D.stage n).chain.K) * (D.ℓ₀ a).c
  | 0, a => by
      change (D.ℓ₀ a).c * ((1 : Matrix D.X₀ D.X₀ ℂ) ⊗ₖ (1 : Matrix (D.ℓ₀ a).Y (D.ℓ₀ a).Y ℂ)) =
        ((1 : Matrix (D.ℓ₀ a).Y (D.ℓ₀ a).Y ℂ) ⊗ₖ (1 : Matrix D.X₀ D.X₀ ℂ)) * (D.ℓ₀ a).c
      rw [one_kronecker_one, one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
  | n + 1, a => by
      have ih := letter_tie n a
      have ht : successiveCablePassage ((D.stage n).c a) (D.pass a).cN *
          ((D.stage n).E.extK ⊗ₖ (1 : Matrix (D.ℓ₀ a).Y (D.ℓ₀ a).Y ℂ)) =
          ((1 : Matrix (D.ℓ₀ a).Y (D.ℓ₀ a).Y ℂ) ⊗ₖ (D.stage n).E.extK) * (D.stage n).c a :=
        successive_extK_tie ((D.stage n).c a) (D.pass a).cN D.E₀.ηN (D.pass a).natUnit
      change successiveCablePassage ((D.stage n).c a) (D.pass a).cN *
          (((D.stage n).E.extK * (D.stage n).chain.K) ⊗ₖ (1 : Matrix (D.ℓ₀ a).Y (D.ℓ₀ a).Y ℂ)) =
        ((1 : Matrix (D.ℓ₀ a).Y (D.ℓ₀ a).Y ℂ) ⊗ₖ ((D.stage n).E.extK * (D.stage n).chain.K)) * (D.ℓ₀ a).c
      have e1 : ((D.stage n).E.extK * (D.stage n).chain.K) ⊗ₖ (1 : Matrix (D.ℓ₀ a).Y (D.ℓ₀ a).Y ℂ) =
          ((D.stage n).E.extK ⊗ₖ (1 : Matrix (D.ℓ₀ a).Y (D.ℓ₀ a).Y ℂ)) *
            ((D.stage n).chain.K ⊗ₖ (1 : Matrix (D.ℓ₀ a).Y (D.ℓ₀ a).Y ℂ)) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      have e2 : (1 : Matrix (D.ℓ₀ a).Y (D.ℓ₀ a).Y ℂ) ⊗ₖ ((D.stage n).E.extK * (D.stage n).chain.K) =
          ((1 : Matrix (D.ℓ₀ a).Y (D.ℓ₀ a).Y ℂ) ⊗ₖ (D.stage n).E.extK) *
            ((1 : Matrix (D.ℓ₀ a).Y (D.ℓ₀ a).Y ℂ) ⊗ₖ (D.stage n).chain.K) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      rw [e1, e2, ← Matrix.mul_assoc, ht, Matrix.mul_assoc, ih, Matrix.mul_assoc]

end CentreStage

namespace FineCentreWire

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} {c : SymPlGH.Evaluation.Odd.Fine.FineCut d} (W : FineCentreWire c)

/-- The passage of a fine strand through the centre-refined reference. -/
def strandAt (p : Bool) : Matrix (FineProbeLabel S T p × W.centreRef.X) (W.centreRef.X × FineProbeLabel S T p) ℂ :=
  W.centreRef.c (some p)

/-- **The passage of a fine strand through the centre-refined reference**, in numbered coordinates. -/
def numStrandPass (p : Bool) :
    Matrix (FineProbeLabel S T p × Fin W.refDim) (Fin W.refDim × FineProbeLabel S T p) ℂ :=
  ((1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ) ⊗ₖ W.refNumberingᴴ) * W.strandAt p *
    (W.refNumbering ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ))

/-- The column chain of the fine reference into the centre-refined reference. -/
def chainAt : Matrix W.centreRef.X (Fin c.k) ℂ := W.centreRef.chain.K

theorem centreChain_K : W.centreChain.K = W.refNumberingᴴ * W.chainAt := rfl

/-- **The tie of the strand passages along the chain of the centre-refined reference**:
`c' (K ⊗ 1) = (1 ⊗ K) c₀`, with `K` the chain of the fine reference into the numbered centre-refined
reference and `c₀` the compressed passage of the strand carrier. -/
theorem numStrandPass_tie (p : Bool) :
    W.numStrandPass p * (W.centreChain.K ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) =
      ((1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ) ⊗ₖ W.centreChain.K) *
        d.codeFamily.compPass (d.strandCarrier p) c.sort c.R.ι := by
  have ht : W.strandAt p * (W.chainAt ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) =
      ((1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ) ⊗ₖ W.chainAt) *
        d.codeFamily.compPass (d.strandCarrier p) c.sort c.R.ι :=
    CentreStage.letter_tie (D := W.towerData) W.z (some p)
  rw [centreChain_K, numStrandPass, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc W.refNumbering,
    finNumbering_iso', Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, ht, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

end FineCentreWire

end SymPlGH.Paper.Section15

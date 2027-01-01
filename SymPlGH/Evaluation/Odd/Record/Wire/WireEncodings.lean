module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireSlotLeaves
public import SymPlGH.Evaluation.Odd.Fine.CarrierEncodings
public import SymPlGH.Decision.Compile.Bal.OddCol.CupCopy

@[expose] public section

attribute [local simp] Function.swap

/-!
# The encodings and the leaf columns of a chain datum over the words of the wires (Section 44)

Section 43 (`j(p) = η ⊗ p`; the columns sum to `j(σ)`), Section 44.

* `BimCat.cupShape_false`, `BimCat.cupShape_true`: a cup, and the adjoint of a cap, written through identities.

The realization of a one-letter word of the wires is the realization of its letter, so the encodings of the letters
of a chain datum are encodings of the letters over the words of the wires, with the same properties:

* `realCup_wireWords_false`, `realCup_wireWords_true`: the realized cups of the letters over the words of the wires
  are those of the chain datum;
* `wireEnc`: **the encodings over the words of the wires**; `wireEnc_rorth`, `wireEnc_twist_fix`, `wireEnc_cup_val`:
  they are orthonormal over the reference from the right, fixed by the twisted unitaries, and the realized cups are
  their literal cups, when this holds over the chain datum; `cupVal_of_diag`: a cup split by the encodings is the
  literal cup of a certificate (the copy matrix, `cupLit_apply`);
* `wireLeafCol`: **the column of an encoded literal state on the words of the chain datum**, read through `wireRead`;
  `wireLeafCol_sum`: the columns of the slot leaves of a row of such columns sum to the encoded literal state
  (`wireLeaves_slotLeaves_sum_read`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory
open scoped Matrix

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **A cup written through identities**: `(1 · ((1 · fᴴ) · (1 ⊗ 1)))ᴴ · 1 = f`, the form of a realized cup whose
letters are realized by identities. -/
theorem cupShape_false {U M N : BimCat F} (f : U ⟶ M ⊗ N) :
    (mat (𝟙 (M ⊗ N)) * ((mat (𝟙 U) * (mat f)ᴴ) * mat (𝟙 M ⊗ₘ 𝟙 N))ᴴ) * mat (𝟙 U) = mat f := by
  rw [MonoidalCategory.id_tensorHom_id]
  simp only [mat_id, Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_conjTranspose]

/-- **The adjoint of a cap written through identities**: `(1 · ((1 ⊗ 1) · fᴴ · 1)) · 1 = f^†`. -/
theorem cupShape_true {U M N : BimCat F} (f : M ⊗ N ⟶ U) :
    (mat (𝟙 (M ⊗ N)) * ((mat (𝟙 M ⊗ₘ 𝟙 N) * (mat f)ᴴ) * mat (𝟙 U))) * mat (𝟙 U) = mat (adj f) := by
  rw [MonoidalCategory.id_tensorHom_id]
  simp only [mat_id, Matrix.one_mul, Matrix.mul_one, mat_adj]

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Compile (FM)
open SymPlGH.Decision.Branch (CycCode)
open SymPlGH.Decision.Compile.Bal.OddCol (encVec litQ cupLit cupLit_apply)
open scoped TensorProduct Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x))) (kP kQ : Pk) (G : BimFunctor d F)

section Enc

variable {n : ℕ}

/-- **The encodings of the letters over the words of the wires**: those of the letters of the chain datum, the
realization of a one-letter word of the wires being the realization of its letter. -/
def wireEnc (enc : ∀ b, Fin n → (G.obj (D.letter b)).bim.ι → ℂ) :
    ∀ b, Fin n → ((aWordsRealization G (lobj X)).obj ((wireWordsChainData X kP kQ).letter b)).bim.ι → ℂ
  | false => enc false
  | true => enc true

/-- **The encodings over the words of the wires are orthonormal over the reference from the right** when those of the
chain datum are, read by the trace of the reference (`unitVec_rinner`). -/
theorem wireEnc_rorth (enc : ∀ b, Fin n → (G.obj (D.letter b)).bim.ι → ℂ)
    (h : ∀ b i j (x : K), star (enc b j) ⬝ᵥ ((G.obj (D.letter b)).bim.right (MulOpposite.op x) *ᵥ enc b i) =
      if i = j then F.τ x else 0)
    (b : Bool) (i j : Fin n) (x : K) :
    star (wireEnc X kP kQ G enc b j) ⬝ᵥ
        (((aWordsRealization G (lobj X)).obj ((wireWordsChainData X kP kQ).letter b)).bim.right (MulOpposite.op x) *ᵥ
          wireEnc X kP kQ G enc b i) =
      if i = j then star (unitVec F) ⬝ᵥ ((unitObj F).bim.right (MulOpposite.op x) *ᵥ unitVec F) else 0 := by
  rw [BimCat.unitVec_rinner]
  cases b
  · exact h false i j x
  · exact h true i j x

/-- **The twisted unitaries over the words of the wires fix the encodings** when they fix those of the chain datum. -/
theorem wireEnc_twist_fix (Tl : TwistLines D G) (enc : ∀ b, Fin n → (G.obj (D.letter b)).bim.ι → ℂ)
    (h : ∀ g b i, (Tl.twist g b).U *ᵥ enc b i = enc b i) (g : Tl.Gl) (b : Bool) (i : Fin n) :
    ((Tl.toWireWords X kP kQ).twist g b).U *ᵥ wireEnc X kP kQ G enc b i = wireEnc X kP kQ G enc b i := by
  cases b
  · exact h g false i
  · exact h g true i

/-- **The realized cups over the words of the wires are the literal cups of the encodings** when those of the chain
datum are. -/
theorem wireEnc_cup_val (enc : ∀ b, Fin n → (G.obj (D.letter b)).bim.ι → ℂ) (c : Bool → Fin n → Fin n → ℂ)
    (h : ∀ b, mat (TwistLines.realCup D G b) *ᵥ unitVec F =
      ∑ i, ∑ j, c b i j • balancedVec (enc b i) (enc (!b) j)) (b : Bool) :
    mat (TwistLines.realCup (wireWordsChainData X kP kQ) (aWordsRealization G (lobj X)) b) *ᵥ unitVec F =
      ∑ i, ∑ j, c b i j • balancedVec (wireEnc X kP kQ G enc b i) (wireEnc X kP kQ G enc (!b) j) := by
  cases b
  · exact h false
  · exact h true

/-- **A cup split by the encodings is the literal cup of the certificate** (`cupLit_apply`: the literal cups are the
copy matrices): `∑_i e_i ⋆ e_iᵛ = ∑_{ij} cupLit_{ij} e_i ⋆ e_jᵛ`. -/
theorem cupVal_of_diag (cc : CycCode) [NeZero cc.2.2.1] (enc : ∀ b, Fin (litQ cc) → (G.obj (D.letter b)).bim.ι → ℂ)
    (b : Bool) (h : mat (TwistLines.realCup D G b) *ᵥ unitVec F = ∑ i, balancedVec (enc b i) (enc (!b) i)) :
    mat (TwistLines.realCup D G b) *ᵥ unitVec F =
      ∑ i : Fin (litQ cc), ∑ j : Fin (litQ cc), cupLit cc b (i * litQ cc + j) 0 •
        balancedVec (enc b i) (enc (!b) j) := by
  rw [h]
  simp only [cupLit_apply, boole_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Enc

section Leaves

variable {n : ℕ}
  (enc : ∀ b, Fin n → ((aWordsRealization G (lobj X)).obj ((wireWordsChainData X kP kQ).letter b)).bim.ι → ℂ)

/-- **The column of an encoded literal state on the words of the chain datum**: the state on the words of the wires,
read through `wireRead`. -/
def wireLeafCol (w : List Bool) (σ : FM) : (G.obj (D.wordObj w)).bim.ι → ℂ :=
  mat (G.map (wireRead X kP kQ w)) *ᵥ
    encVec (aWordsRealization G (lobj X)) (wireWordsChainData X kP kQ) enc w σ

/-- **The columns of the slot leaves of a row of encoded literal states sum to the state** (Section 43: the columns
sum to `j(σ)`), over the words of the wires, when the elements `e g` sum to `1 ⊗ 1`. -/
theorem wireLeafCol_sum (Tl : TwistLines D G) [Fintype Tl.Gl] (e : Tl.Gl → K ⊗[ℂ] K)
    (he : ∀ g k, TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ k) (e g) =
      TensorProduct.map (LinearMap.mulLeft ℂ (Tl.aut g k)) LinearMap.id (e g))
    (hsum : ∑ g, e g = 1 ⊗ₜ 1) (ι : Type) [Fintype ι] [DecidableEq ι] (wd : ι → List Bool) (σ : ι → FM) (ρ : ι) :
    ∑ i : {i : Fin (Fintype.card (ι × Tl.Gl)) // TwistLines.slotLeafRow Tl ι i = ρ},
      mat (wireLeaves X kP kQ Tl (TwistLines.slotLeaves Tl e he ι wd
          (fun ρ' => wireLeafCol X kP kQ G enc (wd ρ') (σ ρ'))) i.1 ≫
        eqToHom (congrArg (fun r => (aWordsRealization G (lobj X)).obj ((wireWordsChainData X kP kQ).wordObj (wd r)))
          i.2)) *ᵥ unitVec F =
      encVec (aWordsRealization G (lobj X)) (wireWordsChainData X kP kQ) enc (wd ρ) (σ ρ) :=
  wireLeaves_slotLeaves_sum_read X kP kQ Tl e he ι wd hsum
    (fun ρ' => encVec (aWordsRealization G (lobj X)) (wireWordsChainData X kP kQ) enc (wd ρ') (σ ρ')) ρ

end Leaves

end SymPlGH.Evaluation.Odd.Detectors.Alpha

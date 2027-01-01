module

public import SymPlGH.Decision.Compile.Bal.ColEval
public import SymPlGH.Decision.Compile.Bal.ChartTensor

/-!
# The encodings of the words in one letter in the charts of the words

Theorem 43.9 and Lemma 43.3
(the balanced Kronecker encodings).

The encoding of a word of codes (`encV`) is built from the encodings of its letters by balanced Kronecker
products: the balancing projection of the word after the Kronecker product of the encodings of the first letter
and of the rest. For the right-nested words `L^n` in one letter, numbered by `lwA`, the balanced word of the
realized word is the word of the replicated code of the letter (`bimP_lwA_word`), and a family of matrices on
the coordinates of the balanced words whose member at `L^{n+2}` is the balancing projection after the Kronecker
product of the members at `L` and `L^{n+1}` gives, in the row-major numberings, the encodings of the replicated
codes (`encV_lwA`).

At a corner of the component of a detector ambient, the encoders of the words in a range `L` of the corner
(`towerWordEnc`: the chart of the realized word after the inner chart and an encoder of the base realization),
numbered row-major from a numbering of the coordinates of the letter (`towerWordNum`), are such a family when
the encoders of the base realization are monoidal and read the unit of the reference at the unit. Then the
encoding of the replicated code of the realized letter, from the encoder of `L`, is the flat matrix of the
encoder of `L^n` (`encV_towerWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Compile
open SymPlGH.Decision.Diagram
open scoped Kronecker

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) {z : C} (hz : 𝟙 z = 0) (ℓ : Bool ⊕ κ)

/-- **The balanced word of `L^n`** is the word of `n` copies of the code of the letter. -/
theorem bimP_lwA_word : ∀ n, (bimP G R D z (lwA ℓ n)).word =
    canonW (List.replicate n (lcode (bimE G R D z) ℓ + 1))
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    change Word.tensor (.letter (lcode (bimE G R D z) ℓ)) (bimP G R D z (lwA ℓ (n + 1))).word = _
    rw [bimP_lwA_word (n + 1)]
    rfl

/-- The letter list of the balanced word of `L^n`. -/
theorem wflatU_bimP_lwA (n : ℕ) (hn : n ≠ 0) :
    wflatU (bimP G R D z (lwA ℓ n)).word = List.replicate n (lcode (bimE G R D z) ℓ + 1) := by
  rw [bimP_lwA_word, wflatU_canonW _ (by simpa using hn)]

/-- The literal size of `n` copies of a letter with `q` literal coordinates. -/
abbrev repSz (q n : ℕ) (c : ℕ) : ℕ := ((List.replicate n c).map fun _ => q).prod

/-- A flat matrix of a reindexed matrix. -/
theorem matE_submatrix {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] {r c : ℕ} (eY : β ≃ Fin r) (eX : α ≃ Fin c) (e : α ≃ γ) (M : Matrix β γ ℂ) :
    matE eY eX (M.submatrix id e) = matE eY (e.symm.trans eX) M := by
  funext i j
  simp only [matE]
  split_ifs with h
  · simp
  · rfl

/-- A change of the size of the column numbering by an equality. -/
theorem matE_finCongr {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {r c c' : ℕ}
    (eY : β ≃ Fin r) (eX : α ≃ Fin c) (h : c = c') (M : Matrix β α ℂ) :
    matE eY (eX.trans (finCongr h)) M = matE eY eX M := by
  subst h
  rfl

/-- **The flat column of the unit of the reference** is its coordinates in the numbering of the empty word. -/
theorem matE_refOne (e : Unit ≃ Fin 1) :
    matE ((bimBal G R D hz).bnum .empty) e (SymPlGH.Evaluation.Odd.Fine.refOne F) = etaV F := by
  have hsz : szL (bimBal G R D hz).dimU (wflatU (Word.empty : Word ℕ)) = F.k := by
    simp only [szL, wflatU, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rfl
  funext i j
  simp only [matE, etaV]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨hsz ▸ h1.1, Nat.lt_one_iff.mp h1.2⟩ h2
  · exact absurd ⟨hsz.symm ▸ h2.1, h2.2 ▸ Nat.zero_lt_one⟩ h1
  · rfl

variable {γ : ℕ → Type} [∀ n, Fintype (γ n)] [∀ n, DecidableEq (γ n)] {q : ℕ}
  (cn : ∀ n, γ n ≃ Fin (repSz q n (lcode (bimE G R D z) ℓ + 1)))
  (Enc : ∀ n, Matrix (BalObj.balIx (bimA G R D z) (bimP G R D z (lwA ℓ n)).word) (γ n) ℂ)

/-- **The encodings of the replicated codes in the charts of the words** (Theorem 43.9): when the matrices `Enc`
satisfy the balanced Kronecker recursion and the member at the empty word reads `η̂`, the encoding `encV` of `n`
copies of the code of the letter, from the encoding of the letter read off `Enc 1`, is the flat matrix of
`Enc n`. -/
theorem encV_lwA (h0 : matE ((bimBal G R D hz).bnum (bimP G R D z (lwA ℓ 0)).word) (cn 0) (Enc 0) = etaV F)
    (e2 : ∀ n, γ (n + 2) ≃ γ 1 × γ (n + 1))
    (hcn : ∀ n x, (cn (n + 2) x : ℕ) =
      (cn (n + 1) (e2 n x).2 : ℕ) + repSz q (n + 1) (lcode (bimE G R D z) ℓ + 1) * (cn 1 (e2 n x).1 : ℕ))
    (h2 : ∀ n, Enc (n + 2) =
      (BalObj.bP (bimA G R D z) (bimP G R D z (lwA ℓ (n + 2))).word ⬝ (Enc 1 ⊗ₖ Enc (n + 1))).submatrix id (e2 n)) :
    ∀ n, encV G R D hz (fun _ => matE ((bimBal G R D hz).bnum (bimP G R D z (lwA ℓ 1)).word) (cn 1) (Enc 1))
        (fun _ => q) (List.replicate n (lcode (bimE G R D z) ℓ + 1)) =
      matE ((bimBal G R D hz).bnum (bimP G R D z (lwA ℓ n)).word) (cn n) (Enc n)
  | 0 => h0.symm
  | 1 => rfl
  | n + 2 => by
    have ih := encV_lwA h0 e2 hcn h2 (n + 1)
    have hX : (bimBal G R D hz).flatCat.ol (boW G R D hz [lcode (bimE G R D z) ℓ + 1]) =
        (bimBal G R D hz).flatCat.ol (bimP G R D z (lwA ℓ 1) : BalObj (bimBal G R D hz).A) := rfl
    have hX' : (bimBal G R D hz).flatCat.ol (boW G R D hz (List.replicate (n + 1) (lcode (bimE G R D z) ℓ + 1))) =
        (bimBal G R D hz).flatCat.ol (bimP G R D z (lwA ℓ (n + 1)) : BalObj (bimBal G R D hz).A) := by
      change wflatU (canonW _) = wflatU _
      rw [wflatU_canonW _ (by simp), wflatU_bimP_lwA G R D ℓ (n + 1) (by omega)]
    have hK : fkron (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA ℓ 1)).word)) q
        (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA ℓ (n + 1))).word))
        (repSz q (n + 1) (lcode (bimE G R D z) ℓ + 1))
        (matE ((bimBal G R D hz).bnum (bimP G R D z (lwA ℓ 1)).word) (cn 1) (Enc 1))
        (matE ((bimBal G R D hz).bnum (bimP G R D z (lwA ℓ (n + 1))).word) (cn (n + 1)) (Enc (n + 1))) =
        matE ((bimBal G R D hz).bnum (bimP G R D z (lwA ℓ (n + 2))).word) ((e2 n).symm.trans (cn (n + 2)))
          (Enc 1 ⊗ₖ Enc (n + 1)) := by
      rw [← matE_finCongr ((bimBal G R D hz).bnum (bimP G R D z (lwA ℓ 1)).word) (cn 1) (mul_one q) (Enc 1)]
      refine (matE_kron _ _ _ _ _ _ (fun _ _ => rfl) (fun x x' => ?_) (szL_append _ _) rfl _ _).symm
      have h := hcn n ((e2 n).symm (x, x'))
      rw [Equiv.apply_symm_apply] at h
      exact h
    calc encV G R D hz (fun _ => matE ((bimBal G R D hz).bnum (bimP G R D z (lwA ℓ 1)).word) (cn 1) (Enc 1))
          (fun _ => q) (List.replicate (n + 2) (lcode (bimE G R D z) ℓ + 1))
        = tensorEnc (bimBal G R D hz).flatCat (boW G R D hz [lcode (bimE G R D z) ℓ + 1])
            (boW G R D hz (List.replicate (n + 1) (lcode (bimE G R D z) ℓ + 1))) q
            (repSz q (n + 1) (lcode (bimE G R D z) ℓ + 1))
            (matE ((bimBal G R D hz).bnum (bimP G R D z (lwA ℓ 1)).word) (cn 1) (Enc 1))
            (encV G R D hz (fun _ => matE ((bimBal G R D hz).bnum (bimP G R D z (lwA ℓ 1)).word) (cn 1) (Enc 1))
              (fun _ => q) (List.replicate (n + 1) (lcode (bimE G R D z) ℓ + 1))) := rfl
      _ = tensorEnc (bimBal G R D hz).flatCat (bimP G R D z (lwA ℓ 1) : BalObj (bimBal G R D hz).A)
            (bimP G R D z (lwA ℓ (n + 1)) : BalObj (bimBal G R D hz).A) q
            (repSz q (n + 1) (lcode (bimE G R D z) ℓ + 1))
            (matE ((bimBal G R D hz).bnum (bimP G R D z (lwA ℓ 1)).word) (cn 1) (Enc 1))
            (matE ((bimBal G R D hz).bnum (bimP G R D z (lwA ℓ (n + 1))).word) (cn (n + 1)) (Enc (n + 1))) := by
          rw [ih]; exact tensorEnc_congr _ hX hX' _ _ _ _
      _ = fmul (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA ℓ (n + 2))).word))
            (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA ℓ (n + 2))).word))
            (repSz q (n + 2) (lcode (bimE G R D z) ℓ + 1))
            (matE ((bimBal G R D hz).bnum (bimP G R D z (lwA ℓ (n + 2))).word)
              ((bimBal G R D hz).bnum (bimP G R D z (lwA ℓ (n + 2))).word)
              (BalObj.bP (bimA G R D z) (bimP G R D z (lwA ℓ (n + 2))).word))
            (matE ((bimBal G R D hz).bnum (bimP G R D z (lwA ℓ (n + 2))).word) ((e2 n).symm.trans (cn (n + 2)))
              (Enc 1 ⊗ₖ Enc (n + 1))) := by
          exact congrArg₂ (fmul _ _ _) ((bimBal G R D hz).matE_bP _).symm hK
      _ = matE ((bimBal G R D hz).bnum (bimP G R D z (lwA ℓ (n + 2))).word) ((e2 n).symm.trans (cn (n + 2)))
            (BalObj.bP (bimA G R D z) (bimP G R D z (lwA ℓ (n + 2))).word ⬝ (Enc 1 ⊗ₖ Enc (n + 1))) :=
          (matE_mul _ _ _ _ _).symm
      _ = _ := by rw [h2 n]; exact (matE_submatrix _ _ _ _).symm

section Tower

open SymPlGH.Evaluation.Odd.Detectors SymPlGH.MatrixEnvelope SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Odd.Fine Idempotents

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)} {F : RefFrobenius A}
  (G : BimFunctor d F) {Z : DetectorPassage (Envelope.monoidalDagger d)}
  {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger Z)} {gens : Set (NaturalCat Xs)}
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData A V} {hp : V * Vᴴ ∈ A} (Fo : RefFrobenius (cornerAlg hV))
  (hl : CornerLink (towerR G Z Xs gens) o hp)
  (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι)
  {κ : Type} [Fintype κ] {Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))}
  (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) {iA : κ} (w : L ⟶ Rm iA)
  {β : C → Type} [∀ X, Fintype (β X)] [∀ X, DecidableEq (β X)] (eβ : ∀ X Y : C, β (X ⊗ Y) ≃ β X × β Y)
  (e0 : Unit ≃ β (𝟙_ C)) {q : ℕ} (c : ℕ)
  (e1 : β (towerWordSum Xs gens o L idxL (.inr iA) 1) ≃ Fin q)

/-- The encoder of the empty word after the chart of the empty word. -/
theorem unit_enc_step {a b c u : Type*} [Fintype a] [Fintype b] [DecidableEq a]
    {Ch : Matrix a b ℂ} {I0 : Matrix b c ℂ} {f : u ≃ c} {Ge : Matrix b a ℂ} {r : Matrix a u ℂ} {Gi : Matrix a b ℂ}
    (hI : I0.submatrix id f = Ge ⬝ r) (hb : Ch = Gi) (hGG : Gi ⬝ Ge = 1) : (Ch ⬝ I0).submatrix id f = r := by
  rw [mul_submatrix_right, hI, hb, ← Matrix.mul_assoc, hGG, Matrix.one_mul]

/-- A reindexing undone. -/
theorem eq_submatrix_of {a b c : Type*} {M : Matrix a b ℂ} {N : Matrix a c ℂ} {f : b ≃ c}
    (h : M.submatrix id f.symm = N) : M = N.submatrix id f := by
  rw [← h]
  ext i j
  simp

/-- **The row-major numbering of the coordinates of the encoders of the words in `L`**, from a numbering of the
coordinates of the letter. -/
def towerWordNum : ∀ n, β (towerWordSum Xs gens o L idxL (.inr iA) n) ≃ Fin (repSz q n c)
  | 0 => e0.symm.trans finOneEquiv.symm
  | 1 => e1.trans (finCongr (mul_one q).symm)
  | n + 2 => (eβ ((towerSum Xs gens o L).X idxL) (towerWordSum Xs gens o L idxL (.inr iA) (n + 1))).trans
      ((e1.prodCongr (towerWordNum (n + 1))).trans finProdFinEquiv)

/-- **The encoder of `L^n` in the chart of the realized word.** -/
abbrev towerWordEnc (enc : ∀ X : C, Matrix (G.obj X).bim.ι (β X) ℂ)
    (z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (n : ℕ) :
    Matrix (BalObj.balIx (bimA (cornerFunctor Fo hl).ranges Rm D z)
        (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) n)).word)
      (β (towerWordSum Xs gens o L idxL (.inr iA) n)) ℂ :=
  bimChart (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) n) ⬝
    (towerWordInner G Fo hl L idxL D w n ⬝ enc (towerWordSum Xs gens o L idxL (.inr iA) n))

/-- **The encodings of the words in `L` are the encoders of the frame in the charts of the words** (Theorem 43.9:
free images are `J_W = η' ⊗ 1_W` in merged coordinates): for encoders of the base realization that read the
unit of the reference at the unit and are monoidal, the encoding `encV` of `n` copies of the code of the realized
letter, from the encoder of `L`, is the flat matrix of the encoder of `L^n` in the chart of the realized word. -/
theorem encV_towerWord (enc : ∀ X : C, Matrix (G.obj X).bim.ι (β X) ℂ)
    (henc : ∀ X Y : C, mat (G.μ X Y).hom ⬝ (bc (G.obj X) (G.obj Y)).Eᴴ ⬝ (enc X ⊗ₖ enc Y) =
      (enc (X ⊗ Y)).submatrix id (eβ X Y).symm)
    (henc0 : mat G.ε.hom ⬝ refOne F = (enc (𝟙_ C)).submatrix id e0)
    {z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (hz : 𝟙 z = 0) (n : ℕ) :
    encV (cornerFunctor Fo hl).ranges Rm D hz
        (fun _ => matE ((bimBal (cornerFunctor Fo hl).ranges Rm D hz).bnum
            (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) 1)).word)
          (towerWordNum L idxL eβ e0 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1) e1 1)
          (towerWordEnc G Fo hl L idxL D w enc z 1))
        (fun _ => q) (List.replicate n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)) =
      matE ((bimBal (cornerFunctor Fo hl).ranges Rm D hz).bnum
          (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) n)).word)
        (towerWordNum L idxL eβ e0 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1) e1 n)
        (towerWordEnc G Fo hl L idxL D w enc z n) := by
  refine encV_lwA (cornerFunctor Fo hl).ranges Rm D hz (.inr iA)
    (towerWordNum L idxL eβ e0 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1) e1)
    (towerWordEnc G Fo hl L idxL D w enc z) ?_
    (fun n => eβ ((towerSum Xs gens o L).X idxL) (towerWordSum Xs gens o L idxL (.inr iA) (n + 1)))
    (fun n x => ?_) (fun n => ?_) n
  · have hb : bimChart (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) 0) =
        mat ((cornerFunctor Fo hl).ranges.ε.inv) := bimChart_empty (cornerFunctor Fo hl).ranges Rm D z
    have hGG : mat ((cornerFunctor Fo hl).ranges.ε.inv) ⬝ mat ((cornerFunctor Fo hl).ranges.ε.hom) = 1 := by
      rw [← mat_comp, Iso.hom_inv_id, mat_id]
    have h1 := unit_enc_step (towerWordEnc_zero G Fo hl L idxL D w enc e0 henc0) hb hGG
    exact ((matE_submatrix _ finOneEquiv.symm e0 _).symm.trans (congrArg (matE _ finOneEquiv.symm) h1)).trans
      (matE_refOne (cornerFunctor Fo hl).ranges Rm D hz finOneEquiv.symm)
  · rfl
  · exact eq_submatrix_of (towerWordChartEnc_succ_succ G Fo hl L idxL D w enc eβ henc z n)

end Tower

end SymPlGH.Decision.Compile.Bal

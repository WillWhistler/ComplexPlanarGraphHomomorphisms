module

public import SymPlGH.Decision.Compile.Bal.TowerGram
public import SymPlGH.Decision.Mixed.Pairs

/-!
# The decoding of a reading at the tested word through the encoders of the words in one letter

Section 43 (at each tested output word a left inverse `M_Y J_Y = 1` is given. Encode the
designated input columns explicitly as `J_X u`. `M_Y` is applied to the resulting columns before any literal
functional is tested), with `A` encoded identically and `X` isometrically in `A A`, and the tested
`AA` a carrier word, decoded before the replica differences are applied (Section 43).

The flat codes of the word `L^n` are `n` copies of the code of the letter (`gcodes_lwA`), so the size of its balanced
word is the flat size of those codes (`szL_bimP_lwA`), and the encoder of `L^n` is the chart of the word after the
encoder of the base realization (`towerWordEnc_eq_chart`). For a reading `M` of a map from the word of `n` copies of
the code of `L` to the tested word `L L`, the decoding `towerWordDec` after `M` after the encoding `encV` of a column
`v` of `L^n` is the flat matrix of the adjoint encoder of `L L`, divided by the scalar of the decoder, after the chart
reading of a map of the realized words after the encoder of `L^n` and `v` (`towerWord_decode`): the flat products
are the matrix products in the charts of the words (`fmul_read_chart`).

For a numbering of the coordinates of the letter by the flat numbers of tuples of `d` digits, the number of a
coordinate of `L L` is the flat number of its two tuples, the first most significant (`towerWordNum_two_val`), so
the flat matrix of a column of `L L` read at the number of two tuples is its entry at their coordinates
(`matE_towerWordNum_two`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Compile
open SymPlGH.Decision.Compile.Bal.OrdPal SymPlGH.Decision.Diagram
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.MatrixEnvelope SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Odd.Fine Idempotents
open scoped Kronecker

local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

/-- A nonempty list of codes is its own list of codes. -/
theorem olc_replicate_succ (x n : ℕ) : olc (List.replicate (n + 1) x) = List.replicate (n + 1) x := by
  simp [olc]

/-- **The flat codes of the word `L^n`** are `n` copies of the code of the letter, `[0]` for the empty word. -/
theorem gcodes_lwA {κ : Type} {m : ℕ} (e : κ ≃ Fin m) (ℓ : Bool ⊕ κ) :
    ∀ n, gcodes e (lwA ℓ n) = olc (List.replicate n (lcode e ℓ + 1))
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    change (lcode e ℓ + 1) :: gcodes e (lwA ℓ (n + 1)) = _
    rw [gcodes_lwA e ℓ (n + 1), olc_replicate_succ, olc_replicate_succ]
    rfl

/-- The literal size of `n` copies of a letter with `q` literal coordinates. -/
theorem repSz_pow (q n c : ℕ) : repSz q n c = q ^ n := by
  simp [repSz]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) {z : C} (hz : 𝟙 z = 0)

/-- **The size of the balanced word of `L^n`** is the flat size of its codes. -/
theorem szL_bimP_lwA (ℓ : Bool ⊕ κ) (n : ℕ) :
    szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA ℓ n)).word) =
      fsz G R D hz (olc (List.replicate n (lcode (bimE G R D z) ℓ + 1))) :=
  (sz_bim G R D hz (lwA ℓ n)).trans (congrArg (bimSz G R D hz) (gcodes_lwA (bimE G R D z) ℓ n))

section Tower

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
  (e0 : Unit ≃ β (𝟙_ C)) {q : ℕ}
  (e1 : β (towerWordSum Xs gens o L idxL (.inr iA) 1) ≃ Fin q)

/-- Four matrices regrouped. -/
theorem chart_enc_assoc {a b c e f : Type*} [Fintype b] [Fintype c] [Fintype e] (B : Matrix a b ℂ)
    (M : Matrix b c ℂ) (T : Matrix c e ℂ) (E : Matrix e f ℂ) : B ⬝ (M ⬝ T ⬝ E) = B ⬝ M ⬝ T ⬝ E := by
  simp only [Matrix.mul_assoc]

/-- The encoder of `L^n` is the chart of the word after the encoder of the base realization. -/
theorem towerWordEnc_eq_chart (enc : ∀ X : C, Matrix (G.obj X).bim.ι (β X) ℂ)
    (z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (n : ℕ) :
    towerWordEnc G Fo hl L idxL D w enc z n =
      towerWordChart G Fo hl L idxL w z n ⬝ enc (towerWordSum Xs gens o L idxL (.inr iA) n) := by
  exact chart_enc_assoc _ _ _ _

/-- An encoder applied to a column, in flat matrices. -/
theorem enc_col_step {γ β' : Type*} [Fintype γ] [Fintype β'] [DecidableEq γ] [DecidableEq β'] {s m m' : ℕ}
    (eB : γ ≃ Fin s) (e : β' ≃ Fin m) (h : m = m') (E : Matrix γ β' ℂ) (v : Matrix β' Unit ℂ) {s' : ℕ}
    (hs : s = s') :
    fmul s' m' 1 (matE eB e E) (matE (e.trans (finCongr h)) finOneEquiv.symm v) =
      matE eB finOneEquiv.symm (E ⬝ v) := by
  subst h hs
  rw [matE_mul eB (e.trans (finCongr rfl)) finOneEquiv.symm, matE_finCongr]

/-- **The decoded value of a reading of a map from the word `L^n` to the tested word `L L`** (Section 43):
the decoding after the reading after the encoding of a column is the flat matrix of the adjoint encoder of `L L`
after the chart reading of a map of the realized words after the encoder of `L^n` and the column. -/
theorem towerWord_decode (enc : ∀ X : C, Matrix (G.obj X).bim.ι (β X) ℂ)
    (henc : ∀ X Y : C, mat (G.μ X Y).hom ⬝ (bc (G.obj X) (G.obj Y)).Eᴴ ⬝ (enc X ⊗ₖ enc Y) =
      (enc (X ⊗ Y)).submatrix id (eβ X Y).symm)
    (henc0 : mat G.ε.hom ⬝ refOne F = (enc (𝟙_ C)).submatrix id e0)
    {z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (hz : 𝟙 z = 0) (σ : ℂ) (n : ℕ)
    (v : Matrix (β (towerWordSum Xs gens o L idxL (.inr iA) n)) Unit ℂ) {M : FM}
    (hM : CornerRd (cornerFunctor Fo hl).ranges Rm D hz
      (olc (List.replicate n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)))
      [lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1,
        lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1] M) :
    ∃ f : real (gl Rm D) (lwA (.inr iA) n) ⟶ real (gl Rm D) (lwA (.inr iA) 2),
      fmul (q * q) (fsz (cornerFunctor Fo hl).ranges Rm D hz
          [lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1,
            lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1]) 1
        (towerWordDec G Fo hl L idxL D w eβ e0 e1 enc hz σ)
        (fmul (fsz (cornerFunctor Fo hl).ranges Rm D hz
            [lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1,
              lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1])
          (fsz (cornerFunctor Fo hl).ranges Rm D hz
            (olc (List.replicate n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)))) 1 M
          (fmul (fsz (cornerFunctor Fo hl).ranges Rm D hz
              (olc (List.replicate n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)))) (q ^ n) 1
            (encV (cornerFunctor Fo hl).ranges Rm D hz (fun _ => towerWordJ G Fo hl L idxL D w eβ e0 e1 enc hz)
              (fun _ => q) (List.replicate n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)))
            (matE ((towerWordNum L idxL eβ e0 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)
                e1 n).trans (finCongr (repSz_pow q n _))) finOneEquiv.symm v))) =
        matE ((towerWordNum L idxL eβ e0 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)
            e1 2).trans (finCongr (repSz_two q _))) finOneEquiv.symm
          (σ⁻¹ • (towerWordEnc G Fo hl L idxL D w enc z 2)ᴴ ⬝
            (bimChart (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) 2) ⬝ mat ((cornerFunctor Fo hl).ranges.map f) ⬝
              (bimChart (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) n))ᴴ) ⬝
            (towerWordEnc G Fo hl L idxL D w enc z n ⬝ v)) := by
  have hM' : CornerRd (cornerFunctor Fo hl).ranges Rm D hz
      (gcodes (bimE (cornerFunctor Fo hl).ranges Rm D z) (lwA (.inr iA) n))
      (gcodes (bimE (cornerFunctor Fo hl).ranges Rm D z) (lwA (.inr iA) 2)) M := by
    have key : ∀ A' B' : List ℕ,
        A' = olc (List.replicate n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)) →
        B' = [lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1,
          lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1] →
        CornerRd (cornerFunctor Fo hl).ranges Rm D hz A' B' M := by
      rintro _ _ rfl rfl
      exact hM
    exact key _ _ (gcodes_lwA _ _ n) ((gcodes_lwA _ _ 2).trans (olc_replicate_succ _ 1))
  have h1 := fmul_read_chart (cornerFunctor Fo hl).ranges Rm D z hz hM'
    ((towerWordNum L idxL eβ e0 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1) e1 2).trans
      (finCongr (repSz_two q _))) finOneEquiv.symm (σ⁻¹ • (towerWordEnc G Fo hl L idxL D w enc z 2)ᴴ)
    (towerWordEnc G Fo hl L idxL D w enc z n ⬝ v)
  obtain ⟨f, hf⟩ := h1
  refine ⟨f, Eq.trans ?_ hf⟩
  have hE := encV_towerWord G Fo hl L idxL D w eβ e0 e1 enc henc henc0 hz n
  have hX := szL_bimP_lwA (cornerFunctor Fo hl).ranges Rm D hz (.inr iA) n
  have hY : szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
      (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) 2)).word) =
      fsz (cornerFunctor Fo hl).ranges Rm D hz
        [lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1,
          lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1] :=
    (szL_bimP_lwA (cornerFunctor Fo hl).ranges Rm D hz (.inr iA) 2).trans
      (congrArg (fsz (cornerFunctor Fo hl).ranges Rm D hz) (olc_replicate_succ _ 1))
  have hin := enc_col_step ((bimBal (cornerFunctor Fo hl).ranges Rm D hz).bnum
      (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) n)).word)
    (towerWordNum L idxL eβ e0 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1) e1 n)
    (repSz_pow q n _) (towerWordEnc G Fo hl L idxL D w enc z n) v hX
  have hin' := (congrArg (fun B => fmul (fsz (cornerFunctor Fo hl).ranges Rm D hz
      (olc (List.replicate n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)))) (q ^ n) 1 B
      (matE ((towerWordNum L idxL eβ e0 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)
        e1 n).trans (finCongr (repSz_pow q n _))) finOneEquiv.symm v)) hE).trans hin
  exact fmul_congr' rfl hY.symm rfl rfl (fmul_congr' hY.symm hX.symm rfl rfl hin')

/-- A decoded column through a decoding identity. -/
theorem dec_read_step {a b c e f g u : Type*} [Fintype a] [Fintype b] [Fintype c] [Fintype e] [Fintype f]
    [Fintype g] {s t : ℂ} (ht : t ≠ 0) {W₂ : Matrix a b ℂ} {F₂ : Matrix b c ℂ} {R : Matrix a e ℂ}
    {Wₙ : Matrix e f ℂ} {Fₙ : Matrix f g ℂ} (v : Matrix g u ℂ) {E₂ : Matrix a c ℂ} (hE₂ : E₂ = W₂ ⬝ F₂)
    {Eₙ : Matrix e g ℂ} (hEₙ : Eₙ = Wₙ ⬝ Fₙ) {D₂ : Matrix c b ℂ} (hD : D₂ = F₂ᴴ) {Cl : Matrix c g ℂ}
    (h : t • ((D₂ ⬝ W₂ᴴ) ⬝ R ⬝ (Wₙ ⬝ Fₙ)) = Cl) :
    s • E₂ᴴ ⬝ R ⬝ (Eₙ ⬝ v) = (s * t⁻¹) • (Cl ⬝ v) := by
  subst hE₂ hEₙ hD h
  rw [conjTranspose_mul]
  simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  rw [mul_assoc, inv_mul_cancel₀ ht, mul_one]

/-- **The decoded value lies in a space containing the closed columns** (Section 43, the read-back):
if the adjoint `Dec` of the encoder of `L L`, in the chart of `L L`, after the reading of every map `f` of the
realized words, after the encoder of `L^n` in its chart, is `t⁻¹` times a matrix `Cl f` (`t ≠ 0`), and every
`Cl f · v` lies in a space `S`, then the decoding after a reading of a map from `L^n` to `L L` after the encoding of
the column `v` is the flat matrix of a member of `S` (namely `σ⁻¹ t⁻¹ · Cl f · v` for a map `f`). -/
theorem towerWord_decode_mem (enc : ∀ X : C, Matrix (G.obj X).bim.ι (β X) ℂ)
    (henc : ∀ X Y : C, mat (G.μ X Y).hom ⬝ (bc (G.obj X) (G.obj Y)).Eᴴ ⬝ (enc X ⊗ₖ enc Y) =
      (enc (X ⊗ Y)).submatrix id (eβ X Y).symm)
    (henc0 : mat G.ε.hom ⬝ refOne F = (enc (𝟙_ C)).submatrix id e0)
    {z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (hz : 𝟙 z = 0) (σ : ℂ) (n : ℕ)
    (v : Matrix (β (towerWordSum Xs gens o L idxL (.inr iA) n)) Unit ℂ) {M : FM}
    (hM : CornerRd (cornerFunctor Fo hl).ranges Rm D hz
      (olc (List.replicate n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)))
      [lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1,
        lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1] M)
    {t : ℂ} (ht : t ≠ 0)
    {Dec : Matrix (β (towerWordSum Xs gens o L idxL (.inr iA) 2))
      (G.obj (towerWordSum Xs gens o L idxL (.inr iA) 2)).bim.ι ℂ}
    (hDec : Dec = (enc (towerWordSum Xs gens o L idxL (.inr iA) 2))ᴴ)
    (Cl : (real (gl Rm D) (lwA (.inr iA) n) ⟶ real (gl Rm D) (lwA (.inr iA) 2)) →
      Matrix (β (towerWordSum Xs gens o L idxL (.inr iA) 2)) (β (towerWordSum Xs gens o L idxL (.inr iA) n)) ℂ)
    (hCl : ∀ f, t • ((Dec ⬝ (towerWordChart G Fo hl L idxL w z 2)ᴴ) ⬝ towerWordRead G Fo hl z f ⬝
      (towerWordChart G Fo hl L idxL w z n ⬝ enc (towerWordSum Xs gens o L idxL (.inr iA) n))) = Cl f)
    (S : Submodule ℂ (Matrix (β (towerWordSum Xs gens o L idxL (.inr iA) 2)) Unit ℂ)) (hS : ∀ f, Cl f ⬝ v ∈ S) :
    ∃ ψ ∈ S,
      fmul (q * q) (fsz (cornerFunctor Fo hl).ranges Rm D hz
          [lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1,
            lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1]) 1
        (towerWordDec G Fo hl L idxL D w eβ e0 e1 enc hz σ)
        (fmul (fsz (cornerFunctor Fo hl).ranges Rm D hz
            [lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1,
              lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1])
          (fsz (cornerFunctor Fo hl).ranges Rm D hz
            (olc (List.replicate n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)))) 1 M
          (fmul (fsz (cornerFunctor Fo hl).ranges Rm D hz
              (olc (List.replicate n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)))) (q ^ n) 1
            (encV (cornerFunctor Fo hl).ranges Rm D hz (fun _ => towerWordJ G Fo hl L idxL D w eβ e0 e1 enc hz)
              (fun _ => q) (List.replicate n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)))
            (matE ((towerWordNum L idxL eβ e0 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)
                e1 n).trans (finCongr (repSz_pow q n _))) finOneEquiv.symm v))) =
        matE ((towerWordNum L idxL eβ e0 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)
            e1 2).trans (finCongr (repSz_two q _))) finOneEquiv.symm ψ := by
  have h1 := towerWord_decode G Fo hl L idxL D w eβ e0 e1 enc henc henc0 hz σ n v hM
  obtain ⟨f, hf⟩ := h1
  have hk := dec_read_step (s := σ⁻¹) ht v (towerWordEnc_eq_chart G Fo hl L idxL D w enc z 2)
    (towerWordEnc_eq_chart G Fo hl L idxL D w enc z n) hDec (hCl f)
  exact ⟨_, S.smul_mem _ (hS f), hf.trans (congrArg (matE _ finOneEquiv.symm) hk)⟩

/-- The flat number of two digit tuples from the flat numbers of the tuples. -/
theorem tupleIdx_pair {Y : Type*} {d k : ℕ} (J : Y → (Fin d → Fin k)) (e1 : Y → ℕ)
    (hJ : ∀ x, e1 x = tupleIdx k (List.ofFn fun t => (J x t : ℕ))) (a b : Y) :
    e1 b + k ^ d * 1 * e1 a = tupleIdx k ((List.ofFn fun t => (J a t : ℕ)) ++ List.ofFn fun t => (J b t : ℕ)) := by
  rw [tupleIdx_append_eq, List.length_ofFn, ← hJ, ← hJ]
  ring

/-- **The number of a coordinate of `L L`**, for a numbering of the coordinates of the letter by the flat numbers of
tuples of `d` digits: the flat number of the two tuples, the first most significant. -/
theorem towerWordNum_two_val {d k : ℕ} (J : β (towerWordSum Xs gens o L idxL (.inr iA) 1) ≃ (Fin d → Fin k))
    (hJ : ∀ x, (e1 x : ℕ) = tupleIdx k (List.ofFn fun t => (J x t : ℕ))) (c : ℕ)
    (x : β (towerWordSum Xs gens o L idxL (.inr iA) 2)) :
    (towerWordNum L idxL eβ e0 c e1 2 x : ℕ) =
      tupleIdx k ((List.ofFn fun t => (J (eβ ((towerSum Xs gens o L).X idxL)
          (towerWordSum Xs gens o L idxL (.inr iA) 1) x).1 t : ℕ)) ++
        List.ofFn fun t => (J (eβ ((towerSum Xs gens o L).X idxL)
          (towerWordSum Xs gens o L idxL (.inr iA) 1) x).2 t : ℕ)) := by
  have hq : q = k ^ d := by
    have h := Fintype.card_congr (e1.symm.trans J)
    simpa using h
  subst hq
  exact (finProdFinEquiv_apply_val _).trans (tupleIdx_pair J (fun y => (e1 y : ℕ)) hJ _ _)

/-- **The flat matrix of a column of `L L` read at the number of two digit tuples** is its entry at the coordinates
of the two tuples. -/
theorem matE_towerWordNum_two {d k : ℕ} (J : β (towerWordSum Xs gens o L idxL (.inr iA) 1) ≃ (Fin d → Fin k))
    (hJ : ∀ x, (e1 x : ℕ) = tupleIdx k (List.ofFn fun t => (J x t : ℕ))) (c : ℕ)
    (ψ : Matrix (β (towerWordSum Xs gens o L idxL (.inr iA) 2)) Unit ℂ) (W : Fin d → Fin k × Fin k) :
    matE ((towerWordNum L idxL eβ e0 c e1 2).trans (finCongr (repSz_two q c))) finOneEquiv.symm ψ
        (tupleIdx k ((List.ofFn fun t => ((W t).1 : ℕ)) ++ List.ofFn fun t => ((W t).2 : ℕ))) 0 =
      ψ ((eβ ((towerSum Xs gens o L).X idxL) (towerWordSum Xs gens o L idxL (.inr iA) 1)).symm
        (J.symm fun t => (W t).1, J.symm fun t => (W t).2)) () := by
  have h1 := towerWordNum_two_val L idxL eβ e0 e1 J hJ c
    ((eβ ((towerSum Xs gens o L).X idxL) (towerWordSum Xs gens o L idxL (.inr iA) 1)).symm
      (J.symm fun t => (W t).1, J.symm fun t => (W t).2))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
  have h2 : (((towerWordNum L idxL eβ e0 c e1 2).trans (finCongr (repSz_two q c)))
      ((eβ ((towerSum Xs gens o L).X idxL) (towerWordSum Xs gens o L idxL (.inr iA) 1)).symm
        (J.symm fun t => (W t).1, J.symm fun t => (W t).2)) : ℕ) =
      tupleIdx k ((List.ofFn fun t => ((W t).1 : ℕ)) ++ List.ofFn fun t => ((W t).2 : ℕ)) := h1
  rw [← h2]
  exact matE_e _ finOneEquiv.symm ψ _ ()

end Tower

end SymPlGH.Decision.Compile.Bal

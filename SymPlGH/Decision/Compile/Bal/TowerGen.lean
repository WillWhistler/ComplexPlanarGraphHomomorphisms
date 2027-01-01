module

public import SymPlGH.Decision.Compile.Bal.TowerGram

@[expose] public section

attribute [local simp] Function.swap

/-!
# The generators of the words in one range of a corner

Section 43 (for free images, `J_W = η' ⊗ 1_W` in merged coordinates).

On the right-nested words `L^n` in a range `L` of a corner of the component of a detector ambient, with a unitary
identification `w` of `L` with a realized letter `R_A`, a map `ℓ` of ranges of the corner from `L^n` to `L^m` is
carried to the words in `R_A` by the identifications `w^{⊗n}` and `w^{⊗m}` (`towerGen`). The map of the base category
under the generator is the entry of `ℓ` at the summands under the words (`towerWordHom_towerGen`), and the realized
generator is the realized `ℓ` conjugated by the realized identifications (`mat_towerGen`, `towerWordRead_towerGen_eq`).

When `L` lies over one summand, the charts of the ranges of the corner over the words in `L` have orthonormal rows
(`towerChart_coiso`, from `envChartT_coiso` and `tcChartT_coiso`), so the reading of a generator carries the chart of
`L^n` to the chart of `L^m` times the realized entry of `ℓ`, and its adjoint carries the chart of `L^m` to the chart of
`L^n` (`towerWordRead_towerGen`, `towerWordRead_towerGen_adj`). For encoders of the base realization, a generator
whose realized entry intertwines the encoders of the summands by a matrix `M` in the chart of the target intertwines
the encoders of the words (`towerWordEnc_towerGen`, `towerWordEnc_towerGen_adj`). For monoidal encoders reading the
unit of the reference at the unit, the flat reading of the generator then intertwines the encodings `encV` of the
replicated code of the letter by the flat matrix of `M` (`bimRead_encV_towerGen`, `bimRead_encV_towerGen_adj`; Rows
(I)).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory Matrix Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.MatrixEnvelope
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Compile SymPlGH.Decision.Diagram
open scoped Kronecker

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

section Charts

/-- **A map conjugated by isometries, read through isometric charts**: the chart of the target times the map read in
the charts of the conjugated map. -/
theorem chart_intertwine {a a' b b' c c' e e' : Type*} [Fintype a'] [Fintype b] [Fintype b'] [Fintype c]
    [Fintype c'] [Fintype e] [DecidableEq b'] [DecidableEq c] [DecidableEq c'] {R : Matrix a a' ℂ}
    (Bm : Matrix a b ℂ) (Bn : Matrix a' b' ℂ) (Pm : Matrix b c ℂ) (Pn : Matrix b' c' ℂ) (Tm : Matrix c e ℂ)
    (Tn : Matrix c' e' ℂ) (M : Matrix c c' ℂ) {Y : Matrix e e' ℂ} (hR : R = Bm ⬝ (Pm ⬝ M ⬝ Pnᴴ) ⬝ Bnᴴ)
    (hB : Bnᴴ ⬝ Bn = 1) (hP : Pnᴴ ⬝ Pn = 1) (hT : Tm ⬝ Tmᴴ = 1) (hY : Tmᴴ ⬝ M ⬝ Tn = Y) :
    R ⬝ (Bn ⬝ Pn ⬝ Tn) = (Bm ⬝ Pm ⬝ Tm) ⬝ Y := by
  subst hR hY
  calc (Bm ⬝ (Pm ⬝ M ⬝ Pnᴴ) ⬝ Bnᴴ) ⬝ (Bn ⬝ Pn ⬝ Tn)
      = Bm ⬝ Pm ⬝ M ⬝ (Pnᴴ ⬝ (Bnᴴ ⬝ Bn) ⬝ Pn) ⬝ Tn := by simp only [Matrix.mul_assoc]
    _ = Bm ⬝ Pm ⬝ (Tm ⬝ Tmᴴ) ⬝ M ⬝ Tn := by
        rw [hB, Matrix.mul_one, hP, hT, Matrix.mul_one, Matrix.mul_one]
    _ = (Bm ⬝ Pm ⬝ Tm) ⬝ (Tmᴴ ⬝ M ⬝ Tn) := by simp only [Matrix.mul_assoc]

/-- The adjoint of a map conjugated by isometries, read through isometric charts. -/
theorem chart_intertwine_adj {a a' b b' c c' e e' : Type*} [Fintype a] [Fintype b] [Fintype b'] [Fintype c]
    [Fintype c'] [Fintype e'] [DecidableEq b] [DecidableEq c] [DecidableEq c'] {R : Matrix a a' ℂ}
    (Bm : Matrix a b ℂ) (Bn : Matrix a' b' ℂ) (Pm : Matrix b c ℂ) (Pn : Matrix b' c' ℂ) (Tm : Matrix c e ℂ)
    (Tn : Matrix c' e' ℂ) (M : Matrix c c' ℂ) {Y : Matrix e e' ℂ} (hR : R = Bm ⬝ (Pm ⬝ M ⬝ Pnᴴ) ⬝ Bnᴴ)
    (hB : Bmᴴ ⬝ Bm = 1) (hP : Pmᴴ ⬝ Pm = 1) (hT : Tn ⬝ Tnᴴ = 1) (hY : Tmᴴ ⬝ M ⬝ Tn = Y) :
    Rᴴ ⬝ (Bm ⬝ Pm ⬝ Tm) = (Bn ⬝ Pn ⬝ Tn) ⬝ Yᴴ := by
  refine chart_intertwine Bn Bm Pn Pm Tn Tm Mᴴ ?_ hB hP hT ?_
  · rw [hR]; simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  · rw [← hY]; simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The matrix of the adjoint of an isometry has orthonormal rows. -/
theorem mat_adj_coiso {M N : BimCat F} (f : M ⟶ N) (hf : f ≫ adj f = 𝟙 M) : mat (adj f) ⬝ (mat (adj f))ᴴ = 1 := by
  rw [mat_adj, conjTranspose_conjTranspose, ← mat_adj, ← mat_comp, hf, mat_id]

/-- Products of matrices with orthonormal rows have orthonormal rows. -/
theorem coiso_two_step {a b c : Type*} [Fintype b] [Fintype c] [DecidableEq a] [DecidableEq b]
    {P : Matrix a b ℂ} {Q : Matrix b c ℂ} (hP : P ⬝ Pᴴ = 1) (hQ : Q ⬝ Qᴴ = 1) : (P ⬝ Q) ⬝ (P ⬝ Q)ᴴ = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ, Matrix.one_mul, hP]

end Charts

section Coiso

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)} {F : RefFrobenius A}
  (G : BimFunctor d F) {Z : DetectorPassage (Envelope.monoidalDagger d)}
  {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger Z)} {gens : Set (NaturalCat Xs)}
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData A V} {hp : V * Vᴴ ∈ A} (Fo : RefFrobenius (cornerAlg hV))
  (hl : CornerLink (towerR G Z Xs gens) o hp)

/-- **The chart of a range of the envelope over one summand has orthonormal rows.** -/
theorem envChartT_coiso (B : TargetRanges (Envelope.monoidalDagger d)) (i : B.obj.X.ι) [Subsingleton B.obj.X.ι] :
    envChartT G B i ⬝ (envChartT G B i)ᴴ = 1 := by
  have hI : mat (inclOf (G.summ B.obj.X) i) ⬝ (mat (inclOf (G.summ B.obj.X) i))ᴴ = 1 := by
    have h := inclOf_total (G.summ B.obj.X)
    rw [Finset.sum_eq_single i (fun j _ hj => absurd (Subsingleton.elim j i) hj)
      (fun h => absurd (Finset.mem_univ i) h)] at h
    rw [← mat_adj, ← mat_comp, h, mat_id]
  exact coiso_two_step (mat_adj_coiso _ (G.envelope.rι_iso B)) hI

/-- The chart of a range of the component over one summand has orthonormal rows. -/
theorem tcChartT_coiso (P : TargetRanges (tcDagger Xs gens)) (i : (tcUnder P).obj.X.ι)
    [Subsingleton (tcUnder P).obj.X.ι] : tcChartT G P i ⬝ (tcChartT G P i)ᴴ = 1 :=
  coiso_two_step (mat_adj_coiso _ ((towerR G Z Xs gens).rι_iso P)) (envChartT_coiso G (tcUnder P) i)

/-- **The chart of a range of the corner over one summand has orthonormal rows.** -/
theorem towerChart_coiso (P : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o)))
    (i : (towerSum Xs gens o P).ι) [Subsingleton (towerSum Xs gens o P).ι] :
    towerChart G Fo hl P i ⬝ (towerChart G Fo hl P i)ᴴ = 1 :=
  coiso_two_step (mat_adj_coiso _ ((cornerFunctor Fo hl).rι_iso P)) (tcChartT_coiso G (cornerUnder P) i)

variable (o) in
/-- The words in a range of the corner over one summand are over one summand. -/
theorem towerSum_real_subsingleton {Λ : Type} (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o)))
    [h : Subsingleton (towerSum Xs gens o L).ι] :
    ∀ W : Word Λ, Subsingleton (towerSum Xs gens o (real (fun _ : Λ => L) W)).ι
  | .empty => ⟨fun _ _ => rfl⟩
  | .letter _ => h
  | .tensor W₁ W₂ => by
      have := towerSum_real_subsingleton L W₁
      have := towerSum_real_subsingleton L W₂
      change Subsingleton ((towerSum Xs gens o (real (fun _ : Λ => L) W₁)).ι ×
        (towerSum Xs gens o (real (fun _ : Λ => L) W₂)).ι)
      infer_instance

end Coiso

section Gen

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
  (z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o)))

/-- **The generator of a map of ranges of the corner between the words `L^n` and `L^m`**: the map carried to the
words in the remainder letter by the identifications `w^{⊗n}` and `w^{⊗m}`. -/
def towerGen {n m : ℕ}
    (ℓ : real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) n) ⟶ real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) m)) :
    real (gl Rm D) (lwA (.inr iA) n) ⟶ real (gl Rm D) (lwA (.inr iA) m) :=
  (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))).adjoint
      (powMap (gl Rm D) (.inr iA) w n) ≫ ℓ ≫ powMap (gl Rm D) (.inr iA) w m

variable {L D w}

/-- **The realized generator is the realized map conjugated by the realized identifications.** -/
theorem mat_towerGen {n m : ℕ}
    (ℓ : real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) n) ⟶ real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) m)) :
    mat ((cornerFunctor Fo hl).ranges.map (towerGen L D w ℓ)) =
      mat ((cornerFunctor Fo hl).ranges.map (powMap (gl Rm D) (.inr iA) w m)) ⬝
        mat ((cornerFunctor Fo hl).ranges.map ℓ) ⬝
        (mat ((cornerFunctor Fo hl).ranges.map (powMap (gl Rm D) (.inr iA) w n)))ᴴ := by
  have h1 := (cornerFunctor Fo hl).ranges.map_comp
    ((DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))).adjoint
      (powMap (gl Rm D) (.inr iA) w n)) (ℓ ≫ powMap (gl Rm D) (.inr iA) w m)
  have h2 := (cornerFunctor Fo hl).ranges.map_comp ℓ (powMap (gl Rm D) (.inr iA) w m)
  have h3 := (cornerFunctor Fo hl).ranges.map_adjoint (powMap (gl Rm D) (.inr iA) w n)
  exact (congrArg mat (h1.trans (congrArg₂ (· ≫ ·) h3 h2))).trans rfl

variable (L D w)

/-- **The reading of a generator** is the realized map of ranges conjugated by the realized identifications, in the
charts of the realized words. -/
theorem towerWordRead_towerGen_eq {n m : ℕ}
    (ℓ : real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) n) ⟶ real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) m)) :
    towerWordRead G Fo hl z (towerGen L D w ℓ) =
      bimChart (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) m) ⬝
        (mat ((cornerFunctor Fo hl).ranges.map (powMap (gl Rm D) (.inr iA) w m)) ⬝
          mat ((cornerFunctor Fo hl).ranges.map ℓ) ⬝
          (mat ((cornerFunctor Fo hl).ranges.map (powMap (gl Rm D) (.inr iA) w n)))ᴴ) ⬝
        (bimChart (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) n))ᴴ :=
  congrArg (fun T => bimChart (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) m) ⬝ T ⬝
    (bimChart (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) n))ᴴ) (mat_towerGen G Fo hl ℓ)

/-- **The reading of a generator in the charts of the words in `L`**: the reading carries the chart of `L^n` to the
chart of `L^m` times the realized entry of the map of ranges, for an isometric identification and a range `L` over
one summand. -/
theorem towerWordRead_towerGen
    (hw : w ≫ (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))).adjoint w = 𝟙 L)
    [Subsingleton (towerSum Xs gens o L).ι] {n m : ℕ}
    (ℓ : real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) n) ⟶ real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) m)) :
    towerWordRead G Fo hl z (towerGen L D w ℓ) ⬝ towerWordChart G Fo hl L idxL w z n =
      towerWordChart G Fo hl L idxL w z m ⬝ mat (G.map (towerHom (Xs := Xs) (gens := gens) (o := o) ℓ
        (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) n))
        (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) m)))) := by
  have := towerSum_real_subsingleton o L (lwA (.inr iA) m)
  exact chart_intertwine (bimChart (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) m))
    (bimChart (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) n))
    (mat ((cornerFunctor Fo hl).ranges.map (powMap (gl Rm D) (.inr iA) w m)))
    (mat ((cornerFunctor Fo hl).ranges.map (powMap (gl Rm D) (.inr iA) w n)))
    (towerChart G Fo hl (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) m))
      (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) m)))
    (towerChart G Fo hl (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) n))
      (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) n)))
    (mat ((cornerFunctor Fo hl).ranges.map ℓ)) (towerWordRead_towerGen_eq G Fo hl L D w z ℓ)
    (bimChart_iso _ _ _ _ _) (mat_map_iso _ _ (powMap_iso _ (gl Rm D) (.inr iA) w hw n)) (towerChart_coiso G Fo hl _ _)
    (towerChart_map G Fo hl ℓ _ _)

/-- **The adjoint reading of a generator in the charts of the words in `L`**, for an isometric identification and a
range `L` over one summand. -/
theorem towerWordRead_towerGen_adj
    (hw : w ≫ (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))).adjoint w = 𝟙 L)
    [Subsingleton (towerSum Xs gens o L).ι] {n m : ℕ}
    (ℓ : real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) n) ⟶ real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) m)) :
    (towerWordRead G Fo hl z (towerGen L D w ℓ))ᴴ ⬝ towerWordChart G Fo hl L idxL w z m =
      towerWordChart G Fo hl L idxL w z n ⬝ (mat (G.map (towerHom (Xs := Xs) (gens := gens) (o := o) ℓ
        (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) n))
        (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) m)))))ᴴ := by
  have := towerSum_real_subsingleton o L (lwA (.inr iA) n)
  exact chart_intertwine_adj (bimChart (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) m))
    (bimChart (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) n))
    (mat ((cornerFunctor Fo hl).ranges.map (powMap (gl Rm D) (.inr iA) w m)))
    (mat ((cornerFunctor Fo hl).ranges.map (powMap (gl Rm D) (.inr iA) w n)))
    (towerChart G Fo hl (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) m))
      (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) m)))
    (towerChart G Fo hl (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) n))
      (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) n)))
    (mat ((cornerFunctor Fo hl).ranges.map ℓ)) (towerWordRead_towerGen_eq G Fo hl L D w z ℓ)
    (bimChart_iso _ _ _ _ _) (mat_map_iso _ _ (powMap_iso _ (gl Rm D) (.inr iA) w hw m)) (towerChart_coiso G Fo hl _ _)
    (towerChart_map G Fo hl ℓ _ _)

end Gen

section Enc

/-- The encoders through a reading intertwined in the charts. -/
theorem enc_intertwine_step {a a' b b' c c' e e' β β' : Type*} [Fintype a'] [Fintype b] [Fintype b'] [Fintype c]
    [Fintype c'] [Fintype e] [Fintype e'] [Fintype β]
    {R : Matrix a a' ℂ} {Bm : Matrix a b ℂ} {Bn : Matrix a' b' ℂ} {Pm : Matrix b c ℂ} {Pn : Matrix b' c' ℂ}
    {Tm : Matrix c e ℂ} {Tn : Matrix c' e' ℂ} {H : Matrix e e' ℂ} {Em : Matrix e β ℂ} {En : Matrix e' β' ℂ}
    {M : Matrix β β' ℂ} (hR : R ⬝ (Bn ⬝ Pn ⬝ Tn) = (Bm ⬝ Pm ⬝ Tm) ⬝ H) (hM : Tm ⬝ H ⬝ En = Tm ⬝ Em ⬝ M) :
    R ⬝ (Bn ⬝ (Pn ⬝ Tn ⬝ En)) = Bm ⬝ (Pm ⬝ Tm ⬝ Em) ⬝ M := by
  calc R ⬝ (Bn ⬝ (Pn ⬝ Tn ⬝ En)) = (R ⬝ (Bn ⬝ Pn ⬝ Tn)) ⬝ En := by simp only [Matrix.mul_assoc]
    _ = Bm ⬝ Pm ⬝ (Tm ⬝ H ⬝ En) := by rw [hR]; simp only [Matrix.mul_assoc]
    _ = Bm ⬝ (Pm ⬝ Tm ⬝ Em) ⬝ M := by rw [hM]; simp only [Matrix.mul_assoc]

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
  {β : C → Type} [∀ X, Fintype (β X)] [∀ X, DecidableEq (β X)]

/-- **A generator intertwines the encoders of the words in `L`** when, in the chart of the target, its realized
entry intertwines the encoders of the summands (Rows (I)), for an isometric identification and a range `L` over one
summand. -/
theorem towerWordEnc_towerGen (enc : ∀ X : C, Matrix (G.obj X).bim.ι (β X) ℂ)
    (z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o)))
    (hw : w ≫ (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))).adjoint w = 𝟙 L)
    [Subsingleton (towerSum Xs gens o L).ι] {n m : ℕ}
    (ℓ : real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) n) ⟶ real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) m))
    {M : Matrix (β (towerWordSum Xs gens o L idxL (.inr iA) m)) (β (towerWordSum Xs gens o L idxL (.inr iA) n)) ℂ}
    (hM : towerChart G Fo hl (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) m))
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) m)) ⬝
        mat (G.map (towerHom (Xs := Xs) (gens := gens) (o := o) ℓ
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) n))
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) m)))) ⬝
        enc (towerWordSum Xs gens o L idxL (.inr iA) n) =
      towerChart G Fo hl (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) m))
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) m)) ⬝
        enc (towerWordSum Xs gens o L idxL (.inr iA) m) ⬝ M) :
    towerWordRead G Fo hl z (towerGen L D w ℓ) ⬝ towerWordEnc G Fo hl L idxL D w enc z n =
      towerWordEnc G Fo hl L idxL D w enc z m ⬝ M :=
  enc_intertwine_step (towerWordRead_towerGen G Fo hl L idxL D w z hw ℓ) hM

/-- **The adjoint of a generator intertwines the encoders of the words in `L`** when, in the chart of the source,
the adjoint of its realized entry intertwines the encoders of the summands. -/
theorem towerWordEnc_towerGen_adj (enc : ∀ X : C, Matrix (G.obj X).bim.ι (β X) ℂ)
    (z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o)))
    (hw : w ≫ (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))).adjoint w = 𝟙 L)
    [Subsingleton (towerSum Xs gens o L).ι] {n m : ℕ}
    (ℓ : real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) n) ⟶ real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) m))
    {M : Matrix (β (towerWordSum Xs gens o L idxL (.inr iA) n)) (β (towerWordSum Xs gens o L idxL (.inr iA) m)) ℂ}
    (hM : towerChart G Fo hl (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) n))
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) n)) ⬝
        (mat (G.map (towerHom (Xs := Xs) (gens := gens) (o := o) ℓ
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) n))
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) m)))))ᴴ ⬝
        enc (towerWordSum Xs gens o L idxL (.inr iA) m) =
      towerChart G Fo hl (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) n))
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) n)) ⬝
        enc (towerWordSum Xs gens o L idxL (.inr iA) n) ⬝ M) :
    (towerWordRead G Fo hl z (towerGen L D w ℓ))ᴴ ⬝ towerWordEnc G Fo hl L idxL D w enc z m =
      towerWordEnc G Fo hl L idxL D w enc z n ⬝ M :=
  enc_intertwine_step (towerWordRead_towerGen_adj G Fo hl L idxL D w z hw ℓ) hM

variable (eβ : ∀ X Y : C, β (X ⊗ Y) ≃ β X × β Y) (e0 : Unit ≃ β (𝟙_ C)) {q : ℕ}
  (e1 : β (towerWordSum Xs gens o L idxL (.inr iA) 1) ≃ Fin q)

/-- **The read-back of a generator** (Rows (I)): for encoders of the base realization that are monoidal and read the
unit of the reference at the unit, the flat reading of a generator times the encoding of `n` copies of the code of
the letter is the encoding of `m` copies times the flat matrix `M`, when the realized entry of the generator
intertwines the encoders of the summands by `M` in the chart of the target. -/
theorem bimRead_encV_towerGen (enc : ∀ X : C, Matrix (G.obj X).bim.ι (β X) ℂ)
    (henc : ∀ X Y : C, mat (G.μ X Y).hom ⬝ (bc (G.obj X) (G.obj Y)).Eᴴ ⬝ (enc X ⊗ₖ enc Y) =
      (enc (X ⊗ Y)).submatrix id (eβ X Y).symm)
    (henc0 : mat G.ε.hom ⬝ refOne F = (enc (𝟙_ C)).submatrix id e0)
    {z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (hz : 𝟙 z = 0)
    (hw : w ≫ (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))).adjoint w = 𝟙 L)
    [Subsingleton (towerSum Xs gens o L).ι] {n m : ℕ}
    (ℓ : real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) n) ⟶ real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) m))
    {M : Matrix (β (towerWordSum Xs gens o L idxL (.inr iA) m)) (β (towerWordSum Xs gens o L idxL (.inr iA) n)) ℂ}
    (hM : towerChart G Fo hl (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) m))
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) m)) ⬝
        mat (G.map (towerHom (Xs := Xs) (gens := gens) (o := o) ℓ
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) n))
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) m)))) ⬝
        enc (towerWordSum Xs gens o L idxL (.inr iA) n) =
      towerChart G Fo hl (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) m))
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) m)) ⬝
        enc (towerWordSum Xs gens o L idxL (.inr iA) m) ⬝ M) :
    fmul (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
          (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) m)).word))
        (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
          (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) n)).word))
        (repSz q n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))
        (bimRead (cornerFunctor Fo hl).ranges hz (towerGen L D w ℓ))
        (encV (cornerFunctor Fo hl).ranges Rm D hz (fun _ => towerWordJ G Fo hl L idxL D w eβ e0 e1 enc hz)
          (fun _ => q) (List.replicate n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))) =
      fmul (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
          (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) m)).word))
        (repSz q m (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))
        (repSz q n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))
        (encV (cornerFunctor Fo hl).ranges Rm D hz (fun _ => towerWordJ G Fo hl L idxL D w eβ e0 e1 enc hz)
          (fun _ => q) (List.replicate m (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)))
        (matE (towerWordNum L idxL eβ e0 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1) e1 m)
          (towerWordNum L idxL eβ e0 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1) e1 n) M) := by
  have hR := bimRead_eq_chart (cornerFunctor Fo hl).ranges Rm D z hz (towerGen L D w ℓ)
  have hEn := encV_towerWord G Fo hl L idxL D w eβ e0 e1 enc henc henc0 hz n
  have hEm := encV_towerWord G Fo hl L idxL D w eβ e0 e1 enc henc henc0 hz m
  have hI := towerWordEnc_towerGen G Fo hl L idxL D w enc z hw ℓ hM
  exact (congrArg₂ (fmul _ _ _) hR hEn).trans ((matE_mul _ _ _ _ _).symm.trans
    ((congrArg (matE _ _) hI).trans ((matE_mul _ _ _ _ _).trans
      (congrArg (fun E => fmul _ _ _ E _) hEm.symm))))

/-- **The read-back of the adjoint of a generator** (Rows (I)), when the adjoint of its realized entry intertwines the
encoders of the summands by `Mᴴ` in the chart of the source. -/
theorem bimRead_encV_towerGen_adj (enc : ∀ X : C, Matrix (G.obj X).bim.ι (β X) ℂ)
    (henc : ∀ X Y : C, mat (G.μ X Y).hom ⬝ (bc (G.obj X) (G.obj Y)).Eᴴ ⬝ (enc X ⊗ₖ enc Y) =
      (enc (X ⊗ Y)).submatrix id (eβ X Y).symm)
    (henc0 : mat G.ε.hom ⬝ refOne F = (enc (𝟙_ C)).submatrix id e0)
    {z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (hz : 𝟙 z = 0)
    (hw : w ≫ (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))).adjoint w = 𝟙 L)
    [Subsingleton (towerSum Xs gens o L).ι] {n m : ℕ}
    (ℓ : real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) n) ⟶ real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) m))
    {M : Matrix (β (towerWordSum Xs gens o L idxL (.inr iA) m)) (β (towerWordSum Xs gens o L idxL (.inr iA) n)) ℂ}
    (hM : towerChart G Fo hl (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) n))
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) n)) ⬝
        (mat (G.map (towerHom (Xs := Xs) (gens := gens) (o := o) ℓ
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) n))
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) m)))))ᴴ ⬝
        enc (towerWordSum Xs gens o L idxL (.inr iA) m) =
      towerChart G Fo hl (real (fun _ : Bool ⊕ κ => L) (lwA (.inr iA) n))
          (towerIdx (fun _ : Bool ⊕ κ => L) (fun _ => idxL) (lwA (.inr iA) n)) ⬝
        enc (towerWordSum Xs gens o L idxL (.inr iA) n) ⬝ Mᴴ) :
    fmul (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
          (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) n)).word))
        (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
          (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) m)).word))
        (repSz q m (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))
        (fadj (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
            (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) m)).word))
          (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
            (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) n)).word))
          (bimRead (cornerFunctor Fo hl).ranges hz (towerGen L D w ℓ)))
        (encV (cornerFunctor Fo hl).ranges Rm D hz (fun _ => towerWordJ G Fo hl L idxL D w eβ e0 e1 enc hz)
          (fun _ => q) (List.replicate m (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))) =
      fmul (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
          (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) n)).word))
        (repSz q n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))
        (repSz q m (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))
        (encV (cornerFunctor Fo hl).ranges Rm D hz (fun _ => towerWordJ G Fo hl L idxL D w eβ e0 e1 enc hz)
          (fun _ => q) (List.replicate n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)))
        (fadj (repSz q m (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))
          (repSz q n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))
          (matE (towerWordNum L idxL eβ e0 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1) e1 m)
            (towerWordNum L idxL eβ e0 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1) e1 n) M)) := by
  have hR := congrArg (fadj (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
      (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) m)).word))
    (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
      (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) n)).word)))
    (bimRead_eq_chart (cornerFunctor Fo hl).ranges Rm D z hz (towerGen L D w ℓ))
  have hEn := encV_towerWord G Fo hl L idxL D w eβ e0 e1 enc henc henc0 hz n
  have hEm := encV_towerWord G Fo hl L idxL D w eβ e0 e1 enc henc henc0 hz m
  have hI := towerWordEnc_towerGen_adj G Fo hl L idxL D w enc z hw ℓ hM
  exact (congrArg₂ (fmul _ _ _) (hR.trans (matE_conjTranspose _ _ _).symm) hEm).trans
    ((matE_mul _ _ _ _ _).symm.trans ((congrArg (matE _ _) hI).trans ((matE_mul _ _ _ _ _).trans
      (congrArg₂ (fmul _ _ _) hEn.symm (matE_conjTranspose _ _ _)))))

end Enc

end SymPlGH.Decision.Compile.Bal

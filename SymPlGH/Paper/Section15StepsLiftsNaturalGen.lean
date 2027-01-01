module

public import SymPlGH.Paper.Section15StepsLiftsNatural
public import SymPlGH.Paper.Section15StepsLiftsFinePasses39Gen
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyGen
public import SymPlGH.Paper.Section15StepsLiftsLawsGen

/-!
# Section 15.11, Lemma 15.43 (8b): the maps of `𝔉₀` commute with the passages in the passing object

For the passages `FP` of the fine classes through the padded strings:

* `natural_iff_blocks`, `stringNatural_iff`: (15.passingnat) read on the blocks of the passages.
* `cutBlock_append`: the passage of a juxtaposition of two strings, block by block.
* `cutStringThrough_unitary`: the passage of a string through a padded string is unitary on the cut space.
* `stringNatural_id`, `stringNatural_comp`, `stringNatural_adjoint`, `stringNatural_juxt`: (15.passingnat) is
  closed under identities, composition, adjoints and juxtaposition.
* `stringNatural_of_keeps`: (15.passingnat) for a projection commuting with the passages of the letters through
  every wire that the fine classes pass (the projections onto objects of grade zero).
* `FineMap.stringNatural`: for the passages of Lemma 15.39 (`FinePasses39`), every map of `FineMap` satisfies
  (15.passingnat), from (PS1) to (PS3) and the projections onto objects of grade zero.
* `GradeZeroRange.pass_natural`, `F0Map.pass_natural`: every map of `𝔉₀` commutes with the passages of the
  objects of grade zero through every padded string, `c_{X', T⁺} (f ⊗ 1) = (1 ⊗ f) c_{X, T⁺}`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Blocks

variable {Tw W W' : Type} [Fintype Tw] [DecidableEq Tw] [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']

end Blocks

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

section Append

variable {Tw : Type} [Fintype Tw] [DecidableEq Tw] (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ)
  {Q : Matrix Tw Tw ℂ} (hc : ∀ b, PassageOnRange Q (c b)) (hQ : Qᴴ = Q ∧ Q * Q = Q)

end Append

variable {FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)}

theorem cutStringThrough_blockGen (T : List Bool) (L : List FineLetter) (a b : stringWire d L) :
    passageBlock (cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T L) a b =
      cutBlock d (paddedFinePassGen M K d sort pc FP T) (returning K sort pc (padded T)) L a b :=
  passageBlock_mul_cut _ _ a b

theorem stringNatural_iffGen {L L' : List FineLetter} (g : Matrix (stringWire d L') (stringWire d L) ℂ) :
    StringNaturalGen M K d sort pc FP L L' g ↔ ∀ (T : List Bool) (a' : stringWire d L') (b : stringWire d L),
      ∑ b', g b' b • cutBlock d (paddedFinePassGen M K d sort pc FP T) (returning K sort pc (padded T)) L' a' b' =
        ∑ a, g a' a • cutBlock d (paddedFinePassGen M K d sort pc FP T) (returning K sort pc (padded T)) L a b := by
  unfold StringNaturalGen
  refine forall_congr' fun T => ?_
  rw [natural_iff_blocks]
  simp only [cutStringThrough_blockGen]

/-- **The passage of a string through a padded string is unitary on the cut space.** -/
theorem cutStringThrough_unitaryGen (T : List Bool) (L : List FineLetter) :
    (cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T L)ᴴ *
        cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T L =
      (1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ returning K sort pc (padded T) ∧
    cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T L *
        (cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T L)ᴴ =
      returning K sort pc (padded T) ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ) := by
  have hQ := returning_proj_of_finePassesGen (K := K) FP T
  have hc := paddedFinePass_onRangeGen (K := K) (FP := FP) T
  constructor
  · rw [hostSupply_adj_mul_iff]
    intro a b
    simp only [cutStringThrough_blockGen]
    exact cutBlock_adj d _ hc hQ L a b
  · rw [hostSupply_mul_adj_iff]
    intro a b
    simp only [cutStringThrough_blockGen]
    exact cutBlock_mul_adj d _ hc hQ L a b

theorem stringNatural_idGen (L : List FineLetter) : StringNaturalGen M K d sort pc FP L L 1 := fun T => by
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]

theorem stringNatural_compGen {L L' L'' : List FineLetter} {f : Matrix (stringWire d L') (stringWire d L) ℂ}
    {g : Matrix (stringWire d L'') (stringWire d L') ℂ} (hf : StringNaturalGen M K d sort pc FP L L' f)
    (hg : StringNaturalGen M K d sort pc FP L' L'' g) : StringNaturalGen M K d sort pc FP L L'' (g * f) := fun T => by
  have e1 : (g * f) ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) =
      (g ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) *
        (f ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have e2 : (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ (g * f) =
      ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ g) *
        ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ f) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [e1, e2, ← Matrix.mul_assoc, hg T, Matrix.mul_assoc, hf T, Matrix.mul_assoc]

theorem stringNatural_adjointGen {L L' : List FineLetter} {f : Matrix (stringWire d L') (stringWire d L) ℂ}
    (hf : StringNaturalGen M K d sort pc FP L L' f) : StringNaturalGen M K d sort pc FP L' L fᴴ := fun T => by
  set C₁ := cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T L with hC₁
  set C₂ := cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T L' with hC₂
  set Q := returning K sort pc (padded T) with hQdef
  obtain ⟨u₁, v₁⟩ := cutStringThrough_unitaryGen (FP := FP) T L
  obtain ⟨u₂, v₂⟩ := cutStringThrough_unitaryGen (FP := FP) T L'
  rw [← hC₁, ← hQdef] at u₁ v₁
  rw [← hC₂, ← hQdef] at u₂ v₂
  have h := hf T
  rw [← hC₁, ← hC₂] at h
  have hA : (fᴴ ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) * C₂ᴴ =
      C₁ᴴ * ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ fᴴ) := by
    have k := congrArg conjTranspose h
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] using k
  have p₁ : C₁ * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Q) = C₁ := by
    rw [← u₁, ← Matrix.mul_assoc]
    exact fixed_of_partialIsometry C₁ (by rw [u₁, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      (returning_proj_of_finePassesGen FP T).2])
  have p₂ : (Q ⊗ₖ (1 : Matrix (stringWire d L') (stringWire d L') ℂ)) * C₂ = C₂ := by
    rw [← v₂]
    exact fixed_of_partialIsometry C₂ (by rw [u₂, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      (returning_proj_of_finePassesGen FP T).2])
  have kc : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (x : Matrix A B ℂ)
      (y : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ),
      (x ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) * ((1 : Matrix B B ℂ) ⊗ₖ y) =
        ((1 : Matrix A A ℂ) ⊗ₖ y) * (x ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) :=
    fun x y => by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one]
  have kc' : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (x : Matrix A B ℂ)
      (y : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ),
      (y ⊗ₖ (1 : Matrix A A ℂ)) * ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ x) =
        ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ x) * (y ⊗ₖ (1 : Matrix B B ℂ)) :=
    fun x y => by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one]
  calc C₁ * (fᴴ ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ))
      = C₁ * ((fᴴ ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) *
          ((1 : Matrix (stringWire d L') (stringWire d L') ℂ) ⊗ₖ Q)) := by
        rw [kc, ← Matrix.mul_assoc, p₁]
    _ = C₁ * C₁ᴴ * ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ fᴴ) * C₂ := by
        rw [← u₂, ← Matrix.mul_assoc (fᴴ ⊗ₖ _), hA]; simp only [Matrix.mul_assoc]
    _ = (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ fᴴ * C₂ := by
        rw [v₁, kc', Matrix.mul_assoc, p₂]

theorem stringNatural_juxtGen {L₁ L₁' L₂ L₂' : List FineLetter} {f₁ : Matrix (stringWire d L₁') (stringWire d L₁) ℂ}
    {f₂ : Matrix (stringWire d L₂') (stringWire d L₂) ℂ} (h₁ : StringNaturalGen M K d sort pc FP L₁ L₁' f₁)
    (h₂ : StringNaturalGen M K d sort pc FP L₂ L₂' f₂) :
    StringNaturalGen M K d sort pc FP (L₁ ++ L₂) (L₁' ++ L₂')
      ((f₁ ⊗ₖ f₂).submatrix (stringAppendEquiv d L₁' L₂') (stringAppendEquiv d L₁ L₂)) := by
  rw [stringNatural_iffGen] at h₁ h₂ ⊢
  intro T a' b
  have hQ := returning_proj_of_finePassesGen (K := K) FP T
  have hc := paddedFinePass_onRangeGen (K := K) (FP := FP) T
  set c := paddedFinePassGen M K d sort pc FP T with hcdef
  set Q := returning K sort pc (padded T) with hQdef
  set e := stringAppendEquiv d L₁ L₂ with he
  set e' := stringAppendEquiv d L₁' L₂' with he'
  have hL : ∑ b', ((f₁ ⊗ₖ f₂).submatrix e' e) b' b • cutBlock d c Q (L₁' ++ L₂') a' b' =
      (∑ x, f₁ x (e b).1 • cutBlock d c Q L₁' (e' a').1 x) * (∑ y, f₂ y (e b).2 • cutBlock d c Q L₂' (e' a').2 y) := by
    rw [sum_smul_mul_sum]
    rw [← e'.sum_comp (fun p => (f₁ p.1 (e b).1 * f₂ p.2 (e b).2) •
      (cutBlock d c Q L₁' (e' a').1 p.1 * cutBlock d c Q L₂' (e' a').2 p.2))]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [cutBlock_append c hc hQ L₁' L₂' a' b']
    rfl
  have hR : ∑ a, ((f₁ ⊗ₖ f₂).submatrix e' e) a' a • cutBlock d c Q (L₁ ++ L₂) a b =
      (∑ x, f₁ (e' a').1 x • cutBlock d c Q L₁ x (e b).1) * (∑ y, f₂ (e' a').2 y • cutBlock d c Q L₂ y (e b).2) := by
    rw [sum_smul_mul_sum]
    rw [← e.sum_comp (fun p => (f₁ (e' a').1 p.1 * f₂ (e' a').2 p.2) •
      (cutBlock d c Q L₁ p.1 (e b).1 * cutBlock d c Q L₂ p.2 (e b).2))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [cutBlock_append c hc hQ L₁ L₂ a b]
    rfl
  rw [hL, hR, h₁ T, h₂ T]

/-- **A projection commuting with the passages of the letters through every wire that the fine classes pass**
commutes with the passages of the string through every padded string, on the cut space (15.passingnat). -/
theorem stringNatural_of_keepsGen {L : List FineLetter} {e : Matrix (stringWire d L) (stringWire d L) ℂ}
    (hk : KeepsEveryWire M d L e) : StringNaturalGen M K d sort pc FP L L e := by
  intro T
  have h : ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ e) *
      stringThroughGen M K d sort pc FP T L =
      stringThroughGen M K d sort pc FP T L * (e ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) :=
    hk.atListGen (FP T)
  show stringThroughGen M K d sort pc FP T L *
      ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ returning K sort pc (padded T)) *
      (e ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) =
    ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ e) *
      (stringThroughGen M K d sort pc FP T L *
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ returning K sort pc (padded T)))
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

/-- **Every map of `𝔉₁` commutes with the passages of the strings** through every padded string (15.passingnat),
for the passages of Lemma 15.39: (Q1) to (Q3) and the closure under the operations of `𝔉₁`. -/
theorem FineMapGen.stringNatural {FPc : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc T}
    (h39 : FinePasses39Gen M K d sort pc FPc) {L L' : List FineLetter} {g : Matrix (stringWire d L') (stringWire d L) ℂ}
    (hg : FineMapGen M K d sort pc (fun T => FPc (padded T)) L L' g) :
    StringNaturalGen M K d sort pc (fun T => FPc (padded T)) L L' g := by
  induction hg with
  | mul b => exact h39.mul b
  | unit b => exact h39.unit b
  | pass i j => exact h39.pass i j
  | cup b df => exact h39.cup b df
  | anchored L e he => exact h39.anchored L e he
  | objProj L Pz e _ _ _ _ hk => exact stringNatural_of_keepsGen (K := K) hk
  | id L => exact stringNatural_idGen (K := K) L
  | comp _ _ ih₁ ih₂ => exact stringNatural_compGen (K := K) ih₁ ih₂
  | adjoint _ ih => exact stringNatural_adjointGen (K := K) ih
  | juxt _ _ ih₁ ih₂ => exact stringNatural_juxtGen (K := K) ih₁ ih₂

/-- The passage of an object of grade zero through `T⁺` is the passage of its string, cut, compressed to the
object. -/
theorem GradeZeroRangeGen.pass_eq_cut (X : GradeZeroRangeGen M K d sort pc FP) (T : List Bool) :
    X.pass T = (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ X.inclᴴ *
      cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T X.word *
      (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) := by
  have e : X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) *
      ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning K sort pc (padded T)) =
      (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ returning K sort pc (padded T) *
        (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  unfold GradeZeroRangeGen.pass cutStringThroughGen
  rw [Matrix.mul_assoc _ (X.incl ⊗ₖ _), e]
  simp only [Matrix.mul_assoc]

/-- **A compression of a natural map commutes with the passages of the objects** (15.passingnat for `𝔉₀`): for
`g` natural between the strings, carrying the range of `X` into that of `X'`, the compression `f = ι'^* g ι`
satisfies `c_{X', T⁺} (f ⊗ 1) = (1 ⊗ f) c_{X, T⁺}`. -/
theorem GradeZeroRangeGen.pass_natural {X X' : GradeZeroRangeGen M K d sort pc FP} (hk : X.KeepsAll)
    {g : Matrix (stringWire d X'.word) (stringWire d X.word) ℂ} (hg : StringNaturalGen M K d sort pc FP X.word X'.word g)
    (hcomm : g * (X.incl * X.inclᴴ) = (X'.incl * X'.inclᴴ) * g) (T : List Bool) :
    X'.pass T * ((X'.inclᴴ * g * X.incl) ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) =
      ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ (X'.inclᴴ * g * X.incl)) * X.pass T := by
  have hT := hg T
  have hkT := hk T
  have hiso := X.iso
  have eL : X'.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) *
      ((X'.inclᴴ * g * X.incl) ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) =
      g ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) *
        (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1
    calc X'.incl * (X'.inclᴴ * g * X.incl) = (X'.incl * X'.inclᴴ * g) * X.incl := by simp only [Matrix.mul_assoc]
      _ = g * X.incl * (X.inclᴴ * X.incl) := by rw [← hcomm]; simp only [Matrix.mul_assoc]
      _ = g * X.incl := by rw [hiso, Matrix.mul_one]
  have eR : (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ (X'.inclᴴ * g * X.incl) *
      ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ X.inclᴴ) =
      (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ (X'.inclᴴ * g) *
        ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ (X.incl * X.inclᴴ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have eI : (X.incl * X.inclᴴ) ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) *
      (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) =
      X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, hiso, Matrix.mul_one]
  have eG : (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ X'.inclᴴ *
      ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ g) =
      (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ (X'.inclᴴ * g) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [GradeZeroRangeGen.pass_eq_cut, GradeZeroRangeGen.pass_eq_cut]
  rw [Matrix.mul_assoc _ (X'.incl ⊗ₖ _), eL, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (g ⊗ₖ _), hT,
    ← Matrix.mul_assoc, eG]
  have hkT' : (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ (X.incl * X.inclᴴ) *
      cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T X.word =
      cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T X.word *
        ((X.incl * X.inclᴴ) ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) := hkT
  have hR : (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ (X'.inclᴴ * g * X.incl) *
        ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ X.inclᴴ *
          cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T X.word *
          (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ))) =
      (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ (X'.inclᴴ * g) *
        cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T X.word *
        (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) := by
    calc _ = (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ (X'.inclᴴ * g * X.incl) *
          ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ X.inclᴴ) *
          cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T X.word *
          (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ (X'.inclᴴ * g) *
          (((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ (X.incl * X.inclᴴ)) *
          cutStringThroughGen (K := K) (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T X.word) *
          (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) := by
          rw [eR]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hkT']
          simp only [Matrix.mul_assoc, eI]
  rw [hR]

/-- **Every map of `𝔉₀` commutes with the passages of the objects of grade zero through every padded string**
(15.passingnat), for the passages of Lemma 15.39. -/
theorem F0MapGen.pass_natural {FPc : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc T}
    (h39 : FinePasses39Gen M K d sort pc FPc) {X X' : GradeZeroRangeGen M K d sort pc (fun T => FPc (padded T))}
    (hk : X.KeepsAll) {f : Matrix X'.Xo X.Xo ℂ} (hf : F0MapGen (K := K) X X' f) (T : List Bool) :
    X'.pass T * (f ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) =
      ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ f) * X.pass T := by
  obtain ⟨g, hg, hcomm, rfl⟩ := hf
  exact GradeZeroRangeGen.pass_natural (K := K) hk (FineMapGen.stringNatural (K := K) h39 hg) hcomm T

end SymPlGH.Paper.Section15Steps

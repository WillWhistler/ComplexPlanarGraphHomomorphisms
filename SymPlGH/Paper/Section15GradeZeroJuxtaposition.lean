module

public import SymPlGH.Paper.Section15GradeZeroProjectionStrings
public import SymPlGH.Paper.Section15StepsLiftsLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.29 for a juxtaposition: the parts of grade zero of two strings and of their juxtaposition

With the numbering adjoined at a component, the numbers of both sides generate an algebra `Γ` of maps of the
numbering wire. Carried across a letter, a map of `Γ` has its blocks in `Γ`, and it commutes with the numbered parts of
the letter on the component (`conjΓ_comm`). So every map whose blocks lie in `Γ` (`GBlocks`) commutes with the parts of
a letter once carried across it. For a juxtaposition `A B` the numbered parts are the parts of `B` carried across `A`
times the parts of `A` beside `B` (`numPartsOn_append`), and these two families commute on the component
(`liftB_carryA_comm`). Cut by the projection `p` of the component, the numbered part of total grade zero of a string is
`p ⊗ P` (`cutPk_numPartsOn_zero`). Hence the part of grade zero of the juxtaposition contains the product of the two
parts (`gradeZeroProj_append_mul`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Even.Record SymPlGH.TwoSorted MarkedRectangularOperator
  SymPlGH.Paper.StepsFamilyNumbering
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Gamma

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d)

/-- **The algebra of the numbers** of both sides at the component. -/
def gammaAlg : Subalgebra ℂ (Matrix (Fin c.k) (Fin c.k) ℂ) :=
  Algebra.adjoin ℂ (Set.range fun t : Σ s : Bool, CutNum c s × Fin (fineCount d s) => cutΓ c t.1 t.2.1 t.2.2)

theorem cutΓ_mem_gammaAlg (s : Bool) (g : CutNum c s) (x : Fin (fineCount d s)) : cutΓ c s g x ∈ gammaAlg c :=
  Algebra.subset_adjoin ⟨⟨s, g, x⟩, rfl⟩

/-- A map of the numbering wire carried across a letter. -/
abbrev conjL (l : FineLetter) (W : Matrix (Fin c.k) (Fin c.k) ℂ) :
    Matrix (Fin c.k × fineWire d l.1) (Fin c.k × fineWire d l.1) ℂ :=
  (letterPnOn c l)ᴴ * ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ W) * letterPnOn c l

/-- **A map of `Γ` carried across a letter commutes with the parts of the letter, and with the projection of the
component**, on the component. -/
theorem conjΓ_comm (l : FineLetter) {W : Matrix (Fin c.k) (Fin c.k) ℂ} (hW : W ∈ gammaAlg c) :
    (∀ h : CutNum c l.1, cutP₁ c l.1 * (letterTheta c l.1 l.2 h * conjL c l W) =
      cutP₁ c l.1 * (conjL c l W * letterTheta c l.1 l.2 h)) ∧
    cutP₁ c l.1 * conjL c l W = conjL c l W * cutP₁ c l.1 := by
  have hu := letterPnOn_unitary c l
  have H := letterShiftAt_all c l.1 l.2
  induction hW using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨o, δ, y⟩, rfl⟩ := hx
    exact ⟨fun h => letterTheta_comm_carried c l.1 l.2 o h δ y,
      conj_comm_of_pass _ _ _ hu.2 H.passV (cutGamma_comm c o δ y)⟩
  | algebraMap r =>
    have e : conjL c l (algebraMap ℂ (Matrix (Fin c.k) (Fin c.k) ℂ) r) = r • 1 := by
      rw [Algebra.algebraMap_eq_smul_one, conjL, Matrix.kronecker_smul, Matrix.one_kronecker_one,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hu.1]
    rw [e]
    refine ⟨fun h => ?_, ?_⟩
    · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  | add x y _ _ hx hy =>
    have e : conjL c l (x + y) = conjL c l x + conjL c l y := by
      rw [conjL, Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul]
    rw [e]
    refine ⟨fun h => ?_, ?_⟩
    · rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, (hx.1 h), (hy.1 h)]
    · rw [Matrix.mul_add, Matrix.add_mul, hx.2, hy.2]
  | mul x y _ _ hx hy =>
    have e : conjL c l (x * y) = conjL c l x * conjL c l y := conj_mul hu.2 x y
    rw [e]
    refine ⟨fun h => ?_, ?_⟩
    · calc cutP₁ c l.1 * (letterTheta c l.1 l.2 h * (conjL c l x * conjL c l y))
          = (cutP₁ c l.1 * (letterTheta c l.1 l.2 h * conjL c l x)) * conjL c l y := by
            simp only [Matrix.mul_assoc]
        _ = conjL c l x * (cutP₁ c l.1 * (letterTheta c l.1 l.2 h * conjL c l y)) := by
            rw [hx.1 h, ← Matrix.mul_assoc (cutP₁ c l.1) (conjL c l x), hx.2]; simp only [Matrix.mul_assoc]
        _ = cutP₁ c l.1 * (conjL c l x * conjL c l y * letterTheta c l.1 l.2 h) := by
            rw [hy.1 h, ← Matrix.mul_assoc (conjL c l x) (cutP₁ c l.1), ← hx.2]; simp only [Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, hx.2, Matrix.mul_assoc (conjL c l x), hy.2, ← Matrix.mul_assoc]

/-- The block of a map carried across a letter at two coordinates of the letter. -/
def letterBlock (l : FineLetter) (M : Matrix (Fin c.k × fineWire d l.1) (Fin c.k × fineWire d l.1) ℂ)
    (z z' : fineWire d l.1) : Matrix (Fin c.k) (Fin c.k) ℂ :=
  Matrix.of fun k k' => M (k, z) (k', z')

/-- **The blocks of a map of `Γ` carried across a letter lie in `Γ`.** -/
theorem letterBlock_conjL_mem (l : FineLetter) {W : Matrix (Fin c.k) (Fin c.k) ℂ} (hW : W ∈ gammaAlg c)
    (z z' : fineWire d l.1) : letterBlock c l (conjL c l W) z z' ∈ gammaAlg c := by
  have hu := letterPnOn_unitary c l
  induction hW using Algebra.adjoin_induction generalizing z z' with
  | mem x hx =>
    obtain ⟨⟨o, δ, y⟩, rfl⟩ := hx
    have e : letterBlock c l (conjL c l (cutΓ c o δ y)) z z' =
        ∑ a, passageBlock (labelCross d l o) y a z z' • cutΓ c o δ a := by
      rw [letterBlock, conjL, conj_cutΓOn]
      ext k k'
      simp [Matrix.sum_apply, kroneckerMap_apply, mul_comm]
    rw [e]
    exact Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (cutΓ_mem_gammaAlg c o δ a) _
  | algebraMap r =>
    have e : letterBlock c l (conjL c l (algebraMap ℂ (Matrix (Fin c.k) (Fin c.k) ℂ) r)) z z' =
        algebraMap ℂ (Matrix (Fin c.k) (Fin c.k) ℂ) (if z = z' then r else 0) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, conjL, Matrix.kronecker_smul,
        Matrix.one_kronecker_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hu.1]
      ext k k'
      by_cases hz : z = z' <;> simp [letterBlock, Matrix.one_apply, hz]
    rw [e]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy =>
    have e : letterBlock c l (conjL c l (x + y)) z z' =
        letterBlock c l (conjL c l x) z z' + letterBlock c l (conjL c l y) z z' := by
      rw [conjL, Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul]
      ext; rfl
    rw [e]
    exact Subalgebra.add_mem _ (hx z z') (hy z z')
  | mul x y _ _ hx hy =>
    have e : letterBlock c l (conjL c l (x * y)) z z' =
        ∑ z'', letterBlock c l (conjL c l x) z z'' * letterBlock c l (conjL c l y) z'' z' := by
      rw [show conjL c l (x * y) = conjL c l x * conjL c l y from conj_mul hu.2 x y]
      ext k k'
      simp only [letterBlock, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
      exact Finset.sum_comm
    rw [e]
    exact Subalgebra.sum_mem _ fun z'' _ => Subalgebra.mul_mem _ (hx z z'') (hy z'' z')

/-- **The maps whose number blocks lie in `Γ`.** -/
def GBlocks {Tl : Type} (A : Matrix (Fin c.k × Tl) (Fin c.k × Tl) ℂ) : Prop :=
  ∀ u u', tailBlock A u u' ∈ gammaAlg c

variable {c}

theorem GBlocks.rightBlocksOn {Tl : Type} [Fintype Tl] [DecidableEq Tl] {A : Matrix (Fin c.k × Tl) (Fin c.k × Tl) ℂ}
    (hA : GBlocks c A) (l : FineLetter) (h : CutNum c l.1) :
    RightBlocksOn (letterPnOn c l) (letterTheta c l.1 l.2 h) (cutP₁ c l.1) A := fun u u' =>
  ⟨(conjΓ_comm c l (hA u u')).1 h, (conjΓ_comm c l (hA u u')).2⟩

section Closure

variable {Tl : Type} [Fintype Tl] [DecidableEq Tl]

theorem GBlocks.mul {A B : Matrix (Fin c.k × Tl) (Fin c.k × Tl) ℂ} (hA : GBlocks c A) (hB : GBlocks c B) :
    GBlocks c (A * B) := fun u u' => by
  rw [tailBlock_mul]
  exact Subalgebra.sum_mem _ fun u₁ _ => Subalgebra.mul_mem _ (hA u u₁) (hB u₁ u')

theorem GBlocks.add {A B : Matrix (Fin c.k × Tl) (Fin c.k × Tl) ℂ} (hA : GBlocks c A) (hB : GBlocks c B) :
    GBlocks c (A + B) := fun u u' => by
  have e : tailBlock (A + B) u u' = tailBlock A u u' + tailBlock B u u' := by ext; rfl
  rw [e]; exact Subalgebra.add_mem _ (hA u u') (hB u u')

theorem GBlocks.zero : GBlocks c (0 : Matrix (Fin c.k × Tl) (Fin c.k × Tl) ℂ) := fun u u' => by
  have e : tailBlock (0 : Matrix (Fin c.k × Tl) (Fin c.k × Tl) ℂ) u u' = 0 := by ext; rfl
  rw [e]; exact Subalgebra.zero_mem _

theorem GBlocks.one : GBlocks c (1 : Matrix (Fin c.k × Tl) (Fin c.k × Tl) ℂ) := fun u u' => by
  have e : tailBlock (1 : Matrix (Fin c.k × Tl) (Fin c.k × Tl) ℂ) u u' =
      algebraMap ℂ (Matrix (Fin c.k) (Fin c.k) ℂ) (if u = u' then 1 else 0) := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext k k'
    by_cases h : u = u' <;> by_cases hk : k = k' <;> simp [tailBlock, Matrix.one_apply, h, hk]
  rw [e]; exact Subalgebra.algebraMap_mem _ _

theorem GBlocks.sum {ι : Type} (s : Finset ι) {A : ι → Matrix (Fin c.k × Tl) (Fin c.k × Tl) ℂ}
    (hA : ∀ i ∈ s, GBlocks c (A i)) : GBlocks c (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using GBlocks.zero (c := c) (Tl := Tl)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a s)).add (ih fun i hi => hA i (Finset.mem_insert_of_mem hi))

theorem GBlocks.smul (r : ℂ) {A : Matrix (Fin c.k × Tl) (Fin c.k × Tl) ℂ} (hA : GBlocks c A) :
    GBlocks c (r • A) := fun u u' => by
  have e : tailBlock (r • A) u u' = r • tailBlock A u u' := by ext; rfl
  rw [e]; exact Subalgebra.smul_mem _ (hA u u') r

theorem GBlocks.kron {W : Matrix (Fin c.k) (Fin c.k) ℂ} (hW : W ∈ gammaAlg c) (Y : Matrix Tl Tl ℂ) :
    GBlocks c (W ⊗ₖ Y) := fun u u' => by
  have e : tailBlock (W ⊗ₖ Y) u u' = Y u u' • W := by
    ext k k'; simp [tailBlock, kroneckerMap_apply, mul_comm]
  rw [e]; exact Subalgebra.smul_mem _ hW _

theorem GBlocks.carry (l : FineLetter) {A : Matrix (Fin c.k × Tl) (Fin c.k × Tl) ℂ} (hA : GBlocks c A) :
    GBlocks c (carryAcross (letterPnOn c l) A) := by
  rintro ⟨z, t⟩ ⟨z', t'⟩
  have e : tailBlock (carryAcross (letterPnOn c l) A) (z, t) (z', t') =
      letterBlock c l (conjL c l (tailBlock A t t')) z z' := by
    ext k k'
    simp only [tailBlock, letterBlock, Matrix.of_apply]
    exact carryAcross_apply_block _ _ _ _ _ _ _ _
  rw [e]; exact letterBlock_conjL_mem c l (hA t t') z z'

theorem GBlocks.liftT (l : FineLetter) {M : Matrix (Fin c.k × fineWire d l.1) (Fin c.k × fineWire d l.1) ℂ}
    (hM : ∀ z z', letterBlock c l M z z' ∈ gammaAlg c) :
    GBlocks c (liftTail M : Matrix (Fin c.k × (fineWire d l.1 × Tl)) (Fin c.k × (fineWire d l.1 × Tl)) ℂ) := by
  rintro ⟨z, t⟩ ⟨z', t'⟩
  have e : tailBlock (liftTail M : Matrix (Fin c.k × (fineWire d l.1 × Tl)) (Fin c.k × (fineWire d l.1 × Tl)) ℂ)
      (z, t) (z', t') = (1 : Matrix Tl Tl ℂ) t t' • letterBlock c l M z z' := by
    ext k k'; simp only [tailBlock, letterBlock, liftY, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [e]; exact Subalgebra.smul_mem _ (hM z z') _

theorem letterBlock_letterTheta (b du : Bool) (h : CutNum c b) (z z' : fineWire d b) :
    letterBlock c (b, du) (letterTheta c b du h) z z' ∈ gammaAlg c := by
  have e : letterBlock c (b, du) (letterTheta c b du h) z z' =
      ∑ x : Fin (fineCount d b), letterRead d (b, du) b x z z' • cutΓ c b h x := by
    rw [letterTheta_eq]
    ext k k'
    simp [letterBlock, Matrix.sum_apply, kroneckerMap_apply, mul_comm]
  rw [e]
  exact Subalgebra.sum_mem _ fun x _ => Subalgebra.smul_mem _ (cutΓ_mem_gammaAlg c b h x) _

end Closure

theorem GBlocks.gradeSumM {Y : Type} [Fintype Y] [DecidableEq Y] (b : Bool) :
    ∀ (w : List (Bool × (Fin (fineCount d b) → Matrix Y Y ℂ))) (F : CutNum c b → Matrix (Fin c.k × Y) (Fin c.k × Y) ℂ),
      (∀ g, GBlocks c (F g)) → ∀ γ, GBlocks c (SymPlGH.Paper.Section15Steps.gradeSumM (cutΓ c b) w F γ)
  | [], _, hF, γ => hF γ
  | l :: w, F, hF, γ =>
    GBlocks.gradeSumM b w _ (fun g => GBlocks.sum _ fun h _ =>
      (GBlocks.sum _ fun x _ => GBlocks.kron (cutΓ_mem_gammaAlg c b h x) _).mul (hF _)) γ

theorem numPartsOn_gblocks (b : Bool) (L : List FineLetter) (γ : CutNum c b) : GBlocks c (numPartsOn c b L γ) :=
  GBlocks.gradeSumM b _ _ (fun g => by split_ifs; exacts [GBlocks.one, GBlocks.zero]) γ

end Gamma

section Juxt

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d) (b : Bool)

/-- **A map of the numbered string `B` carried across the string `A`**, letter by letter. -/
def carryA : (A : List FineLetter) → {B : List FineLetter} →
    Matrix (Fin c.k × stringWire d B) (Fin c.k × stringWire d B) ℂ →
      Matrix (Fin c.k × stringWire d (A ++ B)) (Fin c.k × stringWire d (A ++ B)) ℂ
  | [], _, M => M
  | l :: A, _, M => carryAcross (letterPnOn c l) (carryA A M)

/-- **A map of the numbered string `A` beside the string `B`.** -/
def liftB (A B : List FineLetter) (M : Matrix (Fin c.k × stringWire d A) (Fin c.k × stringWire d A) ℂ) :
    Matrix (Fin c.k × stringWire d (A ++ B)) (Fin c.k × stringWire d (A ++ B)) ℂ :=
  Matrix.of fun p q => M (p.1, (stringAppendEquiv d A B p.2).1) (q.1, (stringAppendEquiv d A B q.2).1) *
    (if (stringAppendEquiv d A B p.2).2 = (stringAppendEquiv d A B q.2).2 then 1 else 0)

/-- A map of the numbered tail carried across a letter, as a map of the numbered string. -/
abbrev carryC (l : FineLetter) {L : List FineLetter} (M : Matrix (Fin c.k × stringWire d L) (Fin c.k × stringWire d L) ℂ) :
    Matrix (Fin c.k × stringWire d (l :: L)) (Fin c.k × stringWire d (l :: L)) ℂ :=
  carryAcross (letterPnOn c l) M

/-- A map of the numbered letter beside the tail, as a map of the numbered string. -/
abbrev liftC (l : FineLetter) (L : List FineLetter)
    (M : Matrix (Fin c.k × fineWire d l.1) (Fin c.k × fineWire d l.1) ℂ) :
    Matrix (Fin c.k × stringWire d (l :: L)) (Fin c.k × stringWire d (l :: L)) ℂ :=
  liftTail M

theorem carryC_mul (l : FineLetter) {L : List FineLetter}
    (M N : Matrix (Fin c.k × stringWire d L) (Fin c.k × stringWire d L) ℂ) :
    carryC c l (M * N) = carryC c l M * carryC c l N :=
  carryAcross_mul (letterPnOn_unitary c l).2 M N

theorem carryC_add (l : FineLetter) {L : List FineLetter}
    (M N : Matrix (Fin c.k × stringWire d L) (Fin c.k × stringWire d L) ℂ) :
    carryC c l (M + N) = carryC c l M + carryC c l N :=
  carryAcross_add M N

theorem carryC_sum (l : FineLetter) {L : List FineLetter} {ι : Type} (s : Finset ι)
    (M : ι → Matrix (Fin c.k × stringWire d L) (Fin c.k × stringWire d L) ℂ) :
    carryC c l (∑ i ∈ s, M i) = ∑ i ∈ s, carryC c l (M i) :=
  carryAcross_sum s M

theorem numPartsOn_cons_sideC (du : Bool) (L : List FineLetter) (γ : CutNum c b) :
    numPartsOn c b ((b, du) :: L) γ = ∑ h, carryC c (b, du) (numPartsOn c b L (if du then γ + h else γ - h)) *
      liftC c (b, du) L (letterTheta c b du h) :=
  numPartsOn_cons_side c b du L γ

theorem numPartsOn_cons_otherC (l : FineLetter) (hl : l.1 ≠ b) (L : List FineLetter) (γ : CutNum c b) :
    numPartsOn c b (l :: L) γ = carryC c l (numPartsOn c b L γ) :=
  numPartsOn_cons_other c b l hl L γ

/-- A map of the numbered juxtaposition `A B` carried across a letter, as a map of the numbered `(l A) B`. -/
abbrev carryCA (l : FineLetter) (A B : List FineLetter)
    (M : Matrix (Fin c.k × stringWire d (A ++ B)) (Fin c.k × stringWire d (A ++ B)) ℂ) :
    Matrix (Fin c.k × stringWire d ((l :: A) ++ B)) (Fin c.k × stringWire d ((l :: A) ++ B)) ℂ :=
  carryAcross (letterPnOn c l) M

/-- A map of the numbered letter beside `A B`, as a map of the numbered `(l A) B`. -/
abbrev liftCA (l : FineLetter) (A B : List FineLetter)
    (M : Matrix (Fin c.k × fineWire d l.1) (Fin c.k × fineWire d l.1) ℂ) :
    Matrix (Fin c.k × stringWire d ((l :: A) ++ B)) (Fin c.k × stringWire d ((l :: A) ++ B)) ℂ :=
  liftTail M

theorem carryCA_mul (l : FineLetter) (A B : List FineLetter)
    (M N : Matrix (Fin c.k × stringWire d (A ++ B)) (Fin c.k × stringWire d (A ++ B)) ℂ) :
    carryCA c l A B (M * N) = carryCA c l A B M * carryCA c l A B N :=
  carryAcross_mul (letterPnOn_unitary c l).2 M N

theorem carryCA_sum (l : FineLetter) (A B : List FineLetter) {ι : Type} (s : Finset ι)
    (M : ι → Matrix (Fin c.k × stringWire d (A ++ B)) (Fin c.k × stringWire d (A ++ B)) ℂ) :
    carryCA c l A B (∑ i ∈ s, M i) = ∑ i ∈ s, carryCA c l A B (M i) :=
  carryAcross_sum s M

theorem numPartsOn_cons_sideCA (du : Bool) (A B : List FineLetter) (γ : CutNum c b) :
    numPartsOn c b ((b, du) :: A ++ B) γ =
      ∑ h, carryCA c (b, du) A B (numPartsOn c b (A ++ B) (if du then γ + h else γ - h)) *
        liftCA c (b, du) A B (letterTheta c b du h) :=
  numPartsOn_cons_side c b du (A ++ B) γ

theorem numPartsOn_cons_otherCA (l : FineLetter) (hl : l.1 ≠ b) (A B : List FineLetter) (γ : CutNum c b) :
    numPartsOn c b (l :: A ++ B) γ = carryCA c l A B (numPartsOn c b (A ++ B) γ) :=
  numPartsOn_cons_other c b l hl (A ++ B) γ

theorem stringAppendEquiv_cons_fst (l : FineLetter) (A B : List FineLetter) (z : fineWire d l.1)
    (t : stringWire d (A ++ B)) :
    (stringAppendEquiv d (l :: A) B (z, t)).1 = ((z, (stringAppendEquiv d A B t).1) : stringWire d (l :: A)) := rfl

theorem stringAppendEquiv_cons_snd (l : FineLetter) (A B : List FineLetter) (z : fineWire d l.1)
    (t : stringWire d (A ++ B)) :
    (stringAppendEquiv d (l :: A) B (z, t)).2 = (stringAppendEquiv d A B t).2 := rfl

theorem carryA_mul (A : List FineLetter) {B : List FineLetter}
    (M N : Matrix (Fin c.k × stringWire d B) (Fin c.k × stringWire d B) ℂ) :
    carryA c A (M * N) = carryA c A M * carryA c A N := by
  induction A with
  | nil => rfl
  | cons l A ih =>
    simp only [carryA, ih, carryAcross_mul (letterPnOn_unitary c l).2]
    rfl

theorem carryA_add (A : List FineLetter) {B : List FineLetter}
    (M N : Matrix (Fin c.k × stringWire d B) (Fin c.k × stringWire d B) ℂ) :
    carryA c A (M + N) = carryA c A M + carryA c A N := by
  induction A with
  | nil => rfl
  | cons l A ih =>
    simp only [carryA, ih, carryAcross_add]
    rfl

theorem carryA_zero (A : List FineLetter) {B : List FineLetter} :
    carryA c A (0 : Matrix (Fin c.k × stringWire d B) (Fin c.k × stringWire d B) ℂ) = 0 := by
  induction A with
  | nil => rfl
  | cons l A ih =>
    simp only [carryA, ih, carryAcross_zero]
    rfl

theorem carryA_one (A : List FineLetter) {B : List FineLetter} :
    carryA c A (1 : Matrix (Fin c.k × stringWire d B) (Fin c.k × stringWire d B) ℂ) = 1 := by
  induction A with
  | nil => rfl
  | cons l A ih =>
    simp only [carryA, ih, carryAcross_one (letterPnOn_unitary c l).1]
    rfl

theorem carryA_sum (A : List FineLetter) {B : List FineLetter} {ι : Type} (s : Finset ι)
    (M : ι → Matrix (Fin c.k × stringWire d B) (Fin c.k × stringWire d B) ℂ) :
    carryA c A (∑ i ∈ s, M i) = ∑ i ∈ s, carryA c A (M i) := by
  induction A with
  | nil => rfl
  | cons l A ih =>
    simp only [carryA, ih, carryAcross_sum]
    rfl

theorem carryA_conjTranspose (A : List FineLetter) {B : List FineLetter}
    (M : Matrix (Fin c.k × stringWire d B) (Fin c.k × stringWire d B) ℂ) :
    (carryA c A M)ᴴ = carryA c A Mᴴ := by
  induction A with
  | nil => rfl
  | cons l A ih =>
    show (carryAcross (letterPnOn c l) (carryA c A M))ᴴ = carryAcross (letterPnOn c l) (carryA c A Mᴴ)
    rw [carryAcross_conjTranspose, ih]

theorem GBlocks.carryA (A : List FineLetter) {B : List FineLetter}
    {M : Matrix (Fin c.k × stringWire d B) (Fin c.k × stringWire d B) ℂ} (hM : GBlocks c M) :
    GBlocks c (carryA c A M) := by
  induction A with
  | nil => exact hM
  | cons l A ih => exact GBlocks.carry l ih

theorem liftB_mul (A B : List FineLetter) (M N : Matrix (Fin c.k × stringWire d A) (Fin c.k × stringWire d A) ℂ) :
    liftB c A B (M * N) = liftB c A B M * liftB c A B N := by
  ext p q
  simp only [liftB, Matrix.of_apply, Matrix.mul_apply]
  rw [← (Equiv.prodCongr (Equiv.refl (Fin c.k)) (stringAppendEquiv d A B)).symm.sum_comp]
  simp only [Fintype.sum_prod_type, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm,
    Equiv.coe_refl, Prod.map, id, Equiv.apply_symm_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (stringAppendEquiv d A B p.2).2]
  · simp only [if_true]
    by_cases h : (stringAppendEquiv d A B p.2).2 = (stringAppendEquiv d A B q.2).2
    · simp [h]
    · simp [h]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem liftB_one (A B : List FineLetter) :
    liftB c A B (1 : Matrix (Fin c.k × stringWire d A) (Fin c.k × stringWire d A) ℂ) = 1 := by
  ext ⟨k, t⟩ ⟨k', t'⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := (stringAppendEquiv d A B).symm.surjective t
  obtain ⟨⟨a', b'⟩, rfl⟩ := (stringAppendEquiv d A B).symm.surjective t'
  simp only [liftB, Matrix.of_apply, Equiv.apply_symm_apply, Matrix.one_apply, Prod.mk.injEq,
    (stringAppendEquiv d A B).symm.injective.eq_iff]
  by_cases h1 : k = k' <;> by_cases h2 : a = a' <;> by_cases h3 : b = b' <;> simp [h1, h2, h3]

theorem liftB_add (A B : List FineLetter) (M N : Matrix (Fin c.k × stringWire d A) (Fin c.k × stringWire d A) ℂ) :
    liftB c A B (M + N) = liftB c A B M + liftB c A B N := by
  ext p q; simp only [liftB, Matrix.of_apply, Matrix.add_apply]; ring

theorem liftB_zero (A B : List FineLetter) :
    liftB c A B (0 : Matrix (Fin c.k × stringWire d A) (Fin c.k × stringWire d A) ℂ) = 0 := by
  ext p q; simp [liftB]

theorem liftB_sum (A B : List FineLetter) {ι : Type} (s : Finset ι)
    (M : ι → Matrix (Fin c.k × stringWire d A) (Fin c.k × stringWire d A) ℂ) :
    liftB c A B (∑ i ∈ s, M i) = ∑ i ∈ s, liftB c A B (M i) := by
  ext p q; simp [liftB, Matrix.sum_apply, Finset.sum_mul]

theorem liftB_conjTranspose (A B : List FineLetter)
    (M : Matrix (Fin c.k × stringWire d A) (Fin c.k × stringWire d A) ℂ) :
    (liftB c A B M)ᴴ = liftB c A B Mᴴ := by
  ext p q
  simp only [liftB, Matrix.of_apply, Matrix.conjTranspose_apply, star_mul']
  by_cases h : (stringAppendEquiv d A B p.2).2 = (stringAppendEquiv d A B q.2).2
  · simp [h]
  · simp [h, Ne.symm h]

theorem liftB_cons_carry (l : FineLetter) (A B : List FineLetter)
    (M : Matrix (Fin c.k × stringWire d A) (Fin c.k × stringWire d A) ℂ) :
    liftB c (l :: A) B (carryC c l M) = carryCA c l A B (liftB c A B M) := by
  ext ⟨k₁, z, t⟩ ⟨k₂, z', t'⟩
  show carryAcross (letterPnOn c l) M (k₁, (z, (stringAppendEquiv d A B t).1))
      (k₂, (z', (stringAppendEquiv d A B t').1)) *
      (if (stringAppendEquiv d A B t).2 = (stringAppendEquiv d A B t').2 then 1 else 0) =
    carryAcross (letterPnOn c l) (liftB c A B M) (k₁, (z, t)) (k₂, (z', t'))
  rw [carryAcross_apply, carryAcross_apply]
  simp only [liftB, Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun k₃ _ => Finset.sum_congr rfl fun k₄ _ => ?_
  ring

theorem liftB_cons_lift (l : FineLetter) (A B : List FineLetter)
    (M : Matrix (Fin c.k × fineWire d l.1) (Fin c.k × fineWire d l.1) ℂ) :
    liftB c (l :: A) B (liftC c l A M) = liftCA c l A B M := by
  ext ⟨k₁, z, t⟩ ⟨k₂, z', t'⟩
  show (liftTail M : Matrix (Fin c.k × (fineWire d l.1 × stringWire d A)) _ ℂ) (k₁, (z, (stringAppendEquiv d A B t).1))
      (k₂, (z', (stringAppendEquiv d A B t').1)) *
      (if (stringAppendEquiv d A B t).2 = (stringAppendEquiv d A B t').2 then 1 else 0) =
    (liftTail M : Matrix (Fin c.k × (fineWire d l.1 × stringWire d (A ++ B))) _ ℂ) (k₁, (z, t)) (k₂, (z', t'))
  obtain ⟨⟨a, b⟩, rfl⟩ := (stringAppendEquiv d A B).symm.surjective t
  obtain ⟨⟨a', b'⟩, rfl⟩ := (stringAppendEquiv d A B).symm.surjective t'
  simp only [liftY, Matrix.of_apply, Equiv.apply_symm_apply, Matrix.one_apply, Prod.mk.injEq,
    (stringAppendEquiv d A B).symm.injective.eq_iff]
  by_cases h2 : a = a' <;> by_cases h3 : b = b' <;> simp [h2, h3]

theorem liftB_nil_ind {ι : Type} [DecidableEq ι] (B : List FineLetter) (g g₀ : ι) :
    liftB c [] B (if g = g₀ then (1 : Matrix (Fin c.k × stringWire d []) (Fin c.k × stringWire d []) ℂ) else 0) =
      if g = g₀ then 1 else 0 := by
  split_ifs
  · exact liftB_one c [] B
  · exact liftB_zero c [] B

/-- **Cut by the projection of the component, the numbered part of total grade zero is `p ⊗ P`** for the projection
`P` of the side. -/
theorem cutPk_numPartsOn_zero (L : List FineLetter) :
    cutPk c L * numPartsOn c b L 0 = (c.V * c.Vᴴ) ⊗ₖ sideZeroProj d b L := by
  have h := congrArg (fun M => (c.V ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) * M *
    (c.Vᴴ ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ))) (numPartsOn_compress c b L)
  simp only at h
  have hN := numPartsOn_cutParts c b L
  have eL : (c.V ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) * compressY c.V (numPartsOn c b L 0) *
      (c.Vᴴ ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) = cutPk c L * numPartsOn c b L 0 := by
    unfold compressY
    have e1 : (c.V ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *
        (c.Vᴴ ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) = cutPk c L := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    calc (c.V ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *
          ((c.Vᴴ ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) * numPartsOn c b L 0 *
            (c.V ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ))) *
          (c.Vᴴ ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ))
        = cutPk c L * numPartsOn c b L 0 * cutPk c L := by rw [← e1]; simp only [Matrix.mul_assoc]
      _ = cutPk c L * numPartsOn c b L 0 := by
          rw [Matrix.mul_assoc, ← hN.comm, ← Matrix.mul_assoc, cutPk_idem]
  rw [eL] at h
  rw [h, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

/-- **The projection of the component, carried across a string.** -/
theorem carryA_kron (A : List FineLetter) {B : List FineLetter}
    (M : Matrix (stringWire d B) (stringWire d B) ℂ) :
    carryA c A ((c.V * c.Vᴴ) ⊗ₖ M) =
      (c.V * c.Vᴴ) ⊗ₖ (((1 : Matrix (stringWire d A) (stringWire d A) ℂ) ⊗ₖ M).submatrix
        (stringAppendEquiv d A B) (stringAppendEquiv d A B)) := by
  induction A with
  | nil =>
    ext ⟨k, t⟩ ⟨k', t'⟩
    show (c.V * c.Vᴴ) k k' * M t t' = (c.V * c.Vᴴ) k k' * ((1 : Matrix Unit Unit ℂ) () () * M t t')
    simp
  | cons l A ih =>
    show carryAcross (letterPnOn c l) (carryA c A ((c.V * c.Vᴴ) ⊗ₖ M)) = _
    rw [ih, carryAcross_kron, (letterShiftAt_all c l.1 l.2).passV]
    ext ⟨k, z, t⟩ ⟨k', z', t'⟩
    show ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ)) (k, z) (k', z') *
        (((1 : Matrix (stringWire d A) (stringWire d A) ℂ) ⊗ₖ M).submatrix (stringAppendEquiv d A B)
          (stringAppendEquiv d A B)) t t' =
      (c.V * c.Vᴴ) k k' * (((1 : Matrix (fineWire d l.1 × stringWire d A) (fineWire d l.1 × stringWire d A) ℂ) ⊗ₖ M)
        ((z, (stringAppendEquiv d A B t).1), (stringAppendEquiv d A B t).2)
        ((z', (stringAppendEquiv d A B t').1), (stringAppendEquiv d A B t').2))
    simp only [kroneckerMap_apply, Matrix.submatrix_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : z = z' <;> by_cases h2 : (stringAppendEquiv d A B t).1 = (stringAppendEquiv d A B t').1 <;>
      simp [h1, h2]

/-- **A map of the first string beside the projection of the component.** -/
theorem liftB_kron (A B : List FineLetter) (M : Matrix (stringWire d A) (stringWire d A) ℂ) :
    liftB c A B ((c.V * c.Vᴴ) ⊗ₖ M) =
      (c.V * c.Vᴴ) ⊗ₖ ((M ⊗ₖ (1 : Matrix (stringWire d B) (stringWire d B) ℂ)).submatrix
        (stringAppendEquiv d A B) (stringAppendEquiv d A B)) := by
  ext ⟨k, t⟩ ⟨k', t'⟩
  simp only [liftB, Matrix.of_apply, kroneckerMap_apply, Matrix.submatrix_apply, Matrix.one_apply]
  ring

theorem liftB_cutPk (A B : List FineLetter) : liftB c A B (cutPk c A) = cutPk c (A ++ B) := by
  rw [cutPk, liftB_kron]
  congr 1
  ext t t'
  simp only [Matrix.submatrix_apply, Matrix.one_kronecker_one, Matrix.one_apply,
    (stringAppendEquiv d A B).injective.eq_iff]

theorem carryA_cutPk (A B : List FineLetter) : carryA c A (cutPk c B) = cutPk c (A ++ B) := by
  rw [cutPk, carryA_kron]
  congr 1
  ext t t'
  simp only [Matrix.submatrix_apply, Matrix.one_kronecker_one, Matrix.one_apply,
    (stringAppendEquiv d A B).injective.eq_iff]

/-- **The numbered parts of a juxtaposition**: the parts of the second string carried across the first, times the
parts of the first string beside the second. -/
theorem shift_sub (du : Bool) {G : Type} [AddCommGroup G] (γ α h : G) :
    (if du then γ + h else γ - h) - (if du then α + h else α - h) = γ - α := by
  cases du <;> simp <;> abel

theorem numPartsOn_append : ∀ (A B : List FineLetter) (γ : CutNum c b),
    numPartsOn c b (A ++ B) γ = ∑ α, carryA c A (numPartsOn c b B (γ - α)) * liftB c A B (numPartsOn c b A α)
  | [], B, γ => by
    have e : ∀ α : CutNum c b, numPartsOn c b [] α = if α = 0 then 1 else 0 := fun α => rfl
    simp only [e, liftB_nil_ind, mul_ite, Matrix.mul_one, Matrix.mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, sub_zero]
    rfl
  | (b', du) :: A, B, γ => by
    have hcA : ∀ M : Matrix (Fin c.k × stringWire d B) (Fin c.k × stringWire d B) ℂ,
        carryA c ((b', du) :: A) M = carryCA c (b', du) A B (carryA c A M) := fun M => rfl
    by_cases hb : b' = b
    · subst b'
      have key : ∀ α, liftB c ((b, du) :: A) B (numPartsOn c b ((b, du) :: A) α) =
          ∑ h, carryCA c (b, du) A B (liftB c A B (numPartsOn c b A (if du then α + h else α - h))) *
            liftCA c (b, du) A B (letterTheta c b du h) := by
        intro α
        rw [numPartsOn_cons_sideC, liftB_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [liftB_mul, liftB_cons_carry, liftB_cons_lift]
      simp only [hcA, key, Matrix.mul_sum]
      rw [numPartsOn_cons_sideCA]
      calc ∑ h, carryCA c (b, du) A B (numPartsOn c b (A ++ B) (if du then γ + h else γ - h)) *
            liftCA c (b, du) A B (letterTheta c b du h)
          = ∑ h, ∑ α, carryCA c (b, du) A B (carryA c A (numPartsOn c b B
              ((if du then γ + h else γ - h) - (if du then α + h else α - h)))) *
              (carryCA c (b, du) A B (liftB c A B (numPartsOn c b A (if du then α + h else α - h))) *
                liftCA c (b, du) A B (letterTheta c b du h)) := by
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [numPartsOn_append A B, carryCA_sum, Finset.sum_mul]
            refine (Fintype.sum_equiv (if du then Equiv.addRight h else Equiv.subRight h) _ _ fun α => ?_).symm
            cases du
            · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.subRight_apply]
              rw [carryCA_mul, Matrix.mul_assoc]
            · simp only [↓reduceIte, Equiv.coe_addRight]
              rw [carryCA_mul, Matrix.mul_assoc]
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun h _ => ?_
            rw [shift_sub]
    · simp only [hcA]
      rw [numPartsOn_cons_otherCA c b (b', du) hb A B γ, numPartsOn_append A B γ, carryCA_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [carryCA_mul, numPartsOn_cons_otherC c b (b', du) hb A α, liftB_cons_carry]

theorem liftB_numPartsOn_cons_side (du : Bool) (A B : List FineLetter) (α : CutNum c b) :
    liftB c ((b, du) :: A) B (numPartsOn c b ((b, du) :: A) α) =
      ∑ h, carryCA c (b, du) A B (liftB c A B (numPartsOn c b A (if du then α + h else α - h))) *
        liftCA c (b, du) A B (letterTheta c b du h) := by
  rw [numPartsOn_cons_sideC, liftB_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [liftB_mul, liftB_cons_carry, liftB_cons_lift]

theorem cutPk_cons_append (l : FineLetter) (A B : List FineLetter) :
    cutPk c ((l :: A) ++ B) = carryCA c l A B (cutPk c (A ++ B)) := (carry_cutPkOn c l (A ++ B)).symm

/-- **The parts of the first string commute with the parts of the second carried across it**, on the component, for
every map of the second string with blocks in `Γ` that commutes with the projection of the component. -/
theorem liftB_carryA_comm : ∀ (A B : List FineLetter) (α : CutNum c b)
    (M : Matrix (Fin c.k × stringWire d B) (Fin c.k × stringWire d B) ℂ), GBlocks c M →
    cutPk c B * M = M * cutPk c B →
    cutPk c (A ++ B) * (liftB c A B (numPartsOn c b A α) * carryA c A M) =
      cutPk c (A ++ B) * (carryA c A M * liftB c A B (numPartsOn c b A α))
  | [], B, α, M, _, _ => by
    have e : numPartsOn c b [] α = if α = 0 then 1 else 0 := rfl
    rw [e, liftB_nil_ind]
    split_ifs <;> simp
  | (b', du) :: A, B, α, M, hM, hME => by
    have hcA : carryA c ((b', du) :: A) M = carryCA c (b', du) A B (carryA c A M) := rfl
    have hE0M : cutPk c (A ++ B) * carryA c A M = carryA c A M * cutPk c (A ++ B) := by
      rw [← carryA_cutPk, ← carryA_mul, hME, carryA_mul]
    by_cases hb : b' = b
    · subst b'
      have hNs : ∀ g, cutPk c (A ++ B) * liftB c A B (numPartsOn c b A g) =
          liftB c A B (numPartsOn c b A g) * cutPk c (A ++ B) := fun g => by
        rw [← liftB_cutPk, ← liftB_mul, (numPartsOn_cutParts c b A).comm, liftB_mul]
      have hCE : carryAcross (letterPn c b du) (cutPk c (A ++ B)) = liftTail (cutP₁ c b) := by
        rw [cutPk, carryAcross_kron, (letterShiftAt_all c b du).passV]
      have cross : ∀ (g' : Unit) (h : CutNum c b),
          (liftTail (cutP₁ c b) : Matrix (Fin c.k × (fineWire d b × stringWire d (A ++ B)))
            (Fin c.k × (fineWire d b × stringWire d (A ++ B))) ℂ) *
            (carryAcross (letterPn c b du) ((fun _ : Unit => carryA c A M) g') * liftTail (letterTheta c b du h)) =
          liftTail (cutP₁ c b) * (liftTail (letterTheta c b du h) *
            carryAcross (letterPn c b du) ((fun _ : Unit => carryA c A M) g')) := fun _ h =>
        RightBlocksOn.carry_comm ((GBlocks.carryA c A hM).rightBlocksOn (b, du) h)
      have key := comm_cons (Ns := fun g => liftB c A B (numPartsOn c b A g)) (No := fun _ : Unit => carryA c A M)
        (Θ := letterTheta c b du) (letterPn_unitary c b du).2 (cutP₁_idem c b) hCE hNs (fun _ => hE0M)
        (fun g _ => liftB_carryA_comm A B g M hM hME) cross (fun γ h => if du then γ + h else γ - h) α ()
      rw [liftB_numPartsOn_cons_side, hcA, cutPk_cons_append]
      have e1 : carryCA c (b, du) A B (cutPk c (A ++ B)) = liftTail (cutP₁ c b) := hCE
      rw [e1]
      exact key
    · have hX : liftB c ((b', du) :: A) B (numPartsOn c b ((b', du) :: A) α) =
          carryCA c (b', du) A B (liftB c A B (numPartsOn c b A α)) := by
        rw [numPartsOn_cons_otherC c b (b', du) hb A α, liftB_cons_carry]
      rw [hX, hcA, cutPk_cons_append, ← carryCA_mul, ← carryCA_mul, ← carryCA_mul, ← carryCA_mul,
        liftB_carryA_comm A B α M hM hME]

end Juxt

section Ring

variable {R : Type} [Ring R] {ι : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup ι]

/-- **The product of the two parts of grade zero below the part of the juxtaposition**, in the algebra of a
component: the sum `Σ_α Y(-α) X(α)` cut by `E` fixes `E X(0) Y(0)`, for two families of cut parts that commute on `E`. -/
theorem cut_parts_product (E : R) (hE : E * E = E) (Xf Yf : ι → R) (hX : ∀ a, E * Xf a = Xf a * E)
    (hY : ∀ a, E * Yf a = Yf a * E) (oX : ∀ a a', E * (Xf a * Xf a') = if a = a' then E * Xf a else 0)
    (oY : ∀ a a', E * (Yf a * Yf a') = if a = a' then E * Yf a else 0)
    (cXY : ∀ a a', E * (Xf a * Yf a') = E * (Yf a' * Xf a)) :
    (E * ∑ α, Yf (0 - α) * Xf α) * (E * (Xf 0 * Yf 0)) = E * (Xf 0 * Yf 0) := by
  have term : ∀ α, E * (Yf (0 - α) * Xf α) * (E * (Xf 0 * Yf 0)) =
      if α = 0 then E * (Xf 0 * Yf 0) else 0 := by
    intro α
    have e1 : E * (Yf (0 - α) * Xf α) * (E * (Xf 0 * Yf 0)) = Yf (0 - α) * (E * (Xf α * Xf 0)) * Yf 0 := by
      calc E * (Yf (0 - α) * Xf α) * (E * (Xf 0 * Yf 0))
          = E * Yf (0 - α) * (Xf α * E) * Xf 0 * Yf 0 := by simp only [mul_assoc]
        _ = Yf (0 - α) * (E * E) * Xf α * Xf 0 * Yf 0 := by
            rw [← hX, hY]; simp only [mul_assoc]
        _ = _ := by rw [hE]; simp only [mul_assoc]
    rw [e1, oX]
    split_ifs with h
    · subst h
      calc Yf (0 - 0) * (E * Xf 0) * Yf 0 = (E * (Yf 0 * Xf 0)) * Yf 0 := by
            rw [sub_zero, ← mul_assoc (Yf 0) E, ← hY]; simp only [mul_assoc]
        _ = (E * (Xf 0 * Yf 0)) * Yf 0 := by rw [cXY]
        _ = Xf 0 * (E * (Yf 0 * Yf 0)) := by rw [← mul_assoc E, hX]; simp only [mul_assoc]
        _ = _ := by rw [oY, if_pos rfl, ← mul_assoc, ← hX, mul_assoc]
    · rw [mul_zero, zero_mul]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl (fun α _ => term α), Finset.sum_ite_eq']
  simp

end Ring

section Append

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

theorem kron_cutP_cancel (c : FineCut d) {Y : Type} [Fintype Y] [DecidableEq Y] {A B : Matrix Y Y ℂ}
    (h : (c.V * c.Vᴴ) ⊗ₖ A = (c.V * c.Vᴴ) ⊗ₖ B) : A = B := by
  refine kron_one_cancel (cut_r_pos c) ?_
  have e : ∀ M : Matrix Y Y ℂ, (c.Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * ((c.V * c.Vᴴ) ⊗ₖ M) * (c.V ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (1 : Matrix (Fin c.r) (Fin c.r) ℂ) ⊗ₖ M := fun M => by
    have h1 : c.Vᴴ * (c.V * c.Vᴴ) * c.V = 1 := by
      rw [← Matrix.mul_assoc, c.hV.iso, Matrix.one_mul, c.hV.iso]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, h1]
  rw [← e, ← e, h]

theorem kron_submatrix_split {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {W : Type}
    [Fintype W] [DecidableEq W] (e : W ≃ A × B) (P : Matrix A A ℂ) (Q : Matrix B B ℂ) :
    (P ⊗ₖ Q).submatrix e e = (P ⊗ₖ (1 : Matrix B B ℂ)).submatrix e e * ((1 : Matrix A A ℂ) ⊗ₖ Q).submatrix e e := by
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **The part of grade zero of a juxtaposition contains the product of the parts** (Lemma 15.29), for the
projection of each side: `P_{A B} (P_A ⊗ P_B) = P_A ⊗ P_B`. -/
theorem sideZeroProj_append_mul (b : Bool) (A B : List FineLetter) :
    sideZeroProj d b (A ++ B) * (sideZeroProj d b A ⊗ₖ sideZeroProj d b B).submatrix
        (stringAppendEquiv d A B) (stringAppendEquiv d A B) =
      (sideZeroProj d b A ⊗ₖ sideZeroProj d b B).submatrix (stringAppendEquiv d A B) (stringAppendEquiv d A B) := by
  obtain ⟨c⟩ := FineCut.nonempty d
  set E := cutPk c (A ++ B)
  set Xf : CutNum c b → _ := fun a => liftB c A B (numPartsOn c b A a)
  set Yf : CutNum c b → _ := fun a => carryA c A (numPartsOn c b B a)
  have hNA := numPartsOn_cutParts c b A
  have hNB := numPartsOn_cutParts c b B
  have liftE : ∀ M, E * liftB c A B M = liftB c A B (cutPk c A * M) := fun M => by
    rw [liftB_mul, liftB_cutPk]
  have liftE' : ∀ M, liftB c A B M * E = liftB c A B (M * cutPk c A) := fun M => by
    rw [liftB_mul, liftB_cutPk]
  have carryE : ∀ M, E * carryA c A M = carryA c A (cutPk c B * M) := fun M => by
    rw [carryA_mul, carryA_cutPk]
  have carryE' : ∀ M, carryA c A M * E = carryA c A (M * cutPk c B) := fun M => by
    rw [carryA_mul, carryA_cutPk]
  have hE : E * E = E := cutPk_idem c (A ++ B)
  have hX : ∀ a, E * Xf a = Xf a * E := fun a => by simp only [Xf, liftE, liftE', hNA.comm]
  have hY : ∀ a, E * Yf a = Yf a * E := fun a => by simp only [Yf, carryE, carryE', hNB.comm]
  have oX : ∀ a a', E * (Xf a * Xf a') = if a = a' then E * Xf a else 0 := fun a a' => by
    simp only [Xf, ← liftB_mul, liftE, hNA.orth]
    split_ifs
    · rfl
    · exact liftB_zero c A B
  have oY : ∀ a a', E * (Yf a * Yf a') = if a = a' then E * Yf a else 0 := fun a a' => by
    simp only [Yf, ← carryA_mul, carryE, hNB.orth]
    split_ifs
    · rfl
    · exact carryA_zero c A
  have cXY : ∀ a a', E * (Xf a * Yf a') = E * (Yf a' * Xf a) := fun a a' =>
    liftB_carryA_comm c b A B a (numPartsOn c b B a') (numPartsOn_gblocks b B a') (hNB.comm a')
  have hQ : (c.V * c.Vᴴ) ⊗ₖ (sideZeroProj d b A ⊗ₖ sideZeroProj d b B).submatrix
      (stringAppendEquiv d A B) (stringAppendEquiv d A B) = E * (Xf 0 * Yf 0) := by
    rw [kron_submatrix_split, ← cutP_idem c, Matrix.mul_kronecker_mul, ← liftB_kron, ← carryA_kron,
      ← cutPk_numPartsOn_zero c b A, ← cutPk_numPartsOn_zero c b B, ← liftE, ← carryE]
    simp only [Xf, Yf]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (liftB c A B (numPartsOn c b A 0)) E, ← hX 0]
    simp only [Xf]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hE, Matrix.mul_assoc]
  have hP : (c.V * c.Vᴴ) ⊗ₖ sideZeroProj d b (A ++ B) = E * ∑ α, Yf (0 - α) * Xf α := by
    rw [← cutPk_numPartsOn_zero c b (A ++ B), numPartsOn_append c b A B 0]
  refine kron_cutP_cancel d c ?_
  rw [show (c.V * c.Vᴴ) ⊗ₖ (sideZeroProj d b (A ++ B) * (sideZeroProj d b A ⊗ₖ sideZeroProj d b B).submatrix
      (stringAppendEquiv d A B) (stringAppendEquiv d A B)) = ((c.V * c.Vᴴ) ⊗ₖ sideZeroProj d b (A ++ B)) *
      ((c.V * c.Vᴴ) ⊗ₖ (sideZeroProj d b A ⊗ₖ sideZeroProj d b B).submatrix
        (stringAppendEquiv d A B) (stringAppendEquiv d A B)) from by
    rw [← Matrix.mul_kronecker_mul, cutP_idem], hP, hQ]
  exact cut_parts_product E hE Xf Yf hX hY oX oY cXY

end Append


end SymPlGH.Paper.Section15Steps

module

public import SymPlGH.Evaluation.Ordinary.Record.PinchAll

/-!
# The even structural roles are passed

Lemma 17.19 (the palette contains COPY, its unit and
counit). In physical coordinates the coupons of the root, the copy and the counit are the unit, the COPY and
the counit of the strand (`physRole_root`, `physRole_copy`, `physRole_counit`), so every projection
passing the generated maps passes them; the roles are passed once the odd, line and exchange roles
are (`rolesPass_of_odd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix

section Generic

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  {ρ : CompiledRoles T N W} {dim : Fin T.letters → ℕ} {n : ℕ} (cc : ClassCoords ρ (𝕜 := ℂ) dim n)
  (U : Fin n → Fin n → ℂ) (wt : LineLetter N → Fin n → ℂ)

/-- Entrywise formula for the presented root role. -/
theorem presentedRole_root_apply (i : WordIdx dim ((CompiledRole.output ρ.words .root).map ρ.letter)) (u : Unit) :
    presentedRole cc U wt .root i u = ∑ C, wv cc [CompiledLetter.even] [C] i := by
  simp only [presentedRole, ketBra, Finset.univ_unique, Finset.sum_singleton, star_one, mul_one]
  exact Finset.sum_apply _ _ _

/-- The class product vector of the strand letter. -/
theorem wv_even_apply (C : Fin n) (a : Fin (dim (ρ.letter CompiledLetter.even))) :
    wv cc [CompiledLetter.even] [C] (a, ()) = cc.sort .even C a :=
  (wordVec_cons cc CompiledLetter.even [] [] [C] a ()).trans (mul_one _)

/-- Entrywise formula for the presented counit role. -/
theorem presentedRole_counit_apply (u : Unit)
    (i : WordIdx dim ((CompiledRole.input (W := W) .counit).map ρ.letter)) :
    presentedRole cc U wt .counit u i = ∑ C, star (wv cc [CompiledLetter.even] [C] i) := by
  simp only [presentedRole, ketBra, one_mul]

/-- Entrywise formula for the presented copy role. -/
theorem presentedRole_copy_apply
    (o : WordIdx dim ((CompiledRole.output ρ.words .copy).map ρ.letter))
    (i : WordIdx dim ((CompiledRole.input (W := W) .copy).map ρ.letter)) :
    presentedRole cc U wt .copy o i =
      ∑ C, wv cc [CompiledLetter.even, CompiledLetter.even] [C, C] o * star (wv cc [CompiledLetter.even] [C] i) := by
  simp only [presentedRole, ketBra]

/-- The class product vector of two strand letters of the same class. -/
theorem wv_even_even_apply (C : Fin n) (a b : Fin (dim (ρ.letter CompiledLetter.even))) :
    wv cc [CompiledLetter.even, CompiledLetter.even] [C, C] (a, (b, ())) =
      cc.sort .even C a * cc.sort .even C b := by
  show wordVec cc [CompiledLetter.even, CompiledLetter.even] [ρ.letter .even, ρ.letter .even] [C, C] (a, (b, ())) = _
  rw [wordVec_cons]
  show letterVec cc .even [C, C] a * wordVec cc [CompiledLetter.even] [ρ.letter .even] [C] (b, ()) = _
  rw [wordVec_cons]
  show cc.sort .even C a * (cc.sort .even C b * 1) = _
  rw [mul_one]

/-- Each conjugate row of the identity sums to `1`. -/
theorem sum_star_one_row {m : ℕ} (i : Fin m) : ∑ C, star ((1 : Matrix (Fin m) (Fin m) ℂ) i C) = 1 := by
  simp [Matrix.one_apply]

/-- The entries of the counit through the class coordinates. -/
theorem counit_entry {m : ℕ} (i : Fin m) (u v : Unit) :
    ((unitMatrix (n := m))ᴴ * ofEquiv (Equiv.prodUnique (Fin m) Unit)) u (i, v) = 1 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [Matrix.conjTranspose_apply, ofEquiv_apply, unitMatrix]
  · intro b _ hb
    simp [Matrix.conjTranspose_apply, ofEquiv_apply, unitMatrix, Ne.symm hb, hb]
  · simp

/-- The entries of the copy through the class coordinates. -/
theorem copy_entry {m : ℕ} (z₁ z₂ w : Fin m) (u v : Unit) :
    (ofEquiv ((Equiv.refl (Fin m)).prodCongr (Equiv.prodUnique (Fin m) Unit).symm) *
        (SymPlGH.Evaluation.Frames.copyMatrix (Fin m) * ofEquiv (Equiv.prodUnique (Fin m) Unit)))
      (z₁, (z₂, u)) (w, v) =
      ∑ C, (1 : Matrix (Fin m) (Fin m) ℂ) z₁ C * (1 : Matrix (Fin m) (Fin m) ℂ) z₂ C *
        star ((1 : Matrix (Fin m) (Fin m) ℂ) w C) := by
  rw [ofEquiv_mul, mul_ofEquiv]
  simp only [Matrix.submatrix_apply, id, Equiv.prodCongr_symm, Equiv.symm_symm, Equiv.prodCongr_apply,
    Prod.map, Equiv.refl_symm, Equiv.refl_apply, Equiv.prodUnique_apply,
    SymPlGH.Evaluation.Frames.copyMatrix, Matrix.one_apply, apply_ite star, star_one, star_zero]
  rw [Finset.sum_eq_single w]
  · by_cases h1 : z₁ = w <;> by_cases h2 : z₂ = w <;> simp [h1, h2]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

end Generic

variable {q : ℕ} (P : Presentation q)
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {N r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-- **The physical coupon of a role**: its presented matrix read on code words. -/
def physRole (k : CompiledRole N (LineLetter N)) :
    Matrix (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (ofListW (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((CompiledRole.output (singleLine N) k).map ⇑(compiledLetterIdx N))))
      (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (ofListW (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((CompiledRole.input k).map ⇑(compiledLetterIdx N)))) ℂ :=
  (presentedRole (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (liftU P P.field.complexEmbedding P.field.complexEmbedding Lf 1) (liftWt (N := N) P P.field.complexEmbedding P.field.complexEmbedding Lf (fun _ => 1)) k).submatrix
    (wordEquivW (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((CompiledRole.output (singleLine N) k).map ⇑(compiledLetterIdx N))).symm
    (wordEquivW (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((CompiledRole.input k).map ⇑(compiledLetterIdx N))).symm

/-- **The physical coupons of the roles other than the blocks are passed by `E`**, stated on the
roles themselves. -/
def RolesPassPhys (E : Matrix (Fin Lf.order × Fin Lf.order) (Fin Lf.order × Fin Lf.order) ℂ) : Prop :=
  ∀ k : CompiledRole N (LineLetter N), (∀ w, k ≠ .block w) → Palette.RoleParity k →
    ProjPasses (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) E (physRole P Lf hdiag scale frt hr₀ hrh₀ hW₀ k)

/-- A role is passed when its physical form is. -/
theorem rolesPass_of_phys {E : Matrix (Fin Lf.order × Fin Lf.order) (Fin Lf.order × Fin Lf.order) ℂ}
    (h : RolesPassPhys P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) E) : RolesPass P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) E := by
  intro k hk hp
  have key : ∀ k' : CompiledRole N (LineLetter N), k' = k →
      ProjPasses (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) E (physRole P Lf hdiag scale frt hr₀ hrh₀ hW₀ k') := by
    rintro k' rfl; exact h k' hk hp
  exact key _ ((compiledRoleIdx N).symm_apply_apply k)

/-- **The physical coupon of the root is the unit of the strand.** -/
theorem physRole_root :
    physRole P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) .root =
      Matrix.of fun z _ => strandRootVal P Lf hdiag scale frt hr₀ hrh₀ hW₀ ((compiledLetterIdx N).symm (compiledLetterIdx N .even)) z := by
  ext z u
  refine (presentedRole_root_apply (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (liftU P P.field.complexEmbedding P.field.complexEmbedding Lf 1) (liftWt (N := N) P P.field.complexEmbedding P.field.complexEmbedding Lf (fun _ => 1)) _ u).trans ?_
  refine Finset.sum_congr rfl fun C _ => ?_
  exact (wv_even_apply (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) C _).trans (congrArg _ (Equiv.apply_symm_apply _ _))


/-- The root role is passed by the code projection. -/
theorem projPasses_root {E : Matrix (Fin Lf.order × Fin Lf.order) (Fin Lf.order × Fin Lf.order) ℂ}
    (hgen : ∀ {X Y : Word Unit} {g : Matrix (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) Y) (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) X) ℂ},
      g ∈ (codeAlphabet (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))).homSpan X Y → ProjPasses (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) E g) :
    ProjPasses (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) E (physRole P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) .root) :=
  (congrArg (ProjPasses (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) E) (physRole_root P Lf hdiag scale frt hr₀ hrh₀ hW₀)).mpr
    (hgen (rootCol_mem P Lf hdiag scale frt hr₀ hrh₀ hW₀ _ ((compiledLetterIdx N).symm_apply_apply _)))

/-- The counit row of the strand beside the empty word is generated. -/
theorem counitRow_mem : ∀ a' : CompiledLetter N, a' = .even →
    (Matrix.of fun (_ : Unit) z => ∑ C, star (physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ a' C
        (z : cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (.tensor (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ a') .empty)).1)) ∈
      (codeAlphabet (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))).homSpan (.tensor (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ a') .empty) .empty := by
  rintro a' rfl
  have e : (Matrix.of fun (_ : Unit) z => ∑ C, star (physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) .even C
        (z : cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (.tensor (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) .even) .empty)).1)) =
      (unitMatrix (n := Lf.order))ᴴ * ofEquiv (Equiv.prodUnique (Fin Lf.order) Unit) := by
    ext u ⟨i, v⟩
    exact (sum_star_one_row i).trans (counit_entry i u v).symm
  rw [e]
  exact counitCol_mem Lf hdiag frt

/-- **The physical coupon of the counit is the counit of the strand.** -/
theorem physRole_counit :
    physRole P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) .counit =
      Matrix.of fun (_ : Unit) z => ∑ C, star (physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ ((compiledLetterIdx N).symm (compiledLetterIdx N .even)) C z.1) := by
  ext u z
  refine (presentedRole_counit_apply (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (liftU P P.field.complexEmbedding P.field.complexEmbedding Lf 1) (liftWt (N := N) P P.field.complexEmbedding P.field.complexEmbedding Lf (fun _ => 1)) u _).trans ?_
  refine Finset.sum_congr rfl fun C _ => ?_
  exact congrArg star ((wv_even_apply (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) C _).trans (congrArg _ (Equiv.apply_symm_apply _ _)))

/-- The counit role is passed by the code projection. -/
theorem projPasses_counit {E : Matrix (Fin Lf.order × Fin Lf.order) (Fin Lf.order × Fin Lf.order) ℂ}
    (hgen : ∀ {X Y : Word Unit} {g : Matrix (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) Y) (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) X) ℂ},
      g ∈ (codeAlphabet (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))).homSpan X Y → ProjPasses (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) E g) :
    ProjPasses (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) E (physRole P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) .counit) :=
  (congrArg (ProjPasses (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) E) (physRole_counit P Lf hdiag scale frt hr₀ hrh₀ hW₀)).mpr
    (hgen (counitRow_mem P Lf hdiag scale frt hr₀ hrh₀ hW₀ _ ((compiledLetterIdx N).symm_apply_apply _)))


/-- The copy of the strand between the words beside the empty word is generated. -/
theorem copyMat_mem : ∀ a' : CompiledLetter N, a' = .even →
    (Matrix.of fun (z : cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (.tensor (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ a')
        (.tensor (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ a') .empty)))
        (w : cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (.tensor (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ a') .empty)) =>
        ∑ C, physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ a' C z.1 * physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ a' C z.2.1 *
          star (physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ a' C w.1)) ∈
      (codeAlphabet (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))).homSpan (.tensor (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ a') .empty)
        (.tensor (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ a')
          (.tensor (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ a') .empty)) := by
  rintro a' rfl
  have e : (Matrix.of fun (z : cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (.tensor (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) .even)
        (.tensor (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) .even) .empty)))
        (w : cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (.tensor (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) .even) .empty)) =>
        ∑ C, physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) .even C z.1 *
          physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) .even C z.2.1 *
          star (physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) .even C w.1)) =
      ofEquiv ((Equiv.refl (Fin Lf.order)).prodCongr (Equiv.prodUnique (Fin Lf.order) Unit).symm) *
        (SymPlGH.Evaluation.Frames.copyMatrix (Fin Lf.order) * ofEquiv (Equiv.prodUnique (Fin Lf.order) Unit)) := by
    ext ⟨z₁, ⟨z₂, u⟩⟩ ⟨w, v⟩
    exact (copy_entry z₁ z₂ w u v).symm
  rw [e]
  exact (codeAlphabet (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))).comp_mem
    ((codeAlphabet (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))).comp_mem ((codeAlphabet (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))).unitR_mem (.letter ()))
      ((codeAlphabet (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))).gen_mem (Sum.inl StructuralGen.copy)))
    ((codeAlphabet (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))).ofEquiv_mem_prod ((codeAlphabet (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))).ofEquiv_refl_mem (.letter ()))
      ((codeAlphabet (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))).ofEquiv_mem_symm ((codeAlphabet (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))).unitR_mem (.letter ()))))

/-- **The physical coupon of the copy is the copy of the strand.** -/
theorem physRole_copy :
    physRole P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) .copy =
      Matrix.of fun z w => ∑ C, physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ ((compiledLetterIdx N).symm (compiledLetterIdx N .even)) C z.1 *
        physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ ((compiledLetterIdx N).symm (compiledLetterIdx N .even)) C z.2.1 *
        star (physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ ((compiledLetterIdx N).symm (compiledLetterIdx N .even)) C w.1) := by
  ext z w
  refine (presentedRole_copy_apply (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (liftU P P.field.complexEmbedding P.field.complexEmbedding Lf 1) (liftWt (N := N) P P.field.complexEmbedding P.field.complexEmbedding Lf (fun _ => 1)) _ _).trans ?_
  refine Finset.sum_congr rfl fun C _ => ?_
  exact congrArg₂ (fun a b => a * b)
    ((wv_even_even_apply (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) C _ _).trans (congrArg₂ (fun a b => a * b)
      (congrArg _ (Equiv.apply_symm_apply _ _)) (congrArg _ (Equiv.apply_symm_apply _ _))))
    (congrArg star ((wv_even_apply (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) C _).trans (congrArg _ (Equiv.apply_symm_apply _ _))))

/-- The copy role is passed by the code projection. -/
theorem projPasses_copy {E : Matrix (Fin Lf.order × Fin Lf.order) (Fin Lf.order × Fin Lf.order) ℂ}
    (hgen : ∀ {X Y : Word Unit} {g : Matrix (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) Y) (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) X) ℂ},
      g ∈ (codeAlphabet (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))).homSpan X Y → ProjPasses (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) E g) :
    ProjPasses (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) E (physRole P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) .copy) :=
  (congrArg (ProjPasses (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) E) (physRole_copy P Lf hdiag scale frt hr₀ hrh₀ hW₀)).mpr
    (hgen (copyMat_mem P Lf hdiag scale frt hr₀ hrh₀ hW₀ _ ((compiledLetterIdx N).symm_apply_apply _)))


/-- **The physical coupons of the odd, line and exchange roles are passed by `E`** (Lemma 17.19):
every role of correct parity other than the root, the copy, the counit
and the blocks. -/
def RolesPassOdd (E : Matrix (Fin Lf.order × Fin Lf.order) (Fin Lf.order × Fin Lf.order) ℂ) : Prop :=
  ∀ k : CompiledRole N (LineLetter N), k ≠ .root → k ≠ .copy → k ≠ .counit → (∀ w, k ≠ .block w) →
    Palette.RoleParity k →
    ProjPasses (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) E (physRole P Lf hdiag scale frt hr₀ hrh₀ hW₀ k)

/-- **The roles are passed** once the odd, line and exchange roles are: the root, the copy and the
counit are generated maps of the strand. -/
theorem rolesPass_of_odd {E : Matrix (Fin Lf.order × Fin Lf.order) (Fin Lf.order × Fin Lf.order) ℂ}
    (hgen : ∀ {X Y : Word Unit} {g : Matrix (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) Y) (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) X) ℂ},
      g ∈ (codeAlphabet (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))).homSpan X Y → ProjPasses (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) E g)
    (h : RolesPassOdd P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) E) : RolesPass P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) E := by
  refine rolesPass_of_phys P Lf hdiag scale frt hr₀ hrh₀ hW₀ fun k hk hp => ?_
  by_cases h1 : k = .root
  · subst h1; exact projPasses_root P Lf hdiag scale frt hr₀ hrh₀ hW₀ hgen
  by_cases h2 : k = .copy
  · subst h2; exact projPasses_copy P Lf hdiag scale frt hr₀ hrh₀ hW₀ hgen
  by_cases h3 : k = .counit
  · subst h3; exact projPasses_counit P Lf hdiag scale frt hr₀ hrh₀ hW₀ hgen
  exact h k h1 h2 h3 hk hp

end SymPlGH.Evaluation.Ordinary.TypedRecord

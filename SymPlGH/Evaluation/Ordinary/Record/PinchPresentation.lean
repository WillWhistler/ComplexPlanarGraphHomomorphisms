module

public import SymPlGH.Evaluation.Ordinary.Record.PhysValue
public import SymPlGH.Evaluation.Structural.PointFlip

/-!
# The code-natural presentation of the value

See Lemma 17.9. In physical coordinates the value of a nonempty walk is a core `D_c` applied to the
product of the field states of its consumed lines (`lineState`), in consumption order: `D_c` is the
rest of the compiled expression with single-line blocks (`value_compiledExpr_split`), read on words
of the code alphabet (`physOfW`), after the root state is inserted beside the lines. A projection
`E` (the code projection or the aggregate probe) passes `D_c` when it passes the physical coupons of
the roles other than the blocks (`RolesPass`), the generated maps, and is natural for the passage
of the pair past every word (`pinchPresentation_nonempty`).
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
open scoped Kronecker

section Generic

variable {n : ℕ} {D : TriangleData n} {PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
  {E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}

/-- **A reading of a word as an equal word is passed by every projection.** -/
theorem projPasses_ofEquiv_cast {X Y : Word Unit} (h : X = Y) :
    ProjPasses D PK E (ofEquiv (Equiv.cast (congrArg (cI D PK) h))) := by
  subst h
  have : ofEquiv (Equiv.cast (congrArg (cI D PK) (rfl : X = X))) = (1 : Matrix (cI D PK X) (cI D PK X) ℂ) := by
    ext a b
    simp only [ofEquiv_apply, Matrix.one_apply, Equiv.cast_refl, Equiv.refl_apply]
    split_ifs <;> simp_all
  rw [this]
  exact projPasses_one X

/-- Casting the right factor of a tensor index. -/
theorem cast_tensor_right {X Y Y' : Word Unit} (h : Y = Y') (a : cI D PK X) (b : cI D PK Y) :
    Equiv.cast (congrArg (cI D PK) (congrArg (Word.tensor X) h)) (a, b) =
      (a, Equiv.cast (congrArg (cI D PK) h) b) := by
  subst h; rfl

/-- Each column of the identity sums to `1`. -/
theorem sum_one_col {n : ℕ} (i : Fin n) : ∑ C, (1 : Matrix (Fin n) (Fin n) ℂ) i C = 1 := by
  simp [Matrix.one_apply]

/-- Every entry of the reindexed unit column is `1`. -/
theorem unit_col {n : ℕ} (i : Fin n) (u v : Unit) :
    ((ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ * unitMatrix (n := n)) (i, u) v = 1 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [Matrix.conjTranspose_apply, ofEquiv_apply, unitMatrix]
  · intro b _ hb
    simp [Matrix.conjTranspose_apply, ofEquiv_apply, unitMatrix, Ne.symm hb, hb]
  · simp

end Generic

variable {q : ℕ} (P : Presentation q)
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {N r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-- The word of a line letter in physical coordinates. -/
abbrev physLineWord (ℓ : LineLetter N) : Word Unit :=
  physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field (compiledLetterIdx N (CompiledLetter.ofLine ℓ))

/-- **The field state of a line letter** in physical coordinates. -/
def physLineState (ℓ : LineLetter N) :
    cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))
      (physLineWord P Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ) → ℂ :=
  physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ ((compiledLetterIdx N).symm (compiledLetterIdx N (CompiledLetter.ofLine ℓ)))
    ⟨0, Lf.order_pos⟩

/-- The word of a list of lines is the physical word of its letters. -/
theorem lineWord_phys : ∀ l : List (LineLetter N),
    lineWord (physLineWord P Lf hdiag scale frt hr₀ hrh₀ hW₀) l =
      ofListW (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((l.map CompiledLetter.ofLine).map (compiledLetterIdx N))
  | [] => rfl
  | _ :: l => congrArg (Word.tensor _) (lineWord_phys l)

/-- **The product vector of the lines is the product of their field states.** -/
theorem wordVec_lines : ∀ (l : List (LineLetter N))
    (i : WordIdx (physDimP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((l.map CompiledLetter.ofLine).map (compiledLetterIdx N))),
    wordVec (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (l.map CompiledLetter.ofLine)
        ((l.map CompiledLetter.ofLine).map (compiledLetterIdx N)) [] i =
      lineState (triangleDataOfLift Lf hdiag) (codeAtomsOf (liftCodeModel Lf frt))
        (physLineState P Lf hdiag scale frt hr₀ hrh₀ hW₀) l
        (Equiv.cast (congrArg _ (lineWord_phys P Lf hdiag scale frt hr₀ hrh₀ hW₀ l).symm)
          (wordEquivW (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((l.map CompiledLetter.ofLine).map (compiledLetterIdx N)) i))
  | [], i => rfl
  | ℓ :: l, ⟨i, j⟩ => by
    have ih := wordVec_lines l j
    have hc := cast_tensor_right (D := triangleDataOfLift Lf hdiag)
      (PK := codePK (codeAtomsOf (liftCodeModel Lf frt)))
      (X := physLineWord P Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ)
      (lineWord_phys P Lf hdiag scale frt hr₀ hrh₀ hW₀ l).symm
      (wordLetterEquiv (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (compiledLetterIdx N (CompiledLetter.ofLine ℓ)) i)
      (wordEquivW (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((l.map CompiledLetter.ofLine).map (compiledLetterIdx N)) j)
    refine (wordVec_cons (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (CompiledLetter.ofLine ℓ)
      (l.map CompiledLetter.ofLine) ((l.map CompiledLetter.ofLine).map (compiledLetterIdx N)) [] i j).trans ?_
    have e2 : lineState (triangleDataOfLift Lf hdiag) (codeAtomsOf (liftCodeModel Lf frt))
        (physLineState P Lf hdiag scale frt hr₀ hrh₀ hW₀) (ℓ :: l)
        (Equiv.cast (congrArg _ (congrArg (Word.tensor _) (lineWord_phys P Lf hdiag scale frt hr₀ hrh₀ hW₀ l).symm))
          (wordLetterEquiv (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))
            (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (compiledLetterIdx N (CompiledLetter.ofLine ℓ)) i,
          wordEquivW (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))
            (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field)
            ((l.map CompiledLetter.ofLine).map (compiledLetterIdx N)) j)) =
        physLineState P Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ
          (wordLetterEquiv (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))
            (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (compiledLetterIdx N (CompiledLetter.ofLine ℓ)) i) *
        lineState (triangleDataOfLift Lf hdiag) (codeAtomsOf (liftCodeModel Lf frt))
          (physLineState P Lf hdiag scale frt hr₀ hrh₀ hW₀) l
          (Equiv.cast (congrArg _ (lineWord_phys P Lf hdiag scale frt hr₀ hrh₀ hW₀ l).symm)
            (wordEquivW (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))
              (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field)
              ((l.map CompiledLetter.ofLine).map (compiledLetterIdx N)) j)) := by
      rw [hc]; rfl
    refine Eq.trans ?_ e2.symm
    exact congrArg₂ (fun a b => a * b) rfl ih


section Vectors

variable {L : ExactFieldPresentation}

/-- A combination of product vectors read on words depends on the letters only through the word. -/
theorem vecOf_cast (cc : ClassCoords (lineRoles P.field N) (𝕜 := ℂ)
      (physDimP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) Lf.order)
    {x x' : List (Fin (lineTables P.field N).letters)} (h : x = x') (w : List (CompiledLetter N))
    {ι : Type} [Fintype ι] (F : ι → ℂ × List (Fin Lf.order))
    (z : cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))
      (ofListW (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) x)) :
    vecOf cc w F x ((wordEquivW (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) x).symm z) =
      vecOf cc w F x' ((wordEquivW (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) x').symm
        (Equiv.cast (congrArg (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))))
          (congrArg (ofListW (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field)) h)) z)) := by
  subst h; rfl

/-- The root value of the strand of a letter: `Σ_C` of its class vectors. -/
def strandRootVal (a' : CompiledLetter N)
    (z : cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))
      (.tensor (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ a') .empty)) : ℂ :=
  ∑ C, physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ a' C z.1

/-- **The root state is a generated state** (the unit of COPY). -/
theorem rootCol_mem : ∀ a' : CompiledLetter N, a' = .even →
    (Matrix.of fun z (_ : Unit) => strandRootVal P Lf hdiag scale frt hr₀ hrh₀ hW₀ a' z) ∈
      (codeAlphabet (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))).homSpan
        .empty (.tensor (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ a') .empty) := by
  rintro a' rfl
  have e : (Matrix.of fun z (_ : Unit) => strandRootVal P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) .even z) =
      (ofEquiv (Equiv.prodUnique (Fin Lf.order) Unit))ᴴ * unitMatrix (n := Lf.order) := by
    ext ⟨i, u⟩ v
    exact (sum_one_col i).trans (unit_col i u v).symm
  rw [e]
  exact (codeAlphabet _ _).comp_mem ((codeAlphabet _ _).gen_mem (Sum.inl StructuralGen.unit))
    ((codeAlphabet _ _).read_mem (.adjoint (.unitR (.letter ()))))

end Vectors

end SymPlGH.Evaluation.Ordinary.TypedRecord

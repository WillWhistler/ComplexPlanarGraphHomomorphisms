module

public import SymPlGH.Evaluation.Ordinary.Record.PinchPresentation

/-!
# The code-natural presentation of the value of a nonempty walk

See Lemma 17.9. The root state carried beside the
created lines is, in word coordinates, the product of the field states of the lines with the root
state of the strand (`vecOf_lines_root`). The core `D_c` is the rest of the compiled expression
read on words, after the reading of the letters as words, the splitting of the concatenation, the
insertion of the root state beside the lines, and the right unitor (`physCore`). A projection `E`
passing the generated maps, idempotent, natural for the passage of the pair past every word, and
passing the physical coupons of the roles of correct parity other than the blocks (`RolesPass`) passes `D_c`, and the
value of every nonempty walk is `D_c` applied to the field states of its consumed lines
(`pinchPresentation_nonempty`).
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

variable {q : ℕ} (P : Presentation q)
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {N r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-- **The root state beside the lines in word coordinates** is the product of the field states of
the lines with the root state of the strand. -/
theorem vecOf_lines_root (l : List (LineLetter N))
    (z : cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))
      (ofListW (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field)
        ((l.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N) ++ [compiledLetterIdx N .even]))) :
    vecOf (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (l.map CompiledLetter.ofLine ++ [.even])
        (fun C : Fin Lf.order => ((1 : ℂ), [C]))
        ((l.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N) ++ [compiledLetterIdx N .even])
        ((wordEquivW (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (((l.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)) ++ [compiledLetterIdx N .even])).symm z) =
      lineState (triangleDataOfLift Lf hdiag) (codeAtomsOf (liftCodeModel Lf frt))
          (physLineState P Lf hdiag scale frt hr₀ hrh₀ hW₀) l
          (Equiv.cast (congrArg _ (lineWord_phys P Lf hdiag scale frt hr₀ hrh₀ hW₀ l).symm)
            (appendEquivW (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((l.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)) [compiledLetterIdx N .even] z).1) *
        strandRootVal P Lf hdiag scale frt hr₀ hrh₀ hW₀ ((compiledLetterIdx N).symm (compiledLetterIdx N .even))
          (appendEquivW (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((l.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)) [compiledLetterIdx N .even] z).2 := by
  obtain ⟨i, rfl⟩ : ∃ i, z = wordEquivW (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (((l.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)) ++ [compiledLetterIdx N .even]) i :=
    ⟨_, (Equiv.apply_symm_apply _ z).symm⟩
  rw [Equiv.symm_apply_apply]
  have hz : appendEquivW (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((l.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)) [compiledLetterIdx N .even] (wordEquivW (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (((l.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)) ++ [compiledLetterIdx N .even]) i) =
      (wordEquivW (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((l.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)) (appendEquiv (physDimP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((l.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)) [compiledLetterIdx N .even] i).1,
        wordEquivW (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) [compiledLetterIdx N .even] (appendEquiv (physDimP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((l.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)) [compiledLetterIdx N .even] i).2) := by
    exact congrArg (fun t => (Equiv.prodCongr (wordEquivW (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((l.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)))
      (wordEquivW (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) [compiledLetterIdx N .even])) (appendEquiv (physDimP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((l.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)) [compiledLetterIdx N .even] t)) (Equiv.symm_apply_apply _ i)
  rw [hz]
  have hlen : ((l.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)).length = (l.map CompiledLetter.ofLine).length := by simp
  have hc : ([] : List (Fin Lf.order)).length = sortCount (l.map CompiledLetter.ofLine) := by
    rw [sortCount_lines]; rfl
  have hstep : ∀ C : Fin Lf.order,
      (1 : ℂ) * wordVec (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (l.map CompiledLetter.ofLine ++ [.even]) (((l.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)) ++ [compiledLetterIdx N .even]) ([] ++ [C]) i =
      wordVec (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (l.map CompiledLetter.ofLine) ((l.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)) [] (appendEquiv (physDimP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((l.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)) [compiledLetterIdx N .even] i).1 *
        (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field).sort .even C (appendEquiv (physDimP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((l.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)) [compiledLetterIdx N .even] i).2.1 := by
    intro C
    rw [one_mul]
    refine (wordVec_append (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (l.map CompiledLetter.ofLine) ((l.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)) [] [.even] [compiledLetterIdx N .even] [C] hlen hc i).trans ?_
    congr 1
    show wordVec (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) [CompiledLetter.even] (compiledLetterIdx N .even :: []) [C]
      ((appendEquiv (physDimP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((l.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)) [compiledLetterIdx N .even] i).2.1, (appendEquiv (physDimP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((l.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)) [compiledLetterIdx N .even] i).2.2) = _
    exact (wordVec_cons (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) CompiledLetter.even [] [] [C] _ _).trans (mul_one _)
  rw [show (fun C : Fin Lf.order => ((1 : ℂ), [C])) = (fun C => ((1 : ℂ), [] ++ [C])) from rfl]
  simp only [vecOf, hstep, ← Finset.mul_sum]
  rw [wordVec_lines P Lf hdiag scale frt hr₀ hrh₀ hW₀ l (appendEquiv (physDimP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((l.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)) [compiledLetterIdx N .even] i).1]
  rfl


/-- The matrix of an equivalence applied to a vector, at a point. -/
theorem ofEquiv_mulVec_at {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (v : α → ℂ) (y : β) : (ofEquiv e *ᵥ v) y = v (e.symm y) :=
  congrFun (ofEquiv_mulVec' e v) y

/-- A product of four matrices applied to a vector. -/
theorem mul_vec4 {α β γ δ ε : Type} [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
    (A : Matrix α β ℂ) (B : Matrix β γ ℂ) (C : Matrix γ δ ℂ) (D' : Matrix δ ε ℂ) (v : ε → ℂ) :
    (A * B * C * D') *ᵥ v = A *ᵥ (B *ᵥ (C *ᵥ (D' *ᵥ v))) := by
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- A Kronecker product with a unit column applied to a vector. -/
theorem kron_unitCol_mulVec {α α' β : Type} [Fintype α'] [DecidableEq α'] (A : Matrix α α' ℂ)
    (B : Matrix β Unit ℂ) (v : α' × Unit → ℂ) (a : α) (b : β) :
    ((A ⊗ₖ B) *ᵥ v) (a, b) = (A *ᵥ fun y => v (y, ())) a * B b () := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Finset.univ_unique, Finset.sum_singleton, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The word-read value applied to a vector, at a point. -/
theorem physOfW_mulVec_at {n m : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
    (τ : Fin m → Word Unit) {S : CouponSignature m}
    (mat : ∀ k, Matrix (WordIdx (physDimW D PK τ) (S.output k)) (WordIdx (physDimW D PK τ) (S.input k)) ℂ)
    {u v : List (Fin m)} (e : Expr S u v) (x : WordIdx (physDimW D PK τ) u → ℂ)
    (z : cI D PK (ofListW τ v)) :
    (physOfW D PK τ mat e *ᵥ fun y => x ((wordEquivW D PK τ u).symm y)) z =
      (Expr.value (physDimW D PK τ) mat e *ᵥ x) ((wordEquivW D PK τ v).symm z) := by
  simp only [Matrix.mulVec, dotProduct, physOfW, Matrix.submatrix_apply]
  exact Fintype.sum_equiv (wordEquivW D PK τ u).symm _ _ (fun _ => rfl)

/-- The splitting of the letters of the created lines and the root. -/
theorem map_lines_root (lc : List (LineLetter N)) :
    ((lc.map CompiledLetter.ofLine ++ [CompiledLetter.even]).map ⇑(compiledLetterIdx N)) = ((lc.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)) ++ [compiledLetterIdx N .even] := List.map_append

/-- The letters of the created lines and the root. -/
abbrev rootWord (lc : List (LineLetter N)) : List (Fin (lineTables P.field N).letters) :=
  (lc.map CompiledLetter.ofLine ++ [CompiledLetter.even]).map ⇑(compiledLetterIdx N)

/-- The reading of the letters of the created lines and the root as a concatenation. -/
abbrev rootM1 (lc : List (LineLetter N)) :
    Matrix (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (ofListW (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((lc.map CompiledLetter.ofLine ++ [CompiledLetter.even]).map ⇑(compiledLetterIdx N)))) (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (ofListW (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (((lc.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)) ++ [compiledLetterIdx N .even]))) ℂ :=
  ofEquiv (Equiv.cast (congrArg (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))) (congrArg (ofListW (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field)) (map_lines_root lc).symm)))

/-- The splitting of the concatenation. -/
abbrev rootM2 (lc : List (LineLetter N)) :
    Matrix (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (ofListW (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (((lc.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)) ++ [compiledLetterIdx N .even]))) (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (.tensor (ofListW (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((lc.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N))) (ofListW (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) [compiledLetterIdx N .even]))) ℂ :=
  ofEquiv (appendEquivW (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((lc.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)) [compiledLetterIdx N .even]).symm

/-- The lines read as letters beside the root state. -/
abbrev rootM3 (lc : List (LineLetter N)) :
    Matrix (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (.tensor (ofListW (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((lc.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N))) (ofListW (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) [compiledLetterIdx N .even]))) (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (.tensor (lineWord (physLineWord P Lf hdiag scale frt hr₀ hrh₀ hW₀) lc) .empty)) ℂ :=
  (ofEquiv (Equiv.cast (congrArg (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))) (lineWord_phys P Lf hdiag scale frt hr₀ hrh₀ hW₀ lc))) :
      Matrix (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (ofListW (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((lc.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)))) (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (lineWord (physLineWord P Lf hdiag scale frt hr₀ hrh₀ hW₀) lc)) ℂ) ⊗ₖ
    (Matrix.of fun z (_ : Unit) => strandRootVal P Lf hdiag scale frt hr₀ hrh₀ hW₀
      ((compiledLetterIdx N).symm (compiledLetterIdx N .even)) z :
      Matrix (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (ofListW (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) [compiledLetterIdx N .even])) (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) .empty) ℂ)

/-- The right unitor of the word of the lines. -/
abbrev rootM4 (lc : List (LineLetter N)) : Matrix (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (.tensor (lineWord (physLineWord P Lf hdiag scale frt hr₀ hrh₀ hW₀) lc) .empty)) (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (lineWord (physLineWord P Lf hdiag scale frt hr₀ hrh₀ hW₀) lc)) ℂ :=
  ofEquiv (Equiv.prodUnique (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (lineWord (physLineWord P Lf hdiag scale frt hr₀ hrh₀ hW₀) lc)) Unit).symm

/-- **The insertion of the root state beside the field states of the lines**, in word
coordinates. -/
def rootInsert (lc : List (LineLetter N)) :
    Matrix (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (ofListW (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((lc.map CompiledLetter.ofLine ++ [CompiledLetter.even]).map ⇑(compiledLetterIdx N)))) (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (lineWord (physLineWord P Lf hdiag scale frt hr₀ hrh₀ hW₀) lc)) ℂ :=
  rootM1 P Lf hdiag scale frt hr₀ hrh₀ hW₀ lc * rootM2 P Lf hdiag scale frt hr₀ hrh₀ hW₀ lc *
    rootM3 P Lf hdiag scale frt hr₀ hrh₀ hW₀ lc * rootM4 P Lf hdiag scale frt hr₀ hrh₀ hW₀ lc

/-- **The insertion of the root state applied to the field states of the lines** is the root state
carried beside the lines, in word coordinates. -/
theorem rootInsert_mulVec (lc : List (LineLetter N)) (z : cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (ofListW (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (rootWord P lc))) :
    (rootInsert P Lf hdiag scale frt hr₀ hrh₀ hW₀ lc *ᵥ
        lineState (triangleDataOfLift Lf hdiag) (codeAtomsOf (liftCodeModel Lf frt)) (physLineState P Lf hdiag scale frt hr₀ hrh₀ hW₀) lc) z =
      vecOf (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (lc.map CompiledLetter.ofLine ++ [.even]) (fun C : Fin Lf.order => ((1 : ℂ), [C])) (rootWord P lc)
        ((wordEquivW (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (rootWord P lc)).symm z) := by
  have hc := (vecOf_cast P Lf hdiag scale frt hr₀ hrh₀ hW₀ (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (x := rootWord P lc) (x' := ((lc.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)) ++ [compiledLetterIdx N .even])
    (map_lines_root lc) (lc.map CompiledLetter.ofLine ++ [.even]) (fun C : Fin Lf.order => ((1 : ℂ), [C])) z).symm
  rw [← hc]
  refine Eq.trans ?_ (vecOf_lines_root P Lf hdiag scale frt hr₀ hrh₀ hW₀ lc _).symm
  calc (rootInsert P Lf hdiag scale frt hr₀ hrh₀ hW₀ lc *ᵥ lineState (triangleDataOfLift Lf hdiag) (codeAtomsOf (liftCodeModel Lf frt)) (physLineState P Lf hdiag scale frt hr₀ hrh₀ hW₀) lc) z
      = (rootM1 P Lf hdiag scale frt hr₀ hrh₀ hW₀ lc *ᵥ (rootM2 P Lf hdiag scale frt hr₀ hrh₀ hW₀ lc *ᵥ (rootM3 P Lf hdiag scale frt hr₀ hrh₀ hW₀ lc *ᵥ (rootM4 P Lf hdiag scale frt hr₀ hrh₀ hW₀ lc *ᵥ
          lineState (triangleDataOfLift Lf hdiag) (codeAtomsOf (liftCodeModel Lf frt)) (physLineState P Lf hdiag scale frt hr₀ hrh₀ hW₀) lc)))) z :=
        congrFun (mul_vec4 _ _ _ _ _) z
    _ = (rootM2 P Lf hdiag scale frt hr₀ hrh₀ hW₀ lc *ᵥ (rootM3 P Lf hdiag scale frt hr₀ hrh₀ hW₀ lc *ᵥ (rootM4 P Lf hdiag scale frt hr₀ hrh₀ hW₀ lc *ᵥ
          lineState (triangleDataOfLift Lf hdiag) (codeAtomsOf (liftCodeModel Lf frt)) (physLineState P Lf hdiag scale frt hr₀ hrh₀ hW₀) lc))) _ := ofEquiv_mulVec_at _ _ _
    _ = (rootM3 P Lf hdiag scale frt hr₀ hrh₀ hW₀ lc *ᵥ (rootM4 P Lf hdiag scale frt hr₀ hrh₀ hW₀ lc *ᵥ lineState (triangleDataOfLift Lf hdiag) (codeAtomsOf (liftCodeModel Lf frt)) (physLineState P Lf hdiag scale frt hr₀ hrh₀ hW₀) lc)) _ :=
        ofEquiv_mulVec_at _ _ _
    _ = _ := kron_unitCol_mulVec _ _ _ _ _
    _ = _ := congrArg (fun t => t * _) ((ofEquiv_mulVec_at _ _ _).trans (ofEquiv_mulVec_at _ _ _))

/-- **The physical coupons of the roles of correct parity other than the blocks are passed by `E`**
(Lemma 17.19, the palette `P_+`, and Lemma 17.9): the named hypothesis of the presentation. -/
def RolesPass (E : Matrix (Fin Lf.order × Fin Lf.order) (Fin Lf.order × Fin Lf.order) ℂ) : Prop :=
  ∀ k : CompiledRole N (LineLetter N), (∀ w, k ≠ .block w) → Palette.RoleParity k →
    ProjPasses (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) E (physOfW (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (roleMatP P Lf hdiag scale frt hr₀ hrh₀ hW₀) (Expr.coupon (compiledRoleIdx N k)))

/-- **The code-natural presentation of the value of a nonempty walk** (Lemma 17.9). -/
theorem pinchPresentation_nonempty (hN : 0 < N) (hNe : Even N) (hper : ∀ x, Lf.rowPhase x ^ N = 1)
    (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
    (hcode : ∀ G : NonemptyConnectedPublicGraphInput,
      PlaneTreeCorrectOn (farOne G.val.val.val.edges)
        ((List.range G.val.val.val.vertices).map fun i => (false, i))
        G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G))
    {E : Matrix (Fin Lf.order × Fin Lf.order) (Fin Lf.order × Fin Lf.order) ℂ}
    (hgen : ∀ {X Y : Word Unit} {g : Matrix (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) Y) (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) X) ℂ},
      g ∈ (codeAlphabet (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))).homSpan X Y → ProjPasses (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) E g)
    (idem : E * E = E)
    (natE : ∀ W : Word Unit, NaturalLeft (codeAlphabet (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))) (codeCross (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))))
      (X := pair) (X' := pair) E W)
    (hroles : RolesPass P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) E)
    (G : NonemptyConnectedPublicGraphInput) (hne : (code G).2.1 ≠ []) :
    ∃ (Dc : Matrix (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) .empty)
        (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (lineWord (physLineWord P Lf hdiag scale frt hr₀ hrh₀ hW₀) (consumedLines hN (code G).2.1))) ℂ)
      (c : ℂ), c ≠ 0 ∧ ProjPasses (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) E Dc ∧
      P.field.complexEmbedding (value P G.val.val) =
        c * (Dc *ᵥ lineState (triangleDataOfLift Lf hdiag) (codeAtomsOf (liftCodeModel Lf frt)) (physLineState P Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (consumedLines hN (code G).2.1)) () := by
  have hc := hcode G
  have hv := validWalk_of_correct hc
  have hl := legsPaired_of_correct hc legsOne_fst_all
  have hcaps := capsClose_of_correct hc legsOne_fst_all
  have hm : 0 < (code G).2.1.length := List.length_pos_iff.mpr hne
  have hid := physValueIdentity P Lf hdiag scale frt hr₀ hrh₀ hW₀ hN hper code hcode G
  have hscal : compiledScalar hN (fun l => some l) (1 : P.field.K) (physSingle P Lf) (fun _ => 1) (code G) = 1 := by
    unfold compiledScalar
    dsimp only
    simp [hne]
  have hgroups : compiledExprOf (lineRoles P.field N) hN (fun l => some l) (code G) =
      compiledExpr (lineRoles P.field N)
        (compiledGroups hN (code G).2.1 (singleLine N) (code G).2.2 (consumedLines hN (code G).2.1)) := by
    unfold compiledExprOf compiledGroupsOf
    simp [hne, lineRoles]
  have hflat : (consumedLines hN (code G).2.1).flatMap (singleLine N) = consumedLines hN (code G).2.1 := by
    induction (consumedLines hN (code G).2.1) with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, ih]; rfl
  obtain ⟨eR, huses, hval⟩ := value_compiledExpr_split (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (roleMatP P Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (phys_role_laws P Lf hdiag scale frt hr₀ hrh₀ hW₀) hN hNe hv hl hm (code G).2.2
    (consumedLines hN (code G).2.1) (by rw [show (lineRoles P.field N).words = singleLine N from rfl, hflat]) hcaps
  beta_reduce at hid
  rw [hscal, map_one, one_mul, hgroups] at hid
  replace hid := hid.trans hval
  generalize hlc : (consumedLines hN (code G).2.1).flatMap (lineRoles P.field N).words = lc at eR huses hid
  have hlc' : lc = consumedLines hN (code G).2.1 := hlc.symm.trans hflat
  rw [← hlc']
  refine ⟨(physOfW (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (roleMatP P Lf hdiag scale frt hr₀ hrh₀ hW₀) eR : Matrix (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) .empty) (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (ofListW (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((lc.map CompiledLetter.ofLine ++ [CompiledLetter.even]).map ⇑(compiledLetterIdx N)))) ℂ) *
      rootInsert P Lf hdiag scale frt hr₀ hrh₀ hW₀ lc, 1, one_ne_zero, ?_, ?_⟩
  · have hP := projPasses_physOfW (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (roleMatP P Lf hdiag scale frt hr₀ hrh₀ hW₀) _ hgen idem natE
      (fun c ⟨k, hk, hkc⟩ => hkc ▸ hroles k hk.1 hk.2) eR huses
    have h1 := projPasses_ofEquiv_cast (D := (triangleDataOfLift Lf hdiag)) (PK := (codePK (codeAtomsOf (liftCodeModel Lf frt)))) (E := E)
      (congrArg (ofListW (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field)) (map_lines_root lc).symm)
    have h2 := hgen ((codeAlphabet (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))).ofEquiv_mem_symm (appendEquivW_mem (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field)
      ((lc.map CompiledLetter.ofLine).map ⇑(compiledLetterIdx N)) [compiledLetterIdx N .even]))
    have h3 := (projPasses_ofEquiv_cast (D := (triangleDataOfLift Lf hdiag)) (PK := (codePK (codeAtomsOf (liftCodeModel Lf frt)))) (E := E)
      (lineWord_phys P Lf hdiag scale frt hr₀ hrh₀ hW₀ lc)).kron
      (hgen (rootCol_mem P Lf hdiag scale frt hr₀ hrh₀ hW₀ _ ((compiledLetterIdx N).symm_apply_apply _)))
      idem (natE _)
    have h4 := hgen ((codeAlphabet (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))).ofEquiv_mem_symm ((codeAlphabet (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))).unitR_mem
      (lineWord (physLineWord P Lf hdiag scale frt hr₀ hrh₀ hW₀) lc)))
    exact (h4.comp (h3.comp (h2.comp h1))).comp hP
  · refine hid.trans ?_
    refine Eq.trans ?_ (one_mul _).symm
    refine (physOfW_mulVec_at (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (roleMatP P Lf hdiag scale frt hr₀ hrh₀ hW₀) eR _ ()).symm.trans ?_
    refine Eq.trans ?_ (congrFun (Matrix.mulVec_mulVec _ _ _) ())
    exact congrArg (fun v => (physOfW (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (physTau Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (roleMatP P Lf hdiag scale frt hr₀ hrh₀ hW₀) eR *ᵥ v) ())
      (funext fun z => (rootInsert_mulVec P Lf hdiag scale frt hr₀ hrh₀ hW₀ lc z).symm)

end SymPlGH.Evaluation.Ordinary.TypedRecord

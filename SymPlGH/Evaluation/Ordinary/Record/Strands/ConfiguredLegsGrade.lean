module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ConfiguredLegs

/-!
# The configured data with code legs read by the grade projectors at the counit and the plain roles

Lemma 17.27: the
tags of the record are grade and centre data.

The configured family `cfgFamily ρ roleOf Φ σL P Pg` reads the guarded roles other than the counit between the
projectors `P` of the tags of their ports, and the counit and the plain roles with the grade projectors `Pg` of the
tags of their sort inputs. When the tags are finer than the grades the two families differ. The roles read by the
grade projectors (`isGradeRole`: the counit and the plain roles) and their coupon atoms (`gradeAtom`) are read
between `Pg` alone, the other atoms between `P` alone (`cfgFamily_two`). The configured data with code legs
`cfgKindG` configure the coupons of the counit and of the plain roles by the grade controlled projectors `Qg` and every
other atom as `cfgKind` does with the controlled projectors `Qc`; their fibre family at the points of the tags is the
family configured by the two families of projectors (`cfgKindG_cfgFamily`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Matrix LabelProp Strand SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
  SymPlGH.Evaluation.Ordinary CodeLegs SymPlGH.OrderedCoordinateMatrix
open scoped BigOperators Kronecker

namespace Ribbon

section Roles

variable {N : ℕ} {W : Type}

/-- **The counit among the compiled roles.** -/
def isCounitRole : CompiledRole N W → Bool
  | .counit => true
  | _ => false

/-- **The roles read by the grade projectors at their sort inputs**: the counit and the plain roles. -/
def isGradeRole (k : CompiledRole N W) : Bool := isCounitRole k || isPlain k

end Roles

section Two

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σL : Fin T.letters → Lt)

/-- **The atoms read by the grade projectors**: the coupons of the counit and of the plain roles. -/
def gradeAtom (a : RefAtom (withReaders T.signature)) : Bool :=
  Fin.addCases (motive := fun _ => Bool) (fun c => isGradeRole (roleOf c)) (fun _ => false) a.1

variable (P P' Pg Pg' : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ)

/-- At the coupon of the counit or of a plain role the projectors of the input readers do not read the projectors of
the tags. -/
theorem inProj_grade (c : Fin T.signature.coupons) (hk : isGradeRole (roleOf c) = true) (r : TagRefs) :
    inProj roleOf Φ σL P Pg (Fin.castAdd T.letters c, r) = inProj roleOf Φ σL P' Pg (Fin.castAdd T.letters c, r) := by
  simp only [inProj, Fin.addCases_left]
  revert hk
  cases roleOf c <;> intro hk <;> first | rfl | simp [isGradeRole, isCounitRole, isPlain] at hk

/-- At the coupon of the counit or of a plain role the projectors of the output readers do not read the projectors of
the tags. -/
theorem outProj_grade (c : Fin T.signature.coupons) (hk : isGradeRole (roleOf c) = true) (r : TagRefs) :
    outProj ρ roleOf Φ σL P Pg (Fin.castAdd T.letters c, r) =
      outProj ρ roleOf Φ σL P' Pg (Fin.castAdd T.letters c, r) := by
  simp only [outProj, Fin.addCases_left]
  revert hk
  cases roleOf c <;> intro hk <;> first | rfl | simp [isGradeRole, isCounitRole, isPlain] at hk

/-- At the coupon of a role other than the counit and the plain roles the projectors of the input readers do not read
the grade projectors. -/
theorem inProj_notGrade (c : Fin T.signature.coupons) (hk : isGradeRole (roleOf c) = false) (r : TagRefs) :
    inProj roleOf Φ σL P Pg (Fin.castAdd T.letters c, r) = inProj roleOf Φ σL P Pg' (Fin.castAdd T.letters c, r) := by
  simp only [inProj, Fin.addCases_left]
  revert hk
  cases roleOf c <;> intro hk <;> first | rfl | simp [isGradeRole, isCounitRole, isPlain] at hk

/-- The projectors of the output readers of a coupon never read the grade projectors: the counit has no output. -/
theorem outProj_gradeFree (c : Fin T.signature.coupons) (r : TagRefs) :
    outProj ρ roleOf Φ σL P Pg (Fin.castAdd T.letters c, r) =
      outProj ρ roleOf Φ σL P Pg' (Fin.castAdd T.letters c, r) := by
  simp only [outProj, Fin.addCases_left]
  cases roleOf c <;> rfl

/-- **The family configured by two families of projectors** is read by the grade projectors alone at the coupons of
the counit and of the plain roles, and by the projectors of the tags alone at every other atom. -/
theorem cfgFamily_two
    (Ψ : ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
      Matrix (Φ.Idx (ofList σL ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList σL ((withReaders T.signature).input a.1)) b c) ℂ)
    (a : RefAtom (withReaders T.signature)) :
    cfgFamily ρ roleOf Φ σL P Pg Ψ a =
      if gradeAtom roleOf a then cfgFamily ρ roleOf Φ σL Pg Pg Ψ a else cfgFamily ρ roleOf Φ σL P P Ψ a := by
  obtain ⟨i, r⟩ := a
  cases i using Fin.addCases with
  | left c =>
    simp only [gradeAtom, Fin.addCases_left]
    by_cases hk : isGradeRole (roleOf c) = true
    · rw [ite_eq_left hk]
      funext b c'
      simp only [cfgFamily, projFamily]
      rw [inProj_grade roleOf Φ σL P Pg Pg c hk r, outProj_grade ρ roleOf Φ σL P Pg Pg c hk r]
    · have hk' : isGradeRole (roleOf c) = false := by simpa using hk
      rw [ite_eq_right hk]
      funext b c'
      simp only [cfgFamily, projFamily]
      rw [inProj_notGrade roleOf Φ σL P Pg P c hk' r, outProj_gradeFree ρ roleOf Φ σL P Pg P c r]
  | right x =>
    simp only [gradeAtom, Fin.addCases_right, Bool.false_eq_true, ↓reduceIte]
    rw [cfgFamily_reader, cfgFamily_reader]

end Two

section Cfg

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp) (σ' : Fin T.letters → ι)
  (rq : ∀ y : Fin T.letters, Mat F.dim (ofList (someL σ') [y]) (.tensor (ofList (someL σ') [y]) (kWord (ι := ι) 1)))
  (hrq : ∀ y, RReal (rq y))
  (Qc : ∀ y : Fin T.letters, PIdx Dp (kWord (ι := ι) 1) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') [y]) b c) (Φ.Idx (ofList (someL σ') [y]) b c) ℂ)
  (hQc : ∀ y, LegDecomp C (rq y) (hrq y).mem (Qc y))
  (rqg : ∀ y : Fin T.letters, Mat F.dim (ofList (someL σ') [y]) (.tensor (ofList (someL σ') [y]) (kWord (ι := ι) 1)))
  (hrqg : ∀ y, RReal (rqg y))
  (Qg : ∀ y : Fin T.letters, PIdx Dp (kWord (ι := ι) 1) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') [y]) b c) (Φ.Idx (ofList (someL σ') [y]) b c) ℂ)
  (hQg : ∀ y, LegDecomp C (rqg y) (hrqg y).mem (Qg y)) {O : CodeOps F} (hO : OpsLiteral C O)
  (gC : ∀ a : RefAtom (withReaders T.signature),
    Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (ofList (someL σ') ((withReaders T.signature).output a.1)))
  (hgC : ∀ a, RReal (gC a))
  (rd : ∀ a : RefAtom (withReaders T.signature),
    Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (.tensor codeLetter (ofList (someL σ') ((withReaders T.signature).output a.1))))
  (hrd : ∀ a, RReal (rd a))
  (pass : ∀ a : RefAtom (withReaders T.signature),
    Mat F.dim (.tensor codeLetter (ofList (someL σ') ((withReaders T.signature).output a.1)))
      (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) codeLetter))
  (hpass : ∀ a, RReal (pass a)) (hP : ∀ a, Passage C (pass a) (hpass a).mem)

/-- **The configured data with code legs of an atom with the grade projectors at the counit and the plain roles**:
the coupons of the counit and of the plain roles configured by the grade controlled projectors `Qg`, every other atom
as `cfgKind` configures it with the controlled projectors `Qc`. -/
def cfgKindG (a : RefAtom (withReaders T.signature)) : LegKind Φ C σ' a :=
  if gradeAtom roleOf a then cfgKind ρ roleOf Φ C σ' rqg hrqg Qg hQg hO gC hgC rd hrd pass hpass hP a
  else cfgKind ρ roleOf Φ C σ' rq hrq Qc hQc hO gC hgC rd hrd pass hpass hP a

variable {d : ℕ} [NeZero d] (e : Fin d ≃ Fin Dp) {kt : ℕ} (z : Fin kt → Fin d)
  (Pj Pg : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)

/-- **The fibre family of the configured data at the points of the tags is the family configured by the two families
of projectors** (Lemma 17.27): the projectors `Pj` of the tags are the Kronecker operators of the components of the
controlled projectors `Qc` at the points of the tags, the grade projectors `Pg` those of the grade controlled projectors
`Qg`; the families of the coupons are the fibres of their maps (`hgen`) and the components of the readers at the
points of their tags are the families of the readers (`hrdc`). -/
theorem cfgKindG_cfgFamily
    (hPj : ∀ y t, IsSortT ρ y → Pj y t = readerKron Φ (someL σ') y (Qc y (tagPointAt ι e z fun _ : Fin 1 => t)))
    (hPg : ∀ y t, IsSortT ρ y → Pg y t = readerKron Φ (someL σ') y (Qg y (tagPointAt ι e z fun _ : Fin 1 => t)))
    (hcov : ∀ c, ρ.coupon (roleOf c) = c)
    (fam : ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (hgen : ∀ (c : Fin T.signature.coupons) (r : TagRefs) (b c' : J₀), fam (Fin.castAdd T.letters c, r) b c' =
      Φ.map ⟨gC (Fin.castAdd T.letters c, r), (hgC (Fin.castAdd T.letters c, r)).mem⟩ b c')
    (hrdc : ∀ (x : Fin T.letters) (r : TagRefs) (b c : J₀),
      codeCompOf C ⟨rd (Fin.natAdd T.signature.coupons x, r), (hrd (Fin.natAdd T.signature.coupons x, r)).mem⟩ b c
        (e ((List.ofFn z).getD r.1.2 0)) = fam (Fin.natAdd T.signature.coupons x, r) b c)
    (a : RefAtom (withReaders T.signature)) :
    (cfgKindG ρ roleOf Φ C σ' rq hrq Qc hQc rqg hrqg Qg hQg hO gC hgC rd hrd pass hpass hP a).Ψ
        (tagPointAt ι e z
          (cfgKindG ρ roleOf Φ C σ' rq hrq Qc hQc rqg hrqg Qg hQg hO gC hgC rd hrd pass hpass hP a).idx) =
      cfgFamily ρ roleOf Φ (someL σ') Pj Pg fam a := by
  rw [cfgFamily_two ρ roleOf Φ (someL σ') Pj Pg fam a]
  by_cases hg : gradeAtom roleOf a = true
  · have hK : cfgKindG ρ roleOf Φ C σ' rq hrq Qc hQc rqg hrqg Qg hQg hO gC hgC rd hrd pass hpass hP a =
        cfgKind ρ roleOf Φ C σ' rqg hrqg Qg hQg hO gC hgC rd hrd pass hpass hP a := ite_eq_left hg
    rw [hK, ite_eq_left hg]
    exact cfgKind_cfgFamily ρ roleOf Φ C σ' rqg hrqg Qg hQg hO gC hgC rd hrd pass hpass hP e z Pg hPg hcov fam hgen
      hrdc a
  · have hK : cfgKindG ρ roleOf Φ C σ' rq hrq Qc hQc rqg hrqg Qg hQg hO gC hgC rd hrd pass hpass hP a =
        cfgKind ρ roleOf Φ C σ' rq hrq Qc hQc hO gC hgC rd hrd pass hpass hP a := ite_eq_right hg
    rw [hK, ite_eq_right hg]
    exact cfgKind_cfgFamily ρ roleOf Φ C σ' rq hrq Qc hQc hO gC hgC rd hrd pass hpass hP e z Pj hPj hcov fam hgen
      hrdc a

end Cfg

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

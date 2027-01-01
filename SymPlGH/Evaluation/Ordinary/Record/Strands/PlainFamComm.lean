module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ProjectorFamily

/-!
# Plain roles commute with the reader projectors when their families do

See Lemma 17.27. A plain
role is read after the projector of its sort input and before that of its sort output, at the tag of the reference it
carries. It commutes with these projectors on the fibre blocks of a family (`PlainComm`) when at every pair of outer
labels its family commutes with them read on the fibres of its words through the Kronecker embeddings (`FamComm`,
`plainComm_of_famComm`): the fibre blocks of the family between operators by position are the blocks between these
operators (`fibreBlkΨ_projFamily`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Matrix LabelProp Strand SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
  SymPlGH.Evaluation.Ordinary
open scoped BigOperators Kronecker

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **Between isometries, a commutation moves the projector across**: if `X (Kᵢᴴ Pᵢ Kᵢ) = (Kₒᴴ Pₒ Kₒ) X`, the matrix
between the identity and `Pᵢ` equals the matrix between `Pₒ` and the identity. -/
theorem conj_one_comm {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q] [DecidableEq m]
    [DecidableEq n] [DecidableEq p] [DecidableEq q]
    (Ko : Matrix p m ℂ) (Ki : Matrix q n ℂ) (X : Matrix m n ℂ) (Po : Matrix p p ℂ) (Pi : Matrix q q ℂ)
    (hKo : Koᴴ * Ko = 1) (hKi : Kiᴴ * Ki = 1) (h : X * (Kiᴴ * Pi * Ki) = Koᴴ * Po * Ko * X) :
    Koᴴ * (1 : Matrix p p ℂ) * Ko * X * Kiᴴ * Pi * Ki = Koᴴ * Po * Ko * X * Kiᴴ * (1 : Matrix q q ℂ) * Ki := by
  rw [Matrix.mul_one, hKo, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc (Koᴴ * Po * Ko * X), hKi, Matrix.mul_one,
    ← h]
  simp only [Matrix.mul_assoc]

namespace Ribbon

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W)
variable {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σL : Fin T.letters → Lt)
  (Pg : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ)
  (Ψ : ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix (Φ.Idx (ofList σL ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList σL ((withReaders T.signature).input a.1)) b c) ℂ)

/-- **The family of a role commutes with the projectors of its sort ports** at the tag of the reference it carries,
at every pair of outer labels, the projectors read on the fibres of its words through the Kronecker embeddings. -/
def FamComm (k : CompiledRole N W) : Prop :=
  ∀ (inR : List TagRef) (tt : ℕ) (a c : J₀),
    Ψ (Fin.castAdd T.letters (ρ.coupon k), (stdConfig ρ.words).refs k inR tt) a c *
        ((kronAt Φ σL ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))) a c)ᴴ *
          posOp ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))
            (portProj Pg (portReaders (W := W) k.input) (fun _ => ((stdConfig ρ.words).refs k inR tt).1.2)) *
          kronAt Φ σL ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))) a c) =
      ((kronAt Φ σL ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))) a c)ᴴ *
          posOp ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))
            (portProj Pg (portReaders (W := W) (k.output ρ.words))
              (fun _ => ((stdConfig ρ.words).refs k inR tt).1.2)) *
          kronAt Φ σL ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))) a c) *
        Ψ (Fin.castAdd T.letters (ρ.coupon k), (stdConfig ρ.words).refs k inR tt) a c

/-- **A plain role commutes with the projectors of its sort wire on the fibre blocks of a family** when its family
commutes with them at every pair of outer labels, for projectors keeping the labels. -/
theorem plainComm_of_famComm (hPg : ∀ x t s s', Pg x t s s' ≠ 0 → coordLabels Φ σL x s = coordLabels Φ σL x s')
    (k : CompiledRole N W) (h : FamComm ρ Φ σL Pg Ψ k) : PlainComm ρ Pg (fibreBlkΨ Φ σL Ψ) k := by
  intro inR tt p q _ _
  have hPi := labelDiag_portProj Φ σL Pg hPg (portReaders (W := W) k.input)
    (fun _ => ((stdConfig ρ.words).refs k inR tt).1.2)
  have hPo := labelDiag_portProj Φ σL Pg hPg (portReaders (W := W) (k.output ρ.words))
    (fun _ => ((stdConfig ρ.words).refs k inR tt).1.2)
  have e1 := fibreBlkΨ_projFamily Φ σL (fun _ => (1 : PosFam (pdim Φ σL)))
    (fun _ => portProj Pg (portReaders (W := W) k.input) (fun _ => ((stdConfig ρ.words).refs k inR tt).1.2)) Ψ
    (Fin.castAdd T.letters (ρ.coupon k), (stdConfig ρ.words).refs k inR tt) (labelDiag_one Φ σL) hPi p q
  have e2 := fibreBlkΨ_projFamily Φ σL
    (fun _ => portProj Pg (portReaders (W := W) (k.output ρ.words)) (fun _ => ((stdConfig ρ.words).refs k inR tt).1.2))
    (fun _ => (1 : PosFam (pdim Φ σL))) Ψ
    (Fin.castAdd T.letters (ρ.coupon k), (stdConfig ρ.words).refs k inR tt) hPo (labelDiag_one Φ σL) p q
  rw [posOp_one, Matrix.one_mul] at e1
  rw [posOp_one, Matrix.mul_one] at e2
  have hfam : projFamily Φ σL (fun _ => (1 : PosFam (pdim Φ σL)))
      (fun _ => portProj Pg (portReaders (W := W) k.input) (fun _ => ((stdConfig ρ.words).refs k inR tt).1.2)) Ψ
      (Fin.castAdd T.letters (ρ.coupon k), (stdConfig ρ.words).refs k inR tt) =
    projFamily Φ σL
      (fun _ => portProj Pg (portReaders (W := W) (k.output ρ.words))
        (fun _ => ((stdConfig ρ.words).refs k inR tt).1.2))
      (fun _ => (1 : PosFam (pdim Φ σL))) Ψ
      (Fin.castAdd T.letters (ρ.coupon k), (stdConfig ρ.words).refs k inR tt) := by
    funext b c
    simp only [projFamily]
    rw [posOp_one, posOp_one]
    exact conj_one_comm _ _ _ _ _ (kronAt_gram Φ σL _ b c) (kronAt_gram Φ σL _ b c) (h inR tt b c)
  rw [← e1, ← e2, fibreBlkΨ_atom_congr Φ σL _ _ _ hfam]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

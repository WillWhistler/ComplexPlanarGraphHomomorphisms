module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitPortRel
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ProjectorFamily
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ProjectorAbsorb

/-!
# The port laws of type Q on the fibre and between reader projectors

See Lemma 17.27.

A port law of a fibre map (`SHolds`: the generators at two positions, read through the letter columns, commute with
the map or act alike on it, up to the scalar and the parity of the law) is a port law of its Kronecker form
(`kHolds_of_sHolds`). The Kronecker form of a family between operators by position is the Kronecker form of the
family between the operators (`kronFam_projFamily`). When the operators commute with the generators and the parities
at every position (`GenComm`), the port laws pass to the family between them (`kHolds_between`), on any coordinate
structure with bit coordinates. The projectors that commute with the generators are closed under products and positions
(`GenComm.mul`, `genComm_single`), so the projectors of the readers of an atom commute with them when the projectors
of the tags and the grade projectors do (`genComm_portProj`, `genComm_inProj`, `genComm_outProj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord
open Matrix
open scoped Matrix Kronecker BigOperators

section Generic

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {K : KronCoords n J₀} (C : QCoordsK K)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (rS : Fin n → Bool)

/-- **A letter operator commuting with the generators and the parity.** -/
def QLetterComm (M : ∀ x, Matrix (Fin (K.dim x)) (Fin (K.dim x)) ℂ) : Prop :=
  ∀ x, (∀ P : Bool, M x * qOp C sec rS P x = qOp C sec rS P x * M x) ∧ M x * parOp C x = parOp C x * M x

/-- **A family by position commutes with the generators and the parities** at every position and letter. -/
def GenComm (G : PosFam K.dim) : Prop := ∀ k, QLetterComm C sec rS (G k)

/-- Families commuting with the generator are closed under products. -/
theorem GenComm.mul {G H : PosFam K.dim} (hG : GenComm C sec rS G) (hH : GenComm C sec rS H) :
    GenComm C sec rS (G * H) := fun k x => by
  refine ⟨fun P => ?_, ?_⟩
  · show G k x * H k x * qOp C sec rS P x = qOp C sec rS P x * (G k x * H k x)
    rw [Matrix.mul_assoc, (hH k x).1, ← Matrix.mul_assoc, (hG k x).1, Matrix.mul_assoc]
  · show G k x * H k x * parOp C x = parOp C x * (G k x * H k x)
    rw [Matrix.mul_assoc, (hH k x).2, ← Matrix.mul_assoc, (hG k x).2, Matrix.mul_assoc]

/-- A family commuting with a letter operator commutes with that operator at one position of a word. -/
theorem posOp_single_comm' {G : PosFam K.dim} (M : ∀ x, Matrix (Fin (K.dim x)) (Fin (K.dim x)) ℂ)
    (hG : ∀ k x, G k x * M x = M x * G k x) (w : List (Fin n)) (m : ℕ) :
    posOp w (PosFam.single m M) * posOp w G = posOp w G * posOp w (PosFam.single m M) := by
  rw [posOp_mul, posOp_mul]
  congr 1
  funext k x
  by_cases hk : k = m
  · simp only [Pi.mul_apply, PosFam.single, hk, ↓reduceIte]
    exact (hG m x).symm
  · simp only [Pi.mul_apply, PosFam.single, hk, ↓reduceIte, Pi.one_apply, Matrix.one_mul, Matrix.mul_one]

/-- An operator commuting with the generators commutes with the generator at one position of a word. -/
theorem posOp_single_comm {G : PosFam K.dim} (hG : GenComm C sec rS G) (w : List (Fin n)) (m : ℕ) (P : Bool) :
    posOp w (PosFam.single m (qOp C sec rS P)) * posOp w G =
      posOp w G * posOp w (PosFam.single m (qOp C sec rS P)) :=
  posOp_single_comm' _ (fun k x => (hG k x).1 P) w m

/-- Left multiplication by a commuting matrix passes through the between map. -/
theorem mul_between {α β : Type} [Fintype α] [Fintype β]
    {S Go : Matrix α α ℂ} (hS : S * Go = Go * S) (X : Matrix α β ℂ) (Gi : Matrix β β ℂ) :
    S * (Go * X * Gi) = Go * (S * X) * Gi := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hS, Matrix.mul_assoc Go S X]

/-- Right multiplication by a commuting matrix passes through the between map. -/
theorem between_mul {α β : Type} [Fintype α] [Fintype β]
    {S Gi : Matrix β β ℂ} (hS : Gi * S = S * Gi) (Go : Matrix α α ℂ) (X : Matrix α β ℂ) :
    Go * X * Gi * S = Go * (X * S) * Gi := by
  rw [Matrix.mul_assoc, hS, ← Matrix.mul_assoc, Matrix.mul_assoc Go X S]

end Generic

section Fibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L} (C : QCoords Φ σ)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (rS : Fin n → Bool)

/-- A label-keeping letter operator at a position of the output acts on a Kronecker block through its shape. -/
theorem posOp_mul_kron (G : ∀ x : Fin n, Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ)
    (hG : ∀ x s s', G x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s')
    {wo wi : List (Fin n)} (m : ℕ) (a c : J₀) (Ψ : Matrix (Φ.Idx (ofList σ wo) a c) (Φ.Idx (ofList σ wi) a c) ℂ) :
    posOp wo (PosFam.single m G) * (kronAt Φ σ wo a c * Ψ * (kronAt Φ σ wi a c)ᴴ) =
      kronAt Φ σ wo a c * (shapeAt Φ σ (colBlocks Φ σ G) wo m a c * Ψ) * (kronAt Φ σ wi a c)ᴴ := by
  have hL := labelDiag_single Φ σ m G hG
  calc posOp wo (PosFam.single m G) * (kronAt Φ σ wo a c * Ψ * (kronAt Φ σ wi a c)ᴴ) =
        posOp wo (PosFam.single m G) * kronAt Φ σ wo a c * Ψ * (kronAt Φ σ wi a c)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = kronAt Φ σ wo a c * (kronAt Φ σ wo a c)ᴴ * posOp wo (PosFam.single m G) * kronAt Φ σ wo a c * Ψ *
          (kronAt Φ σ wi a c)ᴴ := by rw [kronAt_posOp Φ σ wo _ hL a c]
    _ = kronAt Φ σ wo a c * ((kronAt Φ σ wo a c)ᴴ * posOp wo (PosFam.single m G) * kronAt Φ σ wo a c) * Ψ *
          (kronAt Φ σ wi a c)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [kronAt_conj_posOp_single Φ σ G hG wo m a c, Matrix.mul_assoc (kronAt Φ σ wo a c)]

/-- A label-keeping letter operator at a position of the input acts on a Kronecker block through its shape. -/
theorem kron_mul_posOp (G : ∀ x : Fin n, Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ)
    (hG : ∀ x s s', G x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s')
    {wo wi : List (Fin n)} (m' : ℕ) (a c : J₀) (Ψ : Matrix (Φ.Idx (ofList σ wo) a c) (Φ.Idx (ofList σ wi) a c) ℂ) :
    kronAt Φ σ wo a c * Ψ * (kronAt Φ σ wi a c)ᴴ * posOp wi (PosFam.single m' G) =
      kronAt Φ σ wo a c * (Ψ * shapeAt Φ σ (colBlocks Φ σ G) wi m' a c) * (kronAt Φ σ wi a c)ᴴ := by
  have hL := labelDiag_single Φ σ m' G hG
  calc kronAt Φ σ wo a c * Ψ * (kronAt Φ σ wi a c)ᴴ * posOp wi (PosFam.single m' G) =
        kronAt Φ σ wo a c * Ψ * ((kronAt Φ σ wi a c)ᴴ * posOp wi (PosFam.single m' G) *
          (kronAt Φ σ wi a c * (kronAt Φ σ wi a c)ᴴ)) := by
        rw [kronAt_conj_posOp Φ σ wi _ hL a c]
        simp only [Matrix.mul_assoc]
    _ = kronAt Φ σ wo a c * (Ψ * ((kronAt Φ σ wi a c)ᴴ * posOp wi (PosFam.single m' G) * kronAt Φ σ wi a c)) *
          (kronAt Φ σ wi a c)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [kronAt_conj_posOp_single Φ σ G hG wi m' a c]

/-- **The Kronecker form of a family between operators by position keeping the labels** is the Kronecker form of the
family between the operators. -/
theorem kronFam_projFamily {A : Type} {inp out : A → List (Fin n)} (Fo Fi : A → PosFam (pdim Φ σ))
    (hFo : ∀ k, LabelDiag Φ σ (Fo k)) (hFi : ∀ k, LabelDiag Φ σ (Fi k))
    (Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ) (k : A) (a c : J₀) :
    kronFam Φ σ (projFamily Φ σ Fo Fi Ψ) k a c = posOp (out k) (Fo k) * kronFam Φ σ Ψ k a c * posOp (inp k) (Fi k) := by
  have h1 := kronAt_posOp Φ σ (out k) (Fo k) (hFo k) a c
  have h2 := kronAt_conj_posOp Φ σ (inp k) (Fi k) (hFi k) a c
  simp only [kronFam, projFamily]
  calc kronAt Φ σ (out k) a c * ((kronAt Φ σ (out k) a c)ᴴ * posOp (out k) (Fo k) * kronAt Φ σ (out k) a c *
        Ψ k a c * (kronAt Φ σ (inp k) a c)ᴴ * posOp (inp k) (Fi k) * kronAt Φ σ (inp k) a c) *
        (kronAt Φ σ (inp k) a c)ᴴ =
      (kronAt Φ σ (out k) a c * (kronAt Φ σ (out k) a c)ᴴ * posOp (out k) (Fo k) * kronAt Φ σ (out k) a c) *
        Ψ k a c * ((kronAt Φ σ (inp k) a c)ᴴ * posOp (inp k) (Fi k) *
          (kronAt Φ σ (inp k) a c * (kronAt Φ σ (inp k) a c)ᴴ)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, h2]; simp only [Matrix.mul_assoc]

end Fibre

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Odd.Record LabelProp
open Matrix

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σL : Fin T.letters → Lt) (C : QCoords Φ σL)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (rS : Fin T.letters → Bool)
  (P Pg : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ)

variable (hP : ∀ t, QLetterComm C.toK sec rS fun x => P x t) (hPg : ∀ t, QLetterComm C.toK sec rS fun x => Pg x t)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

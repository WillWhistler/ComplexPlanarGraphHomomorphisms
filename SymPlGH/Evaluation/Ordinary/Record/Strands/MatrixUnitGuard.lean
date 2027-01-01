module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitWords
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardBlocks
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# Matrix units at the blocks of the configured families

See Lemma 17.27.

A letter operator commutes with a family by position when it commutes with the matrix of the family at every position
and letter (`LetterComm`); its operator at one position then commutes with the operator by position of the family
(`posOp_single_comm`). A letter operator commuting with the projectors of the tags and with the grade projectors
commutes with the projectors of the readers of every atom (`letterComm_inProj`, `letterComm_outProj`).

The Kronecker block of a configured family is the Kronecker block of the family between the operators by position of
the projectors of the readers (`kron_cfgFamily`). So letter operators keeping the labels and commuting with these
projectors, whose operators at positions commute with the family on the fibres, act alike on it or after it, commute
with the Kronecker block of the configured family, act alike on it or after it (`cfg_comm`, `cfg_out`, `cfg_in`); in
particular with the block of a guarded role (`guard_comm`, `guard_out`, `guard_in`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix Kronecker BigOperators

section Comm

variable {n : ℕ} {dim : Fin n → ℕ}

/-- **A letter operator commuting with a family by position**: it commutes with the matrix of the family at every
position and letter. -/
def LetterComm (Lop : ∀ x : Fin n, Matrix (Fin (dim x)) (Fin (dim x)) ℂ) (F : PosFam dim) : Prop :=
  ∀ k x, Lop x * F k x = F k x * Lop x

variable (Lop : ∀ x : Fin n, Matrix (Fin (dim x)) (Fin (dim x)) ℂ)

/-- The identity family commutes with the letter operators. -/
theorem letterComm_one : LetterComm Lop (1 : PosFam dim) := fun k x => by
  show Lop x * 1 = 1 * Lop x
  rw [Matrix.mul_one, Matrix.one_mul]

/-- Position families commuting with the letter operators are closed under products. -/
theorem LetterComm.mul {F G : PosFam dim} (hF : LetterComm Lop F) (hG : LetterComm Lop G) :
    LetterComm Lop (F * G) := fun k x => by
  show Lop x * (F k x * G k x) = F k x * G k x * Lop x
  rw [← Matrix.mul_assoc, hF k x, Matrix.mul_assoc, hG k x, Matrix.mul_assoc]

/-- A family concentrated at one position commutes with the letter operators when its entries do. -/
theorem letterComm_single (m : ℕ) (M : ∀ x : Fin n, Matrix (Fin (dim x)) (Fin (dim x)) ℂ)
    (hM : ∀ x, Lop x * M x = M x * Lop x) : LetterComm Lop (PosFam.single m M) := fun k x => by
  by_cases hk : k = m
  · subst hk
    simp only [PosFam.single, ↓reduceIte]
    exact hM x
  · simp only [PosFam.single, hk, ↓reduceIte, Pi.one_apply, Matrix.mul_one, Matrix.one_mul]

/-- **A letter operator at a position commutes with the operator by position of a family it commutes with.** -/
theorem posOp_single_comm {F : PosFam dim} (hF : LetterComm Lop F) (w : List (Fin n)) (m : ℕ) :
    posOp w (PosFam.single m Lop) * posOp w F = posOp w F * posOp w (PosFam.single m Lop) := by
  rw [posOp_mul, posOp_mul]
  congr 1
  funext k x
  show PosFam.single m Lop k x * F k x = F k x * PosFam.single m Lop k x
  by_cases hk : k = m
  · subst hk
    simp only [PosFam.single, ↓reduceIte]
    exact hF k x
  · simp only [PosFam.single, hk, ↓reduceIte, Pi.one_apply, Matrix.mul_one, Matrix.one_mul]

/-- A matrix between two matrices commuting with operators on its two sides, on which the operators act alike,
commutes with them in the sandwich. -/
theorem sandwich_comm {o i : Type} [Fintype o] [Fintype i] {S Fo : Matrix o o ℂ} {K : Matrix o i ℂ}
    {S' Fi : Matrix i i ℂ} (h1 : S * Fo = Fo * S) (hK : S * K = K * S') (h2 : S' * Fi = Fi * S') :
    S * (Fo * K * Fi) = Fo * K * Fi * S' := by
  calc S * (Fo * K * Fi) = S * Fo * K * Fi := by simp only [Matrix.mul_assoc]
    _ = Fo * (S * K) * Fi := by rw [h1]; simp only [Matrix.mul_assoc]
    _ = Fo * (K * S') * Fi := by rw [hK]
    _ = Fo * K * (S' * Fi) := by simp only [Matrix.mul_assoc]
    _ = Fo * K * Fi * S' := by rw [h2]; simp only [Matrix.mul_assoc]

/-- Two operators acting alike on a matrix and commuting with the matrix before it act alike on the sandwich. -/
theorem sandwich_out {o i : Type} [Fintype o] [Fintype i] {S S' Fo : Matrix o o ℂ} {K : Matrix o i ℂ}
    (Fi : Matrix i i ℂ) (h1 : S * Fo = Fo * S) (h1' : S' * Fo = Fo * S') (hK : S * K = S' * K) :
    S * (Fo * K * Fi) = S' * (Fo * K * Fi) := by
  calc S * (Fo * K * Fi) = S * Fo * K * Fi := by simp only [Matrix.mul_assoc]
    _ = Fo * (S * K) * Fi := by rw [h1]; simp only [Matrix.mul_assoc]
    _ = Fo * (S' * K) * Fi := by rw [hK]
    _ = S' * Fo * K * Fi := by rw [← Matrix.mul_assoc Fo, ← h1']
    _ = S' * (Fo * K * Fi) := by simp only [Matrix.mul_assoc]

/-- Two operators acting alike after a matrix and commuting with the matrix after it act alike after the sandwich. -/
theorem sandwich_in {o i : Type} [Fintype o] [Fintype i] (Fo : Matrix o o ℂ) {K : Matrix o i ℂ}
    {S S' Fi : Matrix i i ℂ} (h2 : S * Fi = Fi * S) (h2' : S' * Fi = Fi * S') (hK : K * S = K * S') :
    Fo * K * Fi * S = Fo * K * Fi * S' := by
  calc Fo * K * Fi * S = Fo * (K * S) * Fi := by rw [Matrix.mul_assoc (Fo * K), ← h2]; simp only [Matrix.mul_assoc]
    _ = Fo * (K * S') * Fi := by rw [hK]
    _ = Fo * K * Fi * S' := by rw [Matrix.mul_assoc (Fo * K), ← h2']; simp only [Matrix.mul_assoc]

end Comm

namespace Ribbon

section Projectors

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  {dim : Fin T.letters → ℕ} (Lop : ∀ x : Fin T.letters, Matrix (Fin (dim x)) (Fin (dim x)) ℂ)

/-- A letter operator commuting with the projectors of the tags commutes with the projectors of reader layers. -/
theorem letterComm_portProj (Pr : ∀ x : Fin T.letters, ℕ → Matrix (Fin (dim x)) (Fin (dim x)) ℂ)
    (hPr : ∀ x t, Lop x * Pr x t = Pr x t * Lop x) :
    ∀ (Ls : List (Layer N W)) (tg : ℕ → ℕ), LetterComm Lop (portProj Pr Ls tg)
  | [], _ => letterComm_one Lop
  | ℓ :: Ls, tg =>
    (letterComm_single Lop ℓ.pos _ fun x => hPr x (tg 0)).mul Lop (letterComm_portProj Pr hPr Ls _)

/-- A letter operator commuting with the projectors of the tags and the grade projectors commutes with the
projectors of every role. -/
theorem letterComm_roleProj (P Pg : ∀ x : Fin T.letters, ℕ → Matrix (Fin (dim x)) (Fin (dim x)) ℂ)
    (hP : ∀ x t, Lop x * P x t = P x t * Lop x) (hPg : ∀ x t, Lop x * Pg x t = Pg x t * Lop x)
    (k : CompiledRole N W) : ∀ x t, Lop x * roleProj P Pg k x t = roleProj P Pg k x t * Lop x :=
  roleProj_rec P Pg (Q := fun Pr => ∀ x t, Lop x * Pr x t = Pr x t * Lop x) hP hPg k

end Projectors

section Cfg

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σL : Fin T.letters → Lt)
  (P Pg : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ)

/-- **A letter operator commuting with the projectors of the tags and the grade projectors commutes with the projectors
of the input readers of every atom.** -/
theorem letterComm_inProj (Lop : ∀ x : Fin T.letters, Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ)
    (hP : ∀ x t, Lop x * P x t = P x t * Lop x) (hPg : ∀ x t, Lop x * Pg x t = Pg x t * Lop x)
    (a : RefAtom (withReaders T.signature)) : LetterComm Lop (inProj roleOf Φ σL P Pg a) := by
  obtain ⟨i, r⟩ := a
  cases i using Fin.addCases with
  | left c =>
    simp only [inProj, Fin.addCases_left]
    split_ifs
    · exact letterComm_portProj Lop _ (letterComm_roleProj Lop P Pg hP hPg _) _ _
    · exact letterComm_portProj Lop Pg hPg _ _
    · exact letterComm_one Lop
  | right x =>
    simp only [inProj, Fin.addCases_right]
    exact letterComm_one Lop

/-- **A letter operator commuting with the projectors of the tags and the grade projectors commutes with the projectors
of the output readers of every atom.** -/
theorem letterComm_outProj (Lop : ∀ x : Fin T.letters, Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ)
    (hP : ∀ x t, Lop x * P x t = P x t * Lop x) (hPg : ∀ x t, Lop x * Pg x t = Pg x t * Lop x)
    (a : RefAtom (withReaders T.signature)) : LetterComm Lop (outProj ρ roleOf Φ σL P Pg a) := by
  obtain ⟨i, r⟩ := a
  cases i using Fin.addCases with
  | left c =>
    simp only [outProj, Fin.addCases_left]
    split_ifs
    · exact letterComm_portProj Lop _ (letterComm_roleProj Lop P Pg hP hPg _) _ _
    · exact letterComm_one Lop
  | right x =>
    simp only [outProj, Fin.addCases_right]
    exact letterComm_one Lop

variable (Ψ : ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
      Matrix (Φ.Idx (ofList σL ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList σL ((withReaders T.signature).input a.1)) b c) ℂ)
  (hPl : ∀ x t s s', P x t s s' ≠ 0 → coordLabels Φ σL x s = coordLabels Φ σL x s')
  (hPgl : ∀ x t s s', Pg x t s s' ≠ 0 → coordLabels Φ σL x s = coordLabels Φ σL x s')

open scoped Notation.Wo_Wi

include hPl hPgl in
/-- **The Kronecker block of a configured family** is the Kronecker block of the family between the operators by
position of the projectors of the readers. -/
theorem kron_cfgFamily (a : RefAtom (withReaders T.signature)) (b c : J₀) :
    kronAt Φ σL Wo b c * cfgFamily ρ roleOf Φ σL P Pg Ψ a b c * (kronAt Φ σL Wi b c)ᴴ =
      posOp Wo (outProj ρ roleOf Φ σL P Pg a) * (kronAt Φ σL Wo b c * Ψ a b c * (kronAt Φ σL Wi b c)ᴴ) *
        posOp Wi (inProj roleOf Φ σL P Pg a) := by
  have ho := kronAt_posOp Φ σL Wo _ (labelDiag_outProj ρ roleOf Φ σL P Pg hPl hPgl a) b c
  have hi := kronAt_conj_posOp Φ σL Wi _ (labelDiag_inProj roleOf Φ σL P Pg hPl hPgl a) b c
  have e : kronAt Φ σL Wo b c * cfgFamily ρ roleOf Φ σL P Pg Ψ a b c * (kronAt Φ σL Wi b c)ᴴ =
      kronAt Φ σL Wo b c * (kronAt Φ σL Wo b c)ᴴ * posOp Wo (outProj ρ roleOf Φ σL P Pg a) * kronAt Φ σL Wo b c *
        Ψ a b c * ((kronAt Φ σL Wi b c)ᴴ * posOp Wi (inProj roleOf Φ σL P Pg a) *
          (kronAt Φ σL Wi b c * (kronAt Φ σL Wi b c)ᴴ)) := by
    simp only [cfgFamily, projFamily, Matrix.mul_assoc]
  rw [e, ho, hi]
  simp only [Matrix.mul_assoc]

variable {Φ σL}

include hPl hPgl in
/-- **Letter operators commuting with a family on the fibres commute with its configured Kronecker block**, when they
keep the labels and commute with the projectors of the readers of the atom. -/
theorem cfg_comm (a : RefAtom (withReaders T.signature)) (b c : J₀)
    (Lo Li : ∀ x : Fin T.letters, Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ)
    (hLo : ∀ x s s', Lo x s s' ≠ 0 → coordLabels Φ σL x s = coordLabels Φ σL x s')
    (hLi : ∀ x s s', Li x s s' ≠ 0 → coordLabels Φ σL x s = coordLabels Φ σL x s')
    (hco : LetterComm Lo (outProj ρ roleOf Φ σL P Pg a)) (hci : LetterComm Li (inProj roleOf Φ σL P Pg a))
    (m m' : ℕ)
    (hΨ : shapeAt Φ σL (colBlocks Φ σL Lo) Wo m b c * Ψ a b c =
      Ψ a b c * shapeAt Φ σL (colBlocks Φ σL Li) Wi m' b c) :
    posOp Wo (PosFam.single m Lo) * (kronAt Φ σL Wo b c *
        cfgFamily ρ roleOf Φ σL P Pg Ψ a b c * (kronAt Φ σL Wi b c)ᴴ) =
      kronAt Φ σL Wo b c * cfgFamily ρ roleOf Φ σL P Pg Ψ a b c *
        (kronAt Φ σL Wi b c)ᴴ * posOp Wi (PosFam.single m' Li) := by
  rw [kron_cfgFamily ρ roleOf Φ σL P Pg Ψ hPl hPgl a b c]
  exact sandwich_comm (posOp_single_comm Lo hco Wo m) (kron_posOp_comm Lo Li hLo hLi m m' b c (Ψ a b c) hΨ)
    (posOp_single_comm Li hci Wi m')

include hPl hPgl in
/-- **Two letter operators acting alike on a family on the fibres act alike on its configured Kronecker block**, when
they keep the labels and commute with the projectors of the output readers of the atom. -/
theorem cfg_out (a : RefAtom (withReaders T.signature)) (b c : J₀)
    (Lo Lo' : ∀ x : Fin T.letters, Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ)
    (hLo : ∀ x s s', Lo x s s' ≠ 0 → coordLabels Φ σL x s = coordLabels Φ σL x s')
    (hLo' : ∀ x s s', Lo' x s s' ≠ 0 → coordLabels Φ σL x s = coordLabels Φ σL x s')
    (hco : LetterComm Lo (outProj ρ roleOf Φ σL P Pg a)) (hco' : LetterComm Lo' (outProj ρ roleOf Φ σL P Pg a))
    (m m' : ℕ)
    (hΨ : shapeAt Φ σL (colBlocks Φ σL Lo) Wo m b c * Ψ a b c =
      shapeAt Φ σL (colBlocks Φ σL Lo') Wo m' b c * Ψ a b c) :
    posOp Wo (PosFam.single m Lo) * (kronAt Φ σL Wo b c *
        cfgFamily ρ roleOf Φ σL P Pg Ψ a b c * (kronAt Φ σL Wi b c)ᴴ) =
      posOp Wo (PosFam.single m' Lo') * (kronAt Φ σL Wo b c *
        cfgFamily ρ roleOf Φ σL P Pg Ψ a b c * (kronAt Φ σL Wi b c)ᴴ) := by
  rw [kron_cfgFamily ρ roleOf Φ σL P Pg Ψ hPl hPgl a b c]
  exact sandwich_out _ (posOp_single_comm Lo hco Wo m) (posOp_single_comm Lo' hco' Wo m')
    (kron_posOp_out Lo Lo' hLo hLo' m m' b c (Ψ a b c) hΨ)

include hPl hPgl in
/-- **Two letter operators acting alike after a family on the fibres act alike after its configured Kronecker
block**, when they keep the labels and commute with the projectors of the input readers of the atom. -/
theorem cfg_in (a : RefAtom (withReaders T.signature)) (b c : J₀)
    (Li Li' : ∀ x : Fin T.letters, Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ)
    (hLi : ∀ x s s', Li x s s' ≠ 0 → coordLabels Φ σL x s = coordLabels Φ σL x s')
    (hLi' : ∀ x s s', Li' x s s' ≠ 0 → coordLabels Φ σL x s = coordLabels Φ σL x s')
    (hci : LetterComm Li (inProj roleOf Φ σL P Pg a)) (hci' : LetterComm Li' (inProj roleOf Φ σL P Pg a))
    (m m' : ℕ)
    (hΨ : Ψ a b c * shapeAt Φ σL (colBlocks Φ σL Li) Wi m b c =
      Ψ a b c * shapeAt Φ σL (colBlocks Φ σL Li') Wi m' b c) :
    kronAt Φ σL Wo b c * cfgFamily ρ roleOf Φ σL P Pg Ψ a b c *
        (kronAt Φ σL Wi b c)ᴴ * posOp Wi (PosFam.single m Li) =
      kronAt Φ σL Wo b c * cfgFamily ρ roleOf Φ σL P Pg Ψ a b c *
        (kronAt Φ σL Wi b c)ᴴ * posOp Wi (PosFam.single m' Li') := by
  rw [kron_cfgFamily ρ roleOf Φ σL P Pg Ψ hPl hPgl a b c]
  exact sandwich_in _ (posOp_single_comm Li hci Wi m) (posOp_single_comm Li' hci' Wi m')
    (kron_posOp_in Li Li' hLi hLi' m m' b c (Ψ a b c) hΨ)

end Cfg

section Guard

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {σ' : Fin T.letters → ι}
  (Pt Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  (hPt : ∀ x v s s', Pt x v s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')
  (hPg : ∀ x v s s', Pg x v s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')

open scoped Notation.WoK_WiK_etc

/-- A letter operator commuting with the projectors of the tags commutes with them read at a list of tags. -/
theorem comm_ptAt (Lop : ∀ x : Fin T.letters, Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
    (h : ∀ x v, Lop x * Pt x v = Pt x v * Lop x) (z : List (Fin d)) :
    ∀ x t, Lop x * ptAt Φ (someL σ') Pt z x t = ptAt Φ (someL σ') Pt z x t * Lop x :=
  fun x t => h x (z.getD t 0)

/-- Projectors of the tags keeping the labels keep them read at a list of tags. -/
theorem labels_ptAt (h : ∀ x v s s', Pt x v s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')
    (z : List (Fin d)) :
    ∀ x t s s', ptAt Φ (someL σ') Pt z x t s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s' :=
  fun x t => h x (z.getD t 0)

include hPt hPg in
/-- **Letter operators commuting with the coupon family of a guarded role on the fibres commute with its block**, when
they keep the labels and commute with the projectors of the tags and the grade projectors. -/
theorem guard_comm (k : CompiledRole N W) (τ : Config d) (l : J₀)
    (Lo Li : ∀ x : Fin T.letters, Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
    (hLo : ∀ x s s', Lo x s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')
    (hLi : ∀ x s s', Li x s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')
    (hcoT : ∀ x v, Lo x * Pt x v = Pt x v * Lo x) (hcoG : ∀ x v, Lo x * Pg x v = Pg x v * Lo x)
    (hciT : ∀ x v, Li x * Pt x v = Pt x v * Li x) (hciG : ∀ x v, Li x * Pg x v = Pg x v * Li x) (m m' : ℕ)
    (hΨ : shapeAt Φ (someL σ') (colBlocks Φ (someL σ') Lo) WoK m l EK * FK =
      FK * shapeAt Φ (someL σ') (colBlocks Φ (someL σ') Li) WiK m' l EK) :
    posOp WoK (PosFam.single m Lo) * guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k τ l =
      guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k τ l * posOp WiK (PosFam.single m' Li) :=
  cfg_comm ρ roleOf _ _ (Fam (cfgList τ)) (labels_ptAt Pt hPt (cfgList τ)) (labels_ptAt Pg hPg (cfgList τ))
    (Fin.castAdd T.letters (ρ.coupon k), refs₀) l EK Lo
    Li hLo hLi (letterComm_outProj ρ roleOf Φ _ _ _ Lo (comm_ptAt Pt Lo hcoT _) (comm_ptAt Pg Lo hcoG _) _)
    (letterComm_inProj roleOf Φ _ _ _ Li (comm_ptAt Pt Li hciT _) (comm_ptAt Pg Li hciG _) _) m m' hΨ

include hPt hPg in
/-- **Two letter operators acting alike on the coupon family of a guarded role on the fibres act alike on its block**,
when they keep the labels and commute with the projectors of the tags and the grade projectors. -/
theorem guard_out (k : CompiledRole N W) (τ : Config d) (l : J₀)
    (Lo Lo' : ∀ x : Fin T.letters, Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
    (hLo : ∀ x s s', Lo x s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')
    (hLo' : ∀ x s s', Lo' x s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')
    (hcoT : ∀ x v, Lo x * Pt x v = Pt x v * Lo x) (hcoG : ∀ x v, Lo x * Pg x v = Pg x v * Lo x)
    (hcoT' : ∀ x v, Lo' x * Pt x v = Pt x v * Lo' x) (hcoG' : ∀ x v, Lo' x * Pg x v = Pg x v * Lo' x) (m m' : ℕ)
    (hΨ : shapeAt Φ (someL σ') (colBlocks Φ (someL σ') Lo) WoK m l EK * FK =
      shapeAt Φ (someL σ') (colBlocks Φ (someL σ') Lo') WoK m' l EK * FK) :
    posOp WoK (PosFam.single m Lo) * guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k τ l =
      posOp WoK (PosFam.single m' Lo') * guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k τ l :=
  cfg_out ρ roleOf _ _ (Fam (cfgList τ)) (labels_ptAt Pt hPt (cfgList τ)) (labels_ptAt Pg hPg (cfgList τ))
    (Fin.castAdd T.letters (ρ.coupon k), refs₀) l EK Lo
    Lo' hLo hLo' (letterComm_outProj ρ roleOf Φ _ _ _ Lo (comm_ptAt Pt Lo hcoT _) (comm_ptAt Pg Lo hcoG _) _)
    (letterComm_outProj ρ roleOf Φ _ _ _ Lo' (comm_ptAt Pt Lo' hcoT' _) (comm_ptAt Pg Lo' hcoG' _) _) m m' hΨ

include hPt hPg in
/-- **Two letter operators acting alike after the coupon family of a guarded role on the fibres act alike after its
block**, when they keep the labels and commute with the projectors of the tags and the grade projectors. -/
theorem guard_in (k : CompiledRole N W) (τ : Config d) (l : J₀)
    (Li Li' : ∀ x : Fin T.letters, Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
    (hLi : ∀ x s s', Li x s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')
    (hLi' : ∀ x s s', Li' x s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')
    (hciT : ∀ x v, Li x * Pt x v = Pt x v * Li x) (hciG : ∀ x v, Li x * Pg x v = Pg x v * Li x)
    (hciT' : ∀ x v, Li' x * Pt x v = Pt x v * Li' x) (hciG' : ∀ x v, Li' x * Pg x v = Pg x v * Li' x) (m m' : ℕ)
    (hΨ : FK * shapeAt Φ (someL σ') (colBlocks Φ (someL σ') Li) WiK m l EK =
      FK * shapeAt Φ (someL σ') (colBlocks Φ (someL σ') Li') WiK m' l EK) :
    guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k τ l * posOp WiK (PosFam.single m Li) =
      guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k τ l * posOp WiK (PosFam.single m' Li') :=
  cfg_in ρ roleOf _ _ (Fam (cfgList τ)) (labels_ptAt Pt hPt (cfgList τ)) (labels_ptAt Pg hPg (cfgList τ))
    (Fin.castAdd T.letters (ρ.coupon k), refs₀) l EK Li
    Li' hLi hLi' (letterComm_inProj roleOf Φ _ _ _ Li (comm_ptAt Pt Li hciT _) (comm_ptAt Pg Li hciG _) _)
    (letterComm_inProj roleOf Φ _ _ _ Li' (comm_ptAt Pt Li' hciT' _) (comm_ptAt Pg Li' hciG' _) _) m m' hΨ

end Guard

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

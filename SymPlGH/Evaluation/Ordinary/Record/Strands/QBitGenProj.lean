module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitGenLaws

/-!
# The projectors of the readers commute with the letter operators of the generators

See Lemma 17.27.

The families by position commuting with the letter operators `G`, `Z` of the generators and the parity are closed under
products and positions (`gGenComm_one`, `GGenComm.mul`, `gGenComm_single`). So the projectors of the reader layers of
an atom commute with them when the projectors of the tags and the grade projectors do (`gGenComm_portProj`,
`gGenComm_roleProj`, `gGenComm_inProj`, `gGenComm_outProj`), and the port laws with letter operators pass from the
fibre family to the configured family (`gHolds_cfgFamily`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record
open Matrix

section Generic

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {K : KronCoords n J₀}
  {G : Bool → ∀ x, Matrix (Fin (K.dim x)) (Fin (K.dim x)) ℂ} {Z : ∀ x, Matrix (Fin (K.dim x)) (Fin (K.dim x)) ℂ}

/-- The identity commutes with the letter operators. -/
theorem gGenComm_one : GGenComm K G Z 1 := fun _ _ => ⟨fun _ => by simp, by simp⟩

/-- Families commuting with the letter operators are closed under products. -/
theorem GGenComm.mul {F H : PosFam K.dim} (hF : GGenComm K G Z F) (hH : GGenComm K G Z H) :
    GGenComm K G Z (F * H) := fun k x => by
  refine ⟨fun P => ?_, ?_⟩
  · show F k x * H k x * G P x = G P x * (F k x * H k x)
    rw [Matrix.mul_assoc, (hH k x).1, ← Matrix.mul_assoc, (hF k x).1, Matrix.mul_assoc]
  · show F k x * H k x * Z x = Z x * (F k x * H k x)
    rw [Matrix.mul_assoc, (hH k x).2, ← Matrix.mul_assoc, (hF k x).2, Matrix.mul_assoc]

/-- A family at one position commutes with the letter operators when its entries do. -/
theorem gGenComm_single (m : ℕ) (M : ∀ x, Matrix (Fin (K.dim x)) (Fin (K.dim x)) ℂ) (hM : GLetterComm K G Z M) :
    GGenComm K G Z (PosFam.single m M) := fun k x => by
  by_cases hk : k = m
  · simp only [PosFam.single, hk, ↓reduceIte]
    exact hM x
  · simp only [PosFam.single, hk, ↓reduceIte, Pi.one_apply, Matrix.one_mul, Matrix.mul_one]
    exact ⟨fun _ => trivial, trivial⟩

end Generic

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Odd.Record LabelProp
open Matrix

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σL : Fin T.letters → Lt)
  (G : Bool → ∀ x, Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ)
  (Z : ∀ x, Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ)
  (P Pg : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ)

/-- **The projectors of a list of reader layers commute with the letter operators** when the projectors do. -/
theorem gGenComm_portProj (R : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ)
    (hR : ∀ t, GLetterComm (fullCoords Φ σL) G Z fun x => R x t) :
    ∀ (Ls : List (Layer N W)) (tg : ℕ → ℕ), GGenComm (fullCoords Φ σL) G Z (portProj R Ls tg)
  | [], _ => gGenComm_one
  | ℓ :: Ls, tg => (gGenComm_single ℓ.pos _ (hR (tg 0))).mul (gGenComm_portProj R hR Ls fun m => tg (m + 1))

variable (hP : ∀ t, GLetterComm (fullCoords Φ σL) G Z fun x => P x t)
  (hPg : ∀ t, GLetterComm (fullCoords Φ σL) G Z fun x => Pg x t)

include hP hPg in
/-- The role projectors commute with the letter operators. -/
theorem gGenComm_roleProj (k : CompiledRole N W) :
    ∀ t, GLetterComm (fullCoords Φ σL) G Z fun x => roleProj P Pg k x t :=
  roleProj_rec P Pg (Q := fun R => ∀ t, GLetterComm (fullCoords Φ σL) G Z fun x => R x t) hP hPg k

include hP hPg in
/-- **The projectors of the input readers of an atom commute with the letter operators.** -/
theorem gGenComm_inProj (a : RefAtom (withReaders T.signature)) :
    GGenComm (fullCoords Φ σL) G Z (inProj roleOf Φ σL P Pg a) := by
  obtain ⟨i, r⟩ := a
  cases i using Fin.addCases with
  | left c =>
    simp only [inProj, Fin.addCases_left]
    split_ifs
    · exact gGenComm_portProj Φ σL G Z _ (gGenComm_roleProj Φ σL G Z P Pg hP hPg _) _ _
    · exact gGenComm_portProj Φ σL G Z _ hPg _ _
    · exact gGenComm_one
  | right _ =>
    simp only [inProj, Fin.addCases_right]
    exact gGenComm_one

include hP hPg in
/-- **The projectors of the output readers of an atom commute with the letter operators.** -/
theorem gGenComm_outProj (a : RefAtom (withReaders T.signature)) :
    GGenComm (fullCoords Φ σL) G Z (outProj ρ roleOf Φ σL P Pg a) := by
  obtain ⟨i, r⟩ := a
  cases i using Fin.addCases with
  | left c =>
    simp only [outProj, Fin.addCases_left]
    split_ifs
    · exact gGenComm_portProj Φ σL G Z _ (gGenComm_roleProj Φ σL G Z P Pg hP hPg _) _ _
    · exact gGenComm_one
  | right _ =>
    simp only [outProj, Fin.addCases_right]
    exact gGenComm_one

variable (hPl : ∀ x t s s', P x t s s' ≠ 0 → coordLabels Φ σL x s = coordLabels Φ σL x s')
  (hPgl : ∀ x t s s', Pg x t s s' ≠ 0 → coordLabels Φ σL x s = coordLabels Φ σL x s')
  (Ψr : ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
      Matrix (Φ.Idx (ofList σL ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList σL ((withReaders T.signature).input a.1)) b c) ℂ)

include hPl hPgl hP hPg in
/-- **The configured family satisfies the port laws with letter operators in Kronecker form** (Lemma 17.27 type Q)
when the Kronecker form of the fibre family of the atoms does and the projectors keep the labels and commute with the
letter operators. -/
theorem gHolds_cfgFamily (a : RefAtom (withReaders T.signature)) (b c : J₀) (r : QRel)
    (hraw : GHolds (fullCoords Φ σL) G Z (kronFam Φ σL Ψr a b c) r) :
    GHolds (fullCoords Φ σL) G Z (kronFam Φ σL (cfgFamily ρ roleOf Φ σL P Pg Ψr) a b c) r := by
  have e := kronFam_projFamily (outProj ρ roleOf Φ σL P Pg) (inProj roleOf Φ σL P Pg)
    (labelDiag_outProj ρ roleOf Φ σL P Pg hPl hPgl) (labelDiag_inProj roleOf Φ σL P Pg hPl hPgl) Ψr a b c
  rw [show cfgFamily ρ roleOf Φ σL P Pg Ψr = projFamily Φ σL (outProj ρ roleOf Φ σL P Pg)
    (inProj roleOf Φ σL P Pg) Ψr from rfl, e]
  exact gHolds_between _ (gGenComm_outProj ρ roleOf Φ σL G Z P Pg hP hPg a)
    (gGenComm_inProj roleOf Φ σL G Z P Pg hP hPg a) r hraw

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

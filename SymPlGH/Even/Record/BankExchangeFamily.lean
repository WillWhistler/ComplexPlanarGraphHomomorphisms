module

public import SymPlGH.Even.Record.ExchangeFamily
public import SymPlGH.Problem.Native.NativeThreeCodeBank
public import SymPlGH.Problem.Native.NativeProbeFromExchange

/-!
# The three codes of the record frame as a code family

Section 13 (the family `D_R`, `Q_L`, `Q_R` of Section 14 opens),
Sections 13 and 14.

The record frame of an even datum (`exists_originalGroupedRegularBank`) consists of three regular bank
factors (the code `Q_R` at the root of the right bank, `Q_L` at the root of the left bank, the fine
class code `D_R`), each with its placed self-exchange, and three placed mixed exchanges. With the
reflected rectangles for the reversed pairs (`NativeProbeExchange.inverse`) these are an
`ExchangeFamily` on the three codes (`BankFactors.exchangeFamily`), hence a `CodeFamily`
(`BankFactors.codeFamily`):

* the self-exchange of a factor is self-adjoint (`factor_exchange_adjoint`, from the factor's
  `adjoint` and `exchangeRead`) and fixes the copied diagonal (`factor_exchange_fixesCopy`, from
  `fixed`);
* the placed COPY and identity of each code are those of any of its probe placements
  (`factor_copy`, `factor_wire`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

/-- The three codes of the record frame: `Q_R`, `Q_L` and the fine class code `D_R`. -/
inductive BankCode
  | right
  | left
  | fine
  deriving DecidableEq

instance : Fintype BankCode :=
  ⟨{.right, .left, .fine}, by intro x; cases x <;> simp⟩

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {U : Type}

section Factor

variable {C : Type} [Fintype C] [DecidableEq C] [Nonempty C]

/-- The word of a regular bank factor. -/
abbrev factorWord (F : NativeRegularBankFactor D side colour U C) : Fin (F.width * 1) → Bool :=
  fun _ => F.shore

/-- The chart of the atoms of a regular bank factor. -/
abbrev factorChart (F : NativeRegularBankFactor D side colour U C) :
    Matrix (Fin (F.width * 1) → Fin l ⊕ Fin r) C ℂ :=
  Matrix.submatrix (F.placement.inclusion 1) id (Equiv.symm (oneCodeIndex C))

/-- The exchange of the factor is the reindexed seed exchange. -/
theorem factor_exchange_eq (F : NativeRegularBankFactor D side colour U C) :
    F.exchange.exchange = F.seed.exchange.submatrix (twoCodeIndex C).symm (twoCodeIndex C).symm := by
  rw [← F.exchangeRead]
  ext x y
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]

/-- The self-exchange of a factor is self-adjoint (Section 14: `S² = I` with `S` unitary). -/
theorem factor_exchange_adjoint (F : NativeRegularBankFactor D side colour U C) :
    F.exchange.exchangeᴴ = F.exchange.exchange := by
  rw [factor_exchange_eq, Matrix.conjTranspose_submatrix, F.adjoint]

/-- The self-exchange of a factor fixes the copied diagonal (`S Δ = Δ`, Section 14). -/
theorem factor_exchange_fixesCopy (F : NativeRegularBankFactor D side colour U C) :
    F.exchange.exchange * copyMatrix C = copyMatrix C := by
  ext ⟨u, v⟩ i
  have sym : ∀ p : C × C, (twoCodeIndex C).symm p = ![p.1, p.2] := fun _ => rfl
  have diag : (![i, i] : Fin 2 → C) = fun _ => i := by funext k; fin_cases k <;> rfl
  rw [Matrix.mul_apply, Finset.sum_eq_single (i, i)]
  · rw [factor_exchange_eq, Matrix.submatrix_apply, sym, sym]
    simp only
    rw [diag, F.fixed]
    simp only [copyMatrix, and_self, ↓reduceIte, mul_one]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ⟨by simpa using congrFun h1 0, by simpa using congrFun h1 1⟩ h2
    · obtain ⟨rfl, rfl⟩ := h2
      exact absurd diag h1
    · rfl
  · intro p _ hp
    simp only [copyMatrix]
    rw [ite_eq_right_iff.mpr, mul_zero]
    rintro ⟨h1, h2⟩
    exact absurd (Prod.ext h1 h2) hp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Appending two zero currents gives zero. -/
theorem zero_append_currents (n m : ℕ) :
    Fin.append (0 : Fin n → R.PortCurrent) (0 : Fin m → R.PortCurrent) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply]

/-- The placed COPY of a factor: that of a probe placement. -/
theorem factor_copy (F : NativeRegularBankFactor D side colour U C) (u : U) :
    coordinateCopy (C := C) ∈ D.residuePalette.currentCodeMapBank (factorWord F)
      (Fin.append (factorWord F) (factorWord F)) 0 (Fin.append 0 0) (factorChart F)
      (orderedProductChart (factorChart F) (factorChart F)) := by
  rw [zero_append_currents]
  exact ⟨(F.probes u).copy, (F.probes u).copyScale, (F.probes u).copyLive, (F.probes u).copyRead⟩

/-- The placed identity of a factor: that of a probe placement. -/
theorem factor_wire (F : NativeRegularBankFactor D side colour U C) (u : U) :
    (1 : Matrix C C ℂ) ∈ D.residuePalette.currentCodeMapBank (factorWord F) (factorWord F) 0 0
      (factorChart F) (factorChart F) :=
  ⟨(F.probes u).identity, (F.probes u).identityScale, (F.probes u).identityLive, by
    rw [Matrix.mul_one]; exact (F.probes u).identityRead⟩

end Factor

variable (CR CL CF : Type) [Fintype CR] [DecidableEq CR] [Nonempty CR] [Fintype CL] [DecidableEq CL]
  [Nonempty CL] [Fintype CF] [DecidableEq CF] [Nonempty CF]

/-- The atoms of the three codes. -/
abbrev BankAtoms : BankCode → Type
  | .right => CR
  | .left => CL
  | .fine => CF

instance : ∀ c, Fintype (BankAtoms CR CL CF c)
  | .right => inferInstanceAs (Fintype CR)
  | .left => inferInstanceAs (Fintype CL)
  | .fine => inferInstanceAs (Fintype CF)

instance : ∀ c, DecidableEq (BankAtoms CR CL CF c)
  | .right => inferInstanceAs (DecidableEq CR)
  | .left => inferInstanceAs (DecidableEq CL)
  | .fine => inferInstanceAs (DecidableEq CF)

instance : ∀ c, Nonempty (BankAtoms CR CL CF c)
  | .right => inferInstanceAs (Nonempty CR)
  | .left => inferInstanceAs (Nonempty CL)
  | .fine => inferInstanceAs (Nonempty CF)

/-- **The record frame** (`exists_originalGroupedRegularBank`): the three regular bank factors and
the three placed mixed exchanges `Q_R × Q_L`, `Q_R × D_R`, `Q_L × D_R`. -/
structure BankFactors (D : FramedProductData P R) (side : Bool) (colour : I ↪ Fin l ⊕ Fin r) (U : Type) where
  right : NativeRegularBankFactor D side colour U CR
  left : NativeRegularBankFactor D side colour U CL
  fine : NativeRegularBankFactor D side colour U CF
  rightLeft : NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
    (factorWord right) (factorWord left) (factorChart right) (factorChart left)
  rightFine : NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
    (factorWord right) (factorWord fine) (factorChart right) (factorChart fine)
  leftFine : NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
    (factorWord left) (factorWord fine) (factorChart left) (factorChart fine)

namespace BankFactors

variable {CR CL CF} (B : BankFactors CR CL CF D side colour U)

/-- The factor of each code. -/
def factor : (c : BankCode) → NativeRegularBankFactor D side colour U (BankAtoms CR CL CF c)
  | .right => B.right
  | .left => B.left
  | .fine => B.fine

variable (M : MarkedMirrorPlacement D.residuePalette) (conjK : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ t, D.presentation.field.complexEmbedding (conjK t) = star (D.presentation.field.complexEmbedding t))
  (edge : ∀ i j, D.presentation.field.complexEmbedding (D.presentation.block i j ^ (M.period - 1)) =
    star (D.presentation.field.complexEmbedding (D.presentation.block i j)))
  (left : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (M.leftLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get i a)))
  (right : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (M.rightLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get i a)))

/-- The placed exchanges of every ordered pair of codes: the factor's own exchange on the diagonal,
the three mixed exchanges and their reflected rectangles. -/
def exchange : (s t : BankCode) → NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
    (factorWord (B.factor s)) (factorWord (B.factor t)) (factorChart (B.factor s)) (factorChart (B.factor t))
  | .right, .right => B.right.exchange
  | .left, .left => B.left.exchange
  | .fine, .fine => B.fine.exchange
  | .right, .left => B.rightLeft
  | .right, .fine => B.rightFine
  | .left, .fine => B.leftFine
  | .left, .right => B.rightLeft.inverse M conjK keep edge left right
  | .fine, .right => B.rightFine.inverse M conjK keep edge left right
  | .fine, .left => B.leftFine.inverse M conjK keep edge left right

/-- The exchange of the inverse is the adjoint exchange. -/
theorem inverse_exchange {A B' : Type} [Fintype A] [DecidableEq A] [Fintype B'] [DecidableEq B']
    {a b : ℕ} {p : Fin a → Bool} {q : Fin b → Bool}
    {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B' ℂ}
    (G : NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding p q J K) :
    (G.inverse M conjK keep edge left right).exchange = G.exchangeᴴ := rfl

/-- The opposite exchange is the adjoint exchange. -/
theorem exchange_opposite (s t : BankCode) :
    (B.exchange M conjK keep edge left right t s).exchange =
      (B.exchange M conjK keep edge left right s t).exchangeᴴ := by
  cases s <;> cases t <;>
    simp only [exchange, inverse_exchange, Matrix.conjTranspose_conjTranspose, factor] <;>
    exact (factor_exchange_adjoint _).symm

/-- **The record frame as placed exchanges of supported probes.** -/
def exchangeFamily (u : U) : ExchangeFamily D.residuePalette BankCode where
  X := BankAtoms CR CL CF
  len c := (B.factor c).width * 1
  word c := factorWord (B.factor c)
  chart c := factorChart (B.factor c)
  isometry c := (B.factor c).probes u |>.chartIso
  copy c := factor_copy (B.factor c) u
  wire c := factor_wire (B.factor c) u
  exchange := B.exchange M conjK keep edge left right
  opposite := B.exchange_opposite M conjK keep edge left right
  fixesCopy s := by
    cases s <;> exact factor_exchange_fixesCopy _

/-- **The three codes of the record frame form a code family** (Section 13). -/
def codeFamily (u : U)
    (finite : ∀ {n : ℕ} (w : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette w).Finite) :
    CodeFamily BankCode :=
  (B.exchangeFamily M conjK keep edge left right u).codeFamily M edge left right conjK keep finite

/-- The crossing of the code family is the exchange. -/
theorem codeFamily_cross (u : U)
    (finite : ∀ {n : ℕ} (w : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette w).Finite)
    (s t : BankCode) :
    (B.codeFamily M conjK keep edge left right u finite).cross s t =
      (B.exchange M conjK keep edge left right s t).exchange := rfl

end BankFactors

end SymPlGH.Even.Record

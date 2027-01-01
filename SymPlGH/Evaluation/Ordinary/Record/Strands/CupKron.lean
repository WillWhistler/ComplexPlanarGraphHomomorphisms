module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KronLetterGauge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupMatchAlg

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cups and caps of the letters in Kronecker coordinates

See Section 17. The cup of a letter `x` (`LetterBends.cupF`) at the outer
label `l`, read in the Kronecker coordinates of the word `x* x`, is a matrix from the coordinates of `x` to those of
`x*` (`cupK`); its block between the coordinates of `x*` at `(a, b)` and those of `x` at `(b, a)` is `cupKB`. The cap
of `x` (the adjoint of the cup of `x*`) gives `capK` and `capKB` likewise.

In a gauge given on the letters the cup moves by the gauges of its two letters, `cupK ↦ V_{x*} cupK V_xᵀ`
(`cupK_ofLetters`), blockwise at every pair of labels (`totV_conj_apply`, `cupK_ofLetters_block`). The cap of `x` is
the adjoint of the cup of `x*`, so the cup of `x*` is read off the cap of `x` through the identification of the
double dual `x** = x` (`cupK_dual_of_cap`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix SymPlGH.OrderedCoordinateMatrix
open scoped Matrix BigOperators Kronecker

namespace Ribbon

section Kron

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σ' : Fin T.letters → ι) (B : LetterBends ρ F σ')

/-- **The cup of a letter in Kronecker coordinates** at the outer label `l`: the entry of its fibre at `(l, l)`
between the Kronecker coordinates of `x* x` and the unit coordinate. -/
def cupK (x : CompiledLetter N) (l : J₀) :
    Matrix (Fin (pdim Φ (someL σ') (ρ.letter (CompiledLetter.dualL x)))) (Fin (pdim Φ (someL σ') (ρ.letter x))) ℂ :=
  fun s' s => (kronAt Φ (someL σ') [ρ.letter (CompiledLetter.dualL x), ρ.letter x] l l * cupFamily ρ Φ σ' B x l l *
    (kronAt Φ (someL σ') [] l l)ᴴ) (s', (s, ())) ()

/-- **The cap of a letter in Kronecker coordinates** at the outer label `l`. -/
def capK (x : CompiledLetter N) (l : J₀) :
    Matrix (Fin (pdim Φ (someL σ') (ρ.letter x))) (Fin (pdim Φ (someL σ') (ρ.letter (CompiledLetter.dualL x)))) ℂ :=
  fun s s' => (kronAt Φ (someL σ') [] l l * Φ.map ⟨B.capF x, (B.capF_real x).mem⟩ l l *
    (kronAt Φ (someL σ') [ρ.letter x, ρ.letter (CompiledLetter.dualL x)] l l)ᴴ) () (s, (s', ()))

/-- **The block of the cup of a letter** between the coordinates of `x*` at `(a, b)` and those of `x` at `(b, a)`. -/
def cupKB (x : CompiledLetter N) (a b : J₀) :
    Matrix (Φ.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.dualL x)))) a b)
      (Φ.Idx (.letter (someL σ' (ρ.letter x))) b a) ℂ :=
  fun i' i => cupK ρ Φ σ' B x a (totEquiv Φ (someL σ') _ ⟨(a, b), i'⟩) (totEquiv Φ (someL σ') _ ⟨(b, a), i⟩)

/-- **The block of the cup of `A`**, on the coordinates of `A` at `(a, b)` and at `(b, a)`. -/
def cupKBA (a b : J₀) :
    Matrix (Φ.Idx (.letter (someL σ' (ρ.letter .even))) a b) (Φ.Idx (.letter (someL σ' (ρ.letter .even))) b a) ℂ :=
  cupKB ρ Φ σ' B .even a b

/-- **The block of the cup of the typed `X`**, on the coordinates of its dual at `(a, b)` and of `X` at `(b, a)`. -/
def cupKBX0 (a b : J₀) :
    Matrix (Φ.Idx (.letter (someL σ' (ρ.letter (.odd true)))) a b)
      (Φ.Idx (.letter (someL σ' (ρ.letter (.odd false)))) b a) ℂ :=
  cupKB ρ Φ σ' B (.odd false) a b

/-- **The block of the cup of the dual of the typed `X`**, on the coordinates of `X` at `(a, b)` and of its dual at
`(b, a)`. -/
def cupKBX1 (a b : J₀) :
    Matrix (Φ.Idx (.letter (someL σ' (ρ.letter (.odd false)))) a b)
      (Φ.Idx (.letter (someL σ' (ρ.letter (.odd true)))) b a) ℂ :=
  cupKB ρ Φ σ' B (.odd true) a b

/-- **The block of the cup of a line**, on the coordinates of the dual line at `(a, b)` and of the line at `(b, a)`. -/
def cupKBL (r : Fin N) (o : Bool) (a b : J₀) :
    Matrix (Φ.Idx (.letter (someL σ' (ρ.letter (.line (-r) (!o))))) a b)
      (Φ.Idx (.letter (someL σ' (ρ.letter (.line r o)))) b a) ℂ :=
  cupKB ρ Φ σ' B (.line r o) a b

/-- **The block of the cap of a letter** between the coordinates of `x` at `(b, a)` and those of `x*` at `(a, b)`. -/
def capKB (x : CompiledLetter N) (b a : J₀) :
    Matrix (Φ.Idx (.letter (someL σ' (ρ.letter x))) b a)
      (Φ.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.dualL x)))) a b) ℂ :=
  fun i i' => capK ρ Φ σ' B x b (totEquiv Φ (someL σ') _ ⟨(b, a), i⟩) (totEquiv Φ (someL σ') _ ⟨(a, b), i'⟩)

/-- The Kronecker entry of the adjoint of a map from the empty word, carried along an equality of its first letter,
is the conjugate of the entry of the map at the carried coordinate. -/
theorem kron_cast_adjoint (u u' v : Fin T.letters) (h : u = u')
    (M : Mat F.dim .empty (ofList (someL σ') [u, v])) (hM : M ∈ F.homSpan .empty (ofList (someL σ') [u, v]))
    (hM' : cast (congrArg (fun X => Mat F.dim X .empty) (congrArg (fun w => ofList (someL σ') [w, v]) h)) Mᴴ ∈
      F.homSpan (ofList (someL σ') [u', v]) .empty) (l : J₀)
    (s : Fin (pdim Φ (someL σ') u')) (s' : Fin (pdim Φ (someL σ') v)) :
    (kronAt Φ (someL σ') [] l l *
        Φ.map ⟨cast (congrArg (fun X => Mat F.dim X .empty) (congrArg (fun w => ofList (someL σ') [w, v]) h)) Mᴴ,
          hM'⟩ l l * (kronAt Φ (someL σ') [u', v] l l)ᴴ) () (s, (s', ())) =
      star ((kronAt Φ (someL σ') [u, v] l l * Φ.map ⟨M, hM⟩ l l * (kronAt Φ (someL σ') [] l l)ᴴ)
        ((Equiv.cast (congrArg (fun w => Fin (pdim Φ (someL σ') w)) h)).symm s, (s', ())) ()) := by
  subst h
  have hadj : Φ.map ⟨Mᴴ, hM'⟩ l l = (Φ.map ⟨M, hM⟩ l l)ᴴ := Φ.map_adjoint ⟨M, hM⟩ l l
  show (kronAt Φ (someL σ') [] l l * Φ.map ⟨Mᴴ, hM'⟩ l l * (kronAt Φ (someL σ') [u, v] l l)ᴴ) () (s, (s', ())) = _
  rw [hadj, ← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rfl

/-- **The cup of the dual letter is read off the cap of the letter**: the cap of `x` is the adjoint of the cup of
`x*`, through the identification of the double dual. -/
theorem cupK_dual_of_cap (x : CompiledLetter N) (l : J₀) (s : Fin (pdim Φ (someL σ') (ρ.letter x)))
    (s' : Fin (pdim Φ (someL σ') (ρ.letter (CompiledLetter.dualL x)))) :
    capK ρ Φ σ' B x l s s' =
      star (cupK ρ Φ σ' B (CompiledLetter.dualL x) l
        ((Equiv.cast (congrArg (fun w => Fin (pdim Φ (someL σ') w))
          (congrArg ρ.letter (CompiledLetter.dualL_dualL x)))).symm s) s') :=
  kron_cast_adjoint Φ σ' (ρ.letter (CompiledLetter.dualL (CompiledLetter.dualL x))) (ρ.letter x)
    (ρ.letter (CompiledLetter.dualL x)) (congrArg ρ.letter (CompiledLetter.dualL_dualL x))
    (B.cupF (CompiledLetter.dualL x)) (B.cupF_real (CompiledLetter.dualL x)).mem (B.capF_real x).mem l s s'

/-- **The coordinates of a letter carried along an equality of letters.** -/
def letterCast {u u' : Fin T.letters} (h : u = u') (a b : J₀) :
    Φ.Idx (.letter (someL σ' u)) a b ≃ Φ.Idx (.letter (someL σ' u')) a b :=
  Equiv.cast (congrArg (fun w => Φ.Idx (.letter (someL σ' w)) a b) h)

omit [NeZero N] in
/-- The numbering of the total fibre commutes with carrying the coordinates along an equality of letters. -/
theorem totEquiv_cast {u u' : Fin T.letters} (h : u = u') (a b : J₀) (i : Φ.Idx (.letter (someL σ' u')) a b) :
    (Equiv.cast (congrArg (fun w => Fin (pdim Φ (someL σ') w)) h)).symm (totEquiv Φ (someL σ') u' ⟨(a, b), i⟩) =
      totEquiv Φ (someL σ') u ⟨(a, b), (letterCast Φ σ' h a b).symm i⟩ := by
  subst h
  rfl

/-- **The block of the cup of the dual letter is the transposed block of the cup of the letter** when the cap of the
letter is the adjoint of its cup, through the identification of the double dual. -/
theorem cupKB_dual_of_cap (x : CompiledLetter N) (a b : J₀)
    (hC2 : capKB ρ Φ σ' B x b a = (cupKB ρ Φ σ' B x a b)ᴴ)
    (j : Φ.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.dualL (CompiledLetter.dualL x))))) b a)
    (i' : Φ.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.dualL x)))) a b) :
    cupKB ρ Φ σ' B (CompiledLetter.dualL x) b a j i' =
      cupKB ρ Φ σ' B x a b i'
        (letterCast Φ σ' (congrArg ρ.letter (CompiledLetter.dualL_dualL x)) b a j) := by
  have h := congrFun (congrFun hC2 (letterCast Φ σ' (congrArg ρ.letter (CompiledLetter.dualL_dualL x)) b a j)) i'
  simp only [capKB, conjTranspose_apply] at h
  rw [cupK_dual_of_cap, totEquiv_cast Φ σ' (congrArg ρ.letter (CompiledLetter.dualL_dualL x)),
    Equiv.symm_apply_apply] at h
  have h' := congrArg star h
  rw [star_star, star_star] at h'
  exact h'

/-- **The conjugated cup of the dual letter undoes the cup of the letter**: the product is the matrix of the
identification of the double dual, when the cup is unitary and the cap of the letter is the adjoint of its cup. -/
theorem dualCup_mul (x : CompiledLetter N) (a b : J₀)
    (hC1 : (cupKB ρ Φ σ' B x a b)ᴴ * cupKB ρ Φ σ' B x a b = 1)
    (hC2 : capKB ρ Φ σ' B x b a = (cupKB ρ Φ σ' B x a b)ᴴ) :
    (cupKB ρ Φ σ' B (CompiledLetter.dualL x) b a).map star * cupKB ρ Φ σ' B x a b =
      matchMat (letterCast Φ σ' (congrArg ρ.letter (CompiledLetter.dualL_dualL x)) b a).symm := by
  ext j i
  rw [Matrix.mul_apply]
  simp only [map_apply, cupKB_dual_of_cap ρ Φ σ' B x a b hC2]
  have e := congrFun (congrFun hC1 (letterCast Φ σ' (congrArg ρ.letter (CompiledLetter.dualL_dualL x)) b a j)) i
  rw [Matrix.mul_apply] at e
  simp only [conjTranspose_apply] at e
  rw [e, Matrix.one_apply, matchMat]
  exact if_congr ⟨fun e' => by rw [← e', Equiv.symm_apply_apply], fun e' => by rw [e', Equiv.apply_symm_apply]⟩
    rfl rfl

end Kron

section Gauge

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader)
  (V : ∀ (y : Option ι) (a b : J₀), Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
  (hV : ∀ y a b, (V y a b)ᴴ * V y a b = 1 ∧ V y a b * (V y a b)ᴴ = 1)
  (σ' : Fin T.letters → ι) (B : LetterBends ρ F σ')

omit [NeZero N] in
/-- **The cup of a letter in a gauge given on the letters** moves by the gauges of its two letters,
`cupK ↦ V_{x*} cupK V_xᵀ`. -/
theorem cupK_ofLetters (x : CompiledLetter N) (l : J₀) :
    cupK ρ (P.gauge (FibreGauge.ofLetters R V hV)).fibre σ' B x l =
      totV P V (someL σ') (ρ.letter (CompiledLetter.dualL x)) * cupK ρ P.fibre σ' B x l *
        (totV P V (someL σ') (ρ.letter x))ᵀ := by
  have hcup : cupFamily ρ (P.gauge (FibreGauge.ofLetters R V hV)).fibre σ' B x l l =
      cupFamily ρ P.fibre σ' B x l l := by
    show letterU R V (ofList (someL σ') [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) l l *
        R.map ⟨B.cupF x, (B.cupF_real x).mem⟩ l l * (letterU R V (ofList (someL σ') []) l l)ᴴ = _
    rw [letterU_ofList, letterU_ofList, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    rfl
  refine funext fun (s' : Fin (pdim P.fibre (someL σ') (ρ.letter (CompiledLetter.dualL x)))) =>
    funext fun (s : Fin (pdim P.fibre (someL σ') (ρ.letter x))) => ?_
  simp only [cupK]
  rw [kronAt_ofLetters, kronAt_ofLetters, hcup]
  show (wordV P V (someL σ') [ρ.letter (CompiledLetter.dualL x), ρ.letter x] *
      kronAt P.fibre (someL σ') [ρ.letter (CompiledLetter.dualL x), ρ.letter x] l l *
      cupFamily ρ P.fibre σ' B x l l * (wordV P V (someL σ') [] * kronAt P.fibre (someL σ') [] l l)ᴴ) (s', (s, ())) () =
    (totV P V (someL σ') (ρ.letter (CompiledLetter.dualL x)) * cupK ρ P.fibre σ' B x l *
      (totV P V (someL σ') (ρ.letter x))ᵀ) s' s
  have hw0 : wordV P V (someL σ') [] = 1 := rfl
  rw [hw0, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [wordV, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fintype.sum_unique,
    kroneckerMap_apply, Matrix.one_apply_eq, mul_one, Finset.sum_mul, cupK]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [show (default : Unit) = () from rfl, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [NeZero N] in
/-- **The block of the cup of a letter in a gauge given on the letters** is its old block conjugated by the gauges
of its two letters at the labels of the block. -/
theorem cupK_ofLetters_block (x : CompiledLetter N) (l m : J₀)
    (j' : R.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.dualL x)))) l m)
    (j : R.Idx (.letter (someL σ' (ρ.letter x))) m l) :
    cupK ρ (P.gauge (FibreGauge.ofLetters R V hV)).fibre σ' B x l
        (totEquiv P.fibre (someL σ') _ ⟨(l, m), j'⟩) (totEquiv P.fibre (someL σ') _ ⟨(m, l), j⟩) =
      (V (someL σ' (ρ.letter (CompiledLetter.dualL x))) l m * cupKB ρ P.fibre σ' B x l m *
        (V (someL σ' (ρ.letter x)) m l)ᵀ) j' j := by
  rw [cupK_ofLetters ρ P V hV σ' B x l]
  exact totV_conj_apply P V (someL σ') _ _ _ l m m l j' j

end Gauge

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

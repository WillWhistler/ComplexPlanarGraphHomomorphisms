module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompareReading

/-!
# Labelled frames of two copies of the atoms

See Lemmas 17.26 and 17.24. At tuples of `k + k` tags, the copy `b` of an atom reads the
half `b` of the tuple (`halfTuple`), at the label paths of its own faces. Labelled frames at tuples of `k` tags
give labelled frames of the two copies (`AtomRelL.copies`, `AtomFramesL.copies`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Fibre

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {n : ℕ} {σ' : Fin n → ι}
  {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} {κ : P.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] {s : Fin n → ℕ} {σ : P.K →+* P.K}
  {A : Type} {inp out : A → List (Fin n)} {S : Set A} {k : ℕ}
  {M : (Fin k → Fin d) → ∀ a, Path J₀ (inp a) → Path J₀ (out a) →
    Matrix (WordIdx (strandDim (d := sd) s) (out a)) (WordIdx (strandDim (d := sd) s) (inp a)) P.K}
  {W : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **Labelled frames of two copies of the atoms** at tuples of `k + k` tags, the copy `b` reading the half `b`. -/
def AtomRelL.copies (R : AtomRelL Φ C σ' P κ e s S k M W) :
    AtomRelL Φ C σ' P κ e s (inp := fun x : Bool × A => inp x.2) (out := fun x => out x.2) {x | x.2 ∈ S} (k + k)
      (fun u x => M (halfTuple x.1 u) x.2) W where
  legs x := R.legs x.2
  idx x i := (if x.1 then k else 0) + R.idx x.2 i
  idx_lt x hx i := by
    have := R.idx_lt x.2 hx i
    cases x.1 <;> simp <;> omega
  Ψ x := R.Ψ x.2
  G x := R.G x.2
  G_real x := R.G_real x.2
  dec x := R.dec x.2
  rel u x hx p q h := by
    rw [R.rel _ x.2 hx p q h]
    have ht := tagPointAt_half (ι := ι) (e := e) x.1 u (R.idx x.2) (R.idx_lt x.2 hx)
    congr 1
    unfold fibreBlkΨ
    beta_reduce
    rw [ht]

/-- **Labelled frames with reflections of two copies of the atoms.** -/
def AtomFramesL.copies (F : AtomFramesL Φ C σ' P κ e s σ S k M W) :
    AtomFramesL Φ C σ' P κ e s σ (inp := fun x : Bool × A => inp x.2) (out := fun x => out x.2) {x | x.2 ∈ S}
      (k + k) (fun u x => M (halfTuple x.1 u) x.2) W where
  toAtomRelL := F.toAtomRelL.copies
  relR u x hx q p h := by
    rw [F.relR _ x.2 hx q p h]
    have ht := tagPointAt_half (ι := ι) (e := e) x.1 u (F.idx x.2) (F.idx_lt x.2 hx)
    congr 1
    unfold fibreBlkΨ
    dsimp only [AtomRelL.copies]
    rw [ht]

end Fibre

end SymPlGH.Evaluation.Ordinary.TypedRecord

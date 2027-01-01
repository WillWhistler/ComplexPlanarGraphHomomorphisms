module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FrameGram

/-!
# Frames of atoms from the reading of their strand matrices in the frames

See Section 17. With frames
of the letters satisfying the Gram condition, the relation (E) of an atom and of its reflected copy follow from
three facts (`AtomFrames.ofReading`):
* **the reading**: the strand matrix read between the frames of an input path and an output path with common end
  labels is the fibre block of the map with code legs at the tags of the atom;
* **the output range**: the strand matrix sends the frame of an input path into the span of the frames of the
  output paths with its end labels;
* **the input range**: its adjoint sends the frame of an output path into the span of the frames of the input paths
  with its end labels.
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

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

open Classical in
/-- The fibre blocks of a family at common end labels, zero elsewhere. -/
def endsBlk {A : Type} {inp out : A → List (Fin n)}
    (Ψ : ∀ a (b c : J₀), Matrix (Φ.Idx (ofList (someL σ') (out a)) b c) (Φ.Idx (ofList (someL σ') (inp a)) b c) ℂ)
    (a : A) (p : Path J₀ (inp a)) (q : Path J₀ (out a)) :
    Matrix (WordIdx (pdim Φ (someL σ')) (out a)) (WordIdx (pdim Φ (someL σ')) (inp a)) ℂ :=
  if EndsAgree p q then fibreBlkΨ Φ (someL σ') Ψ a p q else 0

/-- The end blocks vanish when the ends do not match. -/
theorem endsBlk_of_not {A : Type} {inp out : A → List (Fin n)}
    (Ψ : ∀ a (b c : J₀), Matrix (Φ.Idx (ofList (someL σ') (out a)) b c) (Φ.Idx (ofList (someL σ') (inp a)) b c) ℂ)
    (a : A) (p : Path J₀ (inp a)) (q : Path J₀ (out a)) (h : ¬ EndsAgree p q) : endsBlk Ψ a p q = 0 := by
  classical
  unfold endsBlk
  simp only [h, ↓reduceIte]

/-- The fitting diagonal fixes the end block. -/
theorem fitDiag_mul_endsBlk {A : Type} {inp out : A → List (Fin n)}
    (Ψ : ∀ a (b c : J₀), Matrix (Φ.Idx (ofList (someL σ') (out a)) b c) (Φ.Idx (ofList (someL σ') (inp a)) b c) ℂ)
    (a : A) (p : Path J₀ (inp a)) (q : Path J₀ (out a)) :
    fitDiag Φ (someL σ') (out a) q * endsBlk Ψ a p q = endsBlk Ψ a p q := by
  classical
  unfold endsBlk
  split_ifs
  · exact fitDiag_mul_fibreBlkΨ _ a p q
  · exact Matrix.mul_zero _

open Classical in
/-- **Frames with reflections of a set of atoms from the reading of their strand matrices** (Lemma 17.19): frames
with the Gram condition, the strand matrix read between the frames of paths with common end labels the fibre block
of the map with code legs at the tags, and the output and input ranges. The blocks are the fibre blocks at common
end labels. -/
def AtomFrames.ofReading {A : Type} {inp out : A → List (Fin n)} {S : Set A} {k : ℕ}
    {M : (Fin k → Fin d) → ∀ a, Matrix (WordIdx (strandDim (d := sd) s) (out a))
      (WordIdx (strandDim (d := sd) s) (inp a)) P.K}
    {W : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (hW : LetterGram Φ (someL σ') W) (hσ : ∀ z, κ (σ z) = star (κ z))
    (legs : A → ℕ) (idx : ∀ a, Fin (legs a) → ℕ) (hidx : ∀ a ∈ S, ∀ i, idx a i < k)
    (Ψ : ∀ a, PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') (out a)) b c) (Φ.Idx (ofList (someL σ') (inp a)) b c) ℂ)
    (G : ∀ a, Mat F.dim (ofList (someL σ') (inp a)) (.tensor (ofList (someL σ') (out a)) (kWord (legs a))))
    (hG : ∀ a, RReal (G a)) (hdec : ∀ a, LegDecomp C (G a) (hG a).mem (Ψ a))
    (hread : ∀ t, ∀ a ∈ S, ∀ (p : Path J₀ (inp a)) (q : Path J₀ (out a)), EndsAgree p q →
      (wordFrame W (out a) q)ᴴ * (M t a).map κ * wordFrame W (inp a) p =
        fibreBlkΨ Φ (someL σ') (fun a => Ψ a (tagPointAt ι e t (idx a))) a p q)
    (hout : ∀ t, ∀ a ∈ S, ∀ p : Path J₀ (inp a), ∑ q : Path J₀ (out a),
      (if EndsAgree p q then wordFrame W (out a) q * ((wordFrame W (out a) q)ᴴ *
        ((M t a).map κ * wordFrame W (inp a) p)) else 0) = (M t a).map κ * wordFrame W (inp a) p)
    (hin : ∀ t, ∀ a ∈ S, ∀ q : Path J₀ (out a), ∑ p : Path J₀ (inp a),
      (if EndsAgree p q then wordFrame W (inp a) p * ((wordFrame W (inp a) p)ᴴ *
        (((M t a).map κ)ᴴ * wordFrame W (out a) q)) else 0) = ((M t a).map κ)ᴴ * wordFrame W (out a) q) :
    AtomFrames Φ C σ' P κ e s σ S k M W :=
  let R : AtomRel Φ C σ' P κ e s S k M W :=
    { legs := legs
      idx := idx
      idx_lt := hidx
      Ψ := Ψ
      G := G
      G_real := hG
      dec := hdec
      blk := fun t => endsBlk (fun a => Ψ a (tagPointAt ι e t (idx a)))
      rel := fun t a ha p => by
        rw [← hout t a ha p]
        refine Finset.sum_congr rfl fun q _ => ?_
        unfold endsBlk
        by_cases hpq : EndsAgree p q
        · simp only [hpq, ↓reduceIte]
          rw [← hread t a ha p q hpq, Matrix.mul_assoc]
        · simp only [hpq, ↓reduceIte, Matrix.mul_zero]
      ends := fun t a _ p q j i h => by
        by_contra hpq
        rw [endsBlk_of_not _ a p q hpq] at h
        exact h rfl
      fibre := fun t a _ p q h0 h1 => by
        unfold endsBlk
        exact ite_eq_left_of_eq_true _ _ (eq_true ⟨h0, h1⟩) }
  AtomFrames.ofAdjointEnds R hσ
    (fun t a _ p q q' hq hq' => horth_of_gram hW
      (fun q => endsBlk (fun a => Ψ a (tagPointAt ι e t (idx a))) a p q)
      (fun q => fitDiag_mul_endsBlk _ a p q) q q' (hq.1.trans hq'.1.symm))
    hin

end Fibre

end SymPlGH.Evaluation.Ordinary.TypedRecord

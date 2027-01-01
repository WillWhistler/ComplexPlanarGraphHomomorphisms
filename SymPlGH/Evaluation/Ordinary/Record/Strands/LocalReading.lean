module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.TestReading
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledLegPoints
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreReflect

@[expose] public section

attribute [local simp] Function.swap

/-!
# Values of closed expressions as fibre readings from relations at the atoms

See Lemma 17.26 and Theorem 17.23. Let a closed plane expression over any atoms carry
strand matrices at every tuple of tags, related by frames to a family of blocks keeping the end labels (the
relation (E) at every atom). If at every pair of label paths with common end labels the block of every atom is the
fibre block of a map with code legs read at the tags of the atom (`tagPointAt`), the coordinate value of the
expression read at the tuples is a fibre reading (`value_mem_readingFunctions_local`). No condition on the
expression as a whole enters: the relation of the blocks to the fibre is checked atom by atom. The squared norm of
the state of an expression from the empty word is the case of the expression followed by its reflected copy; the
maps of the reflected atoms are the adjoints with the legs bent back (`normSq_mem_readingFunctions_local`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix
open scoped Matrix Kronecker BigOperators

/-! ## Agreement of blocks at common end labels -/

section Blocks

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {A : Type} {inp out : A → List (Fin n)}
  {dim : Fin n → ℕ} {K : Type} [CommRing K]

/-- **The labelled evaluation sees the blocks only at common end labels.** -/
theorem lvalB_congr_ends
    {blk blk' : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K} :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
      (∀ a ∈ PExpr.atoms e, ∀ p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) → blk a p q = blk' a p q) →
        lvalB blk e = lvalB blk' e
  | _, _, .atom k, h => by
    funext x y
    show (if x.1 0 = y.1 0 ∧ x.1 (Fin.last _) = y.1 (Fin.last _) then blk k y.1 x.1 x.2 y.2 else 0) =
      (if x.1 0 = y.1 0 ∧ x.1 (Fin.last _) = y.1 (Fin.last _) then blk' k y.1 x.1 x.2 y.2 else 0)
    split_ifs with hc
    · rw [h k (by simp [PExpr.atoms]) y.1 x.1 hc.1 hc.2]
    · rfl
  | _, _, .id _, _ => rfl
  | _, _, .comp f g, h => by
    show lvalB blk g * lvalB blk f = lvalB blk' g * lvalB blk' f
    rw [lvalB_congr_ends f fun a ha => h a (List.mem_append_left _ ha),
      lvalB_congr_ends g fun a ha => h a (List.mem_append_right _ ha)]
  | _, _, .tensor f g, h => by
    have hf := lvalB_congr_ends f fun a ha => h a (List.mem_append_left _ ha)
    have hg := lvalB_congr_ends g fun a ha => h a (List.mem_append_right _ ha)
    funext x y
    simp only [lvalB, hf, hg]

end Blocks

/-! ## Positions of the legs -/

section Positions

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} (legs : A → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)

/-- **Every leg of an expression reads a position of a leg of one of its atoms.** -/
theorem posIdx_lt {k : ℕ} : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
    (∀ a ∈ PExpr.atoms e, ∀ i, idx a i < k) → ∀ j, posIdx legs idx e j < k
  | _, _, .atom a, h, j => h a (by simp [PExpr.atoms]) j
  | _, _, .id _, _, j => j.elim0
  | _, _, .comp f g, h, j =>
    appendR_mem (fun x => x < k) _ _ (posIdx_lt g fun a ha => h a (List.mem_append_right _ ha))
      (posIdx_lt f fun a ha => h a (List.mem_append_left _ ha)) j
  | _, _, .tensor f g, h, j =>
    appendR_mem (fun x => x < k) _ _ (posIdx_lt f fun a ha => h a (List.mem_append_left _ ha))
      (posIdx_lt g fun a ha => h a (List.mem_append_right _ ha)) j

end Positions

section Fibre

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp) {O : CodeOps F}
  {n : ℕ} (σ' : Fin n → ι)
  {d : ℕ} [NeZero d] (P : SymPlGH.Statement.Presentation d) (κ : P.K →+* ℂ) (e : Fin d ≃ Fin Dp)
  {sd : ℕ} [NeZero sd] (s : Fin n → ℕ) {A : Type} {inp out : A → List (Fin n)}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable (ι) in
/-- **The point of the legs of an atom at a tuple of tags**: the leg `i` at the tag in the position `pos i`. -/
def tagPointAt {k : ℕ} (t : Fin k → Fin d) {m : ℕ} (pos : Fin m → ℕ) : PIdx Dp (kWord (ι := ι) m) :=
  (kIdx ι Dp m).symm fun i => e ((List.ofFn t).getD (pos i) 0)

end Fibre

end SymPlGH.Evaluation.Ordinary.TypedRecord

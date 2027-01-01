module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.PrefixReading

/-!
# The squared norms of the bent layers as fibre readings

Lemma 17.26 (the partial trace `M_z(u,v) = Σ_{l,r} t(l,u,r) conj(t(l,v,r))` over the
outer words), Lemmas 17.27 and 17.24.

On strands the cup of a letter `x` is the program of `s x` nested identity cups (`letterCupMat`). The nested cups of
a word flatten to the nested identity cups on its strands (`flatten_cupsE`), so the bent layer of an operation
(`bentE`) flattens to the bent template of its layer read at the tuple (`flatten_bentE`). Hence the squared norm of
the state of every bent layer of the compiled expression, read at tuples of tags, is a fibre reading when the atoms
of the operations and the cups of the letters have frames with reflections (`bent_mem_frames`).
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

section Flatten

variable {n : ℕ} {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (s : Fin n → ℕ)

/-- The atoms of a left embedding are the embedded atoms. -/
theorem atoms_embedL {A B : Type} {inp out : A → List (Fin n)} {inp' out' : B → List (Fin n)} :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
      PExpr.atoms (PExpr.embedL (inp' := inp') (out' := out') e) = (PExpr.atoms e).map Sum.inl
  | _, _, .atom _ => rfl
  | _, _, .id _ => rfl
  | _, _, .comp f g => by simp [PExpr.embedL, PExpr.atoms, atoms_embedL f, atoms_embedL g]
  | _, _, .tensor f g => by simp [PExpr.embedL, PExpr.atoms, atoms_embedL f, atoms_embedL g]

end Flatten

namespace Ribbon

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W)

section Cups

variable {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (s : Fin T.letters → ℕ) (par : Fin sd → ZMod 2)

/-- **The strand matrix of the cup of a letter**: the kernel of `s x` nested identity cups, from the empty word to
the strands of `x* x`. -/
def letterCupMat (x : CompiledLetter N) :
    Matrix (WordIdx (strandDim (d := sd) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
      (WordIdx (strandDim (d := sd) s) []) K :=
  fun y _ => kern par (cupsAt 0 (s (ρ.letter x))) (toListS s _ y) []

variable {s}

variable (s)

variable {m R D : ℕ} [NeZero R] [NeZero D] (Tab : Fin m → Matrix (Fin sd) (Fin sd) K)
  (tab : Fin R → Config D → Fin m × ZMod 2) (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))

end Cups

/-! ## The squared norms of the bent layers -/

section Fibre

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {m R : ℕ} [NeZero R] (s : Fin T.letters → ℕ) (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))
  {d : ℕ} [NeZero d] (κ : L.K →+* ℂ)
  {sd : ℕ} [NeZero sd] (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K)
  (tab : Fin R → Config d → Fin m × ZMod 2) (par : Fin sd → ZMod 2) (σ : L.K →+* L.K)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp) {O : CodeOps F}
  (σ' : Fin T.letters → ι) (e : Fin d ≃ Fin Dp)

end Fibre

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

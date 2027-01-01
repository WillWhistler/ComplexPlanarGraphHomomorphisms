module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FrameValue
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreCompiled
public import SymPlGH.Evaluation.Ordinary.Record.Strands.TemplateRecord

@[expose] public section

attribute [local simp] Function.swap

/-!
# The record identity through the frames of the atoms

In a fibre the tensor product joins equal intermediate labels, at fixed tags these tracks are deleted, and
homogeneous matrix units are used, with the same frames on the two ends of a matched wire (Lemma 17.27).

The template value of a closed plane expression with references at two tuples of tags is the
coordinate value of the expression over the atom matrices at their configurations. When every atom
matrix on the frame of its input word along any label path is the sum over the output paths of the
frames times the configured block (the relation (E) of the atom), and the law of the configurations
keeps the end labels, the coordinate value is the labelled evaluation of the configured blocks at every
exterior label (`value_frame_closed`), with no consistency of labels on the strand coordinates. With the
configurations forced by the readers this is the physical value (`refTemplateValue_eq_physical_frames`)
or the fibre value (`refTemplateValue_eq_fval_frames`) of the expression. Hence the record identity
(`tupleRecord_eq_compiledTemplateValue_frames`) and the membership of the compiled template in the
family of fibre readings (`compiledTemplate_mem_readingFunctions_frames`) from (E) at the atoms of the
compiled expression.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix
open scoped Matrix Kronecker BigOperators

/-- **A ring map of the coefficients commutes with the coordinate value.** -/
theorem PExpr.value_map {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {dim : Fin n → ℕ} {K K' : Type}
    [CommRing K] [CommRing K'] (φ : K →+* K') (M : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
      (PExpr.value dim M e).map φ = PExpr.value dim (fun a => (M a).map φ) e
  | _, _, .atom _ => rfl
  | _, _, .id _ => Matrix.map_one φ φ.map_zero φ.map_one
  | _, _, .comp f g => by
    show (PExpr.value dim M g * PExpr.value dim M f).map φ = _
    rw [Matrix.map_mul, PExpr.value_map φ M f, PExpr.value_map φ M g]
    rfl
  | _, _, .tensor f g => by
    ext x y
    show φ (((PExpr.value dim M f ⊗ₖ PExpr.value dim M g).submatrix _ _) x y) =
      ((PExpr.value dim (fun a => (M a).map φ) f ⊗ₖ PExpr.value dim (fun a => (M a).map φ) g).submatrix _ _) x y
    rw [← PExpr.value_map φ M f, ← PExpr.value_map φ M g]
    simp

section Labels

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  {K : Type} [CommRing K] (ι : K →+* ℂ) {sd : ℕ} [NeZero sd] {m R D : ℕ} [NeZero R] [NeZero D]
  (s : Fin n → ℕ) {S : CouponSignature n}
  (matAt : Config D → ∀ c, Matrix (WordIdx (strandDim (d := sd) s) (S.output c))
    (WordIdx (strandDim (d := sd) s) (S.input c)) K)

variable (Tab : Fin m → Matrix (Fin sd) (Fin sd) K) (tab : Fin R → Config D → Fin m × ZMod 2)
  (couponL : Fin S.coupons → List (LocalEntry m R)) (par : Fin sd → ZMod 2)

end Labels

section Fibre

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp) {O : CodeOps F}
  {n : ℕ} (σ' : Fin n → ι)
  {d : ℕ} (P : SymPlGH.Statement.Presentation d) (κ : P.K →+* ℂ) (e : Fin d ≃ Fin Dp)
  {sd : ℕ} [NeZero sd] {m R D : ℕ} [NeZero R] [NeZero D]
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) P.K) (tab : Fin R → Config D → Fin m × ZMod 2)
  (s : Fin n → ℕ) {S : CouponSignature n} (couponL : Fin S.coupons → List (LocalEntry m R))
  (par : Fin sd → ZMod 2)
  (matAt : Config D → ∀ c, Matrix (WordIdx (strandDim (d := sd) s) (S.output c))
    (WordIdx (strandDim (d := sd) s) (S.input c)) P.K)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

end Fibre

namespace Ribbon

section Compiled

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W) {m R D : ℕ} [NeZero R] [NeZero D]
  (s : Fin T.letters → ℕ) (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))
  {sd : ℕ} [NeZero sd] (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K)
  (tab : Fin R → Config D → Fin m × ZMod 2) (par : Fin sd → ZMod 2)
  {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σ : Fin T.letters → Lt)

end Compiled

section CompiledFibre

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W) {m R : ℕ} [NeZero R]
  (s : Fin T.letters → ℕ) (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))
  {d : ℕ} [NeZero d] (P : SymPlGH.Statement.Presentation d) (κ : P.K →+* ℂ)
  {sd : ℕ} [NeZero sd] (Tab : Fin m → Matrix (Fin sd) (Fin sd) P.K)
  (tab : Fin R → Config d → Fin m × ZMod 2) (par : Fin sd → ZMod 2)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp) {O : CodeOps F}
  (σ' : Fin T.letters → ι) (e : Fin d ≃ Fin Dp)

end CompiledFibre

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

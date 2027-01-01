module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CouponTables
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelPropagation

/-!
# Plane expressions with tag references and their templates

See Lemma 17.27.

A **plane expression with references** (`RefExpr S`) places coupons of the signature `S` (the roles
and the readers), each with three tag references: its configuration at two tuples of tags is read
from them. Its **template** (`RefExpr.template`) is the list of its coupon programs with the
references placed, the right factor of a tensor product shifted past the strands of the left factor.
At two tuples of tags the template has the strand value of the expression whose coupons are read at
their configurations (`refTemplateValue_eq_value`): the template value of a plane expression with
references is the value of the configured plane expression.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open scoped BigOperators Matrix Kronecker

variable {n : ℕ}

/-- A coupon of a signature with three tag references. -/
abbrev RefAtom (S : CouponSignature n) : Type := Fin S.coupons × TagRefs

/-- **Plane expressions with references** over a signature: coupons with tag references. -/
abbrev RefExpr (S : CouponSignature n) : List (Fin n) → List (Fin n) → Type :=
  PExpr (RefAtom S) (fun a => S.input a.1) (fun a => S.output a.1)

/-! ## Shifted template entries -/

/-- A template entry with references shifted by `k` slots. -/
def shiftRef {m R : ℕ} (k : ℕ) (e : RefEntry m R) : RefEntry m R :=
  ((e.1.1, k + e.1.2.1, e.1.2.2), e.2)

variable {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] {m R D : ℕ} [NeZero R] [NeZero D]
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) K) (tab : Fin R → Config D → Fin m × ZMod 2)

/-! ## Flattening of plane expressions over atoms -/

section Flatten

variable (par : Fin sd → ZMod 2) (s : Fin n → ℕ) {A : Type} {inp out : A → List (Fin n)}

/-- **The strand program of a plane expression over atoms**, from the programs of its atoms. -/
def PExpr.flatten (prog : A → List (Move K sd)) :
    ∀ {u v : List (Fin n)}, PExpr A inp out u v → List (Move K sd)
  | _, _, .atom a => prog a
  | _, _, .id _ => []
  | _, _, .comp f g => PExpr.flatten prog f ++ PExpr.flatten prog g
  | _, _, .tensor (v := v) f g => PExpr.flatten prog f ++ (PExpr.flatten prog g).map (shiftMove (strandLen s v))

/-- **Ribbon form of the atoms**: the matrix of every atom is the kernel of its program on the strands
of its words. -/
structure AtomForm (M : ∀ a, Matrix (WordIdx (strandDim (d := sd) s) (out a)) (WordIdx (strandDim (d := sd) s) (inp a)) K)
    (prog : A → List (Move K sd)) : Prop where
  inRange : ∀ a, InRange (prog a) (strandLen s (inp a))
  widthOut : ∀ a, Strand.widthOut (prog a) (strandLen s (inp a)) = strandLen s (out a)
  mat_eq : ∀ a y x, M a y x = kern par (prog a) (toListS s _ y) (toListS s _ x)

variable {s} {M : ∀ a, Matrix (WordIdx (strandDim (d := sd) s) (out a)) (WordIdx (strandDim (d := sd) s) (inp a)) K}
  {prog : A → List (Move K sd)}

/-- **The value of a plane expression over atoms is the kernel of its strand program.** -/
theorem PExpr.flatten_spec (hR : AtomForm par s M prog) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
      InRange (PExpr.flatten s prog e) (strandLen s u) ∧
        Strand.widthOut (PExpr.flatten s prog e) (strandLen s u) = strandLen s v ∧
        ∀ y x, PExpr.value (strandDim (d := sd) s) M e y x =
          kern par (PExpr.flatten s prog e) (toListS s v y) (toListS s u x)
  | _, _, .atom a => ⟨hR.inRange a, hR.widthOut a, hR.mat_eq a⟩
  | _, _, .id w => by
    refine ⟨trivial, rfl, fun y x => ?_⟩
    simp only [PExpr.value, PExpr.flatten, kern, run, List.foldl_nil, delta, Matrix.one_apply]
    by_cases h : y = x
    · subst h; simp
    · have h' : toListS s w y ≠ toListS s w x := fun h' => h (toListS_injective s w h')
      simp [h, h']
  | u, w, .comp (v := v) f g => by
    obtain ⟨hf₁, hf₂, hf₃⟩ := PExpr.flatten_spec hR f
    obtain ⟨hg₁, hg₂, hg₃⟩ := PExpr.flatten_spec hR g
    refine ⟨inRange_append _ _ _ hf₁ (by rw [hf₂]; exact hg₁), ?_, fun y x => ?_⟩
    · simp only [PExpr.flatten, widthOut_append, hf₂, hg₂]
    · simp only [PExpr.value, Matrix.mul_apply, hf₃, hg₃, PExpr.flatten]
      rw [kern_append par _ _ _ _ (by rw [length_toListS]; exact hf₁)]
      rw [sum_toListS s v (fun l => kern par (PExpr.flatten s prog g) (toListS s w y) l *
        kern par (PExpr.flatten s prog f) l (toListS s u x))]
      rw [length_toListS, hf₂]
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g => by
    obtain ⟨hf₁, hf₂, hf₃⟩ := PExpr.flatten_spec hR f
    obtain ⟨hg₁, hg₂, hg₃⟩ := PExpr.flatten_spec hR g
    have hf' := inRange_add _ hf₁ (strandLen s u')
    have hg' := inRange_shift _ hg₁ (strandLen s v)
    refine ⟨?_, ?_, fun y x => ?_⟩
    · simp only [PExpr.flatten, strandLen_append]
      refine inRange_append _ _ _ hf'.1 ?_
      rw [hf'.2, hf₂]; exact hg'.1
    · simp only [PExpr.flatten, strandLen_append, widthOut_append, hf'.2, hf₂, hg'.2, hg₂]
    · simp only [PExpr.value, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hf₃, hg₃, PExpr.flatten,
        toListS_append]
      have hl : (toListS s v (appendEquiv (strandDim (d := sd) s) v v' y).1).length = strandLen s v :=
        length_toListS _ _ _
      conv_rhs => rw [← hl]
      rw [kern_tensor par _ _ _ _ _ _ (by rw [length_toListS]; exact hf₁)
        (by rw [length_toListS, length_toListS, hf₂])]

/-- **A closed plane expression over atoms has the value of its strand program.** -/
theorem PExpr.value_eq_strandValue (hR : AtomForm par s M prog) (e : PExpr A inp out [] []) :
    PExpr.value (strandDim (d := sd) s) M e () () = Strand.value par (PExpr.flatten s prog e) :=
  (PExpr.flatten_spec par hR e).2.2 () ()

end Flatten

/-! ## Templates -/

section Template

variable (s : Fin n → ℕ) {S : CouponSignature n} (couponL : Fin S.coupons → List (LocalEntry m R))

/-- **The template of a plane expression with references**: the coupon programs with their
references placed, the right factor of a tensor product shifted past the strands of the left. -/
def RefExpr.template : ∀ {u v : List (Fin n)}, RefExpr S u v → List (RefEntry m R)
  | _, _, .atom a => (couponL a.1).map (placeEntry a.2)
  | _, _, .id _ => []
  | _, _, .comp f g => RefExpr.template f ++ RefExpr.template g
  | _, _, .tensor (v := v) f g => RefExpr.template f ++ (RefExpr.template g).map (shiftRef (strandLen s v))

variable (par : Fin sd → ZMod 2)
  (matAt : Config D → ∀ c, Matrix (WordIdx (strandDim (d := sd) s) (S.output c))
    (WordIdx (strandDim (d := sd) s) (S.input c)) K)

/-- The matrix of a coupon with references at two tuples of tags: its padded array at its
configuration. -/
def atomMat (z : List (Fin D) × List (Fin D)) (a : RefAtom S) :
    Matrix (WordIdx (strandDim (d := sd) s) (S.output a.1)) (WordIdx (strandDim (d := sd) s) (S.input a.1)) K :=
  matAt (refConfig z a.2) a.1

end Template

end SymPlGH.Evaluation.Ordinary.TypedRecord

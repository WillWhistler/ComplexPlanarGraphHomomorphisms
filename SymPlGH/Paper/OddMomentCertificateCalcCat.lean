module

public import SymPlGH.Paper.OddMomentCertificateCalcIso

/-!
# Maps between strings of the calculus

Section 43.2. Maps between strings of wires of the calculus are flat matrices in the box of the
dimensions of the strings: composites (`Calc.C`), juxtapositions (`Calc.J`), identities (`Calc.I`)
and adjoints (`Calc.A`), with the identities of matrices (associativity, the interchange of composition
and juxtaposition, units, adjoints) stated for strings.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.OddMomentCertificate

open SymPlGH.Decision.Compile
open scoped BigOperators

namespace Calc

variable (K : Calc)

/-- The composite `g f` of `f : X → Y` and `g : Y → Z`. -/
def C (X Y Z : List Lt) (g f : FM) : FM := fmul (K.sz Z) (K.sz Y) (K.sz X) g f

/-- The juxtaposition `f ⊗ g : X X' → Y Y'` of `f : X → Y` and `g : X' → Y'`. -/
def J (X Y X' Y' : List Lt) (f g : FM) : FM := fkron (K.sz Y) (K.sz X) (K.sz Y') (K.sz X') f g

/-- The identity of a string. -/
def I (X : List Lt) : FM := fid (K.sz X)

/-- The adjoint `f^* : Y → X` of `f : X → Y`. -/
def A (X Y : List Lt) (f : FM) : FM := fadj (K.sz Y) (K.sz X) f

/-- `f : X → Y` vanishes outside its box. -/
def B (X Y : List Lt) (f : FM) : Prop := Boxed (K.sz Y) (K.sz X) f

/-- The box of `f : X → Y`. -/
def Bx (X Y : List Lt) (f : FM) : FM := fbox (K.sz Y) (K.sz X) f

variable {K}

theorem C_assoc (W X Y Z : List Lt) (h g f : FM) :
    K.C W Y Z h (K.C W X Y g f) = K.C W X Z (K.C X Y Z h g) f := by
  unfold C; rw [fmul_assoc]

theorem C_I_l {X Y : List Lt} {f : FM} (hf : K.B X Y f) : K.C X Y Y (K.I Y) f = f := fmul_fid_left hf

theorem C_I_r {X Y : List Lt} {f : FM} (hf : K.B X Y f) : K.C X X Y f (K.I X) = f := fmul_fid_right hf

theorem C_I_l' (X Y : List Lt) (f : FM) : K.C X Y Y (K.I Y) f = K.Bx X Y f := by
  unfold C I Bx
  rw [← fmul_fbox_right, fmul_fid_left (boxed_fbox _ _ _)]

theorem C_I_r' (X Y : List Lt) (f : FM) : K.C X X Y f (K.I X) = K.Bx X Y f := by
  unfold C I Bx
  rw [← fmul_fbox_left, fmul_fid_right (boxed_fbox _ _ _)]

theorem C_Bx_l (X Y Z : List Lt) (g f : FM) : K.C X Y Z (K.Bx Y Z g) f = K.C X Y Z g f := fmul_fbox_left _ _ _ _ _

theorem C_Bx_r (X Y Z : List Lt) (g f : FM) : K.C X Y Z g (K.Bx X Y f) = K.C X Y Z g f := fmul_fbox_right _ _ _ _ _

theorem J_Bx_l (X Y X' Y' : List Lt) (f g : FM) : K.J X Y X' Y' (K.Bx X Y f) g = K.J X Y X' Y' f g :=
  fkron_fbox_left _ _ _ _ _ _

theorem J_Bx_r (X Y X' Y' : List Lt) (f g : FM) : K.J X Y X' Y' f (K.Bx X' Y' g) = K.J X Y X' Y' f g :=
  fkron_fbox_right _ _ _ _ _ _

theorem B_C (X Y Z : List Lt) (g f : FM) : K.B X Z (K.C X Y Z g f) := boxed_fmul _ _ _ _ _

theorem B_J (X Y X' Y' : List Lt) (f g : FM) : K.B (X ++ X') (Y ++ Y') (K.J X Y X' Y' f g) :=
  (boxed_fkron _ _ _ _ _ _).mono (K.sz_append _ _).symm (K.sz_append _ _).symm

theorem B_I (X : List Lt) : K.B X X (K.I X) := boxed_fid _

theorem B_A (X Y : List Lt) (f : FM) : K.B Y X (K.A X Y f) := boxed_fadj _ _ _

theorem B_Bx (X Y : List Lt) (f : FM) : K.B X Y (K.Bx X Y f) := boxed_fbox _ _ _

theorem Bx_of_B {X Y : List Lt} {f : FM} (h : K.B X Y f) : K.Bx X Y f = f := fbox_of_boxed h

/-- **The interchange of composition and juxtaposition.** -/
theorem J_C (X Y Z X' Y' Z' : List Lt) (g f g' f' : FM) :
    K.C (X ++ X') (Y ++ Y') (Z ++ Z') (K.J Y Z Y' Z' g g') (K.J X Y X' Y' f f') =
      K.J X Z X' Z' (K.C X Y Z g f) (K.C X' Y' Z' g' f') := by
  unfold C J
  rw [K.sz_append, K.sz_append, K.sz_append, fmul_fkron]

theorem J_assoc (X Y X' Y' X'' Y'' : List Lt) (f g h : FM) :
    K.J (X ++ X') (Y ++ Y') X'' Y'' (K.J X Y X' Y' f g) h = K.J X Y (X' ++ X'') (Y' ++ Y'') f (K.J X' Y' X'' Y'' g h) := by
  unfold J
  rw [K.sz_append, K.sz_append, K.sz_append, K.sz_append, fkron_assoc]

theorem J_I (X Y : List Lt) : K.J X X Y Y (K.I X) (K.I Y) = K.I (X ++ Y) := by
  unfold J I; rw [fkron_fid, K.sz_append]

theorem A_C (X Y Z : List Lt) (g f : FM) : K.A X Z (K.C X Y Z g f) = K.C Z Y X (K.A X Y f) (K.A Y Z g) := by
  unfold A C; rw [fadj_fmul]

theorem A_J (X Y X' Y' : List Lt) (f g : FM) :
    K.A (X ++ X') (Y ++ Y') (K.J X Y X' Y' f g) = K.J Y X Y' X' (K.A X Y f) (K.A X' Y' g) := by
  unfold A J; rw [K.sz_append, K.sz_append, fadj_fkron]

theorem A_I (X : List Lt) : K.A X X (K.I X) = K.I X := fadj_fid _

theorem A_A {X Y : List Lt} {f : FM} (h : K.B X Y f) : K.A Y X (K.A X Y f) = f := fadj_fadj h

theorem A_A' (X Y : List Lt) (f : FM) : K.A Y X (K.A X Y f) = K.Bx X Y f := by
  unfold A Bx; rw [← fadj_fbox (K.sz Y) (K.sz X) f, fadj_fadj (boxed_fbox _ _ _)]

theorem A_Bx (X Y : List Lt) (f : FM) : K.A X Y (K.Bx X Y f) = K.A X Y f := fadj_fbox _ _ _

theorem J_I_C_l (X Y Z W : List Lt) (g f : FM) :
    K.J X Z W W (K.C X Y Z g f) (K.I W) = K.C (X ++ W) (Y ++ W) (Z ++ W) (K.J Y Z W W g (K.I W)) (K.J X Y W W f (K.I W)) := by
  rw [J_C, C_I_l (B_I W)]

theorem J_I_C_r (W X Y Z : List Lt) (g f : FM) :
    K.J W W X Z (K.I W) (K.C X Y Z g f) = K.C (W ++ X) (W ++ Y) (W ++ Z) (K.J W W Y Z (K.I W) g) (K.J W W X Y (K.I W) f) := by
  rw [J_C, C_I_l (B_I W)]

/-- The two ways of writing `f ⊗ g` as a composite. -/
theorem J_split (X Y X' Y' : List Lt) (f g : FM) :
    K.J X Y X' Y' f g = K.C (X ++ X') (Y ++ X') (Y ++ Y') (K.J Y Y X' Y' (K.I Y) g) (K.J X Y X' X' f (K.I X')) := by
  rw [J_C, C_I_l', C_I_r', J_Bx_l, J_Bx_r]

theorem J_split' (X Y X' Y' : List Lt) (f g : FM) :
    K.J X Y X' Y' f g = K.C (X ++ X') (X ++ Y') (Y ++ Y') (K.J X Y Y' Y' f (K.I Y')) (K.J X X X' Y' (K.I X) g) := by
  rw [J_C, C_I_l', C_I_r', J_Bx_l, J_Bx_r]

end Calc

end SymPlGH.Paper.OddMomentCertificate

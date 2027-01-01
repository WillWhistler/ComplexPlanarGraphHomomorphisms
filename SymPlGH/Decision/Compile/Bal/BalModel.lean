module

public import SymPlGH.Decision.Compile.Bal.Shape
public import SymPlGH.Decision.Compile.Bal.BalCat
public import SymPlGH.Decision.Compile.Bal.BalProj

/-!
# The balanced word category as a model of a shape

Section 43. The balanced word category of letters over a reference, with its flat
reading (`BalData.flatCat`), is a model of every shape whose letter sizes are the sizes of the
letters, whose reference has the dimension of the basis, and whose action slots hold the flat
actions of the basis on the letters (`BalData.model`): the letter `c` of the model is the word of the
code `c`, the flat projection of a single code is the identity, and the flat projection and the
actions of a longer list are given by the balanced product of its first code and the rest
(`BalData.fProgram_cons`, `fL_append`, `fR_append`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Compile

namespace BalData

variable (D : BalData)

/-- The size of a one-letter list is the dimension of the letter. -/
theorem szL_single (c : ℕ) : szL D.dimU [c] = D.dimU c := by simp [szL]

/-- The flat projection of a single code is the identity. -/
theorem fProgram_single (c : ℕ) : D.fP [c] = fid (D.dimU c) := by
  show matE (D.bnum (leafW c)) (D.bnum (leafW c)) (BalObj.bP D.A (leafW c)) = _
  have h1 : BalObj.bP D.A (leafW c) = 1 := by
    cases c <;> rfl
  rw [h1, matE_one, wflatU_leafW, szL_single]

/-- **The flat projection of a list** is the balanced product of its first code and the rest. -/
theorem fProgram_cons (c : ℕ) (l : List ℕ) (hl : l ≠ []) :
    D.fP (c :: l) = ∑ i ∈ Finset.range D.F.k, fkron (D.dimU c) (D.dimU c) (szL D.dimU l) (szL D.dimU l)
      (fmul (D.dimU c) (D.dimU c) (D.dimU c) (D.fR [c] i) (fid (D.dimU c)))
      (fmul (szL D.dimU l) (szL D.dimU l) (szL D.dimU l) (D.fL l i) (D.fP l)) := by
  show D.flatP (canonW (c :: l)) = _
  rw [canonW_cons hl, flatP_tensor, wflatU_leafW, wflatU_canonW l hl, Finset.sum_range]
  unfold ptens
  rw [szL_single]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show D.flatP (leafW c) = D.fP [c] from rfl, fProgram_single]
  rfl

variable {s : Shape} {A : ℕ → FM}

/-- **The balanced word category as a model of a shape**, when the shape lists the sizes of the
letters, the dimension of the reference and the flat actions of its basis on the letters. -/
def model (hk : D.F.k = s.kdim) (hdim : ∀ g, D.dim g = s.dim g)
    (hL : ∀ c, ∀ i < s.kdim, D.fL [c] i = fbox (s.cdim c) (s.cdim c) (s.mat A (s.actLIdx c i)))
    (hR : ∀ c, ∀ i < s.kdim, D.fR [c] i = fbox (s.cdim c) (s.cdim c) (s.mat A (s.actRIdx c i))) :
    Model s A where
  C := BalObj D.A
  d := BalObj.monoidalDagger D.A
  r := D.flatCat
  Lt c := ⟨leafW c⟩
  ol_Lt c _ := wflatU_leafW c
  u_eq := rfl
  dim_eq c _ := by
    cases c with
    | zero => exact hk
    | succ g => exact hdim g
  lact_one c _ := hL c
  ract_one c _ := hR c
  lact_cons c l hl i := D.fL_append [c] l (by simp) hl i |>.trans (by rw [szL_single]; rfl)
  ract_cons c l hl i := D.fR_append [c] l (by simp) hl i |>.trans (by rw [szL_single]; rfl)
  fProgram_single := D.fProgram_single
  fProgram_cons c l hl := (D.fProgram_cons c l hl).trans (by rw [hk]; rfl)

/-- **The balanced word category is a full model**: the sizes and the actions of every code are those of the
shape. -/
theorem model_full (hk : D.F.k = s.kdim) (hdim : ∀ g, D.dim g = s.dim g)
    (hL : ∀ c, ∀ i < s.kdim, D.fL [c] i = fbox (s.cdim c) (s.cdim c) (s.mat A (s.actLIdx c i)))
    (hR : ∀ c, ∀ i < s.kdim, D.fR [c] i = fbox (s.cdim c) (s.cdim c) (s.mat A (s.actRIdx c i))) :
    (D.model hk hdim hL hR).Full where
  dim c := by
    cases c with
    | zero => exact hk
    | succ g => exact hdim g
  lact := hL
  ract := hR

end BalData

end SymPlGH.Decision.Compile.Bal

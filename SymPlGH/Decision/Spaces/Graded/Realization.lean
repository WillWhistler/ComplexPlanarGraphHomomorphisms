module

public import SymPlGH.Decision.Spaces.Graded.GenN
public import SymPlGH.Decision.Spaces.Graded.GenNBend
public import SymPlGH.Decision.Spaces.Graded.GInputs
public import SymPlGH.Decision.Compile.Bal.Graded.StringProg
public import SymPlGH.Decision.Spaces.Pair.BimFunctor

/-!
# The realization of the graded data at a corner, with bounds

See Section 44. A realization of the graded data of a word problem with the generators `G` of its whole
category consists of graded checks with a prescribed factor list, input letters and possibly bridges, together with
the bounds that the graded certificate reads: every presented object (the wraps of the unit and of the letters, the
objects `B_r` of the rules and the objects `A_Z` of the input letters) has at most `N` summands, each on a word of at
most `W` leaves (`PresLe`); there are at most `N` input letters and bridge indices; the objects named by outer codes
(the grading letters and their conjugates, the objects `B_r`, `A_Z` and the bridges `D_i`, `D'_i`) have bimodules of
at most `Dm` coordinates under the realization `Gb`; and every membership of Section 44 has a
generating expression of at most `E` constructors on every block (`MemN`, `ProjN` of `GenN`): the outside actions at
the unit and at the letters, the wraps of the generators, the second cups, the range projections of the presented
objects, the checks of the rules at the unit and at the letters, the overlap comparisons of Lemma 44.1 at every
string of at most `Wo` letters, and the range projections of the input letters (Section 44).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)
  {κ Λ : Type} (R : κ → C) (D : Λ → C)
  (G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y))
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (Gb : BimFunctor d F)

/-- **A presented object of bounded size**: at most `N` summands, each on a word of at most `W` leaves, the empty
leaves included (Section 44). -/
def PresLe (N W : ℕ) (A : PObj (genWordCat d G)) : Prop := Fintype.card A.ι ≤ N ∧ ∀ i, wleaves (A.P i) ≤ W

/-- The number of coordinates of the bimodule of an object under the realization. -/
def bdim (X : C) : ℕ := Fintype.card (Gb.obj X).bim.ι

/-- **The realization of the graded data at a corner** (Section 44 and Theorem 44.4): graded checks with the factor
list `fac`, input letters and possibly bridges, whose presented objects have at most `N` summands of at most `W`
leaves, with at most `N` input letters and bridge indices, the objects named by outer codes with bimodules of at
most `Dm` coordinates, and every membership the graded certificate witnesses with a generating expression of at
most `E` constructors on every block, the overlap comparisons at every string of at most `Wo` letters. -/
structure GradedRealization (fac : List ℕ) (N W Wo E Dm : ℕ) where
  gc : GradedChecks (d := d) G
  inp : GradedInputs G gc
  brg : Option (Bridges d R D)
  fac_eq : Compile.Bal.Graded.FactorsC.fac gc.Φ = fac
  inp_fin : Fintype inp.ι
  inp_card : @Fintype.card inp.ι inp_fin ≤ N
  brg_card : ∀ br ∈ brg, @Fintype.card br.I br.fin ≤ N
  wrap_len : ∀ a, PresLe d R D G N W (gc.ltr a).W.unit.obj ∧ ∀ l, PresLe d R D G N W ((gc.ltr a).W.letter l).obj
  B_len : ∀ r h, PresLe d R D G N W (gc.Rs.B r h)
  A_len : ∀ z, PresLe d R D G N W (inp.A z)
  dim_s : ∀ a, bdim d Gb (gc.ltr a).g.s ≤ Dm ∧ bdim d Gb (gc.ltr a).g.sb ≤ Dm
  dim_B : ∀ r h, bdim d Gb (gc.Rs.B r h).X ≤ Dm
  dim_A : ∀ z, bdim d Gb (inp.A z).X ≤ Dm
  dim_D : ∀ br ∈ brg, ∀ i, bdim d Gb (br.Db i) ≤ Dm ∧ bdim d Gb (br.Db' i) ≤ Dm
  rhoU : ∀ a, MemN d R D G E (A := ((gc.ltr a).W.unit.obj.tensor (gc.ltr a).W.unit.obj))
    (B := (gc.ltr a).W.unit.obj) ((gc.ltr a).g.rho (𝟙_ C))
  ellU : ∀ a, MemN d R D G E (A := ((gc.ltr a).W.unit.obj.tensor (gc.ltr a).W.unit.obj))
    (B := (gc.ltr a).W.unit.obj) ((gc.ltr a).g.ell (𝟙_ C))
  rhoL : ∀ a l, MemN d R D G E (A := (((gc.ltr a).W.letter l).obj.tensor (gc.ltr a).W.unit.obj))
    (B := ((gc.ltr a).W.letter l).obj) ((gc.ltr a).g.rho (gl R D l))
  ellL : ∀ a l, MemN d R D G E (A := ((gc.ltr a).W.unit.obj.tensor ((gc.ltr a).W.letter l).obj))
    (B := ((gc.ltr a).W.letter l).obj) ((gc.ltr a).g.ell (gl R D l))
  gens : ∀ a X Y, ∀ f ∈ G X Y, MemN d R D G E (A := ((gc.ltr a).W.wp (gc.ltr a).hW X).1.obj)
    (B := ((gc.ltr a).W.wp (gc.ltr a).hW Y).1.obj) ((gc.ltr a).g.Fm f)
  cupR : ∀ a, MemN d R D G E (A := PObj.ofWord (genWordCat d G) .empty)
    (B := ((gc.ltr a).W.wp (gc.ltr a).hW .empty).1.obj)
    ((gc.ltr a).cupR ≫ (gc.ltr a).g.s ◁ (λ_ (gc.ltr a).g.sb).inv)
  wrap_proj : ∀ a, ProjN d R D G E (gc.ltr a).W.unit.obj ∧ ∀ l, ProjN d R D G E ((gc.ltr a).W.letter l).obj
  B_proj : ∀ r h, ProjN d R D G E (gc.Rs.B r h)
  A_proj : ∀ z, ProjN d R D G E (inp.A z)
  nmem : ∀ r h, MemN d R D G E (A := ((gc.Rs.rd r h).U.F (PObj.ofWord _ .empty)).tensor (gc.Rs.B r h))
      (B := (gc.Rs.B r h).tensor ((gc.Rs.rd r h).U'.F (PObj.ofWord _ .empty))) ((gc.Rs.rd r h).N (𝟙_ C)) ∧
    ∀ l, MemN d R D G E (A := ((gc.Rs.rd r h).U.F (PObj.ofWord _ (.letter l))).tensor (gc.Rs.B r h))
      (B := (gc.Rs.B r h).tensor ((gc.Rs.rd r h).U'.F (PObj.ofWord _ (.letter l)))) ((gc.Rs.rd r h).N (gl R D l))
  ovl : ∀ (w : List (GLetter gc.Φ.n)), w.length ≤ Wo → ∀ (s₁ s₂ : StepD gc.Φ w) (x : List (GLetter gc.Φ.n))
      (H : SPath gc.Φ s₁.out) (J : SPath gc.Φ s₂.out) (hH : (SPath.step s₁ H).last = x)
      (hJ : (SPath.step s₂ J).last = x),
      MemN d R D G E (A := (SPath.step s₂ J).obj gc.Rs)
        (B := ((SPath.step s₁ H).obj gc.Rs).tensor (strS gc.ltr x).pv)
        ((strS gc.ltr x).bend (d.adjoint ((SPath.step s₂ J).mapTo gc.Rs hJ) ≫ (SPath.step s₁ H).mapTo gc.Rs hH))
  inp_proj : ∀ z, MemN d R D G E (A := inp.A z) (B := (inp.A z).tensor (strS gc.ltr (inp.v z)).pv)
    ((strS gc.ltr (inp.v z)).bend (d.adjoint (inp.e z) ≫ inp.e z))

end SymPlGH.Decision.Spaces.Graded

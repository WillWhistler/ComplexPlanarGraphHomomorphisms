module

public import SymPlGH.Decision.Compile.Bal.OddCol.DecOKSlots
public import SymPlGH.Decision.Compile.Bal.OddCol.GradOK
public import SymPlGH.Decision.Compile.Bal.EncInv

/-!
# The identities of the decoding and of the grading part do not read the further identities

See Section 44. The further identities a completion lists for the checks of the decoding (`decEx`), for
its decoding slots (`decIds`) and for its grading part (`gradEx`) are computed from the shape through its letters, its
matrices and its encoding blocks, never through its further identities: at an extension completed by universal
diagram lists they are those of the same extension without further identities (`decEx_ex`, `decIds_ex`,
`gradEx_ex`). So the completion may list them among its own further identities.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

universe u v

section Prim

variable (s : Shape) (tl : List DSlot) (ex : List (List MTok × List MTok)) (A : ℕ → FM) (g : GPart)

local notation "S1" => Shape.fillUniv (Shape.extend s tl ex)
local notation "S0" => Shape.fillUniv (Shape.extend s tl [])

/-- Replacing the identities and queries of an extension by no further identities is replacing them on the
shape with the appended entries. -/
theorem withMEQ_extend_nil (e : List (List MTok × List MTok)) (qs : List (List ℕ × List ℕ × List (List ℕ))) :
    (s.extend tl []).withMEQ (s.extend tl []).mats e qs = s.withMEQ (s.mats ++ tl.map DSlot.entry) e qs := rfl

/-- A function of shapes that reads neither the further identities nor the queries takes the same value at an
extension completed by universal diagram lists, whatever its further identities. -/
theorem ex_of_withMEQ {α : Sort*} (f : Shape → α) (h : ∀ (t : Shape) e qs, f (t.withMEQ t.mats e qs) = f t) :
    f S1 = f S0 :=
  (congrArg f ((Shape.extend_fillUniv_eq_withMEQ s tl ex).trans (withMEQ_extend_nil s tl _ _).symm)).trans
    ((h _ _ _).trans ((h _ _ _).symm.trans
      (congrArg f ((Shape.extend_fillUniv_eq_withMEQ s tl []).trans (withMEQ_extend_nil s tl _ _).symm)).symm))

/-- The letter table does not depend on the further identities. -/
theorem ltabOf_ex : ltabOf S1 g = ltabOf S0 g := ex_of_withMEQ s tl ex (ltabOf · g) fun _ _ _ => rfl

/-- The required identities do not depend on the further identities. -/
theorem reqIds_ex : reqIds S1 g = reqIds S0 g := ex_of_withMEQ s tl ex (reqIds · g) fun _ _ _ => rfl

/-- The grading slots do not depend on the further identities. -/
theorem slotsG_ex : slotsG S1 g = slotsG S0 g := ex_of_withMEQ s tl ex (slotsG · g) fun _ _ _ => rfl

/-- The required memberships do not depend on the further identities. -/
theorem reqMems_ex : reqMems S1 g = reqMems S0 g := ex_of_withMEQ s tl ex (reqMems · g) fun _ _ _ => rfl

/-- The answer tests do not depend on the further identities. -/
theorem ansTestsAll_ex (lay : Cols.ColsLayout) : ansTestsAll S1 g lay = ansTestsAll S0 g lay :=
  ex_of_withMEQ s tl ex (ansTestsAll · g lay) fun _ _ _ => rfl

section WithMEQ

variable (t : Shape) (e : List (List MTok × List MTok)) (qs : List (List ℕ × List ℕ × List (List ℕ)))

/-- The decoding entries do not depend on the further identities and queries of a shape. -/
theorem decEntsAt_withMEQ (bas la lY : List ℕ) (ℓ r i k : ℕ) (p q : List ℕ) :
    decEntsAt (t.withMEQ t.mats e qs) g bas la lY ℓ r i k p q = decEntsAt t g bas la lY ℓ r i k p q := by
  simp only [decEntsAt, encBlocks_withMEQ]
  rfl

/-- The decoding entries of a layout do not depend on the further identities and queries of a shape. -/
theorem decEntsLay_withMEQ (lay : Cols.ColsLayout) :
    decEntsLay (t.withMEQ t.mats e qs) g lay = decEntsLay t g lay := by
  simp only [decEntsLay, decEnts, decEntsAt_withMEQ g t e qs]
  rfl

/-- The decomposition identities do not depend on the further identities and queries of a shape. -/
theorem decIds_withMEQ (lay : Cols.ColsLayout) (base n : ℕ) :
    decIds (t.withMEQ t.mats e qs) A g lay base n = decIds t A g lay base n := by
  unfold decIds
  rw [decEntsLay_withMEQ g t e qs lay]
  rfl

end WithMEQ

/-- The decoding entries do not depend on the further identities. -/
theorem decEntsAt_ex (bas la lY : List ℕ) (ℓ r i k : ℕ) (p q : List ℕ) :
    decEntsAt S1 g bas la lY ℓ r i k p q = decEntsAt S0 g bas la lY ℓ r i k p q :=
  ex_of_withMEQ s tl ex (decEntsAt · g bas la lY ℓ r i k p q) fun t e qs =>
    decEntsAt_withMEQ g t e qs bas la lY ℓ r i k p q

/-- The decoding entries of a layout do not depend on the further identities. -/
theorem decEntsLay_ex (lay : Cols.ColsLayout) : decEntsLay S1 g lay = decEntsLay S0 g lay :=
  ex_of_withMEQ s tl ex (decEntsLay · g lay) fun t e qs => decEntsLay_withMEQ g t e qs lay

/-- The decomposition identities of the two shapes `S1` and `S0` agree. -/
theorem decIds_ex (lay : Cols.ColsLayout) (base n : ℕ) :
    decIds S1 A g lay base n = decIds S0 A g lay base n :=
  ex_of_withMEQ s tl ex (decIds · A g lay base n) fun t e qs => decIds_withMEQ A g t e qs lay base n

end Prim

section Grad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  (hz : 𝟙 z = 0) (s : Shape) (tl : List DSlot) (ex : List (List MTok × List MTok))

local notation "S1" => Shape.fillUniv (Shape.extend s tl ex)
local notation "S0" => Shape.fillUniv (Shape.extend s tl [])

namespace GradTab

variable (T : GradTab G R D z O Gs)

/-- **The identities of the grading part do not read the further identities.** -/
theorem gradEx_ex (k N₀ : ℕ) (ms : List MemC) :
    T.gradEx hz S1 k N₀ ms = T.gradEx hz S0 k N₀ ms := by
  unfold GradTab.gradEx
  rw [reqIds_ex s tl ex (T.gpartOf hz k N₀ ms), slotsG_ex s tl ex (T.gpartOf hz k N₀ ms),
    ltabOf_ex s tl ex (T.gpartOf hz k N₀ ms)]

/-- **The identities of the decoding checks do not read the further identities.** -/
theorem decEx_ex (k N₀ : ℕ) (ms : List MemC) (lay : Cols.ColsLayout) :
    T.decEx hz S1 k N₀ ms lay = T.decEx hz S0 k N₀ ms lay := by
  unfold GradTab.decEx
  rw [ansTestsAll_ex s tl ex (T.gpartOf hz k N₀ ms), ltabOf_ex s tl ex (T.gpartOf hz k N₀ ms)]

end GradTab

end Grad

end SymPlGH.Decision.Compile.Bal.OddCol

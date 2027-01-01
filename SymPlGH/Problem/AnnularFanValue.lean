module

public import SymPlGH.Problem.AnnularFanRoutes
public import SymPlGH.Problem.Ising.IsingFanStateValue

/-!
# Exact contraction of the annular coordinate fan

The equality wires force one bit per coordinate to each
terminal. The remaining coordinate slots are independently
summed Boolean spins.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes.AnnularFan

open PlanarHom.Boolean (Cube)
open PlanarHom.MultiGraph
open scoped Classical BigOperators Matrix

variable {K : Type*} [Field K] {n d : ℕ}

def endpointColour (left right : Cube d) (b : Bool) : Cube d := if b then right else left

/-- Every spectator slot is an independent Boolean variable in
the annular contraction. -/
abbrev FreeSpin (p : FanProbes K d n) :=
  {v : Site n d × Fin d // route (p v.2).1 v.2 v.1 = none}

private def fill (p : FanProbes K d n) (left right : Cube d)
    (free : FreeSpin p → Bool) (v : Site n d) (i : Fin d) : Bool :=
  if h : route (p i).1 i v = none then free ⟨(v,i),h⟩
  else endpointColour left right ((route (p i).1 i v).getD false) i

/-- The terminal sites carry the endpoint colours. -/
def Pinned (left right : Cube d) (z : Site n d → Cube d) : Prop :=
  ∀ b, z (terminalSite n d b) = endpointColour left right b

private def Routed (p : FanProbes K d n) (z : Site n d → Cube d) : Prop :=
  ∀ i, RespectsWires (p i).1 i (fun v => z v i)

/-- One product label for each edge of the geometric fan.
On a private edge only the indicated coordinate equalities
are tested. -/
def edgeTable (p : FanProbes K d n) (e : Edge n d) (x y : Cube d) : K :=
  match e with
  | .arm j => ∏ i, isingFanArm ((p i).2 j) (x i) (y i)
  | .spoke _ _ | .rail _ _ _ =>
      ∏ i, if WireOn (p i).1 i e ∧ x i ≠ y i then 0 else 1

private def wireValue (p : FanProbes K d n) (z : Site n d → Cube d) (e : Edge n d) : K :=
  match sourceSite e with
  | none => 1
  | some u => ∏ i, if WireOn (p i).1 i e ∧ z u i ≠ z (targetSite e) i then 0 else 1

private theorem wireProduct (p : FanProbes K d n) (z : Site n d → Cube d) :
    (∏ e, wireValue p z e) = if Routed p z then 1 else 0 := by
  by_cases respects : Routed p z
  · rw [ite_eq_left respects]
    apply Finset.prod_eq_one
    intro e _
    unfold wireValue
    split
    · rfl
    · rename_i u isSource
      apply Finset.prod_eq_one
      intro i _
      apply ite_eq_right
      rintro ⟨⟨u',b,source,first,second⟩,failed⟩
      rw [isSource,Option.some_inj] at source
      subst u'
      exact failed (respects i e u b isSource first second)
  · rw [ite_eq_right respects]
    unfold Routed RespectsWires at respects
    push Not at respects
    obtain ⟨i,e,u,b,source,first,second,failed⟩ := respects
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    rw [wireValue,source]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact ite_eq_left ⟨⟨u,b,source,first,second⟩,failed⟩

/-- The colouring of the fan from the leg spins and the site colours. -/
def colourAssignment (s : Fin d → Fin n → Bool) (z : Site n d → Cube d) :
    Fin n ⊕ Site n d → Cube d := Sum.elim (fun j i => s i j) z

private def legValue (p : FanProbes K d n) (s : Fin d → Fin n → Bool) (z : Site n d → Cube d)
    (j : Fin n) : K := ∏ i, isingFanArm ((p i).2 j) (s i j) (z (targetSite (.arm j)) i)

private theorem weight_eq (p : FanProbes K d n) (s : Fin d → Fin n → Bool) (z : Site n d → Cube d) :
    (∏ e, edgeTable p e (colourAssignment s z ((graph n d).src e))
      (colourAssignment s z ((graph n d).dst e))) =
      (∏ j, legValue p s z j) * ∏ e, wireValue p z e := by
  -- Split the actual edge occurrences by their three geometric roles.
  let f (e : Edge n d) := edgeTable p e (colourAssignment s z ((graph n d).src e))
      (colourAssignment s z ((graph n d).dst e))
  change (∏ e, f e) = _
  rw [← (edgeIndexEquiv n d).symm.prod_comp f,← (edgeIndexEquiv n d).symm.prod_comp (wireValue p z)]
  simp only [Fintype.prod_sum_type]
  simp only [edgeIndexEquiv,Equiv.coe_fn_symm_mk,wireValue,sourceSite,Finset.prod_const_one,one_mul]
  rfl

end SymPlGH.IsingProbes.AnnularFan

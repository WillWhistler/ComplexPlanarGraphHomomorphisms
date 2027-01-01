module

public import SymPlGH.Problem.ConnectedSourceBridge
public import SymPlGH.Problem.SupportBlockPublicFP
public import SymPlGH.Problem.Rooted.RootedFiniteSubset
public import PlanarHom.RootedColorRestriction
public import PlanarHom.MixedColorEquivalence

/-!
# A support-block GH value as a selected-root value

On a connected nonempty host, every nonzero assignment whose root lies
in one numerical support component uses colours in that component. The
public restricted presentation therefore has exactly the selected-root
value that the costed orbit pin recovers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open Classical
open PlanarCounting.Statement
open PlanarHom.Complexity

set_option backward.isDefEq.respectTransparency false

/-- On a connected nonempty plane graph, the exact value of a numerical
support block equals the root-colour contribution selected from the
original matrix. -/
theorem supportBlock_value_eq_selectedRooted
    {q : ℕ} (P : Presentation q)
    (c : (PlanarHom.RootedRestriction.colorSupport
      P.interaction.table P.interaction.symmetric).ConnectedComponent)
    (input : ConnectedNonemptyPlaneGraphInput) :
    value (P.restrictToFinset (supportBlockFinset P c))
        input.val.val =
      selectedRootedValueAtZero P
        (supportBlockFinset P c) input := by
  let : DecidablePred (fun a : Fin q => a ∈ c.supp) :=
    Classical.decPred _
  let graph := input.val.val.val
  let g := graph.toPlanarHomMixedCode
  let hvalid := Classical.choose input.val.val.property
  let hg := graph.toPlanarHomMixedCode_valid hvalid
  let root : Fin g.vertices := ⟨0, input.val.property⟩
  let M : Matrix (Fin q) (Fin q) P.field.K :=
    P.interaction.table
  let S := supportBlockFinset P c
  let e := supportBlockIndexEquiv P c
  have hconnected : (PlanarHom.GraphComponentCode.support g).Connected :=
    graph.sourceSupport_connected hvalid input.property
      input.val.property
  have hset : (↑S : Set (Fin q)) = c.supp := by
    ext colour
    exact mem_supportBlockFinset P c colour
  have hroot : selectedRootedValueAtZero P S input =
      (g.toMultiGraph hg).rootRestricted root M (fun _ => 1)
        c.supp := by
    have h := selectedRootedValue_eq_planarHomRootRestricted
      P input.val.val ⟨0, input.val.property⟩ S
    simpa only [selectedRootedValueAtZero, hset]
      using h
  have hsub :
      (g.toMultiGraph hg).rootRestricted root M (fun _ => 1)
        c.supp =
      (g.toMultiGraph hg).partition
        (fun i j : c.supp => M i.val j.val)
        (fun _ : c.supp => 1) :=
    PlanarHom.RootedRestriction.rootRestricted_eq_submatrix
      g hg hconnected root M P.interaction.symmetric
      (fun _ => 1) c.supp
      (PlanarHom.RootedRestriction.component_colorClosed
        M P.interaction.symmetric c)
  have hQ := value_eq_planarHomMixed
    (P.restrictToFinset S) input.val.val
  have hcolour := MixedCode.evaluate_color_equiv e g hg
    (fun _ : Fin 1 => fun i j : c.supp => M i.val j.val)
    (fun u : Fin 0 => Fin.elim0 u)
    (fun _ : c.supp => 1)
  have hQsource : value (P.restrictToFinset S) input.val.val =
      g.evaluate hg
        (fun _ : Fin 1 => fun i j : c.supp => M i.val j.val)
        (fun u : Fin 0 => Fin.elim0 u)
        (fun _ : c.supp => 1) := by
    change value (P.restrictToFinset S) input.val.val =
      g.evaluate hg
        (fun _ : Fin 1 => fun i j =>
          M (e i).val (e j).val)
        (fun u : Fin 0 => Fin.elim0 u)
        (fun _ => 1) at hQ
    have hU :
        (fun l : Fin 0 => fun i : Fin
          (Fintype.card (SubsetColour q S)) =>
            (Fin.elim0 l : c.supp → P.field.K) (e i)) =
        (fun l : Fin 0 =>
          (Fin.elim0 l : Fin
            (Fintype.card (SubsetColour q S)) → P.field.K)) := by
      funext l
      exact Fin.elim0 l
    dsimp only [Presentation.restrictToFinset] at hQ ⊢
    have hcolour' :
        g.evaluate hg
          (fun _ : Fin 1 => fun i j =>
            M (e i).val (e j).val)
          (fun u : Fin 0 => Fin.elim0 u)
          (fun _ => 1) =
        g.evaluate hg
          (fun _ : Fin 1 => fun i j : c.supp => M i.val j.val)
          (fun u : Fin 0 => Fin.elim0 u)
          (fun _ : c.supp => 1) := by
      convert hcolour using 1
      congr 1
      exact hU.symm
    exact hQ.trans hcolour'
  calc
    value (P.restrictToFinset S) input.val.val =
        g.evaluate hg
          (fun _ : Fin 1 => fun i j : c.supp => M i.val j.val)
          (fun u : Fin 0 => Fin.elim0 u)
          (fun _ : c.supp => 1) := hQsource
    _ = (g.toMultiGraph hg).partition
          (fun i j : c.supp => M i.val j.val)
          (fun _ : c.supp => 1) := by
        exact PlanarHom.Complexity.MixedCode.evaluate_homogeneous
          g hg (fun i j : c.supp => M i.val j.val)
            (fun _ : c.supp => 1)
    _ = (g.toMultiGraph hg).rootRestricted root M
          (fun _ => 1) c.supp := hsub.symm
    _ = selectedRootedValueAtZero P S input := hroot.symm

end SymPlGH.GHStatement

module

public import SymPlGH.Paper.OrderEight.PlanarCrossings
public import SymPlGH.Paper.OrderEight.PlanarStrands
public import SymPlGH.Paper.RealHadamard.ParityFacePotential
public import SymPlGH.Paper.Example.Euler
public import Mathlib.Tactic.FinCases

@[expose] public section

attribute [local simp] Function.swap

/-!
# Plane multigraphs have a strand description

A plane multigraph is numbered, and the planarity test computes a rotation system of the
numbered graph on which every mod-two cycle has a face potential. The strands of its medial
graph describe the harmonic vectors. Hence on every plane multigraph:
* the number of edges in all the cuts of a nonempty finite family of harmonic vectors is even;
* for three harmonic vectors in the radical of the cut form, the number of edges in all three
  cuts is divisible by four.
-/

namespace SymPlGH.Paper.OrderEight

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Paper.RealHadamard Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

section Numbered

variable (G : MultiGraph V E) (hg : (mixedCode G).Valid 1 0)

/-- The vertex numbers of `G`, as the vertices of the numbered graph. -/
noncomputable def vertexNumber : V ≃ Fin (mixedCode G).vertices := vnum V

omit [DecidableEq V] in
theorem numbered_src (e : E) :
    ((mixedCode G).toMultiGraph hg).src (enum G e) = vertexNumber G (G.src e) :=
  mixedGraph_src G hg e

omit [DecidableEq V] in
theorem numbered_dst (e : E) :
    ((mixedCode G).toMultiGraph hg).dst (enum G e) = vertexNumber G (G.dst e) :=
  mixedGraph_dst G hg e

/-- A vector on the vertices of `G` read on the vertex numbers. -/
noncomputable def numberedVec (y : V → ZMod 2) : Fin (mixedCode G).vertices → ZMod 2 :=
  fun w => y ((vertexNumber G).symm w)

omit [DecidableEq V] in
theorem numbered_cut (y : V → ZMod 2) (e : E) :
    numberedVec G y (((mixedCode G).toMultiGraph hg).src (enum G e)) +
      numberedVec G y (((mixedCode G).toMultiGraph hg).dst (enum G e)) = cutVec G y e := by
  simp only [numberedVec, numbered_src, numbered_dst, Equiv.symm_apply_apply, cutVec]

theorem numbered_boundary (y : V → ZMod 2) (v : V) :
    (((mixedCode G).toMultiGraph hg).coboundaryMatrix (ZMod 2)).transpose.mulVec
        (fun f => numberedVec G y (((mixedCode G).toMultiGraph hg).src f) +
          numberedVec G y (((mixedCode G).toMultiGraph hg).dst f)) (vertexNumber G v) =
      laplacian G y v := by
  rw [coboundary_transpose_mulVec_apply]
  show _ = ∑ e, ends G e v * (y (G.src e) + y (G.dst e))
  refine (Fintype.sum_equiv (enum G) _ _ fun e => ?_).symm
  simp only [ends, numberedVec, numbered_src, numbered_dst, Equiv.symm_apply_apply,
    (vertexNumber G).injective.eq_iff]

theorem isHarmonic_iff_numbered (y : V → ZMod 2) :
    IsHarmonic G y ↔
      (((mixedCode G).toMultiGraph hg).coboundaryMatrix (ZMod 2)).transpose.mulVec
        (fun f => numberedVec G y (((mixedCode G).toMultiGraph hg).src f) +
          numberedVec G y (((mixedCode G).toMultiGraph hg).dst f)) = 0 := by
  constructor
  · intro h
    funext w
    obtain ⟨v, rfl⟩ := (vertexNumber G).surjective w
    rw [numbered_boundary, h]
    rfl
  · intro h
    funext v
    rw [← numbered_boundary G hg]
    exact congrFun h (vertexNumber G v)

end Numbered

/-- **The strand description of a plane multigraph**: the strands of the
medial graph of the computed rotation system of the numbered graph, with the two branches at the
middle of each edge. -/
noncomputable def strandDescriptionOfPlane (G : MultiGraph V E) (hplane : G.IsPlane) :
    StrandDescription G := by
  have hp := mixedCode_planarValid hplane
  let R := lrRows (mixedCode G) hp
  have hG : ∀ x, (((mixedCode G).toMultiGraph hp.1).coboundaryMatrix (ZMod 2)).transpose.mulVec x =
      0 → Nonempty (FacePotential R x) := fun x hx => ⟨facePotentialOf hp x hx⟩
  exact
    { Strand := MedialStrand R
      first := fun e => firstBranch R (enum G e)
      second := fun e => secondBranch R (enum G e)
      harmonic_iff := fun y => by
        rw [isHarmonic_iff_numbered G hp.1, cycle_iff_exists_strandCut R hG]
        constructor
        · rintro ⟨T, hT⟩
          refine ⟨T, fun e => ?_⟩
          rw [← numbered_cut G hp.1, hT]
          rfl
        · rintro ⟨T, hT⟩
          refine ⟨T, fun f => ?_⟩
          obtain ⟨e, rfl⟩ := (enum G).surjective f
          rw [numbered_cut G hp.1, hT]
          rfl
      exists_cut := fun T => by
        obtain ⟨y', hy'⟩ := exists_cut_eq_strandCut R hG T
        refine ⟨fun v => y' (vertexNumber G v), fun e => ?_⟩
        have h := hy' (enum G e)
        rw [numbered_src G hp.1, numbered_dst G hp.1] at h
        exact h }

/-- **The parity of `t₄` on plane multigraphs**. For harmonic vectors
`y_j` of a plane multigraph, indexed by a nonempty finite set, the number of edges lying in every
cut `δy_j` is even. -/
theorem even_card_cut_all_of_isPlane {G : MultiGraph V E} (hplane : G.IsPlane) {ι : Type}
    [Fintype ι] [Nonempty ι] (y : ι → V → ZMod 2) (hy : ∀ j, IsHarmonic G (y j)) :
    Even (univ.filter fun e => ∀ j, cutVec G (y j) e = 1).card :=
  (strandDescriptionOfPlane G hplane).even_card_cut_all y hy

/-- **The parity of `t₃` on plane multigraphs**. For three harmonic
vectors of a plane multigraph in the radical of the cut form, the number of edges lying in all
three cuts is divisible by four. -/
theorem four_dvd_card_cut_three_of_isPlane {G : MultiGraph V E} (hplane : G.IsPlane)
    {y₁ y₂ y₃ : V → ZMod 2} (h₁ : InCutRadical G y₁) (h₂ : InCutRadical G y₂)
    (h₃ : InCutRadical G y₃) :
    4 ∣ (univ.filter fun e => cutVec G y₁ e = 1 ∧ cutVec G y₂ e = 1 ∧ cutVec G y₃ e = 1).card :=
  (strandDescriptionOfPlane G hplane).four_dvd_card_cut_three h₁ h₂ h₃

/-- **First parity**: in a plane multigraph any four harmonic vectors
cut an even number of edges in common. -/
theorem fourCutsEven : FourCutsEven := by
  intro V E _ _ _ G hplane x y₁ y₂ y₃ hx h₁ h₂ h₃
  rw [cutCount_eq_card]
  convert even_card_cut_all_of_isPlane (ι := Fin 4) hplane ![x, y₁, y₂, y₃] ?_ using 3
  intro j
  fin_cases j <;> simpa

/-- **Second parity**: in a plane multigraph any three vectors of the
radical cut a number of edges in common divisible by four. -/
theorem threeCutsDivisible : ThreeCutsDivisible := by
  intro V E _ _ _ G hplane y₁ y₂ y₃ h₁ h₂ h₃
  have h := four_dvd_card_cut_three_of_isPlane hplane (inCutRadical_of_inRadical h₁)
    (inCutRadical_of_inRadical h₂) (inCutRadical_of_inRadical h₃)
  have hset : (univ.filter fun e => ∀ j, cutVec G (![y₁, y₂, y₃] j) e = 1) =
      univ.filter fun e => cutVec G y₁ e = 1 ∧ cutVec G y₂ e = 1 ∧ cutVec G y₃ e = 1 :=
    Finset.filter_congr fun e _ => by simp [Fin.forall_fin_succ]
  rw [cutCount_eq_card, hset]
  exact h

end SymPlGH.Paper.OrderEight

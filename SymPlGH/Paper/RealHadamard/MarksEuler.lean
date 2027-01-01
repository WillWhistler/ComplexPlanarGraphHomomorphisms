module

public import SymPlGH.Paper.Example.Euler

/-!
# Euler's bound with vertices of degree one

In a nonempty plane bipartite multigraph without parallel pairs and without
isolated vertices, in which no edge joins two vertices of degree one, every face
has length at least four. Euler's formula then gives `m ≤ 2n - 4`, that is
`∑ (4 - deg v) ≥ 8`. Up to two vertices of arbitrary positive degree contribute
at most six to this sum, so some other vertex has degree below four.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example
open PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open PlanarHom.FinitePermutationCycles

section Faces

variable {W F : Type} [Fintype F] {K : PlanarHom.MultiGraph W F} {inst : DecidableEq (Dart F)}

/-- Faces of a plane bipartite graph without parallel edges, in which every edge
has an end of degree at least two, have length at least four. -/
theorem face_period_of_ends (R : RotationRows K) (sideK : W → Bool)
    (hprop : ∀ f, sideK (K.src f) ≠ sideK (K.dst f))
    (hpar : ∀ e f : F, e ≠ f →
      ¬ ((K.src f = K.src e ∧ K.dst f = K.dst e) ∨ (K.src f = K.dst e ∧ K.dst f = K.src e)))
    (hdeg : ∀ a : Dart F, 2 ≤ K.selectedDegree Finset.univ (K.dartPair a).1 ∨
      2 ≤ K.selectedDegree Finset.univ (K.dartPair a).2) (a : Dart F) :
    ((reversePerm F).trans R.rotation) a ≠ a ∧
      ((reversePerm F).trans R.rotation) (((reversePerm F).trans R.rotation) a) ≠ a ∧
      ((reversePerm F).trans R.rotation) (((reversePerm F).trans R.rotation)
        (((reversePerm F).trans R.rotation) a)) ≠ a := by
  set φ := (reversePerm F).trans R.rotation with hφ
  have hends : ∀ x : Dart F, sideK (K.dartPair x).2 ≠ sideK (K.dartPair x).1 := by
    rintro ⟨e, b⟩
    cases b
    · exact hprop e
    · exact (hprop e).symm
  have hflip : ∀ x, sideK (K.dartPair (φ x)).1 ≠ sideK (K.dartPair x).1 := by
    intro x
    rw [hφ, host_face]
    exact hends x
  have hne : ∀ x y : Dart F, sideK (K.dartPair x).1 ≠ sideK (K.dartPair y).1 → x ≠ y := by
    rintro x y h rfl
    exact h rfl
  refine ⟨hne _ _ (hflip a), ?_, ?_⟩
  · intro h2
    set b := φ a with hb
    have hbhost : (K.dartPair b).1 = (K.dartPair a).2 := host_face R a
    have hahost : (K.dartPair a).1 = (K.dartPair b).2 := by
      rw [← h2]; exact host_face R b
    by_cases hedge : b.1 = a.1
    · have hbr : b = reversePerm F a := by
        obtain ⟨e, x⟩ := a
        obtain ⟨f, y⟩ := b
        simp only at hedge
        subst hedge
        cases x <;> cases y
        · exact absurd (hbhost.trans (rfl : (K.dartPair (f, false)).2 = (K.dartPair (f, false)).2))
            (fun h => hends (f, false) (by rw [← hbhost, h]))
        · rfl
        · rfl
        · exact absurd hbhost (fun h => hends (f, true) (by rw [← h]))
      have hfix : R.rotation (reversePerm F a) = reversePerm F a := by
        have : φ a = reversePerm F a := hbr
        simpa [hφ] using this
      have hfix2 : R.rotation a = a := by
        have h3 : φ (reversePerm F a) = a := by rw [← hbr]; exact h2
        have h4 : reversePerm F (reversePerm F a) = a := (reversePerm F).symm_apply_apply a
        rw [hφ, Equiv.trans_apply, h4] at h3
        exact h3
      have hmem : reversePerm F a ∈ R.row (K.dartPair (reversePerm F a)).1 :=
        (R.mem _ _).mpr rfl
      have hmem2 : a ∈ R.row (K.dartPair a).1 := (R.mem _ _).mpr rfl
      have hl1 := (List.formPerm_apply_mem_eq_self_iff _ (R.nodup _) _ hmem).mp hfix
      have hl2 := (List.formPerm_apply_mem_eq_self_iff _ (R.nodup _) _ hmem2).mp hfix2
      rw [row_length, dartPair_reverse_fst] at hl1
      rw [row_length] at hl2
      rcases hdeg a with h | h <;> omega
    · apply hpar a.1 b.1 (Ne.symm hedge)
      obtain ⟨e, x⟩ := a
      obtain ⟨f, y⟩ := b
      simp only [PlanarHom.MultiGraph.dartPair] at hbhost hahost
      cases x <;> cases y <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hbhost hahost
      all_goals first
        | exact Or.inl ⟨hbhost, hahost.symm⟩ | exact Or.inl ⟨hahost.symm, hbhost⟩
        | exact Or.inr ⟨hbhost, hahost.symm⟩ | exact Or.inr ⟨hahost.symm, hbhost⟩
  · apply hne
    have h1 := hflip a
    have h2 := hflip (φ a)
    have h3 := hflip (φ (φ a))
    revert h1 h2 h3
    cases sideK (K.dartPair a).1 <;> cases sideK (K.dartPair (φ a)).1 <;>
      cases sideK (K.dartPair (φ (φ a))).1 <;>
      cases sideK (K.dartPair (φ (φ (φ a)))).1 <;> simp

theorem face_count_le_of_ends (R : RotationRows K) (sideK : W → Bool)
    (hprop : ∀ f, sideK (K.src f) ≠ sideK (K.dst f))
    (hpar : ∀ e f : F, e ≠ f →
      ¬ ((K.src f = K.src e ∧ K.dst f = K.dst e) ∨ (K.src f = K.dst e ∧ K.dst f = K.src e)))
    (hdeg : ∀ a : Dart F, 2 ≤ K.selectedDegree Finset.univ (K.dartPair a).1 ∨
      2 ≤ K.selectedDegree Finset.univ (K.dartPair a).2) :
    4 * count ((reversePerm F).trans R.rotation) ≤ 2 * Fintype.card F := by
  have h := four_mul_count_le _ (face_period_of_ends R sideK hprop hpar hdeg)
  rw [Fintype.card_prod, Fintype.card_bool] at h
  omega

end Faces

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- **Euler's bound.** A nonempty plane bipartite multigraph without parallel
pairs and without isolated vertices, in which every edge has an end of degree at
least two, satisfies `∑ deg v + 8 ≤ 4 n`. -/
theorem sum_degree_add_eight_le [Nonempty V] {G : MultiGraph V E} (hplane : G.IsPlane)
    {side : V → Bool} (hside : G.ProperSide side)
    (hpar : ∀ e f, e ≠ f → ¬ Joins G f (G.src e) (G.dst e))
    (hiso : ∀ v, degree G v ≠ 0)
    (hend : ∀ e, 2 ≤ degree G (G.src e) ∨ 2 ≤ degree G (G.dst e)) :
    ∑ v, degree G v + 8 ≤ 4 * Fintype.card V := by
  classical
  have hp := mixedCode_planarValid hplane
  have heu := planar_global_euler_with_isolates (mixedCode G) hp
  have hm : (mixedCode G).edges.length = Fintype.card E := by
    simp [mixedCode, GraphCode.toPlanarHomMixedCode]
  have hiso' : Fintype.card {v : Fin (mixedCode G).vertices //
      ((mixedCode G).toMultiGraph hp.1).selectedDegree Finset.univ v = 0} = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun v => ?_⟩
    obtain ⟨v, hv⟩ := v
    obtain ⟨x, rfl⟩ := (vnum V).surjective v
    rw [mixedGraph_selectedDegree] at hv
    exact hiso x hv
  have hdegm : ∀ a : Dart (Fin (mixedCode G).edges.length),
      2 ≤ ((mixedCode G).toMultiGraph hp.1).selectedDegree Finset.univ
        (((mixedCode G).toMultiGraph hp.1).dartPair a).1 ∨
      2 ≤ ((mixedCode G).toMultiGraph hp.1).selectedDegree Finset.univ
        (((mixedCode G).toMultiGraph hp.1).dartPair a).2 := by
    rintro ⟨f, b⟩
    obtain ⟨e, rfl⟩ := (enum G).surjective f
    have h := hend e
    cases b <;>
      simp only [PlanarHom.MultiGraph.dartPair, ite_true, Bool.false_eq_true, ite_false,
        mixedGraph_src, mixedGraph_dst, mixedGraph_selectedDegree]
    · exact h.symm
    · exact h
  have hprop : ∀ f, (side ∘ (vnum V).symm) (((mixedCode G).toMultiGraph hp.1).src f) ≠
      (side ∘ (vnum V).symm) (((mixedCode G).toMultiGraph hp.1).dst f) := by
    intro f
    obtain ⟨e, rfl⟩ := (enum G).surjective f
    show side ((vnum V).symm (((mixedCode G).toMultiGraph hp.1).src (enum G e))) ≠
      side ((vnum V).symm (((mixedCode G).toMultiGraph hp.1).dst (enum G e)))
    rw [mixedGraph_src, mixedGraph_dst, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hside e
  have hparm : ∀ e f : Fin (mixedCode G).edges.length, e ≠ f →
      ¬ ((((mixedCode G).toMultiGraph hp.1).src f = ((mixedCode G).toMultiGraph hp.1).src e ∧
          ((mixedCode G).toMultiGraph hp.1).dst f = ((mixedCode G).toMultiGraph hp.1).dst e) ∨
        (((mixedCode G).toMultiGraph hp.1).src f = ((mixedCode G).toMultiGraph hp.1).dst e ∧
          ((mixedCode G).toMultiGraph hp.1).dst f = ((mixedCode G).toMultiGraph hp.1).src e)) := by
    intro e f hef
    obtain ⟨e, rfl⟩ := (enum G).surjective e
    obtain ⟨f, rfl⟩ := (enum G).surjective f
    rw [mixedGraph_src, mixedGraph_src, mixedGraph_dst, mixedGraph_dst]
    intro h
    apply hpar e f (fun h' => hef (congrArg _ h'))
    have inj : ∀ x y : V, (vnum V x : Fin (mixedCode G).vertices) = vnum V y → x = y :=
      fun x y h => (vnum V).injective h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨inj _ _ h1, inj _ _ h2⟩
    · exact Or.inr ⟨inj _ _ h1, inj _ _ h2⟩
  rw [globalRowFace_eq] at heu
  have hfaces := face_count_le_of_ends (directRotationRows (mixedCode G) hp.1
      (PlanarHom.PlanarityLRConstraints.decideAligned (mixedCode G)).2) _ hprop hparm hdegm
  rw [Fintype.card_fin] at hfaces
  have hcomp : 1 ≤ ((mixedCode G).toMultiGraph hp.1).componentCount Finset.univ := by
    unfold PlanarHom.MultiGraph.componentCount
    exact Fintype.card_pos_iff.mpr ⟨Quotient.mk _ ((vnum V) (Classical.arbitrary V))⟩
  have hsum := sum_degree G
  rw [hiso'] at heu
  generalize count ((reversePerm _).trans (directRotationRows (mixedCode G) hp.1
      (PlanarHom.PlanarityLRConstraints.decideAligned (mixedCode G)).2).rotation) = F at heu hfaces
  generalize ((mixedCode G).toMultiGraph hp.1).componentCount Finset.univ = C at heu hcomp
  have heu' : Fintype.card V + F + 0 = Fintype.card E + 2 * C := by
    rw [← hm]; exact heu
  have hf' : 4 * F ≤ 2 * Fintype.card E := by
    rw [← hm]; exact hfaces
  clear heu hfaces hiso' hprop hparm hdegm
  omega

end SymPlGH.Paper.RealHadamard

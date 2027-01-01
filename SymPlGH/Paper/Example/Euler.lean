module

public import SymPlGH.Paper.Example.Degrees
public import SymPlGH.Statement.FiniteGraphCode
public import SymPlGH.Problem.Planar.PlanarHomMixedComparison
public import PlanarHom.PlanarityLRGlobalEulerIsolates
public import SymPlGH.Paper.Darts

/-!
# Euler's formula: a vertex of degree below four

In a plane bipartite multigraph without parallel edges and without vertices of
degree below two, every face has length at least four. Euler's formula then
gives `m ≤ 2n - 4`, so some vertex has degree below four.

Euler's formula is the global identity for the rotation system of the numbered
graph computed by the left-right planarity test (`PlanarHom`). Face lengths are
cycle lengths of the face permutation; the shores alternate along a face, so
its length is even, and length two needs parallel edges or a vertex of degree
one.
-/

@[expose] public section

namespace SymPlGH.Paper.Example

open PlanarCounting.Statement
open PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open PlanarHom.FinitePermutationCycles

/-- A permutation without points of period one, two or three has at most a
quarter as many cycles as points. -/
theorem four_mul_count_le {A : Type} [Fintype A] (P : Equiv.Perm A)
    (h : ∀ a, P a ≠ a ∧ P (P a) ≠ a ∧ P (P (P a)) ≠ a) :
    4 * count P ≤ Fintype.card A := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid P)
  let mk : A → Q := Quotient.mk _
  have hcount : count P = Fintype.card Q := Nat.card_eq_fintype_card
  have hsum : Fintype.card A = ∑ c : Q, (Finset.univ.filter fun a => mk a = c).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun a _ => Finset.mem_univ (mk a))
  have hfib : ∀ c : Q, 4 ≤ (Finset.univ.filter fun a => mk a = c).card := by
    intro c
    obtain ⟨a, rfl⟩ := Quotient.exists_rep c
    obtain ⟨h1, h2, h3⟩ := h a
    have h4 : P (P a) ≠ P a := fun e => h1 (P.injective e)
    have h5 : P (P (P a)) ≠ P a := fun e => h2 (P.injective e)
    have h6 : P (P (P a)) ≠ P (P a) := fun e => h4 (P.injective e)
    have hmk : ∀ x, mk (P x) = mk x := fun x =>
      Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl P x))
    have hsub : ({a, P a, P (P a), P (P (P a))} : Finset A) ⊆
        Finset.univ.filter fun x => mk x = Quotient.mk _ a := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl | rfl | rfl
      · rfl
      · exact hmk a
      · rw [hmk, hmk]
      · rw [hmk, hmk, hmk]
    have hcard : ({a, P a, P (P a), P (P (P a))} : Finset A).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_pair h6.symm]
      · simp [h4.symm, h5.symm]
      · simp [h1.symm, h2.symm, h3.symm]
    exact hcard ▸ Finset.card_le_card hsub
  rw [hcount, hsum]
  calc 4 * Fintype.card Q = ∑ _c : Q, 4 := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun c _ => hfib c

section Faces

variable {W F : Type} [Fintype F] {K : PlanarHom.MultiGraph W F} {inst : DecidableEq (Dart F)}

omit [Fintype F] in
theorem host_face (R : RotationRows K) (a : Dart F) :
    (K.dartPair (((reversePerm F).trans R.rotation) a)).1 = (K.dartPair a).2 := by
  simp only [Equiv.trans_apply, RotationRows.rotation_host, dartPair_reverse_fst]

theorem row_length (R : RotationRows K) (w : W) :
    (R.row w).length = K.selectedDegree Finset.univ w := by
  classical
  rw [← List.toFinset_card_of_nodup (R.nodup w)]
  have hset : (R.row w).toFinset = Finset.univ.filter fun a => (K.dartPair a).1 = w := by
    ext a
    simp [R.mem]
  rw [hset, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, PlanarHom.MultiGraph.selectedDegree,
    PlanarHom.MultiGraph.dartPair, ite_true, Bool.false_eq_true, ite_false]

/-- Faces of a plane bipartite graph without parallel edges or vertices of
degree below two have length at least four. -/
theorem face_period (R : RotationRows K) (sideK : W → Bool)
    (hprop : ∀ f, sideK (K.src f) ≠ sideK (K.dst f))
    (hpar : ∀ e f : F, e ≠ f →
      ¬ ((K.src f = K.src e ∧ K.dst f = K.dst e) ∨ (K.src f = K.dst e ∧ K.dst f = K.src e)))
    (hdeg : ∀ w, 2 ≤ K.selectedDegree Finset.univ w) (a : Dart F) :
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
    · -- `b` is the reverse of `a`, a fixed point of the rotation
      have hbr : b = reversePerm F a := by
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
      have hmem : reversePerm F a ∈ R.row (K.dartPair (reversePerm F a)).1 :=
        (R.mem _ _).mpr rfl
      have hlen := (List.formPerm_apply_mem_eq_self_iff _ (R.nodup _) _ hmem).mp hfix
      have := hdeg (K.dartPair (reversePerm F a)).1
      rw [← row_length R] at this
      omega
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

/-- Euler's face count bound: at most `m / 2` faces. -/
theorem face_count_le (R : RotationRows K) (sideK : W → Bool)
    (hprop : ∀ f, sideK (K.src f) ≠ sideK (K.dst f))
    (hpar : ∀ e f : F, e ≠ f →
      ¬ ((K.src f = K.src e ∧ K.dst f = K.dst e) ∨ (K.src f = K.dst e ∧ K.dst f = K.src e)))
    (hdeg : ∀ w, 2 ≤ K.selectedDegree Finset.univ w) :
    4 * count ((reversePerm F).trans R.rotation) ≤ 2 * Fintype.card F := by
  have h := four_mul_count_le _ (face_period R sideK hprop hpar hdeg)
  rw [Fintype.card_prod, Fintype.card_bool] at h
  omega

end Faces

section Transport

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- The numbered mixed code of a finite multigraph. -/
noncomputable abbrev mixedCode (G : MultiGraph V E) : PlanarHom.Complexity.MixedCode :=
  G.finiteCode.toPlanarHomMixedCode

/-- Vertex numbers. -/
noncomputable abbrev vnum (V : Type) [Fintype V] : V ≃ Fin (Fintype.card V) :=
  Fintype.equivFin V

/-- Edge numbers. -/
noncomputable def enum (G : MultiGraph V E) : E ≃ Fin (mixedCode G).edges.length :=
  G.finiteCodeEdgeEquiv.trans (finCongr (by simp [GraphCode.toPlanarHomMixedCode]))

omit [DecidableEq V] in
theorem mixedCode_get (G : MultiGraph V E) (e : E) :
    (mixedCode G).edges.get (enum G e) =
      ((vnum V (G.src e)).val, ((vnum V (G.dst e)).val, 0)) := by
  have h := G.finiteCode_get e
  rw [List.get_eq_getElem] at h ⊢
  change (List.map (fun ends : ℕ × ℕ => (ends.1, (ends.2, 0))) G.finiteCode.edges)[
    (enum G e).val] = _
  rw [List.getElem_map]
  have h' : G.finiteCode.edges[(enum G e).val]'(by
      have := (enum G e).isLt
      simpa [GraphCode.toPlanarHomMixedCode] using this) =
      ((vnum V (G.src e)).val, (vnum V (G.dst e)).val) := h
  rw [h']

omit [DecidableEq V] in
theorem mixedGraph_src (G : MultiGraph V E) (hg : (mixedCode G).Valid 1 0) (e : E) :
    ((mixedCode G).toMultiGraph hg).src (enum G e) = vnum V (G.src e) := by
  apply Fin.ext
  change ((mixedCode G).edges.get (enum G e)).1 = _
  rw [mixedCode_get]

omit [DecidableEq V] in
theorem mixedGraph_dst (G : MultiGraph V E) (hg : (mixedCode G).Valid 1 0) (e : E) :
    ((mixedCode G).toMultiGraph hg).dst (enum G e) = vnum V (G.dst e) := by
  apply Fin.ext
  change ((mixedCode G).edges.get (enum G e)).2.1 = _
  rw [mixedCode_get]

omit [DecidableEq V] in
theorem mixedCode_planarValid {G : MultiGraph V E} (h : G.IsPlane) :
    (mixedCode G).PlanarValid 1 0 := by
  refine (G.finiteCode.toPlanarHomMixedCode_planarValid_iff G.finiteCode_valid).mpr ?_
  rw [G.finiteCode_toGraph]
  exact h.relabel _ _

theorem mixedGraph_selectedDegree (G : MultiGraph V E) (hg : (mixedCode G).Valid 1 0)
    (w : V) :
    ((mixedCode G).toMultiGraph hg).selectedDegree Finset.univ (vnum V w) = degree G w := by
  rw [degree_eq_sum]
  unfold PlanarHom.MultiGraph.selectedDegree
  refine (Fintype.sum_equiv (enum G) _ _ fun e => ?_).symm
  have h1 : (((mixedCode G).toMultiGraph hg).src (enum G e) = vnum V w) ↔ G.src e = w := by
    rw [mixedGraph_src]; exact (vnum V).injective.eq_iff
  have h2 : (((mixedCode G).toMultiGraph hg).dst (enum G e) = vnum V w) ↔ G.dst e = w := by
    rw [mixedGraph_dst]; exact (vnum V).injective.eq_iff
  simp only [incidence]
  congr 1
  · by_cases hs : G.src e = w
    · rw [ite_eq_left hs, ite_eq_left (h1.mpr hs)]
    · rw [ite_eq_right hs, ite_eq_right (fun h => hs (h1.mp h))]
  · by_cases hs : G.dst e = w
    · rw [ite_eq_left hs, ite_eq_left (h2.mpr hs)]
    · rw [ite_eq_right hs, ite_eq_right (fun h => hs (h2.mp h))]

end Transport

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

theorem globalRowFace_eq (g : PlanarHom.Complexity.MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (rows : RotationRows (g.toMultiGraph hg)) :
    globalRowFace g hg rows = (reversePerm _).trans rows.rotation := rfl

/-- **Euler's formula for the reduction.** A nonempty plane bipartite multigraph
without parallel edges in which every degree is at least two has a vertex of
degree below four. -/
theorem exists_degree_lt_four [Nonempty V] {G : MultiGraph V E} (hplane : G.IsPlane)
    {side : V → Bool} (hside : G.ProperSide side)
    (hpar : ∀ e f, e ≠ f → ¬ Joins G f (G.src e) (G.dst e))
    (hdeg : ∀ v, 2 ≤ degree G v) : ∃ v, degree G v < 4 := by
  classical
  have hp := mixedCode_planarValid hplane
  have heu := planar_global_euler_with_isolates (mixedCode G) hp
  have hn : (mixedCode G).vertices = Fintype.card V := rfl
  have hm : (mixedCode G).edges.length = Fintype.card E := by
    simp [mixedCode, GraphCode.toPlanarHomMixedCode]
  -- degrees on the numbered graph
  have hdegm : ∀ w, 2 ≤ ((mixedCode G).toMultiGraph hp.1).selectedDegree Finset.univ w := by
    intro w
    obtain ⟨x, rfl⟩ := (vnum V).surjective w
    rw [mixedGraph_selectedDegree]
    exact hdeg x
  have hiso : Fintype.card {v : Fin (mixedCode G).vertices //
      ((mixedCode G).toMultiGraph hp.1).selectedDegree Finset.univ v = 0} = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun v => by have := hdegm v.1; omega⟩
  -- the face permutation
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
  have hfaces := face_count_le (directRotationRows (mixedCode G) hp.1
      (PlanarHom.PlanarityLRConstraints.decideAligned (mixedCode G)).2) _ hprop hparm hdegm
  rw [Fintype.card_fin] at hfaces
  have hcomp : 1 ≤ ((mixedCode G).toMultiGraph hp.1).componentCount Finset.univ := by
    unfold PlanarHom.MultiGraph.componentCount
    exact Fintype.card_pos_iff.mpr ⟨Quotient.mk _ ((vnum V) (Classical.arbitrary V))⟩
  have hsum := sum_degree G
  by_contra hcon
  push Not at hcon
  have : 4 * Fintype.card V ≤ ∑ v, degree G v := by
    calc 4 * Fintype.card V = ∑ _v : V, 4 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun v _ => hcon v
  rw [hiso] at heu
  generalize count ((reversePerm _).trans (directRotationRows (mixedCode G) hp.1
      (PlanarHom.PlanarityLRConstraints.decideAligned (mixedCode G)).2).rotation) = F at heu hfaces
  generalize ((mixedCode G).toMultiGraph hp.1).componentCount Finset.univ = C at heu hcomp
  have heu' : Fintype.card V + F + 0 = Fintype.card E + 2 * C := by
    rw [← hm]; exact heu
  have hf' : 4 * F ≤ 2 * Fintype.card E := by
    rw [← hm]; exact hfaces
  clear heu hfaces hiso hprop hparm hdegm
  generalize ∑ v, degree G v = S at hsum this
  omega

end SymPlGH.Paper.Example

module

public import SymPlGH.Paper.Section14RecordMoveM2DenotesWord
public import SymPlGH.Paper.Section14RecordMoveM2RotAgree

/-!
# The darts of the record after the contraction (Lemma 14.8)

The state after the contraction (`M2Run.next`) is enumerated by the dart code `m2Code` of the record after the move
(`m2Op`, its core `m2Core` taken at the record with the rotated content): each surviving dart by its rank among the survivors, with the rotation, pairing, shores and colours of the cut
(`m2Code_cut`), and the names of the black corners: the corner of `ra` takes the name of the corner of `R (L z)`,
the others keep theirs (`M2Run.next_darts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The record after the contraction -/

section Fields

variable {r r' : Record} {d : ℕ}

/-- The dart code after the contraction. -/
theorem m2Core_graph_m2d (h : m2Core r d = some r') : r'.graph = r.graph.m2Code (r.m2z d) := by
  unfold m2Core at h
  simp only [Option.some.injEq] at h
  subst h
  rfl

end Fields

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- The corner of `R (L x₀)` is black. -/
theorem black_rc_m2d {st : OState Dt} {x₀ : Dt} (hb : st.black x₀ = true) :
    st.black (st.S.right (st.S.left x₀)) = true := by
  unfold OState.black
  have hc := st.C.colourAtFace (st.S.left x₀)
  rw [Equiv.Perm.mul_apply] at hc
  rw [hc]
  exact hb


/-- **The dart `ra` before the mate of `x₀` survives the contraction.** -/
theorem m2ra_survives {S : PermutationSystem Dt} {marked : Dt → Prop} (C : S.CheckerboardColouring) {x₀ : Dt}
    (move : M2At S marked x₀) : ∃ y, (move.cut C).flag y = S.left⁻¹ (S.right x₀) := by
  have hra : S.left.SameCycle (S.left⁻¹ (S.right x₀)) (S.right x₀) := ⟨1, by simp⟩
  have hzL : S.left.SameCycle x₀ (S.left x₀) := ⟨1, by simp⟩
  refine (move.cut_flag_iff C _).2 ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h] at hra; exact C.mate_at_differentVertex x₀ hra
  · rw [h] at hra; exact C.mate_at_differentVertex x₀ (hzL.trans hra)
  · have e : S.left (S.right x₀) = S.right x₀ := by
      conv_lhs => rw [← h]
      simp
    have := C.colour_at_next_vertex (S.right x₀)
    rw [e] at this
    cases hc : C.faceColour (S.right x₀) <;> simp [hc] at this
  · rw [h] at hra; exact move.2.2 hra.symm

/-- **A corner after the contraction is black exactly when its original corner was.** -/
theorem M2Run.next_black {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}
    (R : M2Run Kt K letters decs PM r nm d st) (y : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart) :
    R.next.black y = st.black ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y) :=
  OState.onCut_black ((st.liftAt R.c).m2Norm R.x₀) _
    (((st.liftAt R.c).m2Norm R.x₀).m2Data Kt R.x₀ R.move₁ R.yf R.ys) y

/-- **The darts of the record after the contraction**: the state after the contraction is enumerated by the dart code
of the record after the move, each surviving dart by its rank, with the rotation, pairing, shores, colours and the
names of the black corners. -/
theorem M2Run.next_darts {r r' : Record} {nm : Naming} {d : ℕ} {st : OState Dt}
    (R : M2Run Kt K letters decs PM r nm d st) {r₁ : Record} (hA : M2RotAgree r r₁) (h : m2Core r₁ d = some r') :
    ∃ e' : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin r'.graph.count,
      (∀ y, (e' y).val = rankBelow (r.graph.m2Keep (r.m2z d))
        (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y))) ∧
      (∀ y, (e' (R.next.S.left y)).val = r'.graph.left.getD (e' y) 0) ∧
      (∀ y, (e' (R.next.S.right y)).val = r'.graph.right.getD (e' y) 0) ∧
      (∀ y, R.next.C.shore y = r'.graph.shore.getD (e' y) false) ∧
      (∀ y, R.next.C.faceColour y = r'.graph.shaded.getD (e' y) false) ∧
      (∀ y, R.next.black y = true → R.next.cname y = r'.graph.cornerNames.getD (e' y) 0) := by
  have hg : r'.graph = r.graph.m2Code (R.e R.x₀) := by rw [m2Core_graph_m2d h, hA.m2z, hA.graph, R.hx]
  rw [hg]
  obtain ⟨e', he', hL', hR', hS', hC'⟩ :=
    m2Code_cut ((st.liftAt R.c).m2Norm R.x₀).C R.move₁ r.graph R.e R.hL R.hR R.hS R.hC
  refine ⟨e', fun y => by rw [he', R.hx], hL', hR', hS', hC', ?_⟩
  intro y hy
  have hyb : st.black ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y) = true := by rw [← R.next_black]; exact hy
  have hflag := m2Keep_flag ((st.liftAt R.c).m2Norm R.x₀).C R.move₁ r.graph R.e R.hL R.hR
  have hk : r.graph.m2Keep (R.e R.x₀) (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)) = true := (hflag _).1 ⟨y, rfl⟩
  have hra := m2ra_enum r.graph R.e R.hL R.hR (x₀ := R.x₀)
  show Function.update st.cname (st.S.left⁻¹ (st.S.right R.x₀)) (st.cname (st.S.right (st.S.left R.x₀)))
      ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y) = _
  rw [he']
  simp only [DartCode.m2Code]
  have hlen : ∀ i, r.graph.m2Keep (R.e R.x₀) i = true → i < r.graph.count →
      rankBelow (r.graph.m2Keep (R.e R.x₀)) i <
        (r.graph.restrict (r.graph.m2Keep (R.e R.x₀)) (r.graph.m2Left (R.e R.x₀)) r.graph.R).cornerNames.length :=
    fun i hi hc => by
      simp only [DartCode.restrict, List.length_map]
      exact rankBelow_lt _ hc hi
  have hkr : r.graph.m2Keep (R.e R.x₀) (r.graph.m2ra (R.e R.x₀)) = true := by
    rw [hra]; exact (hflag _).1 (m2ra_survives _ R.move₁)
  by_cases hy₀ : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y = st.S.left⁻¹ (st.S.right R.x₀)
  · rw [hy₀, Function.update_self]
    have hi : rankBelow (r.graph.m2Keep (R.e R.x₀)) (R.e (st.S.left⁻¹ (st.S.right R.x₀))) =
        rankBelow (r.graph.m2Keep (R.e R.x₀)) (r.graph.m2ra (R.e R.x₀)) := by rw [hra]
    rw [hi, List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hlen _ hkr (by
      rw [hra]; exact (R.e _).isLt)), List.getElem_set_self]
    rw [R.hN _ (black_rc_m2d R.black), enum_right r.graph R.e R.hR, enum_left r.graph R.e R.hL]
  · rw [Function.update_of_ne hy₀]
    have hne : rankBelow (r.graph.m2Keep (R.e R.x₀)) (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)) ≠
        rankBelow (r.graph.m2Keep (R.e R.x₀)) (r.graph.m2ra (R.e R.x₀)) := fun he =>
      hy₀ (R.e.injective (Fin.ext ((rankBelow_injective _ hk hkr he).trans hra)))
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hlen _ hk (R.e _).isLt),
      List.getElem_set_ne (Ne.symm hne), ← List.getD_eq_getElem _ 0,
      DartCode.restrict_cornerNames _ _ _ _ (R.e _).isLt hk, R.hN _ hyb]

end SymPlGH.Paper.Section14Record

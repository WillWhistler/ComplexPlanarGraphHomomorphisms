module

public import SymPlGH.Paper.Section14OpenUnmarkedSubdivideRecords

/-!
# The readings of the white faces after the subdivision

After subdividing the edge of a white dart `a` (`OState.subdivide`), the reading of every white face is unchanged
(`OState.subdivide_reading`): on the old darts other than `a` the entries are the old ones; the entry of `a` reads
the fringes of the edge of `b = right a`, which now hang on the edge of `p₁ = right a`; the two new darts `q₁`, `q₂`
have empty entries; and the dart after them reads the white corner at `b`, where it read the white corner at
`right a = b` before.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source

variable {D : Type} [Fintype D] [DecidableEq D]

namespace OState

variable (st : OState D) (a : D) (c : ℕ)

theorem subdivide_right_inl {x : D} (h₁ : x ≠ a) (h₂ : x ≠ st.S.right a) :
    (st.subdivide a c).deco.right (.inl x) = .inl (st.S.right x) :=
  Subdivide.right_inl st.C a h₁ h₂

theorem subdivide_seg_inl (x : D) : (st.subdivide a c).deco.seg (.inl x) = st.seg x := rfl

theorem subdivide_fringeLegs_inl {y : D} (hy : y ≠ st.S.right a) :
    (st.subdivide a c).deco.fringeLegs (.inl y) = st.deco.fringeLegs y := by
  simp [Deco.fringeLegs, OState.deco, OState.subdivide, OState.subFringes, hy]

/-- The entries of a run of old darts other than `a` and `b`, the dart before the run reading the old white
corner. -/
theorem subdivide_chain_map (hra : ∀ x, st.S.right x = st.S.right a → x = a) :
    ∀ (L : List D) (p : D) (p' : D ⊕ Fin 4), (∀ w ∈ L, w ≠ a ∧ w ≠ st.S.right a) →
      (st.subdivide a c).deco.seg ((st.subdivide a c).deco.right p') = st.seg (st.S.right p) →
      (st.subdivide a c).deco.chain p' (L.map .inl) = st.deco.chain p L
  | [], _, _, _, _ => rfl
  | w :: L, p, p', hL, hp => by
    obtain ⟨h₁, h₂⟩ := hL w List.mem_cons_self
    have hw : (st.subdivide a c).deco.right (.inl w) = .inl (st.S.right w) := st.subdivide_right_inl a c h₁ h₂
    have hrw : st.S.right w ≠ st.S.right a := fun e => h₁ (hra w e)
    simp only [List.map_cons, Deco.chain]
    rw [subdivide_chain_map hra L w (.inl w) (fun z hz => hL z (List.mem_cons_of_mem _ hz))
      (by rw [hw]; rfl)]
    simp only [Deco.entry, hw, st.subdivide_fringeLegs_inl a c hrw, hp]
    rfl

theorem reading_eq_chain {E : Type} (dc : Deco E) {ds : List E} (h : ds ≠ []) :
    dc.reading ds = dc.chain (ds.getLast h) ds := by
  unfold Deco.reading
  rw [List.getLast?_eq_some_getLast h]

theorem subdivide_right_new (i : Fin 4) : (st.subdivide a c).deco.right (.inr i) =
    (Subdivide.rightFun st.S a (.inr i)) := rfl

/-- **The reading of a white face is unchanged by the subdivision.** -/
theorem subdivide_reading (hra : ∀ x, st.S.right x = st.S.right a → x = a) {ds : List D} (hnd : ds.Nodup)
    (hb : st.S.right a ∉ ds) :
    (st.subdivide a c).deco.reading (Subdivide.insAfter (.inl a) [.inr 1, .inr 3] (ds.map .inl)) =
      st.deco.reading ds := by
  have hsb : (st.subdivide a c).deco.seg ((st.subdivide a c).deco.right (.inr 3)) = st.seg (st.S.right a) := by
    rw [subdivide_right_new]; simp [Subdivide.rightFun]; rfl
  have hold : ∀ w ∈ ds, w ≠ a → (st.subdivide a c).deco.seg ((st.subdivide a c).deco.right (.inl w)) =
      st.seg (st.S.right w) := fun w hw hwa => by
    rw [st.subdivide_right_inl a c hwa (fun e => hb (e ▸ hw))]; rfl
  by_cases ha : a ∈ ds
  · obtain ⟨P, Q, rfl⟩ := List.append_of_mem ha
    rw [insAfter_split Sum.inl Subdivide.inl_injective hnd]
    have hP : ∀ w ∈ P, w ≠ a ∧ w ≠ st.S.right a := fun w hw =>
      ⟨fun e => (List.nodup_cons.mp (List.nodup_middle.mp hnd)).1 (List.mem_append_left _ (e ▸ hw)),
        fun e => hb (List.mem_append_left _ (e ▸ hw))⟩
    have hQ : ∀ w ∈ Q, w ≠ a ∧ w ≠ st.S.right a := fun w hw =>
      ⟨fun e => (List.nodup_cons.mp (List.nodup_middle.mp hnd)).1 (List.mem_append_right _ (e ▸ hw)),
        fun e => hb (List.mem_append_right _ (List.mem_cons_of_mem _ (e ▸ hw)))⟩
    -- the dart before the face, old and new
    obtain ⟨g, g', hg, hg', hgs⟩ : ∃ (g : D) (g' : D ⊕ Fin 4), (P ++ a :: Q).getLast? = some g ∧
        (P.map Sum.inl ++ (Sum.inl a : D ⊕ Fin 4) :: ([(Sum.inr 1 : D ⊕ Fin 4), Sum.inr 3] ++ Q.map Sum.inl)).getLast? =
          some g' ∧
        (st.subdivide a c).deco.seg ((st.subdivide a c).deco.right g') = st.seg (st.S.right g) := by
      cases hQe : Q.getLast? with
      | none =>
        have : Q = [] := List.getLast?_eq_none_iff.mp hQe
        subst this
        exact ⟨a, .inr 3, by simp, by simp, hsb⟩
      | some z =>
        have hz : z ∈ Q := List.mem_of_getLast? hQe
        refine ⟨z, .inl z, ?_, ?_, ?_⟩
        · rw [List.getLast?_append, List.getLast?_cons, hQe]; rfl
        · rw [List.getLast?_append, List.getLast?_cons, List.getLast?_append, List.getLast?_map, hQe]; rfl
        · rw [st.subdivide_right_inl a c (hQ z hz).1 (hQ z hz).2]; rfl
    unfold Deco.reading
    rw [hg, hg']
    simp only
    rw [Deco.chain_append, Deco.chain_append]
    have hpp : (st.subdivide a c).deco.seg ((st.subdivide a c).deco.right ((P.map Sum.inl).getLast?.getD g')) =
        st.seg (st.S.right (P.getLast?.getD g)) := by
      cases hPe : P.getLast? with
      | none =>
        have : P = [] := List.getLast?_eq_none_iff.mp hPe
        subst this; simpa using hgs
      | some z =>
        have hz : z ∈ P := List.mem_of_getLast? hPe
        rw [List.getLast?_map, hPe]
        simp only [Option.map_some, Option.getD_some]
        rw [st.subdivide_right_inl a c (hP z hz).1 (hP z hz).2]; rfl
    rw [subdivide_chain_map st a c hra P g g' hP hgs]
    congr 1
    simp only [List.cons_append, List.nil_append, Deco.chain]
    rw [subdivide_chain_map st a c hra Q a (.inr 3) hQ hsb]
    simp only [Deco.entry, List.append_assoc]
    congr 1
    have h₁ : (st.subdivide a c).deco.right (.inr 3) = .inl (st.S.right a) := by
      rw [subdivide_right_new]; simp [Subdivide.rightFun]
    have h₂ : (st.subdivide a c).deco.right (.inr 1) = .inr 2 := by rw [subdivide_right_new]; simp [Subdivide.rightFun]
    have h₃ : (st.subdivide a c).deco.right (.inl a) = .inr 0 := Subdivide.right_a st.C a
    have f₁ : (st.subdivide a c).deco.fringeLegs (.inl (st.S.right a)) = [] := by
      simp [Deco.fringeLegs, OState.deco, OState.subdivide, OState.subFringes]
    have f₂ : (st.subdivide a c).deco.fringeLegs (.inr 2) = [] := by
      simp [Deco.fringeLegs, OState.deco, OState.subdivide, OState.subFringes]
    have f₃ : (st.subdivide a c).deco.fringeLegs (.inr 0) = st.deco.fringeLegs (st.S.right a) := by
      simp [Deco.fringeLegs, OState.deco, OState.subdivide, OState.subFringes]
    have s₂ : (st.subdivide a c).deco.seg (.inr 2) = [] := rfl
    have s₀ : (st.subdivide a c).deco.seg (.inr 0) = [] := rfl
    rw [h₁, h₂, h₃, f₁, f₂, f₃, s₂, s₀, hpp]
    simp [OState.deco]
  · rw [Subdivide.insAfter_of_not_mem (by simpa using ha)]
    cases hl : ds.getLast? with
    | none =>
      have : ds = [] := List.getLast?_eq_none_iff.mp hl
      subst this; rfl
    | some g =>
      have hg : g ∈ ds := List.mem_of_getLast? hl
      unfold Deco.reading
      rw [List.getLast?_map, hl]
      exact subdivide_chain_map st a c hra ds g (.inl g)
        (fun w hw => ⟨fun e => ha (e ▸ hw), fun e => hb (e ▸ hw)⟩) (hold g hg (fun e => ha (e ▸ hg)))

end OState

end SymPlGH.Decision.Even.Open

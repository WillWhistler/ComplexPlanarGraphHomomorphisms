module

public import PlanarHom.FisherRootedFamily
public import PlanarHom.RootedAttachmentDegree

/-!
# Degrees in a finite family of rooted attachments

Private vertices keep their old degree. An old vertex gains the
sum of the root degrees of the copies attached to it.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open scoped Classical BigOperators

variable {V E Sites : Type} [Fintype E] [Fintype Sites]
  {W F : Sites → Type} [∀ i, Fintype (F i)]

private def endpointCount {A B : Type} [Fintype A] (ends : A → B) (v : B) : ℕ :=
  ∑ e, if ends e = v then 1 else 0

omit [Fintype Sites] in
private theorem degree_eq_endpointCounts (G : MultiGraph V E) (v : V) :
    G.degree v = endpointCount G.src v + endpointCount G.dst v := by
  simp [degree,endpointCount]

private def attachedEnds (root : Sites → V) (old : E → V)
    (fresh : ∀ i, F i → PUnit.{1} ⊕ W i) : E ⊕ Sigma F → V ⊕ Sigma W :=
  Sum.elim (Sum.inl ∘ old) (fun e => attachFamilyVertex root e.1 (fresh e.1 e.2))

private theorem endpointCount_attach_new (root : Sites → V) (old : E → V)
    (fresh : ∀ i, F i → PUnit.{1} ⊕ W i) (i : Sites) (x : W i) :
    endpointCount (attachedEnds root old fresh) (.inr ⟨i,x⟩) =
      endpointCount (fresh i) (.inr x) := by
  classical
  unfold endpointCount
  rw [Fintype.sum_sum_type]
  simp only [attachedEnds,Sum.elim_inl,Function.comp_apply,reduceCtorEq,ite_false,Finset.sum_const_zero,zero_add,
    Sum.elim_inr,Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro e _
    have matchSites (z : PUnit.{1} ⊕ W i) :
        attachFamilyVertex root i z = .inr ⟨i,x⟩ ↔ z = .inr x := by
      cases z <;> simp [attachFamilyVertex]
    have together := matchSites (fresh i e)
    by_cases hit : fresh i e = .inr x
    · exact (ite_eq_left (together.mpr hit)).trans (ite_eq_left hit).symm
    · exact (ite_eq_right (mt together.mp hit)).trans (ite_eq_right hit).symm
  · intro j _ different
    apply Finset.sum_eq_zero
    intro e _
    have differentSites (y : W j) : (⟨j,y⟩ : Sigma W) ≠ ⟨i,x⟩ :=
      fun eq => different (congrArg Sigma.fst eq)
    have misses (z : PUnit.{1} ⊕ W j) : attachFamilyVertex root j z ≠ .inr ⟨i,x⟩ := by
      cases z with
      | inl _ => simp [attachFamilyVertex]
      | inr y => simp [attachFamilyVertex,differentSites y]
    exact ite_eq_right (misses (fresh j e))
  · simp

private theorem endpointCount_attach_old (root : Sites → V) (old : E → V)
    (fresh : ∀ i, F i → PUnit.{1} ⊕ W i) (v : V) :
    endpointCount (attachedEnds root old fresh) (.inl v) =
      endpointCount old v +
        ∑ i, if root i = v then endpointCount (fresh i) (.inl PUnit.unit) else 0 := by
  classical
  unfold endpointCount
  rw [Fintype.sum_sum_type]
  simp only [attachedEnds,Sum.elim_inl,Function.comp_apply,Sum.inl.injEq,Sum.elim_inr,Fintype.sum_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases same : root i = v
  · rw [ite_eq_left same]
    apply Finset.sum_congr rfl
    intro e _
    have matchRoot (z : PUnit.{1} ⊕ W i) :
        attachFamilyVertex root i z = .inl v ↔ z = .inl PUnit.unit := by
      rcases z with u | y
      · cases u
        simp [attachFamilyVertex,same]
      · simp [attachFamilyVertex]
    have together := matchRoot (fresh i e)
    by_cases hit : fresh i e = .inl PUnit.unit
    · exact (ite_eq_left (together.mpr hit)).trans (ite_eq_left hit).symm
    · exact (ite_eq_right (mt together.mp hit)).trans (ite_eq_right hit).symm
  · rw [ite_eq_right same]
    apply Finset.sum_eq_zero
    intro e _
    have misses (z : PUnit.{1} ⊕ W i) : attachFamilyVertex root i z ≠ .inl v := by
      cases z <;> simp [attachFamilyVertex,same]
    exact ite_eq_right (misses (fresh i e))

/-- Rooted family attachment retains the degree of each new private
vertex in its own copy. -/
theorem attachFamily_degree_new (G : MultiGraph V E) (root : Sites → V)
    (H : ∀ i, RootedGraph (W i) (F i)) (i : Sites) (x : W i) :
    (G.attachFamily root H).degree (.inr ⟨i,x⟩) = (H i).degree (.inr x) := by
  simp only [degree_eq_endpointCounts]
  change endpointCount (attachedEnds root G.src (fun i => (H i).src)) (.inr ⟨i,x⟩) +
      endpointCount (attachedEnds root G.dst (fun i => (H i).dst)) (.inr ⟨i,x⟩) = _
  rw [endpointCount_attach_new,endpointCount_attach_new]

/-- The degree of an original site records precisely its attached
root occurrences. -/
theorem attachFamily_degree_old (G : MultiGraph V E) (root : Sites → V)
    (H : ∀ i, RootedGraph (W i) (F i)) (v : V) :
    (G.attachFamily root H).degree (.inl v) =
      G.degree v + ∑ i, if root i = v then (H i).degree (.inl PUnit.unit) else 0 := by
  simp only [degree_eq_endpointCounts]
  change endpointCount (attachedEnds root G.src (fun i => (H i).src)) (.inl v) +
      endpointCount (attachedEnds root G.dst (fun i => (H i).dst)) (.inl v) = _
  rw [endpointCount_attach_old,endpointCount_attach_old]
  have sums :
      (∑ i, if root i = v then endpointCount (H i).src (.inl PUnit.unit) else 0) +
        (∑ i, if root i = v then endpointCount (H i).dst (.inl PUnit.unit) else 0) =
        ∑ i, if root i = v then
          endpointCount (H i).src (.inl PUnit.unit) + endpointCount (H i).dst (.inl PUnit.unit)
        else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases same : root i = v <;> simp [same]
  rw [← sums]
  ac_rfl

omit [Fintype Sites] [∀ i, Fintype (F i)] in
/-- Attaching copies of rooted graphs at a vertex adds the number of copies times the root degree
    to its degree. -/
theorem attachCopies_degree_old [Fintype V] {W' F' : V → Type}
    [∀ v, Fintype (F' v)] (G : MultiGraph V E) (copies : V → ℕ)
    (H : ∀ v, RootedGraph (W' v) (F' v)) (v : V) :
    (G.attachFamily (fun i : Σ v, Fin (copies v) => i.1) (fun i => H i.1)).degree (.inl v) =
      G.degree v + copies v * (H v).degree (.inl PUnit.unit) := by
  classical
  rw [attachFamily_degree_old]
  congr 1
  rw [Fintype.sum_sigma,Finset.sum_eq_single v]
  · simp only [ite_true]
    let d := (H v).degree (.inl PUnit.unit)
    have sumRead : (∑ _ : Fin (copies v), d) = copies v * d := by
      simp [Finset.sum_const]
    exact sumRead
  · intro w _ different
    simp [different]
  · simp

end PlanarHom.MultiGraph

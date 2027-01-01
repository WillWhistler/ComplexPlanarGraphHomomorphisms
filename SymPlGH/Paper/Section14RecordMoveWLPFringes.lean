module

public import SymPlGH.Paper.Section14RecordMoveWLPVerts
public import SymPlGH.Paper.Section14RecordMoveWLPNaming
public import SymPlGH.Paper.Section14RecordMoveWLPMatch

/-!
# The stretches after the move at an unshaded doubled leaf (Lemma 14.11)

After the move the fringe on the edge before the corner `P_z` is its old fringe followed by the hanging trees of the
leaf, renamed (`OState.lpFringes`); in the record the stretch on that edge is the old stretch followed by the stretch
on the edge of `R d`, the tree of the leaf and the stretch on the edge of `L d` (`Record.leafStretches`). Every other
fringe and stretch is kept. When the old fringes agree with the old stretches, the new ones agree (`wlp_fringes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem lookup_map_inj {β : Type} (f : ℕ → ℕ) (g : ℕ → β) {i : ℕ} :
    ∀ {l : List ℕ}, (∀ j ∈ l, f j = f i → j = i) → i ∈ l → (l.map fun j => (f j, g j)).lookup (f i) = some (g i)
  | [], _, h => absurd h List.not_mem_nil
  | j :: l, hinj, hi => by
    simp only [List.map_cons, List.lookup]
    by_cases e : f i = f j
    · have := hinj j List.mem_cons_self e.symm
      subst this
      simp
    · have hne : j ≠ i := fun h => e (h ▸ rfl)
      have hi' : i ∈ l := (List.mem_cons.mp hi).resolve_left hne.symm
      rw [show (f i == f j) = false from beq_false_of_ne e]
      exact lookup_map_inj f g (fun j' hj' => hinj j' (List.mem_cons_of_mem _ hj')) hi'

/-- **The stretch after the move at a surviving dart** of a shaded face. -/
theorem leafStretches_lookup (r : Record) (d : ℕ) {i : ℕ} (hi : i < r.graph.count)
    (hk : r.graph.leafKeep d i = true) (hsh : r.graph.shadedAt i = true) :
    ((r.leafStretches d).lookup (r.graph.leafRank d i)).getD [] =
      if i = r.graph.R (r.graph.leafKi d) then r.stretchAt i ++ r.leafInterval d else r.stretchAt i := by
  unfold Record.leafStretches
  rw [lookup_map_inj (r.graph.leafRank d) (fun i => if i = r.graph.R (r.graph.leafKi d) then
    r.stretchAt i ++ r.leafInterval d else r.stretchAt i)
    (fun j hj e => rankBelow_injective _ (Bool.and_eq_true _ _ ▸ (List.mem_filter.mp hj).2).1 hk e)
    (List.mem_filter.mpr ⟨List.mem_range.mpr hi, by rw [hk, hsh]; rfl⟩)]
  rfl

/-- **No stretch after the move at a surviving dart of an unshaded face.** -/
theorem leafStretches_lookup_unshaded (r : Record) (d : ℕ) {i : ℕ} (hk : r.graph.leafKeep d i = true)
    (hsh : r.graph.shadedAt i = false) :
    ((r.leafStretches d).lookup (r.graph.leafRank d i)).getD [] = [] := by
  unfold Record.leafStretches
  rw [List.lookup_eq_none_iff.mpr]
  · rfl
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  have hj' := Bool.and_eq_true _ _ ▸ (List.mem_filter.mp hj).2
  refine bne_iff_ne.mpr fun e => ?_
  have := rankBelow_injective _ hk hj'.1 e
  rw [← this, hsh] at hj'
  exact absurd hj'.2 (by decide)

/-- The relation of a fringe tree of the state and a hanging tree of the record. -/
def FringeRel (Kt : OpenKit) (ws : WordProgram) (nm : Naming) (f : Bool × CTree) (g : Bool × RTree) : Prop :=
  f.1 = g.1 ∧ CTree.Matches Kt f.1 f.2 (g.2.toCTree ws nm)

theorem forall₂_fringe_congr {Kt : OpenKit} {ws ws' : WordProgram} {nm nm' : Naming} :
    ∀ {l : List (Bool × CTree)} {l' : List (Bool × RTree)}, List.Forall₂ (FringeRel Kt ws nm) l l' →
      (∀ t ∈ l', t.2.toCTree ws' nm' = t.2.toCTree ws nm) → List.Forall₂ (FringeRel Kt ws' nm') l l'
  | [], [], _, _ => List.Forall₂.nil
  | _ :: _, t :: _, List.Forall₂.cons h hs, hc => by
    refine List.Forall₂.cons ⟨h.1, ?_⟩ (forall₂_fringe_congr hs fun t' ht' => hc t' (List.mem_cons_of_mem _ ht'))
    rw [hc t List.mem_cons_self]
    exact h.2

theorem forall₂_fringe_rename {Kt : OpenKit} {ws ws' : WordProgram} {nm nm' : Naming} (σ : ℕ → ℕ) :
    ∀ {l : List (Bool × CTree)} {l' : List (Bool × RTree)}, List.Forall₂ (FringeRel Kt ws nm) l l' →
      (∀ t ∈ l', t.2.toCTree ws' nm' = (t.2.toCTree ws nm).mapLegs σ) →
      List.Forall₂ (FringeRel Kt ws' nm') (l.map fun f => (f.1, f.2.mapLegs σ)) l'
  | [], [], _, _ => List.Forall₂.nil
  | _ :: _, t :: _, List.Forall₂.cons h hs, hc => by
    refine List.Forall₂.cons ⟨h.1, ?_⟩ (forall₂_fringe_rename σ hs fun t' ht' => hc t' (List.mem_cons_of_mem _ ht'))
    rw [hc t List.mem_cons_self]
    exact h.2.mapLegs σ

section Fringes

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {Dt : Type} [Fintype Dt] [DecidableEq Dt] {c : OState Dt} {pl : LeafPlan Dt}
  (move : LeafAt c.S c.OuterP c.markedP pl.d)

/-- **The fringes after the move agree** with the stretches of the record after the move. -/
theorem wlp_fringes {r : Record} {nm : Naming} (e : Dt ≃ Fin r.graph.count)
    (hL : ∀ x, (e (c.S.left x)).val = r.graph.left.getD (e x) 0)
    (hR : ∀ x, (e (c.S.right x)).val = r.graph.right.getD (e x) 0)
    (hfr : ∀ x, List.Forall₂ (FringeRel Kt r.program nm) (c.fringes x) (r.stretchAt (e x).val))
    (hTu : CTree.Matches Kt (c.C.shore pl.d) pl.Tu ((r.vertexTreeAt (e pl.d)).toCTree r.program nm))
    (hshore : c.C.shore pl.d = r.graph.shore.getD (e pl.d) false)
    {m : ℕ} (e' : (move.cut c.C).Dart ≃ Fin m)
    (he' : ∀ y, (e' y).val = r.graph.leafRank (e pl.d) (e ((move.cut c.C).flag y)))
    (hsR : r.graph.shadedAt (e (c.S.right (c.lpKi pl))).val = true)
    (hun : ∀ x, r.graph.shadedAt (e x).val = false → r.stretchAt (e x).val = [])
    (ws' : WordProgram) (nm' : Naming)
    (hfix : ∀ x, x ≠ c.S.right pl.d → x ≠ c.S.left pl.d → ∀ t ∈ r.stretchAt (e x).val,
      t.2.toCTree ws' nm' = t.2.toCTree r.program nm)
    (hren : ∀ t ∈ r.leafInterval (e pl.d), t.2.toCTree ws' nm' =
      (t.2.toCTree r.program nm).mapLegs (renameTo (intervalLegs (c.lpInterval pl)) pl.y')) (y : (move.cut c.C).Dart) :
    List.Forall₂ (FringeRel Kt ws' nm') ((c.lpNext Kt move).strip.fringes y)
      (((r.leafStretches (e pl.d)).lookup (e' y).val).getD []) := by
  have hkeep : r.graph.leafKeep (e pl.d) (e ((move.cut c.C).flag y)) = true :=
    (leafKeep_iff e hL hR move ((move.cut c.C).flag y)).1 ⟨y, rfl⟩
  obtain ⟨hx₁, hx₂, hx₃, hx₄⟩ := (LeafAt.cut_flag_iff c.C move ((move.cut c.C).flag y)).1 ⟨y, rfl⟩
  rw [he']
  cases hsh : r.graph.shadedAt (e ((move.cut c.C).flag y)).val with
  | false =>
    rw [leafStretches_lookup_unshaded r _ hkeep hsh]
    have hx : (move.cut c.C).flag y ≠ c.S.right (c.lpKi pl) := fun h => by
      rw [h, hsR] at hsh; exact absurd hsh (by decide)
    show List.Forall₂ _ (c.lpFringes pl ((move.cut c.C).flag y)) []
    unfold OState.lpFringes
    rw [Function.update_of_ne hx]
    have h₀ := hfr ((move.cut c.C).flag y)
    rw [hun _ hsh] at h₀
    rw [List.forall₂_nil_right_iff.mp h₀]
    exact List.Forall₂.nil
  | true =>
    rw [leafStretches_lookup r _ (e ((move.cut c.C).flag y)).isLt hkeep hsh]
    have hR' : ∀ z, r.graph.R (e z) = (e (c.S.right z)).val := fun z => (hR z).symm
    have hL' : ∀ z, r.graph.L (e z) = (e (c.S.left z)).val := fun z => (hL z).symm
    have inj : ∀ a b : Dt, (e a).val = (e b).val ↔ a = b := fun a b =>
      ⟨fun h => e.injective (Fin.ext h), fun h => h ▸ rfl⟩
    have hkiR : r.graph.R (r.graph.leafKi (e pl.d)) = (e (c.S.right (c.lpKi pl))).val := by
      rw [leafKi_enum e hL hR, hR']
      rfl
    show List.Forall₂ _ (c.lpFringes pl ((move.cut c.C).flag y)) _
    unfold OState.lpFringes
    by_cases hx : ((move.cut c.C).flag y) = c.S.right (c.lpKi pl)
    · rw [hx, Function.update_self, if_pos (by rw [hkiR])]
      have hrd : c.S.right (c.lpKi pl) ≠ c.S.right pl.d := by rw [← hx]; exact hx₃
      have hld : c.S.right (c.lpKi pl) ≠ c.S.left pl.d := by rw [← hx]; exact hx₂
      refine List.rel_append (forall₂_fringe_congr (hfr _) (hfix _ hrd hld)) ?_
      unfold m2Renamed
      refine forall₂_fringe_rename _ ?_ hren
      unfold OState.lpInterval Record.leafInterval
      rw [hR', hL']
      exact List.rel_append (hfr _) (List.Forall₂.cons ⟨hshore, hshore ▸ hTu⟩ (hfr _))
    · rw [Function.update_of_ne hx, if_neg (by rw [hkiR, inj]; exact hx)]
      exact forall₂_fringe_congr (hfr ((move.cut c.C).flag y)) (hfix ((move.cut c.C).flag y) hx₃ hx₂)

end Fringes

end SymPlGH.Paper.Section14Record

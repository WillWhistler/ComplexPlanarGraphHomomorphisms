module

public import SymPlGH.Paper.Section14RecordEntranceForms

/-!
# The entrance writes no detached tree

The record of the entrance with the base-vector forms of its contents (`entranceWithForms`, Lemma 14.21) writes its
expressions with boxes and their completed maps, cups, closings, fixed scalars, rotations and juxtapositions only:
none of its nodes is a detached tree (`entranceWithForms_noDetached`). So its detached trees are small
(`entranceWithForms_detachedSmall`), as the run of Lemma 14.23 asks of its first record.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
  SymPlGH.Decision.Even.Open

/-- **No node of the expressions of a record is a detached tree.** -/
def Record.NoDetached (r : Record) : Prop := ∀ e ∈ r.exprs, ∀ (t : RTree) (N : ℕ), e ≠ .detached t N

theorem Record.NoDetached.detachedSmall {r : Record} (h : r.NoDetached) (g : ℕ) : r.DetachedSmall g :=
  fun e he t N hE => absurd hE (h e he t N)

theorem Record.NoDetached.pushExpr {r : Record} (h : r.NoDetached) {e : ENode}
    (he : ∀ (t : RTree) (N : ℕ), e ≠ .detached t N) : (r.pushExpr e).NoDetached := by
  intro x hx t N
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx t N
  · rw [List.mem_singleton.mp hx]; exact he t N

theorem Record.NoDetached.pushExprs : ∀ {r : Record} (_ : r.NoDetached) {es' : List ENode}
    (_ : ∀ e ∈ es', ∀ (t : RTree) (N : ℕ), e ≠ .detached t N), (r.pushExprs es').NoDetached
  | _, h, [], _ => h
  | _, h, e :: _, hes => Record.NoDetached.pushExprs (h.pushExpr (hes e (List.mem_cons_self ..)))
      fun e' he' => hes e' (List.mem_cons_of_mem _ he')

section Build

variable (banks : List ℕ) (base₀ : ℕ)

theorem noDetached_boxStep {r : Record} (h : r.NoDetached) (R L : Option ℕ) (tag t : ℕ) (g : List ℕ) :
    (boxStep banks base₀ R L tag t g r).1.NoDetached :=
  h.pushExprs (by intro e he t N hE; subst hE; simp at he)

theorem noDetached_cupStep {r : Record} (h : r.NoDetached) (p : ℕ) : (cupStep p r).1.NoDetached :=
  h.pushExprs (by intro e he t N hE; subst hE; simp at he)

theorem noDetached_closeStep {rf : Record × BVForm} (h : rf.1.NoDetached) (i p : ℕ) :
    (closeStep i p rf).1.NoDetached :=
  h.pushExprs (by intro e he t N hE; subst hE; simp at he)

theorem noDetached_scalarStep {rf : Record × BVForm} (h : rf.1.NoDetached) (c : ℕ) :
    (scalarStep c rf).1.NoDetached :=
  h.pushExprs (by intro e he t N hE; subst hE; simp at he)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem rotSideNode_ne (s : Bool) (Q : Word) (p : ℕ) (o : Option ℕ) (t : RTree) (N : ℕ) :
    rotSideNode ops s Q p o ≠ .detached t N := by
  cases o <;> simp [rotSideNode]

theorem noDetached_rotStep {rf : Record × BVForm} (h : rf.1.NoDetached) (p k : ℕ) :
    (rotStep ops p k rf).1.NoDetached := by
  refine h.pushExprs ?_
  intro e he t N hE
  subst hE
  simp only [rotateNodes, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he | he | he | he
  · exact rotSideNode_ne ops _ _ _ _ t N he.symm
  · exact rotSideNode_ne ops _ _ _ _ t N he.symm
  all_goals exact ENode.noConfusion he

theorem noDetached_juxtStep {rf : Record × BVForm} (h : rf.1.NoDetached) (f₁ : BVForm) :
    (juxtStep banks base₀ ops f₁ rf).1.NoDetached :=
  (h.pushExpr (by intro t N hE; exact ENode.noConfusion hE)).pushExprs
    (by intro e he t N hE; subst hE; simp [juxtNodes] at he)

end Build

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

theorem noDetached_sectorStep {r : Record} (h : r.NoDetached) (s : Bool) (key m o k : ℕ) :
    (sectorStep C x wt ops B banks s key m o k r).1.NoDetached := by
  unfold sectorStep
  split_ifs
  · exact noDetached_boxStep _ _ h _ _ _ _ _
  · exact noDetached_cupStep h _
  · exact noDetached_rotStep ops (noDetached_boxStep _ _ h _ _ _ _ _) _ _
  · exact noDetached_closeStep (noDetached_juxtStep _ _ ops (noDetached_boxStep _ _
      (noDetached_rotStep ops (noDetached_boxStep _ _ h _ _ _ _ _) _ _) _ _ _ _ _) _) _ _

theorem noDetached_dartStep {r : Record} (h : r.NoDetached) (d : Fin (board D x).dartCount) :
    (dartStep C x wt ops B banks d r).1.NoDetached :=
  noDetached_sectorStep C x wt ops B banks h _ _ _ _ _

theorem noDetached_pairStep {r : Record} (h : r.NoDetached) (dR dL : Fin (board D x).dartCount) :
    (pairStep C x wt ops B banks dR dL r).1.NoDetached := by
  unfold pairStep
  dsimp only
  exact noDetached_closeStep (noDetached_juxtStep _ _ ops (noDetached_dartStep C x wt ops B banks
    (noDetached_rotStep ops (noDetached_closeStep (noDetached_juxtStep _ _ ops (noDetached_dartStep C x wt ops B banks
      (noDetached_rotStep ops (noDetached_boxStep _ _ h _ _ _ _ _) _ _) _) _) _ _) _ _) _) _) _ _

theorem noDetached_pairsRest : ∀ (l : List (Fin (board D x).dartCount)) {rf : Record × BVForm},
    rf.1.NoDetached → (pairsRest C x wt ops B banks l rf).1.NoDetached
  | dR :: dL :: l, _, h => by
      rw [pairsRest]
      exact noDetached_pairsRest l (noDetached_juxtStep banks (bankBase C x wt) ops
        (noDetached_pairStep C x wt ops B banks h dR dL) _)
  | [], _, h => by unfold pairsRest; exact h
  | [_], _, h => by unfold pairsRest; exact h

theorem noDetached_faceStep {r : Record} (h : r.NoDetached) (d : Fin (board D x).dartCount) :
    (faceStep C x wt ops B banks d r).1.NoDetached := by
  unfold faceStep
  split
  · exact noDetached_pairsRest C x wt ops B banks _ (noDetached_pairStep C x wt ops B banks h _ _)
  · exact noDetached_boxStep _ _ h _ _ _ _ _

theorem noDetached_scalarsStep : ∀ (cs : List ℕ) {rf : Record × BVForm}, rf.1.NoDetached →
    (scalarsStep cs rf).1.NoDetached
  | [], _, h => h
  | c :: cs, _, h => noDetached_scalarsStep cs (noDetached_scalarStep h c)

theorem noDetached_facesStep : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) {r : Record},
    r.NoDetached → (facesStep C x wt ops B banks first ds r).1.NoDetached
  | _, [], _, h => h
  | first, d :: ds, r, h => by
      rw [facesStep]
      refine noDetached_facesStep false ds ?_
      cases first
      · exact noDetached_faceStep C x wt ops B banks h d
      · exact noDetached_scalarsStep _ (noDetached_faceStep C x wt ops B banks h d)

/-- **The entrance writes no detached tree.** -/
theorem entranceWithForms_noDetached : (entranceWithForms C x wt ops B banks).NoDetached :=
  noDetached_facesStep C x wt ops B banks true (faceStarts x) (fun _ he => absurd he List.not_mem_nil)

/-- **The detached trees of the entrance are small** (there are none). -/
theorem entranceWithForms_detachedSmall (g : ℕ) : (entranceWithForms C x wt ops B banks).DetachedSmall g :=
  (entranceWithForms_noDetached C x wt ops B banks).detachedSmall g

end Instance

end SymPlGH.Paper.Section14Record

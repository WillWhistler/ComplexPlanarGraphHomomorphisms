module

public import SymPlGH.Even.Direct.TerminalStarts
public import SymPlGH.Even.Direct.TerminalNodeStarted
public import SymPlGH.Even.Direct.Cut.CutStartsList

/-!
# One own start per strand at the owners of a terminal state

Lemma 14.34 (a strand is a path through the nodes with one start, chosen at an end or at a cut of a circle).

An owner starts strands at its own start ends (`OwnStartEnd`): the free ends at which strands start, and the first ends
of the cuts of the circles inside its recipe. Two own start ends on one strand are equal (`ownStartEnd_eq_of_linked`):
a strand meets one free end at which it does not leave its letter, a circle carries no free end, and a circle has one
cut. So the labels of distinct own start ends of an owner are among the labels of the places at which it starts strands
and its fresh labels, each counted once (`ownStart_subperm`), and the fresh labels of the own start ends of all owners
are distinct (`ownFresh_nodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

/-- **An own start end of an owner** (Lemma 14.34): a free end of its recipe at which a strand starts, or the first end
of the cut of a circle inside its recipe. -/
def OwnStartEnd (p : MacroState) (v : MacroVertex) (r : Recipe) (e : (ℕ × ℕ) × Bool) : Prop :=
  Expr.FreeEnd p.1.1 listOne tsrc (ownerLab listOne tsrc p v) r e ∨
    (e.1 ∈ Expr.circleCutsOf p.1.1 listOne tsrc rail r ∧ e.2 = false)

/-- **The fresh labels of a list of own start ends of a node**: those of the ends on strands meeting no place. -/
def ownFresh (p : MacroState) (v : MacroVertex) (E : List ((ℕ × ℕ) × Bool)) : List StrandStart :=
  match v.1 with
  | .inl _ => []
  | .inr r => (E.filter fun e => (portIndex listOne tsrc p.1.1 r e.1).isNone).map
      fun e => startLabel listOne tsrc p v r e.1

section Terminal

variable {listOne tsrc} {p : MacroState} (hF : SegFacts listOne tsrc p)

include hF

/-- **Two own start ends of an owner on one strand are equal** (Lemma 14.34). -/
theorem ownStartEnd_eq_of_linked {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r)
    (hOnce : r.TablesOnce p.1.1 listOne tsrc) {e e' : (ℕ × ℕ) × Bool} (he : OwnStartEnd listOne tsrc rail p v r e)
    (he' : OwnStartEnd listOne tsrc rail p v r e') (h : Expr.Linked p.1.1 listOne tsrc r e.1 e'.1) : e = e' := by
  have hnd := owner_nodup hF hv hr
  obtain ⟨hLT, -, -⟩ := ownerLab_spec hF hv hr
  have hTy : r.Typed p.1.1 := (hF.words v hv r hr).1
  have hC := hF.tables v hv r hr
  rcases he with hfe | ⟨hcut, hb⟩
  · rcases he' with hfe' | ⟨hcut', -⟩
    · obtain ⟨e₁, hout, hend⟩ := Expr.FreeEnd.strand_end p.1.1 listOne tsrc _ hnd hOnce hLT hTy hC hfe
      rcases hend e'.1 h e'.2 hfe'.2.1 with h1 | h1
      · exact h1.symm
      · have h2 := hfe'.2.2.2
        have h3 : e' = e₁ := h1
        rw [h3, hout] at h2
        exact absurd h2 (by decide)
    · exact absurd hfe.2.1
        (((Expr.mem_circleCutsOf p.1.1 listOne tsrc rail).mp hcut').2.1 e.1 (Relation.EqvGen.symm _ _ h) e.2)
  · rcases he' with hfe' | ⟨hcut', hb'⟩
    · exact absurd hfe'.2.1 (((Expr.mem_circleCutsOf p.1.1 listOne tsrc rail).mp hcut).2.1 e'.1 h e'.2)
    · exact Prod.ext (Expr.eq_of_circleCuts_linked p.1.1 listOne tsrc rail hcut hcut' h) (hb.trans hb'.symm)

omit hF in
/-- **An own start end is at a letter of its owner.** -/
theorem ownStartEnd_pos {v : MacroVertex} {r : Recipe}
    {e : (ℕ × ℕ) × Bool} (he : OwnStartEnd listOne tsrc rail p v r e) :
    e.1 ∈ r.addresses.flatMap (Expr.posWord p.1.1) := by
  rcases he with hfe | ⟨hcut, -⟩
  · exact hfe.1
  · have ha := Expr.address_of_mem_circleCutsOf p.1.1 listOne tsrc rail hcut
    have hlt := ((Expr.mem_capLetters p.1.1 rail).mp ((Expr.mem_circleCutsOf p.1.1 listOne tsrc rail).mp hcut).1).2.1
    exact List.mem_flatMap.mpr ⟨e.1.1, ha, (Expr.mem_posWord p.1.1).mpr ⟨rfl, hlt⟩⟩

omit hF in
/-- **The fresh labels of own start ends are fresh labels of letters of their owner.** -/
theorem mem_ownFresh {v : MacroVertex} (hv : v ∈ p.1.2.2) {E : List ((ℕ × ℕ) × Bool)}
    (hEo : ∀ r, v.1 = .inr r → ∀ e ∈ E, OwnStartEnd listOne tsrc rail p v r e) {l : StrandStart}
    (hl : l ∈ ownFresh listOne tsrc p v E) :
    ∃ r, v.1 = .inr r ∧ ∃ y ∈ r.addresses.flatMap (Expr.posWord p.1.1),
      l = (freshRibbon p, ((chainOccs p y.1).getD y.2 (0, false)).1) := by
  rcases hr : v.1 with l' | r
  · simp [ownFresh, hr] at hl
  · refine ⟨r, rfl, ?_⟩
    simp only [ownFresh, hr] at hl
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
    obtain ⟨heE, hek⟩ := List.mem_filter.mp he
    obtain ⟨h1, h2⟩ := start_fresh hv hr (ownStartEnd_pos rail (hEo r hr e heE))
      (Option.isNone_iff_eq_none.mp hek)
    exact ⟨_, h1, h2⟩

omit hF in
/-- **The fresh labels of own start ends are fresh.** -/
theorem ownFresh_freshRibbon {v : MacroVertex} (hv : v ∈ p.1.2.2) {E : List ((ℕ × ℕ) × Bool)}
    (hEo : ∀ r, v.1 = .inr r → ∀ e ∈ E, OwnStartEnd listOne tsrc rail p v r e) :
    ∀ l ∈ ownFresh listOne tsrc p v E, l.1 = freshRibbon p := by
  intro l hl
  obtain ⟨r, -, y, -, rfl⟩ := mem_ownFresh rail hv hEo hl
  rfl

/-- **The fresh labels of the own start ends of all owners are distinct** (Lemma 14.34: every strand has one start). -/
theorem ownFresh_nodup (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc)
    (E : MacroVertex → List ((ℕ × ℕ) × Bool)) (hE : ∀ v ∈ p.1.2.2, (E v).Nodup)
    (hEo : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ e ∈ E v, OwnStartEnd listOne tsrc rail p v r e) :
    (p.1.2.2.flatMap fun v => ownFresh listOne tsrc p v (E v)).Nodup := by
  have hpw : p.1.2.2.Pairwise fun v u => (ownerAddrs v).Disjoint (ownerAddrs u) :=
    (List.nodup_flatMap.mp hF.nodup).2
  refine List.nodup_flatMap.mpr ⟨fun v hv => ?_, hpw.imp_of_mem fun {v u} hv hu hvu => ?_⟩
  · rcases hr : v.1 with l | r
    · simp [ownFresh, hr]
    · simp only [ownFresh, hr]
      refine List.Nodup.map_on (fun e he e' he' hee' => ?_) ((hE v hv).filter _)
      obtain ⟨heE, hek⟩ := List.mem_filter.mp he
      obtain ⟨heE', hek'⟩ := List.mem_filter.mp he'
      have ho := hEo v hv r hr e heE
      have ho' := hEo v hv r hr e' heE'
      have hpos := ownStartEnd_pos rail ho
      have hpos' := ownStartEnd_pos rail ho'
      obtain ⟨hy, eq1⟩ := start_fresh hv hr hpos (Option.isNone_iff_eq_none.mp hek)
      obtain ⟨hy', eq2⟩ := start_fresh hv hr hpos' (Option.isNone_iff_eq_none.mp hek')
      rw [eq1, eq2, Prod.mk.injEq] at hee'
      obtain ⟨a, ha, hya⟩ := List.mem_flatMap.mp hy
      obtain ⟨a', ha', hya'⟩ := List.mem_flatMap.mp hy'
      obtain ⟨h1, h2⟩ := (Expr.mem_posWord p.1.1).mp hya
      obtain ⟨h1', h2'⟩ := (Expr.mem_posWord p.1.1).mp hya'
      subst h1 h1'
      obtain ⟨ew, ei⟩ := chainOccs_inj p (recipeAddrs_of_owner hv hr ha) (recipeAddrs_of_owner hv hr ha') h2 h2'
        hee'.2
      have hrep : strandRep listOne tsrc p.1.1 r e.1 = strandRep listOne tsrc p.1.1 r e'.1 := Prod.ext ew ei
      have hl := (strandRep_spec (listOne := listOne) (tsrc := tsrc) hpos).2
      have hl' := (strandRep_spec (listOne := listOne) (tsrc := tsrc) hpos').2
      rw [hrep] at hl
      exact ownStartEnd_eq_of_linked rail hF hv hr (hOnce v hv r hr) ho ho'
        (Relation.EqvGen.trans _ _ _ hl (Relation.EqvGen.symm _ _ hl'))
  · intro l hl hl'
    obtain ⟨r, hr, y, hy, rfl⟩ := mem_ownFresh rail hv (hEo v hv) hl
    obtain ⟨r', hr', y', hy', e⟩ := mem_ownFresh rail hu (hEo u hu) hl'
    rw [Prod.mk.injEq] at e
    obtain ⟨a, ha, hya⟩ := List.mem_flatMap.mp hy
    obtain ⟨a', ha', hya'⟩ := List.mem_flatMap.mp hy'
    obtain ⟨h1, h2⟩ := (Expr.mem_posWord p.1.1).mp hya
    obtain ⟨h1', h2'⟩ := (Expr.mem_posWord p.1.1).mp hya'
    subst h1 h1'
    obtain ⟨ew, -⟩ := chainOccs_inj p (recipeAddrs_of_owner hv hr ha) (recipeAddrs_of_owner hu hr' ha') h2 h2' e.2
    rw [ew] at ha
    exact hvu (by simpa [ownerAddrs, hr] using ha) (by simpa [ownerAddrs, hr'] using ha')

/-- **The labels of distinct own start ends of an owner are among the labels of its starting places and its fresh
labels, each counted once** (Lemma 14.34). -/
theorem ownStart_subperm {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {v : MacroVertex}
    (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) (hOnce : r.TablesOnce p.1.1 listOne tsrc)
    (hLC : LabelComponents T listOne tsrc p) (hnodup : (nodeStartPlaces T listOne tsrc p).Nodup)
    (hold : ∀ x ∈ nodeStartPlaces T listOne tsrc p, OldPlace T p x) {E : List ((ℕ × ℕ) × Bool)} (hE : E.Nodup)
    (hEo : ∀ e ∈ E, OwnStartEnd listOne tsrc rail p v r e) :
    (E.map fun e => startLabel listOne tsrc p v r e.1).Subperm
      ((nodeStartsAt T listOne tsrc p v).filterMap (positionLabel p) ++ ownFresh listOne tsrc p v E) := by
  set f := fun e : (ℕ × ℕ) × Bool => startLabel listOne tsrc p v r e.1 with hf
  have hperm := (List.filter_append_perm (fun e => (portIndex listOne tsrc p.1.1 r e.1).isSome) E).map f
  refine (hperm.subperm_right).mp ?_
  have hfresh : (E.filter fun e => !(portIndex listOne tsrc p.1.1 r e.1).isSome).map f =
      ownFresh listOne tsrc p v E := by
    simp only [ownFresh, hr, hf, Option.not_isSome]
  rw [List.map_append, hfresh]
  refine List.Subperm.append ?_ (List.Subperm.refl _)
  have hsub : List.Sublist (nodeStartsAt T listOne tsrc p v) (nodeStartPlaces T listOne tsrc p) := by
    rw [nodeStartPlaces_eq, List.flatMap_def]
    exact List.sublist_flatten_of_mem (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hnodupv : (nodeStartsAt T listOne tsrc p v).Nodup := hsub.nodup hnodup
  rw [nodeStartsAt_owner T p hr] at hnodupv
  have hidx : (ownerStartIdx listOne tsrc p v r).Nodup := (List.nodup_range).filter _
  have hport : ∀ e ∈ E.filter fun e => (portIndex listOne tsrc p.1.1 r e.1).isSome, ∃ k π,
      portIndex listOne tsrc p.1.1 r e.1 = some k ∧ k ∈ ownerStartIdx listOne tsrc p v r ∧
        (v.2.flatMap (portPlaces p))[k]? = some π ∧ π ∈ nodeStartPlaces T listOne tsrc p ∧
          positionLabel p π = some (f e) := by
    intro e he
    obtain ⟨heE, hek⟩ := List.mem_filter.mp he
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hek
    have hfe : Expr.FreeEnd p.1.1 listOne tsrc (ownerLab listOne tsrc p v) r e := by
      rcases hEo e heE with hfe | ⟨hcut, -⟩
      · exact hfe
      · have hin := ((Expr.mem_circleCutsOf p.1.1 listOne tsrc rail).mp hcut).2.1
        rw [portIndex_inner hF hv hr hin] at hk
        exact absurd hk (by simp)
    obtain ⟨hki, π, hπ, hπl⟩ := freeEnd_portPlace hF hv hr hOnce hfe hk
    refine ⟨k, π, hk, hki, hπ, hsub.subset ?_, hπl⟩
    rw [nodeStartsAt_owner T p hr]
    exact List.mem_filterMap.mpr ⟨k, hki, hπ⟩
  refine List.Nodup.subperm (List.Nodup.map_on (fun e he e' he' hee' => ?_) (hE.filter _)) fun l hl => ?_
  · obtain ⟨k, π, hk, hki, hπ, hπs, hπl⟩ := hport e he
    obtain ⟨k', π', hk', hki', hπ', hπs', hπl'⟩ := hport e' he'
    have hpp : π = π' :=
      hLC.2 π hπs π' hπs' (hold π hπs) (hold π' hπs') (by rw [hπl, hπl', hee'])
    subst hpp
    have hkk : k = k' := eq_of_filterMap_nodup hidx hnodupv hki hki' hπ hπ'
    subst hkk
    obtain ⟨y, b, hy, hxy⟩ := portIndex_some hk
    obtain ⟨y', b', hy', hxy'⟩ := portIndex_some hk'
    rw [hy] at hy'
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hy')
    exact ownStartEnd_eq_of_linked rail hF hv hr hOnce (hEo e (List.mem_filter.mp he).1)
      (hEo e' (List.mem_filter.mp he').1) (Relation.EqvGen.trans _ _ _ hxy (Relation.EqvGen.symm _ _ hxy'))
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
    obtain ⟨k, π, -, hki, hπ, -, hπl⟩ := hport e he
    refine List.mem_filterMap.mpr ⟨π, ?_, hπl⟩
    rw [nodeStartsAt_owner T p hr]
    exact List.mem_filterMap.mpr ⟨k, hki, hπ⟩

end Terminal

/-- **A free leg of an owner at which a strand starts is a free end of its recipe** (Section 14), at a state whose
owners read disjoint addresses. -/
theorem freeEnd_of_legStart {p : MacroState} (hnd : (recipeAddrsOf p.1.2.2).Nodup) {v : MacroVertex}
    (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) {x : ℕ × ℕ} {b : Bool} (hx : x.1 ∈ r.addresses)
    (h : CutGraph.LegStart listOne tsrc rail p (.own x b)) :
    Expr.FreeEnd p.1.1 listOne tsrc (ownerLab listOne tsrc p v) r (x, b) := by
  obtain ⟨v', r', x', b', hv', hr', heq, hx', -, hjoin, htgt, hout⟩ := h
  cases heq
  have ha' : x.1 ∈ r'.addresses := Expr.addr_of_mem_positions p.1.1 hx'
  have e1 := addrOwner_eq hnd (CutGraph.vertexAt_mem p hv') hr' ha'
  have e2 := addrOwner_eq hnd hv hr hx
  have heqv : CutGraph.vertexAt p v' = v := Option.some.inj (e1.symm.trans e2)
  rw [heqv] at hr' hout
  rw [hr] at hr'
  obtain rfl := Sum.inr.inj hr'
  exact ⟨hx', hjoin, htgt, hout⟩

/-- Pointwise sub-permutations give a sub-permutation of the concatenations. -/
theorem subperm_flatMap_of_forall {α β : Type} (A B : α → List β) :
    ∀ l : List α, (∀ a ∈ l, (A a).Subperm (B a)) → (l.flatMap A).Subperm (l.flatMap B)
  | [], _ => List.Subperm.refl _
  | a :: l, h => by
      simp only [List.flatMap_cons]
      exact (h a List.mem_cons_self).append
        (subperm_flatMap_of_forall A B l fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- **Start labels among the labels of starting places and fresh labels, each counted once, are distinct, all
together** (Lemma 14.34): the starting places carry distinct labels (`LabelComponents`), the fresh labels are
distinct and fresh. -/
theorem nodup_of_subperm_starts {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {p : MacroState}
    (hLC : LabelComponents T listOne tsrc p) (hnodup : (nodeStartPlaces T listOne tsrc p).Nodup)
    (hold : ∀ x ∈ nodeStartPlaces T listOne tsrc p, OldPlace T p x) (Lv F : MacroVertex → List StrandStart)
    (hsub : ∀ v ∈ p.1.2.2, (Lv v).Subperm ((nodeStartsAt T listOne tsrc p v).filterMap (positionLabel p) ++ F v))
    (hF : (p.1.2.2.flatMap F).Nodup) (hFr : ∀ v ∈ p.1.2.2, ∀ l ∈ F v, l.1 = freshRibbon p) :
    (p.1.2.2.flatMap Lv).Nodup := by
  have hsub' : (p.1.2.2.flatMap Lv).Subperm
      ((nodeStartPlaces T listOne tsrc p).filterMap (positionLabel p) ++ p.1.2.2.flatMap F) := by
    rw [nodeStartPlaces_eq, List.filterMap_flatMap]
    exact (subperm_flatMap_of_forall _ _ _ hsub).trans (perm_flatMap_append _ _ _).subperm
  have hplaces : ((nodeStartPlaces T listOne tsrc p).filterMap (positionLabel p)).Nodup :=
    nodup_filterMap_of hnodup fun x hx y hy b hxb hyb =>
      hLC.2 x hx y hy (hold x hx) (hold y hy) (hxb.trans hyb.symm)
  have hdisj : ∀ a ∈ (nodeStartPlaces T listOne tsrc p).filterMap (positionLabel p),
      ∀ b ∈ p.1.2.2.flatMap F, a ≠ b := by
    intro a ha b hb hab
    obtain ⟨x, -, hxa⟩ := List.mem_filterMap.mp ha
    obtain ⟨v, hvp, hbv⟩ := List.mem_flatMap.mp hb
    have h1 := lt_freshRibbon (positionLabel_mem_strands hxa)
    rw [hab, hFr v hvp b hbv] at h1
    exact lt_irrefl _ h1
  obtain ⟨l, hl, hls⟩ := hsub'
  exact hl.nodup_iff.mp ((List.nodup_append.mpr ⟨hplaces, hF, hdisj⟩).sublist hls)

end SymPlGH.Record.Direct

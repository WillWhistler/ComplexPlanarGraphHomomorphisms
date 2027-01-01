module

public import SymPlGH.Paper.Section14RecordMoveWLPEmissionLegs
public import SymPlGH.Paper.Section14RecordMoveWLPInvFormsBelow

/-!
# The nodes below the emitted vector (proof of Lemma 14.23)

Below the node and below the map of the form of the emitted vector, no node repeats; below the node lie only new
nodes and the nodes below the node or the map of the stored form of the bigon, below the map only new nodes and the
nodes below the map of that form (`leafEmission_below`, `LeafBelowLaw`). The emitted vector applies its map to a base
vector, so the nodes below it are those below its map and a few new ones (`below_emitStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem below_perm_node {R : Record} (hB : R.ExprsBackward) {x s : Record} {es : List ENode}
    (he : x.exprs = s.exprs ++ es) (hR : WlpExt x R) (j : ℕ) (hj : j < es.length) {l : List ℕ}
    (hl : (es[j]).refs.Perm l) :
    (R.below (R.exprs.length + 1) (s.exprs.length + j)).Perm
      ((s.exprs.length + j) :: l.flatMap (R.below (R.exprs.length + 1))) := by
  obtain ⟨h, e⟩ := getElem_of_ext he hR j hj
  rw [below_node hB h, e]
  exact List.Perm.cons _ (hl.flatMap_right _)

/-- **Below the nine nodes of an emitted vector with a base vector.** -/
theorem below_emit9 {R : Record} (hB : R.ExprsBackward) {x s : Record} {es : List ENode} (he : x.exprs = s.exprs ++ es)
    (hR : WlpExt x R) (hl : es.length = 9) {j : ℕ} (hj : j < s.exprs.length)
    (r0 : (es[0]'(by omega)).refs = []) (r1 : (es[1]'(by omega)).refs = [])
    (r2 : ((es[2]'(by omega)).refs).Perm [s.exprs.length, s.exprs.length + 1]) (r3 : (es[3]'(by omega)).refs = [])
    (r4 : ((es[4]'(by omega)).refs).Perm [j, s.exprs.length + 3])
    (r5 : (es[5]'(by omega)).refs = [s.exprs.length + 2, s.exprs.length + 4])
    (r6 : (es[6]'(by omega)).refs = [s.exprs.length + 5]) (r7 : (es[7]'(by omega)).refs = [])
    (r8 : (es[8]'(by omega)).refs = [s.exprs.length + 7, s.exprs.length + 6]) :
    (R.below (R.exprs.length + 1) (s.exprs.length + 8)).Perm
        ([s.exprs.length + 8, s.exprs.length + 7, s.exprs.length + 6, s.exprs.length + 5, s.exprs.length + 2,
          s.exprs.length, s.exprs.length + 1, s.exprs.length + 4, s.exprs.length + 3] ++
          R.below (R.exprs.length + 1) j) ∧
      (R.below (R.exprs.length + 1) (s.exprs.length + 6)).Perm
        ([s.exprs.length + 6, s.exprs.length + 5, s.exprs.length + 2, s.exprs.length, s.exprs.length + 1,
          s.exprs.length + 4, s.exprs.length + 3] ++ R.below (R.exprs.length + 1) j) := by
  set n := s.exprs.length
  set B := R.below (R.exprs.length + 1)
  have p0 := below_perm_node hB he hR 0 (by omega) (l := []) (by rw [r0])
  have p1 := below_perm_node hB he hR 1 (by omega) (l := []) (by rw [r1])
  have p2 := below_perm_node hB he hR 2 (by omega) r2
  have p3 := below_perm_node hB he hR 3 (by omega) (l := []) (by rw [r3])
  have p4 := below_perm_node hB he hR 4 (by omega) r4
  have p5 := below_perm_node hB he hR 5 (by omega) (l := [n + 2, n + 4]) (by rw [r5])
  have p6 := below_perm_node hB he hR 6 (by omega) (l := [n + 5]) (by rw [r6])
  have p7 := below_perm_node hB he hR 7 (by omega) (l := []) (by rw [r7])
  have p8 := below_perm_node hB he hR 8 (by omega) (l := [n + 7, n + 6]) (by rw [r8])
  simp only [Nat.add_zero, List.flatMap_nil, List.flatMap_cons, List.append_nil] at p0 p1 p2 p3 p4 p5 p6 p7 p8
  have q2 : (B (n + 2)).Perm [n + 2, n, n + 1] := p2.trans (List.Perm.cons _ (List.Perm.append p0 p1))
  have q4 : (B (n + 4)).Perm ((n + 4) :: (B j ++ [n + 3])) := p4.trans (List.Perm.cons _ (List.Perm.append_left _ p3))
  have q6 : (B (n + 6)).Perm ([n + 6, n + 5, n + 2, n, n + 1, n + 4, n + 3] ++ B j) := by
    refine p6.trans (List.Perm.cons _ (p5.trans (List.Perm.cons _ ?_)))
    refine (List.Perm.append q2 q4).trans ?_
    simp only [List.cons_append, List.nil_append, List.singleton_append]
    refine List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_)))
    exact List.perm_append_comm
  refine ⟨?_, q6⟩
  refine p8.trans (List.Perm.cons _ ((List.Perm.append p7 q6).trans ?_))
  simp only [List.cons_append, List.nil_append]
  exact List.Perm.refl _

/-- **Below the seven nodes of an emitted vector without a base vector.** -/
theorem below_emit7 {R : Record} (hB : R.ExprsBackward) {x s : Record} {es : List ENode} (he : x.exprs = s.exprs ++ es)
    (hR : WlpExt x R) (hl : es.length = 7) {j : ℕ} (hj : j < s.exprs.length)
    (r0 : (es[0]'(by omega)).refs = []) (r1 : (es[1]'(by omega)).refs = [])
    (r2 : ((es[2]'(by omega)).refs).Perm [j, s.exprs.length + 1])
    (r3 : (es[3]'(by omega)).refs = [s.exprs.length, s.exprs.length + 2])
    (r4 : (es[4]'(by omega)).refs = [s.exprs.length + 3]) (r5 : (es[5]'(by omega)).refs = [])
    (r6 : (es[6]'(by omega)).refs = [s.exprs.length + 5, s.exprs.length + 4]) :
    (R.below (R.exprs.length + 1) (s.exprs.length + 6)).Perm
        ([s.exprs.length + 6, s.exprs.length + 5, s.exprs.length + 4, s.exprs.length + 3, s.exprs.length,
          s.exprs.length + 2, s.exprs.length + 1] ++ R.below (R.exprs.length + 1) j) ∧
      (R.below (R.exprs.length + 1) (s.exprs.length + 4)).Perm
        ([s.exprs.length + 4, s.exprs.length + 3, s.exprs.length, s.exprs.length + 2, s.exprs.length + 1] ++
          R.below (R.exprs.length + 1) j) := by
  set n := s.exprs.length
  set B := R.below (R.exprs.length + 1)
  have p0 := below_perm_node hB he hR 0 (by omega) (l := []) (by rw [r0])
  have p1 := below_perm_node hB he hR 1 (by omega) (l := []) (by rw [r1])
  have p2 := below_perm_node hB he hR 2 (by omega) r2
  have p3 := below_perm_node hB he hR 3 (by omega) (l := [n, n + 2]) (by rw [r3])
  have p4 := below_perm_node hB he hR 4 (by omega) (l := [n + 3]) (by rw [r4])
  have p5 := below_perm_node hB he hR 5 (by omega) (l := []) (by rw [r5])
  have p6 := below_perm_node hB he hR 6 (by omega) (l := [n + 5, n + 4]) (by rw [r6])
  simp only [Nat.add_zero, List.flatMap_nil, List.flatMap_cons, List.append_nil] at p0 p1 p2 p3 p4 p5 p6
  have q2 : (B (n + 2)).Perm ((n + 2) :: (B j ++ [n + 1])) := p2.trans (List.Perm.cons _ (List.Perm.append_left _ p1))
  have q4 : (B (n + 4)).Perm ([n + 4, n + 3, n, n + 2, n + 1] ++ B j) := by
    refine p4.trans (List.Perm.cons _ (p3.trans (List.Perm.cons _ ?_)))
    refine (List.Perm.append p0 q2).trans ?_
    simp only [List.cons_append, List.nil_append, List.singleton_append]
    refine List.Perm.cons _ (List.Perm.cons _ ?_)
    exact List.perm_append_comm
  refine ⟨?_, q4⟩
  refine p6.trans (List.Perm.cons _ ((List.Perm.append p5 q4).trans ?_))
  simp only [List.cons_append, List.nil_append]
  exact List.Perm.refl _


/-- **Below the emitted vector of the emission step**: new nodes, then those below the map of the aligned form. -/
theorem below_emitStep (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (side : Bool) (s : Record)
    (f : BVForm) {m : ℕ} (hw : f.sideWire side = some m) {R : Record} (hR : WlpExt (emitStep ops cT side s f).1 R)
    (hB : R.ExprsBackward) (hm : f.map < s.exprs.length) :
    ∃ A M, NewNodes A s.exprs.length (emitStep ops cT side s f).1.exprs.length ∧
      NewNodes M s.exprs.length (emitStep ops cT side s f).1.exprs.length ∧
      (R.below (R.exprs.length + 1) (emitStep ops cT side s f).2.node).Perm
        (A ++ R.below (R.exprs.length + 1) f.map) ∧
      (R.below (R.exprs.length + 1) (emitStep ops cT side s f).2.map).Perm
        (M ++ R.below (R.exprs.length + 1) f.map) := by
  rw [emitStep_unfold ops cT side s f hw] at hR ⊢
  have he := Record.pushExprs_exprs (s.vacPushWords (emitWords K s.program.length m (f.sideWire !side)))
    (emitNodes ops side (cT m) s.exprs.length f.map s.program.length (s.program.length + 1) (s.program.length + 2)
      (f.sideWire !side))
  set n := s.exprs.length
  cases ho : f.sideWire (!side) with
  | some a =>
    try rw [ho] at he
    try rw [ho] at hR
    have hlen : n + 9 = ((s.vacPushWords (emitWords K s.program.length m (some a))).pushExprs (emitNodes ops side (cT m)
        n f.map s.program.length (s.program.length + 1) (s.program.length + 2) (some a))).exprs.length := by
      rw [he, List.length_append]; cases side <;> rfl
    cases side
    · obtain ⟨q7, q5⟩ := below_emit9 hB he hR rfl hm rfl rfl (List.Perm.refl _) rfl (List.Perm.refl _) rfl rfl rfl rfl
      exact ⟨_, _, ⟨by simp, fun a ha => by rw [← hlen]; simp [Record.vacPushWords] at ha; omega⟩,
        ⟨by simp, fun a ha => by rw [← hlen]; simp [Record.vacPushWords] at ha; omega⟩, q7, q5⟩
    · obtain ⟨q7, q5⟩ := below_emit9 hB he hR rfl hm rfl rfl (List.Perm.swap _ _ _) rfl (List.Perm.swap _ _ _) rfl rfl rfl rfl
      exact ⟨_, _, ⟨by simp, fun a ha => by rw [← hlen]; simp [Record.vacPushWords] at ha; omega⟩,
        ⟨by simp, fun a ha => by rw [← hlen]; simp [Record.vacPushWords] at ha; omega⟩, q7, q5⟩
  | none =>
    try rw [ho] at he
    try rw [ho] at hR
    have hlen : n + 7 = ((s.vacPushWords (emitWords K s.program.length m none)).pushExprs (emitNodes ops side (cT m)
        n f.map s.program.length (s.program.length + 1) (s.program.length + 2) none)).exprs.length := by
      rw [he, List.length_append]; cases side <;> rfl
    cases side
    · obtain ⟨q6, q4⟩ := below_emit7 hB he hR rfl hm rfl rfl (List.Perm.refl _) rfl rfl rfl rfl
      exact ⟨_, _, ⟨by simp, fun a ha => by rw [← hlen]; simp [Record.vacPushWords] at ha; omega⟩,
        ⟨by simp, fun a ha => by rw [← hlen]; simp [Record.vacPushWords] at ha; omega⟩, q6, q4⟩
    · obtain ⟨q6, q4⟩ := below_emit7 hB he hR rfl hm rfl rfl (List.Perm.swap _ _ _) rfl rfl rfl rfl
      exact ⟨_, _, ⟨by simp, fun a ha => by rw [← hlen]; simp [Record.vacPushWords] at ha; omega⟩,
        ⟨by simp, fun a ha => by rw [← hlen]; simp [Record.vacPushWords] at ha; omega⟩, q6, q4⟩

/-- The nodes below an old node stay distinct and old, after new nodes in front. -/
theorem nodup_perm_new {X N B : List ℕ} {lo hi : ℕ} (h : X.Perm (N ++ B)) (hN : NewNodes N lo hi) (hB : B.Nodup)
    (hlt : ∀ x ∈ B, x < lo) : X.Nodup ∧ ∀ x ∈ X, lo ≤ x ∨ x ∈ B := by
  refine ⟨h.nodup_iff.mpr (List.nodup_append.mpr ⟨hN.1, hB, fun a ha b hb e => ?_⟩), fun x hx => ?_⟩
  · have := (hN.2 a ha).1; have := hlt b hb; omega
  · rcases List.mem_append.mp (h.mem_iff.mp hx) with hx | hx
    · exact .inl (hN.2 x hx).1
    · exact .inr hx

/-- The record with the emission refers backwards. -/
theorem wlpS₀_exprsBackward {lk : LeafEmission} {r : Record} {d : ℕ} (hB : r.ExprsBackward) (hl : LeafRefsLaw lk r d) :
    (r.wlpS₀ lk d).ExprsBackward := by
  intro i hi c hc
  have he : (r.wlpS₀ lk d).exprs = r.exprs ++ lk.exprs r d := rfl
  by_cases h : i < r.exprs.length
  · have e : (r.wlpS₀ lk d).exprs[i] = r.exprs[i] := by simp only [he, List.getElem_append_left h]
    rw [e] at hc; exact hB i h c hc
  · have hj : i - r.exprs.length < (lk.exprs r d).length := by
      rw [he, List.length_append] at hi; omega
    have e : (r.wlpS₀ lk d).exprs[i] = (lk.exprs r d)[i - r.exprs.length] := by
      simp only [he, List.getElem_append_right (by omega : r.exprs.length ≤ i)]
    rw [e] at hc
    have := hl.back _ hj c hc
    omega

/-- **The nodes below the form of the emitted vector** (`LeafBelowLaw`). -/
theorem leafEmission_below (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) {r : Record}
    {d : ℕ} (hB : r.ExprsBackward) (hn : (r.bigonForm d).node < r.exprs.length)
    (hm : (r.bigonForm d).map < r.exprs.length) (hne : (r.bigonForm d).node ≠ (r.bigonForm d).map)
    (hnd₁ : (r.below (r.exprs.length + 1) (r.bigonForm d).node).Nodup)
    (hnd₂ : (r.below (r.exprs.length + 1) (r.bigonForm d).map).Nodup) :
    LeafBelowLaw (leafEmission ops cT dT) r d := by
  have hl := leafEmission_refs ops cT dT r d hn hm hne
  set R := r.wlpS₀ (leafEmission ops cT dT) d with hRdef
  have hBR : R.ExprsBackward := wlpS₀_exprsBackward hB hl
  obtain ⟨⟨more, hmore, -⟩, ⟨es, hes, -, -⟩⟩ := leafRun_grow ops cT r d
  obtain ⟨hp, he⟩ := leafEmission_with ops cT dT r d ⟨⟨more, hmore⟩, ⟨es, hes⟩⟩
  set s₁ := (r.leafAligned ops d).1 with hs₁
  set f₁ := (r.leafAligned ops d).2 with hf₁
  set x₂ := emitStep ops cT (r.hubSide d) s₁ f₁ with hx₂
  set l₃ := r.emitMoved d (r.hubSide d) (f₁.sideWire (r.hubSide d)) (s₁.program.length + 1)
  have hrun : r.leafRun ops cT d = wlpRotStep ops x₂.1 x₂.2 l₃ := rfl
  have hxR : WlpExt (r.leafRun ops cT d).1 R := ⟨⟨[], by rw [List.append_nil]; exact hp⟩,
    ⟨[], by rw [List.append_nil]; exact he⟩⟩
  have hx₂R : WlpExt x₂.1 R := (wlpRotStep_ext ops x₂.1 x₂.2 l₃).trans hxR
  have hs₁x₂ : WlpExt s₁ x₂.1 := by
    obtain ⟨⟨mm, pp, -⟩, ⟨ee, qq, -, -⟩⟩ := emitStep_grow ops cT (r.hubSide d) s₁ f₁
    exact ⟨⟨mm, pp⟩, ⟨ee, qq⟩⟩
  have hs₁R : WlpExt s₁ R := hs₁x₂.trans hx₂R
  have hrR : WlpExt r R := (wlpRotStep_ext ops r (r.bigonForm d) _).trans hs₁R
  -- the three runs
  obtain ⟨A₁, M₁, nA₁, nM₁, eA₁, eM₁⟩ := below_rotStep ops (r.bigonForm d) ((r.bigonPre d).map r.wlpItemPair) hs₁R hBR
  obtain ⟨A₃, M₃, nA₃, nM₃, eA₃, eM₃⟩ := below_rotStep ops x₂.2 l₃ (by rw [← hrun]; exact hxR) hBR
  rw [← hrun] at eA₃ eM₃ nA₃ nM₃
  have hRn : R.below (R.exprs.length + 1) (r.bigonForm d).node = r.below (r.exprs.length + 1) (r.bigonForm d).node :=
    below_ext hrR hB hn
  have hRm : R.below (R.exprs.length + 1) (r.bigonForm d).map = r.below (r.exprs.length + 1) (r.bigonForm d).map :=
    below_ext hrR hB hm
  have hlt₁ := below_lt_wlp hB (r.exprs.length + 1) _ hn
  have hlt₂ := below_lt_wlp hB (r.exprs.length + 1) _ hm
  have l₁ : r.exprs.length ≤ s₁.exprs.length := by
    obtain ⟨-, e₁, he₁⟩ := wlpRotStep_ext ops r (r.bigonForm d) ((r.bigonPre d).map r.wlpItemPair)
    rw [show s₁.exprs = _ from he₁]; simp
  have l₂ : s₁.exprs.length ≤ x₂.1.exprs.length := by obtain ⟨-, e, he'⟩ := hs₁x₂; rw [he']; simp
  have eA₁' : R.below (R.exprs.length + 1) f₁.node = A₁ ++ R.below (R.exprs.length + 1) (r.bigonForm d).node := eA₁
  have eM₁' : R.below (R.exprs.length + 1) f₁.map = M₁ ++ R.below (R.exprs.length + 1) (r.bigonForm d).map := eM₁
  have nA₁' : NewNodes A₁ r.exprs.length s₁.exprs.length := nA₁
  have nM₁' : NewNodes M₁ r.exprs.length s₁.exprs.length := nM₁
  have l₃ : x₂.1.exprs.length ≤ (r.leafRun ops cT d).1.exprs.length := by
    obtain ⟨-, e₃, he₃⟩ := wlpRotStep_ext ops x₂.1 x₂.2 l₃
    rw [hrun, he₃]; simp
  have hFE : r.wlpFE (leafEmission ops cT dT) d = (r.leafRun ops cT d).2 := rfl
  have hFB : r.wlpFB d = r.bigonForm d := rfl
  have hS0 : (r.wlpS₀ (leafEmission ops cT dT) d) = R := rfl
  clear hFE hFB hS0
  cases hw : f₁.sideWire (r.hubSide d) with
  | none =>
    have hx : x₂ = (s₁, f₁) := by show emitStep ops cT (r.hubSide d) s₁ f₁ = _; unfold emitStep; rw [hw]
    rw [hx] at eA₃ eM₃ nA₃ nM₃
    have pN : (R.below (R.exprs.length + 1) (r.leafRun ops cT d).2.node).Perm
        ((A₃ ++ A₁) ++ r.below (r.exprs.length + 1) (r.bigonForm d).node) := by
      rw [eA₃]; show (A₃ ++ R.below _ f₁.node).Perm _; rw [eA₁', hRn, List.append_assoc]
    have pM : (R.below (R.exprs.length + 1) (r.leafRun ops cT d).2.map).Perm
        ((M₃ ++ M₁) ++ r.below (r.exprs.length + 1) (r.bigonForm d).map) := by
      rw [eM₃]; show (M₃ ++ R.below _ f₁.map).Perm _; rw [eM₁', hRm, List.append_assoc]
    have l₃' : s₁.exprs.length ≤ (r.leafRun ops cT d).1.exprs.length := by rw [hx] at l₃; exact l₃
    have nA₃' : NewNodes A₃ s₁.exprs.length (r.leafRun ops cT d).1.exprs.length := nA₃
    have nM₃' : NewNodes M₃ s₁.exprs.length (r.leafRun ops cT d).1.exprs.length := nM₃
    have nN := nA₃'.append nA₁' l₁ l₃'
    have nM := nM₃'.append nM₁' l₁ l₃'
    obtain ⟨d₁, s₁'⟩ := nodup_perm_new pN nN hnd₁ hlt₁
    obtain ⟨d₂, s₂'⟩ := nodup_perm_new pM nM hnd₂ hlt₂
    exact ⟨d₁, fun x hx => (s₁' x hx).imp_right .inl, d₂, s₂'⟩
  | some m =>
    obtain ⟨A₂, M₂, nA₂, nM₂, eA₂, eM₂⟩ := below_emitStep ops cT (r.hubSide d) s₁ f₁ hw hx₂R hBR
      (by
        obtain ⟨e₁, q₁, h₁⟩ := wlpRotStep_stepRefs ops r (r.bigonForm d) ((r.bigonPre d).map r.wlpItemPair) hn hm hne
        have := (h₁.out_lt hn hm).2
        have hq : s₁.exprs.length = r.exprs.length + e₁.length := by
          rw [show s₁.exprs = _ from q₁, List.length_append]
        rw [hq]; exact this)
    have pN : (R.below (R.exprs.length + 1) (r.leafRun ops cT d).2.node).Perm
        ((A₃ ++ A₂ ++ M₁) ++ r.below (r.exprs.length + 1) (r.bigonForm d).map) := by
      rw [eA₃]
      refine (List.Perm.append_left _ eA₂).trans ?_
      rw [eM₁', hRm]
      simp
    have pM : (R.below (R.exprs.length + 1) (r.leafRun ops cT d).2.map).Perm
        ((M₃ ++ M₂ ++ M₁) ++ r.below (r.exprs.length + 1) (r.bigonForm d).map) := by
      rw [eM₃]
      refine (List.Perm.append_left _ eM₂).trans ?_
      rw [eM₁', hRm]
      simp
    have nN := (nA₃.append nA₂ l₂ l₃).append nM₁' l₁ (l₂.trans l₃)
    have nM := (nM₃.append nM₂ l₂ l₃).append nM₁' l₁ (l₂.trans l₃)
    obtain ⟨d₁, s₁'⟩ := nodup_perm_new pN nN hnd₂ hlt₂
    obtain ⟨d₂, s₂'⟩ := nodup_perm_new pM nM hnd₂ hlt₂
    exact ⟨d₁, fun x hx => (s₁' x hx).imp_right .inr, d₂, s₂'⟩

end SymPlGH.Paper.Section14Record

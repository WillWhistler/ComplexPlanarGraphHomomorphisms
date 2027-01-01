module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueIso

/-!
# The naming of the walk graph of a correct plane tree code

See Section 17. For a correct plane tree code of a one-sorted graph the
replay names the vertices of the walk bijectively by the vertices of the graph, every outgoing
position names an edge (the tree edge of a down step or of the up step out of a child, the
off-tree edge of a leg) bijectively, and the ends match (`walkIso_of_correct`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Geometry PlanarCounting.Statement

/-! ## Lists -/

/-- Two-element lists that are permutations of each other agree up to swapping. -/
theorem perm_pair {α : Type} [DecidableEq α] {x y a b : α} (h : [x, y].Perm [a, b]) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have hx : x ∈ [a, b] := h.subset List.mem_cons_self
  by_cases hxa : x = a
  · subst hxa
    have : [y].Perm [b] := (List.perm_cons x).mp h
    exact Or.inl ⟨rfl, List.singleton_perm_singleton.mp this⟩
  · have hxb : x = b := by simpa [hxa] using hx
    subst hxb
    have h' : [x, y].Perm [x, a] := h.trans (List.Perm.swap x a [])
    have : [y].Perm [a] := (List.perm_cons x).mp h'
    exact Or.inr ⟨rfl, List.singleton_perm_singleton.mp this⟩

/-- The far end of an edge from a vertex is the other endpoint of that edge. -/
theorem farOne_some {edges : List (ℕ × ℕ)} {e : ℕ} {v w : VertexCode} (h : farOne edges e v = some w) :
    ∃ a b, edges[e]? = some (a, b) ∧
      ((v = (false, a) ∧ w = (false, b)) ∨ (v = (false, b) ∧ w = (false, a))) := by
  unfold farOne at h
  split at h
  · rename_i a b hab
    refine ⟨a, b, hab, ?_⟩
    split_ifs at h with h1 h2
    · exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
    · exact Or.inr ⟨h2, (Option.some.inj h).symm⟩
  · simp at h

/-- Both legs of an edge are labelled by that edge. -/
theorem legsOne_fst {edges : List (ℕ × ℕ)} {e : ℕ} (he : e < edges.length) :
    (legsOne edges e).map Prod.fst = [e, e] := by
  simp [legsOne, List.getElem?_eq_getElem he]

/-- Filtering the legs of a list of edges by edge. -/
theorem filter_flatMap_legsOne (edges : List (ℕ × ℕ)) (e : ℕ) : ∀ L : List ℕ,
    (L.flatMap (legsOne edges)).filter (fun x => x.1 = e) =
      (L.filter fun x => x = e).flatMap (legsOne edges)
  | [] => rfl
  | x :: L => by
    rw [List.flatMap_cons, List.filter_append, filter_flatMap_legsOne edges e L]
    by_cases hx : x = e
    · subst hx
      have : (legsOne edges x).filter (fun y => y.1 = x) = legsOne edges x := by
        unfold legsOne; split <;> simp
      simp [this]
    · have : (legsOne edges x).filter (fun y => y.1 = e) = [] := by
        unfold legsOne; split <;> simp [hx]
      simp [this, hx]

/-! ## The naming -/

section Naming

variable {g : GraphCode} (h : g.Valid) {code : PlaneTreeCode}
  (hc : PlaneTreeCorrectOn (farOne g.edges) ((List.range g.vertices).map fun i => (false, i))
    g.edges.length (legsOne g.edges) code)

/-- Each edge contributes two legs labelled by that edge. -/
theorem legsOne_fst_all : ∀ e < g.edges.length, (legsOne g.edges e).map Prod.fst = [e, e] :=
  fun _ he => legsOne_fst he

include hc

/-- **The naming of the walk graph of a correct plane tree code by its graph.** -/
theorem walkIso_of_correct :
    Nonempty (WalkIso (validWalk_of_correct hc) (legsPaired_of_correct hc legsOne_fst_all) g h) := by
  set steps := code.2.1 with hsteps
  have hv : ValidWalk steps := validWalk_of_correct hc
  have hl : LegsPaired steps := legsPaired_of_correct hc legsOne_fst_all
  obtain ⟨st, hst, hlen, -, hdowns, hlegsL, hfar⟩ :=
    walk_names (farOne g.edges) code.1 hv hc.replays steps.length le_rfl
  rw [List.take_length] at hst
  have hV : st.entered.length = vertexCountN steps := by
    rw [hlen, next_eq_childAt hv _ le_rfl, vertexCountN_eq]
  have hent := hc.entered st hst
  have hnd := hc.downs_nodup st hst
  have hlegP := hc.legs st hst
  have hverts_nd : ((List.range g.vertices).map fun i => (false, i)).Nodup :=
    List.nodup_range.map fun a b h => by simpa using h
  have hent_nd : st.entered.Nodup := hent.nodup_iff.mpr hverts_nd
  -- the names of the vertices
  set ψ : ℕ → VertexCode := fun v => st.entered.getD v code.1 with hψ
  have hψmem : ∀ v < vertexCountN steps, ψ v ∈ st.entered := fun v hv' => by
    simp only [hψ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hV ▸ hv')]
    exact List.getElem_mem _
  have hψform : ∀ v < vertexCountN steps, ψ v = (false, (ψ v).2) ∧ (ψ v).2 < g.vertices := by
    intro v hv'
    have := hent.subset (hψmem v hv')
    simp only [List.mem_map, List.mem_range] at this
    obtain ⟨i, hi, he⟩ := this
    rw [← he]; exact ⟨rfl, hi⟩
  have hψinj : ∀ v w, v < vertexCountN steps → w < vertexCountN steps → ψ v = ψ w → v = w := by
    intro v w hv' hw' hvw
    simp only [hψ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hV ▸ hv'),
      List.getElem?_eq_getElem (hV ▸ hw'), Option.getD_some] at hvw
    exact (List.Nodup.getElem_inj_iff hent_nd).mp hvw
  have hcardV : vertexCountN steps = g.vertices := by
    rw [← hV, hent.length_eq]; simp
  let vf : Fin (vertexCountN steps) → Fin g.vertices := fun v => ⟨(ψ v).2, (hψform v v.isLt).2⟩
  have hvf_inj : Function.Injective vf := by
    intro v w hvw
    have h2 : (ψ v).2 = (ψ w).2 := congrArg Fin.val hvw
    have : ψ v = ψ w := by
      rw [(hψform v v.isLt).1, (hψform w w.isLt).1, h2]
    exact Fin.ext (hψinj v w v.isLt w.isLt this)
  have hvf_bij : Function.Bijective vf :=
    (Fintype.bijective_iff_injective_and_card vf).mpr ⟨hvf_inj, by simp [hcardV]⟩
  -- the positions
  have hτ := fun {k : ℕ} (hk : k < steps.length) => tauN_spec hv hl hk
  have hdmem : ∀ d < steps.length, tagAt steps d = 0 → edgeAt steps d ∈ st.downs := by
    intro d hd h0
    rw [hdowns]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hd, by simp [h0]⟩)
  have hdpair : ∀ d < steps.length, tagAt steps d = 0 → ∃ a b, g.edges[edgeAt steps d]? = some (a, b) ∧
      ((ψ (vertexAt steps d) = (false, a) ∧ ψ (childAt steps d) = (false, b)) ∨
        (ψ (vertexAt steps d) = (false, b) ∧ ψ (childAt steps d) = (false, a))) :=
    fun d hd h0 => farOne_some (hfar d hd h0)
  have hlt_of : ∀ {e a b : ℕ}, g.edges[e]? = some (a, b) → e < g.edges.length := by
    intro e a b he
    by_contra hne
    rw [List.getElem?_eq_none (by omega)] at he
    simp at he
  have hlegsOne_fst : ∀ {e : ℕ} {x : ℕ × VertexCode}, x ∈ legsOne g.edges e → x.1 = e := by
    intro e x hx
    unfold legsOne at hx
    split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    · simp at hx
  have hlegmem : ∀ k < steps.length, tagAt steps k = 2 →
      (edgeAt steps k, ψ (vertexAt steps k)) ∈ st.legs := by
    intro k hk h2
    rw [hlegsL]
    exact List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr hk, by simp [h2]⟩, rfl⟩
  set Loff := (List.range g.edges.length).filter fun e => e ∉ st.downs with hLoff
  have hlegoff : ∀ k < steps.length, tagAt steps k = 2 →
      edgeAt steps k ∈ Loff := by
    intro k hk h2
    obtain ⟨e', he', hx⟩ := List.mem_flatMap.mp (hlegP.subset (hlegmem k hk h2))
    rw [← hlegsOne_fst hx] at he'
    exact he'
  have hdinj : ∀ d₁ d₂, d₁ < steps.length → d₂ < steps.length → tagAt steps d₁ = 0 →
      tagAt steps d₂ = 0 → edgeAt steps d₁ = edgeAt steps d₂ → d₁ = d₂ := by
    intro d₁ d₂ h1 h2 t1 t2 he
    rw [hdowns] at hnd
    exact List.inj_on_of_nodup_map hnd (List.mem_filter.mpr ⟨List.mem_range.mpr h1, by simp [t1]⟩)
      (List.mem_filter.mpr ⟨List.mem_range.mpr h2, by simp [t2]⟩) he
  have hτleg : ∀ k < steps.length, tagAt steps k = 2 →
      edgeAt steps (tauN steps k) = edgeAt steps k ∧ tagAt steps (tauN steps k) = 2 ∧
        ∀ j < steps.length, tagAt steps j = 2 → edgeAt steps j = edgeAt steps k →
          j = k ∨ j = tauN steps k := by
    intro k hk h2
    obtain ⟨k', hk', hne, ht2, he', huniq⟩ := hl k hk h2
    rw [tauN_leg hl hk h2 hk' ht2 hne.symm he']
    exact ⟨he', ht2, huniq⟩
  have hlpair : ∀ k < steps.length, tagAt steps k = 2 → ∃ a b,
      g.edges[edgeAt steps k]? = some (a, b) ∧
      ((ψ (vertexAt steps k) = (false, a) ∧ ψ (vertexAt steps (tauN steps k)) = (false, b)) ∨
        (ψ (vertexAt steps k) = (false, b) ∧ ψ (vertexAt steps (tauN steps k)) = (false, a))) := by
    intro k hk h2
    set e := edgeAt steps k with he
    obtain ⟨hτe, hτ2, huniq⟩ := hτleg k hk h2
    have hk' := (hτ hk).1
    have hne : tauN steps k ≠ k := (hτ hk).2.1
    have heL := hlegoff k hk h2
    have heE : e < g.edges.length := List.mem_range.mp (List.mem_filter.mp heL).1
    obtain ⟨⟨a, b⟩, hab⟩ : ∃ x, g.edges[e]? = some x := ⟨_, List.getElem?_eq_getElem heE⟩
    refine ⟨a, b, hab, ?_⟩
    -- the legs of `e`, on both sides
    have hpos : (((List.range steps.length).filter fun j => tagAt steps j = 2).filter
        fun j => edgeAt steps j = e).Perm [k, tauN steps k] := by
      refine (List.perm_ext_iff_of_nodup ((List.nodup_range.filter _).filter _) ?_).mpr ?_
      · simp [Ne.symm hne]
      · intro j
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_cons,
          List.not_mem_nil, or_false]
        constructor
        · rintro ⟨⟨hj, hj2⟩, hje⟩; exact huniq j hj hj2 hje
        · rintro (rfl | rfl)
          · exact ⟨⟨hk, h2⟩, rfl⟩
          · exact ⟨⟨hk', hτ2⟩, hτe⟩
    have hleft : (st.legs.filter fun x => x.1 = e).Perm
        [(e, ψ (vertexAt steps k)), (e, ψ (vertexAt steps (tauN steps k)))] := by
      rw [hlegsL, List.filter_map]
      have := hpos.map (fun j => (edgeAt steps j, ψ (vertexAt steps j)))
      simp only [List.map_cons, List.map_nil, hτe] at this
      convert this using 2
      rfl
    have hright : ((Loff.flatMap (legsOne g.edges)).filter fun x => x.1 = e) =
        [(e, (false, a)), (e, (false, b))] := by
      rw [filter_flatMap_legsOne, List.filter_eq, List.count_eq_one_of_mem
        (List.nodup_range.filter _) heL]
      simp [legsOne, hab]
    have hp := (hleft.symm.trans ((hlegP.filter _).trans (List.Perm.of_eq hright)))
    rcases perm_pair hp with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
    · exact Or.inl ⟨(Prod.mk.inj h1).2, (Prod.mk.inj h2').2⟩
    · exact Or.inr ⟨(Prod.mk.inj h1).2, (Prod.mk.inj h2').2⟩
  -- the edge of an outgoing position
  have htag := fun {j : ℕ} (hj : j < steps.length) => tag_tauN hv hj
  set base : ℕ → ℕ := fun j => if tagAt steps j = 1 then tauN steps j else j with hbase
  have hbaseE : ∀ j < steps.length, edgeAt steps (base j) < g.edges.length := by
    intro j hj
    rcases tag_cases hv hj with h0 | h1 | h2
    · obtain ⟨a, b, hab, -⟩ := hdpair j hj h0
      simp only [hbase, show tagAt steps j ≠ 1 by omega, ↓reduceIte]
      exact hlt_of hab
    · obtain ⟨a, b, hab, -⟩ := hdpair _ (hτ hj).1 ((htag hj).2 h1)
      simp only [hbase, h1, ↓reduceIte]
      exact hlt_of hab
    · simp only [hbase, show tagAt steps j ≠ 1 by omega, ↓reduceIte]
      exact List.mem_range.mp (List.mem_filter.mp (hlegoff j hj h2)).1
  let ef : OutPos steps → Fin g.edges.length := fun j => ⟨edgeAt steps (base j), hbaseE j j.1.isLt⟩
  have hG : ∀ (e : Fin g.edges.length) (a b : ℕ), g.edges[e.val]? = some (a, b) →
      ((g.toGraph h).src e).val = a ∧ ((g.toGraph h).dst e).val = b := by
    intro e a b hab
    have : g.edges[e.val] = (a, b) := by
      rw [List.getElem?_eq_getElem e.isLt] at hab; exact Option.some.inj hab
    simp [GraphCode.toGraph, List.get_eq_getElem, this]
  have hvfv : ∀ (v : Fin (vertexCountN steps)) (a : ℕ), ψ v = (false, a) → (vf v).val = a := by
    intro v a hva
    show (ψ v).2 = a
    rw [hva]
  have hends : ∀ j : OutPos steps,
      (vf ((walkGraph hv hl).src j) = (g.toGraph h).src (ef j) ∧
        vf ((walkGraph hv hl).dst j) = (g.toGraph h).dst (ef j)) ∨
      (vf ((walkGraph hv hl).src j) = (g.toGraph h).dst (ef j) ∧
        vf ((walkGraph hv hl).dst j) = (g.toGraph h).src (ef j)) := by
    intro j
    have hj := j.1.isLt
    simp only [walkGraph]
    rcases tag_cases hv hj with h0 | h1 | h2
    · obtain ⟨a, b, hab, hcase⟩ := hdpair j hj h0
      obtain ⟨p, hup, -, -, -, hvert⟩ := upOf_childAt hv hj h0
      have hτj : tauN steps j = upOf steps (childAt steps j) := by simp [tauN, h0]
      have hbj : base j = j := by simp [hbase, show tagAt steps j ≠ 1 by omega]
      obtain ⟨g1, g2⟩ := hG (ef j) a b (by simp only [ef, hbj]; exact hab)
      rcases hcase with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · right
        refine ⟨Fin.ext ?_, Fin.ext ?_⟩
        · rw [g2]; apply hvfv; simp only [hτj, hup, hvert]; exact c2
        · rw [g1]; exact hvfv _ a c1
      · left
        refine ⟨Fin.ext ?_, Fin.ext ?_⟩
        · rw [g1]; apply hvfv; simp only [hτj, hup, hvert]; exact c2
        · rw [g2]; exact hvfv _ b c1
    · have hd0 := (htag hj).2 h1
      obtain ⟨a, b, hab, hcase⟩ := hdpair _ (hτ hj).1 hd0
      have hτj : tauN steps j = downInto steps (vertexAt steps j) := by simp [tauN, h1]
      have hchild : childAt steps (tauN steps j) = vertexAt steps j := by
        rw [hτj]; exact (upOf_eq_of_up hv hj h1).2.2.2
      have hbj : base j = tauN steps j := by simp [hbase, h1]
      obtain ⟨g1, g2⟩ := hG (ef j) a b (by simp only [ef, hbj]; exact hab)
      rw [hchild] at hcase
      rcases hcase with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · left
        exact ⟨Fin.ext (by rw [g1]; exact hvfv _ a c1), Fin.ext (by rw [g2]; exact hvfv _ b c2)⟩
      · right
        exact ⟨Fin.ext (by rw [g2]; exact hvfv _ b c1), Fin.ext (by rw [g1]; exact hvfv _ a c2)⟩
    · obtain ⟨a, b, hab, hcase⟩ := hlpair j hj h2
      have hbj : base j = j := by simp [hbase, show tagAt steps j ≠ 1 by omega]
      obtain ⟨g1, g2⟩ := hG (ef j) a b (by simp only [ef, hbj]; exact hab)
      rcases hcase with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · right
        exact ⟨Fin.ext (by rw [g2]; exact hvfv _ b c2), Fin.ext (by rw [g1]; exact hvfv _ a c1)⟩
      · left
        exact ⟨Fin.ext (by rw [g1]; exact hvfv _ a c2), Fin.ext (by rw [g2]; exact hvfv _ b c1)⟩
  -- the edge map is bijective
  have hout_τ : ∀ {j : ℕ} (hj : j < steps.length), outN steps (tauN steps j) = !outN steps j :=
    fun hj => outN_tauN hv hl hj
  have hdown_of : ∀ j < steps.length, tagAt steps j ≠ 2 →
      tagAt steps (base j) = 0 ∧ base j < steps.length ∧ (j = base j ∨ j = tauN steps (base j)) := by
    intro j hj h2
    rcases tag_cases hv hj with h0 | h1 | h2'
    · simp only [hbase, show tagAt steps j ≠ 1 by omega, ↓reduceIte]
      exact ⟨h0, hj, by simp⟩
    · simp only [hbase, h1, ↓reduceIte]
      exact ⟨(htag hj).2 h1, (hτ hj).1, Or.inr (hτ hj).2.2.symm⟩
    · exact absurd h2' h2
  have hef_inj : Function.Injective ef := by
    intro j₁ j₂ hj
    have he : edgeAt steps (base j₁) = edgeAt steps (base j₂) := congrArg Fin.val hj
    have hj1 := j₁.1.isLt
    have hj2 := j₂.1.isLt
    apply Subtype.ext; apply Fin.ext
    by_cases t1 : tagAt steps j₁ = 2 <;> by_cases t2 : tagAt steps j₂ = 2
    · have hb1 : base j₁ = j₁ := by simp [hbase, show tagAt steps j₁ ≠ 1 by omega]
      have hb2 : base j₂ = j₂ := by simp [hbase, show tagAt steps j₂ ≠ 1 by omega]
      rw [hb1, hb2] at he
      rcases (hτleg j₁ hj1 t1).2.2 j₂ hj2 t2 he.symm with e | e
      · exact e.symm
      · exfalso
        have := j₂.2
        rw [e, hout_τ hj1, j₁.2] at this
        exact Bool.false_ne_true this
    · exfalso
      obtain ⟨d0, dlt, -⟩ := hdown_of j₂ hj2 t2
      have hb1 : base j₁ = j₁ := by simp [hbase, show tagAt steps j₁ ≠ 1 by omega]
      rw [hb1] at he
      have h1 := (List.mem_filter.mp (hlegoff j₁ hj1 t1)).2
      rw [he] at h1
      simp [hdmem _ dlt d0] at h1
    · exfalso
      obtain ⟨d0, dlt, -⟩ := hdown_of j₁ hj1 t1
      have hb2 : base j₂ = j₂ := by simp [hbase, show tagAt steps j₂ ≠ 1 by omega]
      rw [hb2] at he
      have h1 := (List.mem_filter.mp (hlegoff j₂ hj2 t2)).2
      rw [← he] at h1
      simp [hdmem _ dlt d0] at h1
    · obtain ⟨d1, l1, c1⟩ := hdown_of j₁ hj1 t1
      obtain ⟨d2, l2, c2⟩ := hdown_of j₂ hj2 t2
      have hbb := hdinj _ _ l1 l2 d1 d2 he
      rw [← hbb] at c2
      have o1 := j₁.2
      have o2 := j₂.2
      rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2
      · rw [c1, c2]
      · exfalso; rw [c2, hout_τ l1, ← c1, o1] at o2; exact Bool.false_ne_true o2
      · exfalso; rw [c1, hout_τ l1, ← c2, o2] at o1; exact Bool.false_ne_true o1
      · rw [c1, c2]
  have hef_surj : Function.Surjective ef := by
    intro e
    by_cases hd : e.val ∈ st.downs
    · rw [hdowns] at hd
      obtain ⟨d, hdm, hde⟩ := List.mem_map.mp hd
      obtain ⟨hdlt, hd0⟩ := List.mem_filter.mp hdm
      have hdlt' := List.mem_range.mp hdlt
      have hd0' : tagAt steps d = 0 := by simpa using hd0
      by_cases ho : outN steps d = true
      · refine ⟨⟨⟨d, hdlt'⟩, ho⟩, Fin.ext ?_⟩
        simp only [ef, hbase, show tagAt steps d ≠ 1 by omega, ↓reduceIte]
        exact hde
      · refine ⟨⟨⟨tauN steps d, (hτ hdlt').1⟩, by rw [hout_τ hdlt']; simpa using ho⟩, Fin.ext ?_⟩
        simp only [ef, hbase, (htag hdlt').1 hd0', ↓reduceIte, (hτ hdlt').2.2]
        exact hde
    · have heL : e.val ∈ Loff := List.mem_filter.mpr ⟨List.mem_range.mpr e.isLt, by simpa using hd⟩
      obtain ⟨⟨a, b⟩, hab⟩ : ∃ x, g.edges[e.val]? = some x := ⟨_, List.getElem?_eq_getElem e.isLt⟩
      have hx : (e.val, ((false, a) : VertexCode)) ∈ st.legs := by
        refine hlegP.symm.subset (List.mem_flatMap.mpr ⟨e.val, heL, ?_⟩)
        have hL : legsOne g.edges e.val = [(e.val, (false, a)), (e.val, (false, b))] := by
          unfold legsOne; rw [hab]
        rw [hL]; simp
      rw [hlegsL] at hx
      obtain ⟨k, hkm, hke⟩ := List.mem_map.mp hx
      obtain ⟨hklt, hk2⟩ := List.mem_filter.mp hkm
      have hklt' := List.mem_range.mp hklt
      have hk2' : tagAt steps k = 2 := by simpa using hk2
      have hke' : edgeAt steps k = e.val := (Prod.mk.inj hke).1
      obtain ⟨hτe, hτ2, -⟩ := hτleg k hklt' hk2'
      by_cases ho : outN steps k = true
      · refine ⟨⟨⟨k, hklt'⟩, ho⟩, Fin.ext ?_⟩
        simp only [ef, hbase, show tagAt steps k ≠ 1 by omega, ↓reduceIte]
        exact hke'
      · refine ⟨⟨⟨tauN steps k, (hτ hklt').1⟩, by rw [hout_τ hklt']; simpa using ho⟩, Fin.ext ?_⟩
        simp only [ef, hbase, show tagAt steps (tauN steps k) ≠ 1 by omega, ↓reduceIte]
        rw [hτe]; exact hke'
  exact ⟨⟨Equiv.ofBijective vf hvf_bij, Equiv.ofBijective ef ⟨hef_inj, hef_surj⟩, hends⟩⟩

end Naming

end SymPlGH.Evaluation.Ordinary.TypedRecord

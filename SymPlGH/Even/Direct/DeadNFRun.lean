module

public import SymPlGH.Even.Direct.DeadNF

/-!
# The dead ends of the fused owner

Lemmas 14.20 and 14.23 (the fusion of a disk and the owner it writes), Lemma 14.34.

A node of the fusion feeds its dead ends (`ReplayTable.NFDead`) when it is anchored (`ReplayTable.NFAnch`) and its map
feeds its dead ends over every spelling. The nodes of the disk start so (`ReplayTable.FoldedExtraction.NFDead.init`):
a coupon node is an occurrence, a vacuum the identity of its current, an owner its map with its vacuum coupons replaced
by identities. The steps of the fusion keep it, so the owner the fusion writes, the map fed by the vacuum coupons of its
factors, feeds its dead ends (`ReplayTable.FoldedExtraction.fusedOwner_deadFed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A node of the fusion feeding its dead ends**: anchored, its map feeding its dead ends over every spelling. -/
def NFDead (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)
    (es : List ℕ) (x : List (ℕ × Bool) × NFPay K) : Prop :=
  T.NFAnch ws listOne tsrc rail es x ∧ Expr.DeadFedRecipe ws listOne tsrc rail T.transportLabel x.2.map

end ReplayTable

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {F : FuseAddrs}
  {ws : WordProgram} {pa : ℕ × Bool → ℕ} {cross : List ℕ} {word : ℕ → Word} {es : List ℕ} {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}

variable (hl : listOne T.transportLabel = true)
  (htr : ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))

include hl htr in
/-- **Rotating the first port of a node keeps it feeding its dead ends** (Section 14). -/
theorem NFDead.rot (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) {p : ℕ × Bool}
    {rest : List (ℕ × Bool)} {pay : NFPay K} (h : T.NFDead ws listOne tsrc rail es (p :: rest, pay)) :
    T.NFDead ws listOne tsrc rail es (rest ++ [p], X.rotPay F ws pa p rest pay) := by
  refine ⟨NFAnch.rot hl htr fits pf h.1, ?_⟩
  obtain ⟨⟨hes, hb, ha, -, -⟩, hD⟩ := h
  dsimp only at hes hb ha hD
  have hp : p.1 ∈ es := hes p List.mem_cons_self
  have hx := pf.cross p.1 hp (!p.2)
  show Expr.DeadFedRecipe ws listOne tsrc rail T.transportLabel (rotPastE F.e₀ (pa p) (pa (p.1, !p.2)) _ _ _ _)
  rw [Expr.rotPastE_eq_rotSpell]
  by_cases hE : ws.word (pa (p.1, !p.2)) = []
  · exact Expr.deadFedRecipe_rotSpell_nil (Expr.fedRecipe_idsE _ _) (Expr.fedRecipe_pairTransE hl htr fits hx hb ha)
      (Expr.deadRail_idsE _ _) (Expr.deadRail_idsE _ _) (Expr.deadRail_pairTransE htr fits hx hb ha) hD hE
  exact Expr.deadFedRecipe_rotSpell (Expr.deadRail_idsE _ _) (Expr.deadRail_idsE _ _)
    (Expr.deadRail_pairTransE htr fits hx hb ha) (Expr.argTargetsRecipe_pairTransE hl htr fits hx hb ha hE) hD rfl

/-- **The cap of two adjacent ports keeps a node feeding its dead ends.** -/
theorem NFDead.cap {q' : ℕ × Bool} {L R row₀ row : List (ℕ × Bool)} {pay : NFPay K}
    (h : T.NFDead ws listOne tsrc rail es (row₀, pay)) (hrow : ∀ q ∈ row, q.1 ∈ es) :
    T.NFDead ws listOne tsrc rail es (row, capNFPay F pa q' L R pay) :=
  ⟨NFAnch.cap h.1 hrow, Expr.deadFedRecipe_capAtE h.2⟩

include hl htr in
/-- **The juxtaposition of two nodes feeding their dead ends feeds them** (Section 14). -/
theorem NFDead.tensor (fits : T.FuseFits X F ws cross) (hpa : ∀ L R, listOne (X.productAdjoint L R) = false)
    {x y : List (ℕ × Bool) × NFPay K} (hx : T.NFDead ws listOne tsrc rail es x)
    (hy : T.NFDead ws listOne tsrc rail es y) :
    T.NFDead ws listOne tsrc rail es (x.1 ++ y.1, X.tensorPay F ws x.2 y.2) := by
  refine ⟨NFAnch.tensor hl htr fits hpa hx.1 hy.1, ?_⟩
  obtain ⟨⟨-, hb₁, ha₁, -, -⟩, hD₁⟩ := hx
  obtain ⟨⟨-, hb₂, ha₂, -, -⟩, hD₂⟩ := hy
  have hfs : FactorsOK T [(x.2.fb, true), (x.2.fa, false), (y.2.fb, true), (y.2.fa, false)] := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hb₁
    · exact ha₁
    · exact hb₂
    · exact ha₂
  exact Expr.deadFedRecipe_normTensor (Expr.fedRecipe_vnormE hl htr fits hpa _ hfs)
    (Expr.deadRail_vnormE htr fits hpa _ hfs) hD₁ hD₂

include hl htr in
/-- Iterated rotation keeps a node dead fed. -/
theorem NFDead.rotK (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) :
    ∀ (k : ℕ) (x : List (ℕ × Bool) × NFPay K), T.NFDead ws listOne tsrc rail es x →
      T.NFDead ws listOne tsrc rail es (X.rotKNF F ws pa k x)
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (_ :: _, _), h => NFDead.rotK fits pf k _ (NFDead.rot hl htr fits pf h)

include hl htr in
/-- **The fusion of two nodes feeding their dead ends along a ribbon feeds them** (Section 14). -/
theorem NFDead.fuseNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (hpa : ∀ L R, listOne (X.productAdjoint L R) = false) {p : ℕ × Bool} {x y : List (ℕ × Bool) × NFPay K}
    (hx : T.NFDead ws listOne tsrc rail es x) (hy : T.NFDead ws listOne tsrc rail es y) :
    T.NFDead ws listOne tsrc rail es (X.fuseNF F ws pa p x y) := by
  have rx' := NFDead.rotK hl htr fits pf (x.1.idxOf p) x hx
  have ry' := NFDead.rotK hl htr fits pf (y.1.idxOf (Direct.mate p) + 1) y hy
  have rt := NFDead.tensor hl htr fits hpa ry' rx'
  refine NFDead.cap rt fun q hq => ?_
  rcases List.mem_append.mp hq with hq | hq
  · exact ry'.1.1 q (List.dropLast_subset _ hq)
  · exact rx'.1.1 q (List.tail_subset _ hq)

include hl htr in
/-- **The cap of a ribbon with adjacent ends at one node keeps it feeding its dead ends** (Section 14). -/
theorem NFDead.capLoopNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) {p : ℕ × Bool}
    {x : List (ℕ × Bool) × NFPay K} (hx : T.NFDead ws listOne tsrc rail es x) :
    T.NFDead ws listOne tsrc rail es (X.capLoopNF F ws pa p x) := by
  have rx' := NFDead.rotK hl htr fits pf (x.1.idxOf p) x hx
  exact NFDead.cap rx' fun q hq => rx'.1.1 q (List.mem_of_mem_drop hq)

include hl htr in
/-- **One step of the fusion keeps every node feeding its dead ends.** -/
theorem NFDead.elimStep (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (hpa : ∀ L R, listOne (X.productAdjoint L R) = false) {nodes : List (List (ℕ × Bool) × NFPay K)}
    (h : ∀ x ∈ nodes, T.NFDead ws listOne tsrc rail es x) :
    ∀ x ∈ X.elimStepNF F ws pa nodes, T.NFDead ws listOne tsrc rail es x := by
  unfold FoldedExtraction.elimStepNF
  cases hf : fuseSplit nodes with
  | some q =>
    obtain ⟨p, x, y, rest⟩ := q
    obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact NFDead.fuseNF hl htr fits pf hpa (h x (perm.symm.subset List.mem_cons_self))
        (h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact h z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  | none =>
    cases hc : capSplit nodes with
    | some q =>
      obtain ⟨p, x, rest⟩ := q
      obtain ⟨perm, -, -⟩ := capSplit_spec hc
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact NFDead.capLoopNF hl htr fits pf (h x (perm.symm.subset List.mem_cons_self))
      · exact h z (perm.symm.subset (List.mem_cons_of_mem _ hz))
    | none => exact h

include hl htr in
/-- Elimination keeps the nodes dead fed. -/
theorem NFDead.eliminate (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (hpa : ∀ L R, listOne (X.productAdjoint L R) = false) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NFPay K)), (∀ x ∈ nodes, T.NFDead ws listOne tsrc rail es x) →
      ∀ x ∈ X.eliminateNF F ws pa k nodes, T.NFDead ws listOne tsrc rail es x
  | 0, _, h => h
  | k + 1, _, h => NFDead.eliminate fits pf hpa k _ (NFDead.elimStep hl htr fits pf hpa h)

include hl htr in
/-- Closing the nodes keeps them dead fed. -/
theorem NFDead.closeNF (fits : T.FuseFits X F ws cross) (hpa : ∀ L R, listOne (X.productAdjoint L R) = false) :
    ∀ nodes : List (List (ℕ × Bool) × NFPay K), (∀ x ∈ nodes, T.NFDead ws listOne tsrc rail es x) →
      T.NFDead ws listOne tsrc rail es (X.closeNF F ws nodes)
  | [], _ => ⟨NFAnch.closeNF hl htr fits hpa [] fun _ h => absurd h List.not_mem_nil,
      (Expr.deadRail_of_nil rfl).dead_fed_recipe⟩
  | x :: xs, h => NFDead.tensor hl htr fits hpa (h x List.mem_cons_self)
      (NFDead.closeNF fits hpa xs fun y hy => h y (List.mem_cons_of_mem _ hy))

/-! ## The start and the owner -/

/-- The left part of a factor split of a dead-fed recipe is dead fed. -/
theorem deadFedRecipe_factorSplit_left {vb va J : SymPlGH.Record.Direct.Expr}
    (hvb : ∀ l x y, vb = .coupon l x y → listOne l = false ∧ l ≠ T.transportLabel ∧ ws.word x = [])
    (h : Expr.DeadFedRecipe ws listOne tsrc rail T.transportLabel (.comp (.tensor vb va) J)) :
    Expr.DeadFedRecipe ws listOne tsrc rail T.transportLabel (.comp (.tensor (factorSplit vb).2 va) J) := by
  cases vb with
  | coupon l x y =>
    obtain ⟨h1, h2, h3⟩ := hvb l x y rfl
    exact Expr.deadFedRecipe_replace h1 h2 h3 h
  | identity _ => exact h
  | cup _ => exact h
  | cap _ => exact h
  | comp _ _ => exact h
  | tensor _ _ => exact h

/-- The right part of a factor split of a dead-fed recipe is dead fed. -/
theorem deadFedRecipe_factorSplit_right {vb va J : SymPlGH.Record.Direct.Expr}
    (hva : ∀ l x y, va = .coupon l x y → listOne l = false ∧ l ≠ T.transportLabel ∧ ws.word x = [])
    (h : Expr.DeadFedRecipe ws listOne tsrc rail T.transportLabel (.comp (.tensor vb va) J)) :
    Expr.DeadFedRecipe ws listOne tsrc rail T.transportLabel (.comp (.tensor vb (factorSplit va).2) J) := by
  cases va with
  | coupon l x y =>
    obtain ⟨h1, h2, h3⟩ := hva l x y rfl
    exact Expr.deadFedRecipe_replace_right h1 h2 h3 h
  | identity _ => exact h
  | cup _ => exact h
  | cap _ => exact h
  | comp _ _ => exact h
  | tensor _ _ => exact h

include hl in
/-- **A node of the disk starts the fusion feeding its dead ends** (Section 14): a coupon node an occurrence, a vacuum
the identity of its current, an owner its map with its vacuum coupons replaced by the identities of their words. -/
theorem NFDead.init (fits : T.FuseFits X F ws cross) {rowAddr : ℕ → ℕ} {v : MacroVertex} {i : ℕ}
    (hv : X.FuseNode ws word v) (hports : ∀ q ∈ v.2, q.1 ∈ es) (hcoup : ∀ l, v.1 = .inl l → listOne l = false)
    (hvac : ∀ s, ∀ ω ∈ T.vacua s, listOne ω = false)
    (hown : ∀ recipe, v.1 = .inr recipe → Expr.AnchoredRecipe ws listOne tsrc rail T.transportLabel recipe ∧
      Expr.OccEmpty ws listOne recipe ∧ Expr.DeadFedRecipe ws listOne tsrc rail T.transportLabel recipe) :
    T.NFDead ws listOne tsrc rail es (v.2, initPay T F pa rowAddr i v) := by
  refine ⟨NFAnch.init hl fits hv hports hcoup hvac fun recipe hr => ⟨(hown recipe hr).1, (hown recipe hr).2.1⟩, ?_⟩
  obtain ⟨kind, ports⟩ := v
  rcases hv with ⟨l, hl', hnt, hnf, -⟩ | ⟨s, ω, r, hvr, hω, -⟩ | ⟨vb, va, J₀, hr, hb, ha, tb, ta, cb, ca, -⟩
  · simp only at hl'
    subst hl'
    have e : initPay T F pa rowAddr i (.inl l, ports) = ⟨.coupon l F.e₀ (rowAddr i), none, none, 1⟩ := by
      simp [initPay, hnt, hnf]
    rw [e]
    exact (Expr.deadRail_of_occ fun c hc => by
      simp only [recipeTriples, List.mem_singleton] at hc
      rw [hc]
      exact hcoup l rfl).dead_fed_recipe
  · simp only [Prod.mk.injEq] at hvr
    obtain ⟨rfl, rfl⟩ := hvr
    by_cases ht : ω ∈ T.vacua true
    · have e : initPay T F pa rowAddr i (.inl ω, [(r, false)]) = ⟨.identity (pa (r, false)), some ω, none, 1⟩ := by
        simp [initPay, ht]
      rw [e]
      exact (Expr.deadRail_of_nil rfl).dead_fed_recipe
    · have hf : ω ∈ T.vacua false := by
        cases s
        · exact hω
        · exact absurd hω ht
      have e : initPay T F pa rowAddr i (.inl ω, [(r, false)]) = ⟨.identity (pa (r, false)), none, some ω, 1⟩ := by
        simp [initPay, ht, hf]
      rw [e]
      exact (Expr.deadRail_of_nil rfl).dead_fed_recipe
  · simp only at hr
    subst hr
    have e : initPay T F pa rowAddr i (.inr (.comp (.tensor vb va) J₀), ports) =
        ⟨.comp (.tensor (factorSplit vb).2 (factorSplit va).2) J₀, (factorSplit vb).1, (factorSplit va).1, 1⟩ :=
      rfl
    rw [e]
    exact deadFedRecipe_factorSplit_right (vacuumFactor_coupon hl hvac ha ta)
      (deadFedRecipe_factorSplit_left (vacuumFactor_coupon hl hvac hb tb) (hown _ rfl).2.2)

/-- **The owner of a node feeding its dead ends feeds them** (Section 14): the vacuum coupons of its
factors, occurrences,
feed its map. -/
theorem NFDead.ownerRecipe (hvac : ∀ s, ∀ ω ∈ T.vacua s, listOne ω = false)
    {x : List (ℕ × Bool) × NFPay K} (hx : T.NFDead ws listOne tsrc rail es x) :
    Expr.DeadFedRecipe ws listOne tsrc rail T.transportLabel (X.ownerRecipe F x.2) := by
  obtain ⟨⟨-, hb, ha, -, -⟩, hJ⟩ := hx
  have hv : ∀ (s : Bool) (o : Option ℕ), T.FactorOK s o →
      Expr.FedRecipe ws listOne tsrc rail T.transportLabel (X.vexprE F o) ∧
        Expr.DeadRail ws listOne tsrc rail T.transportLabel (X.vexprE F o) := by
    intro s o h
    cases o with
    | none => exact ⟨Expr.fedRecipe_identity _, Expr.deadRail_of_nil rfl⟩
    | some ω =>
      refine ⟨Expr.fedRecipe_coupon_occ (hvac s ω (h ω rfl)), Expr.deadRail_of_occ fun c hc => ?_⟩
      simp only [vexprE, recipeTriples, List.mem_singleton] at hc
      rw [hc]
      exact hvac s ω (h ω rfl)
  exact Expr.deadFedRecipe_comp (Expr.fedRecipe_tensor (hv true _ hb).1 (hv false _ ha).1)
    ((hv true _ hb).2.tensor (hv false _ ha).2).dead_fed_recipe hJ

variable (X) in
include hl htr in
/-- **The owner the fusion writes feeds its dead ends** (Section 14), when the owners of the disk are
anchored with their occurrences on the empty word and feed their dead ends, its coupon nodes are occurrences, the vacua
and the adjoint products are occurrences, and the transport continues every output letter but its new current from the
input letter before it. -/
theorem fusedOwner_deadFed (hpa : ∀ L R, listOne (X.productAdjoint L R) = false)
    (hvac : ∀ s, ∀ ω ∈ T.vacua s, listOne ω = false) {st : MacroState} (O : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) (wf : st.1.WellFormed) {Z : List MacroVertex} (hn : st.1.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode st.1.1 (macroWord st.1) v) (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd))
    (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ st.1.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord st.1 e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord st.1 e))
    (hcoup : ∀ v ∈ O, ∀ l, v.1 = .inl l → listOne l = false)
    (hown : ∀ v ∈ O, ∀ recipe, v.1 = .inr recipe →
      Expr.AnchoredRecipe st.1.1 listOne tsrc rail T.transportLabel recipe ∧ Expr.OccEmpty st.1.1 listOne recipe ∧
        Expr.DeadFedRecipe st.1.1 listOne tsrc rail T.transportLabel recipe) :
    Expr.DeadFedRecipe (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) listOne tsrc rail T.transportLabel
        (X.ownerRecipe (X.fuseF st.1 O IO Bd) (X.fusedNode st.1 O IO Bd).2) := by
  obtain ⟨fits, pf, -⟩ := X.fuseWrite_reads st.1 O IO Bd wf hn in_names oldBased
  obtain ⟨kinds', inEs⟩ := X.fuseWrite_nodes st.1 O IO Bd wf hn kinds ports
  have hstart : ∀ x ∈ X.fuseStart st.1 O IO Bd,
      T.NFDead (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) listOne tsrc rail (IO ++ Bd.map Prod.fst) x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hx
    have hOi := List.getElem_mem hi
    have hOm : O[i] ∈ st.1.2.2 := hn.symm.subset (List.mem_append_left _ hOi)
    refine NFDead.init hl fits (kinds' _ hOi) (inEs _ hOi) (hcoup _ hOi) hvac fun recipe hrec => ?_
    obtain ⟨hA, hO, hD⟩ := hown _ hOi recipe hrec
    have hin := wf.recipes _ hOm recipe hrec
    exact ⟨hA.append hin _, hO.append hin _, hD.append hin _⟩
  have helim := NFDead.eliminate hl htr fits pf hpa IO.length (X.fuseStart st.1 O IO Bd) hstart
  have hclose := NFDead.closeNF hl htr fits hpa _ helim
  have hnode : T.NFDead (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) listOne tsrc rail (IO ++ Bd.map Prod.fst)
      (X.fusedNode st.1 O IO Bd) := NFDead.rotK hl htr fits pf _ _ hclose
  exact NFDead.ownerRecipe hvac hnode

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct

module

public import SymPlGH.Decision.Even.Open.StateVisitTree

@[expose] public section

attribute [local simp] Function.swap

/-!
# The host visit as a step of the frames

Theorem 14.10 (the transferred host visit is expanded down to its
leaves by Lemma 14.7), on the open state: the host visit of a state (`OState.visitHost`) is a host visit of its frames
(`HostVisitStep`), so it keeps the value (`OState.value_visitHost`).

The host reads its leaves in host order: the visited leaves, then the corner `q` (`VisitData.hostLeaves_eq`); after
the visit the fringes are replayed (`VisitData.hostLeaves_visited`). The names of the visited corners and of `q` are
the corner names of the host (`VisitData.cornerNames_eq`). The cups of the white faces are the cups of the junctions of
the host (`VisitData.faceCups_perm`), so the regions gain the cups between consecutive visits
(`VisitData.region`). The trees read the stack (`VisitData.bent`) and the strips of the visits (`VisitData.tree`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)
open scoped BigOperators

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### Lists of cups, of visits and of leaves -/

omit [Fintype D] [DecidableEq D] in
/-- The cups of a run of entries read at their own darts, in another order: those of the darts. -/
theorem chainCups_own_perm (c : D → List (List ℕ × List ℕ)) : ∀ (g : D) (L : List D),
    (chainCups (fun w _ => c w) g L).Perm (L.flatMap c)
  | _, [] => List.Perm.refl _
  | _, w :: ws => by
      simp only [chainCups, List.flatMap_cons]
      exact ((chainCups_own_perm c w ws).append_right _).trans List.perm_append_comm

/-- The cups of a white face, in another order: those of its darts. -/
theorem OState.visFaceCups_perm (st : OState D) (L : List D) (fsd : D → List (List ℕ × List ℕ))
    (csd : D → Option (List ℕ × List ℕ)) (Lw : List D) :
    (st.visFaceCups L fsd csd Lw).Perm (Lw.flatMap (st.visCupsAt L fsd csd)) := by
  unfold OState.visFaceCups
  cases hg : Lw.getLast? with
  | none =>
      rw [List.getLast?_eq_none_iff.mp hg]
      exact List.Perm.refl _
  | some g => exact chainCups_own_perm _ g Lw

/-- **A product of sums over disjoint names** is one sum over all the names, when each factor reads none of the names
of the others. -/
theorem sumVars_prod {ι : Type} (rng : ℕ → ℕ) (N R : ι → List ℕ) (F : ι → (ℕ → ℕ) → ℂ) (κ : ℕ → ℕ) :
    ∀ l : List ι, (∀ i ∈ l, ∀ ℓ₁ ℓ₂ : ℕ → ℕ, (∀ n ∈ R i, ℓ₁ n = ℓ₂ n) → F i ℓ₁ = F i ℓ₂) →
      l.Pairwise (fun i j => (∀ n ∈ N j, n ∉ R i ∧ n ∉ N i) ∧ ∀ n ∈ N i, n ∉ R j) →
      (l.map fun i => sumVars rng (N i) (F i) κ).prod =
        sumVars rng (l.flatMap N) (fun κ₁ => (l.map fun i => F i κ₁).prod) κ
  | [], _, _ => by simp [sumVars]
  | i :: l, hF, hp => by
      rw [List.pairwise_cons] at hp
      have ih := sumVars_prod rng N R F κ l (fun j hj => hF j (List.mem_cons_of_mem _ hj)) hp.2
      simp only [List.map_cons, List.prod_cons, List.flatMap_cons]
      rw [ih, sumVars_mul_sumVars rng (N i) (l.flatMap N) (F i) _ κ]
      · intro n hn hni
        obtain ⟨j, hj, hnj⟩ := List.mem_flatMap.mp hn
        exact ((hp.1 j hj).1 n hnj).2 hni
      · intro ℓ₁ ℓ₂ h
        refine hF i List.mem_cons_self ℓ₁ ℓ₂ fun n hn => h n fun hn' => ?_
        obtain ⟨j, hj, hnj⟩ := List.mem_flatMap.mp hn'
        exact ((hp.1 j hj).1 n hnj).1 hn
      · intro ℓ₁ ℓ₂ h
        congr 1
        exact List.map_congr_left fun j hj =>
          hF j (List.mem_cons_of_mem _ hj) ℓ₁ ℓ₂ fun n hn => h n fun hni => (hp.1 j hj).2 n hni hn

/-- The entering side of every visit after the first is among the new names. -/
theorem mem_visitLegs_tail : ∀ (h₀ : HLeaf × (List ℕ × List ℕ)) (hs : List (HLeaf × (List ℕ × List ℕ))),
    ∀ h ∈ hs, ∀ m ∈ h.2.1, m ∈ visitLegs (visitNames (h₀ :: hs))
  | _, [], _, hh, _, _ => absurd hh List.not_mem_nil
  | h₀, h₁ :: hs, h, hh, m, hm => by
      have e : visitLegs (visitNames (h₀ :: h₁ :: hs)) =
          h₀.2.2 ++ h₁.2.1.reverse ++ visitLegs (visitNames (h₁ :: hs)) := rfl
      rw [e]
      rcases List.mem_cons.mp hh with rfl | hh
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr hm))
      · exact List.mem_append_right _ (mem_visitLegs_tail h₁ hs h hh m hm)

/-- The leaving side of every visit before the last is among the new names. -/
theorem mem_visitLegs_init : ∀ hs : List (HLeaf × (List ℕ × List ℕ)),
    ∀ h ∈ hs.dropLast, ∀ m ∈ h.2.2, m ∈ visitLegs (visitNames hs)
  | [], _, hh, _, _ => absurd hh List.not_mem_nil
  | [_], _, hh, _, _ => by simp at hh
  | h₀ :: h₁ :: hs, h, hh, m, hm => by
      have e : visitLegs (visitNames (h₀ :: h₁ :: hs)) =
          h₀.2.2 ++ h₁.2.1.reverse ++ visitLegs (visitNames (h₁ :: hs)) := rfl
      rw [e]
      rw [List.dropLast_cons_cons] at hh
      rcases List.mem_cons.mp hh with rfl | hh
      · exact List.mem_append_left _ (List.mem_append_left _ hm)
      · exact List.mem_append_right _ (mem_visitLegs_init (h₁ :: hs) h hh m hm)

/-- The visited fringe leaves are the leaves of the replayed fringes. -/
theorem zip_fringeLeaves_visited (W : Word) : ∀ (fs : List (Bool × CTree)) (xys : List (List ℕ × List ℕ)),
    xys.length = fs.length → ((fringeLeaves fs).zip xys).map (HLeaf.visited W) = fringeLeaves (replayFringes W fs xys)
  | [], [], _ => rfl
  | f :: fs, xy :: xys, h => by
      have ih := zip_fringeLeaves_visited W fs xys (by simpa using h)
      show HLeaf.fringe f.1 (.strip W xy.1 xy.2 f.2) :: ((fringeLeaves fs).zip xys).map (HLeaf.visited W) =
        HLeaf.fringe f.1 (.strip W xy.1 xy.2 f.2) :: fringeLeaves (replayFringes W fs xys)
      rw [ih]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

omit [Fintype D] [DecidableEq D] in
/-- The host leaves of an append are appended. -/
theorem Deco.hostLeaves_append (dc : Deco D) : ∀ L₁ L₂ : List D,
    dc.hostLeaves (L₁ ++ L₂) = dc.hostLeaves L₁ ++ dc.hostLeaves L₂
  | [], _ => rfl
  | e :: L₁, L₂ => by
      simp only [List.cons_append, Deco.hostLeaves, Deco.hostLeaves_append dc L₁ L₂, List.append_assoc]

/-! ### The host before and after the visit -/

/-- **The leaves of a run of the host whose corners are all visited** are the leaves of its visits. -/
theorem OState.hostLeaves_visits (st : OState D) (fsd : D → List (List ℕ × List ℕ))
    (csd : D → Option (List ℕ × List ℕ)) : ∀ L : List D,
      (∀ e ∈ L, (fsd e).length = (st.fringes e).length ∧ (csd (st.S.right e)).isSome = true) →
        st.deco.hostLeaves L = (st.visitList L fsd csd).map Prod.fst
  | [], _ => rfl
  | e :: L, h => by
      have ih := OState.hostLeaves_visits st fsd csd L fun e' he' => h e' (List.mem_cons_of_mem _ he')
      obtain ⟨hlen, hsome⟩ := h e List.mem_cons_self
      obtain ⟨xy, hxy⟩ := Option.isSome_iff_exists.mp hsome
      unfold OState.visitList at ih ⊢
      rw [List.flatMap_cons, List.map_append, ← ih]
      unfold OState.visitGroup
      rw [hxy, List.map_append, List.map_fst_zip (by rw [fringeLeaves, List.length_map, hlen])]
      simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil, List.append_assoc,
        List.singleton_append]
      rfl

/-- **The visited leaves of a run of the host whose corners are all visited**: its leaves after the visit. -/
theorem OState.hostLeaves_visited (st : OState D) (pl : VisitPlan D) : ∀ L : List D,
    (∀ e ∈ L, (pl.fsd e).length = (st.fringes e).length ∧ (pl.csd (st.S.right e)).isSome = true) →
      (st.visitHost pl).deco.hostLeaves L = (st.visitList L pl.fsd pl.csd).map (HLeaf.visited (stackWord pl.ps))
  | [], _ => rfl
  | e :: L, h => by
      have ih := OState.hostLeaves_visited st pl L fun e' he' => h e' (List.mem_cons_of_mem _ he')
      obtain ⟨hlen, hsome⟩ := h e List.mem_cons_self
      obtain ⟨xy, hxy⟩ := Option.isSome_iff_exists.mp hsome
      unfold OState.visitList at ih ⊢
      rw [List.flatMap_cons, List.map_append, ← ih]
      unfold OState.visitGroup
      rw [hxy, List.map_append, zip_fringeLeaves_visited _ _ _ hlen]
      simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil, HLeaf.visited, List.append_assoc,
        List.singleton_append]
      rfl

section Host

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : VisitPlan D} (dat : VisitData st pl)

include inv dat in
/-- The edges of the host before its last one end at visited corners. -/
theorem VisitData.split_last : ∃ L₂, pl.L = L₂ ++ [st.S.right pl.q] ∧
    ∀ e ∈ L₂, (pl.fsd e).length = (st.fringes e).length ∧ (pl.csd (st.S.right e)).isSome = true := by
  obtain ⟨L₂, hL⟩ := dat.tail
  refine ⟨L₂, hL, fun e he => ?_⟩
  have heL : e ∈ pl.L := by rw [hL]; exact List.mem_append_left _ he
  refine ⟨dat.fsd_len e heL, ?_⟩
  have hne : st.S.right e ≠ pl.q := by
    intro h
    have he' : e = st.S.right pl.q := by rw [← h, st.C.pairInvolutive]
    have nd := dat.nodup_l inv
    rw [hL] at nd
    exact (List.nodup_append.mp nd).2.2 e he e (by rw [he']; exact List.mem_singleton_self _) rfl
  obtain ⟨xy, hxy⟩ := dat.csd_after inv heL hne
  rw [hxy]
  rfl

include dat in
/-- The corner after the last edge of the host is `q`, not visited. -/
theorem VisitData.last_group : st.visitGroup pl.fsd pl.csd (st.S.right pl.q) =
    (fringeLeaves (st.fringes (st.S.right pl.q))).zip (pl.fsd (st.S.right pl.q)) := by
  unfold OState.visitGroup
  rw [st.C.pairInvolutive, dat.csd_q]
  simp

include inv dat in
/-- **The leaves of the host before the visit**: the visited leaves, then the corner `q`. -/
theorem VisitData.hostLeaves_eq : st.deco.hostLeaves pl.L =
    (st.visitList pl.L pl.fsd pl.csd).map Prod.fst ++ [HLeaf.corner (st.cname pl.q) true] := by
  obtain ⟨L₂, hL, hvis⟩ := dat.split_last inv
  have hlen := dat.fsd_len (st.S.right pl.q) (by rw [hL]; exact List.mem_append_right _ (List.mem_singleton_self _))
  have hq : st.deco.hostLeaves [st.S.right pl.q] =
      fringeLeaves (st.fringes (st.S.right pl.q)) ++ [HLeaf.corner (st.cname pl.q) true] := by
    show fringeLeaves (st.fringes (st.S.right pl.q)) ++
      [HLeaf.corner (st.cname (st.S.right (st.S.right pl.q))) (st.C.shore (st.S.right (st.S.right pl.q)))] = _
    rw [st.C.pairInvolutive, dat.shoreQ]
  rw [hL, Deco.hostLeaves_append, st.hostLeaves_visits pl.fsd pl.csd L₂ hvis, hq]
  unfold OState.visitList
  rw [List.flatMap_append, List.flatMap_singleton, dat.last_group, List.map_append, List.append_assoc,
    List.map_fst_zip (by rw [fringeLeaves, List.length_map, hlen])]

include inv dat in
/-- **The leaves of the host after the visit**: the visited leaves, then the corner `q`. -/
theorem VisitData.hostLeaves_visited : (st.visitHost pl).deco.hostLeaves pl.L =
    (st.visitList pl.L pl.fsd pl.csd).map (HLeaf.visited (stackWord pl.ps)) ++ [HLeaf.corner (st.cname pl.q) true] := by
  obtain ⟨L₂, hL, hvis⟩ := dat.split_last inv
  have hlen := dat.fsd_len (st.S.right pl.q) (by rw [hL]; exact List.mem_append_right _ (List.mem_singleton_self _))
  have hq : (st.visitHost pl).deco.hostLeaves [st.S.right pl.q] =
      fringeLeaves (replayFringes (stackWord pl.ps) (st.fringes (st.S.right pl.q)) (pl.fsd (st.S.right pl.q))) ++
        [HLeaf.corner (st.cname pl.q) true] := by
    show fringeLeaves (replayFringes (stackWord pl.ps) (st.fringes (st.S.right pl.q)) (pl.fsd (st.S.right pl.q))) ++
      [HLeaf.corner (st.cname (st.S.right (st.S.right pl.q))) (st.C.shore (st.S.right (st.S.right pl.q)))] = _
    rw [st.C.pairInvolutive, dat.shoreQ]
  rw [hL, Deco.hostLeaves_append, st.hostLeaves_visited pl L₂ hvis, hq]
  unfold OState.visitList
  rw [List.flatMap_append, List.flatMap_singleton, dat.last_group, List.map_append, List.append_assoc,
    zip_fringeLeaves_visited _ _ _ hlen]

include inv dat in
/-- **The corner names of the host**: those of the visited corners, then the name of `q`. -/
theorem VisitData.cornerNames_eq : HLeaf.cornerNames ((st.visitList pl.L pl.fsd pl.csd).map Prod.fst) ++
    [st.cname pl.q] = pl.L.map fun e => st.cname (st.S.right e) := by
  have h : HLeaf.cornerNames (st.deco.hostLeaves pl.L) = pl.L.map fun e => st.cname (st.S.right e) := by
    have gen : ∀ L : List D, HLeaf.cornerNames (st.deco.hostLeaves L) = L.map fun e => st.cname (st.S.right e) := by
      intro L
      induction L with
      | nil => rfl
      | cons e L ih =>
          simp only [Deco.hostLeaves, cornerNames_append, List.map_cons]
          have hf : HLeaf.cornerNames (fringeLeaves (st.deco.fringes e)) = [] := by
            unfold fringeLeaves
            induction st.deco.fringes e with
            | nil => rfl
            | cons f fs ihf => simpa [HLeaf.cornerNames] using ihf
          rw [hf, List.nil_append]
          simp only [HLeaf.cornerNames, ih]
          rfl
    exact gen pl.L
  rw [← h, dat.hostLeaves_eq inv, cornerNames_append]
  rfl

include inv dat in
/-- The names of the sides of the stack are legs of the state. -/
theorem VisitData.stack_mem_legs {n : ℕ} (hn : n ∈ stackFirst pl.ps ∨ n ∈ stackSecond pl.ps) : n ∈ st.legs := by
  have hc := dat.stack_legs_count inv n
  have hpos : 0 < (pl.T₀.substAt (st.cname pl.q) (stackOn pl.ps (.leaf (st.cname pl.q)))).legs.count n := by
    rcases hn with hn | hn
    · have := List.count_pos_iff.mpr hn; omega
    · have := List.count_pos_iff.mpr hn; omega
  exact inv.tree_legs dat.mem_rec n (List.count_pos_iff.mp hpos)

include dat in
/-- The first visit enters at the first sides of the stack. -/
theorem VisitData.head_first : ∃ h₀ hs', st.visitList pl.L pl.fsd pl.csd = h₀ :: hs' ∧ h₀.2.1 = stackFirst pl.ps := by
  obtain ⟨h₀, hs', e⟩ := List.exists_cons_of_ne_nil dat.ne
  have h := dat.first
  rw [e] at h
  simp only [List.head?_cons, Option.map_some, Option.some.injEq] at h
  exact ⟨h₀, hs', e, h⟩

include dat in
/-- The last visit leaves at the second sides of the stack. -/
theorem VisitData.last_second : ((st.visitList pl.L pl.fsd pl.csd).getLast dat.ne).2.2 = stackSecond pl.ps := by
  have h := dat.final
  rw [List.getLast?_eq_some_getLast dat.ne, Option.map_some, Option.some.injEq] at h
  exact h

include inv dat in
/-- The edges of the other black faces are not edges of the host. -/
theorem VisitData.off_host {ds : List D} (hds : ds ∈ st.blacks.erase pl.L) {e : D} (he : e ∈ ds) : e ∉ pl.L := by
  intro heL
  have hu := inv.blacks_unique
  have hsame := hu.2 ds (List.mem_of_mem_erase hds) pl.L dat.host he heL
  rw [hsame] at hds
  exact hu.1.not_mem_erase hds

include inv dat in
/-- The names of the corners of the host are not marks, nor names of corners of the other black faces. -/
theorem VisitData.corner_name_off {k : ℕ}
    (hk : k ∈ HLeaf.cornerNames ((st.visitList pl.L pl.fsd pl.csd).map Prod.fst) ++ [st.cname pl.q]) :
    k ≠ markOne ∧ k ≠ markTwo ∧ ∀ ds ∈ st.blacks.erase pl.L, ∀ e ∈ ds, k ≠ st.cname (st.S.right e) := by
  rw [dat.cornerNames_eq inv] at hk
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp hk
  have hb' : st.black (st.S.right e') = true := inv.right_black ⟨pl.L, dat.host, he'⟩
  refine ⟨(inv.cname_mark _ hb').1, (inv.cname_mark _ hb').2, fun ds hds e he hname => ?_⟩
  have hb : st.black (st.S.right e) = true := inv.right_black ⟨ds, List.mem_of_mem_erase hds, he⟩
  have hr : st.S.right e' = st.S.right e := inv.cname_inj _ _ hb' hb hname
  exact dat.off_host inv hds he (st.S.right.injective hr ▸ he')

end Host

/-! ### The cups of the white faces -/

section Regions

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : VisitPlan D} (dat : VisitData st pl)

include inv dat in
/-- **The cups of the white faces are the cups of the junctions of the host**, each read in the white face across its
edge. -/
theorem VisitData.faceCups_perm : ((st.whites.map (·.ds) ++ facePieces st.pieces).flatMap
    (st.visFaceCups pl.L pl.fsd pl.csd)).Perm (st.visAllCups pl.L pl.fsd pl.csd) := by
  set WD := st.whites.map (·.ds) ++ facePieces st.pieces with hWD
  have step₁ : (WD.flatMap (st.visFaceCups pl.L pl.fsd pl.csd)).Perm
      (WD.flatten.flatMap (st.visCupsAt pl.L pl.fsd pl.csd)) := by
    refine (List.Perm.flatMap_left WD fun Lw _ => st.visFaceCups_perm pl.L pl.fsd pl.csd Lw).trans ?_
    rw [← List.flatMap_id, List.flatMap_assoc]
    rfl
  have hoff : ∀ w, decide (st.S.right w ∈ pl.L) = false → st.visCupsAt pl.L pl.fsd pl.csd w = [] := by
    intro w hw
    unfold OState.visCupsAt
    rw [ite_eq_right (by simpa using hw)]
  rw [flatMap_filter_eq (fun w => decide (st.S.right w ∈ pl.L)) _ hoff] at step₁
  have hnd : WD.flatten.Nodup := by
    have h := inv.records.faceNodup
    rw [List.flatten_append, List.flatten_append] at h
    rw [hWD, List.flatten_append]
    exact (List.nodup_append.mp (by rwa [List.append_assoc] at h)).2.1
  have hR : (pl.L.map st.S.right).Nodup := (dat.nodup_l inv).map st.S.right.injective
  have hperm : (WD.flatten.filter fun w => decide (st.S.right w ∈ pl.L)).Perm (pl.L.map st.S.right) := by
    refine (List.perm_ext_iff_of_nodup (hnd.filter _) hR).mpr fun w => ?_
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨-, hw⟩
      exact ⟨st.S.right w, hw, st.C.pairInvolutive w⟩
    · rintro ⟨e, he, rfl⟩
      refine ⟨?_, by rw [st.C.pairInvolutive]; exact he⟩
      have colour : st.C.faceColour (st.S.right e) = false := by
        rw [st.C.colourAcrossEdge, (inv.records.blackCycle pl.L dat.host).2 e he]
        rfl
      have cov := inv.records.face_cover (st.S.right e)
      rw [List.flatten_append, List.flatten_append] at cov
      rw [hWD, List.flatten_append]
      rcases List.mem_append.mp cov with h | h
      · rcases List.mem_append.mp h with h | h
        · exfalso
          obtain ⟨L', hL', hrL'⟩ := List.mem_flatten.mp h
          rw [(inv.records.blackCycle L' hL').2 _ hrL'] at colour
          exact absurd colour (by decide)
        · exact List.mem_append_left _ h
      · exact List.mem_append_right _ h
  refine step₁.trans ((hperm.flatMap_right _).trans ?_)
  rw [List.flatMap_map]
  unfold OState.visAllCups
  refine List.Perm.of_eq (List.flatMap_congr fun e he => ?_)
  unfold OState.visCupsAt
  rw [st.C.pairInvolutive, ite_eq_left he]

include inv dat in
/-- **The regions after the visit, read on the new legs**: the old regions times the cups between consecutive visits. -/
theorem VisitData.region (κ ℓ ℓ' : ℕ → ℕ)
    (hℓ : ∀ m, m ∉ visitLegs (visitNames (st.visitList pl.L pl.fsd pl.csd)) → ℓ' m = ℓ m) :
    (st.visitHost pl).frame.regionProd ℓ' * (st.visitHost pl).frame.outerVal Kt κ ℓ' =
      st.frame.regionProd ℓ * st.frame.outerVal Kt κ ℓ *
        visitCups (visitNames (st.visitList pl.L pl.fsd pl.csd)) ℓ' := by
  set c : List ℕ × List ℕ → ℂ := fun p => joinVal p.1 p.2 ℓ' with hc
  have hreg : (st.visitHost pl).frame.regionProd ℓ' = st.frame.regionProd ℓ *
      ((st.whites.map (·.ds)).map fun Lw => ((st.visFaceCups pl.L pl.fsd pl.csd Lw).map c).prod).prod := by
    show ((st.whites.map fun w => (⟨w.ds, st.visInner pl w.ds w.R⟩ : WRec D)).map
      fun w => w.R ((itemLegs ((st.visit₁ pl).deco.reading w.ds)).map ℓ')).prod =
        (st.whites.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)).prod *
          ((st.whites.map (·.ds)).map fun Lw => ((st.visFaceCups pl.L pl.fsd pl.csd Lw).map c).prod).prod
    rw [List.map_map, List.map_map, ← List.prod_map_mul]
    congr 1
    exact List.map_congr_left fun w hw => dat.inner_value inv hw ℓ ℓ' hℓ
  have hpv : ((st.visitHost pl).frame.pieces.map fun P => pieceVal Kt P κ ℓ').prod =
      (st.frame.pieces.map fun P => pieceVal Kt P κ ℓ).prod := by
    show (st.pieces.map fun P => pieceVal Kt P κ ℓ').prod = (st.pieces.map fun P => pieceVal Kt P κ ℓ).prod
    congr 1
    refine List.map_congr_left fun P hP => ?_
    cases P with
    | face L => rfl
    | tree m t =>
        simp only [pieceVal]
        exact CTree.val_congr_legs t _ κ fun n hn => hℓ n fun hn' => dat.fresh n hn' (inv.piece_legs hP n hn)
  have hout : (st.visitHost pl).frame.outerVal Kt κ ℓ' = st.frame.outerVal Kt κ ℓ *
      ((facePieces st.pieces).map fun Lw => ((st.visFaceCups pl.L pl.fsd pl.csd Lw).map c).prod).prod := by
    unfold Frame.outerVal
    rw [hpv]
    show _ * (st.visitHost pl).outerMap ((itemLegs (st.visit₁ pl).frame.outerReading).map ℓ') = _
    rw [dat.outer_value inv ℓ ℓ' hℓ, ← prod_map_flatMap]
    show _ = _ * st.outerMap _ * _
    ring
  have hcups : ((st.whites.map (·.ds)).map fun Lw => ((st.visFaceCups pl.L pl.fsd pl.csd Lw).map c).prod).prod *
      ((facePieces st.pieces).map fun Lw => ((st.visFaceCups pl.L pl.fsd pl.csd Lw).map c).prod).prod =
      visitCups (visitNames (st.visitList pl.L pl.fsd pl.csd)) ℓ' := by
    rw [← List.prod_append, ← List.map_append, ← prod_map_flatMap, ((dat.faceCups_perm inv).map c).prod_eq,
      visitCups_eq_prod, ← dat.all_cups inv]
  rw [hreg, hout, ← hcups]
  ring

end Regions

/-! ### The host before and after the visit, and the other black faces -/

namespace OState

variable (Kt : OpenKit) (st : OState D)

/-- The traces of the black faces other than the host. -/
def visitRh (pl : VisitPlan D) (κ ℓ : ℕ → ℕ) : ℂ :=
  ((st.blacks.erase pl.L).map fun ds => Matrix.trace (st.deco.hostWord Kt ds κ ℓ)).prod

/-- The names of the corners of the black faces other than the host. -/
def visitRest (pl : VisitPlan D) : List ℕ := (st.blacks.erase pl.L).flatten.map fun e => st.cname (st.S.right e)

/-- The root trees of the records with the stack removed. -/
def visitPsi (pl : VisitPlan D) (κ ℓ : ℕ → ℕ) : ℂ := (pl.bare.map fun v => st.deco.vertexVal Kt v κ ℓ).prod

end OState

section Hosts

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : VisitPlan D} (dat : VisitData st pl)

include dat in
/-- The traces of the black faces: the host, then the others. -/
theorem VisitData.hostProd_split (dc : Deco D) (κ ℓ : ℕ → ℕ) :
    (st.blacks.map fun ds => Matrix.trace (dc.hostWord Kt ds κ ℓ)).prod =
      Matrix.trace (dc.hostWord Kt pl.L κ ℓ) *
        ((st.blacks.erase pl.L).map fun ds => Matrix.trace (dc.hostWord Kt ds κ ℓ)).prod := by
  rw [((List.perm_cons_erase dat.host).map _).prod_eq, List.map_cons, List.prod_cons]

include inv dat in
/-- **The host before the visit**: its visited leaves, then the corner `q`. -/
theorem VisitData.host_before (κ ℓ : ℕ → ℕ) : st.frame.hostProd Kt κ ℓ =
    Matrix.trace (((st.visitList pl.L pl.fsd pl.csd).map fun h => h.1.mat Kt κ ℓ).prod *
      cornerAt Kt true (κ (st.cname pl.q))) * st.visitRh Kt pl κ ℓ := by
  show (st.blacks.map fun ds => Matrix.trace (st.deco.hostWord Kt ds κ ℓ)).prod = _
  rw [dat.hostProd_split, Deco.hostWord_eq_leaves, dat.hostLeaves_eq inv, List.map_append, List.prod_append,
    List.map_singleton, List.prod_singleton, List.map_map]
  rfl

include inv dat in
/-- **The host after the visit**: its visited leaves, then the corner `q`; the other black faces are kept. -/
theorem VisitData.host_after (κ ℓ ℓ' : ℕ → ℕ)
    (hℓ : ∀ m, m ∉ visitLegs (visitNames (st.visitList pl.L pl.fsd pl.csd)) → ℓ' m = ℓ m) :
    (st.visitHost pl).frame.hostProd Kt κ ℓ' =
      Matrix.trace (((st.visitList pl.L pl.fsd pl.csd).map fun h =>
          (HLeaf.visited (stackWord pl.ps) h).mat Kt κ ℓ').prod * cornerAt Kt true (κ (st.cname pl.q))) *
        st.visitRh Kt pl κ ℓ := by
  have hrest : ((st.blacks.erase pl.L).map fun ds => Matrix.trace ((st.visitHost pl).deco.hostWord Kt ds κ ℓ')).prod =
      st.visitRh Kt pl κ ℓ := by
    unfold OState.visitRh
    congr 1
    refine List.map_congr_left fun ds hds => ?_
    congr 1
    refine Deco.hostWord_congr _ _ ds _ _ _ _ fun e he => ⟨?_, rfl, rfl⟩
    have heL := dat.off_host inv hds he
    show fringeMat Kt (replayFringes (stackWord pl.ps) (st.fringes e) (pl.fsd e)) κ ℓ' = fringeMat Kt (st.fringes e) κ ℓ
    rw [dat.fsd_off e heL, replayFringes_nil]
    exact fringeMat_congr_legs _ κ fun n hn => hℓ n fun hn' => dat.fresh n hn'
      (inv.fringe_legs (List.mem_flatten.mpr ⟨ds, List.mem_of_mem_erase hds, he⟩) n hn)
  show (st.blacks.map fun ds => Matrix.trace ((st.visitHost pl).deco.hostWord Kt ds κ ℓ')).prod = _
  rw [dat.hostProd_split, hrest, Deco.hostWord_eq_leaves, dat.hostLeaves_visited inv, List.map_append,
    List.prod_append, List.map_singleton, List.prod_singleton, List.map_map]
  rfl

include inv dat in
/-- The other black faces read no colour of a corner of the host. -/
theorem VisitData.Rh_off (κ κ' ℓ : ℕ → ℕ)
    (h : ∀ m, m ∉ HLeaf.cornerNames ((st.visitList pl.L pl.fsd pl.csd).map Prod.fst) ++ [st.cname pl.q] → κ m = κ' m) :
    st.visitRh Kt pl κ ℓ = st.visitRh Kt pl κ' ℓ := by
  unfold OState.visitRh
  congr 1
  refine List.map_congr_left fun ds hds => ?_
  congr 1
  refine Deco.hostWord_congr _ _ ds _ _ _ _ fun e he =>
    ⟨fringeMat_colours _ (fun f hf => (inv.fringe_ok e f hf).1) _ _ _, rfl, h _ fun hk => ?_⟩
  exact (dat.corner_name_off inv hk).2.2 ds hds e he rfl

include inv dat in
/-- The outer region reads no colour of a corner of the host. -/
theorem VisitData.outer_off (κ κ' ℓ : ℕ → ℕ)
    (h : ∀ m, m ∉ HLeaf.cornerNames ((st.visitList pl.L pl.fsd pl.csd).map Prod.fst) ++ [st.cname pl.q] → κ m = κ' m) :
    st.frame.outerVal Kt κ ℓ = st.frame.outerVal Kt κ' ℓ := by
  have hmark : ∀ k, k = markOne ∨ k = markTwo → κ k = κ' k := fun k hk => h k fun hk' => by
    obtain ⟨n1, n2, -⟩ := dat.corner_name_off inv hk'
    rcases hk with rfl | rfl
    · exact n1 rfl
    · exact n2 rfl
  unfold Frame.outerVal
  congr 2
  refine List.map_congr_left fun P hP => ?_
  cases P with
  | face L => rfl
  | tree m t =>
      have hok := inv.piece_ok m t hP
      simp only [pieceVal]
      rw [hmark m hok.1]
      exact CTree.val_congr_colours t _ ℓ fun k hk => hmark k (hok.2.1 k hk)

end Hosts

/-! ### The names, the sides and the fringes of the visits -/

section Visits

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : VisitPlan D} (dat : VisitData st pl)

include inv dat in
/-- **The corner names of the state**: those of the host, then those of the other black faces. -/
theorem VisitData.cornersPerm : st.corners.Perm
    ((HLeaf.cornerNames ((st.visitList pl.L pl.fsd pl.csd).map Prod.fst) ++ [st.cname pl.q]) ++ st.visitRest pl) := by
  have h2 : st.blacks.flatten.Perm (pl.L ++ (st.blacks.erase pl.L).flatten) := by
    have h := (List.perm_cons_erase dat.host).flatten
    rwa [List.flatten_cons] at h
  have h := inv.corners.trans (h2.map fun e => st.cname (st.S.right e))
  rw [List.map_append] at h
  rw [dat.cornerNames_eq inv]
  exact h

include inv dat in
/-- **The new names are not sides of the stack.** -/
theorem VisitData.ends : ∀ m ∈ visitLegs (visitNames (st.visitList pl.L pl.fsd pl.csd)),
    m ∉ ((visitNames (st.visitList pl.L pl.fsd pl.csd)).headD ([], [])).1 ∧
      m ∉ ((visitNames (st.visitList pl.L pl.fsd pl.csd)).getLastD ([], [])).2 := by
  intro m hm
  have hfresh : m ∉ st.legs := dat.fresh m hm
  obtain ⟨h₀, hs', e, hf⟩ := dat.head_first
  have hhead : ((visitNames (st.visitList pl.L pl.fsd pl.csd)).headD ([], [])).1 = (stackFirst pl.ps).reverse := by
    simp only [e, visitNames, List.map_cons, List.headD_cons, hf]
  have hlast : ((visitNames (st.visitList pl.L pl.fsd pl.csd)).getLastD ([], [])).2 = stackSecond pl.ps := by
    rw [← dat.last_second]
    simp only [List.getLastD_eq_getLast?, visitNames, List.getLast?_map, List.getLast?_eq_some_getLast dat.ne,
      Option.map_some, Option.getD_some]
  rw [hhead, hlast, List.mem_reverse]
  exact ⟨fun h => hfresh (dat.stack_mem_legs inv (.inl h)), fun h => hfresh (dat.stack_mem_legs inv (.inr h))⟩

include dat in
/-- **The sides of the visits carry the word of the stack**, read by the dimensions of their letters. -/
theorem VisitData.dims : ∀ h ∈ st.visitList pl.L pl.fsd pl.csd,
    h.2.1.map (fun m => (st.ltr m).1) = ((stackWord pl.ps).map Prod.fst).reverse ∧
      h.2.2.map (fun m => (st.ltr m).1) = (stackWord pl.ps).map Prod.fst := by
  intro h hh
  obtain ⟨h1, h2⟩ := dat.sides h hh
  constructor
  · have e := congrArg (List.map Prod.fst) h1
    rw [List.map_map, dualWord_eq_map_flip, List.map_reverse, List.map_map] at e
    exact e
  · have e := congrArg (List.map Prod.fst) h2
    rw [List.map_map] at e
    exact e

include inv dat in
/-- **The sides of the visits that are not new names are sides of the stack**, so old legs. -/
theorem VisitData.sides_old : ∀ h ∈ st.visitList pl.L pl.fsd pl.csd, ∀ m, m ∈ h.2.1 ∨ m ∈ h.2.2 →
    m ∉ visitLegs (visitNames (st.visitList pl.L pl.fsd pl.csd)) → m ∈ st.legs := by
  intro h hh m hm hg
  rcases hm with hm | hm
  · obtain ⟨h₀, hs', e, hf⟩ := dat.head_first
    rw [e] at hh hg
    rcases List.mem_cons.mp hh with rfl | hh'
    · rw [hf] at hm
      exact dat.stack_mem_legs inv (.inl hm)
    · exact absurd (mem_visitLegs_tail h₀ hs' h hh' m hm) hg
  · have hsplit := List.dropLast_concat_getLast dat.ne
    rw [← hsplit] at hh
    rcases List.mem_append.mp hh with hh' | hh'
    · exact absurd (mem_visitLegs_init _ h hh' m hm) hg
    · rw [List.mem_singleton.mp hh', dat.last_second] at hm
      exact dat.stack_mem_legs inv (.inr hm)

include inv dat in
/-- **The fringes visited by the host have no leaves, and their legs are old.** -/
theorem VisitData.fringes_ok : ∀ h ∈ st.visitList pl.L pl.fsd pl.csd, ∀ s f, h.1 = .fringe s f →
    f.leaves = [] ∧ ∀ m ∈ f.legs, m ∉ visitLegs (visitNames (st.visitList pl.L pl.fsd pl.csd)) := by
  intro h hh s f hf
  obtain ⟨e, he, hfe⟩ : ∃ e ∈ pl.L, (s, f) ∈ st.fringes e := by
    unfold OState.visitList at hh
    obtain ⟨e, he, hhe⟩ := List.mem_flatMap.mp hh
    refine ⟨e, he, ?_⟩
    unfold OState.visitGroup at hhe
    rcases List.mem_append.mp hhe with hz | hc
    · have h1 : h.1 ∈ fringeLeaves (st.fringes e) := (List.of_mem_zip hz).1
      rw [hf] at h1
      unfold fringeLeaves at h1
      obtain ⟨g, hg, hge⟩ := List.mem_map.mp h1
      injection hge with e1 e2
      rw [← e1, ← e2]
      exact hg
    · cases hcs : pl.csd (st.S.right e) with
      | none => rw [hcs] at hc; simp at hc
      | some xy =>
          rw [hcs] at hc
          simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hc
          rw [hc] at hf
          cases hf
  refine ⟨(inv.fringe_ok e (s, f) hfe).1, fun m hm hmv => ?_⟩
  exact dat.fresh m hmv (inv.fringe_legs (List.mem_flatten.mpr ⟨pl.L, dat.host, he⟩) m
    (List.mem_flatMap.mpr ⟨(s, f), hfe, hm⟩))

end Visits

/-! ### The trees before the visit -/

section Bent

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : VisitPlan D} (dat : VisitData st pl)

include dat in
/-- The first visit enters at the first sides of the stack, read reversed. -/
theorem VisitData.names_head :
    ((visitNames (st.visitList pl.L pl.fsd pl.csd)).headD ([], [])).1 = (stackFirst pl.ps).reverse := by
  obtain ⟨h₀, hs', e, hf⟩ := dat.head_first
  simp only [e, visitNames, List.map_cons, List.headD_cons, hf]

include dat in
/-- The last visit leaves at the second sides of the stack. -/
theorem VisitData.names_last :
    ((visitNames (st.visitList pl.L pl.fsd pl.csd)).getLastD ([], [])).2 = stackSecond pl.ps := by
  rw [← dat.last_second]
  simp only [List.getLastD_eq_getLast?, visitNames, List.getLast?_map, List.getLast?_eq_some_getLast dat.ne,
    Option.map_some, Option.getD_some]

include inv dat in
/-- The corner `q` is a leaf of the tree of its vertex without the stack. -/
theorem VisitData.kb_leaf : st.cname pl.q ∈ pl.T₀.leaves := by
  obtain ⟨A, B, P, Q, -, -, -, hT⟩ := dat.core_next inv
  rw [CTree.leaves_eq_items, hT]
  simp

/-- A tree with a stack on the stem of its leaf `k` has its leaves. -/
theorem CTree.leaves_substAt_stack (T : CTree) (k : ℕ) (ps : StripStack) :
    (T.substAt k (stackOn ps (.leaf k))).leaves = T.leaves :=
  CTree.leaves_substAt_self _ _ (by rw [leaves_stackOn]; rfl) _

include inv dat in
/-- **The trees before the visit** (Theorem 14.10): the stack on the stem of `q` is one block of its word, from the
colour above it to the colour of `q`. -/
theorem VisitData.bent (κ ℓ : ℕ → ℕ) (hκ : ∀ k ∈ st.corners, κ k < Kt.q) :
    st.frame.vertexProd Kt κ ℓ = ∑ y : Fin Kt.q, st.visitPsi Kt pl (Function.update κ (st.cname pl.q) y.val) ℓ *
      wordBlock Kt.q (Kt.pass true) (stackWord pl.ps) y.val (κ (st.cname pl.q))
        (((visitNames (st.visitList pl.L pl.fsd pl.csd)).headD ([], [])).1.map ℓ)
        (((visitNames (st.visitList pl.L pl.fsd pl.csd)).getLastD ([], [])).2.map ℓ) := by
  rw [dat.names_head, dat.names_last, List.map_reverse]
  have hvQ : st.black pl.vQ = true := inv.root_black dat.mem_rec
  have hshore : st.C.shore pl.vQ = true := by
    have h := inv.shore_of_mem dat.mem_rec dat.memQ
    rw [← h]; exact dat.shoreQ
  have hne : pl.vQ ≠ pl.q := fun e => (List.nodup_cons.mp (inv.vert_nodup dat.mem_rec)).1 (e ▸ dat.memQ)
  have hroot : st.cname pl.vQ ≠ st.cname pl.q := fun e => hne (inv.cname_inj _ _ hvQ dat.blackQ e)
  have hp : κ (st.cname pl.vQ) < Kt.q := hκ _ (inv.cname_mem_corners hvQ)
  have hkb : κ (st.cname pl.q) < Kt.q := hκ _ (inv.cname_mem_corners dat.blackQ)
  have hnd : pl.T₀.leaves.Nodup := by
    have h := inv.leaves_nodup
    rw [dat.verts, List.flatMap_append, List.flatMap_cons] at h
    have h' := (List.nodup_append.mp (List.nodup_append.mp h).2.1).1
    rw [CTree.leaves_substAt_stack] at h'
    exact h'
  have hl : ∀ x ∈ pl.ps, x.2.1.length = x.1.length ∧ x.2.2.length = x.1.length := fun x hx =>
    ⟨((dat.stack_ok inv).1 x hx).1, ((dat.stack_ok inv).1 x hx).2.1⟩
  have hoff : ∀ v ∈ pl.pre ++ pl.post, ∀ y : ℕ,
      st.deco.vertexVal Kt v (Function.update κ (st.cname pl.q) y) ℓ = st.deco.vertexVal Kt v κ ℓ := by
    intro v hv y
    have hu := dat.mem_other hv
    have hrq : v.root ≠ pl.q := fun e =>
      dat.disjoint inv hv List.mem_cons_self (by rw [e]; exact List.mem_cons_of_mem _ dat.memQ)
    have hqv : pl.q ∉ v.ds := fun h =>
      dat.disjoint inv hv (List.mem_cons_of_mem _ h) (List.mem_cons_of_mem _ dat.memQ)
    show v.tree.val (Kt.strand (st.C.shore v.root)) (Function.update κ (st.cname pl.q) y (st.cname v.root))
        (Function.update κ (st.cname pl.q) y) ℓ = v.tree.val (Kt.strand (st.C.shore v.root)) (κ (st.cname v.root)) κ ℓ
    rw [Function.update_of_ne (fun e => hrq (inv.cname_inj _ _ (inv.root_black hu) dat.blackQ e))]
    exact CTree.val_congr_colours _ _ ℓ fun k hk => Function.update_of_ne (inv.leaf_ne hu hk dat.blackQ hqv) _ _
  have hpre : ∀ y : ℕ, (pl.pre.map fun v => st.deco.vertexVal Kt v (Function.update κ (st.cname pl.q) y) ℓ).prod =
      (pl.pre.map fun v => st.deco.vertexVal Kt v κ ℓ).prod := fun y =>
    congrArg List.prod (List.map_congr_left fun v hv => hoff v (List.mem_append_left _ hv) y)
  have hpost : ∀ y : ℕ, (pl.post.map fun v => st.deco.vertexVal Kt v (Function.update κ (st.cname pl.q) y) ℓ).prod =
      (pl.post.map fun v => st.deco.vertexVal Kt v κ ℓ).prod := fun y =>
    congrArg List.prod (List.map_congr_left fun v hv => hoff v (List.mem_append_right _ hv) y)
  have hQ' : ∀ y : ℕ, st.deco.vertexVal Kt ⟨pl.vQ, pl.dsQ, pl.T₀⟩ (Function.update κ (st.cname pl.q) y) ℓ =
      pl.T₀.val (Kt.strand true) (κ (st.cname pl.vQ)) (Function.update κ (st.cname pl.q) y) ℓ := by
    intro y
    show pl.T₀.val (Kt.strand (st.C.shore pl.vQ)) (Function.update κ (st.cname pl.q) y (st.cname pl.vQ)) _ ℓ = _
    rw [Function.update_of_ne hroot, hshore]
  have hQ : st.deco.vertexVal Kt
      ⟨pl.vQ, pl.dsQ, pl.T₀.substAt (st.cname pl.q) (stackOn pl.ps (.leaf (st.cname pl.q)))⟩ κ ℓ =
      ∑ c : Fin Kt.q, pl.T₀.val (Kt.strand true) (κ (st.cname pl.vQ)) (Function.update κ (st.cname pl.q) c.val) ℓ *
        wordBlock Kt.q (Kt.pass true) (stackWord pl.ps) c.val (κ (st.cname pl.q))
          ((stackFirst pl.ps).map ℓ).reverse ((stackSecond pl.ps).map ℓ) := by
    show (pl.T₀.substAt (st.cname pl.q) (stackOn pl.ps (.leaf (st.cname pl.q)))).val
      (Kt.strand (st.C.shore pl.vQ)) (κ (st.cname pl.vQ)) κ ℓ = _
    rw [hshore, CTree.val_substAt' _ _ pl.T₀ (dat.kb_leaf inv) hnd _ hp κ ℓ]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [val_stackOn_leaf pl.ps hl _ c.val c.isLt κ ℓ hkb]
    rfl
  show (st.verts.map fun v => st.deco.vertexVal Kt v κ ℓ).prod = ∑ y : Fin Kt.q,
    (pl.bare.map fun v => st.deco.vertexVal Kt v (Function.update κ (st.cname pl.q) y.val) ℓ).prod * _
  rw [dat.verts]
  simp only [VisitPlan.bare, List.map_append, List.map_cons, List.prod_append, List.prod_cons, hpre, hpost, hQ', hQ]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

end Bent

/-! ### The visited corners -/

/-- The visited corners among the darts `ds`, with the sides of their visits. -/
def visitedOf (csd : D → Option (List ℕ × List ℕ)) (ds : List D) : List (D × (List ℕ × List ℕ)) :=
  ds.filterMap fun d => (csd d).map fun xy => (d, xy)

omit [Fintype D] [DecidableEq D] in
/-- A visited pair is a listed dart with its corner sides. -/
theorem mem_visitedOf {csd : D → Option (List ℕ × List ℕ)} {ds : List D} {d : D} {xy : List ℕ × List ℕ} :
    (d, xy) ∈ visitedOf csd ds ↔ d ∈ ds ∧ csd d = some xy := by
  unfold visitedOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨d', hd', h⟩
    cases hc : csd d' with
    | none => rw [hc] at h; cases h
    | some xy' =>
        rw [hc] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hd', hc⟩
  · rintro ⟨hd, hc⟩
    exact ⟨d, hd, by rw [hc]; rfl⟩

omit [Fintype D] [DecidableEq D] in
/-- The visited pairs of distinct darts are distinct. -/
theorem visitedOf_nodup (csd : D → Option (List ℕ × List ℕ)) {ds : List D} (h : ds.Nodup) :
    (visitedOf csd ds).Nodup := by
  refine List.Nodup.filterMap (fun a a' b ha ha' => ?_) h
  cases hc : csd a with
  | none => rw [hc] at ha; cases ha
  | some xy =>
      cases hc' : csd a' with
      | none => rw [hc'] at ha'; cases ha'
      | some xy' =>
          rw [hc] at ha
          rw [hc'] at ha'
          simp only [Option.map_some, Option.mem_def, Option.some.injEq] at ha ha'
          rw [← ha] at ha'
          exact (Prod.mk.inj ha').1.symm

namespace OState

variable (Kt : OpenKit) (st : OState D)

/-- The block of the visit of a corner, from the old colours `κ₁` to the new colours `κ₂`. -/
def visitBlock (W : Word) (κ₂ κ₁ ℓ : ℕ → ℕ) (dxy : D × (List ℕ × List ℕ)) : ℂ :=
  wordBlock Kt.q (Kt.pass (st.C.shore dxy.1)) W (κ₂ (st.cname dxy.1)) (κ₁ (st.cname dxy.1))
    (dxy.2.1.reverse.map ℓ) (dxy.2.2.map ℓ)

/-- The names of the visited corners of a record. -/
def visitedNames (csd : D → Option (List ℕ × List ℕ)) (v : VRec D) : List ℕ :=
  (visitedOf csd (v.root :: v.ds)).map fun dxy => st.cname dxy.1

end OState

/-- The corner blocks of an append are the product of the corner blocks. -/
theorem cornerBlocks_append (Kt : OpenKit) (W : Word) : ∀ (hs hs' : List (HLeaf × (List ℕ × List ℕ)))
    (κ₂ κ₁ ℓ : ℕ → ℕ),
      cornerBlocks Kt W (hs ++ hs') κ₂ κ₁ ℓ = cornerBlocks Kt W hs κ₂ κ₁ ℓ * cornerBlocks Kt W hs' κ₂ κ₁ ℓ
  | [], _, _, _, _ => by simp [cornerBlocks]
  | (.fringe _ _, _) :: hs, hs', κ₂, κ₁, ℓ => by
      simp only [List.cons_append, cornerBlocks]
      exact cornerBlocks_append Kt W hs hs' κ₂ κ₁ ℓ
  | (.corner _ _, _) :: hs, hs', κ₂, κ₁, ℓ => by
      simp only [List.cons_append, cornerBlocks]
      rw [cornerBlocks_append Kt W hs hs' κ₂ κ₁ ℓ, mul_assoc]

/-- Fringe leaves contribute no corner blocks. -/
theorem cornerBlocks_fringes (Kt : OpenKit) (W : Word) (κ₂ κ₁ ℓ : ℕ → ℕ) : ∀ (fs : List (Bool × CTree))
    (xys : List (List ℕ × List ℕ)), cornerBlocks Kt W ((fringeLeaves fs).zip xys) κ₂ κ₁ ℓ = 1
  | [], _ => rfl
  | _ :: _, [] => rfl
  | f :: fs, xy :: xys => by
      show cornerBlocks Kt W ((HLeaf.fringe f.1 f.2, xy) :: (fringeLeaves fs).zip xys) κ₂ κ₁ ℓ = 1
      simp only [cornerBlocks]
      exact cornerBlocks_fringes Kt W κ₂ κ₁ ℓ fs xys

/-- Fringe leaves have no corner names. -/
theorem cornerNames_fringes : ∀ (fs : List (Bool × CTree)) (xys : List (List ℕ × List ℕ)),
    HLeaf.cornerNames (((fringeLeaves fs).zip xys).map Prod.fst) = []
  | [], _ => rfl
  | _ :: _, [] => rfl
  | f :: fs, xy :: xys => by
      show HLeaf.cornerNames (HLeaf.fringe f.1 f.2 :: ((fringeLeaves fs).zip xys).map Prod.fst) = []
      simp only [HLeaf.cornerNames]
      exact cornerNames_fringes fs xys

/-- **The blocks of the corner visits of a run of the host**, in host order. -/
theorem OState.cornerBlocks_visits (Kt : OpenKit) (st : OState D) (W : Word) (fsd : D → List (List ℕ × List ℕ))
    (csd : D → Option (List ℕ × List ℕ)) (κ₂ κ₁ ℓ : ℕ → ℕ) : ∀ L : List D,
      cornerBlocks Kt W (st.visitList L fsd csd) κ₂ κ₁ ℓ =
        ((visitedOf csd (L.map st.S.right)).map (st.visitBlock Kt W κ₂ κ₁ ℓ)).prod
  | [] => rfl
  | e :: L => by
      have ih := OState.cornerBlocks_visits Kt st W fsd csd κ₂ κ₁ ℓ L
      unfold OState.visitList at ih ⊢
      rw [List.flatMap_cons, cornerBlocks_append, ih]
      unfold OState.visitGroup
      rw [cornerBlocks_append, cornerBlocks_fringes, one_mul]
      cases hc : csd (st.S.right e) with
      | none => simp [visitedOf, hc, cornerBlocks]
      | some xy => simp [visitedOf, hc, cornerBlocks, OState.visitBlock]

/-- **The names of the corner visits of a run of the host**, in host order. -/
theorem OState.cornerNames_visits (st : OState D) (fsd : D → List (List ℕ × List ℕ))
    (csd : D → Option (List ℕ × List ℕ)) : ∀ L : List D,
      HLeaf.cornerNames ((st.visitList L fsd csd).map Prod.fst) =
        (visitedOf csd (L.map st.S.right)).map fun dxy => st.cname dxy.1
  | [] => rfl
  | e :: L => by
      have ih := OState.cornerNames_visits st fsd csd L
      unfold OState.visitList at ih ⊢
      rw [List.flatMap_cons, List.map_append, cornerNames_append, ih]
      unfold OState.visitGroup
      rw [List.map_append, cornerNames_append, cornerNames_fringes, List.nil_append]
      cases hc : csd (st.S.right e) with
      | none => simp [visitedOf, hc, HLeaf.cornerNames]
      | some xy => simp [visitedOf, hc, HLeaf.cornerNames]

section Trees

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : VisitPlan D} (dat : VisitData st pl)

include dat in
/-- The records without the stack list the darts of the records of the state. -/
theorem VisitData.bare_flatMap_darts :
    (pl.bare.flatMap fun v => v.root :: v.ds) = st.verts.flatMap fun v => v.root :: v.ds := by
  have e : ∀ l : List (VRec D), (l.flatMap fun v => v.root :: v.ds) =
      (l.map fun v => (v.root, v.ds)).flatMap fun p => p.1 :: p.2 := fun l => by rw [List.flatMap_map]
  rw [e, e, dat.bare_darts]

include inv dat in
/-- **The visited corners, vertex by vertex**: the visited corners of the host, in another order. -/
theorem VisitData.visited_perm : (pl.bare.flatMap fun v => visitedOf pl.csd (v.root :: v.ds)).Perm
    (visitedOf pl.csd (pl.L.map st.S.right)) := by
  have hA : (st.verts.flatMap fun v => v.root :: v.ds).Nodup := by
    have h := inv.records.vertNodup
    rw [List.flatMap_map] at h
    exact h
  have e1 : (pl.bare.flatMap fun v => visitedOf pl.csd (v.root :: v.ds)) =
      visitedOf pl.csd (st.verts.flatMap fun v => v.root :: v.ds) := by
    unfold visitedOf
    rw [← List.filterMap_flatMap, dat.bare_flatMap_darts]
  rw [e1]
  have hR : (pl.L.map st.S.right).Nodup := (dat.nodup_l inv).map st.S.right.injective
  refine (List.perm_ext_iff_of_nodup (visitedOf_nodup _ hA) (visitedOf_nodup _ hR)).mpr fun p => ?_
  obtain ⟨d, xy⟩ := p
  rw [mem_visitedOf, mem_visitedOf]
  constructor
  · rintro ⟨-, hc⟩
    exact ⟨List.mem_map.mpr ⟨st.S.right d, dat.visited_right inv hc, st.C.pairInvolutive d⟩, hc⟩
  · rintro ⟨-, hc⟩
    have cov := inv.records.vertCover d
    rw [List.flatMap_map] at cov
    exact ⟨cov, hc⟩

include inv dat in
/-- The leaves of a tree without the stack: names of its black corners, or marks. -/
theorem VisitData.bare_leaf {v : VRec D} (hv : v ∈ pl.bare) {k : ℕ} (hk : k ∈ v.tree.leaves) :
    (∃ e ∈ v.ds, st.black e = true ∧ k = st.cname e) ∨ k = markOne ∨ k = markTwo := by
  rw [CTree.leaves_eq_items, dat.bare_items inv v hv] at hk
  obtain ⟨x, hx, hget⟩ := List.mem_filterMap.mp hk
  obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
  have hxk : x = Sum.inr k := by
    cases x with
    | inl n => simp at hget
    | inr k' => simp only [Sum.getRight?_inr, Option.some.injEq] at hget; rw [hget]
  subst hxk
  unfold OState.bareItems at hxl
  by_cases hb : st.black e = true
  · rw [ite_eq_left hb] at hxl
    exact .inl ⟨e, he, hb, by simpa using hxl⟩
  · rw [ite_eq_right hb] at hxl
    rcases inv.core_items pl.q pl.ps (by simpa using hb) _ hxl with ⟨n, hn⟩ | h | h
    · cases hn
    · exact .inr (.inl (Sum.inr.inj h))
    · exact .inr (.inr (Sum.inr.inj h))

include inv dat in
/-- The legs of a tree without the stack are legs of the state. -/
theorem VisitData.bare_legs {v : VRec D} (hv : v ∈ pl.bare) : ∀ n ∈ v.tree.legs, n ∈ st.legs := by
  intro n hn
  rcases List.mem_append.mp hv with h | h
  · exact inv.tree_legs (dat.mem_other (List.mem_append_left _ h)) n hn
  · rcases List.mem_cons.mp h with rfl | h
    · have hn' : n ∈ pl.T₀.legs := hn
      have hc := dat.stack_legs_count inv n
      have hpos : 0 < (pl.T₀.substAt (st.cname pl.q) (stackOn pl.ps (.leaf (st.cname pl.q)))).legs.count n := by
        have := List.count_pos_iff.mpr hn'; omega
      exact inv.tree_legs dat.mem_rec n (List.count_pos_iff.mp hpos)
    · exact inv.tree_legs (dat.mem_other (List.mem_append_right _ h)) n hn

include inv dat in
/-- The leaves of a tree without the stack are distinct. -/
theorem VisitData.bare_leaves_nodup {v : VRec D} (hv : v ∈ pl.bare) : v.tree.leaves.Nodup := by
  have h := inv.leaves_nodup
  rw [dat.verts, List.flatMap_append, List.flatMap_cons] at h
  rcases List.mem_append.mp hv with hp | hp
  · exact (List.nodup_flatMap.mp (List.nodup_append.mp h).1).1 v hp
  · rcases List.mem_cons.mp hp with rfl | hp
    · have h' := (List.nodup_append.mp (List.nodup_append.mp h).2.1).1
      rw [CTree.leaves_substAt_stack] at h'
      exact h'
    · exact (List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_append.mp h).2.1).2.1).1 v hp

end Trees

/-- The strand kit of a shore has the period of the open kit. -/
theorem OpenKit.strand_q (Kt : OpenKit) (s : Bool) : (Kt.strand s).q = Kt.q := rfl

/-- The strand kit of a shore has the passage of that shore. -/
theorem OpenKit.strand_pass (Kt : OpenKit) (s : Bool) : (Kt.strand s).pass = Kt.pass s := rfl

section TreeValues

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : VisitPlan D} (dat : VisitData st pl)

include inv dat in
/-- **A tree after the visit**, at the new colours `κ`: the sum over the old colours of its visited corners of the
tree without the stack times the blocks of the visits of its corners (Theorem 14.10). -/
theorem VisitData.vis_val
    (mate : ∀ s : Bool, ∀ z ∈ stackWord pl.ps, ∀ j i a b, Kt.pass s (z.1, !z.2) j i a b = Kt.pass s z i j b a)
    (κ ℓ ℓ' : ℕ → ℕ) (hκ : ∀ k ∈ st.corners, κ k < Kt.q)
    (hℓ : ∀ m, m ∉ visitLegs (visitNames (st.visitList pl.L pl.fsd pl.csd)) → ℓ' m = ℓ m)
    {v : VRec D} (hv : v ∈ pl.bare) :
    (st.visTree (stackWord pl.ps) pl.csd v).val (Kt.strand (st.C.shore v.root)) (κ (st.cname v.root)) κ ℓ' =
      sumVars (fun _ => Kt.q) (st.visitedNames pl.csd v)
        (fun κ₁ => v.tree.val (Kt.strand (st.C.shore v.root)) (κ₁ (st.cname v.root)) κ₁ ℓ *
          ((visitedOf pl.csd (v.root :: v.ds)).map (st.visitBlock Kt (stackWord pl.ps) κ κ₁ ℓ')).prod) κ := by
  obtain ⟨u, hu, hroot, hds⟩ := dat.bare_rec hv
  have hnd : (v.root :: v.ds).Nodup := by rw [← hroot, ← hds]; exact inv.vert_nodup hu
  have hrb : st.black v.root = true := by rw [← hroot]; exact inv.root_black hu
  have hcsd : ∀ d xy, pl.csd d = some xy → st.black d = true := fun d xy h => dat.csd_black inv h
  have hshore : ∀ d ∈ v.ds, st.C.shore d = st.C.shore v.root := fun d hd => by
    rw [← hroot]; exact inv.shore_of_mem hu (by rw [hds]; exact hd)
  have hsubs_names : (st.leafVisits (stackWord pl.ps) pl.csd v.ds).map Prod.fst =
      (visitedOf pl.csd v.ds).map fun dxy => st.cname dxy.1 := by
    unfold OState.leafVisits visitedOf
    rw [List.map_filterMap, List.map_filterMap]
    refine List.filterMap_congr rfl fun d _ => ?_
    cases pl.csd d <;> rfl
  have hsubs_nd := leafVisits_nodup st (stackWord pl.ps) pl.csd hcsd inv.cname_inj v.ds (List.nodup_cons.mp hnd).2
  have hsubs_leaf : ∀ ks ∈ st.leafVisits (stackWord pl.ps) pl.csd v.ds, ks.1 ∈ v.tree.leaves := by
    intro ks hks
    obtain ⟨d, hd, xy, hc, rfl⟩ := mem_leafVisits st _ pl.csd hks
    rw [CTree.leaves_eq_items, dat.bare_items inv v hv]
    refine List.mem_filterMap.mpr ⟨Sum.inr (st.cname d), List.mem_flatten.mpr
      ⟨st.bareItems pl.q pl.ps d, List.mem_map_of_mem hd, ?_⟩, rfl⟩
    unfold OState.bareItems
    rw [ite_eq_left (hcsd d xy hc)]
    exact List.mem_singleton_self _
  have hsubs_one : ∀ ks ∈ st.leafVisits (stackWord pl.ps) pl.csd v.ds, ks.2.leaves = [ks.1] := by
    intro ks hks
    obtain ⟨d, -, xy, -, rfl⟩ := mem_leafVisits st _ pl.csd hks
    rfl
  have hleaves_nd := dat.bare_leaves_nodup inv hv
  have hlegs : ∀ (p : ℕ) (κ₁ : ℕ → ℕ), v.tree.val (Kt.strand (st.C.shore v.root)) p κ₁ ℓ' =
      v.tree.val (Kt.strand (st.C.shore v.root)) p κ₁ ℓ := fun p κ₁ =>
    CTree.val_congr_legs _ _ _ fun n hn => hℓ n fun hn' => dat.fresh n hn' (dat.bare_legs inv hv n hn)
  have hroot_leaf : st.cname v.root ∉ v.tree.leaves := by
    intro h
    rcases dat.bare_leaf inv hv h with ⟨e, he, hbe, same⟩ | h1 | h1
    · have := inv.cname_inj _ _ hrb hbe same
      exact (List.nodup_cons.mp hnd).1 (this ▸ he)
    · exact (inv.cname_mark _ hrb).1 h1
    · exact (inv.cname_mark _ hrb).2 h1
  have hroot_names : st.cname v.root ∉ (visitedOf pl.csd v.ds).map fun dxy => st.cname dxy.1 := by
    intro h
    obtain ⟨⟨d, xy⟩, hdxy, same⟩ := List.mem_map.mp h
    rw [mem_visitedOf] at hdxy
    have := inv.cname_inj _ _ (hcsd d xy hdxy.2) hrb same
    exact (List.nodup_cons.mp hnd).1 (this ▸ hdxy.1)
  -- the visit strips of the leaf corners read as blocks
  have hleafs : ∀ κ₁ : ℕ → ℕ, (∀ n ∈ (visitedOf pl.csd v.ds).map (fun dxy => st.cname dxy.1), κ₁ n < Kt.q) →
      ((st.leafVisits (stackWord pl.ps) pl.csd v.ds).map fun ks =>
        ks.2.val (Kt.strand (st.C.shore v.root)) (κ₁ ks.1) κ ℓ').prod =
        ((visitedOf pl.csd v.ds).map (st.visitBlock Kt (stackWord pl.ps) κ κ₁ ℓ')).prod := by
    intro κ₁ hκ₁
    unfold OState.leafVisits visitedOf
    rw [List.map_filterMap, List.map_filterMap]
    congr 1
    refine List.filterMap_congr rfl fun d hd => ?_
    cases hc : pl.csd d with
    | none => rfl
    | some xy =>
        simp only [Option.map_some, Option.some.injEq]
        have hvis := dat.corner_visit inv hc
        obtain ⟨lx, ly⟩ := dat.side_lengths hvis
        have hb := hcsd d xy hc
        have hk : κ (st.cname d) < (Kt.strand (st.C.shore v.root)).q := hκ _ (inv.cname_mem_corners hb)
        have hc₁ : κ₁ (st.cname d) < (Kt.strand (st.C.shore v.root)).q :=
          hκ₁ _ (List.mem_map.mpr ⟨(d, xy), mem_visitedOf.mpr ⟨hd, hc⟩, rfl⟩)
        rw [val_visitStrip (stackWord pl.ps) (mate (st.C.shore v.root)) xy.1 xy.2 _ lx ly _ hc₁ κ ℓ' hk]
        simp only [OState.visitBlock, hshore d hd, OpenKit.strand_q, OpenKit.strand_pass]
  have hblk_upd : ∀ (κ₁ : ℕ → ℕ) (a : ℕ),
      ((visitedOf pl.csd v.ds).map (st.visitBlock Kt (stackWord pl.ps) κ (Function.update κ₁ (st.cname v.root) a)
        ℓ')).prod = ((visitedOf pl.csd v.ds).map (st.visitBlock Kt (stackWord pl.ps) κ κ₁ ℓ')).prod := by
    intro κ₁ a
    congr 1
    refine List.map_congr_left fun dxy hdxy => ?_
    unfold OState.visitBlock
    rw [Function.update_of_ne (fun e => hroot_names (List.mem_map.mpr ⟨dxy, hdxy, e⟩))]
  unfold OState.visTree OState.visitedNames
  cases hr : pl.csd v.root with
  | none =>
      have hvo : visitedOf pl.csd (v.root :: v.ds) = visitedOf pl.csd v.ds := by
        unfold visitedOf
        rw [List.filterMap_cons_none (by rw [hr]; rfl)]
      rw [hvo]
      simp only [rootVisit]
      rw [CTree.val_substMany _ v.tree hsubs_nd hsubs_leaf hleaves_nd hsubs_one _
        (hκ _ (inv.cname_mem_corners hrb)) κ ℓ', hsubs_names]
      refine sumVars_congr_on _ _ _ _ κ fun κ₁ hv₁ => ?_
      rw [hv₁.2 _ hroot_names, hlegs, hleafs κ₁ hv₁.1]
  | some xy =>
      have hvo : visitedOf pl.csd (v.root :: v.ds) = (v.root, xy) :: visitedOf pl.csd v.ds := by
        unfold visitedOf
        rw [List.filterMap_cons_some (by rw [hr]; rfl)]
      rw [hvo, List.map_cons]
      simp only [rootVisit, CTree.val]
      show _ = ∑ a : Fin Kt.q, sumVars (fun _ => Kt.q) _ _ (Function.update κ (st.cname v.root) a.val)
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [CTree.val_substMany _ v.tree hsubs_nd hsubs_leaf hleaves_nd hsubs_one _ a.isLt κ ℓ', hsubs_names,
        sumVars_update_comm _ _ _ _ hroot_names, ← sumVars_mul_left]
      refine sumVars_congr_on _ _ _ _ κ fun κ₁ hv₁ => ?_
      simp only [Function.update_self, List.map_cons, List.prod_cons]
      rw [CTree.val_congr_colours v.tree _ ℓ (κ := Function.update κ₁ (st.cname v.root) a.val) (κ' := κ₁)
        (fun k hk => Function.update_of_ne (fun e : k = st.cname v.root => hroot_leaf (e ▸ hk)) _ _), hblk_upd, hlegs,
        hleafs κ₁ hv₁.1]
      simp only [OState.visitBlock, Function.update_self, OpenKit.strand_q, OpenKit.strand_pass, List.map_reverse]
      ring

include inv dat in
/-- The names of the visited corners of two records with distinct darts are apart from what the other reads. -/
theorem VisitData.names_apart {v w : VRec D} (hv : v ∈ pl.bare)
    (hdis : List.Disjoint (v.root :: v.ds) (w.root :: w.ds)) :
    ∀ n ∈ st.visitedNames pl.csd w, n ∉ st.cname v.root :: (v.tree.leaves ++ st.visitedNames pl.csd v) := by
  intro n hn hR
  obtain ⟨⟨d, xy⟩, hdxy, rfl⟩ := List.mem_map.mp hn
  rw [mem_visitedOf] at hdxy
  have hbd : st.black d = true := dat.csd_black inv hdxy.2
  obtain ⟨u, hu, hroot, -⟩ := dat.bare_rec hv
  have hrb : st.black v.root = true := by rw [← hroot]; exact inv.root_black hu
  refine hdis (show d ∈ v.root :: v.ds from ?_) hdxy.1
  rcases List.mem_cons.mp hR with h | h
  · rw [inv.cname_inj _ _ hbd hrb h]
    exact List.mem_cons_self
  · rcases List.mem_append.mp h with h | h
    · rcases dat.bare_leaf inv hv h with ⟨e, he, hbe, same⟩ | h1 | h1
      · rw [inv.cname_inj _ _ hbd hbe same]
        exact List.mem_cons_of_mem _ he
      · exact absurd h1 (inv.cname_mark _ hbd).1
      · exact absurd h1 (inv.cname_mark _ hbd).2
    · obtain ⟨⟨d', xy'⟩, hdxy', same⟩ := List.mem_map.mp h
      rw [mem_visitedOf] at hdxy'
      rw [← inv.cname_inj _ _ (dat.csd_black inv hdxy'.2) hbd same]
      exact hdxy'.1

include inv dat in
/-- **The trees after the visit** (Theorem 14.10): the sum over the old colours of the visited corners of the trees
without the stack times the blocks of the corner visits. -/
theorem VisitData.tree
    (mate : ∀ s : Bool, ∀ z ∈ stackWord pl.ps, ∀ j i a b, Kt.pass s (z.1, !z.2) j i a b = Kt.pass s z i j b a)
    (κ ℓ ℓ' : ℕ → ℕ) (hκ : ∀ k ∈ st.corners, κ k < Kt.q)
    (hℓ : ∀ m, m ∉ visitLegs (visitNames (st.visitList pl.L pl.fsd pl.csd)) → ℓ' m = ℓ m) :
    (st.visitHost pl).frame.vertexProd Kt κ ℓ' =
      sumVars (fun _ => Kt.q) (HLeaf.cornerNames ((st.visitList pl.L pl.fsd pl.csd).map Prod.fst))
        (fun κ₁ => st.visitPsi Kt pl κ₁ ℓ * cornerBlocks Kt (stackWord pl.ps) (st.visitList pl.L pl.fsd pl.csd) κ κ₁ ℓ')
        κ := by
  have hL : (st.visitHost pl).frame.vertexProd Kt κ ℓ' = (pl.bare.map fun v =>
      (st.visTree (stackWord pl.ps) pl.csd v).val (Kt.strand (st.C.shore v.root)) (κ (st.cname v.root)) κ ℓ').prod := by
    show ((pl.bare.map fun v => (⟨v.root, v.ds, st.visTree (stackWord pl.ps) pl.csd v⟩ : VRec D)).map
      fun v => (st.visitHost pl).deco.vertexVal Kt v κ ℓ').prod = _
    rw [List.map_map]
    rfl
  have hpair : pl.bare.Pairwise fun v w =>
      (∀ n ∈ st.visitedNames pl.csd w, n ∉ st.cname v.root :: (v.tree.leaves ++ st.visitedNames pl.csd v) ∧
        n ∉ st.visitedNames pl.csd v) ∧
      ∀ n ∈ st.visitedNames pl.csd v, n ∉ st.cname w.root :: (w.tree.leaves ++ st.visitedNames pl.csd w) := by
    have hnd : (pl.bare.flatMap fun v => v.root :: v.ds).Nodup := by
      rw [dat.bare_flatMap_darts]
      have h := inv.records.vertNodup
      rw [List.flatMap_map] at h
      exact h
    refine (List.nodup_flatMap.mp hnd).2.imp_of_mem fun hv hw hdis => ⟨fun n hn => ?_, ?_⟩
    · have h := dat.names_apart inv hv hdis n hn
      exact ⟨h, fun h' => h (List.mem_cons_of_mem _ (List.mem_append_right _ h'))⟩
    · exact dat.names_apart inv hw (List.Disjoint.symm hdis)
  have hF : ∀ v ∈ pl.bare, ∀ ℓ₁ ℓ₂ : ℕ → ℕ,
      (∀ n ∈ st.cname v.root :: (v.tree.leaves ++ st.visitedNames pl.csd v), ℓ₁ n = ℓ₂ n) →
        v.tree.val (Kt.strand (st.C.shore v.root)) (ℓ₁ (st.cname v.root)) ℓ₁ ℓ *
            ((visitedOf pl.csd (v.root :: v.ds)).map (st.visitBlock Kt (stackWord pl.ps) κ ℓ₁ ℓ')).prod =
          v.tree.val (Kt.strand (st.C.shore v.root)) (ℓ₂ (st.cname v.root)) ℓ₂ ℓ *
            ((visitedOf pl.csd (v.root :: v.ds)).map (st.visitBlock Kt (stackWord pl.ps) κ ℓ₂ ℓ')).prod := by
    intro v _ ℓ₁ ℓ₂ h
    rw [h _ List.mem_cons_self,
      CTree.val_congr_colours v.tree _ ℓ fun k hk => h k (List.mem_cons_of_mem _ (List.mem_append_left _ hk))]
    congr 2
    refine List.map_congr_left fun dxy hdxy => ?_
    unfold OState.visitBlock
    rw [h (st.cname dxy.1) (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hdxy)))]
  have hperm : (pl.bare.flatMap (st.visitedNames pl.csd)).Perm
      (HLeaf.cornerNames ((st.visitList pl.L pl.fsd pl.csd).map Prod.fst)) := by
    rw [OState.cornerNames_visits]
    have e : pl.bare.flatMap (st.visitedNames pl.csd) =
        (pl.bare.flatMap fun v => visitedOf pl.csd (v.root :: v.ds)).map fun dxy => st.cname dxy.1 := by
      unfold OState.visitedNames
      rw [List.map_flatMap]
    rw [e]
    exact (dat.visited_perm inv).map _
  have hcs : (HLeaf.cornerNames ((st.visitList pl.L pl.fsd pl.csd).map Prod.fst)).Nodup := by
    have h := (dat.cornersPerm inv).nodup_iff.mp inv.corners_nodup
    exact (List.nodup_append.mp (List.nodup_append.mp h).1).1
  rw [hL, List.map_congr_left fun v hv => dat.vis_val inv mate κ ℓ ℓ' hκ hℓ hv,
    sumVars_prod (fun _ => Kt.q) (st.visitedNames pl.csd)
      (fun v => st.cname v.root :: (v.tree.leaves ++ st.visitedNames pl.csd v)) _ κ pl.bare hF hpair,
    sumVars_perm _ hperm (hperm.nodup_iff.mpr hcs)]
  refine sumVars_congr _ _ _ _ _ fun κ₁ => ?_
  rw [List.prod_map_mul, OState.cornerBlocks_visits, ← ((dat.visited_perm inv).map _).prod_eq, prod_map_flatMap]
  rfl

end TreeValues

/-! ### The host visit of the frames -/

section Frames

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} {pl : VisitPlan D}

/-- **The host visit of the frames**, read on the host visit of the state (for Theorem 14.10), when the
passages of the dual letters of the word of the stack are the transposed passages. -/
def VisitData.step (inv : StateInv Kt letters decs PM st) (dat : VisitData st pl)
    (mate : ∀ s : Bool, ∀ z ∈ stackWord pl.ps, ∀ j i a b, Kt.pass s (z.1, !z.2) j i a b = Kt.pass s z i j b a) :
    HostVisitStep Kt (stackWord pl.ps) st.frame (st.visitHost pl).frame where
  hs := st.visitList pl.L pl.fsd pl.csd
  kb := st.cname pl.q
  rest := st.visitRest pl
  Ψ := st.visitPsi Kt pl
  Rh := st.visitRh Kt pl
  cornersPerm := dat.cornersPerm inv
  cornersNodup := inv.corners_nodup
  corners' := rfl
  legs' := rfl
  ltr_old := fun _ _ => rfl
  ne := dat.ne
  legsNodup := dat.nodup
  ends := dat.ends inv
  dims := dat.dims
  sides_old := dat.sides_old inv
  fringes_ok := dat.fringes_ok inv
  bent := fun κ ℓ hκ => dat.bent inv κ ℓ hκ
  tree := fun κ ℓ ℓ' hκ hℓ => dat.tree inv mate κ ℓ ℓ' hκ hℓ
  host := dat.host_before inv
  host' := dat.host_after inv
  Rh_off := dat.Rh_off inv
  outer_off := dat.outer_off inv
  region := dat.region inv

/-- **The value is kept by the host visit** (for Theorem 14.10): the stack on the stem of `q` visits every
other leaf of the host, when the passages of the dual letters are the transposed passages. -/
theorem OState.value_visitHost (inv : StateInv Kt letters decs PM st) (dat : VisitData st pl)
    (mate : ∀ s : Bool, ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, Kt.pass s (x.1, !x.2) j i a b = Kt.pass s x i j b a)
    (hH : Kt.H.IsHadamard) (hn : (Kt.q : ℂ) ≠ 0)
    (ML : MagicBlocks Kt.dim letters Kt.q (Kt.pass false)) (MR : MagicBlocks Kt.dim letters Kt.q (Kt.pass true))
    (cube : WordCube Kt.dim Kt.q (Kt.pass false) (Kt.pass true) (stackWord pl.ps) (crossingEntry Kt.H)
      (crossingEntry Kt.H))
    (m₁ m₂ : ℕ) : st.value Kt m₁ m₂ = (st.visitHost pl).value Kt m₁ m₂ := by
  have old := onWord_stackWord (dat.stack_ok inv).1
  exact (dat.step inv fun s z hz => mate s z (old z hz)).value_eq hH hn ML MR old cube m₁ m₂

end Frames

end SymPlGH.Decision.Even.Open

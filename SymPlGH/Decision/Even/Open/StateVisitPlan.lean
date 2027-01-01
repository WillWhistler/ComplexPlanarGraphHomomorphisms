module

public import SymPlGH.Decision.Even.Open.StateVisitTree
public import SymPlGH.Decision.Even.Open.FreshNames

/-!
# The plan of a host visit exists

Theorem 14.10 (the transferred host visit is expanded down to its leaves by Lemma 14.7), on the open state: a
stack of strips on the stem of a corner `q` of a black face can visit the other leaves
of the face (`StateInv.exists_visit`). The face is listed from the edge after `q` (`OState.rotateHost`, by
`OState.withRecords`), so the edge ending at `q` comes last; the visits are the fringes of the face and its other
corners in host order (`OState.leavesOf`). The first visit enters at the first sides of the stack, the last leaves at
its second sides, and each gap between consecutive visits gets fresh names from a supply (`Supply.alloc_gaps`,
`sidesOfGaps`), placed dart by dart (`OState.exists_assign`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-! ### The sides of consecutive visits -/

/-- **The sides of consecutive visits**: the first enters at `x₀`, the last leaves at `yₙ`, and each gap `(y, x)`
holds the leaving side of a visit and the entering side of the next. -/
def sidesOfGaps : List ℕ → List ℕ → List (List ℕ × List ℕ) → List (List ℕ × List ℕ)
  | x₀, yₙ, [] => [(x₀, yₙ)]
  | x₀, yₙ, g :: gs => (x₀, g.1) :: sidesOfGaps g.2 yₙ gs

/-- There is one more side than gaps. -/
theorem length_sidesOfGaps : ∀ (x₀ yₙ : List ℕ) (gs : List (List ℕ × List ℕ)),
    (sidesOfGaps x₀ yₙ gs).length = gs.length + 1
  | _, _, [] => rfl
  | _, yₙ, g :: gs => by simp [sidesOfGaps, length_sidesOfGaps g.2 yₙ gs]

/-- The first side starts at `x₀`. -/
theorem head_sidesOfGaps (x₀ yₙ : List ℕ) (gs : List (List ℕ × List ℕ)) :
    (sidesOfGaps x₀ yₙ gs).head?.map Prod.fst = some x₀ := by
  cases gs <;> rfl

/-- The last side ends at `yₙ`. -/
theorem last_sidesOfGaps : ∀ (x₀ yₙ : List ℕ) (gs : List (List ℕ × List ℕ)),
    (sidesOfGaps x₀ yₙ gs).getLast?.map Prod.snd = some yₙ
  | _, _, [] => rfl
  | x₀, yₙ, g :: gs => by
      have ih := last_sidesOfGaps g.2 yₙ gs
      have hne : sidesOfGaps g.2 yₙ gs ≠ [] := by
        intro h
        have := length_sidesOfGaps g.2 yₙ gs
        rw [h] at this
        simp at this
      obtain ⟨s, ss, e⟩ := List.exists_cons_of_ne_nil hne
      simp only [sidesOfGaps, e, List.getLast?_cons_cons] at ih ⊢
      exact ih

/-- The legs of the sides of the gaps are the legs of the gaps. -/
theorem visitLegs_sidesOfGaps : ∀ (x₀ yₙ : List ℕ) (gs : List (List ℕ × List ℕ)),
    visitLegs ((sidesOfGaps x₀ yₙ gs).map fun xy => (xy.1.reverse, xy.2)) = gs.flatMap fun g => g.1 ++ g.2.reverse
  | _, _, [] => rfl
  | x₀, yₙ, g :: gs => by
      have ih := visitLegs_sidesOfGaps g.2 yₙ gs
      cases gs with
      | nil => simp [sidesOfGaps, visitLegs]
      | cons g' gs' =>
          simp only [sidesOfGaps, List.map_cons] at ih ⊢
          rw [show visitLegs ((x₀.reverse, g.1) :: (g.2.reverse, g'.1) ::
              List.map (fun xy => (xy.1.reverse, xy.2)) (sidesOfGaps g'.2 yₙ gs')) =
              g.1 ++ g.2.reverse ++ visitLegs ((g.2.reverse, g'.1) ::
                List.map (fun xy => (xy.1.reverse, xy.2)) (sidesOfGaps g'.2 yₙ gs')) from rfl, ih]
          simp [List.append_assoc]

/-- Every side starts at `x₀` or a gap end and ends at `yₙ` or a gap start. -/
theorem mem_sidesOfGaps : ∀ {x₀ yₙ : List ℕ} {gs : List (List ℕ × List ℕ)} {xy : List ℕ × List ℕ},
    xy ∈ sidesOfGaps x₀ yₙ gs → (xy.1 = x₀ ∨ ∃ g ∈ gs, xy.1 = g.2) ∧ (xy.2 = yₙ ∨ ∃ g ∈ gs, xy.2 = g.1)
  | _, _, [], xy, h => by
      simp only [sidesOfGaps, List.mem_singleton] at h
      subst h
      exact ⟨.inl rfl, .inl rfl⟩
  | x₀, yₙ, g :: gs, xy, h => by
      simp only [sidesOfGaps, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨.inl rfl, .inr ⟨g, List.mem_cons_self, rfl⟩⟩
      · obtain ⟨h1, h2⟩ := mem_sidesOfGaps h
        refine ⟨?_, ?_⟩
        · rcases h1 with h1 | ⟨g', hg', h1⟩
          · exact .inr ⟨g, List.mem_cons_self, h1⟩
          · exact .inr ⟨g', List.mem_cons_of_mem _ hg', h1⟩
        · rcases h2 with h2 | ⟨g', hg', h2⟩
          · exact .inl h2
          · exact .inr ⟨g', List.mem_cons_of_mem _ hg', h2⟩

/-- **Fresh names for the gaps of consecutive visits**: `k` gaps, each a leaving side with the letters of `W` and an
entering side with the letters of its dual, all distinct and outside `avoid`. -/
theorem Supply.alloc_gaps {f : ℕ → Letter} (hf : Supply f) (avoid : List ℕ) (W : Word) : ∀ k : ℕ,
    ∃ gs : List (List ℕ × List ℕ), gs.length = k ∧ (gs.flatMap fun g => g.1 ++ g.2).Nodup ∧
      (∀ n ∈ gs.flatMap (fun g => g.1 ++ g.2), n ∉ avoid) ∧
      ∀ g ∈ gs, g.1.map f = W ∧ g.2.map f = WordNode.dualWord W
  | 0 => ⟨[], rfl, List.nodup_nil, by simp, by simp⟩
  | k + 1 => by
      obtain ⟨gs, hlen, hnd, hav, hw⟩ := Supply.alloc_gaps hf avoid W k
      obtain ⟨y, hy, fy, my⟩ := hf.allocate avoid W _ hnd
      obtain ⟨x, hx, fx, mx⟩ := hf.allocate avoid (WordNode.dualWord W) _ hy
      refine ⟨gs ++ [(y, x)], by simp [hlen], ?_, ?_, ?_⟩
      · rw [List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]
        exact hx
      · intro n hn hna
        rw [List.flatMap_append, List.flatMap_singleton] at hn
        rcases List.mem_append.mp hn with hn | hn
        · exact hav n hn hna
        · rcases List.mem_append.mp hn with hn | hn
          · exact fy n hna hn
          · exact fx n hna hn
      · intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · exact hw g hg
        · rw [List.mem_singleton.mp hg]
          exact ⟨my, mx⟩

/-- The sides of a stack read the dual of its word and its word. -/
theorem stack_sides_read {ltr : ℕ → Letter} : ∀ {ps : StripStack}, StackRead ltr ps →
    (stackFirst ps).map ltr = WordNode.dualWord (stackWord ps) ∧ (stackSecond ps).map ltr = stackWord ps
  | [], _ => by simp [stackFirst, stackSecond, stackWord, WordNode.dualWord]
  | x :: ps, h => by
      have hx := h x List.mem_cons_self
      have ih := stack_sides_read (ps := ps) fun y hy => h y (List.mem_cons_of_mem _ hy)
      rw [stackFirst_cons, stackSecond_cons, stackWord_cons, List.map_append, List.map_append, hx.1, hx.2, ih.1,
        ih.2, WordNode.dualWord_append]
      exact ⟨rfl, rfl⟩

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### The visits placed dart by dart -/

/-- **The leaves of a run of the host other than the corner `q`**: along each edge its fringes, then the corner at its
end unless it is `q`. -/
def OState.leavesOf (st : OState D) (q : D) (L : List D) : List HLeaf :=
  L.flatMap fun e => fringeLeaves (st.fringes e) ++
    if st.S.right e = q then [] else [HLeaf.corner (st.cname (st.S.right e)) (st.C.shore (st.S.right e))]

/-- The visits along a run of the host read the sides only along the run. -/
theorem OState.visitList_congr (st : OState D) {L : List D} {fsd fsd' : D → List (List ℕ × List ℕ)}
    {csd csd' : D → Option (List ℕ × List ℕ)} (hf : ∀ e ∈ L, fsd e = fsd' e)
    (hc : ∀ e ∈ L, csd (st.S.right e) = csd' (st.S.right e)) :
    st.visitList L fsd csd = st.visitList L fsd' csd' := by
  unfold OState.visitList
  refine List.flatMap_congr fun e he => ?_
  unfold OState.visitGroup
  rw [hf e he, hc e he]

/-- **The sides placed dart by dart**: for distinct edges and sides as many as the leaves other than `q`, sides of the
fringes and corners whose visits read the given sides in host order. -/
theorem OState.exists_assign (st : OState D) (q : D) : ∀ (L : List D), L.Nodup →
    ∀ sd : List (List ℕ × List ℕ), sd.length = (st.leavesOf q L).length →
      ∃ (fsd : D → List (List ℕ × List ℕ)) (csd : D → Option (List ℕ × List ℕ)),
        (∀ e, e ∉ L → fsd e = []) ∧ (∀ e ∈ L, (fsd e).length = (st.fringes e).length) ∧
        (∀ d, (csd d).isSome = true → ∃ e ∈ L, st.S.right e = d ∧ d ≠ q) ∧
        (∀ e ∈ L, st.S.right e ≠ q → (csd (st.S.right e)).isSome = true) ∧
        (st.visitList L fsd csd).map Prod.snd = sd ∧ (st.visitList L fsd csd).map Prod.fst = st.leavesOf q L
  | [], _, sd, hsd => by
      have hsd' : sd = [] := List.eq_nil_of_length_eq_zero (by simpa [OState.leavesOf] using hsd)
      subst hsd'
      exact ⟨fun _ => [], fun _ => none, fun _ _ => rfl, fun e he => absurd he List.not_mem_nil,
        fun d hd => by simp at hd, fun e he => absurd he List.not_mem_nil, rfl, rfl⟩
  | e :: L, hnd, sd, hsd => by
      have hnd' := List.nodup_cons.mp hnd
      set k := (st.fringes e).length with hk
      set c := if st.S.right e = q then 0 else 1 with hc
      have hlen : (st.leavesOf q (e :: L)).length = k + c + (st.leavesOf q L).length := by
        simp only [OState.leavesOf, List.flatMap_cons, List.length_append, fringeLeaves, List.length_map]
        rw [hc]
        split_ifs <;> simp [hk]
      obtain ⟨fsd₀, csd₀, hoff, hflen, hcsome, hcis, hsnd, hfst⟩ :=
        OState.exists_assign st q L hnd'.2 (sd.drop (k + c)) (by rw [List.length_drop, hsd, hlen]; omega)
      refine ⟨Function.update fsd₀ e (sd.take k),
        if st.S.right e = q then csd₀ else Function.update csd₀ (st.S.right e) (sd.drop k).head?, ?_, ?_, ?_, ?_, ?_⟩
      · intro e' he'
        rw [Function.update_of_ne (fun h : e' = e => he' (by rw [h]; exact List.mem_cons_self))]
        exact hoff e' fun h => he' (List.mem_cons_of_mem _ h)
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · rw [Function.update_self, List.length_take, hsd, hlen]
          omega
        · rw [Function.update_of_ne (fun h : e' = e => hnd'.1 (h ▸ he')), hflen e' he']
      · intro d hd
        split_ifs at hd with hq
        · obtain ⟨e', he', h1, h2⟩ := hcsome d hd
          exact ⟨e', List.mem_cons_of_mem _ he', h1, h2⟩
        · by_cases hde : d = st.S.right e
          · exact ⟨e, List.mem_cons_self, hde.symm, fun h => hq (hde ▸ h)⟩
          · rw [Function.update_of_ne hde] at hd
            obtain ⟨e', he', h1, h2⟩ := hcsome d hd
            exact ⟨e', List.mem_cons_of_mem _ he', h1, h2⟩
      · intro e' he' hq'
        rcases List.mem_cons.mp he' with rfl | he'
        · rw [ite_eq_right hq', Function.update_self]
          have hlt : k < sd.length := by
            rw [hsd, hlen, hc, ite_eq_right hq']
            omega
          rw [List.head?_drop]
          exact Option.isSome_iff_exists.mpr ⟨sd[k], List.getElem?_eq_getElem hlt⟩
        · have hr : st.S.right e' ≠ st.S.right e := fun h => hnd'.1 (st.S.right.injective h ▸ he')
          split_ifs
          · exact hcis e' he' hq'
          · rw [Function.update_of_ne hr]
            exact hcis e' he' hq'
      · have hcong : st.visitList L (Function.update fsd₀ e (sd.take k))
            (if st.S.right e = q then csd₀ else Function.update csd₀ (st.S.right e) (sd.drop k).head?) =
            st.visitList L fsd₀ csd₀ := by
          refine st.visitList_congr (fun e' he' => Function.update_of_ne (fun h : e' = e => hnd'.1 (h ▸ he')) _ _)
            fun e' he' => ?_
          have hr : st.S.right e' ≠ st.S.right e := fun h => hnd'.1 (st.S.right.injective h ▸ he')
          split_ifs
          · rfl
          · exact Function.update_of_ne hr _ _
        have hsplit : st.visitList (e :: L) (Function.update fsd₀ e (sd.take k))
            (if st.S.right e = q then csd₀ else Function.update csd₀ (st.S.right e) (sd.drop k).head?) =
            st.visitGroup (Function.update fsd₀ e (sd.take k))
              (if st.S.right e = q then csd₀ else Function.update csd₀ (st.S.right e) (sd.drop k).head?) e ++
            st.visitList L fsd₀ csd₀ := by
          rw [← hcong]
          unfold OState.visitList
          rw [List.flatMap_cons]
        have hklen : k ≤ sd.length := by rw [hsd, hlen]; omega
        rw [hsplit]
        unfold OState.visitGroup
        rw [Function.update_self]
        by_cases hq : st.S.right e = q
        · rw [ite_eq_left hq]
          have hcq : csd₀ (st.S.right e) = none := by
            cases h : csd₀ (st.S.right e) with
            | none => rfl
            | some xy =>
                obtain ⟨e', -, -, h2⟩ := hcsome _ (by rw [h]; rfl)
                exact absurd hq h2
          rw [hcq]
          have hc0 : c = 0 := by rw [hc, ite_eq_left hq]
          refine ⟨?_, ?_⟩
          · simp only [Option.map_none, Option.toList_none, List.append_nil, List.map_append, hsnd]
            rw [List.map_snd_zip (by rw [List.length_take, fringeLeaves, List.length_map]; omega), hc0,
              Nat.add_zero, List.take_append_drop]
          · simp only [Option.map_none, Option.toList_none, List.append_nil, List.map_append, hfst]
            rw [List.map_fst_zip (by rw [List.length_take, fringeLeaves, List.length_map]; omega)]
            simp only [OState.leavesOf, List.flatMap_cons, hq, ↓reduceIte, List.append_nil]
        · rw [ite_eq_right hq, Function.update_self]
          have hc1 : c = 1 := by rw [hc, ite_eq_right hq]
          have hlt : k < sd.length := by rw [hsd, hlen]; omega
          rw [List.head?_drop, List.getElem?_eq_getElem hlt]
          refine ⟨?_, ?_⟩
          · simp only [Option.map_some, Option.toList_some, List.map_append, List.map_cons, List.map_nil, hsnd]
            rw [List.map_snd_zip (by rw [List.length_take, fringeLeaves, List.length_map]; omega), hc1]
            rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
          · simp only [Option.map_some, Option.toList_some, List.map_append, List.map_cons, List.map_nil, hfst]
            rw [List.map_fst_zip (by rw [List.length_take, fringeLeaves, List.length_map]; omega)]
            simp only [OState.leavesOf, List.flatMap_cons, hq, ↓reduceIte, List.append_assoc, List.cons_append]

/-! ### The host listed from the edge after `q` -/

namespace OState

variable (st : OState D)

/-- The black faces listed from the dart `x` (those holding it). -/
def hostFrom (x : D) : OState D :=
  st.withRecords st.verts (st.blacks.map fun L => L.rotate (turnTo x L)) (st.whites.map fun w => w.rotate st.deco 0)

end OState

section HostFrom

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) (x : D)

include inv in
/-- The state invariant holds at the state hosted from `x`. -/
theorem StateInv.hostFrom : StateInv Kt letters decs PM (st.hostFrom x) :=
  inv.withRecords (List.Perm.refl _) (turnTo x) (List.Perm.refl _) (fun _ => 0) (List.Perm.refl _)

/-- Listing the black faces from another dart keeps the value. -/
theorem OState.value_hostFrom (m₁ m₂ : ℕ) : (st.hostFrom x).value Kt m₁ m₂ = st.value Kt m₁ m₂ :=
  OState.value_withRecords _ Kt (List.Perm.refl _) (turnTo x) (List.Perm.refl _) (fun _ => 0) (List.Perm.refl _) m₁ m₂

/-- Listing the black faces from another dart keeps each mark read once by the outer region. -/
theorem OState.MarksOnce.hostFrom (h : st.MarksOnce) : (st.hostFrom x).MarksOnce :=
  h.of_eq rfl

/-- Listing the black faces from another dart keeps the tree pieces. -/
theorem OState.RootsFirst.hostFrom (h : st.RootsFirst) : (st.hostFrom x).RootsFirst :=
  h.of_subset fun _ ht => ht

end HostFrom

/-! ### The plan exists -/

section Exists

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}

/-- The stack on the stem of a corner reads its letters. -/
theorem StateInv.stackRead_of_record (inv : StateInv Kt letters decs PM st) {vQ : D} {dsQ : List D} {T₀ : CTree}
    {q : D} {ps : StripStack}
    (hrec : (⟨vQ, dsQ, T₀.substAt (st.cname q) (stackOn ps (.leaf (st.cname q)))⟩ : VRec D) ∈ st.verts)
    (hq : q ∈ dsQ) (hb : st.black q = true) : StackRead st.ltr ps := by
  obtain ⟨hwf, hword, -⟩ := inv.tree_ok _ hrec
  change (T₀.substAt (st.cname q) (stackOn ps (.leaf (st.cname q)))).WF (Kt.strand (st.C.shore vQ)) letters at hwf
  change (T₀.substAt (st.cname q) (stackOn ps (.leaf (st.cname q)))).word (Kt.strand (st.C.shore vQ)) =
    st.legWord (T₀.substAt (st.cname q) (stackOn ps (.leaf (st.cname q)))).legs at hword
  have hnr := (CTree.nodesRead_iff _ _ hwf).mp hword.symm
  have hk : st.cname q ∈ T₀.leaves := by
    have h1 : st.cname q ∈ (T₀.substAt (st.cname q) (stackOn ps (.leaf (st.cname q)))).leaves := by
      have hitems := inv.items _ hrec
      change (T₀.substAt (st.cname q) (stackOn ps (.leaf (st.cname q)))).items = (dsQ.map st.cornerItems).flatten
        at hitems
      rw [CTree.leaves_eq_items, hitems]
      refine List.mem_filterMap.mpr ⟨Sum.inr (st.cname q), List.mem_flatten.mpr
        ⟨st.cornerItems q, List.mem_map_of_mem hq, ?_⟩, rfl⟩
      unfold OState.cornerItems
      rw [ite_eq_left hb]
      exact List.mem_singleton_self _
    rwa [CTree.leaves_substAt_self _ _ (by rw [leaves_stackOn]; rfl) _] at h1
  exact ((nodesRead_stackOn _ _ _).mp (CTree.nodesRead_part_substAt _ _ _ T₀ hk hnr)).1

/-- **The plan of a host visit exists** (for Theorem 14.10): with the black faces listed from the dart after the
corner `q`, the stack on the stem of `q` visits the other leaves of the host, when the host has another leaf and the
letters have a supply of fresh names. -/
theorem StateInv.exists_visit (inv : StateInv Kt letters decs PM st) (hf : Supply st.ltr) {pre post : List (VRec D)}
    {vQ : D} {dsQ : List D} {T₀ : CTree} {q : D} {ps : StripStack} {L : List D}
    (hverts : st.verts = pre ++ ⟨vQ, dsQ, T₀.substAt (st.cname q) (stackOn ps (.leaf (st.cname q)))⟩ :: post)
    (hq : q ∈ dsQ) (hb : st.black q = true) (hs : st.C.shore q = true) (hL : L ∈ st.blacks)
    (hqL : st.S.left q ∈ L) (hne : ∃ e ∈ L, st.fringes e ≠ [] ∨ st.S.right e ≠ q) :
    ∃ (L' : List D) (fsd : D → List (List ℕ × List ℕ)) (csd : D → Option (List ℕ × List ℕ)),
      VisitData (st.hostFrom (st.S.left q)) ⟨pre, post, vQ, dsQ, T₀, q, ps, L', fsd, csd⟩ := by
  have hL' : L.rotate (turnTo (st.S.left q) L) ∈ (st.hostFrom (st.S.left q)).blacks := List.mem_map_of_mem hL
  have cyc : IsCycleList (facePerm st.S) (L.rotate (turnTo (st.S.left q) L)) :=
    (inv.records.blackCycle L hL).1.rotate _
  have hnd : (L.rotate (turnTo (st.S.left q) L)).Nodup := cyc.nodup
  have hlast : (L.rotate (turnTo (st.S.left q) L)).getLast? = some (st.S.right q) := by
    obtain ⟨rest, hrest⟩ := rotate_turnTo hqL
    rw [hrest] at cyc ⊢
    have h := cyc.apply_getLast
    have hφ : facePerm st.S (st.S.right q) = st.S.left q := by
      show st.S.left (st.S.right (st.S.right q)) = _
      rw [st.C.pairInvolutive]
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), (facePerm st.S).injective (h.trans hφ.symm)]
  have hread := inv.stackRead_of_record (vQ := vQ) (T₀ := T₀) (ps := ps) (by rw [hverts]; simp) hq hb
  obtain ⟨hSF, hSS⟩ := stack_sides_read hread
  have hm : 0 < (st.leavesOf q (L.rotate (turnTo (st.S.left q) L))).length := by
    obtain ⟨e, he, h⟩ := hne
    have he' : e ∈ L.rotate (turnTo (st.S.left q) L) := List.mem_rotate.mpr he
    refine List.length_pos_of_ne_nil fun h0 => ?_
    unfold OState.leavesOf at h0
    have h1 := List.flatMap_eq_nil_iff.mp h0 e he'
    rw [List.append_eq_nil_iff] at h1
    rcases h with h | h
    · exact h (List.map_eq_nil_iff.mp h1.1)
    · rw [ite_eq_right h] at h1
      exact List.cons_ne_nil _ _ h1.2
  obtain ⟨gs, hglen, hgnd, hgav, hgw⟩ :=
    hf.alloc_gaps st.legs (stackWord ps) ((st.leavesOf q (L.rotate (turnTo (st.S.left q) L))).length - 1)
  have hsd : (sidesOfGaps (stackFirst ps) (stackSecond ps) gs).length =
      (st.leavesOf q (L.rotate (turnTo (st.S.left q) L))).length := by
    rw [length_sidesOfGaps, hglen]
    omega
  obtain ⟨fsd, csd, hoff, hflen, hcsome, hcis, hsnd, hfst⟩ :=
    st.exists_assign q _ hnd (sidesOfGaps (stackFirst ps) (stackSecond ps) gs) hsd
  have hnames : visitLegs (visitNames (st.visitList (L.rotate (turnTo (st.S.left q) L)) fsd csd)) =
      gs.flatMap fun g => g.1 ++ g.2.reverse := by
    have e : visitNames (st.visitList (L.rotate (turnTo (st.S.left q) L)) fsd csd) =
        ((st.visitList (L.rotate (turnTo (st.S.left q) L)) fsd csd).map Prod.snd).map
          fun xy => (xy.1.reverse, xy.2) := by
      unfold visitNames
      rw [List.map_map]
      rfl
    rw [e, hsnd, visitLegs_sidesOfGaps]
  have hperm : (gs.flatMap fun g => g.1 ++ g.2.reverse).Perm (gs.flatMap fun g => g.1 ++ g.2) :=
    List.Perm.flatMap_left _ fun g _ => (List.reverse_perm g.2).append_left g.1
  refine ⟨L.rotate (turnTo (st.S.left q) L), fsd, csd, ?_⟩
  exact {
    verts := hverts
    memQ := hq
    blackQ := hb
    shoreQ := hs
    host := hL'
    last := hlast
    fsd_len := hflen
    fsd_off := hoff
    csd_some := by
      intro d
      constructor
      · intro h
        obtain ⟨e, he, rfl, hdq⟩ := hcsome d h
        exact ⟨cyc.apply_mem he, hdq⟩
      · rintro ⟨hl, hdq⟩
        change st.S.left d ∈ L.rotate (turnTo (st.S.left q) L) at hl
        change d ≠ q at hdq
        have he : st.S.right d ∈ L.rotate (turnTo (st.S.left q) L) := by
          have h := cyc.inv_apply_mem hl
          have e : (facePerm st.S)⁻¹ (st.S.left d) = st.S.right d := by
            rw [Equiv.Perm.inv_eq_iff_eq]
            show st.S.left d = st.S.left (st.S.right (st.S.right d))
            rw [st.C.pairInvolutive]
          rwa [e] at h
        have h := hcis (st.S.right d) he (by rw [st.C.pairInvolutive]; exact hdq)
        rwa [st.C.pairInvolutive] at h
    ne := by
      intro h
      change st.visitList (L.rotate (turnTo (st.S.left q) L)) fsd csd = [] at h
      have := congrArg List.length hfst
      rw [h] at this
      simp only [List.map_nil, List.length_nil] at this
      omega
    first := by
      have h := congrArg List.head? hsnd
      rw [List.head?_map] at h
      have h' := congrArg (Option.map Prod.fst) h
      rw [Option.map_map, head_sidesOfGaps] at h'
      exact h'
    final := by
      have h := congrArg List.getLast? hsnd
      rw [List.getLast?_map] at h
      have h' := congrArg (Option.map Prod.snd) h
      rw [Option.map_map, last_sidesOfGaps] at h'
      exact h'
    nodup := by
      show (visitLegs (visitNames (st.visitList (L.rotate (turnTo (st.S.left q) L)) fsd csd))).Nodup
      rw [hnames]
      exact hperm.nodup_iff.mpr hgnd
    fresh := by
      intro n hn hnl
      change n ∈ visitLegs (visitNames (st.visitList (L.rotate (turnTo (st.S.left q) L)) fsd csd)) at hn
      rw [hnames] at hn
      exact hgav n (hperm.subset hn) hnl
    sides := by
      intro h hh
      have hmem : h.2 ∈ sidesOfGaps (stackFirst ps) (stackSecond ps) gs := by
        rw [← hsnd]
        exact List.mem_map_of_mem hh
      obtain ⟨h1, h2⟩ := mem_sidesOfGaps hmem
      refine ⟨?_, ?_⟩
      · rcases h1 with h1 | ⟨g, hg, h1⟩
        · rw [h1]; exact hSF
        · rw [h1]; exact (hgw g hg).2
      · rcases h2 with h2 | ⟨g, hg, h2⟩
        · rw [h2]; exact hSS
        · rw [h2]; exact (hgw g hg).1 }

end Exists

end SymPlGH.Decision.Even.Open

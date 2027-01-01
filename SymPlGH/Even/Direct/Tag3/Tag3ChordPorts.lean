module

public import SymPlGH.Even.Direct.Tag3.Tag3Clear
public import SymPlGH.Even.Direct.NamesLinkedDecide

/-!
# The interior of a white bigon read as one chord

See Theorem 14.10. After
the clearing the white face of the bigon meets the physical material only at the outer `Y` ribbons `u` of the strip of
the deleted `P` and `w` of the strip of the deleted `Q`: a ribbon of an old node joined to `u` or `w` through old nodes
lies on that face, and a strip or a fringe leaf with a ribbon on that face belongs to a deleted corner with that ribbon
outside or to a surviving corner, whose stem is bare (`chord_noPhysical`). So the old nodes joined to `u` or `w`
(`bigonInterior`) have their own ribbons twice and `u`, `w` once (`bigonInterior_ports`), and every one of them is
joined to `u` or `w` through them (`bigonInterior_attached`).

* `bigonInterior`, `bigonIO`, `bigonInterior_ports`, `bigonInterior_attached`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The interior of a chord**: the old nodes with a ribbon joined to `u` or `w` through the old nodes. -/
def bigonInterior (old : List MacroVertex) (u w : ℕ) : List MacroVertex :=
  old.filter fun v => decide (∃ q ∈ v.2, NamesLinked old q.1 u ∨ NamesLinked old q.1 w)

/-- The internal ribbons of the interior, each once. -/
def bigonIO (O : List MacroVertex) (u w : ℕ) : List ℕ :=
  ((portList O).filter fun e => decide (e ≠ u ∧ e ≠ w)).dedup

/-- A node is in the bigon interior exactly when it is an old node with a port linked to `u` or `w`. -/
theorem mem_bigonInterior {old : List MacroVertex} {u w : ℕ} {v : MacroVertex} :
    v ∈ bigonInterior old u w ↔ v ∈ old ∧ ∃ q ∈ v.2, NamesLinked old q.1 u ∨ NamesLinked old q.1 w := by
  simp [bigonInterior]

/-- A port of the interior is joined to `u` or `w`. -/
theorem bigonInterior_linked {old : List MacroVertex} {u w : ℕ} {v : MacroVertex} (hv : v ∈ bigonInterior old u w)
    {p : ℕ × Bool} (hp : p ∈ v.2) : NamesLinked old p.1 u ∨ NamesLinked old p.1 w := by
  obtain ⟨hv', q, hq, hl⟩ := mem_bigonInterior.mp hv
  have step : NamesLinked old p.1 q.1 :=
    Relation.ReflTransGen.single ⟨v, hv', List.mem_map_of_mem hp, List.mem_map_of_mem hq⟩
  rcases hl with h | h
  · exact Or.inl (step.trans h)
  · exact Or.inr (step.trans h)

/-- The ports of the interior at a ribbon are all the old ports at that ribbon. -/
theorem bigonInterior_count {old : List MacroVertex} {u w e : ℕ}
    (h : ∀ v ∈ old, e ∈ v.2.map Prod.fst → v ∈ bigonInterior old u w) :
    (portList (bigonInterior old u w)).count e = (portList old).count e := by
  have key : ∀ (L : List MacroVertex), (∀ v ∈ L, e ∈ v.2.map Prod.fst → v ∈ bigonInterior old u w) →
      (portList (L.filter fun v => decide (∃ q ∈ v.2, NamesLinked old q.1 u ∨ NamesLinked old q.1 w))).count e =
        (portList L).count e := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons v L ih =>
        intro hL
        have ih' := ih fun v' hv' => hL v' (List.mem_cons_of_mem _ hv')
        by_cases hp : ∃ q ∈ v.2, NamesLinked old q.1 u ∨ NamesLinked old q.1 w
        · rw [List.filter_cons_of_pos (by simpa using hp)]
          simp only [portList, List.flatMap_cons, List.count_append] at ih' ⊢
          rw [ih']
        · rw [List.filter_cons_of_neg (by simpa using hp)]
          have zero : (v.2.map Prod.fst).count e = 0 := by
            refine List.count_eq_zero.mpr fun he => hp ?_
            exact (mem_bigonInterior.mp (hL v List.mem_cons_self he)).2
          simp only [portList, List.flatMap_cons, List.count_append, zero, Nat.zero_add] at ih' ⊢
          exact ih'
  exact key old h

/-- **Every node of the interior is joined to `u` or `w` through the interior.** -/
theorem bigonInterior_attached (old : List MacroVertex) (u w : ℕ) :
    ∀ v ∈ bigonInterior old u w, ∃ q ∈ v.2,
      NamesLinked (bigonInterior old u w) u q.1 ∨ NamesLinked (bigonInterior old u w) w q.1 := by
  -- names joined to `u` through the old nodes are joined through the interior
  have lift : ∀ a n, (a = u ∨ a = w) → NamesLinked old a n → NamesLinked (bigonInterior old u w) a n := by
    intro a n ha h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail hab hstep ih =>
        rename_i b c
        obtain ⟨v, hv, h1, h2⟩ := hstep
        have vin : v ∈ bigonInterior old u w := by
          refine mem_bigonInterior.mpr ⟨hv, ?_⟩
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
          refine ⟨q, hq, ?_⟩
          rcases ha with rfl | rfl
          · exact Or.inl (NamesLinked.symm hab)
          · exact Or.inr (NamesLinked.symm hab)
        exact ih.tail ⟨v, vin, h1, h2⟩
  intro v hv
  obtain ⟨-, q, hq, hl⟩ := mem_bigonInterior.mp hv
  refine ⟨q, hq, ?_⟩
  rcases hl with h | h
  · exact Or.inl (lift u q.1 (Or.inl rfl) (NamesLinked.symm h))
  · exact Or.inr (lift w q.1 (Or.inr rfl) (NamesLinked.symm h))

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

set_option maxHeartbeats 1600000 in
/-- **The interior of a white bigon read as one chord** (Theorem 14.10): when the stems of the
deleted corners are one strip
each, with outer `Y` ribbons `u` and `w`, the stems of the surviving corners are bare, the deleted corners have no fringe
leaf, and `u`, `w` reach old nodes, the old nodes joined to `u` or `w` have their own ribbons twice and `u`, `w` once. -/
theorem bigonInterior_ports (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (rf : ℕ → ℕ) (W : WrittenData T M m hostIn legs physical old root stem fringe)
    (F : StemFaces T M m old stem fringe rf) {d : ℕ} (bg : M.WhiteBigonAt d) {e₁ u w e₃ : ℕ}
    (stemP : stem (M.bigonP d) = [(e₁, u, legName (M.name (M.bigonP d)), true)])
    (stemQ : stem (M.bigonQ d) = [(w, e₃, legName (M.name (M.bigonQ d)), false)])
    (bareP : stem (M.face (M.bigonQ d)) = []) (bareQ : stem (M.face (M.bigonP d)) = [])
    (fringeP : fringe (M.bigonP d) = []) (fringeQ : fringe (M.bigonQ d) = [])
    (ju : ∃ v ∈ old, u ∈ v.2.map Prod.fst) (jw : ∃ v ∈ old, w ∈ v.2.map Prod.fst) (uw : u ≠ w) :
    (portList (bigonInterior old u w)).Perm
      (bigonIO (bigonInterior old u w) u w ++ (bigonIO (bigonInterior old u w) u w ++ [u, w])) := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨elt, -, fe, pd, rd, pe, re, -, -, -, -, fp₁, fp₂⟩ := bg.facts col
  obtain ⟨⟨pDB, qDB, -, -⟩, -, -, -⟩ := bg.byShore col sh
  set pD := M.bigonP d with hpD
  set qD := M.bigonQ d with hqD
  set S : ℕ → Prop := fun x => x = d ∨ x = M.face d with hS
  -- the white face of the bigon
  have orbit : ∀ x, S x → ∀ n, S (M.face^[n] x) := by
    intro x hx n
    induction n with
    | zero => exact hx
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with h | h
        · rw [h]; exact Or.inr rfl
        · rw [h, fe]; exact Or.inl rfl
  have inS : ∀ a b, S a → M.SameFace a b → S b := by
    rintro a b ha ⟨n, rfl⟩; exact orbit a ha n
  have Slt : ∀ x, S x → x < M.count := by
    rintro x (rfl | rfl)
    · exact bg.lt
    · exact elt
  have back : ∀ a b, a < M.count → S b → M.SameFace a b → S a := fun a b ha hb hab =>
    inS b a hb (hab.symm col ha)
  have byShore : (pD = M.pair d ∧ qD = M.pair (M.face d)) ∨ (pD = M.pair (M.face d) ∧ qD = M.pair d) := by
    by_cases hs : M.shore (M.pair d)
    · right; simp [hpD, hqD, LiveMap.bigonP, LiveMap.bigonQ, hs]
    · left; simp [hpD, hqD, LiveMap.bigonP, LiveMap.bigonQ, hs]
  have SpD : S (M.pair pD) := by
    rcases byShore with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
    · exact Or.inl (col.pairPair d bg.lt)
    · exact Or.inr (col.pairPair _ elt)
  have SqD : S (M.pair qD) := by
    rcases byShore with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2]
    · exact Or.inr (col.pairPair _ elt)
    · exact Or.inl (col.pairPair d bg.lt)
  have ofPair : ∀ k ∈ M.blackDarts, S (M.pair k) → k = pD ∨ k = qD := by
    intro k hk hS'
    have klt := ((M.mem_blackDarts k).mp hk).1
    have hk' : k = M.pair (M.pair k) := (col.pairPair k klt).symm
    rcases hS' with h | h <;> rw [h] at hk' <;> rcases byShore with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (hk'.trans h1.symm)
    · exact Or.inr (hk'.trans h2.symm)
    · exact Or.inr (hk'.trans h2.symm)
    · exact Or.inl (hk'.trans h1.symm)
  have ofRotBefore : ∀ k ∈ M.blackDarts, S (M.rotBefore k) → k = M.face pD ∨ k = M.face qD := by
    intro k hk hS'
    have klt := ((M.mem_blackDarts k).mp hk).1
    have hk' : k = M.rot (M.rotBefore k) := (col.rot_rotBefore k klt).2.symm
    rcases hS' with h | h <;> rw [h] at hk' <;> rcases byShore with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (by rw [hk', h1, fp₁])
    · exact Or.inr (by rw [hk', h2, fp₁])
    · exact Or.inr (by rw [hk', h2, fp₂])
    · exact Or.inl (by rw [hk', h1, fp₂])
  -- the outer ribbons of the two strips lie on the face of the bigon
  have pDlink : (e₁, u, legName (M.name pD), true) ∈ stem pD := by rw [stemP]; exact List.mem_singleton_self _
  have qDlink : (w, e₃, legName (M.name qD), false) ∈ stem qD := by rw [stemQ]; exact List.mem_singleton_self _
  have Su : S (rf u) := by
    obtain ⟨a, -⟩ := F.anchor col pDB pDlink
    exact inS _ _ SpD a
  have Sw : S (rf w) := by
    obtain ⟨a, -⟩ := F.anchor col qDB qDlink
    exact inS _ _ SqD a
  -- a ribbon joined to `u` or `w` through old nodes lies on the face of the bigon
  have linkedS : ∀ x, NamesLinked old x u ∨ NamesLinked old x w → S (rf x) := by
    have go : ∀ x y, S (rf y) → NamesLinked old x y → S (rf x) := by
      intro x y hy h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact hy
      | head hstep _ ih =>
          obtain ⟨v, hv, h1, h2⟩ := hstep
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
          obtain ⟨p', hp', e'⟩ := List.mem_map.mp h2
          have sf := F.olds v hv p' hp' p hp
          rw [e'] at sf
          exact inS _ _ ih sf
    rintro x (h | h)
    · exact go x u Su h
    · exact go x w Sw h
  -- no strip or fringe leaf but the two strips has a ribbon on the face of the bigon
  have noPhys : ∀ e, S (rf e) → e ≠ u → e ≠ w → (M.blackDarts.flatMap (shapeOld stem fringe)).count e = 0 := by
    intro e hSe eu ew
    refine List.count_eq_zero.mpr fun hO => ?_
    obtain ⟨k, hk, hk'⟩ := List.mem_flatMap.mp hO
    have klt := ((M.mem_blackDarts k).mp hk).1
    have plt := col.pairLt k klt
    have blt := (col.rot_rotBefore k klt).1
    rcases List.mem_append.mp hk' with hy | hl
    · obtain ⟨l, hl, hel⟩ := List.mem_flatMap.mp hy
      obtain ⟨ao, ai⟩ := F.anchor col hk hl
      have outer_or_inner : e = (if l.2.2.2 then l.2.1 else l.1) ∨ e = (if l.2.2.2 then l.1 else l.2.1) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hel
        cases h : l.2.2.2 <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;> tauto
      rcases outer_or_inner with ho | hi'
      · rw [← ho] at ao
        rcases ofPair k hk (back _ _ plt hSe ao) with rfl | rfl
        · rw [stemP] at hl
          simp only [List.mem_singleton] at hl
          subst hl
          exact eu (by simpa using ho)
        · rw [stemQ] at hl
          simp only [List.mem_singleton] at hl
          subst hl
          exact ew (by simpa using ho)
      · rw [← hi'] at ai
        rcases ofRotBefore k hk (back _ _ blt hSe ai) with rfl | rfl
        · rw [bareQ] at hl; exact absurd hl List.not_mem_nil
        · rw [bareP] at hl; exact absurd hl List.not_mem_nil
    · obtain ⟨f, hf, hef⟩ := List.mem_flatMap.mp hl
      obtain ⟨a₁, a₂⟩ := F.leaves k hk f hf
      have sf : M.SameFace (M.pair k) (rf e) := by
        simp only [leafOld, List.mem_cons, List.mem_flatMap] at hef
        rcases hef with rfl | ⟨l, hl', he'⟩
        · exact a₁
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
          rcases he' with rfl | rfl
          · exact (a₂ l hl').1
          · exact (a₂ l hl').2
      rcases ofPair k hk (back _ _ plt hSe sf) with rfl | rfl
      · rw [fringeP] at hf; exact absurd hf List.not_mem_nil
      · rw [fringeQ] at hf; exact absurd hf List.not_mem_nil
  -- the counts of the ports
  set O := bigonInterior old u w with hO
  have oldIn : ∀ v ∈ old, v ∈ m.2.2 := fun v hv => W.nodes.symm.subset (List.mem_append_right _ hv)
  have split : ∀ e, (portList m.2.2).count e =
      (portList (M.corners T.L hostIn ++ M.copies T.L legs ++ physical)).count e + (portList old).count e := by
    intro e
    have := (W.nodes.flatMap_right fun v => v.2.map Prod.fst).count_eq e
    simp only [portList, List.map_nil, List.append_nil, List.flatMap_append, List.count_append] at this ⊢
    rw [show (m.2.2.flatMap fun v => v.2.map Prod.fst) = portList m.2.2 from rfl] at this
    simp only [portList] at this
    omega
  have shape := shape_ports T M hostIn legs physical root stem fringe col W.phys W.ends W.copyLegs W.paths
  have two : ∀ e ∈ m.2.1.map Prod.fst, (portList m.2.2).count e = 2 := fun e he => W.wf.twice e he
  have allIn : ∀ e, (NamesLinked old e u ∨ NamesLinked old e w) → ∀ v ∈ old, e ∈ v.2.map Prod.fst → v ∈ O := by
    intro e he v hv hev
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hev
    exact mem_bigonInterior.mpr ⟨hv, p, hp, he⟩
  have uIn : u ∈ portList O := by
    obtain ⟨v, hv, hu⟩ := ju
    rw [portList]
    exact List.mem_flatMap.mpr ⟨v, allIn u (Or.inl Relation.ReflTransGen.refl) v hv hu, hu⟩
  have wIn : w ∈ portList O := by
    obtain ⟨v, hv, hw⟩ := jw
    rw [portList]
    exact List.mem_flatMap.mpr ⟨v, allIn w (Or.inr Relation.ReflTransGen.refl) v hv hw, hw⟩
  have uName : u ∈ m.2.1.map Prod.fst := by
    obtain ⟨v, hv, hu⟩ := ju
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
    exact W.wf.ports v (oldIn v hv) p hp
  have wName : w ∈ m.2.1.map Prod.fst := by
    obtain ⟨v, hv, hw⟩ := jw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    exact W.wf.ports v (oldIn v hv) p hp
  have physU : 0 < (M.blackDarts.flatMap (shapeOld stem fringe)).count u :=
    List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨pD, pDB, List.mem_append_left _ (by rw [stemP]; simp [chainYs])⟩)
  have physW : 0 < (M.blackDarts.flatMap (shapeOld stem fringe)).count w :=
    List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨qD, qDB, List.mem_append_left _ (by rw [stemQ]; simp [chainYs])⟩)
  have oldU : 0 < (portList old).count u := by
    obtain ⟨v, hv, hu⟩ := ju
    exact List.count_pos_iff.mpr (by rw [portList]; exact List.mem_flatMap.mpr ⟨v, hv, hu⟩)
  have oldW : 0 < (portList old).count w := by
    obtain ⟨v, hv, hw⟩ := jw
    exact List.count_pos_iff.mpr (by rw [portList]; exact List.mem_flatMap.mpr ⟨v, hv, hw⟩)
  have cntU : (portList O).count u = 1 := by
    rw [bigonInterior_count (allIn u (Or.inl Relation.ReflTransGen.refl))]
    have t := two u uName
    rw [split, shape] at t
    omega
  have cntW : (portList O).count w = 1 := by
    rw [bigonInterior_count (allIn w (Or.inr Relation.ReflTransGen.refl))]
    have t := two w wName
    rw [split, shape] at t
    omega
  have cntIn : ∀ e ∈ portList O, e ≠ u → e ≠ w → (portList O).count e = 2 := by
    intro e he eu ew
    rw [portList] at he
    obtain ⟨v, hv, hev⟩ := List.mem_flatMap.mp he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hev
    have lk := bigonInterior_linked hv hp
    have vold := (mem_bigonInterior.mp hv).1
    have eName := W.wf.ports v (oldIn v vold) p hp
    have z := noPhys p.1 (linkedS p.1 lk) eu ew
    have pos : 0 < (portList old).count p.1 :=
      List.count_pos_iff.mpr (by rw [portList]; exact List.mem_flatMap.mpr ⟨v, vold, List.mem_map_of_mem hp⟩)
    rw [bigonInterior_count (allIn p.1 lk)]
    have t := two p.1 eName
    rw [split, shape] at t
    omega
  rw [List.perm_iff_count]
  intro e
  simp only [List.count_append, bigonIO, List.count_dedup, List.mem_filter, decide_eq_true_eq, List.count_cons,
    List.count_nil]
  by_cases he : e ∈ portList O
  · by_cases eu : e = u
    · subst eu
      simp [cntU, uw, Ne.symm uw, he]
    · by_cases ew : e = w
      · subst ew
        simp [cntW, uw, Ne.symm uw, he]
      · simp only [he, eu, ew, ne_eq, not_false_eq_true, and_self, ↓reduceIte, beq_iff_eq]
        rw [cntIn e he eu ew]
        simp [Ne.symm eu, Ne.symm ew]
  · have eu : e ≠ u := fun h => he (h ▸ uIn)
    have ew : e ≠ w := fun h => he (h ▸ wIn)
    simp [he, List.count_eq_zero.mpr he, Ne.symm eu, Ne.symm ew]

end ReplayTable

end SymPlGH.Record.Direct

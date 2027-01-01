module

public import SymPlGH.Even.Direct.CircleCutsClasses

/-!
# The circles closed by a cap of the normal form

Lemma 14.23 (the cap of the two ends of a ribbon at adjacent ports) and
Lemma 14.34.

A chain of strands of the first arm of a composite from a place of its middle word either reaches a place of the middle
word through middle places joined in the arms, or meets a place joined to the outside (`Expr.midRel_of_eqvGen_left`).
For the cap of a block of the target of a map (`capAtE`), the places off the block are joined to the outside by the
identities beside the cap (`Expr.midOpen_capAtE`), and a place of the block is joined to its partner by the cap. So a
closed class of the middle word of a cap is joined, through the map and the cap, only to places of the block
(`Expr.midRel_of_capChain`).

At a node of the fusion, the cap of the two ends of a ribbon closes as many circles as there are slots of the ribbon,
one for each closed class, such that no two of them and no slot off the ribbon are joined through the node and the
ribbon (`cutCount_capNFPay_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **A property kept along each link in both directions is kept along chains.** -/
theorem eqvGen_iff_of_step {α : Type} {R : α → α → Prop} {P : α → Prop} (hP : ∀ a b, R a b → (P a ↔ P b))
    {x y : α} (h : Relation.EqvGen R x y) : P x ↔ P y := by
  induction h with
  | rel a b hab => exact hP a b hab
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A partial map defined on every member of a list keeps its length. -/
theorem length_filterMap_of_isSome {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).isSome) → (l.filterMap f).length = l.length
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self)
    rw [List.filterMap_cons, hb, List.length_cons, List.length_cons,
      length_filterMap_of_isSome fun x hx => h x (List.mem_cons_of_mem _ hx)]

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

variable {ws listOne tsrc}

/-- **A chain of strands of the first arm from a middle place** reaches a middle place through middle places joined
in the arms, or meets a middle place joined to the outside. -/
theorem midRel_of_eqvGen_left {f g : SymPlGH.Record.Direct.Expr} {k : ℕ} (hk : k < tgtLen ws f) {b : Bool × ℕ}
    (h : Relation.EqvGen (Conn ws listOne tsrc f) (true, k) b) :
    (∃ k', Relation.EqvGen (MidRel ws listOne tsrc f g) k k' ∧ MidOpen ws listOne tsrc f g k') ∨
      ∃ k', b = (true, k') ∧ k' < tgtLen ws f ∧ Relation.EqvGen (MidRel ws listOne tsrc f g) k k' := by
  let Q : Bool × ℕ → Prop := fun x =>
    (∃ k', Relation.EqvGen (MidRel ws listOne tsrc f g) k k' ∧ MidOpen ws listOne tsrc f g k') ∨
      ∃ k', x = (true, k') ∧ k' < tgtLen ws f ∧ Relation.EqvGen (MidRel ws listOne tsrc f g) k k'
  have step : ∀ x y, Conn ws listOne tsrc f x y → Q x → Q y := by
    intro x y hxy hx
    rcases hx with hx | ⟨k', rfl, hk', hkk'⟩
    · exact Or.inl hx
    · rcases conn_inPlace ws listOne tsrc f hxy with rfl | ⟨-, hy⟩
      · exact Or.inr ⟨k', rfl, hk', hkk'⟩
      · obtain ⟨β, j⟩ := y
        cases β
        · exact Or.inl ⟨k', hkk', Or.inl ⟨j, hxy⟩⟩
        · have hj : j < tgtLen ws f := by simpa [InPlace] using hy
          exact Or.inr ⟨j, rfl, hj, Relation.EqvGen.trans _ _ _ hkk'
            (Relation.EqvGen.rel _ _ ⟨hk', hj, Or.inl hxy⟩)⟩
  have key := eqvGen_iff_of_step (P := Q)
    (fun x y hxy => ⟨step x y hxy, step y x (conn_symm ws listOne tsrc f hxy)⟩) h
  exact key.mp (Or.inr ⟨k, rfl, hk, Relation.EqvGen.refl _⟩)

variable (ws listOne tsrc) in
/-- **The places of the target of a map off a capped block are joined to the outside** by the identities beside the
cap. -/
theorem midOpen_capAtE {e₀ a' : ℕ} {ls rs : List ℕ} {J : SymPlGH.Record.Direct.Expr} (empty : ws.word e₀ = [])
    {n : ℕ} (ha' : (ws.word a').length = n) {k : ℕ}
    (hk : k < (ls.flatMap ws.word).length + 2 * n + (rs.flatMap ws.word).length)
    (hout : k < (ls.flatMap ws.word).length ∨ (ls.flatMap ws.word).length + 2 * n ≤ k) :
    MidOpen ws listOne tsrc J (.tensor (idsE e₀ ls) (.tensor (.cap a') (idsE e₀ rs))) k := by
  refine Or.inr ?_
  rcases hout with hout | hout
  · exact ⟨k, Or.inl (conn_idsE ws listOne tsrc e₀ empty ls hout)⟩
  · refine ⟨k - 2 * n, Or.inr ⟨(false, k - (ls.flatMap ws.word).length),
      (true, k - (ls.flatMap ws.word).length - 2 * n), Or.inr ⟨(false, k - (ls.flatMap ws.word).length - 2 * n),
        (true, k - (ls.flatMap ws.word).length - 2 * n), conn_idsE ws listOne tsrc e₀ empty rs (by omega), ?_, ?_⟩,
      ?_, ?_⟩⟩
    · rw [shiftPlace_false]
      simp only [srcLen, ha']
      congr 1
      omega
    · rw [shiftPlace_true]
      simp only [tgtLen, Nat.add_zero]
    · rw [shiftPlace_false, srcLen_idsE ws e₀ empty]
      congr 1
      omega
    · rw [shiftPlace_true, tgtLen_idsE ws e₀ empty]
      congr 1
      omega

variable (ws listOne tsrc) in
/-- **Two places of a capped block joined by the cap are joined in the middle word.** -/
theorem conn_capLayer_pair {e₀ a' : ℕ} {ls rs : List ℕ} (empty : ws.word e₀ = []) {n : ℕ}
    (ha' : (ws.word a').length = n) {u v : ℕ} (h : CapBlockPair (ls.flatMap ws.word).length n u v) :
    Conn ws listOne tsrc (.tensor (idsE e₀ ls) (.tensor (.cap a') (idsE e₀ rs))) (false, u) (false, v) := by
  obtain ⟨h₁, h₂, rfl⟩ := h
  have hc := conn_cap ws listOne tsrc (w := a') (i := u - (ls.flatMap ws.word).length) (by omega)
  rw [ha'] at hc
  refine Or.inr ⟨(false, u - (ls.flatMap ws.word).length),
    (false, 2 * n - 1 - (u - (ls.flatMap ws.word).length)), Or.inl hc, ?_, ?_⟩
  · rw [shiftPlace_false, srcLen_idsE ws e₀ empty]
    congr 1
    omega
  · rw [shiftPlace_false, srcLen_idsE ws e₀ empty]
    congr 1
    omega

variable (ws listOne tsrc) in
/-- **A closed class of the middle word of a cap is joined only to middle places of its class** (Section 14): a chain
through the map and the cap from a place of a closed class stays in the class. -/
theorem midRel_of_capChain {e₀ a' : ℕ} {ls rs : List ℕ} {J : SymPlGH.Record.Direct.Expr} (empty : ws.word e₀ = [])
    {n : ℕ} (ha' : (ws.word a').length = n)
    (hlen : tgtLen ws J = (ls.flatMap ws.word).length + 2 * n + (rs.flatMap ws.word).length) {k : ℕ}
    (hk : k < tgtLen ws J)
    (hcl : ∀ k', Relation.EqvGen (MidRel ws listOne tsrc J (.tensor (idsE e₀ ls) (.tensor (.cap a') (idsE e₀ rs))))
      k k' → ¬ MidOpen ws listOne tsrc J (.tensor (idsE e₀ ls) (.tensor (.cap a') (idsE e₀ rs))) k')
    {v : ℕ} (h : Relation.EqvGen (fun u v => Relation.EqvGen (Conn ws listOne tsrc J) (true, u) (true, v) ∨
      CapBlockPair (ls.flatMap ws.word).length n u v) k v) :
    v < tgtLen ws J ∧
      Relation.EqvGen (MidRel ws listOne tsrc J (.tensor (idsE e₀ ls) (.tensor (.cap a') (idsE e₀ rs)))) k v := by
  set G : SymPlGH.Record.Direct.Expr := .tensor (idsE e₀ ls) (.tensor (.cap a') (idsE e₀ rs)) with hG
  let P : ℕ → Prop := fun u => u < tgtLen ws J ∧ Relation.EqvGen (MidRel ws listOne tsrc J G) k u
  have viaConn : ∀ u v, Relation.EqvGen (Conn ws listOne tsrc J) (true, u) (true, v) → P u → P v := by
    intro u v huv hu
    rcases midRel_of_eqvGen_left (g := G) hu.1 huv with ⟨u', hu', hop⟩ | ⟨v', e, hv', huv'⟩
    · exact absurd hop (hcl u' (Relation.EqvGen.trans _ _ _ hu.2 hu'))
    · obtain rfl : v = v' := (Prod.mk.inj e).2
      exact ⟨hv', Relation.EqvGen.trans _ _ _ hu.2 huv'⟩
  have viaCap : ∀ u v, CapBlockPair (ls.flatMap ws.word).length n u v →
      MidRel ws listOne tsrc J G u v := by
    intro u v huv
    obtain ⟨h₁, h₂, h₃⟩ := huv
    exact ⟨by omega, by omega, Or.inr (conn_capLayer_pair ws listOne tsrc empty ha' ⟨h₁, h₂, h₃⟩)⟩
  have key := eqvGen_iff_of_step (P := P) (fun u v huv => by
    rcases huv with huv | huv
    · exact ⟨viaConn u v huv, viaConn v u (Relation.EqvGen.symm _ _ huv)⟩
    · have hm := viaCap u v huv
      exact ⟨fun hu => ⟨hm.2.1, Relation.EqvGen.trans _ _ _ hu.2 (Relation.EqvGen.rel _ _ hm)⟩,
        fun hv => ⟨hm.1, Relation.EqvGen.trans _ _ _ hv.2 (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hm))⟩⟩)
    h
  exact key.mp ⟨hk, Relation.EqvGen.refl _⟩

end Expr

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) {F : FuseAddrs}
  {ws : WordProgram} {pa : ℕ × Bool → ℕ} (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
  (rail : Letter → Bool) {word : ℕ → Word} {cross : List ℕ} {es : List ℕ} {S : ℕ × ℕ × ℕ → Prop}

/-- **The cap of the two ends of a ribbon at adjacent ports closes one circle per closed class**
(Section 14): the capped node has at most the circle cuts of the node and one for each slot of a list of slots of the
node, no two of them and no slot off the ribbon joined through the node and the ribbon. -/
theorem cutCount_capNFPay_le (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (hF : F.Below ws.length) (hpa : ∀ q, pa q < ws.length) {L R : List (ℕ × Bool)} {q : ℕ × Bool}
    (hrow : ∀ r ∈ L ++ q :: (q.1, !q.2) :: R, r.1 ∈ es) (nd : (L ++ q :: (q.1, !q.2) :: R).Nodup)
    {pay : NFPay K} {V : (ℕ → List ℕ) → K} (h : T.NFRep X ws pa word S (L ++ q :: (q.1, !q.2) :: R) pay V)
    (hw : pay.map.Within ws.length) :
    ∃ cs : List ((ℕ × Bool) × ℕ), cs.Nodup ∧ (∀ c ∈ cs, c ∈ fuseRowSlots word (L ++ q :: (q.1, !q.2) :: R)) ∧
      (∀ c ∈ cs, ∀ b ∈ fuseRowSlots word (L ++ R), ¬ Relation.EqvGen (fun c d =>
        NFConn ws listOne tsrc word (L ++ q :: (q.1, !q.2) :: R, pay) c d ∨ RibbonEdge word q.1 c d) c b) ∧
      (∀ c ∈ cs, ∀ c' ∈ cs, Relation.EqvGen (fun c d =>
        NFConn ws listOne tsrc word (L ++ q :: (q.1, !q.2) :: R, pay) c d ∨ RibbonEdge word q.1 c d) c c' →
          c = c') ∧
      Expr.cutCount ws listOne tsrc rail (capNFPay F pa (q.1, !q.2) L R pay).map ≤
        Expr.cutCount ws listOne tsrc rail pay.map + cs.length := by
  classical
  set row := L ++ q :: (q.1, !q.2) :: R with hrowDef
  set S₀ := fuseRowSlots word row with hS
  set S' := fuseRowSlots word (L ++ R) with hS'
  set l := (fuseRowSlots word L).length with hl
  set n := (word q.1).length with hn
  set J := pay.map with hJ
  set G : SymPlGH.Record.Direct.Expr := .tensor (idsE F.e₀ (L.map pa))
    (.tensor (.cap (pa (q.1, !q.2))) (idsE F.e₀ (R.map pa))) with hG
  have hSnd : S₀.Nodup := nodup_fuseRowSlots word nd
  have hSe : S₀ = fuseRowSlots word L ++ (fuseSlots word q ++ (fuseSlots word (q.1, !q.2) ++
      fuseRowSlots word R)) := by
    rw [hS, hrowDef, fuseRowSlots_append, fuseRowSlots_cons, fuseRowSlots_cons]
  have hS'e : S' = fuseRowSlots word L ++ fuseRowSlots word R := by rw [hS', fuseRowSlots_append]
  have hq₁ : (fuseSlots word q).length = n := length_fuseSlots word q
  have hq₂ : (fuseSlots word (q.1, !q.2)).length = n := length_fuseSlots word _
  have hS'nd : S'.Nodup := nodup_fuseRowSlots word (by
    have := nd
    rw [List.nodup_append, List.nodup_cons, List.nodup_cons] at this
    exact List.nodup_append.mpr ⟨this.1, this.2.1.2.2, fun x hx y hy => this.2.2 x hx y
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))⟩)
  -- the words of the row
  have hwd : ∀ r ∈ row, ws.word (pa r) = portWord word r := fun r hr => pf.word r.1 (hrow r hr) r.2
  have hls : ((L.map pa).flatMap ws.word).length = l :=
    length_flatMap_pa_eq_slots fun r hr => hwd r (List.mem_append_left _ hr)
  have hrs : ((R.map pa).flatMap ws.word).length = (fuseRowSlots word R).length :=
    length_flatMap_pa_eq_slots fun r hr => hwd r (by simp [hrowDef, hr])
  have ha' : (ws.word (pa (q.1, !q.2))).length = n := by
    rw [hwd _ (by simp [hrowDef]), length_portWord]
  -- the map and the capped node
  have avoid : ∀ r ∈ L ++ R, r.1 ≠ q.1 := by
    intro r hr e
    rcases ends_eq e with rfl | rfl
    · have := nd
      rw [List.nodup_append] at this
      rcases List.mem_append.mp hr with hr | hr
      · exact this.2.2 _ hr _ List.mem_cons_self rfl
      · exact (List.nodup_cons.mp this.2.1).1 (List.mem_cons_of_mem _ hr)
    · have := nd
      rw [List.nodup_append] at this
      have hm : Direct.mate q = (q.1, !q.2) := rfl
      rcases List.mem_append.mp hr with hr | hr
      · exact this.2.2 _ hr _ (by rw [hm]; simp) rfl
      · exact (List.nodup_cons.mp (List.nodup_cons.mp this.2.1).2).1 (by rw [← hm]; exact hr)
  obtain ⟨G', hN', -⟩ := NFRep.cap X fits pf hrow avoid h
  obtain ⟨G₀, hN, -⟩ := h
  have hlenJ : Expr.tgtLen ws J = S₀.length := tgtLen_eq_slots hN.1.2.1 hwd
  have hlenS : S₀.length = l + 2 * n + (fuseRowSlots word R).length := by
    rw [hSe]; simp only [List.length_append, hq₁, hq₂]; omega
  have hlenJ' : Expr.tgtLen ws J = ((L.map pa).flatMap ws.word).length + 2 * n +
      ((R.map pa).flatMap ws.word).length := by rw [hlenJ, hlenS, hls, hrs]
  -- the closed classes of the middle word
  let closed : ℕ → Prop := fun k =>
    (∀ k', Relation.EqvGen (Expr.MidRel ws listOne tsrc J G) k k' → ¬ Expr.MidOpen ws listOne tsrc J G k') ∧
      ∀ k', Relation.EqvGen (Expr.MidRel ws listOne tsrc J G) k k' → k ≤ k'
  set reps := (List.range (Expr.tgtLen ws J)).filter fun k => decide (closed k) with hreps
  have hcm : Expr.closedMiddle ws listOne tsrc J G = reps.length := rfl
  have memReps : ∀ {k}, k ∈ reps → k < S₀.length ∧ closed k := by
    intro k hk
    obtain ⟨hk₁, hk₂⟩ := List.mem_filter.mp hk
    exact ⟨hlenJ ▸ List.mem_range.mp hk₁, of_decide_eq_true hk₂⟩
  set cs := reps.filterMap fun k => S₀[k]? with hcs
  have memCs : ∀ {c}, c ∈ cs → ∃ k ∈ reps, S₀[k]? = some c := by
    intro c hc
    obtain ⟨k, hk, e⟩ := List.mem_filterMap.mp hc
    exact ⟨k, hk, e⟩
  have lenCs : cs.length = reps.length := length_filterMap_of_isSome fun k hk => by
    rw [List.getElem?_eq_getElem (memReps hk).1]
    rfl
  -- the chains of slots read in the positions of the row
  have hchain : ∀ {c d : (ℕ × Bool) × ℕ}, Relation.EqvGen (fun c d =>
      NFConn ws listOne tsrc word (row, pay) c d ∨ RibbonEdge word q.1 c d) c d →
      Relation.EqvGen (fun u v => Relation.EqvGen (Expr.Conn ws listOne tsrc J) (true, u) (true, v) ∨
        CapBlockPair l n u v) (S₀.idxOf c) (S₀.idxOf d) := by
    intro c d hcd
    refine eqvGen_image S₀.idxOf (fun c d hcd => ?_) hcd
    rcases hcd with ⟨j, j', hj, hj', hcj⟩ | ⟨h₁, h₂, h₃, h₄, h₅⟩
    · rw [idxOf_eq_of_getElem? hSnd hj, idxOf_eq_of_getElem? hSnd hj']
      exact Relation.EqvGen.rel _ _ (Or.inl hcj)
    · obtain ⟨⟨e, β⟩, k⟩ := c
      obtain ⟨⟨e', β'⟩, k'⟩ := d
      simp only at h₁ h₂ h₃ h₄ h₅
      subst h₁ h₂ h₃ h₅
      refine Relation.EqvGen.rel _ _ (Or.inr ?_)
      by_cases hβ : β = q.2
      · subst hβ
        have hc₁ : S₀[l + k]? = some ((q.1, q.2), k) := by
          rw [hSe, List.getElem?_append_right (by omega), show l + k - l = k by omega,
            List.getElem?_append_left (by omega)]
          exact getElem?_fuseSlots h₄
        have hc₂ : S₀[l + n + (n - 1 - k)]? = some ((q.1, !q.2), n - 1 - k) := by
          rw [hSe, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
            List.getElem?_append_left (by omega), show l + n + (n - 1 - k) - l - (fuseSlots word q).length =
              n - 1 - k by omega]
          exact getElem?_fuseSlots (by simp only; omega)
        rw [idxOf_eq_of_getElem? hSnd hc₁, idxOf_eq_of_getElem? hSnd hc₂]
        exact ⟨by omega, by omega, by omega⟩
      · have hβ' : β = !q.2 := by cases β <;> cases h : q.2 <;> simp_all
        subst hβ'
        have hc₁ : S₀[l + n + k]? = some ((q.1, !q.2), k) := by
          rw [hSe, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
            List.getElem?_append_left (by omega), show l + n + k - l - (fuseSlots word q).length = k by omega]
          exact getElem?_fuseSlots h₄
        have hc₂ : S₀[l + (n - 1 - k)]? = some ((q.1, !!q.2), n - 1 - k) := by
          rw [hSe, List.getElem?_append_right (by omega), show l + (n - 1 - k) - l = n - 1 - k by omega,
            List.getElem?_append_left (by omega), Bool.not_not]
          exact getElem?_fuseSlots (by omega)
        rw [idxOf_eq_of_getElem? hSnd hc₁, idxOf_eq_of_getElem? hSnd hc₂]
        exact ⟨by omega, by omega, by omega⟩
  -- a closed class joins only places of its class
  have hstay : ∀ {k}, k ∈ reps → ∀ {d}, Relation.EqvGen (fun c d =>
      NFConn ws listOne tsrc word (row, pay) c d ∨ RibbonEdge word q.1 c d) (S₀[k]!) d →
      S₀.idxOf d < Expr.tgtLen ws J ∧ Relation.EqvGen (Expr.MidRel ws listOne tsrc J G) k (S₀.idxOf d) := by
    intro k hk d hd
    obtain ⟨hkS, hcl, -⟩ := memReps hk
    have hck : S₀[k]? = some S₀[k]! := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hkS]; rfl
    have h₀ := hchain hd
    rw [idxOf_eq_of_getElem? hSnd hck] at h₀
    have := Expr.midRel_of_capChain ws listOne tsrc (ls := L.map pa) (rs := R.map pa) fits.empty ha'
      hlenJ' (hlenJ ▸ hkS) hcl (by rw [hls]; exact h₀)
    exact this
  -- the position of a slot off the ribbon lies off the block
  have hpos : ∀ {c : (ℕ × Bool) × ℕ}, c ∈ S' → S₀.idxOf c = capBlockIdx l n (S'.idxOf c) := by
    intro c hcS
    obtain ⟨k, hk, hck⟩ := List.getElem_of_mem hcS
    have hk' : S'[k]? = some c := List.getElem?_eq_some_iff.mpr ⟨hk, hck⟩
    rw [idxOf_eq_of_getElem? hS'nd hk']
    unfold capBlockIdx
    by_cases hkl : k < l
    · simp only [hkl, ↓reduceIte]
      refine idxOf_eq_of_getElem? hSnd ?_
      rw [hS'e, List.getElem?_append_left hkl] at hk'
      rw [hSe, List.getElem?_append_left hkl]
      exact hk'
    · simp only [hkl, ↓reduceIte]
      refine idxOf_eq_of_getElem? hSnd ?_
      rw [hS'e, List.getElem?_append_right (by omega)] at hk'
      rw [hSe, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega)]
      rw [show k + 2 * n - l - (fuseSlots word q).length - (fuseSlots word (q.1, !q.2)).length = k - l by omega]
      exact hk'
  have hS'len : S'.length = l + (fuseRowSlots word R).length := by rw [hS'e, List.length_append]
  refine ⟨cs, ?_, ?_, ?_, ?_, ?_⟩
  · -- distinct slots
    rw [hcs]
    refine List.Nodup.filterMap (fun k k' c hk hk' => ?_) (List.nodup_range.filter _)
    rw [← idxOf_eq_of_getElem? hSnd hk, ← idxOf_eq_of_getElem? hSnd hk']
  · intro c hc
    obtain ⟨k, -, hk⟩ := memCs hc
    exact List.mem_of_getElem? hk
  · -- no slot off the ribbon
    intro c hc b hb hcb
    obtain ⟨k, hk, hkc⟩ := memCs hc
    have hc' : S₀[k]! = c := by
      rw [List.getElem!_eq_getElem?_getD, hkc]; rfl
    rw [← hc'] at hcb
    obtain ⟨hlt, hmid⟩ := hstay hk hcb
    obtain ⟨-, hcl, -⟩ := memReps hk
    have hib := List.idxOf_lt_length_of_mem hb
    refine hcl _ hmid (Expr.midOpen_capAtE ws listOne tsrc fits.empty ha' ?_ ?_)
    · rw [hpos hb, hls, hrs]
      unfold capBlockIdx
      split_ifs <;> omega
    · rw [hpos hb, hls]
      unfold capBlockIdx
      split_ifs <;> omega
  · -- distinct closed classes
    intro c hc c' hc' hcc'
    obtain ⟨k, hk, hkc⟩ := memCs hc
    obtain ⟨k', hk', hkc'⟩ := memCs hc'
    have e₁ : S₀[k]! = c := by rw [List.getElem!_eq_getElem?_getD, hkc]; rfl
    rw [← e₁] at hcc'
    obtain ⟨-, hmid⟩ := hstay hk hcc'
    rw [idxOf_eq_of_getElem? hSnd hkc'] at hmid
    obtain ⟨-, -, hmin⟩ := memReps hk
    obtain ⟨-, -, hmin'⟩ := memReps hk'
    have := hmin k' hmid
    have := hmin' k (Relation.EqvGen.symm _ _ hmid)
    obtain rfl : k = k' := by omega
    rw [hkc] at hkc'
    exact Option.some.inj hkc'
  · -- the circle cuts
    have hwC : (capNFPay F pa (q.1, !q.2) L R pay).map.Within ws.length := within_capNFPay hF hpa _ _ _ hw
    have hty : (capNFPay F pa (q.1, !q.2) L R pay).map.Typed ws := hN'.1.2.2.2
    have hc := Expr.cutCount_comp_le ws listOne tsrc rail (f := J) (g := G) hwC hty
    have hG0 : Expr.cutCount ws listOne tsrc rail G = 0 := by
      have h₁ := Expr.cutCount_tensor_le ws listOne tsrc rail
        (f := idsE F.e₀ (L.map pa)) (g := .tensor (.cap (pa (q.1, !q.2))) (idsE F.e₀ (R.map pa))) hwC.2
      have h₂ := Expr.cutCount_tensor_le ws listOne tsrc rail
        (f := .cap (pa (q.1, !q.2))) (g := idsE F.e₀ (R.map pa)) hwC.2.2
      have z₁ : Expr.cutCount ws listOne tsrc rail (idsE F.e₀ (L.map pa)) = 0 :=
        Expr.cutCount_eq_zero_of_capAddrs_nil ws listOne tsrc rail (Expr.capAddrs_idsE _ _)
      have z₂ : Expr.cutCount ws listOne tsrc rail (idsE F.e₀ (R.map pa)) = 0 :=
        Expr.cutCount_eq_zero_of_capAddrs_nil ws listOne tsrc rail (Expr.capAddrs_idsE _ _)
      have z₃ := Expr.cutCount_cap ws listOne tsrc rail (pa (q.1, !q.2))
      change Expr.cutCount ws listOne tsrc rail (.tensor (idsE F.e₀ (L.map pa))
        (.tensor (.cap (pa (q.1, !q.2))) (idsE F.e₀ (R.map pa)))) = 0
      omega
    rw [hcm, ← lenCs] at hc
    change Expr.cutCount ws listOne tsrc rail (.comp J G) ≤ _
    omega

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct

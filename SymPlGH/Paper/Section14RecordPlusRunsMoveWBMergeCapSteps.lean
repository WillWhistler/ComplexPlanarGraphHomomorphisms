module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeOccs

/-!
# A step from an old content to a closed side, after the merge (Theorem 14.10, `The diagram`)

`capStep_merge`: a step of the old diagram from an occurrence in one of the two contents to a side of a closed
crossing goes into a chain of the merged diagram, from the inherited occurrence to the occurrence at the bend of the
closing (`Record.mgCap`). As for a kept side (`tgtStep_merge`), the occurrence stands at one occurrence at the old
target, which the steps carry to the target before the closing; there its port lies in the closed ports, the letters
of the reading being distinct (`nodup_getElem?_inj`), and the closing meets its bend there (`capStep_of_side`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem nodup_getElem?_inj {α : Type} : ∀ {l : List α}, l.Nodup → ∀ {i j : ℕ} {x : α},
    l[i]? = some x → l[j]? = some x → i = j
  | [], _, i, j, x, hi, _ => by simp at hi
  | a :: l, hn, i, j, x, hi, hj => by
    rw [List.nodup_cons] at hn
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hi hj
        subst hi
        exact absurd (List.mem_of_getElem? hj) hn.1
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hi hj
        subst hj
        exact absurd (List.mem_of_getElem? hi) hn.1
      | succ j =>
        simp only [List.getElem?_cons_succ] at hi hj
        rw [nodup_getElem?_inj hn.2 hi hj]

/-- **The occurrence at the bend of a closing.** -/
theorem occAtO_capBlock {ws : WordProgram} (x : CExpr P.R.signature) (A : List (ℕ × Bool)) (y : ℕ × Bool)
    (B : List (ℕ × Bool)) {Q : ℕ} {kd : ℕ × Bool} (hk : kd ∈ portOccs (Cat.plusProgram ws) Q y) :
    OccAtO Cat ws (.comp x (Cat.capStepM ws A y B)) 0 Q (capBlock (Cat := Cat) (ws := ws) x A kd) := by
  refine OccAtO.comp_right (OccAtO.tensor_right (OccAtO.tensor_left ?_))
  rw [Nat.zero_add]
  exact occAtO_run Cat ws (R := (leafCount x + leafCount (Cat.idPorts ws A), y, false)) (d := CExpr.cap y)
    (by simp [leavesFrom]) (by simp [leafPorts_cap]) hk

theorem closeOTgt_sublist {α : Type} {ws : WordProgram} (o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)))
    (l : List α) : (closeOTgt Cat ws o l).Sublist l := by
  cases o with
  | none => exact List.Sublist.refl _
  | some t =>
    simp only [closeOTgt]
    have h1 : List.Sublist (l.drop (Cat.pLen ws t.1 + 2 * Cat.plen ws t.2.1)) (l.drop (Cat.pLen ws t.1)) :=
      List.drop_sublist_drop_left l (by omega)
    have := (List.Sublist.refl (l.take (Cat.pLen ws t.1))).append h1
    rwa [List.take_append_drop] at this

theorem mgSlotsT_nodup {r : Record} {fB fD : ℕ} {o₁ o₂ : Option (List (ℕ × Bool) × List (ℕ × Bool))}
    (lB : (Record.readingSlots Cat r fB).length =
      (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fB)) 0).length)
    (lD : (Record.readingSlots Cat r fD).length =
      (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fD)) 0).length)
    (hnd : ((Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD).map Prod.fst).Nodup) :
    (Record.mgSlotsT Cat r fB fD o₁ o₂).Nodup := by
  have e : (Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD).map Prod.fst =
      Record.readingSlots Cat r fB ++ Record.readingSlots Cat r fD := by
    unfold Record.facePairs
    rw [List.map_append, List.map_fst_zip (by simp [lB]), List.map_fst_zip (by simp [lD])]
  rw [e] at hnd
  unfold Record.mgSlotsT
  exact (((List.rotate_perm _ _).append (List.rotate_perm _ _)).nodup_iff).mpr hnd


section CapStep

variable {r R : Record} {fB fD mF kP kR pP pR n₀ : ℕ}
  {o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool))}
  {o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))} {WB WD : List (ℕ × Bool)}

/-- The places of the two sides of a closed crossing in the letters before the closing. -/
theorem closed_place {S : List (ℕ × ℕ × ℕ)} (hnd : S.Nodup) {X₁ X₂ : List RItem} {κ p : ℕ}
    (hS : S = Record.itemSlots Cat r (X₁ ++ ⟨κ, some true, p⟩ :: ⟨κ, some false, p⟩ :: X₂)) {j c k : ℕ}
    (hj : S[j]? = some (κ, c, k)) (hc : c = 0 ∨ c = 1) (hk : k < Record.itemLen Cat r p) :
    (Record.itemSlots Cat r X₁).length ≤ j ∧ j < (Record.itemSlots Cat r X₁).length + 2 * Record.itemLen Cat r p := by
  rcases hc with rfl | rfl
  · have h1 := itemSlots_getElem?_of_split Cat r (X₁ ++ [⟨κ, some true, p⟩]) ⟨κ, some false, p⟩ X₂ hk
    rw [show X₁ ++ [(⟨κ, some true, p⟩ : RItem)] ++ ⟨κ, some false, p⟩ :: X₂ =
      X₁ ++ ⟨κ, some true, p⟩ :: ⟨κ, some false, p⟩ :: X₂ by simp, ← hS] at h1
    have := nodup_getElem?_inj hnd hj h1
    rw [itemSlots_append, List.length_append, length_itemSlots_cons] at this
    have e0 : (Record.itemSlots Cat r []).length = 0 := rfl
    rw [e0] at this
    try simp only at this
    omega
  · have h1 := itemSlots_getElem?_of_split Cat r X₁ ⟨κ, some true, p⟩ (⟨κ, some false, p⟩ :: X₂) hk
    rw [← hS] at h1
    have := nodup_getElem?_inj hnd hj h1
    try simp only at this
    omega

theorem closed_place' {S : List (ℕ × ℕ × ℕ)} (hnd : S.Nodup) {X₁ X₂ : List RItem} {κ p : ℕ}
    (hS : S = Record.itemSlots Cat r (X₁ ++ ⟨κ, some false, p⟩ :: ⟨κ, some true, p⟩ :: X₂)) {j c k : ℕ}
    (hj : S[j]? = some (κ, c, k)) (hc : c = 0 ∨ c = 1) (hk : k < Record.itemLen Cat r p) :
    (Record.itemSlots Cat r X₁).length ≤ j ∧ j < (Record.itemSlots Cat r X₁).length + 2 * Record.itemLen Cat r p := by
  rcases hc with rfl | rfl
  · have h1 := itemSlots_getElem?_of_split Cat r X₁ ⟨κ, some false, p⟩ (⟨κ, some true, p⟩ :: X₂) hk
    rw [← hS] at h1
    have := nodup_getElem?_inj hnd hj h1
    try simp only at this
    omega
  · have h1 := itemSlots_getElem?_of_split Cat r (X₁ ++ [⟨κ, some false, p⟩]) ⟨κ, some true, p⟩ X₂ hk
    rw [show X₁ ++ [(⟨κ, some false, p⟩ : RItem)] ++ ⟨κ, some true, p⟩ :: X₂ =
      X₁ ++ ⟨κ, some false, p⟩ :: ⟨κ, some true, p⟩ :: X₂ by simp, ← hS] at h1
    have := nodup_getElem?_inj hnd hj h1
    rw [itemSlots_append, List.length_append, length_itemSlots_cons] at this
    have e0 : (Record.itemSlots Cat r []).length = 0 := rfl
    rw [e0] at this
    try simp only at this
    omega

variable (h : Record.MergeSteps Cat K r R fB fD mF o₁ o₂ o₅ o₃ o₆ kP kR WB WD)
  (ho : Record.MergeOccs Cat K r R fB fD mF o₁ o₂ o₅ o₃ o₆ kP kR pP pR n₀ WB WD)
include h ho

omit ho in
/-- **The old occurrence at the target, at its place in the ports of the face**, for a step to a side. -/
theorem old_target_place {q : ℕ} (hq : q < r.program.length) (hn : 0 < Record.itemLen Cat r q) {fx : ℕ}
    (hfx : fx = fB ∨ fx = fD) {B : OccBlock} {κ c off : ℕ} {rev : Bool}
    (hB : Record.WBlockAt Cat K r q (.content fx B))
    (hst : Record.WStep Cat K r q (.content fx B) (.side κ c off rev)) :
    ∃ L w R' kd, ((fx = fB ∧ WB = L ++ w :: R') ∨ (fx = fD ∧ WD = L ++ w :: R')) ∧
      kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) w ∧
      ∀ p < Record.itemLen Cat r q,
        (Record.facePairs Cat K r fx)[Cat.pLen r.program L + Cat.occPos r.program (Cat.flatAddr r.program q) kd p]? =
          some ((κ, c, occPos (Record.itemLen Cat r q) (off, rev) p),
            .content fx (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) B p)) := by
  set ws := r.program
  set Q := Cat.flatAddr ws q
  set n := Record.itemLen Cat r q
  have hqn : Cat.qLen ws Q = n := (itemLen_eq_qLen hq).symm
  have hQ : 0 < Cat.qLen ws Q := by omega
  obtain ⟨base, hbase⟩ := h.keyed fx hfx κ c
  have hjf : ∀ p < n, ∃ b, (runTgt (Cat.plusProgram ws) (Record.nodeTagged Cat K r (Record.faceContent r fx)) 0)[
      base + occPos n (off, rev) p]? = some (blockLetter (Cat.plusProgram ws) Q B p, b) ∧
      (Record.readingSlots Cat r fx)[base + occPos n (off, rev) p]? = some (κ, c, occPos n (off, rev) p) := by
    intro p hp
    obtain ⟨-, j, b, h1, h2⟩ := hst p hp
    have hj := hbase j _ h2
    subst hj
    exact ⟨b, h1, h2⟩
  have htg : ∀ p < Cat.qLen ws Q, (tgtL (Cat.plusProgram ws) (Record.nodeTagged Cat K r (Record.faceContent r fx)) 0)[
      base + occPos n (off, rev) p]? = some (blockLetter (Cat.plusProgram ws) Q B p) := by
    intro p hp
    obtain ⟨b, h1, -⟩ := hjf p (lt_of_lt_of_eq hp hqn)
    simp only [tgtL, List.getElem?_map, h1]; rfl
  have hadj : AdjPlaces (Cat.qLen ws Q) fun p => base + occPos n (off, rev) p := by
    intro p hp
    simp only [occPos]
    cases rev <;> simp <;> omega
  obtain ⟨L, w, R', kd, hTB, hpos⟩ := h.tgtCov fx hfx q hq B hB.2 hQ _ hadj htg
  obtain ⟨hWfx, hk, -, -⟩ := hTB
  refine ⟨L, w, R', kd, ?_, hk, fun p hp => ?_⟩
  · rcases hfx with rfl | rfl
    · exact .inl ⟨rfl, by simpa using hWfx⟩
    · exact .inr ⟨rfl, by simpa [Ne.symm h.fB_ne] using hWfx⟩
  · obtain ⟨b, h1, h2⟩ := hjf p hp
    rw [hpos p (lt_of_lt_of_eq hp hqn.symm)]
    exact facePairs_at h2 h1

/-- **A step from an old content to a closed side, after the merge** (see the head of the file). -/
theorem capStep_merge {q : ℕ} (hq : q < n₀) (hn : 0 < Record.itemLen Cat r q) {fx : ℕ}
    (hfx : fx = fB ∨ fx = fD) {B : OccBlock} {κ c off : ℕ} {rev : Bool} (hg : mgGone o₃ o₆ kP kR κ)
    (hB : Record.WBlockAt Cat K r q (.content fx B)) (hS : Record.WBlockAt Cat K r q (.side κ c off rev))
    (hst : Record.WStep Cat K r q (.content fx B) (.side κ c off rev)) :
    Record.WChainLinked Cat K R q
      (.content mF (mgInhB Cat r.program fB (Record.nodeTagged Cat K r (Record.faceContent r fB)) o₁ o₂ o₅ fx B))
      (.content mF (Record.mgCap Cat r (Record.nodeTagged Cat K r (Record.faceContent r fB))
        (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆ kP pP pR q κ c off rev)) := by
  have hql : q < r.program.length := lt_of_lt_of_le hq ho.n₀_le
  have hqn : Cat.qLen r.program (Cat.flatAddr r.program q) = (Record.itemLen Cat r q) := (itemLen_eq_qLen hql).symm
  have hQ : 0 < Cat.qLen r.program (Cat.flatAddr r.program q) := by omega
  obtain ⟨L, w, R', kd, hW, hk, hpair⟩ := old_target_place h hql hn hfx hB hst
  have hside : Record.SideOcc Cat r q κ c (off, rev) := (wBlockAt_side_iff Cat K r q κ c off rev).mp hS
  -- the closed key names a crossing
  have hcrossκ : ∀ p', ((κ, p') ∈ Record.crossingItems r ∨ ∃ d, (κ, p', d) ∈ Record.readoutItems r) →
      (κ, p') ∈ Record.crossingItems r := by
    intro p' hp'
    rcases hp' with h1 | ⟨d, h1⟩
    · exact h1
    · exfalso
      obtain ⟨p₀, hp₀⟩ : ∃ p₀, (κ, p₀) ∈ Record.crossingItems r := by
        rcases hg with ⟨⟨t, ht⟩, rfl⟩ | ⟨⟨t, ht⟩, rfl⟩
        · exact ⟨_, ho.hP t ht⟩
        · exact ⟨_, ho.hR t ht⟩
      exact ho.hdisj _ _ _ _ hp₀ h1
  have hc : c = 0 ∨ c = 1 := by
    rcases hside.1 with ⟨p', hp', hc2⟩ | ⟨p', d, hp', -⟩
    · omega
    · exfalso
      have := hcrossκ p' (.inr ⟨d, hp'⟩)
      exact ho.hdisj _ _ _ _ this hp'
  -- the letters at the old target
  set g : ℕ → WPos := fun p => .content fx (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) B p)
  have lTB : ((tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fB)) 0).map (WPos.content fB)).length = Cat.pLen r.program WB := by
    rw [List.length_map, ← h.lB, h.zB]
  have lTD : ((tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fD)) 0).map (WPos.content fD)).length = Cat.pLen r.program WD := by
    rw [List.length_map, ← h.lD, h.zD]
  have single : ∀ (W : List (ℕ × Bool)),
      BackRep (Cat := Cat) (ws := r.program) (Record.nodeTagged Cat K r (Record.faceContent r fx)) W (Cat.flatAddr r.program q) (· = B)
        ((tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fx)) 0).map (WPos.content fx))
        (· = g) := by
    intro W
    refine backRep_single hB.2 fun L' w' R'' kd' _ _ hT p hp => ?_
    have := hT p hp
    rw [List.getElem?_map] at this
    obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp this
    simp only [g, WPos.content.injEq, true_and] at he
    rw [hu, he]
  have none_ : ∀ f, f ≠ fx → ∀ (W : List (ℕ × Bool)),
      BackRep (Cat := Cat) (ws := r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) W (Cat.flatAddr r.program q) (fun _ => False)
        ((tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0).map (WPos.content f))
        (· = g) := by
    intro f hf W
    refine backRep_none hQ fun j hj => ?_
    rw [List.getElem?_map] at hj
    obtain ⟨u, -, he⟩ := Option.map_eq_some_iff.mp hj
    simp only [g, WPos.content.injEq] at he
    exact hf he.1
  -- the orientations of the closed crossing
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, (κ, p₀) ∈ Record.crossingItems r := by
    rcases hside.2 with ⟨p', hp', -⟩
    exact ⟨p', hcrossκ p' hp'⟩
  obtain ⟨v, hv⟩ := ho.hinv _ _ hp₀
  have hdual : Record.sideDual r κ farSide = !Record.sideDual r κ nearSide := by
    unfold Record.sideDual; rw [hv]; simp [farSide, nearSide]
  have hdual' : Record.sideDual r κ nearSide = !Record.sideDual r κ farSide := by
    rw [hdual]; simp
  have hkey : ∀ p', ((κ, p') ∈ Record.crossingItems r ∨ ∃ d, (κ, p', d) ∈ Record.readoutItems r) → p' = p₀ :=
    fun p' hp' => ho.hcu _ _ _ (hcrossκ p' hp') hp₀
  have hk0 : occPos (Record.itemLen Cat r q) (off, rev) 0 < Record.itemLen Cat r p₀ := by
    obtain ⟨-, p', hp', hsd⟩ := hside
    rw [hkey p' hp'] at hsd
    have := occPos_lt_plen hql hsd hn
    rwa [plen_flatAddr_itemLen (ho.hcl _ _ hp₀)] at this
  have hp₀l := ho.hcl _ _ hp₀
  by_cases hfirst : (∃ t, o₃ = some t) ∧ κ = kP
  · -- the first closing
    obtain ⟨⟨t, ht⟩, rfl⟩ := hfirst
    have hpp : p₀ = pP := ho.hcu _ _ _ hp₀ (ho.hP t ht)
    subst hpp
    obtain ⟨LT, RT, hWT, hT⟩ := placeT h.pairsB h.pairsD h.h₁ h.h₂ hW
    have hTT : ∀ p < (Record.itemLen Cat r q), (Record.mgSlotsT Cat r fB fD o₁ o₂)[Cat.pLen r.program LT + Cat.occPos r.program (Cat.flatAddr r.program q) kd p]? =
        some (κ, c, occPos (Record.itemLen Cat r q) (off, rev) p) ∧
        (Record.mgTgtT Cat K r fB fD o₁ o₂)[Cat.pLen r.program LT + Cat.occPos r.program (Cat.flatAddr r.program q) kd p]? = some (g p) := by
      intro p hp
      have := hT _ (by have := occPos_lt_plen hql hk hp; rwa [occPos_itemLen (Cat := Cat) hql kd] at this)
      rw [hpair p hp, mgPairsT_eq h.lB h.lD, List.getElem?_zip_eq_some] at this
      exact this
    obtain ⟨TB, hTB, B', hI, hch⟩ : ∃ TB, TgtBlockAt (Cat := Cat) (ws := r.program) (mgT Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂)
        (rotOPorts o₁ WB ++ rotOPorts o₂ WD) (Cat.flatAddr r.program q) TB LT w RT kd ∧ ∃ B', B' = (if fx = fB then
          shiftB (Cat.rotOShift r.program o₁) B else shiftB (leafCount (Cat.rotO r.program o₁ (Record.nodeTagged Cat K r (Record.faceContent r fB)))) (shiftB (Cat.rotOShift r.program o₂) B)) ∧
        ChainO Cat r.program (mgT Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂) 0 (Cat.flatAddr r.program q) TB B' := by
      rcases hfx with rfl | rfl
      · obtain ⟨TB, hT6, B', hI, hc'⟩ := merge_backT' hQ h.sB h.sD h.h₁ h.h₂ lTB lTD (single WB)
          (none_ fD (Ne.symm h.fB_ne) WD) LT w RT kd g hWT hk rfl fun p hp => (hTT p (by omega)).2
        refine ⟨TB, hT6, B', ?_, hc'⟩
        rcases hI with ⟨B₀, rfl, rfl⟩ | ⟨B₀, ⟨B₁, hF, -⟩, -⟩
        · simp
        · exact hF.elim
      · obtain ⟨TB, hT6, B', hI, hc'⟩ := merge_backT' hQ h.sB h.sD h.h₁ h.h₂ lTB lTD
          (none_ fB h.fB_ne WB) (single WD) LT w RT kd g hWT hk rfl fun p hp => (hTT p (by omega)).2
        refine ⟨TB, hT6, B', ?_, hc'⟩
        rcases hI with ⟨B₀, hF, -⟩ | ⟨B₀, ⟨B₁, rfl, rfl⟩, rfl⟩
        · exact hF.elim
        · simp [Ne.symm h.fB_ne]
    subst hI
    obtain ⟨p₁, X₁, X₂, hcr, hS₀, hA, hm⟩ := h.regions.first t ht
    have hp₁ : p₁ = p₀ := ho.hcu _ _ _ hcr hp₀
    subst hp₁
    obtain ⟨A, y, Bp⟩ := t
    subst ht
    simp only at hA hm
    have h2m : (Record.itemSlots Cat r [⟨κ, some true, p₁⟩, ⟨κ, some false, p₁⟩]).length = (Record.itemLen Cat r p₁) + (Record.itemLen Cat r p₁) := by
      simp [Record.itemSlots]
    have hyl : Cat.plen r.program y = (Record.itemLen Cat r p₁) := by omega
    obtain ⟨M, hWM, hMl⟩ := h.h₃ _ rfl
    simp only at hWM hMl
    have hnd := mgSlotsT_nodup (o₁ := o₁) (o₂ := o₂) h.lB h.lD ho.hnd
    have hpl := closed_place hnd hS₀ (hTT 0 hn).1 hc hk0
    rw [← hA] at hpl
    have hTBl := hTB
    obtain ⟨-, -, hTBo, hlet⟩ := hTBl
    obtain ⟨L', R'', hL, hM'⟩ : ∃ L' R'', LT = A ++ L' ∧ M = L' ++ w :: R'' := by
      have hw0 : Cat.occPos r.program (Cat.flatAddr r.program q) kd 0 < Cat.plen r.program w := by
        have := occPos_lt_plen hql hk hn; rwa [occPos_itemLen (Cat := Cat) hql kd] at this
      rcases three_split (hWM.symm.trans hWT) with ⟨a, ha⟩ | hmid | ⟨L'', hLL, -⟩
      · exfalso
        have : Cat.pLen r.program LT + Cat.plen r.program w ≤ Cat.pLen r.program A := by
          rw [ha, pLen_append, pLen_cons_place]; omega
        omega
      · exact hmid
      · exfalso
        have : Cat.pLen r.program A + Cat.pLen r.program M ≤ Cat.pLen r.program LT := by rw [hLL, pLen_append, pLen_append]; omega
        omega
    obtain ⟨-, hkd', hstep⟩ := capStep_of_side (Cat := Cat) (r := r) (mgT Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂) (S := Record.mgSlotsT Cat r fB fD o₁ o₂)
      (p := p₁) (q := q) (κ := κ) (c₁ := farSide) (c₂ := nearSide) (c := c) hp₀l hql hn
      ⟨hWM.symm.trans hWT, hk, hTBo, hlet⟩ hL hM' hside
      (fun p hp => by
        have := (hTT p hp).1
        rw [occPos_itemLen hql]; exact this)
      (by rw [hMl, hyl])
      (fun k hk => by rw [hS₀, hA]; exact itemSlots_getElem?_of_split Cat r X₁ _ _ hk)
      (fun k hk => by
        rw [hS₀, hA, show (Record.itemSlots Cat r X₁).length + (Record.itemLen Cat r p₁) + k =
          (Record.itemSlots Cat r (X₁ ++ [⟨κ, some true, p₁⟩])).length + k by
            rw [itemSlots_append]; simp [Record.itemSlots],
          show X₁ ++ ⟨κ, some true, p₁⟩ :: ⟨κ, some false, p₁⟩ :: X₂ =
            (X₁ ++ [⟨κ, some true, p₁⟩]) ++ ⟨κ, some false, p₁⟩ :: X₂ by simp]
        exact itemSlots_getElem?_of_split Cat r _ _ _ hk)
      hkey hdual (fun kd₀ hk₀ => (ho.y3 _ rfl q hq kd₀).mpr hk₀) hyl
    -- inside the merged content
    have hE : Embeds (Cat.plusProgram r.program) (Cat.closeO r.program (some (A, y, Bp)) (mgT Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂))
        (Cat.rotOShift r.program o₅ + 0) (mgZ6 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ (some (A, y, Bp)) o₆) :=
      (embeds_rotO o₅ _).trans (embeds_closeO o₆ _)
    have hET : Embeds (Cat.plusProgram r.program) (mgT Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂) (0 + (Cat.rotOShift r.program o₅ + 0))
        (mgZ6 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ (some (A, y, Bp)) o₆) := (embeds_comp_left _ _).trans hE
    have e1 : shiftB (0 + (Cat.rotOShift r.program o₅ + 0)) (if fx = fB then shiftB (Cat.rotOShift r.program o₁) B
        else shiftB (leafCount (Cat.rotO r.program o₁ (Record.nodeTagged Cat K r (Record.faceContent r fB)))) (shiftB (Cat.rotOShift r.program o₂) B)) =
        mgInhB Cat r.program fB (Record.nodeTagged Cat K r (Record.faceContent r fB)) o₁ o₂ o₅ fx B := by
      unfold mgInhB; split_ifs <;> simp [shiftB]
    have e2 : shiftB (Cat.rotOShift r.program o₅ + 0) (capBlock (Cat := Cat) (ws := r.program) (mgT Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂) A
        (capBend (Record.itemLen Cat r p₁) (Record.itemLen Cat r q) c farSide (off, rev))) =
        Record.mgCap Cat r (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ (some (A, y, Bp)) o₆ κ p₁ pR q κ c off rev := by
      simp [Record.mgCap]
    have c1 := hET.chainLinked (ChainO.chainLinked hch)
    rw [e1] at c1
    have hTBE := hET.occAt hTBo
    have hcapE := hE.occAt (occAtO_capBlock (Cat := Cat) _ A y Bp hkd')
    have hsE := hE.chainStep (Or.inr hstep)
    rw [e2] at hcapE hsE
    have shiftEq : shiftB (0 + (Cat.rotOShift r.program o₅ + 0)) TB = shiftB (Cat.rotOShift r.program o₅ + 0) TB := by
      simp [shiftB]
    rw [shiftEq] at c1 hTBE
    have hTBE' : OccAt (Cat.plusProgram r.program) (mgZ6 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ (some (A, y, Bp)) o₆) (Cat.flatAddr r.program q)
        (shiftB (Cat.rotOShift r.program o₅ + 0) TB) := hE.occAt (OccAtO.comp_left hTBo)
    have hmF : Record.nodeTagged Cat K R (Record.faceContent R mF) = mgZ6 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ (some (A, y, Bp)) o₆ :=
      h.tag
    refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (wChain_of_chainLinked Cat K h.mF_lt
      (by rw [hmF, h.prog]; exact c1))) (Relation.EqvGen.rel _ _ ⟨⟨h.mF_lt, ?_⟩, ⟨h.mF_lt, ?_⟩, rfl, ?_⟩)
    · rw [hmF, h.prog]; exact hTBE'
    · rw [hmF, h.prog]; exact hcapE
    · rw [hmF, h.prog]; exact hsE
  · -- the second closing
    have h6 : (∃ t, o₆ = some t) ∧ κ = kR := by
      rcases hg with h3 | h6
      · exact absurd h3 hfirst
      · exact h6
    obtain ⟨⟨t, ht⟩, rfl⟩ := h6
    have hpp : p₀ = pR := ho.hcu _ _ _ hp₀ (ho.hR t ht)
    subst hpp
    have hnk3 : ∀ s, (Record.facePairs Cat K r fx)[Cat.pLen r.program L + Cat.occPos r.program (Cat.flatAddr r.program q) kd 0]? = some s →
        ((∃ t, o₃ = some t) → s.1.1 ≠ kP) := by
      intro s hs h3 he
      rw [hpair 0 hn] at hs
      cases hs
      exact hfirst ⟨h3, he⟩
    obtain ⟨L₅, R₅, hW₅, h5⟩ := place5 h.regions h.lB h.lD h.pairsB h.pairsD h.h₁ h.h₂ h.h₃ h.h₅ hW
      (by have := occPos_lt_plen hql hk hn; rwa [occPos_itemLen (Cat := Cat) hql kd] at this) hnk3
    have hT5 : ∀ p < (Record.itemLen Cat r q), (Record.mgSlots5 Cat r fB fD o₁ o₂ o₅ o₃)[Cat.pLen r.program L₅ + Cat.occPos r.program (Cat.flatAddr r.program q) kd p]? =
        some (κ, c, occPos (Record.itemLen Cat r q) (off, rev) p) ∧
        (Record.mgTgt5 Cat K r fB fD o₁ o₂ o₅ o₃)[Cat.pLen r.program L₅ + Cat.occPos r.program (Cat.flatAddr r.program q) kd p]? = some (g p) := by
      intro p hp
      have := h5 _ (by have := occPos_lt_plen hql hk hp; rwa [occPos_itemLen (Cat := Cat) hql kd] at this)
      rw [hpair p hp, mgPairs5_eq h.lB h.lD, List.getElem?_zip_eq_some] at this
      exact this
    obtain ⟨TB, hTB, B', hI, hch⟩ : ∃ TB, TgtBlockAt (Cat := Cat) (ws := r.program) (mgZ5 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃)
        (rotOPorts o₅ (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD))) (Cat.flatAddr r.program q) TB L₅ w R₅ kd ∧
        ∃ B', B' = mgInhB Cat r.program fB (Record.nodeTagged Cat K r (Record.faceContent r fB)) o₁ o₂ o₅ fx B ∧ ChainO Cat r.program (mgZ5 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃) 0 (Cat.flatAddr r.program q) TB B' := by
      rcases hfx with rfl | rfl
      · obtain ⟨TB, hT6, B', hI, hc'⟩ := merge_back5' hQ h.sB h.sD h.h₁ h.h₂ h.h₃ h.h₅ lTB lTD (single WB)
          (none_ fD (Ne.symm h.fB_ne) WD) L₅ w R₅ kd g hW₅ hk rfl fun p hp => (hT5 p (by omega)).2
        refine ⟨TB, hT6, B', ?_, hc'⟩
        rcases hI with ⟨B₀, rfl, rfl⟩ | ⟨B₀, hF, -⟩
        · simp [mgInhB]
        · exact hF.elim
      · obtain ⟨TB, hT6, B', hI, hc'⟩ := merge_back5' hQ h.sB h.sD h.h₁ h.h₂ h.h₃ h.h₅ lTB lTD
          (none_ fB h.fB_ne WB) (single WD) L₅ w R₅ kd g hW₅ hk rfl fun p hp => (hT5 p (by omega)).2
        refine ⟨TB, hT6, B', ?_, hc'⟩
        rcases hI with ⟨B₀, hF, -⟩ | ⟨B₀, rfl, rfl⟩
        · exact hF.elim
        · simp [mgInhB, Ne.symm h.fB_ne]
    subst hI
    obtain ⟨p₁, X₁, X₂, hcr, hS₀, hA, hm⟩ := h.regions.second t ht
    have hp₁ : p₁ = p₀ := ho.hcu _ _ _ hcr hp₀
    subst hp₁
    obtain ⟨A, y, Bp⟩ := t
    subst ht
    simp only at hA hm
    have h2m : (Record.itemSlots Cat r [⟨κ, some false, p₁⟩, ⟨κ, some true, p₁⟩]).length = (Record.itemLen Cat r p₁) + (Record.itemLen Cat r p₁) := by
      simp [Record.itemSlots]
    have hyl : Cat.plen r.program y = (Record.itemLen Cat r p₁) := by omega
    obtain ⟨M, hWM, hMl⟩ := h.h₆ _ rfl
    simp only at hWM hMl
    have hnd5 : (Record.mgSlots5 Cat r fB fD o₁ o₂ o₅ o₃).Nodup := by
      unfold Record.mgSlots5
      refine ((List.rotate_perm _ _).nodup_iff).mpr ?_
      have hT := mgSlotsT_nodup (o₁ := o₁) (o₂ := o₂) h.lB h.lD ho.hnd
      cases o₃ with
      | none => exact hT
      | some t₃ => exact hT.sublist (closeOTgt_sublist (some t₃) _)
    have hpl := closed_place' hnd5 hS₀ (hT5 0 hn).1 hc hk0
    rw [← hA] at hpl
    obtain ⟨-, -, hTBo, hlet⟩ := hTB
    obtain ⟨L', R'', hL, hM'⟩ : ∃ L' R'', L₅ = A ++ L' ∧ M = L' ++ w :: R'' := by
      have hw0 : Cat.occPos r.program (Cat.flatAddr r.program q) kd 0 < Cat.plen r.program w := by
        have := occPos_lt_plen hql hk hn; rwa [occPos_itemLen (Cat := Cat) hql kd] at this
      rcases three_split (hWM.symm.trans hW₅) with ⟨a, ha⟩ | hmid | ⟨L'', hLL, -⟩
      · exfalso
        have : Cat.pLen r.program L₅ + Cat.plen r.program w ≤ Cat.pLen r.program A := by
          rw [ha, pLen_append, pLen_cons_place]; omega
        omega
      · exact hmid
      · exfalso
        have : Cat.pLen r.program A + Cat.pLen r.program M ≤ Cat.pLen r.program L₅ := by rw [hLL, pLen_append, pLen_append]; omega
        omega
    obtain ⟨-, hkd', hstep⟩ := capStep_of_side (Cat := Cat) (r := r) (mgZ5 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃)
      (S := Record.mgSlots5 Cat r fB fD o₁ o₂ o₅ o₃)
      (p := p₁) (q := q) (κ := κ) (c₁ := nearSide) (c₂ := farSide) (c := c) hp₀l hql hn
      ⟨hWM.symm.trans hW₅, hk, hTBo, hlet⟩ hL hM' hside
      (fun p hp => by
        have := (hT5 p hp).1
        rw [occPos_itemLen hql]; exact this)
      (by rw [hMl, hyl])
      (fun k hk => by rw [hS₀, hA]; exact itemSlots_getElem?_of_split Cat r X₁ _ _ hk)
      (fun k hk => by
        rw [hS₀, hA, show (Record.itemSlots Cat r X₁).length + (Record.itemLen Cat r p₁) + k =
          (Record.itemSlots Cat r (X₁ ++ [⟨κ, some false, p₁⟩])).length + k by
            rw [itemSlots_append]; simp [Record.itemSlots],
          show X₁ ++ ⟨κ, some false, p₁⟩ :: ⟨κ, some true, p₁⟩ :: X₂ =
            (X₁ ++ [⟨κ, some false, p₁⟩]) ++ ⟨κ, some true, p₁⟩ :: X₂ by simp]
        exact itemSlots_getElem?_of_split Cat r _ _ _ hk)
      hkey hdual' (fun kd₀ hk₀ => (ho.y6 _ rfl q hq kd₀).mpr hk₀) hyl
    have hE : Embeds (Cat.plusProgram r.program) (mgZ5 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃) 0
        (mgZ6 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ (some (A, y, Bp))) := embeds_comp_left _ _
    have e2 : capBlock (Cat := Cat) (ws := r.program) (mgZ5 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃) A (capBend (Record.itemLen Cat r p₁) (Record.itemLen Cat r q) c nearSide (off, rev)) =
        Record.mgCap Cat r (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ (some (A, y, Bp)) kP pP p₁ q κ c off rev := by
      unfold Record.mgCap
      cases ho3 : o₃ with
      | none => rfl
      | some t₃ =>
        have : κ ≠ kP := fun he => hfirst ⟨⟨t₃, ho3⟩, he⟩
        simp [this]
    have c1 := hE.chainLinked (ChainO.chainLinked hch)
    have hTBE := hE.occAt hTBo
    have hcapE : OccAt (Cat.plusProgram r.program) (mgZ6 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ (some (A, y, Bp)))
        (Cat.flatAddr r.program q) (capBlock (Cat := Cat) (ws := r.program) (mgZ5 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃) A
          (capBend (Record.itemLen Cat r p₁) (Record.itemLen Cat r q) c nearSide (off, rev))) :=
      occAtO_capBlock (Cat := Cat) (ws := r.program) _ A y Bp hkd'
    have hsE : ChainStep (Cat.plusProgram r.program) (mgZ6 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ (some (A, y, Bp))) (Cat.flatAddr r.program q) TB
        (capBlock (Cat := Cat) (ws := r.program) (mgZ5 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃) A (capBend (Record.itemLen Cat r p₁) (Record.itemLen Cat r q) c nearSide (off, rev))) :=
      Or.inr hstep
    simp only [shiftB_zero] at c1 hTBE
    rw [e2] at hcapE hsE
    have hmF : Record.nodeTagged Cat K R (Record.faceContent R mF) = mgZ6 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ (some (A, y, Bp)) :=
      h.tag
    refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (wChain_of_chainLinked Cat K h.mF_lt
      (by rw [hmF, h.prog]; exact c1))) (Relation.EqvGen.rel _ _ ⟨⟨h.mF_lt, ?_⟩, ⟨h.mF_lt, ?_⟩, rfl, ?_⟩)
    · rw [hmF, h.prog]; exact OccAtO.comp_left hTBo
    · rw [hmF, h.prog]; exact hcapE
    · rw [hmF, h.prog]; exact hsE

end CapStep

end SymPlGH.Paper.Section14Record

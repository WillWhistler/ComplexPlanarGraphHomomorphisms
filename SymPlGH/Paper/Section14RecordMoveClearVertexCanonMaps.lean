module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCanonFacts

/-!
# The maps of the state cleared at a root corner (proof of Theorem 14.10, `Clearing`)

The capping of a white map at the ghosts commutes with the cups of the clearing: the capped map after the clearing,
read on the canonical reading, is the capped map before it times the joins of the cups the face reads
(`PlainClear.white_rel`); the same holds for the outer face (`PlainClear.outer_rel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

theorem nodup_of_cupNames : ∀ {L : List (List ℕ × List ℕ)}, (cupNames L).Nodup → (∀ p ∈ L, p.1 ≠ []) → L.Nodup
  | [], _, _ => List.nodup_nil
  | p :: L, h, hne => by
    unfold cupNames at h
    rw [List.flatMap_cons, List.nodup_append] at h
    refine List.nodup_cons.mpr ⟨fun hp => ?_, nodup_of_cupNames h.2.1 fun q hq => hne q (List.mem_cons_of_mem _ hq)⟩
    obtain ⟨a, as, ha⟩ := List.exists_cons_of_ne_nil (hne p List.mem_cons_self)
    exact h.2.2 a (by rw [ha]; simp) a (List.mem_flatMap.mpr ⟨p, hp, by rw [ha]; simp⟩) rfl

theorem cupNames_sublist {L M : List (List ℕ × List ℕ)} (h : L.Sublist M) : (cupNames L).Sublist (cupNames M) :=
  h.flatMap _

/-- **The joins of the cups read in a face**: the cups of the face with a nonempty left side, and the cups whose first
leg the face reads, are the same. -/
theorem prod_cups_face {cu : List (Word × List ℕ × List ℕ)} {c : List (List ℕ × List ℕ)} {C : List ℕ}
    (hnd : (cupNames (cupPairs cu)).Nodup) (hsub : ∀ p ∈ c, p ∈ cupPairs cu) (hcn : (cupNames c).Nodup)
    (hN : ∀ y ∈ cu, ∀ h ∈ y.2.1.head?, (h ∈ C ↔ h ∈ cupNames c)) (ℓ : ℕ → ℕ) :
    joinsVal (c.filter fun p => !p.1.isEmpty) ℓ = ((cupsIn cu C).map fun y => joinVal y.2.1 y.2.2 ℓ).prod := by
  set A := (cupsIn cu C).map (fun y : Word × List ℕ × List ℕ => (y.2.1, y.2.2)) with hA
  set B := c.filter fun p => !p.1.isEmpty with hB
  have hnameEq : ∀ p ∈ cupPairs cu, ∀ q ∈ cupPairs cu, ∀ h, h ∈ p.1 ++ p.2 → h ∈ q.1 ++ q.2 → p = q :=
    fun p hp q hq h h₁ h₂ => Decision.Even.Open.eq_of_mem_flatMap_nodup (fun p : List ℕ × List ℕ => p.1 ++ p.2)
      hnd hp hq h₁ h₂
  have hAsub : A.Sublist (cupPairs cu) := by
    rw [hA, cupsIn_eq]
    unfold cupPairs
    exact List.filter_sublist.map _
  have hAne : ∀ p ∈ A, p.1 ≠ [] := by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
    rw [cupsIn_eq, List.mem_filter] at hy
    intro he
    simp only at he
    simp [cupRead, he] at hy
  have hAnd : A.Nodup := nodup_of_cupNames ((cupNames_sublist hAsub).nodup hnd) hAne
  have hBne : ∀ p ∈ B, p.1 ≠ [] := by
    intro p hp
    rw [hB, List.mem_filter] at hp
    intro he
    simp [he] at hp
  have hcB : (cupNames B).Nodup := (cupNames_sublist List.filter_sublist).nodup hcn
  have hBnd : B.Nodup := nodup_of_cupNames hcB hBne
  have hperm : A.Perm B := by
    refine (List.perm_ext_iff_of_nodup hAnd hBnd).mpr fun p => ⟨fun hp => ?_, fun hp => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
      rw [cupsIn_eq, List.mem_filter] at hy
      obtain ⟨hy, hr⟩ := hy
      have hr' : cupRead C y.2.1 = true := hr
      obtain ⟨h, hh⟩ : ∃ h, y.2.1.head? = some h := by
        cases e : y.2.1.head? with
        | none => unfold cupRead at hr'; rw [e] at hr'; exact absurd hr' (by simp)
        | some h => exact ⟨h, rfl⟩
      have hC : h ∈ C := by
        unfold cupRead at hr'; rw [hh] at hr'; simpa using hr'
      have hc := (hN y hy h hh).mp hC
      unfold cupNames at hc
      obtain ⟨q, hq, hqh⟩ := List.mem_flatMap.mp hc
      have hpy : ((y.2.1, y.2.2) : List ℕ × List ℕ) ∈ cupPairs cu := List.mem_map.mpr ⟨y, hy, rfl⟩
      have e := hnameEq _ hpy q (hsub q hq) h (List.mem_append_left _ (List.mem_of_mem_head? hh)) hqh
      rw [hB, List.mem_filter, e]
      refine ⟨hq, ?_⟩
      have hne : q.1 ≠ [] := by
        rw [← e]
        intro he
        simp only at he
        rw [he] at hh
        simp at hh
      cases hq1 : q.1 with
      | nil => exact absurd hq1 hne
      | cons a as => rfl
    · have hp' := hp
      rw [hB, List.mem_filter] at hp'
      obtain ⟨hpc, -⟩ := hp'
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (hsub _ hpc)
      obtain ⟨h, t, hh⟩ := List.exists_cons_of_ne_nil (hBne _ hp)
      simp only at hh
      have hhd : y.2.1.head? = some h := by rw [hh]; rfl
      have hcn : h ∈ cupNames c := by
        unfold cupNames
        exact List.mem_flatMap.mpr ⟨_, hpc, by simp [hh]⟩
      have hC := (hN y hy h hhd).mpr hcn
      exact List.mem_map.mpr ⟨y, by rw [cupsIn_eq, List.mem_filter]; exact ⟨hy, by simp [cupRead, hhd, hC]⟩, rfl⟩
  unfold joinsVal
  rw [← (hperm.map (fun p : List ℕ × List ℕ => joinVal p.1 p.2 ℓ)).prod_eq, hA, List.map_map]
  rfl


namespace PlainClear

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {X : OState Dt} {x : Dt} {ds : List Dt} {T : CTree} {blk : StripStack → List ℕ → List (List ℕ × List ℕ)}
  {gs rest : List CTree} (P : PlainClear Kt letters decs PM X x ds T blk gs rest)
include P

/-- The readings of the faces after the grafts moved out are those of the bare root tree. -/
theorem readingZ {L : List Dt} (hL : IsCycleList (facePerm X.S) L) :
    ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).deco.reading L =
      (X.bigonRootNext x ds T blk).deco.reading L := by
  rw [P.graftEq]
  exact P.graftData.reading P.invY (by rw [bigonRootNext_eq]; exact hL)

/-- **A white face across the clearing.** -/
theorem white_rel {w : WRec Dt} (hw : w ∈ X.whites) (ℓ : ℕ → ℕ) :
    ghostCapMap (fun n => Kt.dim (X.ltr n).1) X.strip.ghostList
        (itemLegs (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.deco.reading w.ds))
        (itemLegs (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.canonBase.deco.reading w.ds))
        (insertCupsAt (orderCups (itemLegs ((X.vertCups₁ P.pre P.post x ds
            (.copy (CForest.ofList (T.pushNF blk [] []).1)) P.ci (cupPairs (T.pushNF blk [] []).2)).deco.reading w.ds))
            (cupPairs (T.pushNF blk [] []).2))
          (itemLegs ((X.vertCups₁ P.pre P.post x ds (.copy (CForest.ofList (T.pushNF blk [] []).1)) P.ci
            (cupPairs (T.pushNF blk [] []).2)).deco.reading w.ds)) w.R)
        ((itemLegs ((((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).deco.reading w.ds)).map ℓ) =
      ghostCapMap (fun n => Kt.dim (X.ltr n).1) X.strip.ghostList (itemLegs (X.strip.deco.reading w.ds))
          (itemLegs (X.strip.canonBase.deco.reading w.ds)) w.R ((itemLegs ((X.canon Kt).deco.reading w.ds)).map ℓ) *
        ((cupsIn (T.pushNF blk [] []).2
          (itemLegs ((((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).deco.reading w.ds))).map
          fun y => joinVal y.2.1 y.2.2 ℓ).prod := by
  have dat := P.data.2.2.1
  set cups := cupPairs (T.pushNF blk [] []).2 with hcups
  set Z := (X.bigonRootNext x ds T blk).graftOutNext x ds gs rest with hZ
  set Y := X.vertCups₁ P.pre P.post x ds (.copy (CForest.ofList (T.pushNF blk [] []).1)) P.ci cups with hY
  have hL : w.ds ∈ X.whites.map (·.ds) ++ facePieces X.pieces :=
    List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
  have hcyc : IsCycleList (facePerm X.S) w.ds := (P.inv.records.whiteCycle w.ds (List.mem_map_of_mem hw)).1
  have hc := dat.reading_cupsIn w.ds
  have sub := dat.readingCups_sub w.ds
  set c := readingCups (fun _ w' => if X.black (X.S.right w') then [] else
    (X.rootBareCorners ds (.copy (CForest.ofList (T.pushNF blk [] []).1)) cups).2 (X.S.right w')) w.ds with hcdef
  have fresh : ∀ m ∈ cupNames cups, m ∉ itemLegs (X.deco.reading w.ds) := fun m hm hm' =>
    dat.fresh m (P.inv.reading_legs hL m hm') hm
  -- the readings
  have eY : (X.bigonRootNext x ds T blk).deco.reading w.ds = Y.deco.reading w.ds := by
    rw [bigonRootNext_eq]; rfl
  have hNZ : itemLegs (Z.strip.deco.reading w.ds) = itemLegs (Y.deco.reading w.ds) := by
    rw [itemLegs_strip_reading, P.readingZ hcyc, eY]
  have hc' : CupsIn (X.deco.reading w.ds) (Y.deco.reading w.ds) c := hc
  -- the map after the cups
  have hF : ∀ ℓ' : ℕ → ℕ, insertCupsAt (orderCups (itemLegs (Y.deco.reading w.ds)) cups)
      (itemLegs (Y.deco.reading w.ds)) w.R ((itemLegs (Z.strip.deco.reading w.ds)).map ℓ') =
      w.R ((itemLegs (X.strip.deco.reading w.ds)).map ℓ') * joinsVal (c.filter fun p => !p.1.isEmpty) ℓ' := by
    intro ℓ'
    rw [hNZ, itemLegs_strip_reading, orderCups_eq dat.nodup hc' sub fresh,
      insertCupsAt_apply _ (hc'.filter_ne_nil fun p hp => dat.empty_cups p (sub p hp))
        (fun p hp => dat.lengths p (sub p (List.mem_of_mem_filter hp)))
        (fun p hp => dat.first_fresh (P.inv.reading_legs hL) p (sub p (List.mem_of_mem_filter hp))) ℓ']
    rfl
  have hcn_mem : ∀ n, n ∈ cupNames (c.filter fun p => !p.1.isEmpty) ↔ n ∈ cupNames c := by
    intro n
    unfold cupNames
    simp only [List.mem_flatMap, List.mem_filter]
    constructor
    · rintro ⟨p, ⟨hp, -⟩, hn⟩; exact ⟨p, hp, hn⟩
    · rintro ⟨p, hp, hn⟩
      by_cases he : p.1 = []
      · have h2 := dat.empty_cups p (sub p hp) he
        simp [he, h2] at hn
      · refine ⟨p, ⟨hp, ?_⟩, hn⟩
        cases h1 : p.1 with
        | nil => exact absurd h1 he
        | cons a as => rfl
  have hLZ : w.ds ∈ Z.whites.map (·.ds) ++ facePieces Z.pieces := by
    have e₁ : Z.whites.map (·.ds) = X.whites.map (·.ds) := by
      rw [hZ, P.graftEq, bigonRootNext_eq]
      simp only [graftOut_fields, vertCups_whites, List.map_map]
      rfl
    have e₂ : Z.pieces = X.pieces := by rw [hZ, P.graftEq, bigonRootNext_eq]; rfl
    rw [e₁, e₂]; exact hL
  have hLY : w.ds ∈ (X.bigonRootNext x ds T blk).whites.map (·.ds) ++
      facePieces (X.bigonRootNext x ds T blk).pieces := by
    have e₁ : (X.bigonRootNext x ds T blk).whites.map (·.ds) = X.whites.map (·.ds) := by
      rw [bigonRootNext_eq]
      simp only [vertCups_whites, List.map_map]
      rfl
    have e₂ : (X.bigonRootNext x ds T blk).pieces = X.pieces := by rw [bigonRootNext_eq]; rfl
    rw [e₁, e₂]; exact hL
  have hcZ : itemLegs ((Z.canon Kt).deco.reading w.ds) =
      (itemLegs (Y.deco.reading w.ds)).filter fun n => !decide (n ∈ X.strip.ghostLegsAll) := by
    rw [canon_reading_legs P.invZ P.hfrZ hLZ, P.ghostLegsAll_eq, P.readingZ hcyc, eY]
  have hcX := canon_reading_legs P.inv P.hfr hL (Kt := Kt)
  have hcn : (cupNames c).Nodup := by
    have h := P.invY.reading_legs_nodup hLY
    rw [eY] at h
    exact (List.nodup_append.mp ((hc'.legs_perm).nodup_iff.mp h)).2.1
  have hcupG : ∀ n ∈ cupNames c, n ∉ X.strip.ghostLegsAll := by
    intro n hn hg
    unfold cupNames at hn
    obtain ⟨p, hp, hnp⟩ := List.mem_flatMap.mp hn
    exact P.ghost_not_cups hg (List.mem_flatMap.mpr ⟨p, sub p hp, hnp⟩)
  have hN : ∀ y ∈ (T.pushNF blk [] []).2, ∀ h ∈ y.2.1.head?,
      (h ∈ itemLegs ((Z.canon Kt).deco.reading w.ds) ↔ h ∈ cupNames c) := by
    intro y hy h hh
    have hcupl : h ∈ cupNames cups := by
      unfold cupNames
      rw [hcups]
      exact List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨y, hy, rfl⟩, List.mem_append_left _
        (List.mem_of_mem_head? (Option.mem_def.mp hh))⟩
    rw [hcZ, List.mem_filter, hc'.mem_itemLegs]
    constructor
    · rintro ⟨h₁ | h₁, -⟩
      · exact absurd h₁ (fresh h hcupl)
      · exact h₁
    · intro h₁
      exact ⟨.inr h₁, by simpa using P.ghost_not_cups (n := h) |> fun f => fun hg => f hg hcupl⟩
  unfold ghostCapMap
  rw [← prod_cups_face dat.nodup sub hcn hN ℓ]
  refine ghostCapV_visit _ _ (c.filter fun p => !p.1.isEmpty) w.R (fun n => ?_) (fun n hn => ?_)
    (fun n hn hng => ?_) (fun n hn hng => ?_) hF ℓ
  · rw [hNZ, itemLegs_strip_reading, hc'.mem_itemLegs, hcn_mem]
  · exact hcupG n ((hcn_mem n).mp hn)
  · show n ∈ itemLegs ((X.canon Kt).deco.reading w.ds)
    rw [hcX]
    rw [itemLegs_strip_reading] at hn
    exact List.mem_filter.mpr ⟨hn, by have h : n ∉ X.strip.ghostLegsAll := hng; simpa using h⟩
  · show n ∈ itemLegs ((Z.canon Kt).deco.reading w.ds)
    rw [hcZ]
    rw [hNZ] at hn
    exact List.mem_filter.mpr ⟨hn, by have h : n ∉ X.strip.ghostLegsAll := hng; simpa using h⟩

/-- **The outer face across the clearing.** -/
theorem outer_rel {ds₀ : List Dt} (hp : X.pieces = [.face ds₀]) (ℓ : ℕ → ℕ) :
    (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).outerMap
        ((itemLegs (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).frame.outerReading).map ℓ) =
      (X.canon Kt).outerMap ((itemLegs (X.canon Kt).frame.outerReading).map (ℓ ∘ id)) *
        ((cupsIn (T.pushNF blk [] []).2
          (itemLegs (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).frame.outerReading)).map
          fun y => joinVal y.2.1 y.2.2 ℓ).prod := by
  have dat := P.data.2.2.1
  set cups := cupPairs (T.pushNF blk [] []).2 with hcups
  set Z := (X.bigonRootNext x ds T blk).graftOutNext x ds gs rest with hZ
  set Y := X.vertCups P.pre P.post x ds (.copy (CForest.ofList (T.pushNF blk [] []).1)) P.ci cups with hY
  have eYB : X.bigonRootNext x ds T blk = Y := bigonRootNext_eq _ _ _ _ _
  have hpY : Y.pieces = [.face ds₀] := hp
  have hpZ : Z.pieces = [.face ds₀] := by rw [hZ, P.graftEq, eYB]; exact hpY
  have hds : ds₀ ∈ X.whites.map (·.ds) ++ facePieces X.pieces :=
    List.mem_append_right _ (by rw [hp]; exact List.mem_singleton_self _)
  have hdsZ : ds₀ ∈ Z.whites.map (·.ds) ++ facePieces Z.pieces :=
    List.mem_append_right _ (by rw [hpZ]; exact List.mem_singleton_self _)
  have hcyc : IsCycleList (facePerm X.S) ds₀ := (P.inv.records.outerCycle ds₀ (by rw [hp]; simp [facePieces])).1
  obtain ⟨c, hc, hperm⟩ := dat.outer_cupsIn_perm P.inv
  have sub : ∀ p ∈ c, p ∈ cups := fun p hp' => by
    obtain ⟨L, hL, hpL⟩ := List.mem_flatMap.mp (hperm.mem_iff.mp hp')
    obtain ⟨w, w', hp''⟩ := mem_readingCups hpL
    by_cases hb : X.black (X.S.right w') = true
    · simp [VertCupsData.cupsAt, hb] at hp''
    · simp only [VertCupsData.cupsAt, hb, Bool.false_eq_true, ↓reduceIte] at hp''
      by_cases hd : X.S.right w' ∈ ds
      · rw [dat.cupsEq]
        exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_, hd, rfl⟩, hp''⟩
      · rw [(dat.corners_off _ (Or.inl hd)).2] at hp''
        exact absurd hp'' List.not_mem_nil
  have freshO : ∀ m ∈ cupNames cups, m ∉ itemLegs X.frame.outerReading := fun m hm hm' =>
    dat.fresh m (P.inv.outer_legs m hm') hm
  have hOY : Z.frame.outerReading = Y.frame.outerReading := by
    have h := P.graftData.outerReading P.invY
    rw [hZ, P.graftEq, h, eYB]
  have hOZm : Z.outerMap = Y.outerMap := by rw [hZ, P.graftEq, eYB]; rfl
  have eZY : Z.deco.reading ds₀ = Y.deco.reading ds₀ := by rw [hZ, P.readingZ hcyc, eYB]
  have mZs : ∀ n, n ∈ itemLegs Z.strip.frame.outerReading ↔ n ∈ itemLegs (Z.deco.reading ds₀) := fun n => by
    rw [OState.strip_outerReading_legs hpZ, List.mem_rotate]
  have mXs : ∀ n, n ∈ itemLegs X.strip.frame.outerReading ↔ n ∈ itemLegs (X.deco.reading ds₀) := fun n => by
    rw [OState.strip_outerReading_legs hp, List.mem_rotate]
  have mY : ∀ n, n ∈ itemLegs Y.frame.outerReading ↔ n ∈ itemLegs (Y.deco.reading ds₀) := fun n => by
    rw [OState.outerReading_face hpY, mem_itemLegs_afterMark]
  have mX : ∀ n, n ∈ itemLegs X.frame.outerReading ↔ n ∈ itemLegs (X.deco.reading ds₀) := fun n => by
    rw [OState.outerReading_face hp, mem_itemLegs_afterMark]
  have mZc : ∀ n, n ∈ itemLegs Z.strip.canonBase.frame.outerReading ↔
      n ∈ itemLegs (Z.deco.reading ds₀) ∧ n ∉ X.strip.ghostLegsAll := fun n => by
    rw [OState.outerReading_face (st := Z.strip.canonBase) hpZ, mem_itemLegs_afterMark]
    show n ∈ itemLegs ((Z.canon Kt).deco.reading ds₀) ↔ _
    rw [canon_reading_legs P.invZ P.hfrZ hdsZ, P.ghostLegsAll_eq, List.mem_filter]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    exact Iff.rfl
  have mXc : ∀ n, n ∈ itemLegs X.strip.canonBase.frame.outerReading ↔
      n ∈ itemLegs (X.deco.reading ds₀) ∧ n ∉ X.strip.ghostLegsAll := fun n => by
    rw [OState.outerReading_face (st := X.strip.canonBase) hp, mem_itemLegs_afterMark]
    show n ∈ itemLegs ((X.canon Kt).deco.reading ds₀) ↔ _
    rw [canon_reading_legs P.inv P.hfr hds, List.mem_filter]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  have hcn : (cupNames c).Nodup := by
    have h := P.invY.outer_legs_nodup
    rw [eYB] at h
    exact (List.nodup_append.mp ((hc.legs_perm).nodup_iff.mp h)).2.1
  have hcupG : ∀ n ∈ cupNames c, n ∉ X.strip.ghostLegsAll := by
    intro n hn hg
    unfold cupNames at hn
    obtain ⟨p, hp', hnp⟩ := List.mem_flatMap.mp hn
    exact P.ghost_not_cups hg (List.mem_flatMap.mpr ⟨p, sub p hp', hnp⟩)
  have hN : ∀ y ∈ (T.pushNF blk [] []).2, ∀ h ∈ y.2.1.head?,
      (h ∈ itemLegs Z.strip.canonBase.frame.outerReading ↔ h ∈ cupNames c) := by
    intro y hy h hh
    have hcupl : h ∈ cupNames cups := by
      unfold cupNames
      rw [hcups]
      exact List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨y, hy, rfl⟩, List.mem_append_left _
        (List.mem_of_mem_head? (Option.mem_def.mp hh))⟩
    rw [mZc, eZY, ← mY, hc.mem_itemLegs]
    constructor
    · rintro ⟨h₁ | h₁, -⟩
      · exact absurd h₁ (freshO h hcupl)
      · exact h₁
    · intro h₁
      exact ⟨.inr h₁, fun hg => P.ghost_not_cups hg hcupl⟩
  have hcn_mem : ∀ n, n ∈ cupNames (c.filter fun p => !p.1.isEmpty) ↔ n ∈ cupNames c := by
    intro n
    unfold cupNames
    simp only [List.mem_flatMap, List.mem_filter]
    constructor
    · rintro ⟨p, ⟨hp', -⟩, hn⟩; exact ⟨p, hp', hn⟩
    · rintro ⟨p, hp', hn⟩
      by_cases he : p.1 = []
      · have h2 := dat.empty_cups p (sub p hp') he
        simp [he, h2] at hn
      · refine ⟨p, ⟨hp', ?_⟩, hn⟩
        cases h1 : p.1 with
        | nil => exact absurd h1 he
        | cons a as => rfl
  have hF : ∀ ℓ' : ℕ → ℕ, Z.stripMap ((itemLegs Z.strip.frame.outerReading).map ℓ') =
      X.stripMap ((itemLegs X.strip.frame.outerReading).map ℓ') * joinsVal (c.filter fun p => !p.1.isEmpty) ℓ' := by
    intro ℓ'
    rw [stripMap_names Z hpZ, stripMap_names X hp, hOZm, hOY]
    show insertCupsAt (orderCups (itemLegs Y.frame.outerReading) cups) (itemLegs Y.frame.outerReading) X.outerMap _ = _
    rw [orderCups_eq dat.nodup hc sub freshO,
      insertCupsAt_apply _ (hc.filter_ne_nil fun p hp' => dat.empty_cups p (sub p hp'))
        (fun p hp' => dat.lengths p (sub p (List.mem_of_mem_filter hp')))
        (fun p hp' => dat.first_fresh P.inv.outer_legs p (sub p (List.mem_of_mem_filter hp'))) ℓ']
    rfl
  show ghostCapMap (fun n => Kt.dim (Z.strip.ltr n).1) Z.strip.ghostList (itemLegs Z.strip.frame.outerReading)
      (itemLegs Z.strip.canonBase.frame.outerReading) Z.stripMap
      ((itemLegs Z.strip.canonBase.frame.outerReading).map ℓ) =
    ghostCapMap (fun n => Kt.dim (X.strip.ltr n).1) X.strip.ghostList (itemLegs X.strip.frame.outerReading)
      (itemLegs X.strip.canonBase.frame.outerReading) X.stripMap
      ((itemLegs X.strip.canonBase.frame.outerReading).map (ℓ ∘ id)) *
    ((cupsIn (T.pushNF blk [] []).2 (itemLegs Z.strip.canonBase.frame.outerReading)).map
      fun y => joinVal y.2.1 y.2.2 ℓ).prod
  rw [P.ghostList_eq, ← prod_cups_face dat.nodup sub hcn hN ℓ]
  unfold ghostCapMap
  refine ghostCapV_visit _ _ (c.filter fun p => !p.1.isEmpty) X.stripMap (fun n => ?_) (fun n hn => ?_)
    (fun n hn hng => ?_) (fun n hn hng => ?_) hF ℓ
  · rw [mZs, eZY, ← mY, hc.mem_itemLegs, mX, ← mXs, hcn_mem]
  · exact hcupG n ((hcn_mem n).mp hn)
  · exact (mXc n).mpr ⟨(mXs n).mp hn, hng⟩
  · exact (mZc n).mpr ⟨(mZs n).mp hn, hng⟩

end PlainClear

end SymPlGH.Paper.Section14Record

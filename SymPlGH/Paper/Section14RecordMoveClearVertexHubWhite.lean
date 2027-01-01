module

public import SymPlGH.Paper.Section14RecordMoveClearVertexHubOuter

/-!
# The inner faces across the clearing with the marks (proof of Theorem 14.10, `Clearing`)

An inner face reads no leg of a white corner of the vertex that the outer face reads (`HubClear.inner_not_outer`):
no side of a chain over a mark, no renamed leg, no cup around the marks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

theorem ghostCapV_noreads (ldim : ℕ → ℕ) (A E B : List CTree) (N : List ℕ) (F : (ℕ → ℕ) → ℂ) (b : ℕ → ℕ)
    (hE : readers E N = []) : ghostCapV ldim (A ++ (E ++ B)) N F b = ghostCapV ldim (A ++ B) N F b := by
  unfold ghostCapV
  rw [readers_append, readers_append, readers_append, hE, List.nil_append]

omit [Fintype Dt] in
theorem uinv_reading_seg_cv {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
    {Dt : Type} [Fintype Dt] [DecidableEq Dt] {t : OState Dt} (hu : UInv Kt letters decs PM t)
    {L : List Dt} (hL : L ∈ t.whites.map (·.ds) ++ facePieces t.pieces) {n : ℕ} {c : Dt}
    (hn : n ∈ itemLegs (t.deco.reading L)) (hc : t.black c = false) (hnc : Sum.inl n ∈ t.seg c) :
    t.S.right c ∈ L := by
  rcases Deco.mem_reading' _ (mem_itemLegs.mp hn) with ⟨w, hw, h⟩ | ⟨w', hw', h⟩
  · obtain ⟨m, hm, e⟩ := List.mem_map.mp h
    rw [Sum.inl.inj e] at hm
    exact (uinv_seg_leg_not_fringe hu hc hnc (uinv_right_black hu hL hw) hm).elim
  · have hb : t.black (t.S.right w') = false := by rw [OState.black_right]; exact uinv_face_white hu hL w' hw'
    have e := uinv_seg_leg_unique hu hc hb hnc h
    show t.S.right c ∈ L
    rw [e, t.C.pairInvolutive]; exact hw'

namespace HubClear

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {X : OState Dt} {x : Dt} {ds : List Dt} {T : CTree} {blk : StripStack → List ℕ → List (List ℕ × List ℕ)}
  {gs rest : List CTree} (P : HubClear Kt letters decs PM X x ds T blk gs rest)
include P

/-- **An inner face reads no leg of a white corner of the vertex read by the outer face.** -/
theorem inner_not_outer {ds₀ : List Dt} (hp : X.pieces = [.face ds₀]) (hsup : Supply X.ltr) {w : WRec Dt}
    (hw : w ∈ X.whites) {y : Dt} (hyw : X.black y = false) (hyo : ∃ w' ∈ ds₀, X.S.right w' = y) {n : ℕ}
    (hn : n ∈ itemLegs (P.ci y)) : n ∉ itemLegs ((X.bigonRootNext x ds T blk).deco.reading w.ds) := by
  intro hr
  set Y := X.bigonRootNext x ds T blk with hY
  have hpY : Y.pieces = [.face ds₀] := by rw [hY, bigonRootNext_eq]; exact hp
  have hsupY : Supply Y.ltr := by rw [hY, bigonRootNext_eq]; exact hsup
  have hu := OState.uinv_strip P.invY hsupY hpY
  have hwY : Y.strip.whites.map (·.ds) = X.whites.map (·.ds) := by
    rw [hY, bigonRootNext_eq]
    simp only [OState.strip, vertCups_whites, List.map_map]
    rfl
  have hL₁ : w.ds ∈ Y.strip.whites.map (·.ds) ++ facePieces Y.strip.pieces := by
    rw [hwY]; exact List.mem_append_left _ (List.mem_map_of_mem hw)
  have hL₂ : ds₀ ∈ Y.strip.whites.map (·.ds) ++ facePieces Y.strip.pieces := by
    refine List.mem_append_right _ ?_
    show ds₀ ∈ facePieces Y.pieces
    rw [hpY]; simp [facePieces]
  have hcy : Y.strip.black y = false := hyw
  have hsy : Sum.inl n ∈ Y.strip.seg y := by
    show Sum.inl n ∈ (Y.seg y).filter notMark
    rw [hY, P.seg_Y hyw]
    exact List.mem_filter.mpr ⟨mem_itemLegs.mp hn, by simp [notMark]⟩
  have h₁ := uinv_reading_seg_cv hu hL₁ (by rw [itemLegs_strip_reading]; exact hr) hcy hsy
  have h₂ := uinv_reading_seg_cv hu hL₂ (by rw [itemLegs_strip_reading]; exact P.corner_reading hyw hyo n hn) hcy hsy
  have hnd := hu.records.faceNodup
  rw [List.flatten_append, List.nodup_append] at hnd
  exact hnd.2.2 _ (List.mem_flatten.mpr ⟨w.ds, List.mem_append_right _ (by rw [hwY]; exact List.mem_map_of_mem hw),
    h₁⟩) _
    (List.mem_flatten.mpr ⟨ds₀, by show ds₀ ∈ facePieces Y.pieces; rw [hpY]; simp [facePieces], h₂⟩) rfl

/-- **An inner face across the clearing with the marks**, before the renaming and the cups around the marks. -/
theorem white_core {ds₀ : List Dt} (hp : X.pieces = [.face ds₀]) (hsup : Supply X.ltr) {w : WRec Dt}
    (hw : w ∈ X.whites) (ℓ : ℕ → ℕ) :
    ghostCapMap (fun n => Kt.dim (X.ltr n).1) ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.ghostList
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
    rw [canon_reading_legs P.invZ P.hfrZ hLZ, P.readingZ hcyc, eY]
    refine List.filter_congr fun n hn => ?_
    rw [P.ghostLegsAll_Z, P.ghostLegsAll_X]
    have hng : n ∉ ghostLegs (gs ++ rest) := fun hg => by
      obtain ⟨y, -, hyw, hny, hyo⟩ := P.ghost_outer hp n hg
      exact P.inner_not_outer hp hsup hw hyw hyo hny (by rw [eY]; exact hn)
    simp only [List.mem_append, hng, false_or]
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
  have hGZ : ∀ (F : (ℕ → ℕ) → ℂ) (b : ℕ → ℕ), ghostCapV (fun n => Kt.dim (X.ltr n).1) Z.strip.ghostList
      (itemLegs (Z.strip.deco.reading w.ds)) F b =
      ghostCapV (fun n => Kt.dim (X.ltr n).1) X.strip.ghostList (itemLegs (Z.strip.deco.reading w.ds)) F b := by
    intro F b
    have hr : readers P.gM (itemLegs (Z.strip.deco.reading w.ds)) = [] := by
      refine List.filter_eq_nil_iff.mpr fun g hg => ?_
      simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and, Bool.not_eq_true]
      intro n hn hnr
      have hg' : n ∈ ghostLegs (gs ++ rest) := by
        rw [← P.gM_legs]; exact List.mem_flatMap.mpr ⟨g, hg, hn⟩
      obtain ⟨y, -, hyw, hny, hyo⟩ := P.ghost_outer hp n hg'
      exact P.inner_not_outer hp hsup hw hyw hyo hny (by rw [hNZ] at hnr; rw [eY]; exact hnr)
    rw [P.ghostList_Z, P.ghostList_X, ghostCapV_noreads _ _ _ _ _ _ _ hr, ghostCapV_legless _ _ _ _ P.T_ghosts]
  rw [hGZ, ← prod_cups_face dat.nodup sub hcn hN ℓ]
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



/-- **An inner face across the clearing with the marks.** -/
theorem white_rel_hub {ds₀ : List Dt} (hp : X.pieces = [.face ds₀]) (hsup : Supply X.ltr)
    {cu₁ M M' cu₂ : List (Word × List ℕ × List ℕ)} {Ax Bx Bn : List ℕ} (hH : HubDropAt P cu₁ M M' cu₂ Ax Bx Bn)
    {w : WRec Dt} (hw : w ∈ X.whites) (ℓ : ℕ → ℕ) :
    ghostCapMap (fun n => Kt.dim (X.ltr n).1) ((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.ghostList
        (itemLegs (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.deco.reading w.ds))
        (itemLegs (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).strip.canonBase.deco.reading w.ds))
        (insertCupsAt (orderCups (itemLegs ((X.vertCups₁ P.pre P.post x ds
            (.copy (CForest.ofList (T.pushNF blk [] []).1)) P.ci (cupPairs (T.pushNF blk [] []).2)).deco.reading w.ds))
            (cupPairs (T.pushNF blk [] []).2))
          (itemLegs ((X.vertCups₁ P.pre P.post x ds (.copy (CForest.ofList (T.pushNF blk [] []).1)) P.ci
            (cupPairs (T.pushNF blk [] []).2)).deco.reading w.ds)) w.R)
        ((itemLegs ((((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).deco.reading w.ds)).map ℓ) =
      ghostCapMap (fun n => Kt.dim (X.ltr n).1) X.strip.ghostList (itemLegs (X.strip.deco.reading w.ds))
          (itemLegs (X.strip.canonBase.deco.reading w.ds)) w.R
          ((itemLegs ((X.canon Kt).deco.reading w.ds)).map (ℓ ∘ renameLegs Ax Bx)) *
        ((cupsIn (cu₁ ++ M' ++ cu₂)
          (itemLegs ((((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).deco.reading w.ds))).map
          fun y => joinVal y.2.1 y.2.2 ℓ).prod := by
  set Z := (X.bigonRootNext x ds T blk).graftOutNext x ds gs rest with hZ
  have hL : w.ds ∈ X.whites.map (·.ds) ++ facePieces X.pieces :=
    List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
  have hcyc : IsCycleList (facePerm X.S) w.ds := (P.inv.records.whiteCycle w.ds (List.mem_map_of_mem hw)).1
  have hLZ : w.ds ∈ Z.whites.map (·.ds) ++ facePieces Z.pieces := by
    have e₁ : Z.whites.map (·.ds) = X.whites.map (·.ds) := by
      rw [hZ, P.graftEq, bigonRootNext_eq]
      simp only [graftOut_fields, vertCups_whites, List.map_map]
      rfl
    have e₂ : Z.pieces = X.pieces := by rw [hZ, P.graftEq, bigonRootNext_eq]; rfl
    rw [e₁, e₂]; exact hL
  -- the inner face reads nothing of the corners read by the outer face
  have hout : ∀ y, X.black y = false → (∃ w' ∈ ds₀, X.S.right w' = y) → ∀ n ∈ itemLegs (P.ci y),
      n ∉ itemLegs ((X.bigonRootNext x ds T blk).deco.reading w.ds) := fun y hyw hyo n hn =>
    P.inner_not_outer hp hsup hw hyw hyo hn
  have hZY : ∀ n ∈ itemLegs ((Z.canon Kt).deco.reading w.ds),
      n ∈ itemLegs ((X.bigonRootNext x ds T blk).deco.reading w.ds) := fun n hn => by
    rw [canon_reading_legs P.invZ P.hfrZ hLZ, P.readingZ hcyc] at hn
    exact (List.mem_filter.mp hn).1
  have hXY : ∀ n ∈ itemLegs ((X.canon Kt).deco.reading w.ds),
      n ∈ itemLegs ((X.bigonRootNext x ds T blk).deco.reading w.ds) := fun n hn => by
    rw [canon_reading_legs P.inv P.hfr hL] at hn
    have hc := P.data.2.2.1.reading_cupsIn w.ds
    rw [bigonRootNext_eq]
    exact (hc.mem_itemLegs n).mpr (.inl (List.mem_filter.mp hn).1)
  have hσ : (itemLegs ((X.canon Kt).deco.reading w.ds)).map (ℓ ∘ renameLegs Ax Bx) =
      (itemLegs ((X.canon Kt).deco.reading w.ds)).map ℓ := by
    refine List.map_congr_left fun n hn => ?_
    simp only [Function.comp]
    refine congrArg ℓ (renameLegs_of_not_mem Bx fun hA => ?_)
    obtain ⟨y, -, hyw, hny, hyo⟩ := P.ghost_outer hp n (hH.val.1 n hA)
    exact hout y hyw hyo n hny (hXY n hn)
  have hMn : ∀ y ∈ M ++ M', ∀ h ∈ y.2.1, h ∉ itemLegs ((Z.canon Kt).deco.reading w.ds) := by
    intro y hy h hh hZ'
    have hM : ∃ y₀ ∈ M, h ∈ y₀.2.1 ++ y₀.2.2 := by
      rcases List.mem_append.mp hy with hy | hy
      · exact ⟨y, hy, List.mem_append_left _ hh⟩
      · have := hH.mM h (List.mem_flatMap.mpr ⟨y, hy, List.mem_append_left _ hh⟩)
        obtain ⟨y₀, hy₀, h₀⟩ := List.mem_flatMap.mp this
        exact ⟨y₀, hy₀, h₀⟩
    obtain ⟨y₀, hy₀, h₀⟩ := hM
    obtain ⟨z, -, hzw, hzo, hz⟩ := P.cupM_corner hp hH y₀ hy₀ h h₀
    exact hout z hzw hzo h (hz h h₀) (hZY h hZ')
  have hcupsIn : ∀ L : List (Word × List ℕ × List ℕ), (∀ y ∈ L, ∀ h ∈ y.2.1,
      h ∉ itemLegs ((Z.canon Kt).deco.reading w.ds)) →
      cupsIn L (itemLegs ((Z.canon Kt).deco.reading w.ds)) = [] := by
    intro L hL'
    refine List.filter_eq_nil_iff.mpr fun y hy => ?_
    cases e : y.2.1.head? with
    | none => simp
    | some h =>
      simp only [Option.any_some, decide_eq_true_eq]
      exact hL' y hy h (List.mem_of_mem_head? e)
  have hcu : cupsIn (T.pushNF blk [] []).2 (itemLegs ((Z.canon Kt).deco.reading w.ds)) =
      cupsIn (cu₁ ++ M' ++ cu₂) (itemLegs ((Z.canon Kt).deco.reading w.ds)) := by
    have h₁ := hcupsIn M fun y hy => hMn y (List.mem_append_left _ hy)
    have h₂ := hcupsIn M' fun y hy => hMn y (List.mem_append_right _ hy)
    rw [hH.cups]
    unfold cupsIn at h₁ h₂ ⊢
    simp only [List.filter_append, h₁, h₂]
  rw [hσ, ← hcu]
  exact P.white_core hp hsup hw ℓ

end HubClear

end SymPlGH.Paper.Section14Record

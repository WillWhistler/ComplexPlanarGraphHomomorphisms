module

public import SymPlGH.Decision.Even.Open.StateVertCups

/-!
# The regions after a vertex tree is replaced with cups

Section 14 (the passage through a COPY vertex, summed over the new legs; each remaining or inserted leg
is again read once): after a vertex tree is replaced with
cups in its white corners (`OState.vertCups`), every cup lies in exactly one white region, so the product of the
region
maps and the outer content gains exactly the indicators joining the two sides of every cup
(`VertCupsData.region_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-- The join value of two empty lists is one. -/
theorem joinVal_nil_nil (ℓ : ℕ → ℕ) : joinVal [] [] ℓ = 1 := by simp [joinVal]

/-- Cups without legs join nothing. -/
theorem prod_joinVal_filter : ∀ (c : List (List ℕ × List ℕ)), (∀ p ∈ c, p.1 = [] → p.2 = []) → ∀ ℓ : ℕ → ℕ,
    ((c.filter fun p => !p.1.isEmpty).map fun p => joinVal p.1 p.2 ℓ).prod =
      (c.map fun p => joinVal p.1 p.2 ℓ).prod
  | [], _, _ => rfl
  | (yf, ys) :: c, h, ℓ => by
      have ih := prod_joinVal_filter c (fun p hp => h p (List.mem_cons_of_mem _ hp)) ℓ
      cases yf with
      | nil =>
          have hys : ys = [] := h _ List.mem_cons_self rfl
          subst hys
          simp [ih, joinVal_nil_nil]
      | cons y yt => simp [ih]

variable {D : Type}

/-- **The cups read in a run of entries** are the cups of the darts before each entry. -/
theorem chainCups_perm (F : D → List (List ℕ × List ℕ)) : ∀ (q : D) (L : List D), L ≠ [] →
    (chainCups (fun _ w' => F w') q L).Perm ((q :: L.dropLast).map F).flatten
  | _, [], h => absurd rfl h
  | q, [w], _ => by simp [chainCups]
  | q, w :: w' :: ws, _ => by
      have ih := chainCups_perm F w (w' :: ws) (List.cons_ne_nil _ _)
      show (chainCups (fun _ w' => F w') w (w' :: ws) ++ F q).Perm _
      rw [List.dropLast_cons_cons, List.map_cons, List.flatten_cons]
      exact (ih.append_right _).trans List.perm_append_comm

/-- **The cups read in a white face** are the cups of its darts. -/
theorem readingCups_perm (F : D → List (List ℕ × List ℕ)) (L : List D) :
    (readingCups (fun _ w' => F w') L).Perm (L.map F).flatten := by
  unfold readingCups
  cases hg : L.getLast? with
  | none =>
      rw [List.getLast?_eq_none_iff] at hg
      subst hg
      exact List.Perm.refl _
  | some g =>
      have hne : L ≠ [] := fun e => by rw [e] at hg; cases hg
      have hgl : L.getLast hne = g := by
        rw [List.getLast?_eq_some_getLast hne] at hg
        exact Option.some.inj hg
      refine (chainCups_perm F g L hne).trans ?_
      have hL : (g :: L.dropLast).Perm L := by
        have e : L.dropLast ++ [g] = L := by rw [← hgl]; exact List.dropLast_append_getLast hne
        exact (List.perm_append_comm (l₁ := [g]) (l₂ := L.dropLast)).trans (by rw [e])
      exact (hL.map F).flatten

/-- **A reading with cups inserted, read from a mark**, keeps its cups, in another order. -/
theorem CupsIn.afterMark_perm {rd rd' : List Item} {c : List (List ℕ × List ℕ)} (h : CupsIn rd rd' c) {m : ℕ}
    (hm : Sum.inr m ∈ rd) : ∃ c', CupsIn (afterMark rd m) (afterMark rd' m) c' ∧ c'.Perm c := by
  have hsplit := eq_take_idxOf_append hm
  have hnot := not_mem_take_idxOf (Sum.inr m) rd
  rw [hsplit] at h
  obtain ⟨X', Y', c₁, c₂, e, ec, h₁, h₂⟩ := CupsIn.split_at_item h
  have hnot' : Sum.inr m ∉ X' := fun hx => by
    rcases h₁.mem_or_leg _ hx with h' | ⟨n, hn⟩
    · exact hnot h'
    · cases hn
  refine ⟨c₂ ++ c₁, ?_, by rw [ec]; exact List.perm_append_comm⟩
  rw [hsplit, afterMark_split hnot, e, afterMark_split hnot']
  have := (h₂.append h₁).append (CupsIn.refl [Sum.inr m])
  rwa [List.append_nil] at this

/-- Black corners carry no cups. -/
theorem flatten_map_filter_white {black : D → Bool} {cx : D → List (List ℕ × List ℕ)} :
    ∀ (l : List D), (∀ e ∈ l, black e = true → cx e = []) →
      ((l.filter fun e => !black e).map (fun e => if black e then [] else cx e)).flatten = (l.map cx).flatten
  | [], _ => rfl
  | e :: l, h => by
      have ih := flatten_map_filter_white l fun x hx hb => h x (List.mem_cons_of_mem _ hx) hb
      by_cases hb : black e = true
      · have : cx e = [] := h e List.mem_cons_self hb
        simp [hb, this, ih]
      · have hb' : black e = false := by simpa using hb
        simp [hb', ih]

variable [Fintype D] [DecidableEq D]

section Value

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pre post : List (VRec D)} {r : D} {ds : List D}
  {T T' : CTree} {ci' : D → List Item} {cx : D → List (List ℕ × List ℕ)} {cups : List (List ℕ × List ℕ)}
  (dat : VertCupsData Kt letters decs st pre post r ds T T' ci' cx cups)

/-- The cups of the darts before the entries of the white faces. -/
abbrev VertCupsData.cupsAt (st : OState D) (cx : D → List (List ℕ × List ℕ)) (w' : D) :
    List (List ℕ × List ℕ) :=
  if st.black (st.S.right w') then [] else cx (st.S.right w')

include inv dat in
/-- **The outer reading after the step** keeps the cups of its face pieces, in another order. -/
theorem VertCupsData.outer_cupsIn_perm :
    ∃ c, CupsIn st.frame.outerReading (st.vertCups pre post r ds T' ci' cups).frame.outerReading c ∧
      c.Perm ((facePieces st.pieces).flatMap
        (readingCups fun _ w' => VertCupsData.cupsAt st cx w')) := by
  have piece : ∀ P : Piece D, ∃ c, CupsIn (st.deco.pieceReading P)
      ((st.vertCups pre post r ds T' ci' cups).deco.pieceReading P) c ∧
      c.Perm ((facePieces [P]).flatMap (readingCups fun _ w' => VertCupsData.cupsAt st cx w')) := by
    intro P
    cases P with
    | face L => exact ⟨_, dat.reading_cupsIn L, by simp [facePieces]⟩
    | tree m t => exact ⟨[], CupsIn.refl _, by simp [facePieces]⟩
  rcases inv.pieces_shape with ⟨P, hP, h1, -⟩ | ⟨P₁, P₂, hP, h1, h2⟩
  · obtain ⟨c, hc, hperm⟩ := piece P
    obtain ⟨c', hc', hperm'⟩ := hc.afterMark_perm h1
    refine ⟨c', ?_, by rw [hP]; exact hperm'.trans hperm⟩
    have e₁ : st.frame.outerReading = afterMark (st.deco.pieceReading P) markOne := by
      simp only [Frame.outerReading, OState.frame, hP]
    have e₂ : (st.vertCups pre post r ds T' ci' cups).frame.outerReading =
        afterMark ((st.vertCups pre post r ds T' ci' cups).deco.pieceReading P) markOne := by
      show Frame.outerReading ⟨_, _, _, _, st.pieces, _, _, _, _⟩ = _
      simp only [Frame.outerReading, hP]
    rw [e₁, e₂]
    exact hc'
  · obtain ⟨c₁, hc₁, hp₁⟩ := piece P₁
    obtain ⟨c₂, hc₂, hp₂⟩ := piece P₂
    obtain ⟨c₁', hc₁', hp₁'⟩ := hc₁.afterMark_perm h1
    obtain ⟨c₂', hc₂', hp₂'⟩ := hc₂.afterMark_perm h2
    refine ⟨c₁' ++ c₂', ?_, ?_⟩
    · have e₁ : st.frame.outerReading = afterMark (st.deco.pieceReading P₁) markOne ++
          afterMark (st.deco.pieceReading P₂) markTwo := by
        simp only [Frame.outerReading, OState.frame, hP]
      have e₂ : (st.vertCups pre post r ds T' ci' cups).frame.outerReading =
          afterMark ((st.vertCups pre post r ds T' ci' cups).deco.pieceReading P₁) markOne ++
            afterMark ((st.vertCups pre post r ds T' ci' cups).deco.pieceReading P₂) markTwo := by
        show Frame.outerReading ⟨_, _, _, _, st.pieces, _, _, _, _⟩ = _
        simp only [Frame.outerReading, hP]
      rw [e₁, e₂]
      exact hc₁'.append hc₂'
    · have hsplit : (facePieces [P₁, P₂]).flatMap (readingCups fun _ w' => VertCupsData.cupsAt st cx w') =
          (facePieces [P₁]).flatMap (readingCups fun _ w' => VertCupsData.cupsAt st cx w') ++
            (facePieces [P₂]).flatMap (readingCups fun _ w' => VertCupsData.cupsAt st cx w') := by
        cases P₁ <;> cases P₂ <;> simp [facePieces]
      rw [hP, hsplit]
      exact (hp₁'.trans hp₁).append (hp₂'.trans hp₂)

include inv dat in
/-- The darts of the vertex are distinct. -/
theorem VertCupsData.nodup_ds : ds.Nodup := (List.nodup_cons.mp (inv.vert_nodup dat.mem)).2

include inv dat in
/-- **Every cup lies in exactly one white region**: the cups of the darts of all white faces are the cups of the
step. -/
theorem VertCupsData.cups_perm :
    (((st.whites.map (·.ds) ++ facePieces st.pieces).flatten).map (VertCupsData.cupsAt st cx)).flatten.Perm cups := by
  set W := (st.whites.map (·.ds) ++ facePieces st.pieces).flatten with hW
  have inv' : Function.Involutive st.S.right := st.C.pairInvolutive
  have hWnd : W.Nodup := by
    have h := inv.records.faceNodup
    rw [List.flatten_append, List.flatten_append] at h
    have := (List.nodup_append.mp h)
    rw [hW, List.flatten_append]
    exact List.nodup_append.mpr ⟨(List.nodup_append.mp this.1).2.1, this.2.1, fun a ha b hb =>
      this.2.2 a (List.mem_append_right _ ha) b hb⟩
  have hRnd : (W.map st.S.right).Nodup := hWnd.map fun a b e => by rw [← inv' a, e, inv' b]
  -- the white corners of the vertex, read across their edges
  have whiteIn : ∀ e ∈ ds.filter (fun e => !st.black e), e ∈ W.map st.S.right := by
    intro e he
    obtain ⟨hd, hb⟩ := List.mem_filter.mp he
    have hb' : st.black e = false := by simpa using hb
    have colour : st.C.faceColour (st.S.right e) = false := by
      have h₁ := st.C.colour_at_next_vertex e
      have h₂ := st.C.colourAcrossEdge e
      change st.C.faceColour (st.S.left e) = false at hb'
      rw [hb'] at h₁
      rw [h₂]
      cases hc : st.C.faceColour e
      · rw [hc] at h₁; exact absurd h₁ (by decide)
      · rfl
    have cover := inv.records.face_cover (st.S.right e)
    rw [List.flatten_append, List.flatten_append, List.mem_append, List.mem_append] at cover
    have hin : st.S.right e ∈ W := by
      rcases cover with (h | h) | h
      · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp h
        rw [(inv.records.blackCycle L hL).2 _ hxL] at colour
        exact absurd colour (by decide)
      · rw [hW, List.flatten_append]; exact List.mem_append_left _ h
      · rw [hW, List.flatten_append]; exact List.mem_append_right _ h
    exact List.mem_map.mpr ⟨_, hin, inv' e⟩
  obtain ⟨l, hl, hsub⟩ := List.subperm_of_subset ((dat.nodup_ds inv).filter _) whiteIn
  obtain ⟨rest, hrest⟩ := hsub.exists_perm_append
  have hperm : (W.map st.S.right).Perm (ds.filter (fun e => !st.black e) ++ rest) :=
    hrest.trans (hl.append_right _)
  set G : D → List (List ℕ × List ℕ) := fun e => if st.black e then [] else cx e with hG
  have hF : W.map (VertCupsData.cupsAt st cx) = (W.map st.S.right).map G := by
    rw [List.map_map]; rfl
  have restNil : ∀ x ∈ rest, G x = [] := by
    intro x hx
    by_cases hb : st.black x = true
    · simp [hG, hb]
    · have hb' : st.black x = false := by simpa using hb
      have hxd : x ∉ ds := by
        intro hxd
        have hxf : x ∈ ds.filter (fun e => !st.black e) := List.mem_filter.mpr ⟨hxd, by simp [hb']⟩
        have nd := hperm.nodup_iff.mp hRnd
        exact (List.nodup_append.mp nd).2.2 x hxf x hx rfl
      simp [hG, hb', (dat.corners_off x (Or.inl hxd)).2]
  have hfilter : ((ds.filter fun e => !st.black e).map G).flatten = (ds.map cx).flatten :=
    flatten_map_filter_white ds fun e _ hb => (dat.corners_off e (Or.inr hb)).2
  rw [hF]
  refine ((hperm.map G).flatten).trans ?_
  rw [List.map_append, List.flatten_append, hfilter, dat.cupsEq]
  have : (rest.map G).flatten = [] := by
    rw [List.flatten_eq_nil_iff]
    intro l hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    exact restNil x hx
  rw [this, List.append_nil]

include dat in
/-- The two sides of every cup have one length. -/
theorem VertCupsData.lengths : ∀ p ∈ cups, p.2.length = p.1.length := by
  intro p hp
  obtain ⟨Y, hY, hYs⟩ := dat.letters_ok p hp
  have a := congrArg List.length hY
  have b := congrArg List.length hYs
  simp only [List.length_map] at a b
  rw [b, a]

omit [Fintype D] [DecidableEq D] in
/-- A product over a flattened list of lists. -/
theorem prod_map_flatMap {α β : Type} (f : β → ℂ) : ∀ (l : List α) (g : α → List β),
    ((l.flatMap g).map f).prod = (l.map fun a => ((g a).map f).prod).prod
  | [], _ => rfl
  | a :: l, g => by simp [List.flatMap_cons, List.prod_append, prod_map_flatMap f l g]

omit [Fintype D] [DecidableEq D] in
/-- Images of a list related entry by entry have related concatenations. -/
theorem perm_flatMap_of_forall {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, (f a).Perm (g a)) →
    (l.flatMap f).Perm (l.flatMap g)
  | [], _ => List.Perm.refl _
  | a :: l, h => by
      rw [List.flatMap_cons, List.flatMap_cons]
      exact (h a List.mem_cons_self).append (perm_flatMap_of_forall fun b hb => h b (List.mem_cons_of_mem _ hb))

omit [Fintype D] [DecidableEq D] in
/-- The images of the darts of several lists. -/
theorem flatMap_map_flatten (F : D → List (List ℕ × List ℕ)) : ∀ Ls : List (List D),
    (Ls.flatMap fun L => (L.map F).flatten) = (Ls.flatten.map F).flatten
  | [] => rfl
  | L :: Ls => by
      rw [List.flatMap_cons, flatMap_map_flatten F Ls, List.flatten_cons, List.map_append, List.flatten_append]

include inv dat in
/-- **The regions after the step** gain exactly the indicators joining the two sides of every cup. -/
theorem VertCupsData.region_value (κ ℓ ℓ' : ℕ → ℕ) (hℓ : ∀ n, n ∉ cupNames cups → ℓ' n = ℓ n) :
    (st.vertCups pre post r ds T' ci' cups).frame.regionProd ℓ' *
        (st.vertCups pre post r ds T' ci' cups).frame.outerVal Kt κ ℓ' =
      st.frame.regionProd ℓ * st.frame.outerVal Kt κ ℓ * (cups.map fun p => joinVal p.1 p.2 ℓ').prod := by
  set F : D → List (List ℕ × List ℕ) := VertCupsData.cupsAt st cx with hF
  set J : List (List ℕ × List ℕ) → ℂ := fun c => (c.map fun p => joinVal p.1 p.2 ℓ').prod with hJ
  have oldLegs : ∀ {o : List Item}, (∀ n ∈ itemLegs o, n ∈ st.legs) → (itemLegs o).map ℓ' = (itemLegs o).map ℓ :=
    fun ho => List.map_congr_left fun n hn => hℓ n fun h => dat.fresh n (ho n hn) h
  -- the inner regions
  have white : ∀ w ∈ st.whites,
      insertCupsAt (orderCups (itemLegs ((st.vertCups pre post r ds T' ci' cups).deco.reading w.ds)) cups)
          (itemLegs ((st.vertCups pre post r ds T' ci' cups).deco.reading w.ds)) w.R
          ((itemLegs ((st.vertCups pre post r ds T' ci' cups).deco.reading w.ds)).map ℓ') =
        w.R ((itemLegs (st.deco.reading w.ds)).map ℓ) * J (readingCups (fun _ w' => F w') w.ds) := by
    intro w hw
    have hL : w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
      List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
    have hc := dat.reading_cupsIn w.ds
    have sub := dat.readingCups_sub w.ds
    have fresh : ∀ m ∈ cupNames cups, m ∉ itemLegs (st.deco.reading w.ds) := fun m hm hm' =>
      dat.fresh m (inv.reading_legs hL m hm') hm
    rw [orderCups_eq dat.nodup hc sub fresh,
      insertCupsAt_apply _ (hc.filter_ne_nil fun p hp => dat.empty_cups p (sub p hp))
        (fun p hp => dat.lengths p (sub p (List.mem_of_mem_filter hp)))
        (fun p hp => dat.first_fresh (inv.reading_legs hL) p (sub p (List.mem_of_mem_filter hp))) ℓ',
      prod_joinVal_filter _ (fun p hp => dat.empty_cups p (sub p hp)) ℓ', oldLegs (inv.reading_legs hL)]
  have hreg : (st.vertCups pre post r ds T' ci' cups).frame.regionProd ℓ' =
      st.frame.regionProd ℓ * (st.whites.map fun w => J (readingCups (fun _ w' => F w') w.ds)).prod := by
    unfold Frame.regionProd
    change ((st.whites.map _).map _).prod =
      (st.whites.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)).prod * _
    rw [List.map_map, ← List.prod_map_mul]
    congr 1
    exact List.map_congr_left fun w hw => white w hw
  -- the outer content
  obtain ⟨c, hc, hperm⟩ := dat.outer_cupsIn_perm inv
  have sub : ∀ p ∈ c, p ∈ cups := fun p hp => by
    obtain ⟨L, hL, hpL⟩ := List.mem_flatMap.mp (hperm.mem_iff.mp hp)
    obtain ⟨w, w', hp'⟩ := mem_readingCups hpL
    by_cases hb : st.black (st.S.right w') = true
    · simp [VertCupsData.cupsAt, hb] at hp'
    · simp only [VertCupsData.cupsAt, hb, Bool.false_eq_true, ↓reduceIte] at hp'
      by_cases hd : st.S.right w' ∈ ds
      · rw [dat.cupsEq]
        exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_, hd, rfl⟩, hp'⟩
      · rw [(dat.corners_off _ (Or.inl hd)).2] at hp'
        exact absurd hp' List.not_mem_nil
  have freshO : ∀ m ∈ cupNames cups, m ∉ itemLegs st.frame.outerReading := fun m hm hm' =>
    dat.fresh m (inv.outer_legs m hm') hm
  have hmap : (st.vertCups pre post r ds T' ci' cups).outerMap
      ((itemLegs (st.vertCups pre post r ds T' ci' cups).frame.outerReading).map ℓ') =
      st.outerMap ((itemLegs st.frame.outerReading).map ℓ) * J c := by
    change insertCupsAt (orderCups (itemLegs (st.vertCups pre post r ds T' ci' cups).frame.outerReading) cups)
      (itemLegs (st.vertCups pre post r ds T' ci' cups).frame.outerReading) st.outerMap _ = _
    rw [orderCups_eq dat.nodup hc sub freshO,
      insertCupsAt_apply _ (hc.filter_ne_nil fun p hp => dat.empty_cups p (sub p hp))
        (fun p hp => dat.lengths p (sub p (List.mem_of_mem_filter hp)))
        (fun p hp => dat.first_fresh inv.outer_legs p (sub p (List.mem_of_mem_filter hp))) ℓ',
      prod_joinVal_filter _ (fun p hp => dat.empty_cups p (sub p hp)) ℓ', oldLegs inv.outer_legs]
  have hpieces : ((st.vertCups pre post r ds T' ci' cups).frame.pieces.map fun P => pieceVal Kt P κ ℓ').prod =
      (st.frame.pieces.map fun P => pieceVal Kt P κ ℓ).prod := by
    change (st.pieces.map _).prod = (st.pieces.map _).prod
    congr 1
    refine List.map_congr_left fun P hP => ?_
    cases P with
    | face L => rfl
    | tree m t =>
        simp only [pieceVal]
        exact CTree.val_congr_legs t _ κ fun n hn => hℓ n fun h => dat.fresh n (inv.piece_legs hP n hn) h
  have hout : (st.vertCups pre post r ds T' ci' cups).frame.outerVal Kt κ ℓ' =
      st.frame.outerVal Kt κ ℓ * J c := by
    unfold Frame.outerVal
    rw [hpieces]
    change (st.pieces.map fun P => pieceVal Kt P κ ℓ).prod * (st.vertCups pre post r ds T' ci' cups).outerMap _ =
      (st.pieces.map fun P => pieceVal Kt P κ ℓ).prod * st.outerMap ((itemLegs st.frame.outerReading).map ℓ) * J c
    rw [hmap]
    ring
  -- every cup in exactly one region
  have hall : (st.whites.map fun w => J (readingCups (fun _ w' => F w') w.ds)).prod * J c =
      J cups := by
    have e₁ : (st.whites.map fun w => J (readingCups (fun _ w' => F w') w.ds)).prod =
        J (st.whites.flatMap fun w => readingCups (fun _ w' => F w') w.ds) := by
      simp only [hJ]
      rw [prod_map_flatMap]
    have hperm' : ((st.whites.flatMap fun w => readingCups (fun _ w' => F w') w.ds) ++ c).Perm cups := by
      refine List.Perm.trans ?_ (dat.cups_perm inv)
      rw [List.flatten_append, List.map_append, List.flatten_append]
      refine List.Perm.append ?_ (hperm.trans ?_)
      · refine (perm_flatMap_of_forall fun w _ => readingCups_perm F w.ds).trans ?_
        rw [← flatMap_map_flatten, List.flatMap_map]
      · refine (perm_flatMap_of_forall fun L _ => readingCups_perm F L).trans ?_
        rw [← flatMap_map_flatten]
    rw [e₁]
    simp only [hJ]
    rw [← List.prod_append, ← List.map_append]
    exact (hperm'.map _).prod_eq
  rw [hreg, hout, show (cups.map fun p => joinVal p.1 p.2 ℓ').prod = J cups from rfl, ← hall]
  ring

end Value

end SymPlGH.Decision.Even.Open

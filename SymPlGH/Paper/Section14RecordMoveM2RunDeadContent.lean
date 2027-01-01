module

public import SymPlGH.Paper.Section14RecordMoveM2RunCloseContent

/-!
# The contents after the contraction with a closing (Lemma 14.8 on records, proof of Lemma 14.23)

When the tree of `x` is a leg that ends nowhere and the moved interval has a piece, the contents after the move
are those after the cups, the content of the face of `ra` closed against the node for the dual of the string `Y` of
the pieces. The view of the face of `ra` reads `A`, the old interval `M` spelling `Y`, then `B₁`; after the move the
face reads, in runs of blocks of legs, the items of `A`, of the moved interval, then of `B₁`. The closed content has
the target items of `A`, the pieces and `B₁`, regrouped along the new reading, and reads its strings
(`m2_dead_contents`). Every other face keeps the legs of its view.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {r r' : Record} {d : ℕ}

theorem readingLegs_of_blocks (ws : WordProgram) (nm : Naming) {R : List RItem} {Ls : List (List (List ℕ))}
    (h : List.Forall₂ (fun it L => it.legs ws nm = L.flatten) R Ls) : readingLegs ws nm R = Ls.flatten.flatten := by
  induction h with
  | nil => rfl
  | cons h₁ _ ih =>
    simp only [readingLegs, List.flatMap_cons, List.flatten_cons] at ih ⊢
    rw [h₁, ih, List.flatten_append]

/-- **The contents after the contraction with a closing**: from the view of the contents of the record before it
(grouped target items, strings), the letters of the items before and after the move, the legs of the readings
after the move in runs of blocks at every face not holding `ra` (`hco`, `hlegs`), and at the face of `ra` the cut of
its view before and after the old interval spelling the string of the pieces, in runs of blocks with the moved
interval (`hDd`), whose legs read the string of the pieces (`hmov`). -/
theorem m2_dead_contents (hK : K.DetachedLocal) (hI : RunInvCore K r) (h : m2Core r d = some r')
    (hC₂ : RunInvCore K r') (hdead : r.m2Dead d = true)
    (hC'' : RunInvCore K (m2CloseStage true (r.m2CupTop d) (r.m2CloseAt d) (r.m2Wy d).2 r'))
    (view : List ℕ × List (List RItem) × ℕ → List RItem)
    (hV : ∀ f ∈ r.faces, ∃ its : List (List Item), r.exprLegs K f.2.2 = some ([], its.flatten) ∧
      List.Forall₂ (fun (it : RItem) l => (itemsWord r.program l).length = (r.program.word it.node).length)
        (view f) its ∧ (nodeValue K r f.2.2).tgt = (view f).flatMap r.itemWord)
    (hface : ∃ f ∈ r.faces, r.m2Ra d ∈ f.1) (hform : ∃ fm ∈ r.forms, fm.node = (r.m2CupFace d).2.2)
    (hcut : ∀ tgt, r.exprLegs K (r.m2CupFace d).2.2 = some ([], tgt) →
      ∃ s, splitItems r.program (r.m2Pos d) tgt = some s)
    (ltr : ℕ → Letter) (nm nm' : Naming)
    (hold : ∀ f ∈ r.faces, ∀ it ∈ view f, (it.legs r.program nm).map ltr = r.itemWord it)
    (hnew : ∀ f ∈ r.faces, ∀ it ∈ Record.faceReading (r.m2Face d f),
      (it.legs r'.program nm').map ltr = r'.itemWord it)
    (hlegs : ∀ f ∈ r.faces, r.m2Ra d ∉ f.1 →
      readingLegs r'.program nm' (Record.faceReading (r.m2Face d f)) = readingLegs r.program nm (view f))
    (hco : ∀ f ∈ r.faces, r.m2Ra d ∉ f.1 → ∃ Ls : List (List (List ℕ)),
      Ls.flatten = (view f).map (RItem.legs r.program nm) ∧
      List.Forall₂ (fun it L => it.legs r'.program nm' = L.flatten) (Record.faceReading (r.m2Face d f)) Ls)
    (hDd : ∀ f ∈ r.faces, r.m2Ra d ∈ f.1 → ∃ A M B₁, view f = A ++ M ++ B₁ ∧
      itemLetters r.program A = r.m2Pos d ∧
      M.flatMap r.itemWord = piecesWord r.program (intervalPieces (r.m2Fz d)) ∧
      ∃ Ls : List (List (List ℕ)),
        Ls.flatten = A.map (RItem.legs r.program nm) ++ (intervalItems (r.m2Fz d)).map (RItem.legs r'.program nm') ++
          B₁.map (RItem.legs r.program nm) ∧
        List.Forall₂ (fun it L => it.legs r'.program nm' = L.flatten) (Record.faceReading (r.m2Face d f)) Ls)
    (hmov : (readingLegs r'.program nm' (intervalItems (r.m2Fz d))).map ltr =
      piecesWord r.program (intervalPieces (r.m2Fz d))) :
    (m2CloseStage true (r.m2CupTop d) (r.m2CloseAt d) (r.m2Wy d).2 r').ContentItems K ∧
      ∀ f ∈ (m2CloseStage true (r.m2CupTop d) (r.m2CloseAt d) (r.m2Wy d).2 r').faces,
        (nodeValue K (m2CloseStage true (r.m2CupTop d) (r.m2CloseAt d) (r.m2Wy d).2 r') f.2.2).tgt =
        (Record.faceReading f).flatMap (m2CloseStage true (r.m2CupTop d) (r.m2CloseAt d) (r.m2Wy d).2 r').itemWord := by
  have hpn : r.m2Pn d ≠ [] := by
    simp only [Record.m2Dead, Bool.and_eq_true, decide_eq_true_eq] at hdead; exact hdead.2
  have hE := m2Core_extends h
  obtain ⟨more, hm⟩ := hE.program
  have hel : ∀ i < r.exprs.length, r'.exprLegs K i = r.exprLegs K i := fun i hi =>
    exprLegs_extend hK hE hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) i hi
  have hcont : ∀ f ∈ r.faces, f.2.2 < r.exprs.length := fun f hf => by
    obtain ⟨its, hl, -⟩ := hV f hf; exact lt_of_exprLegs_some hl
  have htopv : ∀ f ∈ r.faces, r.m2Ra d ∈ f.1 → (r.m2Face d f).2.2 = r.m2CupTop d := by
    intro f hf hra
    simp [Record.m2Face, hra, Record.m2CupTop, m2CupFace_eq hI hf hra]
  have htopge : r.exprs.length ≤ r.m2CupTop d := by
    unfold Record.m2CupTop cupChainTop
    rw [if_neg hpn]; have := List.length_pos_iff.mpr hpn; omega
  -- old target items keep their strings
  have hkeep : ∀ (l : List Item), (∀ x ∈ l, x.InProgram r.program) →
      itemsWord r'.program l = itemsWord r.program l := fun l hl => by
    rw [hm]; exact itemsWord_append_prog _ _ _ hl
  have hlenR : ∀ (R : List RItem) (Ls : List (List (List ℕ))),
      List.Forall₂ (fun it L => it.legs r'.program nm' = L.flatten) R Ls →
      List.Forall₂ (fun it L => (r'.program.word it.node).length = L.flatten.length) R Ls := by
    intro R Ls hR
    exact hR.imp fun it L e => by rw [← e, length_legs_m2c]
  have holdlen : ∀ {C : List RItem} {itsC : List (List Item)},
      List.Forall₂ (fun (it : RItem) l => (itemsWord r.program l).length = (r.program.word it.node).length)
        C itsC → (∀ l ∈ itsC, ∀ x ∈ l, x.InProgram r.program) →
      C.map (fun it => (it.legs r.program nm).length) = itsC.map fun l => (itemsWord r'.program l).length := by
    intro C itsC hC hCon
    induction hC with
    | nil => rfl
    | cons h₁ _ ih =>
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨by rw [length_legs_m2c, ← h₁, hkeep _ (hCon _ List.mem_cons_self)],
        ih fun l hl => hCon l (List.mem_cons_of_mem _ hl)⟩
  refine m2CloseStage_contents hK _ _ _ hC₂ hC'' ?_ ?_
  · -- a face not holding `ra`
    intro f' hf' hne
    rw [m2Core_faces_eq h] at hf'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    have hra : r.m2Ra d ∉ f.1 := fun hra => hne (htopv f hf hra)
    have hfirst : (r.m2Face d f).2.2 = f.2.2 := by simp [Record.m2Face, hra]
    obtain ⟨its, hlc, hF, hw⟩ := hV f hf
    have honl : ∀ l ∈ its, ∀ x ∈ l, x.InProgram r.program := fun l hl x hx =>
      itemsOn_of_wellTyped hI.typed _ _ hlc x (by simpa using List.mem_flatten.mpr ⟨l, hl, hx⟩)
    obtain ⟨Ls, hLs, hR⟩ := hco f hf hra
    have hab : ((view f).map (RItem.legs r.program nm)).map List.length =
        its.map fun l => (itemsWord r'.program l).length := by
      rw [List.map_map]; exact holdlen hF honl
    obtain ⟨its', e, hR'⟩ := items_regroup r'.program (fun it => (r'.program.word it.node).length) _ its hab hLs
      (hlenR _ _ hR)
    refine ⟨its', by rw [hfirst, hel _ (hcont f hf), hlc, e], hR', ?_⟩
    rw [hfirst, m2Core_tgt_old hK hI h (hcont f hf), hw, flatMap_letters (hold f hf),
      flatMap_letters (w := r'.itemWord) (hnew f hf), hlegs f hf hra]
  · -- the face of `ra`
    intro f' hf' htp
    rw [m2Core_faces_eq h] at hf'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    have hra : r.m2Ra d ∈ f.1 := by
      by_contra hra
      have hfirst : (r.m2Face d f).2.2 = f.2.2 := by simp [Record.m2Face, hra]
      have := hcont f hf
      omega
    obtain ⟨A, M, B₁, hv, hAl, hMw, Ls, hLs, hR⟩ := hDd f hf hra
    obtain ⟨its, hl, hF, hw⟩ := hV f hf
    rw [hv] at hF hw
    obtain ⟨itsA, itsM, itsB, hFA, hFB, hTop, h₁, h₂, h₃, hwA, hwB, hU, hon⟩ :=
      m2_dead_items hK hI h hC₂ hdead hf hra hform hcut hl hF hw hAl hMw
    have hmemA : ∀ x ∈ itsA.flatten, x.InProgram r.program := fun x hx => hon x (List.mem_append_left _ hx)
    have hmemB : ∀ x ∈ itsB.flatten, x.InProgram r.program := fun x hx =>
      hon x (List.mem_append_right _ (List.mem_append_right _ hx))
    set as := A.map (RItem.legs r.program nm) ++ (intervalItems (r.m2Fz d)).map (RItem.legs r'.program nm') ++
      B₁.map (RItem.legs r.program nm) with has
    set bs := itsA ++ (r.m2Pn d).map (fun p => [Item.node p false]) ++ itsB with hbs
    have hab : as.map List.length = bs.map fun l => (itemsWord r'.program l).length := by
      simp only [has, hbs, List.map_append, List.map_map]
      have hA := holdlen hFA fun l hl x hx => hmemA x (List.mem_flatten.mpr ⟨l, hl, hx⟩)
      have hB := holdlen hFB fun l hl x hx => hmemB x (List.mem_flatten.mpr ⟨l, hl, hx⟩)
      have hM : (intervalItems (r.m2Fz d)).map (List.length ∘ RItem.legs r'.program nm') =
          (r.m2Pn d).map ((fun l => (itemsWord r'.program l).length) ∘ fun p => [Item.node p false]) := by
        have := m2_moved_lengths hI h
        rw [show (List.length ∘ RItem.legs r'.program nm') = fun it => (r'.program.word it.node).length from
          funext fun it => length_legs_m2c _ _ it, this]
        refine List.map_congr_left fun p _ => ?_
        simp [itemsWord, Item.word]
      rw [show (List.length ∘ RItem.legs r.program nm) = fun it => (it.legs r.program nm).length from rfl, hA, hB,
        hM]
    obtain ⟨its', e, hR'⟩ := items_regroup r'.program (fun it => (r'.program.word it.node).length) as bs hab hLs
      (hlenR _ _ hR)
    have hsubA : ∀ it ∈ A, (it.legs r.program nm).map ltr = r.itemWord it := fun it hit =>
      hold f hf it (by rw [hv]; exact List.mem_append_left _ (List.mem_append_left _ hit))
    have hsubB : ∀ it ∈ B₁, (it.legs r.program nm).map ltr = r.itemWord it := fun it hit =>
      hold f hf it (by rw [hv]; exact List.mem_append_right _ hit)
    refine ⟨_, _, _, its', hTop, h₁, h₂, h₃, ?_, hR', ?_⟩
    · show its'.flatten = (itsA.flatten ++ fwdItems (r.m2Pn d)) ++ itsB.flatten
      rw [e, hbs, fwdItems_eq_flatten]
      simp only [List.flatten_append]
    · show itemsWord r'.program ((itsA.flatten ++ fwdItems (r.m2Pn d)) ++ itsB.flatten) = _
      rw [flatMap_letters (w := r'.itemWord) (hnew f hf), readingLegs_of_blocks _ _ hR, hLs, has]
      simp only [List.flatten_append, List.map_append, flatten_map_eq]
      rw [itemsWord_append_m2c, itemsWord_append_m2c, hkeep _ hmemA, hkeep _ hmemB, hwA, hwB,
        itemsWord_fwdItems_eq, m2Pn_word hI h, flatMap_letters hsubA, flatMap_letters hsubB, ← hmov]
      rfl

end SymPlGH.Paper.Section14Record

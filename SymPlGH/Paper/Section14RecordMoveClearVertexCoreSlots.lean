module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCoreProd
public import SymPlGH.Paper.Section14OpenUnmarkedCleanDrop

/-!
# The entries of one dart after the clearing, with their cups (proof of Theorem 14.10, `Clearing`)

The record reads the contour of the chains of the clearing sector by sector (`Dec.sectors`); the sectors spell the
old contents of the white corners of the vertex with the renamed legs. At a dart whose white corner is a corner of
the vertex, the new entry is the old entry renamed with the blocks of the cups of its sector inserted at the letters
where the record places them (`VertexClearedAt.slot_inserts`); at any other dart the entry is kept.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

theorem splitInr_map_sum (σ : ℕ → ℕ) : ∀ l : List Decision.Even.Open.Item,
    splitInr (l.map (Sum.map σ id)) = (splitInr l).map (List.map (Sum.map σ id))
  | [] => rfl
  | Sum.inr k :: rest => by
    simp only [List.map_cons, Sum.map_inr, id, splitInr, splitInr_map_sum σ rest]
    rfl
  | Sum.inl n :: rest => by
    have ih := splitInr_map_sum σ rest
    simp only [List.map_cons, Sum.map_inl, splitInr, ih]
    cases splitInr rest <;> rfl

theorem itemLegs_map_sum (σ : ℕ → ℕ) (l : List Decision.Even.Open.Item) :
    itemLegs (l.map (Sum.map σ id)) = (itemLegs l).map σ := by
  unfold itemLegs
  rw [List.filterMap_map, List.map_filterMap]
  congr 1
  funext a
  cases a <;> rfl

/-- **The corners of a vertex read from a black corner alternate.** -/
theorem altDarts_cycle {S : OState Dt} {x : Dt} {dsx : List Dt} (cyc : IsCycleList S.S.left⁻¹ (x :: dsx))
    (hb : S.black x = true) : AltDarts S.black dsx := by
  have flip : ∀ y, S.black (S.S.left⁻¹ y) = !S.black y := OState.black_leftInv S
  have chain : StepChain (⇑(S.S.left⁻¹)) (x :: dsx) := stepChain_of_step _ fun i hi => by
    have h := cyc.2.2 i (by omega)
    have e : (i + 1) % (x :: dsx).length = i + 1 := Nat.mod_eq_of_lt hi
    simp only [e] at h
    exact h
  have ne : dsx ≠ [] := by
    intro e
    have := cyc.apply_mem (List.mem_cons_self (a := x) (l := dsx))
    rw [e, List.mem_singleton] at this
    have hf := flip x
    rw [this, hb] at hf
    exact absurd hf (by decide)
  refine altDarts_of_chain flip x dsx hb chain (fun h => ?_) ne
  have hl := cyc.apply_getLast
  rw [List.getLast_cons h] at hl
  have hf := flip (dsx.getLast h)
  rw [hl, hb] at hf
  cases hc : S.black (dsx.getLast h)
  · rfl
  · rw [hc] at hf; exact absurd hf (by decide)

omit [Fintype Dt] [DecidableEq Dt] in
/-- The even places of alternating corners are white. -/
theorem evens_white {black : Dt → Bool} : ∀ {l : List Dt}, AltDarts black l → ∀ y ∈ evens l, black y = false
  | [], h, _, _ => absurd h id
  | [w], h, y, hy => by
    simp only [evens, List.mem_singleton] at hy
    rw [hy]; exact h
  | w :: b :: rest, h, y, hy => by
    simp only [evens, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact h.1
    · exact evens_white h.2.2 y hy

section Slots

variable {Kt : OpenKit} {K : RecordKit} {r : Record} {nm g : Naming}
    {e : Dt ≃ Fin r.graph.count} {S S₃ : OState Dt} {x : Dt} {u : VRec Dt} {dsx : List Dt} {chR : List RTree}
    {gpR : List (Option ℕ)} {ws : WordProgram} {chS : List CTree} {cu : List (Word × List ℕ × List ℕ)}
    {ms : List (List Decision.Even.Open.Item)} {σ : ℕ → ℕ}

/-- The chains of the record spell the chains of the state. -/
theorem VertexClearedAt.toks_items (h : VertexClearedAt Kt K r nm g e S S₃ x u dsx chR gpR ws chS cu ms σ) :
    List.Forall₂ (fun (rc : RTree) (c : CTree) => rc.toks.flatMap (tokLegs ws g) = c.items) chR chS :=
  h.chains.imp fun {rc c} hc => by
    rw [← RTree.items_toks ws g rc hc.2.1]
    exact hc.2.2.1.1.symm

/-- **The contour of the cleared tree as runs** with the middle parts of the chains. -/
theorem VertexClearedAt.dec (h : VertexClearedAt Kt K r nm g e S S₃ x u dsx chR gpR ws chS cu ms σ) :
    Dec ws g [] (chainToks chR gpR) ms (List.zipWith (fun o y => (o, y.2.1, y.2.2)) gpR cu) :=
  dec_chains ws g chR chS gpR cu ms [] h.toks_items h.gaps h.split

/-- **The sectors of the cleared tree spell the old white corners**, renamed. -/
theorem VertexClearedAt.sectors {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
    (h : VertexClearedAt Kt K r nm g e S S₃ x u dsx chR gpR ws chS cu ms σ) (hu : UInv Kt letters decs PM S) :
    ∃ Ls : List (List (List Decision.Even.Open.Item) × List (Option ℕ × List ℕ × List ℕ)),
      List.Forall₂ (fun (sec : List CTok) p => Dec ws g [] sec p.1 p.2) (splitCorners (chainToks chR gpR)) Ls ∧
      Ls.map (fun p => p.1.flatten) = (evens dsx).map (fun y => (S.seg y).map (Sum.map σ id)) ∧
      List.zipWith (fun o y => (o, y.2.1, y.2.2)) gpR cu = (Ls.map Prod.snd).flatten := by
  obtain ⟨Ls, h₁, h₂, h₃⟩ := Dec.sectors _ le_rfl h.dec rfl
  refine ⟨Ls, h₁, ?_, h₃⟩
  rw [← h₂, h.old, splitInr_map_sum,
    splitInr_corners S.black S.cornerItems (fun y hy => ⟨S.cname y, by simp [OState.cornerItems, hy]⟩)
      (fun y hy z hz => by
        simp only [OState.cornerItems, hy, Bool.false_eq_true, ↓reduceIte] at hz
        exact hu.seg_legs y hy z hz) dsx (altDarts_cycle h.cycle h.black), List.map_map]
  refine List.map_congr_left fun y hy => ?_
  have hw : S.black y = false := evens_white (altDarts_cycle h.cycle h.black) y hy
  simp [OState.cornerItems, hw]

/-- **The entry of one dart after the clearing, with its cups**: the old entry, its legs renamed, with the blocks of
the cups of its sector inserted at the letters where the record places them; the blocks are those of the sector of
its white corner, or none when that corner is not a corner of the vertex. -/
theorem VertexClearedAt.slot_inserts {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
    (h : VertexClearedAt Kt K r nm g e S S₃ x u dsx chR gpR ws chS cu ms σ) (hu : UInv Kt letters decs PM S)
    (hB : Backward r.program)
    (hbelow : ∀ t ∈ r.trees, t.NodesBelow r.program.length) (hfit : ∀ t ∈ r.trees, t.ReadoutsFit r.program)
    (hL : ∀ d, (e (S.S.left d)).val = r.graph.left.getD (e d) 0)
    (hR : ∀ d, (e (S.S.right d)).val = r.graph.right.getD (e d) 0)
    {Ls : List (List (List Decision.Even.Open.Item) × List (Option ℕ × List ℕ × List ℕ))}
    (hLs : List.Forall₂ (fun (sec : List CTok) p => Dec ws g [] sec p.1 p.2) (splitCorners (chainToks chR gpR)) Ls)
    (hold : Ls.map (fun p => p.1.flatten) = (evens dsx).map (fun y => (S.seg y).map (Sum.map σ id)))
    (w w' : Dt) (hw' : S.black (S.S.right w') = false) (hwb : S.S.right w ∈ S.blacks.flatten)
    (en : List RItem) (hen : S.deco.entry w w' = (readingLegs r.program nm en).map Sum.inl)
    (hstart : r.stretchItems (r.graph.R (e w).val) <+: en)
    (hstretch : readingLegs r.program nm (r.stretchItems (r.graph.R (e w).val)) = S.deco.fringeLegs (S.S.right w))
    (hitems : ∀ it ∈ en, it.node < r.program.length ∧ it.key < r.freshKey) :
    ∃ C : List ((ℕ × ℕ) × List ℕ),
      C.map Prod.fst = clearEntryCups r ws (e x).val (splitCorners (chainToks chR gpR)) (e w).val (e w').val en ∧
      C.map Prod.snd = (match r.graph.sectorOf (e x).val (splitCorners (chainToks chR gpR)).length
          (r.graph.R (e w').val) with
        | some j => blocksOf (Ls.getD j ([], [])).2
        | none => []) ∧
      (∀ ℓ : ℕ → ℕ, (C.map fun c => cupLen (ws.word c.1.2).length (c.2.map ℓ)).prod =
        (match r.graph.sectorOf (e x).val (splitCorners (chainToks chR gpR)).length (r.graph.R (e w').val) with
        | some j => ((Ls.getD j ([], [])).2.map fun t => joinVal t.2.1 t.2.2 ℓ).prod
        | none => 1)) ∧
      Inserts ws ((readingLegs r.program nm en).map σ) C
        (readingLegs ws g (clearEntry r (e x).val (splitCorners (chainToks chR gpR)) (e w).val (e w').val en)) := by
  obtain ⟨hBw, more, hmore⟩ := clearData_program h.data hB hbelow hfit
  have hlegs_keep : ∀ l : List RItem, (∀ it ∈ l, it.node < r.program.length ∧ it.key < r.freshKey) →
      (∀ n ∈ readingLegs r.program nm l, σ n = n) → readingLegs ws g l = readingLegs r.program nm l := by
    intro l hl hfx
    rw [hmore]
    exact readingLegs_ren _ _ l (fun it hit => (hl it hit).1) (fun it hit => h.naming _ (hl it hit).2) hfx
  have hn : (splitCorners (chainToks chR gpR)).length = (evens dsx).length := by
    rw [hLs.length_eq, ← List.length_map (f := fun p : List (List Decision.Even.Open.Item) ×
      List (Option ℕ × List ℕ × List ℕ) => p.1.flatten), hold, List.length_map]
  have hentry : S.deco.entry w w' = (S.deco.fringeLegs (S.S.right w)).map Sum.inl ++ S.seg (S.S.right w') := rfl
  have hold_legs : readingLegs r.program nm en = S.deco.fringeLegs (S.S.right w) ++ itemLegs (S.seg (S.S.right w')) := by
    have := congrArg itemLegs hen
    rw [hentry, itemLegs_map_inl, Decision.Even.Open.itemLegs_append, itemLegs_map_inl] at this
    exact this.symm
  have hfix_fringe : ∀ n ∈ S.deco.fringeLegs (S.S.right w), σ n = n := fun n hn' =>
    h.ren_id n fun y _ hy hny => uinv_seg_leg_not_fringe hu hy (mem_itemLegs.mp hny) hwb hn'
  have hRw' : r.graph.R (e w').val = (e (S.S.right w')).val := (hR w').symm
  unfold clearEntry clearEntryCups
  rw [hRw', hn]
  cases hsec : r.graph.sectorOf (e x).val (evens dsx).length (e (S.S.right w')).val with
  | none =>
    refine ⟨[], rfl, rfl, fun _ => rfl, ?_⟩
    have hnot : S.S.right w' ∉ dsx := by
      intro hm
      obtain ⟨j, hj⟩ := white_mem_evens h.cycle h.black hm hw'
      rw [(sectorOf_evens hL h.cycle _ j).mpr hj] at hsec
      cases hsec
    have hfix : ∀ n ∈ readingLegs r.program nm en, σ n = n := by
      intro n hn'
      rw [hold_legs, List.mem_append] at hn'
      rcases hn' with hn' | hn'
      · exact hfix_fringe n hn'
      · refine h.ren_id n fun y hy hyw hny => hnot ?_
        rw [← uinv_seg_leg_unique hu hyw hw' (mem_itemLegs.mp hny) (mem_itemLegs.mp hn')]
        exact hy
    rw [hlegs_keep en hitems hfix]
    rw [List.map_congr_left hfix, List.map_id']
    exact Inserts.nil _
  | some j =>
    have hj := (sectorOf_evens hL h.cycle _ j).mp hsec
    obtain ⟨-, hlt⟩ := evens_get_eq h.cycle hj
    have hjl : j < (evens dsx).length := by
      rw [List.getElem?_eq_some_iff] at hj
      exact hj.1
    have hjs : j < (splitCorners (chainToks chR gpR)).length := by rw [hn]; exact hjl
    have hjL : j < Ls.length := by rw [← hLs.length_eq]; exact hjs
    have hdec : Dec ws g [] (splitCorners (chainToks chR gpR))[j] Ls[j].1 Ls[j].2 :=
      (List.forall₂_iff_get.mp hLs).2 j hjs hjL
    have hflat : Ls[j].1.flatten = (S.seg (S.S.right w')).map (Sum.map σ id) := by
      have := congrArg (fun l => l[j]?) hold
      simp only [List.getElem?_map, List.getElem?_eq_getElem hjL, hj, Option.map_some, Option.some.injEq] at this
      exact this
    obtain ⟨rest, hrest⟩ := hstart
    have htake : en.take (r.stretchItems (r.graph.R (e w).val)).length = r.stretchItems (r.graph.R (e w).val) := by
      rw [← hrest, List.take_left]
    have hpre : ∀ it ∈ r.stretchItems (r.graph.R (e w).val), it.node < r.program.length ∧ it.key < r.freshKey :=
      fun it hit => hitems it (by rw [← hrest]; exact List.mem_append_left _ hit)
    have hLp : readingLegs ws g (r.stretchItems (r.graph.R (e w).val)) = S.deco.fringeLegs (S.S.right w) := by
      rw [hlegs_keep _ hpre (by rw [hstretch]; exact hfix_fringe), hstretch]
    have hins := hdec.inserts ws g ((splitCorners (chainToks chR gpR))[j].flatMap (tokLegs ws g)) rfl
      (S.deco.fringeLegs (S.S.right w)) (S.deco.fringeLegs (S.S.right w)).length (by rw [itemLegs_nil']; rfl)
    have hzl := (hdec.zip_cups (S.deco.fringeLegs (S.S.right w)).length).1
    simp only [List.getD_eq_getElem _ _ hjs, List.getD_eq_getElem _ _ hjL]
    refine ⟨(secCups ws (splitCorners (chainToks chR gpR))[j] (S.deco.fringeLegs (S.S.right w)).length).zip
      (blocksOf Ls[j].2), ?_, ?_, fun ℓ => hdec.prod_cups ℓ _, ?_⟩
    · rw [List.map_fst_zip (le_of_eq hzl), htake, itemsLetters_eq ws g, hLp]
    · exact List.map_snd_zip (ge_of_eq hzl)
    · rw [htake, readingLegs_append, hLp, readingLegs_secItems, hold_legs, List.map_append,
        List.map_congr_left hfix_fringe, List.map_id', ← itemLegs_map_sum, ← hflat]
      exact hins

end Slots

end SymPlGH.Paper.Section14Record

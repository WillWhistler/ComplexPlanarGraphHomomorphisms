module

public import SymPlGH.Paper.Section14RecordPlusRunsChainExtraSeeds

/-!
# The bounded search for a letter of `D⁺` (Section 14.10, Lemma 14.47; Lemma 14.23)

The **search for a letter** `x` (`Record.letterWalk`) first runs the search from the public starts of `D⁺` with the
fuel of the residual letters (`seedWalk` with `Record.startFuel`). Failing that, it tries the two ends of the ribbon of
every letter node `ℓ` of the flattened prefix whose own start search succeeds (`Record.ribbonCands`): the first end
`t₁`, reached by `Record.startWalk ℓ`, and the last end `t₂`, reached across the ribbon; from such an end `t` it returns
at once when `t = x`, and otherwise runs one walk to `x` from each first edge out of `t` (`Record.fromCand`). It never
lists the letters of a ribbon, and every walk has the fuel of the residual letters.

Whatever it returns is a public start with a chain to `x` (`Record.letterWalk_sound`). It succeeds at every letter `x`
of an auxiliary run that is no occurrence letter of a letter node (`Record.letterWalk_isSome`): on the path of good
joins from a first public start to `x`, either no inner letter is an occurrence letter, and the first search
succeeds; or the last inner occurrence letter `t` is an end of its ribbon (`first_on_path`: the next letter of the path
is off the ribbon), its letter node has a start, and the walk from `t` along the rest of the path meets residual letters
only.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

variable {Cat K r}

/-! ## Soundness -/

theorem isChain_imp_mem' {α : Type} {R R' : α → α → Prop} :
    ∀ {l : List α}, l.IsChain R → (∀ a b, b ∈ l → R a b → R' a b) → l.IsChain R'
  | [], _, _ => List.IsChain.nil
  | [a], _, _ => List.isChain_singleton a
  | a :: b :: l, h, hR => by
      rw [List.isChain_cons_cons] at h ⊢
      exact ⟨hR a b (by simp) h.1, isChain_imp_mem' h.2 fun x y hy => hR x y (List.mem_cons_of_mem _ hy)⟩

theorem stopAt_chain {x v : ℕ × ℕ} {tail : List StartStep} (h : stopAt x v = some tail) :
    Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) v tail x := by
  unfold stopAt at h
  by_cases hv : v = x
  · rw [if_pos hv] at h; cases h; exact hv
  · rw [if_neg hv] at h; cases h

/-- **The candidates are public starts with chains to the ends of the ribbons.** -/
theorem Record.allCands_sound {cd : (ℕ × ℕ) × (ℕ × ℕ) × List StartStep} (h : cd ∈ Record.allCands Cat K r) :
    Record.StartSeedAt Cat r (Record.plusD Cat K r) cd.1 ∧
      Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) cd.1 cd.2.2 cd.2.1 := by
  obtain ⟨ℓ, hℓ, hc⟩ := List.mem_flatMap.mp h
  rw [List.mem_range] at hℓ
  split at hc
  · rename_i hlet
    unfold Record.ribbonCands at hc
    split at hc
    · rename_i C s p hC hW
      obtain ⟨h1, h2⟩ := Record.startWalk_sound hℓ hlet hC hW
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨h1, h2⟩
      · refine ⟨h1, startChainOK_append ⟨_, h2, ⟨C, hℓ, by rw [Record.flen_letter hlet]; exact Nat.one_pos, hC, rfl,
          rfl⟩⟩⟩
    · simp at hc
  · simp at hc

/-- **What the search returns is a public start with a chain to `x`.** -/
theorem Record.letterWalk_sound {x x₀ : ℕ × ℕ} {steps : List StartStep}
    (h : Record.letterWalk Cat K r x = some (x₀, steps)) :
    Record.StartSeedAt Cat r (Record.plusD Cat K r) x₀ ∧
      Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) x₀ steps x := by
  unfold Record.letterWalk at h
  cases hs : seedWalk (Record.tws Cat K r) (Record.plusD Cat K r) (stopAt x) (Record.startFuel Cat K r) with
  | some w =>
      rw [hs, Option.orElse_some] at h
      cases h
      exact seedWalk_sound (fun v tail hv => stopAt_chain hv) hs
  | none =>
      rw [hs, Option.orElse_none] at h
      obtain ⟨cd, hcd, hf⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨h1, h2⟩ := Record.allCands_sound hcd
      unfold Record.fromCand at hf
      split at hf
      · rename_i hx
        cases hf
        exact ⟨h1, by rw [← hx]; exact h2⟩
      · obtain ⟨va, hva, hw⟩ := List.exists_of_findSome?_eq_some hf
        obtain ⟨ls, hls, he⟩ := Option.map_eq_some_iff.mp hw
        cases he
        obtain ⟨ls₁, w, tail, rfl, hc, hstop⟩ := degWalk_sound (stopAt x) _ _ _ ls hls
        refine ⟨h1, startChainOK_append ⟨_, h2, ?_⟩⟩
        have hl1 : ListedChain (walkNbrs (Record.tws Cat K r) (Record.plusD Cat K r)) cd.2.1 [va.2] va.1 :=
          ⟨va.1, by simpa using hva, rfl⟩
        exact startChainOK_append (a := [va.2]) ⟨va.1, startChainOK_of_listed hl1,
          startChainOK_append ⟨w, startChainOK_of_listed hc, stopAt_chain hstop⟩⟩

/-! ## Completeness -/

section Complete

variable {wl : ℕ → Word}
  (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hl : Cat.WordsListed r.program)
  (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
  (hroot : r.rootNode < r.exprs.length)
  (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])
  (hLW : Record.LeafWires Cat K r) (hLC : Record.LegWiresC Cat K r) (hR : Record.Ribbons Cat K r)
  {root : ℕ} (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r) (hflatT : Cat.FlatTops r.program)
  (hf : ∀ ws, Cat.flat ws = flatD wl ws) (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws)

include htr hcov hc hinv hflatT in
/-- **A path meets a ribbon first at one of its ends**: a letter of the ribbon of a letter node joined to a letter off
the ribbon is the letter of one of its two ends. -/
theorem Record.ribbon_end_of_join {ℓ : ℕ} (hℓ : ℓ < Cat.n0 r.program) (hlet : Record.isLetterNode Cat K r ℓ = true)
    {C : Chain} (hC : Record.chainOfF Cat K r ℓ = some C) {w v : ℕ × ℕ} (hJ : JoinAdjD Cat K r w v)
    (hw : w ∉ (chainPath (Record.pieceBase Cat K r ℓ) C).map fun B => blockLetter (Record.tws Cat K r) ℓ B 0)
    (hv : v ∈ (chainPath (Record.pieceBase Cat K r ℓ) C).map fun B => blockLetter (Record.tws Cat K r) ℓ B 0) :
    v = blockLetter (Record.tws Cat K r) ℓ C.2.1 0 ∨ v = blockLetter (Record.tws Cat K r) ℓ C.2.2 0 := by
  have hw1 := Record.flen_letter hlet
  have hL0 : 0 < Record.flen Cat K r ℓ := by omega
  have hspec := (Record.chainOfF_spec htr hcov hc hinv hflatT hℓ hL0).1 C hC
  obtain ⟨hhead, hlast, hadjc⟩ := hspec.path
  set Bs := chainPath (Record.pieceBase Cat K r ℓ) C with hBs
  have hBocc : ∀ B ∈ Bs, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 ℓ B :=
    fun B hB => (hspec.cover B).mpr hB
  set f : OccBlock → ℕ × ℕ := fun B => blockLetter (Record.tws Cat K r) ℓ B 0 with hfdef
  have hRnd : (Bs.map f).Nodup :=
    List.Nodup.map_on (fun a ha b hb h => blockLetter_zero_inj hL0 (hBocc a ha) (hBocc b hb) h) hspec.nodup
  have hJs : ∀ x y, JoinAdjD Cat K r x y → JoinAdjD Cat K r y x := fun x y ⟨φ, h⟩ => ⟨φ, h.symm⟩
  have hRch : Bs.IsChain fun a b => JoinAdjD Cat K r (f a) (f b) ∧ JoinAdjD Cat K r (f b) (f a) := by
    refine isChain_imp_mem hadjc fun a ha b hb h => ?_
    rcases (Record.occAdj_iff Cat K r hL0 (hBocc a ha) (hBocc b hb)).mp h with h' | h'
    · have := ribbonJoinD htr hcov hℓ hL0 (hBocc a ha) (hBocc b hb) h'
      exact ⟨this, hJs _ _ this⟩
    · have := ribbonJoinD htr hcov hℓ hL0 (hBocc b hb) (hBocc a ha) h'
      exact ⟨hJs _ _ this, this⟩
  have hBne : Bs ≠ [] := by intro h; rw [h] at hhead; simp at hhead
  have hh : Bs.head hBne = C.2.1 := Option.some.inj ((List.head?_eq_some_head hBne).symm.trans hhead)
  have hlt : Bs.getLast hBne = C.2.2 := Option.some.inj ((List.getLast?_eq_some_getLast hBne).symm.trans hlast)
  obtain ⟨hne, h | h⟩ := first_on_path f (JoinAdjD Cat K r) hJs (joinAdjD_deg htr hcov) hRnd hRch hJ hw hv
  · left; rw [h, hh]
  · right; rw [h, hlt]

set_option maxHeartbeats 2400000 in
include hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha in
/-- **The search for a letter succeeds** at every letter `x` of `D⁺` on a run with an auxiliary end that is no
occurrence letter of a letter node of the flattened prefix, not at the source of a selection and not a letter of a
local tensor joined to it. -/
theorem Record.letterWalk_isSome {x : ℕ × ℕ} (hx : RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) x)
    (haux : ∃ a, Record.AuxEnd Cat K r a ∧
      RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x a)
    (hsel : ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom (Record.plusD Cat K r) 0 →
      x ≠ (o, 0) ∧ ((¬ ∃ k, (x.1, CExpr.occ k) ∈ leavesFrom (Record.plusD Cat K r) 0) ∨
        ∀ φ, ¬ RunJoins (Record.tws Cat K r) (Record.plusD Cat K r) 0 x (o, 0) φ))
    (hxres : ∀ L B, L < Cat.n0 r.program → Record.isLetterNode Cat K r L = true →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 L B → x ≠ blockLetter (Record.tws Cat K r) L B 0) :
    (Record.letterWalk Cat K r x).isSome := by
  classical
  obtain ⟨z, path, hz, hnd, hch, hnon, hlastP, hzR, hnf⟩ :=
    Record.seedPathD_exists hinj htr hl hold hwt hcov hroot hwords hx haux hsel
  set Pl := z :: path with hPldef
  have hPlen : Pl.length = path.length + 1 := by simp [hPldef]
  have hreach : ∀ j (hj : j < Pl.length), Relation.ReflTransGen (Record.GoodAdjD Cat K r) Pl[j] x := by
    intro j hj
    have hd : Pl.drop j = Pl[j] :: Pl.drop (j + 1) := List.drop_eq_getElem_cons hj
    have hchd : (Pl[j] :: Pl.drop (j + 1)).IsChain (Record.GoodAdjD Cat K r) := by
      rw [← hd]; exact hch.drop _
    have := reach_of_cons (R := Record.GoodAdjD Cat K r) (Q := fun _ => True) (fun u v h _ => h) _ _ hchd
      (fun _ _ => trivial)
    have hl2 : (Pl[j] :: Pl.drop (j + 1)).getLast (List.cons_ne_nil _ _) = Pl.getLast (List.cons_ne_nil _ _) := by
      rw [List.getLast_congr _ (by rw [hd]; exact List.cons_ne_nil _ _) hd.symm, List.getLast_drop]
    rw [hl2, hlastP] at this
    exact this
  have hnodj : ∀ a b (ha : a < Pl.length) (hb : b < Pl.length), Pl[a] = Pl[b] → a = b :=
    fun a b ha hb h => (hnd.getElem_inj_iff).mp h
  have hlastI : Pl[Pl.length - 1]'(by omega) = x := by
    rw [← hlastP, List.getLast_eq_getElem]
  -- the occurrence letters of letter nodes
  let occP : ℕ × ℕ → Prop := fun v => ∃ L B, L < Cat.n0 r.program ∧ Record.isLetterNode Cat K r L = true ∧
    OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 L B ∧ v = blockLetter (Record.tws Cat K r) L B 0
  have hxo : ¬ occP x := fun ⟨L, B, hL, hlet, hB, h⟩ => hxres L B hL hlet hB h
  -- an inner letter of the path that is no occurrence letter is residual
  have hint : ∀ j (hj : j + 1 < Pl.length), 0 < j → ¬ occP Pl[j] →
      Pl[j] ∈ resLetters (Record.tws Cat K r) (Cat.n0 r.program) (Record.plusD Cat K r) := by
    intro j hj hj0 hno
    by_contra hres
    have hga := List.isChain_iff_getElem.mp hch (j - 1) (by omega)
    have hgb := List.isChain_iff_getElem.mp hch j (by omega)
    have e1 : j - 1 + 1 = j := by omega
    simp only [e1] at hga
    have hRL : RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) Pl[j] := by
      rcases hgb with ⟨⟨φ, h⟩, -⟩ | ⟨⟨φ, h⟩, -⟩
      · exact (runLetter_of_joinsD htr hcov h).1
      · exact (runLetter_of_joinsD htr hcov h).2
    obtain ⟨e, he, he1, hxm⟩ := hRL
    have mem : ∀ y, Record.GoodAdjD Cat K r Pl[j] y ∨ Record.GoodAdjD Cat K r y Pl[j] →
        (Pl[j], y) ∈ joinsL (Record.tws Cat K r) (Record.plusD Cat K r) 0 ∨
          (y, Pl[j]) ∈ joinsL (Record.tws Cat K r) (Record.plusD Cat K r) 0 := by
      rintro y ((⟨⟨φ, h⟩, -⟩ | ⟨⟨φ, h⟩, -⟩) | (⟨⟨φ, h⟩, -⟩ | ⟨⟨φ, h⟩, -⟩))
      · exact Or.inl (runJoins_mem _ _ 0 h)
      · exact Or.inr (runJoins_mem _ _ 0 h)
      · exact Or.inr (runJoins_mem _ _ 0 h)
      · exact Or.inl (runJoins_mem _ _ 0 h)
    have hocc : ∀ k, e.2 ≠ .occ k := by
      intro k hk
      have hkm : (Pl[j].1, CExpr.occ k) ∈ leavesFrom (Record.plusD Cat K r) 0 := by
        rw [← he1, ← hk]; exact he
      have := occ_nbrs_le_one (Record.tws Cat K r) ⟨k, hkm⟩ (mem _ (Or.inr hga)) (mem _ (Or.inl hgb))
        (fun h => by have := hnodj _ _ (by omega) (by omega) h; omega)
        (fun h => by have := hnodj _ _ (by omega) (by omega) h; omega)
      have := hnodj _ _ (by omega) (by omega) this
      omega
    exact hno (occ_of_not_res htr hcov he hocc hxm hres)
  -- the walk from the first candidate
  have hsilent : ∀ (L : List (ℕ × ℕ)), L.Nodup → ∀ (h : L ≠ []), L.getLast h = x →
      ∀ v ∈ L.dropLast, stopAt x v = none := by
    intro L hL h hlx v hv
    have hne : v ≠ x := by
      rw [← hlx]
      intro hvx
      have e := List.dropLast_concat_getLast h
      rw [← e] at hL
      rw [hvx] at hv
      exact (List.nodup_append.mp hL).2.2 _ hv _ (List.mem_singleton_self _) rfl
    simp [stopAt, hne]
  by_cases hex : ∃ j, ∃ hj : j < Pl.length, 0 < j ∧ occP Pl[j]
  · -- the last inner occurrence letter
    let Q : ℕ → Prop := fun j => ∃ hj : j < Pl.length, 0 < j ∧ occP Pl[j]
    obtain ⟨j₀, hj₀, hQ₀⟩ := hex
    have hkQ : Q (Nat.findGreatest Q Pl.length) := Nat.findGreatest_spec (P := Q) (le_of_lt hj₀) ⟨hj₀, hQ₀⟩
    have hgr : ∀ j, Nat.findGreatest Q Pl.length < j → j ≤ Pl.length → ¬ Q j :=
      fun j h1 h2 => Nat.findGreatest_is_greatest h1 h2
    set k := Nat.findGreatest Q Pl.length with hkdef
    obtain ⟨hkl, hk0, L, B, hL, hletL, hB, htB⟩ := hkQ
    have hk1 : k + 1 < Pl.length := by
      by_contra hcon
      have : k = Pl.length - 1 := by omega
      apply hxo
      rw [← hlastI]
      simp only [this] at htB
      exact ⟨L, B, hL, hletL, hB, htB⟩
    have hgood := List.isChain_iff_getElem.mp hch k hk1
    have hvoff : ¬ occP Pl[k + 1] := by
      intro hv
      rcases Nat.lt_or_ge (k + 2) Pl.length with h2 | h2
      · exact hgr (k + 1) (by omega) (by omega) ⟨hk1, by omega, hv⟩
      · have : k + 1 = Pl.length - 1 := by omega
        apply hxo
        rw [← hlastI]
        simp only [this] at hv
        exact hv
    -- the ribbon of `L`
    have hwL := Record.flen_letter hletL
    have hL0 : 0 < Record.flen Cat K r L := by omega
    obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp
      (((Record.chainOfF_spec htr hcov hc hinv hflatT hL hL0).2).mp ⟨B, hB⟩)
    have hspec := (Record.chainOfF_spec htr hcov hc hinv hflatT hL hL0).1 C hC
    have hmemR : ∀ B', OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 L B' →
        blockLetter (Record.tws Cat K r) L B' 0 ∈
          (chainPath (Record.pieceBase Cat K r L) C).map fun B => blockLetter (Record.tws Cat K r) L B 0 :=
      fun B' hB' => List.mem_map_of_mem ((hspec.cover B').mp hB')
    have htR := hmemR B hB
    rw [← htB] at htR
    have hvR : Pl[k + 1] ∉ (chainPath (Record.pieceBase Cat K r L) C).map fun B => blockLetter (Record.tws Cat K r) L B 0 := by
      intro h
      obtain ⟨B', hB', he⟩ := List.mem_map.mp h
      exact hvoff ⟨L, B', hL, hletL, (hspec.cover B').mpr hB', he.symm⟩
    have hJ : JoinAdjD Cat K r Pl[k + 1] Pl[k] := by
      rcases hgood with ⟨⟨φ, h⟩, -⟩ | ⟨⟨φ, h⟩, -⟩
      · exact ⟨φ, Or.inr h⟩
      · exact ⟨φ, Or.inl h⟩
    have hend := Record.ribbon_end_of_join htr hcov hc hinv hflatT hL hletL hC hJ hvR htR
    -- the start of the ribbon of `L`
    have hhead : (chainPath (Record.pieceBase Cat K r L) C).head? = some C.2.1 := hspec.path.1
    have hB1 : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 L C.2.1 :=
      (hspec.cover _).mpr (List.mem_of_mem_head? hhead)
    have haux1 : ∃ a, Record.AuxEnd Cat K r a ∧ RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2
        (blockLetter (Record.tws Cat K r) L C.2.1 0) a := by
      obtain ⟨a, ha1, ha2⟩ := haux
      refine ⟨a, ha1, ?_⟩
      obtain ⟨i, hi, c, o, hgi, m, hm, rfl⟩ := Record.letterNode_spell hf hL hletL
      have h1 := Record.spellOcc_top hf ha hcov hi hgi hm hB1
      have h2 := Record.spellOcc_top hf ha hcov hi hgi hm hB
      have hsh : ¬ Record.SharedLeaf K r i := fun hs => hLC i hi hs _ _ h1
      have hrib := hR i hi hsh _ _ _ h1 h2
      have hkx := runLinked_of_goodD htr hcov (hreach k hkl)
      rw [← htB] at hrib
      exact Relation.EqvGen.trans _ _ _ hrib (Relation.EqvGen.trans _ _ _ hkx ha2)
    obtain ⟨⟨s₀, p₀⟩, hW⟩ := Option.isSome_iff_exists.mp
      (Record.startWalk_isSome hinj htr hl hold hwt hcov hroot hwords hLW hLC hc hinv hflatT hf ha hL hletL hC haux1)
    -- the candidate at the end `Pl[k]`
    obtain ⟨p', hcd⟩ : ∃ p', (s₀, Pl[k], p') ∈ Record.allCands Cat K r := by
      have hmem : Record.ribbonCands Cat K r L ⊆ Record.allCands Cat K r := fun cd hcd =>
        List.mem_flatMap.mpr ⟨L, List.mem_range.mpr hL, by rw [if_pos hletL]; exact hcd⟩
      have hrc : Record.ribbonCands Cat K r L = [(s₀, blockLetter (Record.tws Cat K r) L C.2.1 0, p₀),
          (s₀, blockLetter (Record.tws Cat K r) L C.2.2 0, p₀ ++ [.ribbon L 0 true])] := by
        unfold Record.ribbonCands; rw [hC, hW]
      rcases hend with h | h
      · exact ⟨p₀, hmem (by rw [hrc, h]; simp)⟩
      · exact ⟨p₀ ++ [.ribbon L 0 true], hmem (by rw [hrc, h]; simp)⟩
    have htx : Pl[k] ≠ x := fun h => hxo (by rw [← h]; exact ⟨L, B, hL, hletL, hB, htB⟩)
    -- the walk from `Pl[k + 1]` along the rest of the path
    have hdrop : Pl.drop (k + 1) = Pl[k + 1] :: Pl.drop (k + 2) := List.drop_eq_getElem_cons hk1
    have hndv : (Pl[k + 1] :: Pl.drop (k + 2)).Nodup := by rw [← hdrop]; exact hnd.sublist (List.drop_sublist _ _)
    have hchv : (Pl[k + 1] :: Pl.drop (k + 2)).IsChain (Record.GoodAdjD Cat K r) := by rw [← hdrop]; exact hch.drop _
    have hnonv : ∀ w ∈ Pl[k + 1] :: Pl.drop (k + 2), ¬ Record.SeedPtD Cat K r w := by
      intro w hw
      rw [← hdrop] at hw
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      rw [List.getElem_drop]
      have : k + 1 + j = (k + j) + 1 := by omega
      simp only [this]
      exact hnon _ (List.getElem_mem _)
    have hlistv : (Pl[k + 1] :: Pl.drop (k + 2)).IsChain
        (fun a b => ∃ s, (b, s) ∈ walkNbrs (Record.tws Cat K r) (Record.plusD Cat K r) a) := by
      refine isChain_imp_mem' hchv ?_
      intro a b hb hab
      exact listed_of_good htr hcov hab (hnonv b hb)
    have hlastv : (Pl[k + 1] :: Pl.drop (k + 2)).getLast (List.cons_ne_nil _ _) = x := by
      simp only [← hdrop]
      rw [List.getLast_drop, hlastP]
    have hprev : Pl[k] ∉ (Pl.drop (k + 2)).take 1 := by
      intro h
      rcases Nat.lt_or_ge (k + 2) Pl.length with h2 | h2
      · rw [List.drop_eq_getElem_cons h2] at h
        simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at h
        have := hnodj _ _ _ _ h; omega
      · rw [List.drop_eq_nil_of_le h2] at h; simp at h
    have hfuelv : (Pl.drop (k + 2)).length < Record.startFuel Cat K r := by
      have hsub : Pl.drop (k + 2) ⊆ resLetters (Record.tws Cat K r) (Cat.n0 r.program) (Record.plusD Cat K r) ++ [x] := by
        intro w hw
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
        rw [List.getElem_drop]
        simp only [List.length_drop] at hj
        rcases Nat.lt_or_ge (k + 2 + j + 1) Pl.length with h3 | h3
        · refine List.mem_append_left _ (hint _ h3 (by omega) fun ho => hgr (k + 2 + j) (by omega) (by omega)
            ⟨by omega, by omega, ho⟩)
        · have : k + 2 + j = Pl.length - 1 := by omega
          simp only [this, hlastI, List.mem_append, List.mem_singleton, or_true]
      have h1 := ((List.nodup_cons.mp hndv).2).length_le_of_subset hsub
      simp only [List.length_append, List.length_singleton] at h1
      unfold Record.startFuel
      omega
    obtain ⟨ls, hls, -, -⟩ := degWalk_path (JoinAdjD Cat K r) (fun x y ⟨φ, h⟩ => ⟨φ, h.symm⟩)
      (fun x y s h => walkNbrs_adj h) (joinAdjD_deg htr hcov) (stopAt x) [] (Pl.drop (k + 2)) Pl[k] Pl[k + 1] x
      (Record.startFuel Cat K r) hndv hprev (by rcases hJ with ⟨φ, h⟩; exact ⟨φ, h.symm⟩) hlistv hlastv
      (hsilent _ hndv (List.cons_ne_nil _ _) hlastv) (by simp [stopAt]) hfuelv
    obtain ⟨a₀, ha₀⟩ := listed_of_good htr hcov hgood (hnonv _ (List.mem_cons_self ..))
    have hfrom : (Record.fromCand Cat K r x (s₀, Pl[k], p')).isSome := by
      unfold Record.fromCand
      rw [if_neg htx, List.findSome?_isSome_iff]
      exact ⟨(Pl[k + 1], a₀), ha₀, by simp only; rw [hls]; rfl⟩
    unfold Record.letterWalk
    cases hs : seedWalk (Record.tws Cat K r) (Record.plusD Cat K r) (stopAt x) (Record.startFuel Cat K r) with
    | some w => rfl
    | none =>
        rw [Option.orElse_none, List.findSome?_isSome_iff]
        exact ⟨_, hcd, hfrom⟩
  · -- no inner occurrence letter: the first search succeeds
    push Not at hex
    have hsil := hsilent Pl hnd (List.cons_ne_nil _ _) hlastP
    have hfuel : path.length < Record.startFuel Cat K r := by
      have hsub : path ⊆ resLetters (Record.tws Cat K r) (Cat.n0 r.program) (Record.plusD Cat K r) ++ [x] := by
        intro w hw
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
        have hj' : path[j] = Pl[j + 1]'(by omega) := rfl
        rw [hj']
        rcases Nat.lt_or_ge (j + 2) Pl.length with h3 | h3
        · exact List.mem_append_left _ (hint _ h3 (by omega) (hex (j + 1) (by omega) (by omega)))
        · have : j + 1 = Pl.length - 1 := by omega
          simp only [this, hlastI, List.mem_append, List.mem_singleton, or_true]
      have h1 := ((List.nodup_cons.mp hnd).2).length_le_of_subset hsub
      simp only [List.length_append, List.length_singleton] at h1
      unfold Record.startFuel
      omega
    have hsome := seedWalk_complete htr hcov (tail := []) hz hnd hch hnon hzR hnf hsil (by simp [stopAt, hlastP]) hfuel
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
    unfold Record.letterWalk
    rw [hw]; rfl

end Complete

end SymPlGH.Paper.Section14Record

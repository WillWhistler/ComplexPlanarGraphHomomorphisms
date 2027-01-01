module

public import SymPlGH.Paper.Section14RecordPlusRunsChainStartSeeds
public import SymPlGH.Paper.Section14RecordPlusEntryDecoTurns

/-!
# The starts of the leaves of their own of `D⁺` (Section 14.10, Lemma 14.47; Lemma 14.23)

A word node of `D⁺` (`wordNodesFrom`) that is a cup, a cap or a table has a leaf of its own in the decorated program;
its letter is the letter `(o, 0)` of its leaf `o`, or the first letter `(o, |s|)` of the target of a table
(`Record.extraTarget`). For every letter `x` of an auxiliary run, the search from the public starts of `D⁺` stopping at
`x` succeeds with the fuel `Record.extraFuel`, the residual letters and the letters of the ribbons of the flattened
prefix (`Record.seedWalkAt_bounded`): the path from a first public start meets residual letters and occurrence letters
of one letter node only, each once. This is an existence statement; the ribbon lengths are those of the expanded
paths.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Generic

variable {n : ℕ} {S : CouponSignature n}

theorem mem_leaves_of_wordNodes : ∀ (c : CExpr S) (off o : ℕ), ∀ e ∈ wordNodesFrom c off o,
    (e.2.1, e.2.2) ∈ leavesFrom c o
  | .comp f g, off, o, e, he => by
      rcases List.mem_append.mp he with h | h
      · exact List.mem_append_left _ (mem_leaves_of_wordNodes f _ _ e h)
      · exact List.mem_append_right _ (mem_leaves_of_wordNodes g _ _ e h)
  | .tensor f g, off, o, e, he => by
      rcases List.mem_append.mp he with h | h
      · exact List.mem_append_left _ (mem_leaves_of_wordNodes f _ _ e h)
      · exact List.mem_append_right _ (mem_leaves_of_wordNodes g _ _ e h)
  | .table _ _ _, off, o, e, he | .identity _, off, o, e, he | .cup _, off, o, e, he | .cap _, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he
      subst he; simp [leavesFrom]
  | .occ _, _, _, _, he | .read _, _, _, _, he | .select _, _, _, _, he => by simp [wordNodesFrom] at he

end Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **The letters of the ribbons of the flattened prefix**, in number. -/
def Record.ribbonTotal : ℕ :=
  ((List.range (Cat.n0 r.program)).map fun X =>
    (((Record.chainOfF Cat K r X).map (chainPath (Record.pieceBase Cat K r X))).getD []).length).sum

/-- **The fuel of the search for a letter**: the residual letters, the letters of the ribbons, and two. -/
def Record.extraFuel : ℕ :=
  (resLetters (Record.tws Cat K r) (Cat.n0 r.program) (Record.plusD Cat K r)).length + Record.ribbonTotal Cat K r + 2

variable {Cat K r}

/-! ## The search for any letter -/

section Complete

variable {wl : ℕ → Word}
  (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hl : Cat.WordsListed r.program)
  (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
  (hroot : r.rootNode < r.exprs.length)
  (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])
  (hLW : Record.LeafWires Cat K r) (hLC : Record.LegWiresC Cat K r)
  {root : ℕ} (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r) (hflatT : Cat.FlatTops r.program)
  (hf : ∀ ws, Cat.flat ws = flatD wl ws) (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws)

include htr hcov in
/-- **A letter of a port of `D⁺` that is no residual letter is an occurrence letter of a letter node** of the
flattened prefix, at a leaf of the expansion with markers. -/
theorem occ_of_not_res {e : ℕ × CExpr P.R.signature} (he : e ∈ leavesFrom (Record.plusD Cat K r) 0)
    (hocc : ∀ k, e.2 ≠ .occ k) {x : ℕ × ℕ}
    (hx : x ∈ (runSrc (Record.tws Cat K r) e.2 e.1).map Prod.fst ∨ x ∈ (runTgt (Record.tws Cat K r) e.2 e.1).map Prod.fst)
    (hres : x ∉ resLetters (Record.tws Cat K r) (Cat.n0 r.program) (Record.plusD Cat K r)) :
    ∃ L B, L < Cat.n0 r.program ∧ Record.isLetterNode Cat K r L = true ∧
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 L B ∧ x = blockLetter (Record.tws Cat K r) L B 0 := by
  by_contra hno
  apply hres
  refine mem_resLetters (Record.tws Cat K r) (Cat.n0 r.program) he hocc hx ?_
  intro L hL hletL bp hbp kd hkd heq
  have hletL' : Record.isLetterNode Cat K r L = true := by
    obtain ⟨c, o, hco⟩ := hletL
    unfold Record.isLetterNode; rw [hco]
  have hwL := Record.flen_letter hletL'
  obtain ⟨c', hc', hcase⟩ := leaf_tagged_of_plusD htr hcov (show (e.1, e.2) ∈ leavesFrom (Record.plusD Cat K r) 0 from he)
  rcases hcase with ⟨rfl, -⟩ | ⟨⟨i', j', o', a, ha', -, hd⟩, -⟩
  · refine hno ⟨L, ⟨e.1, bp.1, kd.1, kd.2⟩, hL, hletL', ⟨_, hc', rfl, bp, hbp, rfl, hkd⟩, ?_⟩
    rw [heq]
    have hw : ((Record.tws Cat K r).word L).length = 1 := hwL
    unfold blockLetter
    rw [hw]
    cases hk2 : kd.2 <;> simp [hk2]
  · rw [hd] at hbp
    rcases legD_shape (Cat := Cat) (K := K) (r := r) (i := i') (j := j') (o := o') (a := a) with h | h | h <;>
      rw [h] at hbp
    · simp [leafPorts] at hbp
    · simp [leafPorts] at hbp
    · simp only [leafPorts, List.mem_singleton] at hbp
      subst hbp
      rw [portOccs_leafAddr hL ha' false] at hkd
      simp at hkd

set_option maxHeartbeats 1600000 in
include hinj htr hl hold hwt hcov hroot hwords hLW hLC hc hinv hflatT hf ha in
/-- **The search for a letter succeeds**: for a letter `x` of `D⁺` on a run with an auxiliary end, not at the source
of a selection and not a letter of a local tensor joined to it, the search stopping at `x` with the fuel
`Record.extraFuel` returns a public start and a chain to `x`. The path from the first public start meets residual
letters, and occurrence letters of one letter node only (`Record.LeafWires`), each once. -/
theorem Record.seedWalkAt_bounded {x : ℕ × ℕ} (hx : RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) x)
    (haux : ∃ a, Record.AuxEnd Cat K r a ∧
      RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x a)
    (hsel : ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom (Record.plusD Cat K r) 0 →
      x ≠ (o, 0) ∧ ((¬ ∃ k, (x.1, CExpr.occ k) ∈ leavesFrom (Record.plusD Cat K r) 0) ∨
        ∀ φ, ¬ RunJoins (Record.tws Cat K r) (Record.plusD Cat K r) 0 x (o, 0) φ)) :
    (seedWalk (Record.tws Cat K r) (Record.plusD Cat K r) (stopAt x) (Record.extraFuel Cat K r)).isSome := by
  classical
  obtain ⟨z, path, hz, hnd, hch, hnon, hlastP, hzR, hnf⟩ :=
    Record.seedPathD_exists hinj htr hl hold hwt hcov hroot hwords hx haux hsel
  have hsil : ∀ v ∈ (z :: path).dropLast, stopAt x v = none := by
    intro v hv
    have hne : v ≠ x := by
      rw [← hlastP]
      intro h
      have e := List.dropLast_concat_getLast (List.cons_ne_nil z path)
      rw [← e] at hnd
      rw [h] at hv
      exact (List.nodup_append.mp hnd).2.2 _ hv _ (List.mem_singleton_self _) rfl
    simp [stopAt, hne]
  have hstop : stopAt x ((z :: path).getLast (List.cons_ne_nil z path)) = some [] := by simp [stopAt, hlastP]
  -- every letter of the path reaches `x`
  have hreach : ∀ j (hj : j < (z :: path).length),
      Relation.ReflTransGen (Record.GoodAdjD Cat K r) (z :: path)[j] x := by
    intro j hj
    have hd : (z :: path).drop j = (z :: path)[j] :: (z :: path).drop (j + 1) := List.drop_eq_getElem_cons hj
    have hchd : ((z :: path)[j] :: (z :: path).drop (j + 1)).IsChain (Record.GoodAdjD Cat K r) := by
      rw [← hd]; exact hch.drop _
    have := reach_of_cons (R := Record.GoodAdjD Cat K r) (Q := fun _ => True) (fun u v h _ => h) _ _ hchd
      (fun _ _ => trivial)
    have hl2 : ((z :: path)[j] :: (z :: path).drop (j + 1)).getLast (List.cons_ne_nil _ _) =
        (z :: path).getLast (List.cons_ne_nil _ _) := by
      rw [List.getLast_congr _ (by rw [hd]; exact List.cons_ne_nil _ _) hd.symm, List.getLast_drop]
    rw [hl2, hlastP] at this
    exact this
  have hnodj : ∀ a b (ha : a < (z :: path).length) (hb : b < (z :: path).length),
      (z :: path)[a] = (z :: path)[b] → a = b := fun a b ha hb h => (hnd.getElem_inj_iff).mp h
  -- each letter of the path after `z` is residual, `x`, or an occurrence letter of a letter node
  have hkind : ∀ v ∈ path, v ∈ resLetters (Record.tws Cat K r) (Cat.n0 r.program) (Record.plusD Cat K r) ∨ v = x ∨
      ∃ L B, L < Cat.n0 r.program ∧ Record.isLetterNode Cat K r L = true ∧
        OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 L B ∧ v = blockLetter (Record.tws Cat K r) L B 0 := by
    intro v hv
    by_cases hvx : v = x
    · exact Or.inr (Or.inl hvx)
    by_cases hvr : v ∈ resLetters (Record.tws Cat K r) (Cat.n0 r.program) (Record.plusD Cat K r)
    · exact Or.inl hvr
    right; right
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have hvj : path[j] = (z :: path)[j + 1]'(by simp; omega) := rfl
    rw [hvj] at hvx hvr ⊢
    have hjl : j + 2 < (z :: path).length := by
      by_contra hcon
      apply hvx
      rw [← hlastP, List.getLast_eq_getElem]
      congr 1; simp at hcon ⊢; omega
    have hga := List.isChain_iff_getElem.mp hch j (by omega)
    have hgb := List.isChain_iff_getElem.mp hch (j + 1) (by omega)
    have hRL : RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) (z :: path)[j + 1] := by
      rcases hga with ⟨⟨φ, h⟩, -⟩ | ⟨⟨φ, h⟩, -⟩
      · exact (runLetter_of_joinsD htr hcov h).2
      · exact (runLetter_of_joinsD htr hcov h).1
    obtain ⟨e, he, he1, hxm⟩ := hRL
    have mem : ∀ y, Record.GoodAdjD Cat K r (z :: path)[j + 1] y ∨ Record.GoodAdjD Cat K r y (z :: path)[j + 1] →
        ((z :: path)[j + 1], y) ∈ joinsL (Record.tws Cat K r) (Record.plusD Cat K r) 0 ∨
          (y, (z :: path)[j + 1]) ∈ joinsL (Record.tws Cat K r) (Record.plusD Cat K r) 0 := by
      rintro y ((⟨⟨φ, h⟩, -⟩ | ⟨⟨φ, h⟩, -⟩) | (⟨⟨φ, h⟩, -⟩ | ⟨⟨φ, h⟩, -⟩))
      · exact Or.inl (runJoins_mem _ _ 0 h)
      · exact Or.inr (runJoins_mem _ _ 0 h)
      · exact Or.inr (runJoins_mem _ _ 0 h)
      · exact Or.inl (runJoins_mem _ _ 0 h)
    have hocc : ∀ k, e.2 ≠ .occ k := by
      intro k hk
      have hkm : ((z :: path)[j + 1].1, CExpr.occ k) ∈ leavesFrom (Record.plusD Cat K r) 0 := by
        rw [← he1, ← hk]; exact he
      have := occ_nbrs_le_one (Record.tws Cat K r) ⟨k, hkm⟩ (mem _ (Or.inr hga)) (mem _ (Or.inl hgb))
        (fun h => by have := hnodj _ _ (by omega) (by omega) h; omega)
        (fun h => by have := hnodj _ _ (by omega) (by omega) h; omega)
      have := hnodj _ _ (by omega) (by omega) this
      omega
    have hxm' : (z :: path)[j + 1] ∈ (runSrc (Record.tws Cat K r) e.2 e.1).map Prod.fst ∨
        (z :: path)[j + 1] ∈ (runTgt (Record.tws Cat K r) e.2 e.1).map Prod.fst := hxm
    exact occ_of_not_res htr hcov he hocc hxm' hvr
  -- the occurrence letters on the path are letters of one ribbon
  have hfuel : path.length < Record.extraFuel Cat K r := by
    have hndp : path.Nodup := (List.nodup_cons.mp hnd).2
    by_cases hocc : ∃ v ∈ path, ∃ L B, L < Cat.n0 r.program ∧ Record.isLetterNode Cat K r L = true ∧
        OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 L B ∧ v = blockLetter (Record.tws Cat K r) L B 0
    · obtain ⟨v₀, hv₀, L, B₀, hL, hletL, hB₀, rfl⟩ := hocc
      have hw := Record.flen_letter hletL
      have hL0 : 0 < Record.flen Cat K r L := by omega
      obtain ⟨C₀, hC₀⟩ := Option.isSome_iff_exists.mp
        (((Record.chainOfF_spec htr hcov hc hinv hflatT hL hL0).2).mp ⟨B₀, hB₀⟩)
      have hspec := (Record.chainOfF_spec htr hcov hc hinv hflatT hL hL0).1 C₀ hC₀
      have hlink : ∀ v ∈ path, RunLinked (Record.tws Cat K r) (Record.plusTagged Cat K r).2 v x := by
        intro v hv
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
        exact runLinked_of_goodD htr hcov (hreach (j + 1) (by simp; omega))
      have hsub : path ⊆ resLetters (Record.tws Cat K r) (Cat.n0 r.program) (Record.plusD Cat K r) ++
          ((chainPath (Record.pieceBase Cat K r L) C₀).map fun B => blockLetter (Record.tws Cat K r) L B 0) ++ [x] := by
        intro v hv
        rcases hkind v hv with h | h | ⟨L', B', hL', hletL', hB', rfl⟩
        · simp [h]
        · simp [h]
        · have hl' := Relation.EqvGen.trans _ _ _ (hlink _ hv₀) (Relation.EqvGen.symm _ _ (hlink _ hv))
          have hLL := Record.letterNode_eq_of_run hcov hLW hLC hf ha hL hletL hB₀ hL' hletL' hB' hl'
          subst hLL
          simp only [List.mem_append, List.mem_map, List.mem_singleton]
          exact Or.inl (Or.inr ⟨B', (hspec.cover B').mp hB', rfl⟩)
      have h1 := hndp.length_le_of_subset hsub
      have hterm : (chainPath (Record.pieceBase Cat K r L) C₀).length ≤ Record.ribbonTotal Cat K r := by
        unfold Record.ribbonTotal
        refine le_trans (le_of_eq ?_) (List.le_sum_of_mem (List.mem_map.mpr ⟨L, List.mem_range.mpr hL, rfl⟩))
        simp [hC₀]
      simp only [List.length_append, List.length_map, List.length_singleton] at h1
      unfold Record.extraFuel
      omega
    · push Not at hocc
      have hsub : path ⊆ resLetters (Record.tws Cat K r) (Cat.n0 r.program) (Record.plusD Cat K r) ++ [x] := by
        intro v hv
        rcases hkind v hv with h | h | ⟨L', B', hL', hletL', hB', rfl⟩
        · simp [h]
        · simp [h]
        · exact absurd rfl (hocc _ hv L' B' hL' hletL' hB')
      have h1 := hndp.length_le_of_subset hsub
      simp only [List.length_append, List.length_singleton] at h1
      unfold Record.extraFuel
      omega
  exact seedWalk_complete htr hcov hz hnd hch hnon hzR hnf hsil hstop hfuel


end Complete

end SymPlGH.Paper.Section14Record

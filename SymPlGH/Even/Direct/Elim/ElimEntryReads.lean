module

public import SymPlGH.Even.Direct.Elim.ElimEntryCoupon
public import SymPlGH.Even.Direct.NodeReadsFlow
public import SymPlGH.Even.Direct.Elim.ElimReads

/-!
# The read layers of a node read at their runs

Lemmas 13.25, 14.34 and 14.37.

A read layer of a node reads a strand start at a port `q0` of its row, the reader on the letter `n` of the word of
`q0`, between the first and the last piece of the word. Its variable carries the decorated letter `n` of the segments of
`q0` (`layerCarried`). The offset of the reader is the left lift of the letters of the row from that letter on
(`varLifts_readLayer`, `varLifts_readPiece`): the reader, the last piece and the ports after `q0`. That is the
running lift of the run of the segment of the letter, so every entry of the reads of a node is read at a run
(`entryAtRun_reads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Layer

variable {L : ExactFieldPresentation} {R : RecordDatum L} (P : DecoProgram)
  (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ))

/-- **The decorated letters of a segment list number the letters of its segments.** -/
theorem length_letterRefs_sum : ∀ (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm), l.length = ms.length →
    (letterRefs P l ms).length = (l.map fun s => P.len s.1).sum
  | [], [], _ => by simp [letterRefs]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | s :: l, m :: ms, h => by
      have ih := length_letterRefs_sum l ms (by simpa using h)
      simp only [letterRefs, List.zipWith_cons_cons, List.flatten_cons, List.length_append, List.length_map,
        List.length_range, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]

/-- **A read layer on a row of distinct ports carries one entry**, at the port `q0` of the row, at its base. -/
theorem mem_layerCarried_nodup (q0 : ℕ × Bool) (n : ℕ) :
    ∀ (base : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
    row.Nodup → ∀ e ∈ layerCarried P segsQ q0 n base row mss, ∃ k < row.length, row.getD k (0, false) = q0 ∧
      k < mss.length ∧
        e = ((readRef P (segsQ q0) (mss.getD k []) n).1, (readRef P (segsQ q0) (mss.getD k []) n).2, base)
  | _, [], _, _, e, he => by simp [layerCarried] at he
  | _, _ :: _, [], _, e, he => by simp [layerCarried] at he
  | base, q :: row, ms :: mss, hnd, e, he => by
      simp only [layerCarried, List.mem_append] at he
      by_cases hq : q = q0
      · subst hq
        simp only [↓reduceIte, List.mem_singleton] at he
        rcases he with rfl | he
        · exact ⟨0, by simp, rfl, by simp, rfl⟩
        · have hn : q ∉ row := (List.nodup_cons.mp hnd).1
          have hnil : ∀ (b : ℕ) (r : List (ℕ × Bool)) (m : List (List AccTerm)), q ∉ r →
              layerCarried P segsQ q n b r m = [] := by
            intro b r
            induction r generalizing b with
            | nil => intro m _; cases m <;> rfl
            | cons q' r ih =>
                intro m hm
                cases m with
                | nil => rfl
                | cons m0 m =>
                    have hq' : q' ≠ q := fun h => hm (h ▸ List.mem_cons_self)
                    simp only [layerCarried, hq', ↓reduceIte, List.nil_append, Nat.add_zero]
                    exact ih b m fun h => hm (List.mem_cons_of_mem _ h)
          rw [hnil _ row mss hn] at he
          exact absurd he List.not_mem_nil
      · simp only [hq, ↓reduceIte, List.not_mem_nil, false_or, Nat.add_zero] at he
        obtain ⟨k, hk, hkq, hkm, rfl⟩ := mem_layerCarried_nodup q0 n base row mss (List.nodup_cons.mp hnd).2 e he
        exact ⟨k + 1, by simpa using hk, by simpa using hkq, by simpa using hkm, rfl⟩

end Layer

section Reads

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {P : DecoProgram} {segs : ℕ → List (ℕ × Bool)} {addr : ℕ → ℕ}
  (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ))

/-- **Every entry of the reads of a node is read at a run** Lemmas 14.34 and 14.37: on a row of
distinct ports, every strand start read at a port of the row cutting the word of the port at its reader, every entry of
its read layer, its members and the members of the runs read through one map, has the member of the segment of its
letter, the segment of its run, and its reader at the running lift of the run. -/
theorem entryAtRun_reads (hseg : ∀ q, segsLetters X.letterOf P (portSegsW segs q) = portWordLetters X ws addr q)
    (hsegs : ∀ q, portSegsW segs q = segPairs (portSegsAt segsAt addr q))
    (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (empty : ws.word e0 = [])
    {row : List (ℕ × Bool)} (hnd : row.Nodup)
    {mss : List (List AccTerm)}
    (hlens : List.Forall₂ (fun q ms => ms.length = (portSegsAt segsAt addr q).length) row mss)
    (f : AccTerm → AccTerm) (ν : ℕ → H) (ρ : H) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c₀ : CExpr R₀.signature),
      (∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st) →
      ∀ x : NodeW R₀, x.1 = withReads letter endOf e0 addr row pieces c₀ → x.2.1 = mss.map (List.map f) →
      ∀ e ∈ readsCarried P (portSegsAt segsAt addr) ws letter endOf e0 addr row mss pieces c₀,
        EntryAtRun T X ws P segs addr ν ρ (row, x) (f e.1, e.2)
  | [], _, _, _, _, _, e, he => by simp [readsCarried] at he
  | st :: rest, c₀, hcut, x, hc, hx, e, he => by
      by_cases hin : readPort endOf st ∈ row
      · have hW : withReads letter endOf e0 addr row (st :: rest) c₀ = withReads letter endOf e0 addr row rest
            (.comp c₀ (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row)) := by
          simp only [withReads, List.foldl_cons, hin, ite_true]
        simp only [readsCarried, hin, ↓reduceIte, List.mem_append] at he
        rcases he with he | he
        · -- the entry of the read layer of `st`
          obtain ⟨k, hk, hkq, hkm, rfl⟩ := mem_layerCarried_nodup P (portSegsAt segsAt addr) _ _ _ row mss hnd e he
          obtain ⟨xl, hx1, hxa, hcutW⟩ := hcut st List.mem_cons_self hin
          obtain ⟨Q, hQ⟩ : ∃ Q, row.getD k (0, false) = Q := ⟨_, rfl⟩
          have hQr : Q = readPort endOf st := hQ ▸ hkq
          rw [← hQr]
          rw [← hQr] at hcutW
          set u := readPorts st.2 (endOf st.2.2.1) with hu
          have hlenk : (mss.getD k []).length = (portSegsAt segsAt addr Q).length := by
            rw [← hQ, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hkm]
            exact hlens.get hk hkm
          have hport : ((portSegsAt segsAt addr Q).map fun s => P.len s.1).sum =
              (portWordLetters X ws addr Q).length := by
            rw [sum_len_eq_segsLetters (R := R₀) P X.letterOf, ← hsegs, hseg]
          have hnlt : (portWordAt ws u.1).length <
              (letterRefs P (portSegsAt segsAt addr Q) (mss.getD k [])).length := by
            rw [length_letterRefs_sum P _ _ hlenk.symm, hport, portWordLetters, List.length_map, ← hcutW]
            simp
          obtain ⟨g, hg, idx, hidx, hneq, hget⟩ :=
            letterRefs_get P (portSegsAt segsAt addr Q) (mss.getD k []) hlenk.symm _ hnlt
          have hrr : readRef P (portSegsAt segsAt addr Q) (mss.getD k []) (portWordAt ws u.1).length =
              ((mss.getD k []).getD g .one, ((portSegsAt segsAt addr Q).getD g seg₀).1, idx,
                ((portSegsAt segsAt addr Q).getD g seg₀).2.1) := by
            rw [readRef, List.getD_eq_getElem _ _ hnlt, hget]
          rw [hrr]
          have hxk : x.2.1.getD k [] = (mss.getD k []).map f := by
            rw [hx, List.getD_eq_getElem _ _ (by simpa using hkm), List.getD_eq_getElem _ _ hkm]
            simp
          have hPS : portSegsW segs Q = segPairs (portSegsAt segsAt addr Q) := hsegs _
          refine ⟨k, g, ⟨hk, by rw [hxk, List.length_map, hlenk]; exact hg⟩, ?_, ?_, ?_⟩
          · dsimp only
            rw [hxk, List.getD_eq_getElem ((mss.getD k []).map f) _ (by rw [List.length_map, hlenk]; exact hg),
              List.getElem_map, List.getD_eq_getElem (mss.getD k []) _ (by rw [hlenk]; exact hg)]
          · dsimp only
            rw [hQ, hPS, segPairs_getD_seg₀]
          · intro t' ht' a l hlk
            dsimp only at ht' hlk
            have hlen1 : P.len ((portSegsAt segsAt addr Q).getD g seg₀).1 = 1 := by
              have := congrArg List.length ht'
              simpa using this
            have hidx0 : idx = 0 := by omega
            subst hidx0
            obtain ⟨S, hSdef⟩ : ∃ S, portSegsW segs Q = S := ⟨_, rfl⟩
            have hSP : S = segPairs (portSegsAt segsAt addr Q) := by rw [← hSdef]; exact hPS
            have hiS : g < S.length := by rw [hSP, segPairs, List.length_map]; exact hg
            have hn : (portWordAt ws u.1).length = (segsLetters X.letterOf P (S.take g)).length := by
              rw [hneq, Nat.add_zero, sum_len_eq_segsLetters (R := R₀) P X.letterOf, hSP, segPairs, List.map_take]
              rfl
            have hletS : segLetters X.letterOf P (S.getD g (0, false)) = [X.letterOf t'.1] := by
              simp only [hSP, segPairs_getD_seg₀, segLetters]
              rw [ht']
              rfl
            have hdropS : segsLetters X.letterOf P (S.drop g) =
                X.letterOf t'.1 :: segsLetters X.letterOf P (S.drop (g + 1)) := by
              rw [List.getD_eq_getElem _ _ hiS] at hletS
              rw [List.drop_eq_getElem_cons hiS]
              simp only [segsLetters, List.flatMap_cons]
              rw [show segLetters X.letterOf P S[g] = [X.letterOf t'.1] from hletS]
              rfl
            have hpw : segsLetters X.letterOf P S = (portWordAt ws u.1).map X.letterOf ++
                (X.letterOf xl :: (portWordAt ws u.2.2).map X.letterOf) := by
              rw [← hSdef, hseg, portWordLetters, ← hcutW]
              simp
            have hSsplit : segsLetters X.letterOf P S =
                segsLetters X.letterOf P (S.take g) ++ segsLetters X.letterOf P (S.drop g) := by
              simp only [segsLetters, ← List.flatMap_append, List.take_append_drop]
            have hdrop2 : segsLetters X.letterOf P (S.drop g) =
                X.letterOf xl :: (portWordAt ws u.2.2).map X.letterOf := by
              have h1 := hpw
              rw [hSsplit] at h1
              exact List.append_inj_right h1 (by rw [List.length_map, hn])
            rw [hdropS] at hdrop2
            have hax : X.letterOf xl = X.letterOf t'.1 := (List.cons.inj hdrop2).1.symm
            have hrest : segsLetters X.letterOf P (S.drop (g + 1)) = (portWordAt ws u.2.2).map X.letterOf :=
              (List.cons.inj hdrop2).2
            -- the offset of the reader
            have hkq' : row.getD k (0, false) = readPort endOf st := hkq
            have hrow : row = row.take k ++ readPort endOf st :: row.drop (k + 1) := by
              rw [← hkq', List.getD_eq_getElem _ _ hk, ← List.drop_eq_getElem_cons hk, List.take_append_drop]
            have hnd' := hrow ▸ hnd
            have h₁ : readPort endOf st ∉ row.take k := fun h => (List.nodup_append.mp hnd').2.2 _ h _
              List.mem_cons_self rfl
            have h₂ : readPort endOf st ∉ row.drop (k + 1) :=
              (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1
            have hlay : varLifts T X ws (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) ρ =
                [(some (letter (st.2.2.1, endOf st.2.2.1)), leftLift T.σ (letter (st.2.2.1, endOf st.2.2.1) ::
                  (portWordAt ws u.2.2).map X.letterOf) (leftLift T.σ (rowWordLetters X ws addr (row.drop (k + 1)))
                    ρ))] := by
              conv_lhs => rw [hrow]
              rw [varLifts_readLayer T X ws e0 addr empty _ _ ρ _ h₂ _ h₁, readPieceOf, varLifts_readPiece]
            have hoff : (varLifts T X ws x.1 ρ)[nVars c₀]? = some (some (X.letterOf t'.1),
                (wordPerm T.σ (X.letterOf t'.1 :: (segsLetters X.letterOf P (S.drop (g + 1)) ++
                  rowWordLetters X ws addr (row.drop (k + 1)))))⁻¹ * ρ) := by
              rw [hc, hW, varLifts_withReads, varLifts_comp, List.append_assoc,
                List.getElem?_append_right (by rw [length_varLifts, length_liftVarKinds]),
                length_varLifts, length_liftVarKinds, Nat.sub_self, hlay]
              simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq]
              refine ⟨by rw [hxa, hax], ?_⟩
              rw [hrest, hxa, hax, ← leftLift_append]
              rfl
            rw [hoff] at hlk
            simp only [Option.some.injEq, Prod.mk.injEq] at hlk
            obtain ⟨rfl, rfl⟩ := hlk
            have hrun := runLift_eq_leftLift_drop (T := T) hseg row hk g ρ
            have hsplit := rowWordLetters_split_run hseg row hk g
            rw [hQ, hSdef, hdropS] at hsplit
            rw [hQ, hSdef] at hrun
            have hdrop : (rowWordLetters X ws addr row).drop ((rowWordLetters X ws addr (row.take k)).length +
                (segsLetters X.letterOf P (S.take g)).length) =
                X.letterOf t'.1 :: (segsLetters X.letterOf P (S.drop (g + 1)) ++
                  rowWordLetters X ws addr (row.drop (k + 1))) := by
              rw [hsplit, ← List.append_assoc, List.drop_left' (by simp)]
              rfl
            dsimp only
            rw [hQ, hSdef, hrun, hdrop]
            rfl
        · exact entryAtRun_reads hseg hsegs letter endOf e0 empty hnd hlens f ν ρ rest _
            (fun st' hst' => hcut st' (List.mem_cons_of_mem _ hst')) x (by rw [hc, hW]) hx e he
      · have hW : withReads letter endOf e0 addr row (st :: rest) c₀ = withReads letter endOf e0 addr row rest c₀ := by
          simp only [withReads, List.foldl_cons, hin, ite_false]
        simp only [readsCarried, hin, ↓reduceIte] at he
        exact entryAtRun_reads hseg hsegs letter endOf e0 empty hnd hlens f ν ρ rest c₀
          (fun st' hst' => hcut st' (List.mem_cons_of_mem _ hst')) x (by rw [hc, hW]) hx e he

end Reads

end SymPlGH.Record.Direct

module

public import SymPlGH.Even.Direct.Compile.CompileReplay

/-!
# The leaf occurrences of the cuts at the strand starts

See Lemma 14.34. A cut writes the prefix or the suffix of a word along one path (`DecoProgram.piece`); its
leaf occurrences are the first or the last occurrences of the word (`occs_piece`). The letter piece of a strand start
`(e, k)` therefore reads one leaf occurrence, the `k`-th of the word of its ribbon (`occs_cutStart`, `occs_cutStarts`),
and the end of its reader is the orientation of that occurrence (`readEnd_startPieces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace DecoProgram

/-- **Appending nodes keeps the leaf occurrences of the earlier nodes.** -/
theorem occs_append (P Q : DecoProgram) : ∀ i, i < P.length → (P ++ Q).occs i = P.occs i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  have e : ∀ j, (if _h : j < i then (P ++ Q).occs j else []) = (if _h : j < i then P.occs j else []) := fun j => by
    by_cases hj : j < i
    · simp only [hj, dite_true]
      exact ih j hj (by omega)
    · simp [hj]
  rw [occs, occs, node_append P Q hi]
  generalize P.node i = n
  cases n with
  | empty => rfl
  | letter p => rfl
  | cat l r => simp only [e l, e r]
  | dual j =>
      have e' : (if _h : j < i then ((P ++ Q).occs j).reverse.map (fun x => (x.1, !x.2)) else []) =
          (if _h : j < i then (P.occs j).reverse.map (fun x => (x.1, !x.2)) else []) := by
        by_cases hj : j < i
        · simp only [hj, dite_true]
          rw [ih j hj (by omega)]
        · simp [hj]
      simp only [e']
  | deco h j => simp only [e j]

/-- An address outside the program has no occurrences. -/
theorem occs_of_length_le (P : DecoProgram) {i : ℕ} (hi : P.length ≤ i) : P.occs i = [] := by
  rw [occs, node_of_length_le P hi]

/-- A pushed empty node has no occurrences. -/
theorem occs_push_empty (P : DecoProgram) : (P ++ [DecoNode.empty]).occs P.length = [] := by
  rw [occs, node_push]

/-- The occurrences of a pushed concatenation are those of its parts. -/
theorem occs_push_cat (P : DecoProgram) (l r : ℕ) :
    (P ++ [DecoNode.cat l r]).occs P.length = P.occs l ++ P.occs r := by
  rw [occs, node_push]
  simp only
  congr 1
  · split_ifs with hl
    · exact occs_append P _ l hl
    · exact (occs_of_length_le P (by omega)).symm
  · split_ifs with hr
    · exact occs_append P _ r hr
    · exact (occs_of_length_le P (by omega)).symm

/-- The occurrences of a pushed dual are the reversed flipped occurrences of its argument. -/
theorem occs_push_dual (P : DecoProgram) (j : ℕ) :
    (P ++ [DecoNode.dual j]).occs P.length = (P.occs j).reverse.map fun x => (x.1, !x.2) := by
  rw [occs, node_push]
  simp only
  split_ifs with hj
  · rw [occs_append P _ j hj]
  · rw [occs_of_length_le P (by omega)]
    rfl

/-- The occurrences of a pushed decoration are those of its argument. -/
theorem occs_push_deco (P : DecoProgram) (h j : ℕ) :
    (P ++ [DecoNode.deco h j]).occs P.length = P.occs j := by
  rw [occs, node_push]
  simp only
  split_ifs with hj
  · exact occs_append P _ j hj
  · exact (occs_of_length_le P (by omega)).symm

/-- **A cut reads the first or the last leaf occurrences of the word** (Lemma 14.34, proof). -/
theorem occs_piece (ps : DecoProgram) : ∀ (i k : ℕ) (front : Bool),
    (piece ps i k front).1.occs (piece ps i k front).2 =
      if front then (ps.occs i).take k else (ps.occs i).drop k := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro k front
  have keep : ∀ (q : DecoProgram × ℕ), (∃ extra, q.1 = ps ++ extra) → ∀ j, j < ps.length →
      q.1.occs j = ps.occs j := by
    rintro q ⟨extra, he⟩ j hj
    rw [he]
    exact occs_append ps extra j hj
  have hlen : ∀ j, len ps j = (ps.occs j).length := fun j => (length_occs ps j).symm
  rw [piece]
  by_cases h1 : (front && decide (len ps i ≤ k)) = true
  · simp only [h1, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨rfl, hk⟩ := h1
    simp only [↓reduceIte]
    rw [List.take_of_length_le (by rw [← hlen]; exact hk)]
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : (!front && decide (k = 0)) = true
  · simp only [h2, ↓reduceIte]
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    simp
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : (!front && decide (len ps i ≤ k)) = true
  · simp only [h3, ↓reduceIte]
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at h3
    obtain ⟨rfl, hk⟩ := h3
    simp only [push, Bool.false_eq_true, ↓reduceIte]
    rw [occs_push_empty, List.drop_of_length_le (by rw [← hlen]; exact hk)]
  simp only [h3, Bool.false_eq_true, ↓reduceIte]
  have notFrontLen : front = false → k ≠ 0 ∧ k < len ps i := by
    intro hf
    subst hf
    simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq] at h2 h3
    exact ⟨h2, Nat.lt_of_not_le h3⟩
  have frontLen : front = true → k < len ps i := by
    intro hf
    subst hf
    simp only [Bool.true_and, decide_eq_true_eq] at h1
    exact Nat.lt_of_not_le h1
  generalize hn : node ps i = n
  cases n with
  | empty =>
      have O : ps.occs i = [] := by rw [occs, hn]
      rw [O]
      cases front <;> simp
  | letter p =>
      have O : ps.occs i = [(i, true)] := by rw [occs, hn]
      have hl1 : len ps i = 1 := by rw [hlen, O]; rfl
      cases front with
      | true =>
          have : k = 0 := by have := frontLen rfl; omega
          subst this
          simp only [↓reduceIte, push]
          rw [occs_push_empty]
          simp
      | false =>
          have := notFrontLen rfl
          omega
  | cat l r =>
      have hi : i < ps.length := lt_length_of_node_ne (by rw [hn]; exact DecoNode.noConfusion)
      have O : ps.occs i = (if _hl : l < i then ps.occs l else []) ++ (if _hr : r < i then ps.occs r else []) := by
        rw [occs, hn]
      simp only at ⊢
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, dite_true] at O ⊢
          cases front with
          | true =>
              simp only [↓reduceIte]
              by_cases hkl : k ≤ len ps l
              · simp only [hkl, ↓reduceIte]
                rw [ih l hl k true, O]
                simp only [↓reduceIte]
                exact (List.take_append_of_le_length (by rw [← hlen]; exact hkl)).symm
              · simp only [hkl, ↓reduceIte, push]
                have pre := (piece_spec ps r (k - len ps l) true).1
                rw [occs_push_cat, keep _ pre l (by omega), ih r hr (k - len ps l) true, O]
                simp only [↓reduceIte]
                rw [List.take_append, List.take_of_length_le (l := ps.occs l) (by rw [← hlen]; omega), hlen]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hkl : len ps l ≤ k
              · simp only [hkl, ↓reduceIte]
                rw [ih r hr (k - len ps l) false, O]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [List.drop_append, List.drop_of_length_le (l := ps.occs l) (by rw [← hlen]; exact hkl), hlen]
                rfl
              · simp only [hkl, ↓reduceIte, push]
                have pre := (piece_spec ps l k false).1
                rw [occs_push_cat, keep _ pre r (by omega), ih l hl k false, O]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [List.drop_append, Nat.sub_eq_zero_of_le (by rw [← hlen]; omega), List.drop_zero]
        · simp only [hl, hr, dite_true, dite_false, List.append_nil] at O ⊢
          rw [ih l hl k front, O]
      · by_cases hr : r < i
        · simp only [hl, hr, dite_true, dite_false, List.nil_append] at O ⊢
          rw [ih r hr k front, O]
        · simp only [hl, hr, dite_false, List.append_nil] at O ⊢
          rw [O]
          cases front <;> simp
  | dual j =>
      have O : ps.occs i = if _hj : j < i then (ps.occs j).reverse.map (fun x => (x.1, !x.2)) else [] := by
        rw [occs, hn]
      simp only at ⊢
      by_cases hj : j < i
      · simp only [hj, dite_true] at O ⊢
        simp only [push]
        rw [occs_push_dual, ih j hj (len ps j - k) (!front), O]
        cases front with
        | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [← List.map_take, List.take_reverse, hlen j]
        | false =>
            simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
            rw [← List.map_drop, List.drop_reverse, hlen j]
      · simp only [hj, dite_false] at O ⊢
        rw [O]
        cases front <;> simp
  | deco h j =>
      have O : ps.occs i = if _hj : j < i then ps.occs j else [] := by rw [occs, hn]
      simp only at ⊢
      by_cases hj : j < i
      · simp only [hj, dite_true] at O ⊢
        simp only [push]
        rw [occs_push_deco, ih j hj k front, O]
      · simp only [hj, dite_false] at O ⊢
        rw [O]
        cases front <;> simp

end DecoProgram

/-- **The letter piece of a cut reads the `k`-th leaf occurrence of the word.** -/
theorem occs_cutStart (z : ℕ) (ps : DecoProgram) (A k : ℕ) (hz : z < ps.length) (hzo : ps.occs z = [])
    (hA : A < ps.length) :
    (cutStart z ps A k).1.occs (cutStart z ps A k).2.2.1 = ((ps.occs A).take (k + 1)).drop k := by
  set P1 := DecoProgram.piece ps A k true with hP1
  set C1 := DecoProgram.pushCopy P1.1 z P1.2 with hC1
  set P2 := DecoProgram.piece C1.1 A (k + 1) false with hP2
  set C2 := DecoProgram.pushCopy P2.1 z P2.2 with hC2
  set P3 := DecoProgram.piece C2.1 A (k + 1) true with hP3
  set P4 := DecoProgram.piece P3.1 P3.2 k false with hP4
  set C3 := DecoProgram.pushCopy P4.1 z P4.2 with hC3
  have eP1 : ∃ extra, P1.1 = ps ++ extra := piece_extends _ _ _ _
  have eC1 : ∃ extra, C1.1 = P1.1 ++ extra := ⟨_, DecoProgram.pushCopy_fst _ _ _⟩
  have eP2 : ∃ extra, P2.1 = C1.1 ++ extra := piece_extends _ _ _ _
  have eC2 : ∃ extra, C2.1 = P2.1 ++ extra := ⟨_, DecoProgram.pushCopy_fst _ _ _⟩
  have eP3 : ∃ extra, P3.1 = C2.1 ++ extra := piece_extends _ _ _ _
  have eP4 : ∃ extra, P4.1 = P3.1 ++ extra := piece_extends _ _ _ _
  have e4 := extends_trans (extends_trans (extends_trans eP1 eC1) eP2) eC2
  have e6 := extends_trans (extends_trans e4 eP3) eP4
  have keep : ∀ (Q : DecoProgram), (∃ extra, Q = ps ++ extra) → ∀ j, j < ps.length → Q.occs j = ps.occs j := by
    rintro Q ⟨extra, rfl⟩ j hj
    exact DecoProgram.occs_append ps extra j hj
  show C3.1.occs C3.2 = _
  rw [hC3, DecoProgram.pushCopy_fst, DecoProgram.pushCopy_snd, DecoProgram.occs_push_cat, keep _ e6 z hz, hzo,
    List.append_nil, hP4, DecoProgram.occs_piece, hP3, DecoProgram.occs_piece, keep _ e4 A hA]
  rfl

/-- **The letter pieces of the cuts at the strand starts read the `k`-th leaf occurrences of their ribbons.** -/
theorem occs_cutStarts (z : ℕ) (addr : ℕ → ℕ) :
    ∀ (sts : List StrandStart) (ps : DecoProgram), z < ps.length → ps.occs z = [] → DecoProgram.word ps z = [] →
      (∀ s ∈ sts, addr s.1 < ps.length) →
      List.Forall₂ (fun s t => (cutStarts z addr ps sts).1.occs t.2.1 = ((ps.occs (addr s.1)).take (s.2 + 1)).drop s.2)
        sts (cutStarts z addr ps sts).2
  | [], _, _, _, _, _ => List.Forall₂.nil
  | s :: rest, ps, hz, hzo, hzw, hA => by
    obtain ⟨e, l1, l2, l3, -, -, -⟩ := cutStart_spec z ps (addr s.1) s.2 hz hzw (hA s List.mem_cons_self)
    set c := cutStart z ps (addr s.1) s.2 with hc
    have hlen := length_extends e
    have keepc : ∀ j, j < ps.length → c.1.occs j = ps.occs j := by
      obtain ⟨extra, he⟩ := e
      intro j hj
      rw [he]
      exact DecoProgram.occs_append ps extra j hj
    have hzw' : DecoProgram.word c.1 z = [] := by rw [word_extends e hz, hzw]
    have ih := occs_cutStarts z addr rest c.1 (by omega) (by rw [keepc z hz, hzo]) hzw'
      (fun s' hs' => by have := hA s' (List.mem_cons_of_mem _ hs'); omega)
    obtain ⟨e', -⟩ := cutStarts_spec z addr rest c.1 (by omega) hzw'
      (fun s' hs' => by have := hA s' (List.mem_cons_of_mem _ hs'); omega)
    simp only [cutStarts]
    refine List.Forall₂.cons ?_ (forall₂_imp_mem ih fun s' hs' t' h => ?_)
    · obtain ⟨extra, he'⟩ := e'
      show (cutStarts z addr c.1 rest).1.occs c.2.2.1 = _
      rw [he', DecoProgram.occs_append c.1 extra _ l2, hc,
        occs_cutStart z ps (addr s.1) s.2 hz hzo (hA s List.mem_cons_self)]
    · rw [h, keepc _ (hA s' (List.mem_cons_of_mem _ hs'))]

/-- **The reader of a strand start reads the `k`-th leaf occurrence of its ribbon**, when its letter piece has one
letter: its end is the orientation of that occurrence. -/
theorem readEnd_startPieces (progOf : MacroState → DecoProgram) (addrOf : MacroState → ℕ → ℕ) (p : MacroState)
    (starts : ∀ s ∈ labelStarts p, addrOf p s.1 < (progOf p).length) :
    ∀ st ∈ startPieces progOf addrOf p, ((compressDeco progOf addrOf p).word st.2.2.1).length = 1 →
      ∃ x, ((compressDeco progOf addrOf p).occs (addrOf p st.1.1))[st.1.2]? = some x ∧
        readEnd (compressDeco progOf addrOf p) st.2.2.1 = x.2 := by
  intro st hst hone
  set P0 := progOf p ++ [DecoNode.empty] with hP0
  have hz : (progOf p).length < P0.length := by simp [hP0]
  have hzo : P0.occs (progOf p).length = [] := DecoProgram.occs_push_empty (progOf p)
  have hA : ∀ s ∈ labelStarts p, addrOf p s.1 < P0.length := fun s hs => by
    have := starts s hs
    simp [hP0]
    omega
  have hcuts := occs_cutStarts (progOf p).length (addrOf p) (labelStarts p) P0 hz hzo (decoEmpty_word progOf p) hA
  have hst' : (compressDeco progOf addrOf p).occs st.2.2.1 =
      ((P0.occs (addrOf p st.1.1)).take (st.1.2 + 1)).drop st.1.2 := forall₂_zip_mem hcuts st hst
  have hlen1 : ((compressDeco progOf addrOf p).occs st.2.2.1).length = 1 := by
    rw [DecoProgram.length_occs, hone]
  rw [hst'] at hlen1
  have hk : st.1.2 < (P0.occs (addrOf p st.1.1)).length := by
    simp only [List.length_drop, List.length_take] at hlen1
    omega
  obtain ⟨extra, hext⟩ := (compressDeco_spec progOf addrOf p starts).1
  have hkeep : (compressDeco progOf addrOf p).occs (addrOf p st.1.1) = P0.occs (addrOf p st.1.1) := by
    rw [hext]
    exact DecoProgram.occs_append P0 extra _ (hA st.1 (List.of_mem_zip hst).1)
  refine ⟨(P0.occs (addrOf p st.1.1))[st.1.2], by rw [hkeep]; exact List.getElem?_eq_getElem hk, ?_⟩
  rw [readEnd_eq_occs _ hone, hst', drop_take_succ _ hk]
  rfl

end SymPlGH.Record.Direct

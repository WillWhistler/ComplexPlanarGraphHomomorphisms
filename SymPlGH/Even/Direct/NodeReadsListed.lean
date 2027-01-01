module

public import SymPlGH.Even.Direct.NodeDecoState

/-!
# The read runs of the nodes are listed

See Lemma 14.34. At a node of a terminal state with the decorations of
its ports as members, every entering read run is one decorated letter read by a strand start at its port
(`ReadRunsRead`), its member is the unit, and the read layer of that start carries an entry at its letter
(`exists_layerCarried`, `layerCarried_subset_readsCarried`): the read runs of the nodes are listed
(`nodes_readsListed`), as the read entries of the caps of the elimination need them (`ReadsListed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- A relation holds along two lists in step when it holds at every common index where a weaker one does. -/
theorem forall₂_mono_getElem? {α β : Type} {r s : α → β → Prop} : ∀ {l : List α} {l' : List β},
    List.Forall₂ r l l' → (∀ (k : ℕ) a b, l[k]? = some a → l'[k]? = some b → r a b → s a b) → List.Forall₂ s l l'
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, H => .cons (H 0 _ _ rfl rfl h) (forall₂_mono_getElem? t fun k a b ha hb => H (k + 1) a b ha hb)

section Refs

variable (P : DecoProgram) (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ))

/-- **The decorated letter at the start of a run** among the decorated letters of a port: after the letters of the
earlier runs. -/
theorem letterRefs_getElem?_run : ∀ (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) (_ : ms.length = l.length)
    (i : ℕ) (hi : i < l.length), 0 < P.len l[i].1 →
      (letterRefs P l ms)[((l.take i).map fun s => P.len s.1).sum]? = some (ms[i]'(by omega), (l[i].1, 0, l[i].2.1))
  | [], _, _, _, hi, _ => absurd hi (by simp)
  | _ :: _, [], h, _, _, _ => by simp at h
  | s :: l, m :: ms, _, 0, _, h1 => by
      simp only [List.getElem_cons_zero] at h1
      simp only [letterRefs, List.zipWith_cons_cons, List.flatten_cons, List.take_zero, List.map_nil, List.sum_nil]
      rw [List.getElem?_append_left (by simpa using h1)]
      simp [h1]
  | s :: l, m :: ms, h, i + 1, hi, h1 => by
      have ih := letterRefs_getElem?_run l ms (by simpa using h) i (by simpa using hi) (by simpa using h1)
      simp only [letterRefs] at ih ⊢
      simp only [List.zipWith_cons_cons, List.flatten_cons, List.take_succ_cons, List.map_cons, List.sum_cons]
      rw [List.getElem?_append_right (by simp)]
      simpa using ih

/-- **A read layer carries an entry at the letter it reads** on every occurrence of its port in the row. -/
theorem exists_layerCarried (q0 : ℕ × Bool) (n : ℕ) : ∀ (base : ℕ) (row : List (ℕ × Bool))
    (mss : List (List AccTerm)), List.Forall₂ (fun q m => m.length = (segsQ q).length) row mss → q0 ∈ row →
      ∃ ms : List AccTerm, ms.length = (segsQ q0).length ∧
        ∃ e ∈ layerCarried P segsQ q0 n base row mss, e.2.1 = (readRef P (segsQ q0) ms n).2
  | _, _, _, .nil, h => absurd h List.not_mem_nil
  | base, q :: row, m :: mss, .cons hm t, h => by
      by_cases hq : q = q0
      · subst q0
        exact ⟨m, hm, ((readRef P (segsQ q) m n).1, (readRef P (segsQ q) m n).2, base), by simp [layerCarried], rfl⟩
      · obtain ⟨ms, hms, e, he, hc⟩ := exists_layerCarried q0 n base row mss t
          ((List.mem_cons.mp h).resolve_left (Ne.symm hq))
        refine ⟨ms, hms, e, ?_, hc⟩
        simp only [layerCarried, hq, ↓reduceIte, List.nil_append, Nat.add_zero]
        exact he

variable (ws : WordProgram)

/-- **The reads of a node carry the entries of the read layer of every strand start at a port of the node.** -/
theorem layerCarried_subset_readsCarried (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ)
    (addr : ℕ → ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature), ∀ st ∈ pieces, readPort endOf st ∈ row →
      ∃ base, ∀ e ∈ layerCarried P segsQ (readPort endOf st) (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length
        base row mss, e ∈ readsCarried P segsQ ws letter endOf e0 addr row mss pieces c
  | [], _, _, h, _ => absurd h List.not_mem_nil
  | st' :: rest, c, st, hst, hrow => by
      rcases List.mem_cons.mp hst with rfl | hst
      · refine ⟨nVars c, fun e he => ?_⟩
        simp only [readsCarried, hrow, ↓reduceIte]
        exact List.mem_append_left _ he
      · by_cases h' : readPort endOf st' ∈ row
        · simp only [readsCarried, h', ↓reduceIte]
          obtain ⟨base, hb⟩ := layerCarried_subset_readsCarried letter endOf e0 addr row mss rest
            (.comp c (readLayer e0 addr (readPort endOf st') (readPieceOf letter endOf st') row)) st hst hrow
          exact ⟨base, fun e he => List.mem_append_right _ (hb e he)⟩
        · simp only [readsCarried, h', ↓reduceIte]
          exact layerCarried_subset_readsCarried letter endOf e0 addr row mss rest c st hst hrow

end Refs

section Nodes

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (cutsAtOf : MacroState → ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ)) (cwOf cvOf : MacroState → MacroVertex → ℕ → List AccTerm)
  (memOf : MacroState → MacroVertex → ℕ × Bool × Bool × ℕ → AccTerm) (rdOf : MacroState → ℕ × Bool → List Bool)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)

/-- **The read runs of the nodes of a terminal state are listed** (Lemma 14.34): with the decorations of
their ports as members, every entering read run of a node is one decorated letter read by a strand start at its port
(`ReadRunsRead`), its member is the unit, and the read layer of that start carries an entry at its letter. -/
theorem nodes_readsListed (p : MacroState)
    (hsegsOf : ∀ e, segsOf p e = segPairs (segsAt p (addrOf p e)))
    (hent : ∀ q, entOf p q = (portSegsAt (segsAt p) (addrOf p) q).map fun s => !s.2.2.1)
    (hruns : ∀ v ∈ p.1.2.2, ReadRunsRead (compressDeco progOf addrOf p) (segsAt p) (addrOf p)
      (compressWords progOf addrOf p) (readEnd (compressDeco progOf addrOf p)) (entOf p) (rdOf p)
      (startPieces progOf addrOf p) v.2)
    (hlen : ∀ v ∈ p.1.2.2, List.Forall₂ (fun q m => m.length = (segsOf p q.1).length) v.2
      (nodePortsOf NT progOf addrOf raOf cutsAtOf segsAt cwOf cvOf rdOf p v)) :
    ∀ v ∈ p.1.2.2, ∀ (c : CExpr R.signature) (ts : List (ℕ × DecoSel R AccTerm)),
      ReadsListed (compressDeco progOf addrOf p) (segsOf p) (entOf p) (rdOf p)
        (v.2, (c, nodePortsDeco addrOf segsAt memOf rdOf p v, ts,
          nodeCarriedOf X NT T progOf addrOf raOf cutsAtOf segsAt cwOf cvOf rdOf p v)) := by
  intro v hv c ts
  have hlenQ : ∀ q : ℕ × Bool, (segsOf p q.1).length = (portSegsAt (segsAt p) (addrOf p) q).length := by
    intro q
    rw [hsegsOf, length_portSegsAt]
    simp [segPairs]
  have hPW : ∀ q : ℕ × Bool, portSegsW (segsOf p) q = segPairs (portSegsAt (segsAt p) (addrOf p) q) := by
    intro q
    rw [show segsOf p = fun e => segPairs (segsAt p (addrOf p e)) from funext hsegsOf]
    exact portSegsW_segPairs (segsAt p) (addrOf p) q
  have hlD : List.Forall₂ (fun q m => m.length = (portSegsAt (segsAt p) (addrOf p) q).length) v.2
      (nodePortsDeco addrOf segsAt memOf rdOf p v) :=
    forall₂_enterFrames (portSegsAt (segsAt p) (addrOf p)) (rdOf p) 0 v.2 _
      (forall₂_runsDeco (segsAt p) (addrOf p) (memOf p v) v.2)
  have hlO : List.Forall₂ (fun q m => m.length = (portSegsAt (segsAt p) (addrOf p) q).length) v.2
      (nodePortsOf NT progOf addrOf raOf cutsAtOf segsAt cwOf cvOf rdOf p v) :=
    (hlen v hv).imp fun q m h => by rw [h, hlenQ]
  show List.Forall₂ (RunsListed (compressDeco progOf addrOf p) (segsOf p) (entOf p) (rdOf p)
    (nodeCarriedOf X NT T progOf addrOf raOf cutsAtOf segsAt cwOf cvOf rdOf p v)) v.2
    (nodePortsDeco addrOf segsAt memOf rdOf p v)
  refine forall₂_mono_getElem? hlD fun k q ms hq hms hl => ?_
  intro i hi he hr
  have hqrow : q ∈ v.2 := List.mem_of_getElem? hq
  have hiQ : i < (portSegsAt (segsAt p) (addrOf p) q).length := by rw [← hl]; exact hi
  obtain ⟨st, hst, hport, hn, t, ht, -, -⟩ := hruns v hv q hqrow i hiQ he hr
  have h1 : (compressDeco progOf addrOf p).len (portSegsAt (segsAt p) (addrOf p) q)[i].1 = 1 := by
    have := congrArg List.length ht
    simpa using this
  have hseg : (portSegsW (segsOf p) q).getD i (0, false) =
      ((portSegsAt (segsAt p) (addrOf p) q)[i].1, (portSegsAt (segsAt p) (addrOf p) q)[i].2.1) := by
    rw [hPW, List.getD_eq_getElem _ _ (by simpa [segPairs] using hiQ)]
    simp [segPairs]
  refine ⟨?_, ?_, ?_⟩
  · rw [hseg]
    exact h1
  · have hs : (portSegsAt (segsAt p) (addrOf p) q)[i]? = some (portSegsAt (segsAt p) (addrOf p) q)[i] :=
      List.getElem?_eq_getElem hiQ
    have hfl : (portSegsAt (segsAt p) (addrOf p) q)[i].2.2.1 = false := by
      rw [hent, List.getD_eq_getElem?_getD, List.getElem?_map, hs] at he
      simpa using he
    have hmem := enterFrames_getD (portSegsAt (segsAt p) (addrOf p)) (rdOf p) 0 v.2
      (runsDeco (segsAt p) (addrOf p) (memOf p v) v.2) k q i _ (forall₂_runsDeco (segsAt p) (addrOf p) (memOf p v) v.2)
      hq hs
    simp only [hfl, hr, Bool.false_eq_true, ↓reduceIte] at hmem
    have hk : (nodePortsDeco addrOf segsAt memOf rdOf p v).getD k [] = ms := by
      rw [List.getD_eq_getElem?_getD, hms]; rfl
    rw [← hk]
    show frameOf (((enterFrames (portSegsAt (segsAt p) (addrOf p)) (rdOf p) 0 v.2
      (runsDeco (segsAt p) (addrOf p) (memOf p v) v.2)).getD k []).getD i .one) = none
    rw [hmem]
    rfl
  · obtain ⟨base, hsub⟩ := layerCarried_subset_readsCarried (compressDeco progOf addrOf p)
      (portSegsAt (segsAt p) (addrOf p)) (compressWords progOf addrOf p) (readLetterOf X progOf addrOf p)
      (readEnd (compressDeco progOf addrOf p)) (progOf p).length (addrOf p) v.2
      (nodePortsOf NT progOf addrOf raOf cutsAtOf segsAt cwOf cvOf rdOf p v) (startPieces progOf addrOf p)
      (nodeExprC NT T p.1.1 (compressWords progOf addrOf p) (addrOf p) (raOf p)
        (cutCapsOf NT progOf addrOf raOf cutsAtOf p) v) st hst (by rw [hport]; exact hqrow)
    rw [hport, hn] at hsub
    obtain ⟨ms', hms', e, he', hc⟩ := exists_layerCarried (compressDeco progOf addrOf p)
      (portSegsAt (segsAt p) (addrOf p)) q
      (((portSegsAt (segsAt p) (addrOf p) q).take i).map fun s => (compressDeco progOf addrOf p).len s.1).sum base v.2
      _ hlO hqrow
    refine ⟨e, List.mem_append_right _ (hsub e he'), ?_⟩
    have hrl := letterRefs_getElem?_run (compressDeco progOf addrOf p) (portSegsAt (segsAt p) (addrOf p) q) ms'
      hms' i hiQ (by rw [h1]; omega)
    have hrr : (readRef (compressDeco progOf addrOf p) (portSegsAt (segsAt p) (addrOf p) q) ms'
        (((portSegsAt (segsAt p) (addrOf p) q).take i).map fun s => (compressDeco progOf addrOf p).len s.1).sum).2 =
        ((portSegsAt (segsAt p) (addrOf p) q)[i].1, 0, (portSegsAt (segsAt p) (addrOf p) q)[i].2.1) := by
      simp only [readRef, List.getD_eq_getElem?_getD, hrl, Option.getD_some]
    rw [hc, hrr, runLetterW, hseg]

end Nodes

end SymPlGH.Record.Direct

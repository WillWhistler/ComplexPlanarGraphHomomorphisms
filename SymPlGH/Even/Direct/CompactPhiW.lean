module

public import SymPlGH.Even.Direct.CompactPieces
public import SymPlGH.Even.Direct.CompactTerminal
public import SymPlGH.Even.Direct.Route.RouteDeco
public import SymPlGH.Even.Direct.PositionsFarSizes
/-!
# The compressed program with the pieces of the recipe words

Lemma 14.23 (the strings are stored by reference; the decorated word program up to an
address map on the addresses the compilation reads).

The compressed program is followed by one slice node for every piece of every recipe word that the expressions read
(`compactDecoW`): the slice of the written recipe word at the interval of the piece, by two descents (`sliceFold`). The
table of the address map pairs the copy of every piece in the decorated replay with its slice, after the pairs of
`phiTable` (`phiTableW`). The extended program agrees with the compressed program below its length and its slice nodes
read intervals of earlier words (`compactDecoW_prefix`); the address map is unchanged at the old keys and at the
ribbons (`phiOfW_old`, `phiOfW_ribbon`). Every pair of the table joins addresses of the two programs carrying one
decorated word (`phiTableW_pairs`), so the address map moves every address the expressions read with its word: the
wrappers, the copies of the recipe words, their legs and the pieces of their spines, the letter pieces, the pieces of
the cuts and of the starts, the empty word and the ribbons (`phiOfW_ports`; at the route `routePhiOfW_ports`). It
moves every wrapper and the address of every word the same way (`phiOfW_origin`; at the route, the pieces of a table
of origins, `routePhiOfW_origins`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace KeyRuns

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## Tables -/

/-- Looking up in a concatenated table looks in the first part and then in the second. -/
theorem lookup_append {β : Type} (a : ℕ) :
    ∀ (T₁ T₂ : List (ℕ × β)), (T₁ ++ T₂).lookup a = (T₁.lookup a).or (T₂.lookup a)
  | [], _ => rfl
  | (k, v) :: T₁, T₂ => by
      by_cases h : a = k
      · subst h
        simp [List.lookup_cons_self]
      · have hb : (a == k) = false := by simpa using h
        simp only [List.cons_append, List.lookup_cons, hb]
        exact lookup_append a T₁ T₂

/-- Cutting the starts gives one entry for every strand start. -/
alias length_cutStarts_snd := SymPlGH.Record.Direct.CompileProg.length_cutStarts

/-- Every component of a triple of the first list is a key of the pairs of two lists of triples, when the second list is
at least as long. -/
theorem mem_triplePairs_keys {ts ts' : List (ℕ × ℕ × ℕ)} (hl : ts.length ≤ ts'.length) {a : ℕ}
    (ha : a ∈ ts.flatMap fun t => [t.1, t.2.1, t.2.2]) : a ∈ (triplePairs ts ts').map Prod.fst := by
  obtain ⟨t, ht, hat⟩ := List.mem_flatMap.mp ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
  have hz : (ts[i], ts'[i]'(by omega)) ∈ ts.zip ts' :=
    List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
  unfold triplePairs
  rw [List.map_flatMap]
  refine List.mem_flatMap.mpr ⟨_, hz, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hat
  rcases hat with rfl | rfl | rfl <;> simp

/-! ## The slices -/

/-- The slices of intervals of words of a program, the `j`-th over the image `i₀ + j`. -/
def sliceRun (i0 : ℕ) (es : List (ℕ × (ℕ × ℕ))) (st : DecoProgram × List ℕ) : DecoProgram × List ℕ :=
  (es.mapIdx fun j x => KNode.sub (i0 + j) x.2.1 x.2.2).foldl (transStep (0, 0, 0, 0)) st

/-- Running the slices on a list headed by a slice performs one translation step for it. -/
theorem sliceRun_cons (i0 : ℕ) (x : ℕ × (ℕ × ℕ)) (es : List (ℕ × (ℕ × ℕ))) (st : DecoProgram × List ℕ) :
    sliceRun i0 (x :: es) st = sliceRun (i0 + 1) es (transStep (0, 0, 0, 0) st (.sub i0 x.2.1 x.2.2)) := by
  have e : (fun j (y : ℕ × (ℕ × ℕ)) => KNode.sub (i0 + (j + 1)) y.2.1 y.2.2) =
      fun j y => KNode.sub (i0 + 1 + j) y.2.1 y.2.2 := by
    funext j y
    rw [Nat.add_assoc, Nat.add_comm 1 j]
  unfold sliceRun
  simp only [List.mapIdx_cons, List.foldl_cons, Nat.add_zero]
  rw [e]

/-- **The slices of the intervals** extend the program and read the intervals of the words at the addresses of the
images, in order. -/
theorem sliceRun_spec : ∀ (es : List (ℕ × (ℕ × ℕ))) (i0 : ℕ) (Q : DecoProgram) (imgs : List ℕ),
    i0 + es.length ≤ imgs.length → (∀ j (hj : j < es.length), imgs.getD (i0 + j) 0 = (es[j]'hj).1) →
    (∀ x ∈ es, x.1 < Q.length) →
    Ext Q (sliceRun i0 es (Q, imgs)).1 ∧ ∃ S, (sliceRun i0 es (Q, imgs)).2 = imgs ++ S ∧
      List.Forall₂ (fun x b => b < (sliceRun i0 es (Q, imgs)).1.length ∧
        (sliceRun i0 es (Q, imgs)).1.word b = ((Q.word x.1).drop x.2.1).take x.2.2) es S
  | [], i0, Q, imgs, _, _, _ => ⟨Ext.refl Q, [], by simp [sliceRun], List.Forall₂.nil⟩
  | x :: es, i0, Q, imgs, hlen, hget, hlt => by
      rw [sliceRun_cons]
      have h0 : imgs.getD i0 0 = x.1 := by
        have h := hget 0 (by simp)
        rw [Nat.add_zero] at h
        exact h
      have hx := hlt x List.mem_cons_self
      obtain ⟨e1, w1⟩ := slice_spec Q x.1 x.2.1 x.2.2
      have l1 := slice_lt Q hx x.2.1 x.2.2
      have hstep : transStep (0, 0, 0, 0) (Q, imgs) (.sub i0 x.2.1 x.2.2) =
          ((slice Q x.1 x.2.1 x.2.2).1, imgs ++ [(slice Q x.1 x.2.1 x.2.2).2]) := by
        simp only [transStep, h0]
      rw [hstep]
      have hlen' : i0 + 1 + es.length ≤ (imgs ++ [(slice Q x.1 x.2.1 x.2.2).2]).length := by
        simp only [List.length_append, List.length_cons] at hlen ⊢
        omega
      have hget' : ∀ j (hj : j < es.length),
          (imgs ++ [(slice Q x.1 x.2.1 x.2.2).2]).getD (i0 + 1 + j) 0 = (es[j]'hj).1 := by
        intro j hj
        have hj' : i0 + 1 + j < imgs.length := by simp only [List.length_cons] at hlen; omega
        rw [List.getD_append _ _ _ _ hj']
        have := hget (j + 1) (by simp; omega)
        rw [show i0 + (j + 1) = i0 + 1 + j by omega] at this
        simpa using this
      have hlt' : ∀ y ∈ es, y.1 < (slice Q x.1 x.2.1 x.2.2).1.length := fun y hy =>
        lt_of_lt_of_le (hlt y (List.mem_cons_of_mem _ hy)) e1.length
      obtain ⟨e2, S, hS, hF⟩ := sliceRun_spec es (i0 + 1) _ _ hlen' hget' hlt'
      refine ⟨e1.trans e2, (slice Q x.1 x.2.1 x.2.2).2 :: S,
        by rw [hS, List.append_assoc, List.singleton_append],
        List.Forall₂.cons ⟨lt_of_lt_of_le l1 e2.length, by rw [e2.word l1, w1]⟩ ?_⟩
      exact forall₂_imp_mem hF fun y hy b hyb => ⟨hyb.1, by
        rw [hyb.2, e1.word (hlt y (List.mem_cons_of_mem _ hy))]⟩

/-- **The slices of intervals of words of a program**, written after it: the `j`-th over the `j`-th address. -/
def sliceFold (Q : DecoProgram) (es : List (ℕ × (ℕ × ℕ))) : DecoProgram × List ℕ :=
  sliceRun 0 es (Q, es.map Prod.fst)

/-- The slice fold extends the program and gives, for every slice, an in-range address spelling the
slice. -/
theorem sliceFold_spec (Q : DecoProgram) (es : List (ℕ × (ℕ × ℕ))) (hes : ∀ x ∈ es, x.1 < Q.length) :
    Ext Q (sliceFold Q es).1 ∧
      List.Forall₂ (fun x b => b < (sliceFold Q es).1.length ∧
        (sliceFold Q es).1.word b = ((Q.word x.1).drop x.2.1).take x.2.2) es ((sliceFold Q es).2.drop es.length) := by
  obtain ⟨e, S, hS, hF⟩ := sliceRun_spec es 0 Q (es.map Prod.fst) (by simp)
    (fun j hj => by simp [List.getElem?_eq_getElem hj]) hes
  refine ⟨e, ?_⟩
  have hd : (sliceFold Q es).2.drop es.length = S := by
    unfold sliceFold
    rw [hS]
    exact List.drop_left' (by simp)
  rw [hd]
  exact hF

/-! ## The program and the table -/

/-- **The pieces of the written recipe words**: the address of the written word and the interval of the piece. -/
def pieceEntries (p : MacroState) (C : CState) : List (ℕ × (ℕ × ℕ)) :=
  C.2.flatMap fun e => (wordPieces p.1.1 e.1).map fun kn => (e.2, kn)

/-- **The compressed program with the pieces** (Lemma 14.34): the compressed program, then one slice node per piece of
every written recipe word. -/
def compactDecoW (p : MacroState) (C : CState) (cuts : List (ℕ × ℕ)) : DecoProgram :=
  (sliceFold (compactDeco p C cuts) (pieceEntries p C)).1

/-- The addresses of the slice nodes of the pieces. -/
def pieceSlices (p : MacroState) (C : CState) (cuts : List (ℕ × ℕ)) : List ℕ :=
  (sliceFold (compactDeco p C cuts) (pieceEntries p C)).2.drop (pieceEntries p C).length

/-- The copies of the pieces of the written recipe words in the decorated replay. -/
def pieceKeys (dd : MacroState → RecipeDatum) (p : MacroState) (C : CState) : List ℕ :=
  C.2.flatMap fun e => pieceAddrs dd p e.1

/-- **The table of the address map with the pieces**: the pairs of `phiTable`, then every copy of a piece paired with
its slice node. -/
def phiTableW (dd : MacroState → RecipeDatum) (p : MacroState) (C : CState) (cuts : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  phiTable dd p C cuts ++ (pieceKeys dd p C).zip (pieceSlices p C cuts)

/-- The compressed decorated program extends the program. -/
theorem ext_compactDeco (p : MacroState) (C : CState) (cuts : List (ℕ × ℕ)) : Ext C.1 (compactDeco p C cuts) :=
  (ext_compactProg1 C cuts).trans ((ext_append_empty _).trans
    (ext_compressDeco p (fun _ => compactProg1 C cuts) wrapperAddr))

/-- **The extended program agrees with the compressed program below its length, and its slice nodes read intervals of
earlier words** (Lemma 14.34). -/
theorem compactDecoW_prefix (p : MacroState) (C : CState) (cuts : List (ℕ × ℕ)) (hC : ∀ e ∈ C.2, e.2 < C.1.length) :
    Ext (compactDeco p C cuts) (compactDecoW p C cuts) ∧
      List.Forall₂ (fun x b => b < (compactDecoW p C cuts).length ∧ (compactDecoW p C cuts).word b =
        (((compactDeco p C cuts).word x.1).drop x.2.1).take x.2.2) (pieceEntries p C) (pieceSlices p C cuts) := by
  have hext := ext_compactDeco p C cuts
  refine sliceFold_spec _ _ fun x hx => ?_
  obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp hx
  obtain ⟨kn, -, rfl⟩ := List.mem_map.mp hxe
  exact lt_of_lt_of_le (hC e he) hext.length

/-- The keys of the table of the address map: the copies of the recipe words, the pieces of the cuts, the empty word
and the pieces at the representative starts. -/
theorem mem_phiTable_keys {dd : MacroState → RecipeDatum} {p : MacroState} {C : CState} {cuts : List (ℕ × ℕ)} {a : ℕ}
    (ha : a ∈ (recipeAddrs p).map (derivedRa dd p) ∨
      a ∈ (triplePairs (derivedCutTriples dd p) (compactCutTriples C cuts)).map Prod.fst ∨
      a = (derivedProg dd p).length ∨
      a ∈ (triplePairs (derivedStartTriples dd p) (compactStartTriples p C cuts)).map Prod.fst) :
    a ∈ (phiTable dd p C cuts).map Prod.fst := by
  unfold phiTable
  rw [List.map_append, List.map_append, List.map_append, List.map_map]
  rcases ha with ha | ha | rfl | ha
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ha))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ha))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  · exact List.mem_append_right _ ha

/-- The address map of the copied words is zero off the copied addresses. -/
theorem copyChains_snd_of_not_mem (ws : WordProgram) (ps : DecoProgram) (labs : ℕ → List StrandStart) {t : ℕ}
    {addrs : List ℕ} (ht : t ∉ addrs) : (copyChains ws ps labs addrs).2 t = 0 := by
  unfold copyChains
  suffices h : ∀ (l : List ℕ) (r : DecoProgram × (ℕ → ℕ)), t ∉ l →
      (l.foldl (fun r w => let q := copyTree ws r.1 w (labs w); (q.1, Function.update r.2 w q.2)) r).2 t = r.2 t from
    h addrs _ ht
  intro l
  induction l with
  | nil => intro r _; rfl
  | cons w l ih =>
      intro r hl
      rw [List.foldl_cons, ih _ (fun h => hl (List.mem_cons_of_mem _ h))]
      show Function.update r.2 w (copyTree ws r.1 w (labs w)).2 t = r.2 t
      exact Function.update_of_ne (fun h => hl (by rw [h]; exact List.mem_cons_self)) _ _

/-- **The address of a word off the recipe addresses is the empty word at zero.** -/
theorem derivedRa_of_not_mem (dd : MacroState → RecipeDatum) (p : MacroState) {t : ℕ} (ht : t ∉ recipeAddrs p) :
    derivedRa dd p t = 0 :=
  copyChains_snd_of_not_mem _ _ _ ht

/-! ## The pairs of the table -/

section Pairs

variable {dd : MacroState → RecipeDatum} {p : MacroState}

/-- **The pairs of `phiTable` join addresses of the two programs.** -/
theorem phiTable_bounds {C : CState} (cuts : List (ℕ × ℕ)) (hcutsEq : cuts = (dd p).cuts)
    (h : ChainsOK p (derivedWord dd p) (recipeAddrs p) C) (hcuts : ∀ s ∈ cuts, s.1 ∈ recipeAddrs p) :
    ∀ e ∈ phiTable dd p C cuts, e.1 < (compressDeco (derivedProg dd) wrapperAddr p).length ∧
      e.2 < (compactDeco p C cuts).length := by
  subst hcutsEq
  obtain ⟨eC, hkeys, hroots⟩ := h
  have inv := chainsInv_derived p (dd p)
  have hR0 := zero_lt_ribbonProgram p
  have hRw := word_ribbonProgram_zero p
  have eDP := ext_derivedProg dd p
  have eP1 := ext_compactProg1 C (dd p).cuts
  have ePc : Ext (compactProg1 C (dd p).cuts ++ [DecoNode.empty]) (compactDeco p C (dd p).cuts) :=
    ext_compressDeco p (fun _ => compactProg1 C (dd p).cuts) wrapperAddr
  have eDd' : Ext (derivedProg dd p ++ [DecoNode.empty]) (compressDeco (derivedProg dd) wrapperAddr p) :=
    ext_compressDeco p (derivedProg dd) wrapperAddr
  have hra : ∀ w, derivedRa dd p w < (derivedChains p (dd p)).1.length := fun w => inv.lt w
  have lDP := eDP.length
  have lP1 := eP1.length
  have lPc := ePc.length
  have lDd := eDd'.length
  have lDC := inv.ext.length
  have lC := eC.length
  simp only [List.length_append, List.length_singleton] at lPc lDd
  have hnd : (C.2.map Prod.fst).Nodup := by rw [hkeys]; exact List.nodup_dedup _
  have hroot : ∀ w ∈ recipeAddrs p,
      tableAddr' C.2 w < C.1.length ∧ C.1.word (tableAddr' C.2 w) = derivedWord dd p w := by
    intro w hw
    rw [← hkeys] at hw
    obtain ⟨⟨u, a⟩, hm, rfl⟩ := List.mem_map.mp hw
    have hlook : tableAddr' C.2 u = a := by
      unfold tableAddr' CompileProg.tableAddr
      rw [lookup_of_mem_keys_nodup hm hnd]
      rfl
    rw [hlook]
    exact hroots (u, a) hm
  have hzDC : (derivedChains p (dd p)).1.word 0 = [] := by rw [inv.ext.word hR0, hRw]
  have hzC : C.1.word 0 = [] := by rw [eC.word hR0, hRw]
  obtain ⟨-, fD⟩ := cutStarts_spec 0 (derivedRa dd p) (dd p).cuts (derivedChains p (dd p)).1 (by omega) hzDC
    fun s _ => inv.lt s.1
  obtain ⟨-, fC⟩ := cutStarts_spec 0 (tableAddr' C.2) (dd p).cuts C.1 (by omega) hzC
    fun s hs => (hroot s.1 (hcuts s hs)).1
  have hstD : ∀ s ∈ labelStarts p, wrapperAddr p s.1 < (derivedProg dd p).length := fun s _ => by
    have := wrapperAddr_lt p s.1; omega
  have hstC : ∀ s ∈ labelStarts p, wrapperAddr p s.1 < (compactProg1 C (dd p).cuts).length := fun s _ => by
    have := wrapperAddr_lt p s.1; omega
  obtain ⟨-, sD⟩ := compressDeco_spec (derivedProg dd) wrapperAddr p hstD
  obtain ⟨-, sC⟩ := compressDeco_spec (fun _ => compactProg1 C (dd p).cuts) wrapperAddr p hstC
  intro e he
  simp only [phiTable, List.mem_append, List.mem_map, List.mem_singleton] at he
  rcases he with ((⟨w, hw, rfl⟩ | he) | rfl) | he
  · have := (hroot w hw).1
    have := hra w
    simp only
    constructor <;> omega
  · obtain ⟨l1, l2, -⟩ :=
      triplePairs_words fD fC (fun s hs => by rw [(hroot s.1 (hcuts s hs)).2]; rfl) e he
    have l1 : e.1 < (derivedProg dd p).length := l1
    have l2 : e.2 < (compactProg1 C (dd p).cuts).length := l2
    constructor <;> omega
  · simp only
    constructor <;> omega
  · have hw : ∀ s ∈ labelStarts p, (compactProg1 C (dd p).cuts ++ [DecoNode.empty]).word (wrapperAddr p s.1) =
        (derivedProg dd p ++ [DecoNode.empty]).word (wrapperAddr p s.1) := by
      intro s _
      have lr := wrapperAddr_lt p s.1
      rw [(ext_append_empty _).word (by omega), (ext_append_empty _).word (by omega), eP1.word (by omega),
        eDP.word (by omega), eC.word lr, inv.ext.word lr]
    obtain ⟨l1, l2, -⟩ := triplePairs_words sD sC hw e he
    exact ⟨l1, l2⟩

/-- **The pieces of the written recipe words carry the words of their copies.** -/
theorem pieces_words {C : CState} (cuts : List (ℕ × ℕ)) (h : ChainsOK p (derivedWord dd p) (recipeAddrs p) C) :
    List.Forall₂ (fun a b => a < (compressDeco (derivedProg dd) wrapperAddr p).length ∧
      b < (compactDecoW p C cuts).length ∧
      (compactDecoW p C cuts).word b = (compressDeco (derivedProg dd) wrapperAddr p).word a)
      (pieceKeys dd p C) (pieceSlices p C cuts) := by
  obtain ⟨eC, hkeys, hroots⟩ := h
  have hext := ext_compactDeco p C cuts
  have hchains := ext_chains_prog dd p
  obtain ⟨-, hF⟩ := compactDecoW_prefix p C cuts fun e he => (hroots e he).1
  refine forall₂_comp (S := fun (x : ℕ × (ℕ × ℕ)) (b : ℕ) => b < (compactDecoW p C cuts).length ∧
      (compactDecoW p C cuts).word b = (((compactDeco p C cuts).word x.1).drop x.2.1).take x.2.2)
    (R := fun (a : ℕ) (x : ℕ × (ℕ × ℕ)) => a < (compressDeco (derivedProg dd) wrapperAddr p).length ∧
      (compressDeco (derivedProg dd) wrapperAddr p).word a = (((compactDeco p C cuts).word x.1).drop x.2.1).take x.2.2)
    (fun a x b hR hS => ⟨hR.1, hS.1, by rw [hS.2, hR.2]⟩) ?_ hF
  unfold pieceKeys pieceEntries
  refine forall₂_flatMap fun e he => ?_
  have het : e.1 ∈ recipeAddrs p := by rw [← hkeys]; exact List.mem_map_of_mem he
  obtain ⟨hlt, hw⟩ := hroots e he
  have hroot : (compactDeco p C cuts).word e.2 =
      (compressDeco (derivedProg dd) wrapperAddr p).word (derivedRa dd p e.1) := by
    rw [hext.word hlt, hw]
    unfold derivedWord
    exact (hchains.word ((chainsInv_derived p (dd p)).lt e.1)).symm
  rw [List.forall₂_map_right_iff]
  exact forall₂_imp_mem (word_pieces dd p het) fun a ha kn h => ⟨pieceAddrs_lt dd p het a ha, by
    show (compressDeco (derivedProg dd) wrapperAddr p).word a = (((compactDeco p C cuts).word e.2).drop kn.1).take kn.2
    rw [hroot]
    exact h⟩

/-- **Every pair of the table with the pieces joins addresses of the two programs carrying one decorated word**
(Lemma 14.34). -/
theorem phiTableW_pairs {C : CState} (cuts : List (ℕ × ℕ)) (hcutsEq : cuts = (dd p).cuts)
    (h : ChainsOK p (derivedWord dd p) (recipeAddrs p) C) (hcuts : ∀ s ∈ cuts, s.1 ∈ recipeAddrs p) :
    ∀ e ∈ phiTableW dd p C cuts, e.1 < (compressDeco (derivedProg dd) wrapperAddr p).length ∧
      e.2 < (compactDecoW p C cuts).length ∧
      (compactDecoW p C cuts).word e.2 = (compressDeco (derivedProg dd) wrapperAddr p).word e.1 := by
  have hW := (compactDecoW_prefix p C cuts fun e he => (h.2.2 e he).1).1
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨l1, l2⟩ := phiTable_bounds cuts hcutsEq h hcuts e he
    exact ⟨l1, lt_of_lt_of_le l2 hW.length, by rw [hW.word l2]; exact phiTable_words cuts hcutsEq h hcuts e he⟩
  · exact forall₂_zip (pieces_words cuts h) e he

/-- **The address map with the pieces keeps the decorated word of every address of its table and of the ribbons**
(Lemma 14.34), at an address of the extended program. -/
theorem phiOfW_spec {C : CState} (cuts : List (ℕ × ℕ)) (hcutsEq : cuts = (dd p).cuts)
    (h : ChainsOK p (derivedWord dd p) (recipeAddrs p) C) (hcuts : ∀ s ∈ cuts, s.1 ∈ recipeAddrs p) {a : ℕ}
    (ha : a ∈ (phiTableW dd p C cuts).map Prod.fst ∨ a < (ribbonProgram p).length) :
    a < (compressDeco (derivedProg dd) wrapperAddr p).length ∧
      phiOf (phiTableW dd p C cuts) a < (compactDecoW p C cuts).length ∧
      (compactDecoW p C cuts).word (phiOf (phiTableW dd p C cuts) a) =
        (compressDeco (derivedProg dd) wrapperAddr p).word a := by
  have eW : Ext C.1 (compactDecoW p C cuts) :=
    (ext_compactDeco p C cuts).trans (compactDecoW_prefix p C cuts fun e he => (h.2.2 e he).1).1
  have eD := ext_chains_prog dd p
  have eR := (chainsInv_derived p (dd p)).ext
  unfold phiOf
  cases hl : (phiTableW dd p C cuts).lookup a with
  | some b => exact phiTableW_pairs cuts hcutsEq h hcuts (a, b) (lookup_mem hl)
  | none =>
    simp only [Option.getD_none]
    rcases ha with ha | ha
    · obtain ⟨⟨a', b⟩, hm, rfl⟩ := List.mem_map.mp ha
      exact absurd hl (lookup_ne_none hm)
    · have l1 := h.1.length
      have l2 := eR.length
      refine ⟨lt_of_lt_of_le ha (eR.trans eD).length, lt_of_lt_of_le ha (h.1.trans eW).length, ?_⟩
      rw [eW.word (by omega), h.1.word ha, eD.word (by omega), eR.word ha]

/-- **The address map with the pieces moves every address the expressions read with its decorated word**
(Lemma 14.34): the addresses of `TrackW.derivedWinAddrs` (the wrappers, the copies of the recipe words, their legs and
the pieces of their spines, the letter pieces of the starts and of the cuts), the pieces of the cuts and of the
starts, the empty word and the ribbons, at addresses of the two programs. -/
theorem phiOfW_ports {C : CState} (cuts : List (ℕ × ℕ)) (hcutsEq : cuts = (dd p).cuts)
    (h : ChainsOK p (derivedWord dd p) (recipeAddrs p) C) (hcuts : ∀ s ∈ cuts, s.1 ∈ recipeAddrs p) :
    ∀ a, (a ∈ TrackW.derivedWinAddrs dd p ∨
      a ∈ (derivedCutTriples dd p).flatMap (fun t => [t.1, t.2.1, t.2.2]) ∨
      a ∈ (derivedStartTriples dd p).flatMap (fun t => [t.1, t.2.1, t.2.2]) ∨
      a = (derivedProg dd p).length ∨ a < (ribbonProgram p).length) →
      a < (compressDeco (derivedProg dd) wrapperAddr p).length ∧
        phiOf (phiTableW dd p C cuts) a < (compactDecoW p C cuts).length ∧
        (compactDecoW p C cuts).word (phiOf (phiTableW dd p C cuts) a) =
          (compressDeco (derivedProg dd) wrapperAddr p).word a := by
  subst hcutsEq
  intro a ha
  refine phiOfW_spec (dd p).cuts rfl h hcuts ?_
  have hlenP : (pieceKeys dd p C).length ≤ (pieceSlices p C (dd p).cuts).length :=
    (pieces_words (dd p).cuts h).length_eq.le
  have hold : ∀ x ∈ (phiTable dd p C (dd p).cuts).map Prod.fst, x ∈ (phiTableW dd p C (dd p).cuts).map Prod.fst :=
    fun x hx => by
      unfold phiTableW
      rw [List.map_append]
      exact List.mem_append_left _ hx
  have hpiece : ∀ t ∈ recipeAddrs p, ∀ x ∈ pieceAddrs dd p t, x ∈ (phiTableW dd p C (dd p).cuts).map Prod.fst := by
    intro t ht x hx
    rw [← h.2.1] at ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    unfold phiTableW
    rw [List.map_append, List.map_fst_zip hlenP]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hx⟩)
  have hcut : ∀ x ∈ (derivedCutTriples dd p).flatMap (fun t => [t.1, t.2.1, t.2.2]),
      x ∈ (phiTableW dd p C (dd p).cuts).map Prod.fst := fun x hx => by
    refine hold x (mem_phiTable_keys (Or.inr (Or.inl (mem_triplePairs_keys (le_of_eq ?_) hx))))
    unfold derivedCutTriples compactCutTriples
    rw [length_cutStarts_snd, length_cutStarts_snd]
  have hstart : ∀ x ∈ (derivedStartTriples dd p).flatMap (fun t => [t.1, t.2.1, t.2.2]),
      x ∈ (phiTableW dd p C (dd p).cuts).map Prod.fst := fun x hx => by
    refine hold x (mem_phiTable_keys (Or.inr (Or.inr (Or.inr (mem_triplePairs_keys (le_of_eq ?_) hx)))))
    unfold derivedStartTriples compactStartTriples
    rw [length_cutStarts_snd, length_cutStarts_snd]
  rcases ha with ha | ha | ha | ha | ha
  · unfold TrackW.derivedWinAddrs at ha
    simp only [List.mem_append] at ha
    rcases ha with ((((ha | ha) | ha) | ha) | ha) | ha
    · obtain ⟨s, -, rfl⟩ := List.mem_map.mp ha
      exact Or.inr (wrapperAddr_lt p s)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      exact Or.inl (hold _ (mem_phiTable_keys (Or.inl (List.mem_map_of_mem ht))))
    · obtain ⟨t, ht, hat⟩ := mem_pieceAddrs_of_leg dd p ha
      exact Or.inl (hpiece t ht a hat)
    · obtain ⟨t, ht, hat⟩ := List.mem_flatMap.mp ha
      exact Or.inl (hpiece t ht a (mem_pieceAddrs_of_spine dd p ht hat))
    · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp ha
      have hst' : st ∈ (labelStarts p).zip (derivedStartTriples dd p) := hst
      exact Or.inl (hstart _ (List.mem_flatMap.mpr ⟨st.2, (List.of_mem_zip hst').2, by simp⟩))
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      exact Or.inl (hcut _ (List.mem_flatMap.mpr ⟨t, ht, by simp⟩))
  · exact Or.inl (hcut a ha)
  · exact Or.inl (hstart a ha)
  · exact Or.inl (hold a (mem_phiTable_keys (Or.inr (Or.inr (Or.inl ha)))))
  · exact Or.inr ha

/-- **The address map with the pieces moves the wrappers and the addresses of the recipe words with their decorated
words** (Lemma 14.34): a wrapper is a ribbon address, the address of a recipe word is a key of the
table, and the address
of any other word is zero. -/
theorem phiOfW_origin {C : CState} (cuts : List (ℕ × ℕ)) (hcutsEq : cuts = (dd p).cuts)
    (h : ChainsOK p (derivedWord dd p) (recipeAddrs p) C) (hcuts : ∀ s ∈ cuts, s.1 ∈ recipeAddrs p) {w : ℕ}
    (hw : (∃ e, w = wrapperAddr p e) ∨ ∃ t, w = derivedRa dd p t) :
    phiOf (phiTableW dd p C cuts) w < (compactDecoW p C cuts).length ∧
      (compactDecoW p C cuts).word (phiOf (phiTableW dd p C cuts) w) =
        (compressDeco (derivedProg dd) wrapperAddr p).word w := by
  refine (phiOfW_ports cuts hcutsEq h hcuts w ?_).2
  rcases hw with ⟨e, rfl⟩ | ⟨t, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (wrapperAddr_lt p e))))
  · by_cases ht : t ∈ recipeAddrs p
    · refine Or.inl ?_
      unfold TrackW.derivedWinAddrs
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map_of_mem ht)))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      rw [derivedRa_of_not_mem dd p ht]
      exact zero_lt_ribbonProgram p

end Pairs

/-! ## At the terminal datum and at the route -/

section Terminal

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **At the terminal datum a straight-line program of the keys writes the recipe words of the decorated replay**
(Lemma 14.34). -/
theorem chainsOK_terminal (rail : Letter → Bool) (NT : NodeTables R.signature) {p : MacroState}
    (hF : SegFacts listOne tsrc p)
    (hwords : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ w ∈ r.addresses,
      segDecoWord ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).prog p)
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
            ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w)) =
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).prog p).word
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w))
    {S : KeySLP} (hS : KeySLPOK p (termKey listOne tsrc p) S) :
    ChainsOK p (derivedWord (fun _ => terminalDatum listOne tsrc rail NT p) p) (recipeAddrs p) (slpChains p S) :=
  slpChains_spec (fun _ => terminalDatum listOne tsrc rail NT p) p hS
    (fun _ hv _ hr _ hw => derivedWord_terminal rail NT hF hwords hv hr hw)
    (fun _ hv _ hr _ hw => segs_terminal hF.nodup (rkTerminal listOne tsrc p) hv hr hw)

end Terminal

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **At the route a straight-line program of the keys writes the recipe words of the decorated replay** (Lemma 14.34),
at the respelled terminal state of a typed terminal state with its owner labels and label components. -/
theorem routeChainsOK {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {S : KeySLP}
    (hS : KeySLPOK (respellState p) (termKey (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p)) S) :
    ChainsOK (respellState p) (derivedWord (fun _ => routeRecipeDatum X p) (respellState p))
      (recipeAddrs (respellState p)) (slpChains (respellState p) S) :=
  chainsOK_terminal (routeRail X) (routeTableSide X).NT (route_seg_facts X hT hprobes typed hlabels)
    (fun v hv r hr w hw => wordsOK_atom r ((routeDeco_laws X hT hprobes typed hlabels hLC).owners v hv r hr).1 w hw)
    hS

/-- The cuts of the circles of the route lie on recipe words. -/
theorem routeCuts_recipeAddrs (p : MacroState) :
    ∀ s ∈ (routeRecipeDatum X p).cuts, s.1 ∈ recipeAddrs (respellState p) :=
  fun _ hs => circleCuts_recipeAddrs (routeRail X) hs

/-- **At the route the address map with the pieces moves every address the expressions read with its decorated word**
(Lemma 14.34): the compressed program with the pieces of a straight-line program of the keys, at the addresses of
`TrackW.derivedWinAddrs`, the pieces of the cuts and of the starts, the empty word and the ribbons. -/
theorem routePhiOfW_ports {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {S : KeySLP}
    (hS : KeySLPOK (respellState p) (termKey (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p)) S) :
    ∀ a, (a ∈ TrackW.derivedWinAddrs (fun _ => routeRecipeDatum X p) (respellState p) ∨
      a ∈ (derivedCutTriples (fun _ => routeRecipeDatum X p) (respellState p)).flatMap
        (fun t => [t.1, t.2.1, t.2.2]) ∨
      a ∈ (derivedStartTriples (fun _ => routeRecipeDatum X p) (respellState p)).flatMap
        (fun t => [t.1, t.2.1, t.2.2]) ∨
      a = (derivedProg (fun _ => routeRecipeDatum X p) (respellState p)).length ∨
      a < (ribbonProgram (respellState p)).length) →
      a < (compressDeco (derivedProg fun _ => routeRecipeDatum X p) wrapperAddr (respellState p)).length ∧
        phiOf (phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S)
            (routeRecipeDatum X p).cuts) a <
          (compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts).length ∧
        (compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts).word
            (phiOf (phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S)
              (routeRecipeDatum X p).cuts) a) =
          (compressDeco (derivedProg fun _ => routeRecipeDatum X p) wrapperAddr (respellState p)).word a :=
  phiOfW_ports (dd := fun _ => routeRecipeDatum X p) (p := respellState p) (C := slpChains (respellState p) S)
    (routeRecipeDatum X p).cuts rfl (routeChainsOK X hT hprobes typed hlabels hLC hS) (routeCuts_recipeAddrs X p)

/-- **At the route the address map with the pieces moves the pieces of a table of origins with their decorated words**
(Lemma 14.34): every piece whose address is a wrapper or the address of a recipe word. -/
theorem routePhiOfW_origins {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {S : KeySLP}
    (hS : KeySLPOK (respellState p) (termKey (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p)) S)
    {α : Type} (origs : List (ℕ × List (α ⊕ (ℕ × Bool × ℕ × ℕ × Option ℕ))))
    (horig : ∀ off w b s e y, (.inr (w, b, s, e, y) : α ⊕ (ℕ × Bool × ℕ × ℕ × Option ℕ)) ∈ (origs.lookup off).getD [] →
      (∃ e', w = (routeDeco X p).addrOf (respellState p) e') ∨ ∃ t, w = (routeDeco X p).raOf (respellState p) t) :
    ∀ off w b s e y, (.inr (w, b, s, e, y) : α ⊕ (ℕ × Bool × ℕ × ℕ × Option ℕ)) ∈ (origs.lookup off).getD [] →
      phiOf (phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S)
          (routeRecipeDatum X p).cuts) w <
        (compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts).length ∧
      (compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts).word
          (phiOf (phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S)
            (routeRecipeDatum X p).cuts) w) = ((routeDeco X p).prog (respellState p)).word w :=
  fun off w b s e y hmem =>
    phiOfW_origin (dd := fun _ => routeRecipeDatum X p) (p := respellState p) (C := slpChains (respellState p) S)
      (routeRecipeDatum X p).cuts rfl (routeChainsOK X hT hprobes typed hlabels hLC hS) (routeCuts_recipeAddrs X p)
      (horig off w b s e y hmem)

end Route

end KeyRuns

end SymPlGH.Record.Direct

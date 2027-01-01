module

public import SymPlGH.Paper.Section14RecordPlusPorts
public import SymPlGH.Paper.Section14RecordPlusRunsFlowBalance

/-!
# The sources of the tables of `D⁺` (Section 14.10, 'the expansion'; proof of Lemma 14.23)

The expansion writes a table only as a crossing of a colour letter with a port (`crossProgram`) or as a transport of a
current past a port (`transB` and the transports of the bank currents). In both the source is read forwards and is
the concatenation of the port with one letter after it: `catAddr q b s c true` (the colour letter `(s, c)`) or
`transAddr q b a true` (the letter `a` of the datum), for a port `(q, b)` below the duals (`SrcOK`). So every table of
the expansion of a well-typed covered record has such a source (`TabSrc`, `Record.plusWithG_tabSrc`,
`Record.plusWith_tabSrc`), and its source node in the program of the expansion is the concatenation of the node of the
port with the leaf of the letter (`SrcOK.node`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

namespace PlusCatalogue

variable (Cat ws) in
/-- **The source of a table of the expansion**: read forwards, the concatenation of a port `(q, b)` below the duals
with a letter `a` of the datum after it, a transport (`transAddr`) or a crossing of a colour letter (`catAddr`). -/
def SrcOK (s : ℕ × Bool) : Prop :=
  s.2 = false ∧ ∃ q b a, q < Cat.n1 ws ∧ a ∈ Cat.letters ∧
    (s.1 = Cat.transAddr ws q b a true ∨ ∃ sc cc, a = Cat.colourLetter sc cc ∧ s.1 = Cat.catAddr ws q b sc cc true)

variable (Cat ws) in
/-- **Every table of an expression has a source of the expansion.** -/
def TabSrc : CExpr P.R.signature → Prop
  | .comp f g => TabSrc f ∧ TabSrc g
  | .tensor f g => TabSrc f ∧ TabSrc g
  | .table _ s _ => Cat.SrcOK ws s
  | _ => True

/-- **The tables of an expression are among its leaves.** -/
theorem TabSrc.mem : ∀ {c : CExpr P.R.signature} (o : ℕ), Cat.TabSrc ws c →
    ∀ {o' l : ℕ} {s t : ℕ × Bool}, (o', CExpr.table l s t) ∈ leavesFrom c o → Cat.SrcOK ws s
  | .comp f g, o, h, _, _, _, _, hm => by
      simp only [leavesFrom, List.mem_append] at hm
      rcases hm with hm | hm
      · exact TabSrc.mem o h.1 hm
      · exact TabSrc.mem _ h.2 hm
  | .tensor f g, o, h, _, _, _, _, hm => by
      simp only [leavesFrom, List.mem_append] at hm
      rcases hm with hm | hm
      · exact TabSrc.mem o h.1 hm
      · exact TabSrc.mem _ h.2 hm
  | .table _ _ _, o, h, _, _, _, _, hm => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.table.injEq] at hm
      obtain ⟨-, -, rfl, -⟩ := hm
      exact h
  | .occ _, _, _, _, _, _, _, hm | .read _, _, _, _, _, _, _, hm | .identity _, _, _, _, _, _, _, hm
  | .cup _, _, _, _, _, _, _, hm | .cap _, _, _, _, _, _, _, hm | .select _, _, _, _, _, _, _, hm => by
      simp [leavesFrom] at hm

/-- **The source node of a table of the expansion** is the concatenation of the node of its port with the leaf of its
letter. -/
theorem SrcOK.node {s : ℕ × Bool} (h : Cat.SrcOK ws s) : s.2 = false ∧ ∃ q b a, q < Cat.n1 ws ∧ a ∈ Cat.letters ∧
    (Cat.plusProgram ws).getD s.1 .empty = .cat (Cat.portNode ws q b) (Cat.leafAddr ws a) := by
  obtain ⟨h2, q, b, a, hq, ha, h⟩ := h
  refine ⟨h2, q, b, a, hq, ha, ?_⟩
  rcases h with h | ⟨sc, cc, rfl, h⟩
  · rw [h]; exact node_transAddr ws q hq b a ha
  · rw [h]; exact node_catAddr ws q hq b sc cc

theorem ts_idPorts : ∀ ps : List (ℕ × Bool), Cat.TabSrc ws (Cat.idPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | _ :: q :: qs => ⟨trivial, ts_idPorts (q :: qs)⟩

theorem ts_cupPorts : ∀ ps : List (ℕ × Bool), Cat.TabSrc ws (Cat.cupPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | _ :: q :: qs => ⟨trivial, trivial, ts_cupPorts (q :: qs), trivial⟩

theorem ts_capPorts : ∀ ps : List (ℕ × Bool), Cat.TabSrc ws (Cat.capPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | _ :: q :: qs => ⟨⟨ts_idPorts _, trivial, ts_idPorts _⟩, ts_capPorts (q :: qs)⟩

theorem ts_crossP (s c : Bool) {p : ℕ × Bool} (h : Cat.Low ws p) : Cat.TabSrc ws (Cat.crossProgram ws s c p) :=
  ⟨rfl, p.1, p.2, Cat.colourLetter s c, h, Cat.colourLetter_mem s c, Or.inr ⟨s, c, rfl, rfl⟩⟩

theorem ts_crossPinv (s c : Bool) {p : ℕ × Bool} (h : Cat.Low ws p) : Cat.TabSrc ws (Cat.crossPinv ws s c p) :=
  ⟨⟨trivial, trivial, trivial⟩, ⟨trivial, ts_crossP s c (p := (p.1, !p.2)) h, trivial⟩, trivial, trivial, trivial⟩

theorem ts_crossLeftRev (s c : Bool) :
    ∀ qs : List (ℕ × Bool), (∀ q ∈ qs, Cat.Low ws q) → Cat.TabSrc ws (Cat.crossLeftRev ws s c qs)
  | [], _ => trivial
  | q :: rest, h =>
      have hr : ∀ q' ∈ rest, Cat.Low ws q' := fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
      ⟨⟨ts_idPorts _, ts_crossP s c (h q (List.mem_cons_self ..))⟩, ts_crossLeftRev s c rest hr, trivial⟩

theorem ts_crossLeft (s c : Bool) (ps : List (ℕ × Bool)) (h : ∀ q ∈ ps, Cat.Low ws q) :
    Cat.TabSrc ws (Cat.crossLeft ws s c ps) :=
  ts_crossLeftRev s c _ (fun q hq => h q (List.mem_reverse.mp hq))

theorem ts_crossRight (s c : Bool) :
    ∀ ps : List (ℕ × Bool), (∀ q ∈ ps, Cat.Low ws q) → Cat.TabSrc ws (Cat.crossRight ws s c ps)
  | [], _ => trivial
  | p :: ps, h =>
      have hr : ∀ q' ∈ ps, Cat.Low ws q' := fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
      ⟨⟨ts_crossPinv s c (h p (List.mem_cons_self ..)), ts_idPorts _⟩, trivial, ts_crossRight s c ps hr⟩

theorem ts_readsAt (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, Cat.TabSrc ws (lg o a)) :
    ∀ (offset : ℕ) (w : Word), Cat.TabSrc ws (Cat.readsAt ws lg offset w)
  | _, [] => trivial
  | offset, a :: rest => ⟨hlg offset a, ts_readsAt lg hlg (offset + 1) rest⟩

theorem ts_stdLegS (sel starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) :
    Cat.TabSrc ws (Cat.stdLegS ws sel starts i j o a) := by
  unfold stdLegS stdLeg
  split
  · trivial
  · split <;> trivial

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (hleg : ∀ i j o a, Cat.TabSrc ws (leg i j o a))
include hleg

theorem ts_occAt (i j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    ∀ c, Cat.occAt ws leg i j k u v = some c → Cat.TabSrc ws c := by
  intro c h
  cases k with
  | none => cases h
  | some k =>
      cases h
      exact ⟨ts_readsAt _ (hleg i j) _ _, trivial, ts_readsAt _ (hleg i j) _ _⟩

theorem ts_occSelAt (i j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    ∀ c, Cat.occSelAt ws leg i j k u v = some c → Cat.TabSrc ws c :=
  ts_occAt leg hleg i j k u v

theorem ts_readoutMap (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ), Cat.ReadoutCovered ws s k d p → ∀ c, Cat.readoutMap ws leg i s k d p j = some c →
      Cat.TabSrc ws c
  | 0, _, j, _, c, h => ts_occSelAt leg hleg i j _ _ _ c h
  | d + 1, p, j, hc, c, h => by
      obtain ⟨x, z, hxz, hx, _, hz⟩ := hc
      simp only [readoutMap, hxz, Option.bind_some, Option.map_eq_some_iff] at h
      obtain ⟨inner, hin, rfl⟩ := h
      have lxd := low_flatAddr (Cat := Cat) x hx true
      exact ⟨⟨trivial, trivial⟩,
        ⟨ts_crossRight s false _ (by simp only [List.mem_singleton]; rintro q rfl; exact lxd), trivial⟩,
        trivial, ts_readoutMap i s k d z j hz inner hin, trivial⟩

mutual
theorem ts_treeMap (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ), Cat.TreeCovered ws s t →
      ∀ c : CExpr P.R.signature × ℕ, Cat.treeMap ws leg i s t j = some c → Cat.TabSrc ws c.1
  | .equality cs, j, hc, c, h => by
      simp only [treeMap] at h
      exact ts_forestMap i s cs j (by simpa [TreeCovered] using hc) c h
  | .crossing _ p inv ch, j, hc, c, h => by
      simp only [TreeCovered] at hc
      obtain ⟨hp, hch⟩ := hc
      simp only [treeMap, Option.map_eq_some_iff] at h
      obtain ⟨cj, hcj, rfl⟩ := h
      have hg := ts_treeMap i s ch j hch cj hcj
      have ly := low_flatAddr (Cat := Cat) p hp false
      have lyd := low_flatAddr (Cat := Cat) p hp true
      cases inv
      · exact ⟨⟨trivial, trivial⟩,
          ⟨ts_crossRight s false _ (by simp only [List.mem_singleton]; rintro q rfl; exact lyd), trivial⟩,
          trivial, hg, trivial⟩
      · exact ⟨⟨trivial, trivial⟩,
          ⟨ts_crossRight s false _ (by simp only [List.mem_singleton]; rintro q rfl; exact ly), trivial⟩,
          trivial, hg, trivial⟩
  | .readout _ k p d, j, hc, c, h => by
      simp only [treeMap, Option.map_eq_some_iff] at h
      obtain ⟨e, he, rfl⟩ := h
      simp only [TreeCovered] at hc
      exact ts_readoutMap leg hleg i s k d p j hc.2 e he
  | .corner _, j, hc, c, h => by simp [TreeCovered] at hc

theorem ts_forestMap (i : ℕ) (s : Bool) :
    ∀ (f : RForest) (j : ℕ), Cat.ForestCovered ws s f →
      ∀ c : CExpr P.R.signature × ℕ, Cat.forestMap ws leg i s f j = some c → Cat.TabSrc ws c.1
  | .nil, j, hc, c, h => by simp [ForestCovered] at hc
  | .cons t .nil, j, hc, c, h => by
      simp only [forestMap] at h
      exact ts_treeMap i s t j (by simpa [ForestCovered] using hc) c h
  | .cons t (.cons t' rest), j, hc, c, h => by
      simp only [ForestCovered] at hc
      obtain ⟨_, ht, hr⟩ := hc
      simp only [forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, hdup, tj, htj, rj, hrj, rfl⟩ := h
      exact ⟨ts_occAt leg hleg i j _ _ _ dup hdup, ts_forestMap i s (.cons t' rest) tj.2 hr rj hrj,
        ts_treeMap i s t (j + 1) ht tj htj⟩
end

omit hleg in
theorem ts_transB {a : ℕ × Bool} (ha : Cat.Low ws a) {M : ℕ} (hM : (M, false) ∈ Cat.letters) :
    Cat.TabSrc ws (Cat.transB ws a M) :=
  ⟨⟨rfl, a.1, a.2, (M, false), ha, hM, Or.inl rfl⟩, trivial, trivial⟩

omit hleg in
theorem ts_transF (hcl : Cat.BankClosed) :
    ∀ (D : List (ℕ × Bool)) (M : ℕ), (∀ q ∈ D, Cat.Low ws q) → Cat.bank M → Cat.TabSrc ws (Cat.transF ws D M)
  | [], _, _, _ => trivial
  | [a], M, hD, hM => ts_transB (hD a List.mem_cons_self) (hcl [] M hM).2
  | a :: b :: L, M, hD, hM =>
      ⟨⟨trivial, ts_transF hcl (b :: L) M (fun q hq => hD q (List.mem_cons_of_mem _ hq)) hM⟩,
        ⟨ts_transB (hD a List.mem_cons_self) (hcl [] _ (Cat.bank_trF (ws := ws) hcl (b :: L) M hM)).2,
          ts_idPorts _⟩⟩

omit hleg in
theorem ts_sideE (hcl : Cat.BankClosed) {D : List (ℕ × Bool)} (hD : ∀ q ∈ D, Cat.Low ws q) {ok : Bool}
    {wires : List Item} {tgtWires : List Item} {x : CExpr P.R.signature} (hx : Cat.TabSrc ws x) :
    Cat.TabSrc ws (Cat.sideE ws D ok wires tgtWires x) := by
  unfold sideE
  split_ifs with hok
  swap
  · exact hx
  unfold sideCore
  split
  · exact ts_idPorts _
  · split
    · split_ifs with hc
      · obtain ⟨-, hbM, -, -⟩ := hc
        exact ⟨⟨trivial, ts_idPorts _, trivial⟩, ⟨trivial, ts_transF hcl D _ hD hbM, trivial⟩, trivial,
          ts_idPorts _, trivial⟩
      · exact hx
    · split_ifs with hb'
      · exact ⟨⟨ts_cupPorts _, trivial, ts_idPorts _⟩,
          ⟨ts_idPorts _, ts_transF hcl (dualPorts D) _ (low_dualPorts hD) hb'.1, ts_idPorts _⟩,
          ts_idPorts _, trivial, ts_capPorts _⟩
      · exact hx
    · exact hx
  · exact hx

variable (K : RecordKit)

theorem ts_nodePlus (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))
    (henv : ∀ j c, env j = some c → Cat.TabSrc ws c)
    (hlegs : ∀ j la, legs j = some la → ∀ it ∈ la.1 ++ la.2, it.InProgram ws) (i : ℕ) :
    ∀ (e : ENode), Cat.NodeCovered ws K e → ∀ c, Cat.nodePlus ws leg K legs env i e = some c →
      Cat.TabSrc ws c := by
  intro e hcov c h
  have hl1 : ∀ {j la}, legs j = some la → ∀ it ∈ la.1, it.InProgram ws :=
    fun hj it hit => hlegs _ _ hj it (List.mem_append_left _ hit)
  have hl2 : ∀ {j la}, legs j = some la → ∀ it ∈ la.2, it.InProgram ws :=
    fun hj it hit => hlegs _ _ hj it (List.mem_append_right _ hit)
  cases e with
  | fixed t s g => exact ts_occSelAt leg hleg i 0 _ _ _ c h
  | fixedMap t s g => exact ts_occSelAt leg hleg i 0 _ _ _ c h
  | cup p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; trivial
  | ident p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; trivial
  | rotMap tR tL j k =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, lR, hlR, lL, hlL, lJ, hlJ, cJ, hcJ, cR, hcR, cL, hc_l, cLt, hcLt, cRt, hcRt, rfl⟩ := h
      obtain ⟨hJ1, -⟩ := low_ports_split (hl2 hlJ) hcJ
      exact ⟨⟨ts_idPorts _, ts_cupPorts _⟩,
        ⟨⟨⟨ts_idPorts _, ts_sideE hcov.1 (low_dualPorts hJ1) (henv _ _ hxL)⟩,
          ts_sideE hcov.1 (low_dualPorts hJ1) (henv _ _ hxR), ts_idPorts _⟩, ts_idPorts _⟩,
        ⟨ts_idPorts _, henv _ _ hxJ, ts_idPorts _⟩, ts_capPorts _, ts_idPorts _⟩
  | juxt a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact ⟨henv _ _ hx, henv _ _ hy⟩
  | mtensor a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact ⟨henv _ _ hx, henv _ _ hy⟩
  | apply m a =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact ⟨henv _ _ hx, henv _ _ hy⟩
  | mcomp a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact ⟨henv _ _ hx, henv _ _ hy⟩
  | scalar _ a =>
      simp only [nodePlus] at h
      exact henv _ _ h
  | placeCup p a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := h
      exact ⟨henv _ _ hx, ts_idPorts _, trivial, ts_idPorts _⟩
  | rotate a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := h
      exact ⟨ts_cupPorts _, ⟨ts_idPorts _, henv _ _ hx, ts_idPorts _⟩, ts_capPorts _, ts_idPorts _⟩
  | close a n p =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, hla, cc, hcc, dd, hdd, rfl⟩ := h
      exact ⟨henv _ _ hx, ts_idPorts _, trivial, ts_idPorts _⟩
  | bend a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := h
      exact ⟨⟨ts_cupPorts _, ts_idPorts _⟩, ts_idPorts _, henv _ _ hx⟩
  | transport p w inv =>
      have hp : p < ws.length := hcov.1
      simp only [nodePlus] at h
      have hfp := low_flatAddr (Cat := Cat) p hp false
      have hW : ∀ x, Cat.wl (K.wire w) = [x] → x ∈ Cat.letters := fun x hx =>
        Cat.wl_listed (K.wire w) _ (by rw [hx]; simp)
      split at h
      · rename_i M hmatch
        have hM := hW _ hmatch
        split_ifs at h with hbk hinv
        · cases h
          exact ⟨⟨trivial, trivial, trivial⟩,
            ⟨trivial, ⟨⟨rfl, _, true, (M, false), hfp, hM, Or.inl rfl⟩, trivial, trivial⟩, trivial⟩,
            trivial, trivial, trivial⟩
        · cases h
          exact ⟨⟨rfl, _, false, (M, false), hfp, hM, Or.inl rfl⟩, trivial, trivial⟩
      · rename_i N hmatch
        have hN := hW _ hmatch
        split_ifs at h with hc
        · cases h
          obtain ⟨nn, hnn⟩ : ∃ nn, Cat.wl nn = [(Cat.trW (WordNode.dualWord (Cat.flatW (ws.word p))) N, true)] := by
            rcases hcov.2 with ⟨M', nn, hm', -⟩ | ⟨N', nn, -, -, hN', -, -, -, -, hnn⟩
            · rw [hm'] at hmatch; simp at hmatch
            · rw [hN'] at hmatch
              simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hmatch
              subst hmatch
              exact ⟨nn, hnn⟩
          have hMt := Cat.wl_listed nn _ (by rw [hnn]; exact List.mem_singleton_self _)
          have hMf := Cat.letters_dual _ hMt
          simp only [Bool.not_true] at hMf
          exact ⟨⟨trivial, trivial, trivial⟩,
            ⟨trivial, ⟨⟨rfl, _, false, _, hfp, hMf, Or.inl rfl⟩, trivial, trivial⟩, trivial⟩,
            trivial, trivial, trivial⟩
      · cases h
  | detached t w =>
      obtain ⟨m, hm, _, _, _, htc⟩ := hcov
      simp only [nodePlus] at h
      split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨incl, hincl, one, hone, tm, htm, two, htwo, l, hl, rfl⟩ := h
        rename_i m' hm'
        have hmm : m' = m := by rw [hm] at hm'; exact (List.singleton_inj.mp hm').symm
        subst hmm
        have hY := low_ports (Cat := Cat) (dualItems l) (by
          intro it hit
          simp only [dualItems, List.mem_map, List.mem_reverse] at hit
          obtain ⟨it', h1, rfl⟩ := hit
          have := items_inProgram _ t htc l hl it' h1
          cases it' <;> simpa [Item.dual, Item.InProgram] using this)
        exact ⟨ts_occAt leg hleg i 0 _ _ _ incl hincl,
          ⟨trivial, ⟨ts_occAt leg hleg i 1 _ _ _ one hone, ts_treeMap leg hleg i _ t 2 htc tm htm⟩, trivial⟩,
          ⟨trivial, ts_crossLeft _ _ _ hY⟩, ts_occAt leg hleg i _ _ _ _ two htwo, ts_idPorts _⟩
      · cases h

theorem ts_plusFrom (legs : ℕ → Option (List Item × List Item))
    (hlegs : ∀ j la, legs j = some la → ∀ it ∈ la.1 ++ la.2, it.InProgram ws) :
    ∀ (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (es : List ENode),
      (∀ e ∈ es, Cat.NodeCovered ws K e) → (∀ c ∈ acc, ∀ x, c = some x → Cat.TabSrc ws x) →
        ∀ c ∈ Cat.plusFrom ws leg K legs i acc es, ∀ x, c = some x → Cat.TabSrc ws x
  | _, acc, [], _, hacc => hacc
  | i, acc, e :: rest, hes, hacc => by
      simp only [plusFrom]
      refine ts_plusFrom legs hlegs (i + 1) _ rest (fun e' he' => hes e' (List.mem_cons_of_mem _ he')) ?_
      intro c hc x hx
      rcases List.mem_append.mp hc with hc | hc
      · exact hacc c hc x hx
      · rw [List.mem_singleton] at hc
        subst hc
        refine ts_nodePlus leg hleg K legs _ ?_ hlegs i e (hes e (List.mem_cons_self ..)) x hx
        intro j c' hc'
        rcases Nat.lt_or_ge j acc.length with hj | hj
        · rw [List.getD_eq_getElem _ _ hj] at hc'
          exact hacc _ (List.getElem_mem hj) c' hc'
        · rw [List.getD_eq_default _ _ hj] at hc'; cases hc'

end PlusCatalogue

/-- **Every table of the expansion of a well-typed covered record has a source of the expansion**, for legs without
such tables. -/
theorem Record.plusWithG_tabSrc (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (hleg : ∀ i j o a, Cat.TabSrc r.program (leg i j o a))
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K) :
    Cat.TabSrc r.program (Record.plusWithG Cat leg K r).2 := by
  simp only [Record.plusWithG]
  cases hx : (PlusCatalogue.plusFrom Cat r.program leg K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none with
  | none => trivial
  | some x =>
      simp only [Option.getD_some]
      have hall := PlusCatalogue.ts_plusFrom leg hleg K (r.exprLegs K) (Record.exprLegs_inProgram K r hwt) 0 []
        r.exprs hcov (fun c hc => absurd hc List.not_mem_nil)
      rcases Nat.lt_or_ge r.rootNode (PlusCatalogue.plusFrom Cat r.program leg K (r.exprLegs K) 0 [] r.exprs).length
        with hj | hj
      · rw [List.getD_eq_getElem _ _ hj] at hx
        exact hall _ (List.getElem_mem hj) x hx
      · rw [List.getD_eq_default _ _ hj] at hx; cases hx

/-- **Every table of the expansion with readers at the starts of the runs has a source of the expansion.** -/
theorem Record.plusWith_tabSrc (Cat : PlusCatalogue P) (starts : ℕ → ℕ → ℕ → Bool) (K : RecordKit) (r : Record)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K) :
    Cat.TabSrc r.program (Record.plusWith Cat starts K r).2 :=
  Record.plusWithG_tabSrc Cat K r _ (fun i j o a => PlusCatalogue.ts_stdLegS _ starts i j o a) hwt hcov

end SymPlGH.Paper.Section14Record

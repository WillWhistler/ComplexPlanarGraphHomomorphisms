module

public import SymPlGH.Paper.Section14RecordPlusRunsChainTops

/-!
# The addresses of the ports of `D⁺` (Lemma 14.40, (R3))

Every port of the expansion with markers of a covered record stands at the address of a port of the expansion
(`Record.portsIn_plusTagged`): the flattened address of a node, the empty node or the leaf of a listed letter, or a
concatenation of these with a colour letter or a listed letter. Hence a flattened node of positive length that is no
address of a node has no direct root (`Record.directRoots_nonTop`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

namespace PlusCatalogue

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- The expression has its ports at the addresses of ports of the expansion. -/
abbrev PI (Cat : PlusCatalogue P) (ws : WordProgram) (c : CExpr P.R.signature) : Prop := PortsIn (Cat.PortAddr ws) c

/-- A port at a base address. -/
abbrev BPT (Cat : PlusCatalogue P) (ws : WordProgram) (p : ℕ × Bool) : Prop := Cat.BaseAddr ws p.1

theorem pi_identity {p : ℕ × Bool} (h : Cat.BPT ws p) : Cat.PI ws (.identity p) := Or.inl h
theorem pi_cup {p : ℕ × Bool} (h : Cat.BPT ws p) : Cat.PI ws (.cup p) := Or.inl h
theorem pi_cap {p : ℕ × Bool} (h : Cat.BPT ws p) : Cat.PI ws (.cap p) := Or.inl h

theorem bp_empty : Cat.BPT ws (Cat.emptyAddr ws, false) := Or.inr ⟨le_rfl, n0_lt_n1_tops⟩
theorem bp_flatAddr (i : ℕ) (b : Bool) : Cat.BPT ws (Cat.flatAddr ws i, b) := Or.inl ⟨i, rfl⟩
theorem bp_leaf {a : Letter} (ha : a ∈ Cat.letters) (b : Bool) : Cat.BPT ws (Cat.leafAddr ws a, b) := baseAddr_leaf ha
theorem bp_colourPort (s c : Bool) : Cat.BPT ws (Cat.colourPort ws s c) := baseAddr_leaf (Cat.colourLetter_mem s c)

theorem bp_ports (l : List Item) : ∀ p ∈ Cat.ports ws l, Cat.BPT ws p := by
  intro p hp
  simp only [ports, List.mem_flatMap] at hp
  obtain ⟨it, -, hp⟩ := hp
  cases it with
  | node i b =>
      simp only [itemPorts, List.mem_singleton] at hp
      subst hp; exact bp_flatAddr i b
  | wire a =>
      simp only [itemPorts, List.mem_map] at hp
      obtain ⟨l', hl', rfl⟩ := hp
      exact bp_leaf (Cat.wl_listed a l' hl') false

theorem bp_dualPorts {ps : List (ℕ × Bool)} (h : ∀ p ∈ ps, Cat.BPT ws p) : ∀ p ∈ dualPorts ps, Cat.BPT ws p := by
  intro p hp
  simp only [dualPorts, List.mem_map, List.mem_reverse] at hp
  obtain ⟨p', hp', rfl⟩ := hp
  exact h p' hp'

theorem pi_idPorts : ∀ ps : List (ℕ × Bool), (∀ p ∈ ps, Cat.BPT ws p) → Cat.PI ws (Cat.idPorts ws ps)
  | [], _ => pi_identity bp_empty
  | [p], h => pi_identity (h p (List.mem_singleton_self _))
  | p :: q :: qs, h => ⟨pi_identity (h p (List.mem_cons_self ..)),
      pi_idPorts (q :: qs) (fun p' hp' => h p' (List.mem_cons_of_mem _ hp'))⟩

theorem pi_cupPorts : ∀ ps : List (ℕ × Bool), (∀ p ∈ ps, Cat.BPT ws p) → Cat.PI ws (Cat.cupPorts ws ps)
  | [], _ => pi_identity bp_empty
  | [p], h => pi_cup (h p (List.mem_singleton_self _))
  | p :: q :: qs, h => ⟨pi_cup (h p (List.mem_cons_self ..)), pi_identity (h p (List.mem_cons_self ..)),
      pi_cupPorts (q :: qs) (fun p' hp' => h p' (List.mem_cons_of_mem _ hp')),
      pi_identity (p := (p.1, !p.2)) (h p (List.mem_cons_self ..))⟩

theorem pi_capPorts : ∀ ps : List (ℕ × Bool), (∀ p ∈ ps, Cat.BPT ws p) → Cat.PI ws (Cat.capPorts ws ps)
  | [], _ => pi_identity bp_empty
  | [p], h => pi_cap (h p (List.mem_singleton_self _))
  | p :: q :: qs, h =>
      have hq : ∀ p' ∈ q :: qs, Cat.BPT ws p' := fun p' hp' => h p' (List.mem_cons_of_mem _ hp')
      ⟨⟨pi_idPorts _ (bp_dualPorts hq), pi_cap (h p (List.mem_cons_self ..)), pi_idPorts _ hq⟩,
        pi_capPorts (q :: qs) hq⟩

theorem pi_crossP (s c : Bool) {p : ℕ × Bool} (h : Cat.BPT ws p) : Cat.PI ws (Cat.crossProgram ws s c p) :=
  ⟨Or.inr (Or.inl ⟨p.1, p.2, s, c, true, rfl, h⟩), Or.inr (Or.inl ⟨p.1, p.2, s, c, false, rfl, h⟩)⟩

theorem pi_crossPinv (s c : Bool) {p : ℕ × Bool} (h : Cat.BPT ws p) : Cat.PI ws (Cat.crossPinv ws s c p) :=
  ⟨⟨pi_cup h, pi_identity (bp_colourPort s c), pi_identity h⟩,
    ⟨pi_identity h, pi_crossP s c (p := (p.1, !p.2)) h, pi_identity h⟩,
    pi_identity h, pi_identity (bp_colourPort s c), pi_cap h⟩

theorem pi_crossLeftRev (s c : Bool) :
    ∀ qs : List (ℕ × Bool), (∀ q ∈ qs, Cat.BPT ws q) → Cat.PI ws (Cat.crossLeftRev ws s c qs)
  | [], _ => pi_identity (bp_colourPort s c)
  | q :: rest, h =>
      have hr : ∀ q' ∈ rest, Cat.BPT ws q' := fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
      ⟨⟨pi_idPorts _ (fun q' hq' => hr q' (List.mem_reverse.mp hq')), pi_crossP s c (h q (List.mem_cons_self ..))⟩,
        pi_crossLeftRev s c rest hr, pi_identity (h q (List.mem_cons_self ..))⟩

theorem pi_crossLeft (s c : Bool) (ps : List (ℕ × Bool)) (h : ∀ q ∈ ps, Cat.BPT ws q) :
    Cat.PI ws (Cat.crossLeft ws s c ps) :=
  pi_crossLeftRev s c _ (fun q hq => h q (List.mem_reverse.mp hq))

theorem pi_crossRight (s c : Bool) :
    ∀ ps : List (ℕ × Bool), (∀ q ∈ ps, Cat.BPT ws q) → Cat.PI ws (Cat.crossRight ws s c ps)
  | [], _ => pi_identity (bp_colourPort s c)
  | p :: ps, h =>
      have hr : ∀ q' ∈ ps, Cat.BPT ws q' := fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
      ⟨⟨pi_crossPinv s c (h p (List.mem_cons_self ..)), pi_idPorts _ hr⟩, pi_identity (h p (List.mem_cons_self ..)),
        pi_crossRight s c ps hr⟩

theorem pi_readsAt (i j : ℕ) : ∀ (offset : ℕ) (w : Word), (∀ a ∈ w, a ∈ Cat.letters) →
    Cat.PI ws (Cat.readsAt ws (Cat.legTag ws i j) offset w)
  | _, [], _ => pi_identity bp_empty
  | offset, a :: rest, h => ⟨⟨Or.inl (bp_leaf (h a (List.mem_cons_self ..)) true),
      Or.inl (bp_leaf (h a (List.mem_cons_self ..)) true)⟩,
      pi_readsAt i j (offset + 1) rest (fun b hb => h b (List.mem_cons_of_mem _ hb))⟩

theorem pi_occAt (i j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word) (hu : ∀ a ∈ u, a ∈ Cat.letters)
    (hv : ∀ a ∈ v, a ∈ Cat.letters) : ∀ c, Cat.occAt ws (Cat.legTag ws) i j k u v = some c → Cat.PI ws c := by
  intro c h
  cases k with
  | none => cases h
  | some k =>
      cases h
      exact ⟨pi_readsAt i j _ _ hu, trivial, pi_readsAt i j _ _ hv⟩

theorem colour_listed (s : Bool) (b : Bool) : ∀ a ∈ [Cat.colourLetter s b], a ∈ Cat.letters := by
  simp [Cat.colourLetter_mem]

theorem pi_readoutMap (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) (c : CExpr P.R.signature), Cat.readoutMap ws (Cat.legTag ws) i s k d p j = some c → Cat.PI ws c
  | 0, _, j, c, h => pi_occAt i j _ _ _ (colour_listed s false) (Cat.wl_listed _) c h
  | d + 1, p, j, c, h => by
      simp only [readoutMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xz, -, inner, hin, rfl⟩ := h
      exact ⟨⟨pi_identity (bp_colourPort s false), pi_cup (bp_flatAddr _ true)⟩,
        ⟨pi_crossRight s false _ (by simp only [List.mem_singleton]; rintro q rfl; exact bp_flatAddr _ true),
          pi_identity (bp_flatAddr _ false)⟩,
        pi_identity (bp_flatAddr _ true), pi_readoutMap i s k d xz.2 j inner hin, pi_identity (bp_flatAddr _ false)⟩

mutual
theorem pi_treeMap (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (c : CExpr P.R.signature × ℕ), Cat.treeMap ws (Cat.legTag ws) i s t j = some c →
      Cat.PI ws c.1
  | .equality cs, j, c, h => by
      simp only [treeMap] at h
      exact pi_forestMap i s cs j c h
  | .crossing _ p inv ch, j, c, h => by
      simp only [treeMap, Option.map_eq_some_iff] at h
      obtain ⟨cj, hcj, rfl⟩ := h
      have hg := pi_treeMap i s ch j cj hcj
      cases inv
      · exact ⟨⟨pi_identity (bp_colourPort s false), pi_cup (bp_flatAddr _ true)⟩,
          ⟨pi_crossRight s false _ (by simp only [List.mem_singleton]; rintro q rfl; exact bp_flatAddr _ true),
            pi_identity (bp_flatAddr _ false)⟩, pi_identity (bp_flatAddr _ true), hg, pi_identity (bp_flatAddr _ false)⟩
      · exact ⟨⟨pi_identity (bp_colourPort s false), pi_cup (bp_flatAddr _ false)⟩,
          ⟨pi_crossRight s false _ (by simp only [List.mem_singleton]; rintro q rfl; exact bp_flatAddr _ false),
            pi_identity (bp_flatAddr _ true)⟩, pi_identity (bp_flatAddr _ false), hg, pi_identity (bp_flatAddr _ true)⟩
  | .readout _ k p d, j, c, h => by
      simp only [treeMap, Option.map_eq_some_iff] at h
      obtain ⟨e, he, rfl⟩ := h
      exact pi_readoutMap i s k d p j e he
  | .corner _, j, c, h => by simp [treeMap] at h

theorem pi_forestMap (i : ℕ) (s : Bool) :
    ∀ (f : RForest) (j : ℕ) (c : CExpr P.R.signature × ℕ), Cat.forestMap ws (Cat.legTag ws) i s f j = some c →
      Cat.PI ws c.1
  | .nil, j, c, h => by simp [forestMap] at h
  | .cons t .nil, j, c, h => by
      simp only [forestMap] at h
      exact pi_treeMap i s t j c h
  | .cons t (.cons t' rest), j, c, h => by
      simp only [forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, hdup, tj, htj, rj, hrj, rfl⟩ := h
      exact ⟨pi_occAt i j _ _ _ (colour_listed s false) (by simp [Cat.colourLetter_mem]) dup hdup,
        pi_forestMap i s (.cons t' rest) tj.2 rj hrj, pi_treeMap i s t (j + 1) tj htj⟩
end

theorem pi_transB {a : ℕ × Bool} (ha : ∃ i, a.1 = Cat.flatAddr ws i) {M : ℕ} (hM : (M, false) ∈ Cat.letters)
    (hN : (Cat.trW (portWordAt (Cat.plusProgram ws) a) M, false) ∈ Cat.letters) : Cat.PI ws (Cat.transB ws a M) := by
  obtain ⟨i, hi⟩ := ha
  refine ⟨⟨Or.inr (Or.inr ⟨a.1, a.2, _, true, rfl, hM, i, hi⟩), Or.inr (Or.inr ⟨a.1, a.2, _, false, rfl, hN, i, hi⟩)⟩,
    trivial, pi_identity ?_⟩
  rcases a with ⟨q, b⟩
  simp only at hi
  subst hi
  exact bp_flatAddr i b

theorem pi_transF (hcl : Cat.BankClosed) :
    ∀ (D : List (ℕ × Bool)) (M : ℕ), (∀ q ∈ D, ∃ i, q.1 = Cat.flatAddr ws i) → Cat.bank M →
      Cat.PI ws (Cat.transF ws D M)
  | [], M, _, hM => pi_identity (bp_leaf (hcl [] M hM).2 false)
  | [a], M, hD, hM => pi_transB (hD a List.mem_cons_self) (hcl [] M hM).2 (hcl [] _ (hcl _ M hM).1).2
  | a :: b :: L, M, hD, hM => by
      have hL : ∀ q ∈ b :: L, ∃ i, q.1 = Cat.flatAddr ws i := fun q hq => hD q (List.mem_cons_of_mem _ hq)
      have hbR := Cat.bank_trF (ws := ws) hcl (b :: L) M hM
      have hbp : ∀ q ∈ b :: L, Cat.BPT ws q := fun q hq => by
        obtain ⟨i, hi⟩ := hL q hq
        rcases q with ⟨q, c⟩
        simp only at hi
        subst hi
        exact bp_flatAddr i c
      have ha : Cat.BPT ws a := by
        obtain ⟨i, hi⟩ := hD a List.mem_cons_self
        rcases a with ⟨q, c⟩
        simp only at hi
        subst hi
        exact bp_flatAddr i c
      exact ⟨⟨pi_identity ha, pi_transF hcl (b :: L) M hL hM⟩,
        pi_transB (hD a List.mem_cons_self) (hcl [] _ hbR).2 (hcl [] _ (hcl _ _ hbR).1).2, pi_idPorts _ hbp⟩

theorem pi_sideE (hcl : Cat.BankClosed) {D : List (ℕ × Bool)} (hD : ∀ q ∈ D, Cat.BPT ws q) {ok : Bool}
    (hok : ok = true → ∀ q ∈ D, ∃ i, q.1 = Cat.flatAddr ws i) {wires : List Item} {tgtWires : List Item}
    {x : CExpr P.R.signature} (hx : Cat.PI ws x) : Cat.PI ws (Cat.sideE ws D ok wires tgtWires x) := by
  unfold sideE
  split_ifs with h
  swap
  · exact hx
  have hf := hok h
  unfold sideCore
  split
  · exact pi_idPorts _ hD
  · rename_i a b
    have hW : ∀ y, Cat.wl a = [y] → y ∈ Cat.letters := fun y hy =>
      Cat.wl_listed a _ (by rw [hy]; exact List.mem_singleton_self _)
    split
    · rename_i N hN
      split_ifs with hc
      · obtain ⟨-, hbM, -, -⟩ := hc
        have hNt := hW _ hN
        have hMf := (hcl [] _ hbM).2
        have hMt : (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N, true) ∈ Cat.letters := by
          simpa using Cat.letters_dual _ hMf
        have hNf : (N, false) ∈ Cat.letters := by simpa using Cat.letters_dual _ hNt
        exact ⟨⟨pi_identity (bp_leaf hNt false), pi_idPorts _ hD, pi_cup (bp_leaf hMf false)⟩,
          ⟨pi_identity (bp_leaf hNt false), pi_transF hcl D _ hf hbM, pi_identity (bp_leaf hMt false)⟩,
          pi_cap (bp_leaf hNf false), pi_idPorts _ hD, pi_identity (bp_leaf hMt false)⟩
      · exact hx
    · rename_i M hM
      split_ifs with hb'
      · have hb := hb'.1
        have hMl := hW _ hM
        have hNl := (hcl [] _ (Cat.bank_trF (ws := ws) hcl (dualPorts D) M hb)).2
        have hfd : ∀ q ∈ dualPorts D, ∃ i, q.1 = Cat.flatAddr ws i := by
          intro q hq
          simp only [dualPorts, List.mem_map, List.mem_reverse] at hq
          obtain ⟨q', hq', rfl⟩ := hq
          exact hf q' hq'
        exact ⟨⟨pi_cupPorts _ hD, pi_identity (bp_leaf hMl false), pi_idPorts _ hD⟩,
          ⟨pi_idPorts _ hD, pi_transF hcl (dualPorts D) M hfd hb, pi_idPorts _ hD⟩,
          pi_idPorts _ hD, pi_identity (bp_leaf hNl false), pi_capPorts _ hD⟩
      · exact hx
    · exact hx
  · exact hx

theorem ports_nodes_flat {l : List Item} (h : l.all (itemIsNode ws) = true) :
    ∀ q ∈ dualPorts (Cat.ports ws l), ∃ i, q.1 = Cat.flatAddr ws i := by
  intro q hq
  simp only [dualPorts, List.mem_map, List.mem_reverse] at hq
  obtain ⟨q', hq', rfl⟩ := hq
  simp only [ports, List.mem_flatMap] at hq'
  obtain ⟨it, hit, hq'⟩ := hq'
  have := List.all_eq_true.mp h it hit
  cases it with
  | node i b =>
      simp only [itemPorts, List.mem_singleton] at hq'
      subst hq'
      exact ⟨i, rfl⟩
  | wire a => simp [itemIsNode] at this

theorem flatW_listed'' (w : Word) : ∀ a ∈ Cat.flatW w, a ∈ Cat.letters := by
  intro a ha
  simp only [PlusCatalogue.flatW, List.mem_flatMap] at ha
  obtain ⟨b, -, hb⟩ := ha
  exact Cat.wl_listed b a hb

variable (K : RecordKit)

theorem pi_nodePlus (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))
    (henv : ∀ j c, env j = some c → Cat.PI ws c) (i : ℕ) :
    ∀ (e : ENode), Cat.NodeCovered ws K e → ∀ c, Cat.nodePlus ws (Cat.legTag ws) K legs env i e = some c →
      Cat.PI ws c := by
  intro e hcov c h
  cases e with
  | fixed t s g => exact pi_occAt i 0 _ _ _ (flatW_listed'' _) (flatW_listed'' _) c h
  | fixedMap t s g => exact pi_occAt i 0 _ _ _ (flatW_listed'' _) (flatW_listed'' _) c h
  | cup p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; exact pi_cup (bp_flatAddr p false)
  | ident p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; exact pi_identity (bp_flatAddr p false)
  | rotMap tR tL j k =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, lR, -, lL, -, lJ, -, cJ, -, cR, -, cL, -, cLt, -, cRt, -, rfl⟩ := h
      exact ⟨⟨pi_idPorts _ (bp_ports _), pi_cupPorts _ (bp_dualPorts (bp_ports _))⟩,
        ⟨⟨⟨pi_idPorts _ (bp_ports _), pi_sideE hcov.1 (bp_dualPorts (bp_ports _)) ports_nodes_flat (henv _ _ hxL)⟩,
          pi_sideE hcov.1 (bp_dualPorts (bp_ports _)) ports_nodes_flat (henv _ _ hxR), pi_idPorts _ (bp_ports _)⟩,
          pi_idPorts _ (bp_ports _)⟩,
        ⟨pi_idPorts _ (bp_dualPorts (bp_ports _)), henv _ _ hxJ, pi_idPorts _ (bp_ports _)⟩, pi_capPorts _ (bp_ports _),
        pi_idPorts _ (fun q hq => (List.mem_append.mp hq).elim (bp_ports _ q) (bp_ports _ q))⟩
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
      obtain ⟨x, hx, la, -, cc, -, rfl⟩ := h
      exact ⟨henv _ _ hx, pi_idPorts _ (bp_ports _), pi_cup (bp_flatAddr p false), pi_idPorts _ (bp_ports _)⟩
  | rotate a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, -, cc, -, rfl⟩ := h
      exact ⟨pi_cupPorts _ (bp_dualPorts (bp_ports _)),
        ⟨pi_idPorts _ (bp_dualPorts (bp_ports _)), henv _ _ hx, pi_idPorts _ (bp_ports _)⟩,
        pi_capPorts _ (bp_ports _), pi_idPorts _ (fun q hq => (List.mem_append.mp hq).elim (bp_ports _ q) (bp_ports _ q))⟩
  | close a n p =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, -, cc, -, dd, -, rfl⟩ := h
      exact ⟨henv _ _ hx, pi_idPorts _ (bp_ports _), pi_cap (bp_flatAddr p true), pi_idPorts _ (bp_ports _)⟩
  | bend a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, -, cc, -, rfl⟩ := h
      exact ⟨⟨pi_cupPorts _ (bp_dualPorts (bp_ports _)), pi_idPorts _ (bp_ports _)⟩,
        pi_idPorts _ (bp_dualPorts (bp_ports _)), henv _ _ hx⟩
  | transport p w inv =>
      simp only [nodePlus] at h
      have hW : ∀ x, Cat.wl (K.wire w) = [x] → x ∈ Cat.letters := fun x hx =>
        Cat.wl_listed (K.wire w) _ (by rw [hx]; exact List.mem_singleton_self _)
      have tp : ∀ b (a : Letter), a ∈ Cat.letters → ∀ af,
          Cat.PortAddr ws (Cat.transAddr ws (Cat.flatAddr ws p) b a af) :=
        fun b a ha af => Or.inr (Or.inr ⟨_, b, a, af, rfl, ha, p, rfl⟩)
      split at h
      · rename_i M hmatch
        have hM := hW _ hmatch
        split_ifs at h with hbk hinv
        · cases h
          obtain ⟨nn, hnn⟩ : ∃ nn, Cat.wl nn = [(Cat.trW (WordNode.dualWord (Cat.flatW (ws.word p))) M, false)] := by
            rcases hcov.2 with ⟨M', nn, hm', -, -, hnn⟩ | ⟨N, nn, -, -, hN, -⟩
            · rw [hm'] at hmatch
              simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hmatch
              subst hmatch
              exact ⟨nn, by rw [hnn]; simp [hinv]⟩
            · rw [hN] at hmatch; simp at hmatch
          have hNl := Cat.wl_listed nn _ (by rw [hnn]; exact List.mem_singleton_self _)
          exact ⟨⟨pi_cup (bp_flatAddr p false), pi_identity (bp_leaf hM false), pi_identity (bp_flatAddr p false)⟩,
            ⟨pi_identity (bp_flatAddr p false), ⟨⟨tp _ _ hM _, tp _ _ hNl _⟩, trivial, pi_identity (bp_flatAddr p true)⟩,
              pi_identity (bp_flatAddr p false)⟩,
            pi_identity (bp_flatAddr p false), pi_identity (bp_leaf hNl false), pi_cap (bp_flatAddr p false)⟩
        · cases h
          obtain ⟨nn, hnn⟩ : ∃ nn, Cat.wl nn = [(Cat.trW (Cat.flatW (ws.word p)) M, false)] := by
            rcases hcov.2 with ⟨M', nn, hm', -, -, hnn⟩ | ⟨N, nn, -, -, hN, -⟩
            · rw [hm'] at hmatch
              simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hmatch
              subst hmatch
              exact ⟨nn, by rw [hnn]; simp [hinv]⟩
            · rw [hN] at hmatch; simp at hmatch
          have hNl := Cat.wl_listed nn _ (by rw [hnn]; exact List.mem_singleton_self _)
          exact ⟨⟨tp _ _ hM _, tp _ _ hNl _⟩, trivial, pi_identity (bp_flatAddr p false)⟩
      · rename_i N hmatch
        have hN := hW _ hmatch
        split_ifs at h with hc
        cases h
        obtain ⟨nn, hnn⟩ : ∃ nn, Cat.wl nn = [(Cat.trW (WordNode.dualWord (Cat.flatW (ws.word p))) N, true)] := by
          rcases hcov.2 with ⟨M', nn, hm', -⟩ | ⟨N', nn, -, -, hN', -, -, -, -, hnn⟩
          · rw [hm'] at hmatch; simp at hmatch
          · rw [hN'] at hmatch
            simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hmatch
            subst hmatch
            exact ⟨nn, hnn⟩
        have hMt := Cat.wl_listed nn _ (by rw [hnn]; exact List.mem_singleton_self _)
        have hMf := Cat.letters_dual _ hMt
        have hNf := Cat.letters_dual _ hN
        simp only [Bool.not_true] at hMf hNf
        exact ⟨⟨pi_identity (bp_leaf hN false), pi_identity (bp_flatAddr p false), pi_cup (bp_leaf hMf false)⟩,
          ⟨pi_identity (bp_leaf hN false), ⟨⟨tp _ _ hMf _, tp _ _ hNf _⟩, trivial, pi_identity (bp_flatAddr p false)⟩,
            pi_identity (bp_leaf hMt false)⟩,
          pi_cap (bp_leaf hNf false), pi_identity (bp_flatAddr p false), pi_identity (bp_leaf hMt false)⟩
      · cases h
  | detached t w =>
      simp only [nodePlus] at h
      split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨incl, hincl, one, hone, tm, htm, two, htwo, l, -, rfl⟩ := h
        exact ⟨pi_occAt i 0 _ _ _ (Cat.wl_listed _) (by simp [Cat.colourLetter_mem]) incl hincl,
          ⟨pi_identity (bp_colourPort _ _), ⟨pi_occAt i 1 _ _ _ (by simp) (colour_listed _ false) one hone,
            pi_treeMap i _ t 2 tm htm⟩, pi_identity (bp_colourPort _ _)⟩,
          ⟨pi_identity (bp_colourPort _ _), pi_crossLeft _ _ _ (bp_ports _)⟩,
          pi_occAt i _ _ _ _ (by simp [Cat.colourLetter_mem]) (by simp) two htwo,
          pi_idPorts _ (bp_ports _)⟩
      · cases h

theorem pi_plusFrom (legs : ℕ → Option (List Item × List Item)) :
    ∀ (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (es : List ENode),
      (∀ e ∈ es, Cat.NodeCovered ws K e) → (∀ c ∈ acc, ∀ x, c = some x → Cat.PI ws x) →
        ∀ c ∈ Cat.plusFrom ws (Cat.legTag ws) K legs i acc es, ∀ x, c = some x → Cat.PI ws x
  | _, acc, [], _, hacc => hacc
  | i, acc, e :: rest, hes, hacc => by
      simp only [plusFrom]
      refine pi_plusFrom legs (i + 1) _ rest (fun e' he' => hes e' (List.mem_cons_of_mem _ he')) ?_
      intro c hc x hx
      rcases List.mem_append.mp hc with hc | hc
      · exact hacc c hc x hx
      · rw [List.mem_singleton] at hc
        subst hc
        refine pi_nodePlus K legs _ ?_ i e (hes e (List.mem_cons_self ..)) x hx
        intro j c' hc'
        rcases Nat.lt_or_ge j acc.length with hj | hj
        · rw [List.getD_eq_getElem _ _ hj] at hc'
          exact hacc _ (List.getElem_mem hj) c' hc'
        · rw [List.getD_eq_default _ _ hj] at hc'; cases hc'

end PlusCatalogue

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **The ports of the expansion with markers of a covered record stand at addresses of ports of the expansion.** -/
theorem Record.portsIn_plusTagged (hcov : r.Covered Cat K) :
    PortsIn (Cat.PortAddr r.program) (Record.plusTagged Cat K r).2 := by
  simp only [Record.plusTagged, Record.plusWithG]
  cases hx : (PlusCatalogue.plusFrom Cat r.program (Cat.legTag r.program) K (r.exprLegs K) 0 [] r.exprs).getD
      r.rootNode none with
  | none => exact PlusCatalogue.pi_identity PlusCatalogue.bp_empty
  | some x =>
      simp only [Option.getD_some]
      have hall := PlusCatalogue.pi_plusFrom K (r.exprLegs K) 0 [] r.exprs hcov (fun c hc => absurd hc List.not_mem_nil)
      rcases Nat.lt_or_ge r.rootNode
          (PlusCatalogue.plusFrom Cat r.program (Cat.legTag r.program) K (r.exprLegs K) 0 [] r.exprs).length
        with hj | hj
      · rw [List.getD_eq_getElem _ _ hj] at hx
        exact hall _ (List.getElem_mem hj) x hx
      · rw [List.getD_eq_default _ _ hj] at hx; cases hx

/-- **A flattened node that is no address of a node has no direct root.** -/
theorem Record.directRoots_nonTop (hcov : r.Covered Cat K) (hfa : ∀ i, Cat.flatAddr r.program i < Cat.n0 r.program)
    {X : ℕ} (htop : ∀ q, Cat.flatAddr r.program q ≠ X) : Record.directRoots Cat K r X = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro B hB
  unfold Record.directRoots at hB
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hB
  obtain ⟨e, he, bp, hbp, x, ⟨hx, hxX⟩, -⟩ := hB
  have hG := portsIn_leafPorts (Record.tws Cat K r) _ _ 0 (Record.portsIn_plusTagged hcov) e he bp hbp
  obtain ⟨i, hi⟩ := PlusCatalogue.rootsTop_of_portAddr hfa hG x hx
  exact htop i (hi ▸ hxX)

end SymPlGH.Paper.Section14Record

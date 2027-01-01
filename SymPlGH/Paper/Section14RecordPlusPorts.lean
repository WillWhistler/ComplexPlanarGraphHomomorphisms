module

public import SymPlGH.Paper.Section14RecordPlusWords
public import SymPlGH.Paper.Section14RecordPlusCovered
public import SymPlGH.Paper.Section14RecordPlusEntryDecoAppend

/-!
# The ports of the expansion lie in its program

Every port of the expansion `D⁺` of a well-typed covered record is an address of the program of the expansion
(`Record.plusWithG_portsBelow`, `Record.plusWith_portsBelow`): the ports are flattened nodes of the record's program,
the empty node, leaves of letters, and duals and concatenations of nodes before the duals.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

namespace PlusCatalogue

/-- A port below the duals. -/
def Low (Cat : PlusCatalogue P) (ws : WordProgram) (p : ℕ × Bool) : Prop := p.1 < Cat.n1 ws

/-- The expression has its ports in the program of the expansion. -/
abbrev PB (Cat : PlusCatalogue P) (ws : WordProgram) (c : CExpr P.R.signature) : Prop :=
  c.PortsBelow (Cat.plusProgram ws).length

theorem n0_lt_n1 : Cat.n0 ws < Cat.n1 ws := by simp only [n1]; omega

theorem lt_len_of_low {q : ℕ} (h : q < Cat.n1 ws) : q < (Cat.plusProgram ws).length := by
  have := Cat.le_length_plusProgram ws; omega

theorem pb_identity {p : ℕ × Bool} (h : Cat.Low ws p) : Cat.PB ws (.identity p) := lt_len_of_low h
theorem pb_cup {p : ℕ × Bool} (h : Cat.Low ws p) : Cat.PB ws (.cup p) := lt_len_of_low h
theorem pb_cap {p : ℕ × Bool} (h : Cat.Low ws p) : Cat.PB ws (.cap p) := lt_len_of_low h
theorem pb_occ (k : Fin P.R.signature.coupons) : Cat.PB ws (.occ k) := trivial
theorem pb_read (a : Fin P.R.letters) : Cat.PB ws (.read a) := trivial

theorem low_empty : Cat.Low ws (Cat.emptyAddr ws, false) := n0_lt_n1

theorem low_leaf_le (a : Letter) : Cat.leafAddr ws a ≤ Cat.n1 ws := by
  have := List.idxOf_le_length (a := a) (l := Cat.letters)
  simp only [leafAddr, n1]; omega

theorem low_leaf (a : Letter) (ha : a ∈ Cat.letters) : Cat.Low ws (Cat.leafAddr ws a, false) := by
  have := List.idxOf_lt_length_iff.mpr ha
  show Cat.leafAddr ws a < Cat.n1 ws
  simp only [leafAddr, n1]; omega

theorem low_colourPort (s c : Bool) : Cat.Low ws (Cat.colourPort ws s c) :=
  low_leaf _ (Cat.colourLetter_mem s c)

theorem low_flatAddr (i : ℕ) (hi : i < ws.length) (b : Bool) : Cat.Low ws (Cat.flatAddr ws i, b) := by
  have := Cat.flatAddr_lt ws i hi
  have := n0_lt_n1 (Cat := Cat) (ws := ws)
  show Cat.flatAddr ws i < Cat.n1 ws
  simp only [n0] at *; omega

theorem pb_idPorts : ∀ ps : List (ℕ × Bool), (∀ p ∈ ps, Cat.Low ws p) → Cat.PB ws (Cat.idPorts ws ps)
  | [], _ => pb_identity low_empty
  | [p], h => pb_identity (h p (List.mem_singleton_self _))
  | p :: q :: qs, h => ⟨pb_identity (h p (List.mem_cons_self ..)),
      pb_idPorts (q :: qs) (fun p' hp' => h p' (List.mem_cons_of_mem _ hp'))⟩

theorem low_dualPorts {ps : List (ℕ × Bool)} (h : ∀ p ∈ ps, Cat.Low ws p) : ∀ p ∈ dualPorts ps, Cat.Low ws p := by
  intro p hp
  simp only [dualPorts, List.mem_map, List.mem_reverse] at hp
  obtain ⟨p', hp', rfl⟩ := hp
  exact h p' hp'

theorem pb_cupPorts : ∀ ps : List (ℕ × Bool), (∀ p ∈ ps, Cat.Low ws p) → Cat.PB ws (Cat.cupPorts ws ps)
  | [], _ => pb_identity low_empty
  | [p], h => pb_cup (h p (List.mem_singleton_self _))
  | p :: q :: qs, h => ⟨pb_cup (h p (List.mem_cons_self ..)), pb_identity (h p (List.mem_cons_self ..)),
      pb_cupPorts (q :: qs) (fun p' hp' => h p' (List.mem_cons_of_mem _ hp')),
      pb_identity (p := (p.1, !p.2)) (h p (List.mem_cons_self ..))⟩

theorem pb_capPorts : ∀ ps : List (ℕ × Bool), (∀ p ∈ ps, Cat.Low ws p) → Cat.PB ws (Cat.capPorts ws ps)
  | [], _ => pb_identity low_empty
  | [p], h => pb_cap (h p (List.mem_singleton_self _))
  | p :: q :: qs, h =>
      have hq : ∀ p' ∈ q :: qs, Cat.Low ws p' := fun p' hp' => h p' (List.mem_cons_of_mem _ hp')
      ⟨⟨pb_idPorts _ (low_dualPorts hq), pb_cap (h p (List.mem_cons_self ..)), pb_idPorts _ hq⟩,
        pb_capPorts (q :: qs) hq⟩

theorem pb_crossP (s c : Bool) {p : ℕ × Bool} (h : Cat.Low ws p) : Cat.PB ws (Cat.crossProgram ws s c p) := by
  have hl := Cat.le_length_plusProgram ws
  have h' : p.1 < Cat.n1 ws := h
  refine ⟨?_, ?_⟩ <;>
  · simp only [catAddr, colourIndex]
    cases p.2 <;> cases s <;> cases c <;> simp <;> omega

theorem pb_crossPinv (s c : Bool) {p : ℕ × Bool} (h : Cat.Low ws p) : Cat.PB ws (Cat.crossPinv ws s c p) :=
  ⟨⟨pb_cup h, pb_identity (low_colourPort s c), pb_identity h⟩,
    ⟨pb_identity h, pb_crossP s c (p := (p.1, !p.2)) h, pb_identity h⟩,
    pb_identity h, pb_identity (low_colourPort s c), pb_cap h⟩

theorem pb_crossLeft1 (s c : Bool) {p : ℕ × Bool} (h : Cat.Low ws p) : Cat.PB ws (Cat.crossLeft1 ws s c p) :=
  pb_crossP s c h

theorem pb_crossRight1 (s c : Bool) {p : ℕ × Bool} (h : Cat.Low ws p) : Cat.PB ws (Cat.crossRight1 ws s c p) :=
  pb_crossPinv s c h

theorem pb_crossLeftRev (s c : Bool) :
    ∀ qs : List (ℕ × Bool), (∀ q ∈ qs, Cat.Low ws q) → Cat.PB ws (Cat.crossLeftRev ws s c qs)
  | [], _ => pb_identity (low_colourPort s c)
  | q :: rest, h =>
      have hr : ∀ q' ∈ rest, Cat.Low ws q' := fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
      ⟨⟨pb_idPorts _ (fun q' hq' => hr q' (List.mem_reverse.mp hq')), pb_crossLeft1 s c (h q (List.mem_cons_self ..))⟩,
        pb_crossLeftRev s c rest hr, pb_identity (h q (List.mem_cons_self ..))⟩

theorem pb_crossLeft (s c : Bool) (ps : List (ℕ × Bool)) (h : ∀ q ∈ ps, Cat.Low ws q) :
    Cat.PB ws (Cat.crossLeft ws s c ps) :=
  pb_crossLeftRev s c _ (fun q hq => h q (List.mem_reverse.mp hq))

theorem pb_crossRight (s c : Bool) :
    ∀ ps : List (ℕ × Bool), (∀ q ∈ ps, Cat.Low ws q) → Cat.PB ws (Cat.crossRight ws s c ps)
  | [], _ => pb_identity (low_colourPort s c)
  | p :: ps, h =>
      have hr : ∀ q' ∈ ps, Cat.Low ws q' := fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
      ⟨⟨pb_crossRight1 s c (h p (List.mem_cons_self ..)), pb_idPorts _ hr⟩, pb_identity (h p (List.mem_cons_self ..)),
        pb_crossRight s c ps hr⟩

theorem pb_readsAt (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, Cat.PB ws (lg o a)) :
    ∀ (offset : ℕ) (w : Word), Cat.PB ws (Cat.readsAt ws lg offset w)
  | _, [] => pb_identity low_empty
  | offset, a :: rest => ⟨hlg offset a, pb_readsAt lg hlg (offset + 1) rest⟩

theorem pb_stdLeg (starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) : Cat.PB ws (Cat.stdLeg ws starts i j o a) := by
  unfold stdLeg
  split
  · exact pb_read _
  · show Cat.leafAddr ws a < (Cat.plusProgram ws).length
    have h1 := low_leaf_le (Cat := Cat) (ws := ws) a
    have h2 : 1 ≤ Cat.n1 ws := by simp only [n1]; omega
    have := Cat.le_length_plusProgram ws; omega

theorem pb_stdLegS (sel starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) :
    Cat.PB ws (Cat.stdLegS ws sel starts i j o a) := by
  unfold stdLegS
  split
  · trivial
  · exact pb_stdLeg starts i j o a

theorem splitItems_append (n : ℕ) : ∀ (l a b : List Item), splitItems ws n l = some (a, b) → a ++ b = l
  | [], a, b, h => by
      simp only [splitItems] at h
      split at h
      · cases h; rfl
      · cases h
  | it :: l, a, b, h => by
      simp only [splitItems] at h
      split at h
      · cases h; rfl
      · split at h
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨a', b'⟩, h', he⟩ := h
          cases he
          simp [splitItems_append _ l a' b' h']
        · cases h

theorem low_ports (l : List Item) (h : ∀ it ∈ l, it.InProgram ws) : ∀ p ∈ Cat.ports ws l, Cat.Low ws p := by
  intro p hp
  simp only [ports, List.mem_flatMap] at hp
  obtain ⟨it, hit, hp⟩ := hp
  cases it with
  | node i b =>
      simp only [itemPorts, List.mem_singleton] at hp
      subst hp
      exact low_flatAddr i (h _ hit) b
  | wire a =>
      simp only [itemPorts, List.mem_map] at hp
      obtain ⟨l', hl', rfl⟩ := hp
      exact low_leaf l' (Cat.wl_listed a l' hl')

theorem low_ports_split {l : List Item} (hl : ∀ it ∈ l, it.InProgram ws) {n : ℕ} {c : List Item × List Item}
    (hc : splitItems ws n l = some c) :
    (∀ p ∈ Cat.ports ws c.1, Cat.Low ws p) ∧ ∀ p ∈ Cat.ports ws c.2, Cat.Low ws p := by
  have he := splitItems_append n l c.1 c.2 hc
  refine ⟨low_ports _ fun it hit => hl it ?_, low_ports _ fun it hit => hl it ?_⟩ <;> rw [← he] <;> simp [hit]

mutual
theorem items_inProgram (s : Bool) :
    ∀ (t : RTree), Cat.TreeCovered ws s t → ∀ l, t.items = some l → ∀ it ∈ l, it.InProgram ws
  | .equality cs, hc, l, h, it, hit => by
      simp only [RTree.items] at h
      exact forest_items_inProgram s cs (by simpa [TreeCovered] using hc) l h it hit
  | .crossing _ p inv ch, hc, l, h, it, hit => by
      simp only [TreeCovered] at hc
      simp only [RTree.items, Option.map_eq_some_iff] at h
      obtain ⟨l', hl', rfl⟩ := h
      have hp : p < ws.length := hc.1
      have hm : it = Item.node p true ∨ it = Item.node p false ∨ it ∈ l' := by
        cases inv <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.mem_cons, List.mem_append,
          List.mem_singleton] at hit <;> tauto
      rcases hm with rfl | rfl | hit
      · exact hp
      · exact hp
      · exact items_inProgram s ch hc.2 l' hl' it hit
  | .readout _ k p d, hc, l, h, it, hit => by
      simp only [TreeCovered] at hc
      simp only [RTree.items, Option.some.injEq] at h
      subst h
      simp only [List.mem_singleton] at hit
      subst hit
      exact hc.1
  | .corner _, hc, _, _, _, _ => by simp [TreeCovered] at hc

theorem forest_items_inProgram (s : Bool) :
    ∀ (f : RForest), Cat.ForestCovered ws s f → ∀ l, f.items = some l → ∀ it ∈ l, it.InProgram ws
  | .nil, hc, _, _, _, _ => by simp [ForestCovered] at hc
  | .cons t .nil, hc, l, h, it, hit => by
      simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨l1, h1, l2, h2, rfl⟩ := h
      simp only [RForest.items, Option.some.injEq] at h2
      subst h2
      simp only [List.append_nil] at hit
      exact items_inProgram s t (by simpa [ForestCovered] using hc) l1 h1 it hit
  | .cons t (.cons t' rest), hc, l, h, it, hit => by
      simp only [ForestCovered] at hc
      simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨l1, h1, l2, h2, rfl⟩ := h
      rcases List.mem_append.mp hit with hit | hit
      · exact items_inProgram s t hc.2.1 l1 h1 it hit
      · exact forest_items_inProgram s (.cons t' rest) hc.2.2 l2
          (by simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff]; exact h2) it hit
end

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (hleg : ∀ i j o a, Cat.PB ws (leg i j o a))
include hleg

theorem pb_occSelAt (i j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    ∀ c, Cat.occSelAt ws leg i j k u v = some c → Cat.PB ws c := by
  intro c h
  cases k with
  | none => cases h
  | some k =>
      cases h
      exact ⟨pb_readsAt _ (hleg i j) _ _, pb_occ _, pb_readsAt _ (hleg i j) _ _⟩

theorem pb_occAt (i j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    ∀ c, Cat.occAt ws leg i j k u v = some c → Cat.PB ws c := by
  intro c h
  cases k with
  | none => cases h
  | some k =>
      cases h
      exact ⟨pb_readsAt _ (hleg i j) _ _, pb_occ _, pb_readsAt _ (hleg i j) _ _⟩

theorem pb_readoutMap (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ), Cat.ReadoutCovered ws s k d p → ∀ c, Cat.readoutMap ws leg i s k d p j = some c → Cat.PB ws c
  | 0, _, j, _, c, h => pb_occSelAt leg hleg i j _ _ _ c h
  | d + 1, p, j, hc, c, h => by
      obtain ⟨x, z, hxz, hx, _, hz⟩ := hc
      simp only [readoutMap, hxz, Option.bind_some, Option.map_eq_some_iff] at h
      obtain ⟨inner, hin, rfl⟩ := h
      have lx := low_flatAddr (Cat := Cat) x hx false
      have lxd := low_flatAddr (Cat := Cat) x hx true
      exact ⟨⟨pb_identity (low_colourPort s false), pb_cup lxd⟩,
        ⟨pb_crossRight s false _ (by simp only [List.mem_singleton]; rintro q rfl; exact lxd), pb_identity lx⟩,
        pb_identity lxd, pb_readoutMap i s k d z j hz inner hin, pb_identity lx⟩

mutual
theorem pb_treeMap (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ), Cat.TreeCovered ws s t →
      ∀ c : CExpr P.R.signature × ℕ, Cat.treeMap ws leg i s t j = some c → Cat.PB ws c.1
  | .equality cs, j, hc, c, h => by
      simp only [treeMap] at h
      exact pb_forestMap i s cs j (by simpa [TreeCovered] using hc) c h
  | .crossing _ p inv ch, j, hc, c, h => by
      simp only [TreeCovered] at hc
      obtain ⟨hp, hch⟩ := hc
      simp only [treeMap, Option.map_eq_some_iff] at h
      obtain ⟨cj, hcj, rfl⟩ := h
      have hg := pb_treeMap i s ch j hch cj hcj
      have ly := low_flatAddr (Cat := Cat) p hp false
      have lyd := low_flatAddr (Cat := Cat) p hp true
      cases inv
      · exact ⟨⟨pb_identity (low_colourPort s false), pb_cup lyd⟩,
          ⟨pb_crossRight s false _ (by simp only [List.mem_singleton]; rintro q rfl; exact lyd), pb_identity ly⟩,
          pb_identity lyd, hg, pb_identity ly⟩
      · exact ⟨⟨pb_identity (low_colourPort s false), pb_cup ly⟩,
          ⟨pb_crossRight s false _ (by simp only [List.mem_singleton]; rintro q rfl; exact ly), pb_identity lyd⟩,
          pb_identity ly, hg, pb_identity lyd⟩
  | .readout _ k p d, j, hc, c, h => by
      simp only [treeMap, Option.map_eq_some_iff] at h
      obtain ⟨e, he, rfl⟩ := h
      simp only [TreeCovered] at hc
      exact pb_readoutMap leg hleg i s k d p j hc.2 e he
  | .corner _, j, hc, c, h => by simp [TreeCovered] at hc

theorem pb_forestMap (i : ℕ) (s : Bool) :
    ∀ (f : RForest) (j : ℕ), Cat.ForestCovered ws s f →
      ∀ c : CExpr P.R.signature × ℕ, Cat.forestMap ws leg i s f j = some c → Cat.PB ws c.1
  | .nil, j, hc, c, h => by simp [ForestCovered] at hc
  | .cons t .nil, j, hc, c, h => by
      simp only [forestMap] at h
      exact pb_treeMap i s t j (by simpa [ForestCovered] using hc) c h
  | .cons t (.cons t' rest), j, hc, c, h => by
      simp only [ForestCovered] at hc
      obtain ⟨_, ht, hr⟩ := hc
      simp only [forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, hdup, tj, htj, rj, hrj, rfl⟩ := h
      exact ⟨pb_occAt leg hleg i j _ _ _ dup hdup, pb_forestMap i s (.cons t' rest) tj.2 hr rj hrj,
        pb_treeMap i s t (j + 1) ht tj htj⟩
end

omit hleg in
theorem transAddr_lt {q₀ : ℕ} (hq : q₀ < Cat.n1 ws) (b : Bool) {a : Letter} (ha : a ∈ Cat.letters) (after : Bool) :
    Cat.transAddr ws q₀ b a after < (Cat.plusProgram ws).length := by
  have hidx : Cat.letters.idxOf a < Cat.letters.length := List.idxOf_lt_length_iff.mpr ha
  have hle : 4 * Cat.letters.length * (q₀ + 1) ≤ 4 * Cat.letters.length * Cat.n1 ws := Nat.mul_le_mul_left _ hq
  have hlen' : 18 * Cat.n1 ws + 4 * Cat.letters.length * Cat.n1 ws ≤ (Cat.plusProgram ws).length := by
    rw [plusProgram_eq0, List.length_append, Cat.length_plusProgram0 ws]
    simp [List.length_flatMap, Cat.length_transNodes]; nlinarith
  simp only [transAddr]
  cases b <;> cases after <;> simp <;> nlinarith

omit hleg in
theorem pb_transB {a : ℕ × Bool} (ha : Cat.Low ws a) {M : ℕ} (hM : (M, false) ∈ Cat.letters)
    (hN : (Cat.trW (portWordAt (Cat.plusProgram ws) a) M, false) ∈ Cat.letters) : Cat.PB ws (Cat.transB ws a M) :=
  ⟨⟨transAddr_lt ha _ hM _, transAddr_lt ha _ hN _⟩, pb_read _, pb_identity ha⟩

omit hleg in
theorem pb_transF (hcl : Cat.BankClosed) :
    ∀ (D : List (ℕ × Bool)) (M : ℕ), (∀ q ∈ D, Cat.Low ws q) → Cat.bank M → Cat.PB ws (Cat.transF ws D M)
  | [], M, _, hM => pb_identity (low_leaf _ (hcl [] M hM).2)
  | [a], M, hD, hM => pb_transB (hD a List.mem_cons_self) (hcl [] M hM).2
      ((hcl [] _ (hcl _ M hM).1).2)
  | a :: b :: L, M, hD, hM =>
      ⟨⟨pb_identity (hD a List.mem_cons_self),
          pb_transF hcl (b :: L) M (fun q hq => hD q (List.mem_cons_of_mem _ hq)) hM⟩,
        ⟨pb_transB (hD a List.mem_cons_self) (hcl [] _ (Cat.bank_trF (ws := ws) hcl (b :: L) M hM)).2
            (hcl [] _ (hcl _ _ (Cat.bank_trF (ws := ws) hcl (b :: L) M hM)).1).2,
          pb_idPorts _ (fun q hq => hD q (List.mem_cons_of_mem _ hq))⟩⟩

omit hleg in
theorem pb_sideE (hcl : Cat.BankClosed) {D : List (ℕ × Bool)} (hD : ∀ q ∈ D, Cat.Low ws q) {ok : Bool} {wires : List Item}
    {tgtWires : List Item} {x : CExpr P.R.signature} (hx : Cat.PB ws x) : Cat.PB ws (Cat.sideE ws D ok wires tgtWires x) := by
  unfold sideE
  split_ifs with hok
  swap
  · exact hx
  unfold sideCore
  split
  · exact pb_idPorts _ hD
  · rename_i a b
    have hW : ∀ y, Cat.wl a = [y] → y ∈ Cat.letters := fun y hy =>
      Cat.wl_listed a _ (by rw [hy]; exact List.mem_singleton_self _)
    split
    · rename_i N hN
      split_ifs with hc
      · obtain ⟨-, hbM, hrt, -⟩ := hc
        have hNt := hW _ hN
        have hMf := (hcl [] _ hbM).2
        have hMt : (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N, true) ∈ Cat.letters :=
          by simpa using Cat.letters_dual _ hMf
        have hNf : (N, false) ∈ Cat.letters := by simpa using Cat.letters_dual _ hNt
        exact ⟨⟨pb_identity (low_leaf _ hNt), pb_idPorts _ hD, pb_cup (low_leaf _ hMf)⟩,
          ⟨pb_identity (low_leaf _ hNt), pb_transF hcl D _ hD hbM, pb_identity (low_leaf _ hMt)⟩,
          pb_cap (low_leaf _ hNf), pb_idPorts _ hD, pb_identity (low_leaf _ hMt)⟩
      · exact hx
    · rename_i M hM
      split_ifs with hb'
      · have hb := hb'.1
        have hMl := hW _ hM
        have hNl := (hcl [] _ (Cat.bank_trF (ws := ws) hcl (dualPorts D) M hb)).2
        exact ⟨⟨pb_cupPorts _ hD, pb_identity (low_leaf _ hMl), pb_idPorts _ hD⟩,
          ⟨pb_idPorts _ hD, pb_transF hcl (dualPorts D) M (low_dualPorts hD) hb, pb_idPorts _ hD⟩,
          pb_idPorts _ hD, pb_identity (low_leaf _ hNl), pb_capPorts _ hD⟩
      · exact hx
    · exact hx
  · exact hx

variable (K : RecordKit)

theorem pb_nodePlus (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))
    (henv : ∀ j c, env j = some c → Cat.PB ws c)
    (hlegs : ∀ j la, legs j = some la → ∀ it ∈ la.1 ++ la.2, it.InProgram ws) (i : ℕ) :
    ∀ (e : ENode), Cat.NodeCovered ws K e → ∀ c, Cat.nodePlus ws leg K legs env i e = some c → Cat.PB ws c := by
  intro e hcov c h
  have hl1 : ∀ {j la}, legs j = some la → ∀ it ∈ la.1, it.InProgram ws :=
    fun hj it hit => hlegs _ _ hj it (List.mem_append_left _ hit)
  have hl2 : ∀ {j la}, legs j = some la → ∀ it ∈ la.2, it.InProgram ws :=
    fun hj it hit => hlegs _ _ hj it (List.mem_append_right _ hit)
  cases e with
  | fixed t s g => exact pb_occSelAt leg hleg i 0 _ _ _ c h
  | fixedMap t s g => exact pb_occSelAt leg hleg i 0 _ _ _ c h
  | cup p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; exact pb_cup (low_flatAddr p hcov false)
  | ident p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; exact pb_identity (low_flatAddr p hcov false)
  | rotMap tR tL j k =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, lR, hlR, lL, hlL, lJ, hlJ, cJ, hcJ, cR, hcR, cL, hc_l, cLt, hcLt, cRt, hcRt, rfl⟩ := h
      obtain ⟨hJ1, hJ2⟩ := low_ports_split (hl2 hlJ) hcJ
      obtain ⟨hR1, _⟩ := low_ports_split (hl1 hlR) hcR
      obtain ⟨hL1, _⟩ := low_ports_split (hl1 hlL) hc_l
      obtain ⟨_, hLt2⟩ := low_ports_split (hl2 hlL) hcLt
      have hU : ∀ q ∈ Cat.ports ws (cR.1 ++ cL.1), Cat.Low ws q := by
        intro q hq
        simp only [ports, List.flatMap_append, List.mem_append] at hq
        rcases hq with hq | hq
        · exact hR1 q hq
        · exact hL1 q hq
      exact ⟨⟨pb_idPorts _ hU, pb_cupPorts _ (low_dualPorts hJ1)⟩,
        ⟨⟨⟨pb_idPorts _ hR1, pb_sideE hcov.1 (low_dualPorts hJ1) (henv _ _ hxL)⟩,
          pb_sideE hcov.1 (low_dualPorts hJ1) (henv _ _ hxR), pb_idPorts _ hLt2⟩, pb_idPorts _ hJ1⟩,
        ⟨pb_idPorts _ (low_dualPorts hJ1), henv _ _ hxJ, pb_idPorts _ hJ1⟩, pb_capPorts _ hJ1,
        pb_idPorts _ (fun q hq => (List.mem_append.mp hq).elim (hJ2 q) (hJ1 q))⟩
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
      obtain ⟨h1, h2⟩ := low_ports_split (hl2 hla) hcc
      exact ⟨henv _ _ hx, pb_idPorts _ h1, pb_cup (low_flatAddr p hcov false), pb_idPorts _ h2⟩
  | rotate a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := h
      obtain ⟨h1, h2⟩ := low_ports_split (hl2 hla) hcc
      exact ⟨pb_cupPorts _ (low_dualPorts h1), ⟨pb_idPorts _ (low_dualPorts h1), henv _ _ hx, pb_idPorts _ h1⟩,
        pb_capPorts _ h1, pb_idPorts _ (fun q hq => (List.mem_append.mp hq).elim (h2 q) (h1 q))⟩
  | close a n p =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, hla, cc, hcc, dd, hdd, rfl⟩ := h
      obtain ⟨h1, h2⟩ := low_ports_split (hl2 hla) hcc
      have hcc2 : ∀ it ∈ cc.2, it.InProgram ws := by
        intro it hit
        refine hl2 hla it ?_
        rw [← splitItems_append n la.2 cc.1 cc.2 hcc]; simp [hit]
      obtain ⟨_, h3⟩ := low_ports_split hcc2 hdd
      exact ⟨henv _ _ hx, pb_idPorts _ h1, pb_cap (low_flatAddr p hcov true), pb_idPorts _ h3⟩
  | bend a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := h
      obtain ⟨h1, h2⟩ := low_ports_split (hl1 hla) hcc
      exact ⟨⟨pb_cupPorts _ (low_dualPorts h1), pb_idPorts _ h2⟩, pb_idPorts _ (low_dualPorts h1), henv _ _ hx⟩
  | transport p w inv =>
      have hp : p < ws.length := hcov.1
      have hX : ∀ q ∈ Cat.ports ws [Item.node p false], Cat.Low ws q :=
        low_ports _ (by simp only [List.mem_singleton]; rintro it rfl; exact hp)
      simp only [nodePlus] at h
      have hfp := low_flatAddr (Cat := Cat) p hp false
      have hfp1 : Cat.flatAddr ws p < Cat.n1 ws := hfp
      have hlen := Cat.le_length_plusProgram ws
      have tlt : ∀ b (a : Letter), a ∈ Cat.letters → ∀ after,
          Cat.transAddr ws (Cat.flatAddr ws p) b a after < (Cat.plusProgram ws).length := by
        intro b a ha after
        have hidx : Cat.letters.idxOf a < Cat.letters.length := List.idxOf_lt_length_iff.mpr ha
        have hle : 4 * Cat.letters.length * (Cat.flatAddr ws p + 1) ≤ 4 * Cat.letters.length * Cat.n1 ws :=
          Nat.mul_le_mul_left _ hfp1
        have hlen' : 18 * Cat.n1 ws + 4 * Cat.letters.length * Cat.n1 ws ≤ (Cat.plusProgram ws).length := by
          rw [plusProgram_eq0, List.length_append, Cat.length_plusProgram0 ws]
          simp [List.length_flatMap, Cat.length_transNodes]; nlinarith
        simp only [transAddr]
        cases b <;> cases after <;> simp <;> nlinarith
      have hW : ∀ x, Cat.wl (K.wire w) = [x] → x ∈ Cat.letters := fun x hx =>
        Cat.wl_listed (K.wire w) _ (by rw [hx]; simp)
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
          exact ⟨⟨pb_cup (low_flatAddr p hp false), pb_identity (low_leaf _ hM), pb_identity hfp⟩,
            ⟨pb_identity hfp, ⟨⟨tlt _ _ hM _, tlt _ _ hNl _⟩, pb_read _, pb_identity (low_flatAddr p hp true)⟩,
              pb_identity hfp⟩, pb_identity hfp, pb_identity (low_leaf _ hNl), pb_cap hfp⟩
        · cases h
          obtain ⟨nn, hnn⟩ : ∃ nn, Cat.wl nn = [(Cat.trW (Cat.flatW (ws.word p)) M, false)] := by
            rcases hcov.2 with ⟨M', nn, hm', -, -, hnn⟩ | ⟨N, nn, -, -, hN, -⟩
            · rw [hm'] at hmatch
              simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hmatch
              subst hmatch
              exact ⟨nn, by rw [hnn]; simp [hinv]⟩
            · rw [hN] at hmatch; simp at hmatch
          have hNl := Cat.wl_listed nn _ (by rw [hnn]; exact List.mem_singleton_self _)
          exact ⟨⟨tlt _ _ hM _, tlt _ _ hNl _⟩, pb_read _, pb_identity hfp⟩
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
          have hNf := Cat.letters_dual _ hN
          simp only [Bool.not_true] at hMf hNf
          exact ⟨⟨pb_identity (low_leaf _ hN), pb_identity hfp, pb_cup (low_leaf _ hMf)⟩,
            ⟨pb_identity (low_leaf _ hN), ⟨⟨tlt _ _ hMf _, tlt _ _ hNf _⟩, pb_read _, pb_identity hfp⟩,
              pb_identity (low_leaf _ hMt)⟩, pb_cap (low_leaf _ hNf), pb_identity hfp, pb_identity (low_leaf _ hMt)⟩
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
        exact ⟨pb_occAt leg hleg i 0 _ _ _ incl hincl,
          ⟨pb_identity (low_colourPort _ _), ⟨pb_occAt leg hleg i 1 _ _ _ one hone,
            pb_treeMap leg hleg i _ t 2 htc tm htm⟩, pb_identity (low_colourPort _ _)⟩,
          ⟨pb_identity (low_colourPort _ _), pb_crossLeft _ _ _ hY⟩, pb_occAt leg hleg i _ _ _ _ two htwo,
          pb_idPorts _ hY⟩
      · cases h

theorem pb_plusFrom (legs : ℕ → Option (List Item × List Item))
    (hlegs : ∀ j la, legs j = some la → ∀ it ∈ la.1 ++ la.2, it.InProgram ws) :
    ∀ (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (es : List ENode),
      (∀ e ∈ es, Cat.NodeCovered ws K e) → (∀ c ∈ acc, ∀ x, c = some x → Cat.PB ws x) →
        ∀ c ∈ Cat.plusFrom ws leg K legs i acc es, ∀ x, c = some x → Cat.PB ws x
  | _, acc, [], _, hacc => hacc
  | i, acc, e :: rest, hes, hacc => by
      simp only [plusFrom]
      refine pb_plusFrom legs hlegs (i + 1) _ rest (fun e' he' => hes e' (List.mem_cons_of_mem _ he')) ?_
      intro c hc x hx
      rcases List.mem_append.mp hc with hc | hc
      · exact hacc c hc x hx
      · rw [List.mem_singleton] at hc
        subst hc
        refine pb_nodePlus leg hleg K legs _ ?_ hlegs i e (hes e (List.mem_cons_self ..)) x hx
        intro j c' hc'
        rcases Nat.lt_or_ge j acc.length with hj | hj
        · rw [List.getD_eq_getElem _ _ hj] at hc'
          exact hacc _ (List.getElem_mem hj) c' hc'
        · rw [List.getD_eq_default _ _ hj] at hc'; cases hc'

end PlusCatalogue

theorem length_legsFrom_ports (K : RecordKit) (ws : WordProgram) :
    ∀ (acc : List (Option (List Item × List Item))) (es : List ENode),
      (legsFrom K ws acc es).length = acc.length + es.length
  | acc, [] => by simp [legsFrom]
  | acc, e :: rest => by
      simp only [legsFrom]
      rw [length_legsFrom_ports K ws _ rest]
      simp; omega

theorem Record.exprLegs_inProgram (K : RecordKit) (r : Record) (hwt : r.WellTyped K) :
    ∀ j la, r.exprLegs K j = some la → ∀ it ∈ la.1 ++ la.2, it.InProgram r.program := by
  intro j la hj
  rcases Nat.lt_or_ge j r.exprs.length with hjl | hjl
  · obtain ⟨src, tgt, he, -, -, hin⟩ := hwt j hjl
    rw [he] at hj; cases hj; exact hin
  · exfalso
    simp only [Record.exprLegs] at hj
    rw [List.getD_eq_default _ _ (by rw [length_legsFrom_ports]; simpa using hjl)] at hj
    cases hj

/-- **Every port of the expansion of a well-typed covered record is an address of the program of the expansion**,
for legs whose ports are. -/
theorem Record.plusWithG_portsBelow (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (hleg : ∀ i j o a, (leg i j o a).PortsBelow (Cat.plusProgram r.program).length)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K) :
    (Record.plusWithG Cat leg K r).2.PortsBelow (Record.plusWithG Cat leg K r).1.length := by
  simp only [Record.plusWithG]
  cases hx : (PlusCatalogue.plusFrom Cat r.program leg K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none with
  | none => exact PlusCatalogue.pb_identity PlusCatalogue.low_empty
  | some x =>
      simp only [Option.getD_some]
      have hall := PlusCatalogue.pb_plusFrom leg hleg K (r.exprLegs K) (Record.exprLegs_inProgram K r hwt) 0 []
        r.exprs hcov (fun c hc => absurd hc List.not_mem_nil)
      rcases Nat.lt_or_ge r.rootNode (PlusCatalogue.plusFrom Cat r.program leg K (r.exprLegs K) 0 [] r.exprs).length
        with hj | hj
      · rw [List.getD_eq_getElem _ _ hj] at hx
        exact hall _ (List.getElem_mem hj) x hx
      · rw [List.getD_eq_default _ _ hj] at hx; cases hx

/-- **Every port of the expansion with readers at the starts of the runs is an address of its program.** -/
theorem Record.plusWith_portsBelow (Cat : PlusCatalogue P) (starts : ℕ → ℕ → ℕ → Bool) (K : RecordKit) (r : Record)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K) :
    (Record.plusWith Cat starts K r).2.PortsBelow (Record.plusWith Cat starts K r).1.length :=
  Record.plusWithG_portsBelow Cat K r _ (fun i j o a => PlusCatalogue.pb_stdLegS _ starts i j o a) hwt hcov

end SymPlGH.Paper.Section14Record

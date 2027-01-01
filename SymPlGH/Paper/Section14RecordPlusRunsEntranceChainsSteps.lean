module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceChainsNodes

/-!
# The chains of occurrences of the steps of the entrance (Lemma 14.40, (R3))

`ChIs r i items N S`: the node `i` of the expressions of `r` is written with the items `items` and an anchored state
(`NodeIs`) whose leaves lie on ports of nodes of `N` (the items among them), and for every node `q` of the program of
nonempty string, every occurrence of `q` in the expansion is chained to an occurrence at the target, or `q` lies in
`S` and any two occurrences of `q` are chained. Each step of the entrance keeps it: a box (all occurrences chained
to the target, there being none), a rotation, a juxtaposition (the nodes of `S` of one factor lie below no node of
the other), a fixed scalar, a closing of a leaf `p` against a dual `v` of it (the nodes below `p` and `v` are added
to `S`, given that they lie below no kept item), and the closing of a juxtaposition with a cup at the junction.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Even.Open

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {L : ℕ → Option (List Item × List Item)}

variable (Cat K L) in
/-- **A node with items whose expansion has its occurrences chained** (see the head of the file). -/
def ChIs (r : Record) (i : ℕ) (items : List Item) (N S : ℕ → Prop) : Prop :=
  NodeIs Cat K L r i items ∧ (∀ a, N a → a < r.program.length) ∧ (∀ a b, Item.node a b ∈ items → N a) ∧
    ∃ c, EL Cat K L r i = some c ∧ LeavesInN Cat r.program N c ∧
      ∀ q < r.program.length, 0 < Cat.flatLen r.program q →
        ChTgt Cat r.program c (Cat.ports r.program items) (Cat.flatAddr r.program q) ∨
          (S q ∧ ChOne Cat r.program c (Cat.flatAddr r.program q))

theorem pLen_ports_items (ws : WordProgram) (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) :
    Cat.pLen ws (Cat.ports ws l) = flatLenItems (Cat := Cat) (ws := ws) l := by
  rw [← length_tgtL_idPorts' Cat ws _ 0, length_tgtL_idPorts_items _ hl]

theorem chPorts_append (ws : WordProgram) (a b : List Item) :
    Cat.ports ws (a ++ b) = Cat.ports ws a ++ Cat.ports ws b := by
  simp [PlusCatalogue.ports]

theorem qLen_flatAddr {ws : WordProgram} {q : ℕ} (hq : q < ws.length) :
    Cat.qLen ws (Cat.flatAddr ws q) = Cat.flatLen ws q := length_word_flatAddr hq

theorem ChIs.ext {r r' : Record} (h : Extends r r') {i : ℕ} {items : List Item} {N S : ℕ → Prop}
    (hn : ChIs Cat K L r i items N S) : ChIs Cat K L r' i items N S := by
  obtain ⟨es, rfl⟩ := h
  obtain ⟨hni, hN, hI, c, hc, hl, hs⟩ := hn
  refine ⟨hni.ext ⟨es, rfl⟩, ?_, hI, c, ?_, ?_, ?_⟩
  · rw [Record.pushExprs_program]; exact hN
  · rw [EL_push_lt r es hni.1, hc]
  · rw [Record.pushExprs_program]; exact hl
  · rw [Record.pushExprs_program]; exact hs

theorem ChIs.mono {r : Record} {i : ℕ} {items : List Item} {N S S' : ℕ → Prop} (hn : ChIs Cat K L r i items N S)
    (hS : ∀ q, S q → S' q) : ChIs Cat K L r i items N S' := by
  obtain ⟨hni, hN, hI, c, hc, hl, hs⟩ := hn
  refine ⟨hni, hN, hI, c, hc, hl, fun q hq hL => ?_⟩
  rcases hs q hq hL with h | ⟨h1, h2⟩
  · exact .inl h
  · exact .inr ⟨hS q h1, h2⟩

theorem ChIs.monoN {r : Record} {i : ℕ} {items : List Item} {N N' S : ℕ → Prop} (hn : ChIs Cat K L r i items N S)
    (hN : ∀ a, N a → N' a) (hN' : ∀ a, N' a → a < r.program.length) : ChIs Cat K L r i items N' S := by
  obtain ⟨hni, -, hI, c, hc, hl, hs⟩ := hn
  exact ⟨hni, hN', fun a b h => hN a (hI a b h), c, hc, hl.mono hN, hs⟩

/-- The expansion of a node written with its items is a state with as many target letters as its ports. -/
theorem ChIs.state {r : Record} {i : ℕ} {items : List Item} {N S : ℕ → Prop} (hn : ChIs Cat K L r i items N S)
    {c : CExpr P.R.signature} (hc : EL Cat K L r i = some c) :
    runSrc (Cat.plusProgram r.program) c 0 = [] ∧
      (tgtL (Cat.plusProgram r.program) c 0).length = Cat.pLen r.program (Cat.ports r.program items) := by
  obtain ⟨⟨-, -, ho, c', hc', hs⟩, -⟩ := hn
  rw [hc] at hc'
  cases hc'
  obtain ⟨hlen, π, hst, -⟩ := hs 0
  exact ⟨hst.src, by rw [length_tgtL, hlen, pLen_ports_items _ _ ho.inProgram]⟩

section Program

variable {ws : WordProgram} (hP : ProgramOfLeaves ws) (hFC : Cat.FlatCat) (hFR : Cat.FlatReach)

include hP hFR in
theorem portOccs_noReach {a q : ℕ} (ha : a < ws.length) (hq : q < ws.length) (hr : ¬ ProgReach ws a q) (b : Bool) :
    portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws a, b) = [] :=
  hFR ws (backward_of_leaves ws hP) a q ha hq hr b

include hP hFR in
theorem ports_noReach {items : List Item} (hin : ∀ it ∈ items, it.InProgram ws) {q : ℕ} (hq : q < ws.length)
    (hr : ∀ a b, Item.node a b ∈ items → ¬ ProgReach ws a q) :
    ∀ w ∈ Cat.ports ws items, portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w = [] := by
  intro w hw
  simp only [PlusCatalogue.ports, List.mem_flatMap] at hw
  obtain ⟨it, hit, hw⟩ := hw
  cases it with
  | node i b =>
    simp only [PlusCatalogue.itemPorts, List.mem_singleton] at hw
    subst hw
    exact portOccs_noReach hP hFR (hin _ hit) hq (hr i b hit) b
  | wire a =>
    simp only [PlusCatalogue.itemPorts, List.mem_map] at hw
    obtain ⟨l, hl, rfl⟩ := hw
    exact portOccs_leaf (Cat.wl_listed a l hl) (Cat.flatAddr_lt ws q hq) false

include hP hFR in
theorem chNone_of_noReach {N : ℕ → Prop} {c : CExpr P.R.signature} (hl : LeavesInN Cat ws N c)
    (hN : ∀ a, N a → a < ws.length) {q : ℕ} (hq : q < ws.length) (hL : 0 < Cat.flatLen ws q)
    (hr : ∀ a, N a → ¬ ProgReach ws a q) : ChNone Cat ws c (Cat.flatAddr ws q) := by
  intro Bk hBk
  obtain ⟨a, b, ha, hra, -⟩ := hl.occ (backward_of_leaves ws hP) hFR hN hq hL hBk
  exact hr a ha hra

end Program

/-! ## The steps -/

section Steps

variable (banks : List ℕ) (base₀ : ℕ)

theorem boxStep_ch (R Lo : Option ℕ) (tag t : ℕ) (g : List ℕ) (r : Record) (k : Fin P.R.signature.coupons)
    (hk : Cat.fixed t (legWord r.program []) (legWord r.program g) = some k)
    (hg : ∀ q ∈ g, (r.program.word q).length = 1) {N : ℕ → Prop} (hN : ∀ a, N a → a < r.program.length)
    (hgN : ∀ a ∈ g, N a) (S : ℕ → Prop) :
    ChIs Cat K L (boxStep banks base₀ R Lo tag t g r).1 (boxStep banks base₀ R Lo tag t g r).2.node
      (g.map (Item.node · false)) N S := by
  have hn := boxStep_is (Cat := Cat) (K := K) (L := L) banks base₀ R Lo tag t g r k hk hg
  have e1 : (boxStep banks base₀ R Lo tag t g r).1 =
      r.pushExprs ([.fixedMap tag (bankNodes banks base₀ R Lo) g] ++ .fixed t [] g :: []) := rfl
  have e2 : (boxStep banks base₀ R Lo tag t g r).2.node =
      r.exprs.length + [ENode.fixedMap tag (bankNodes banks base₀ R Lo) g].length := rfl
  have hp : (boxStep banks base₀ R Lo tag t g r).1.program = r.program := Record.pushExprs_program _ _
  have hlet : ∀ a ∈ Cat.flatW (legWord r.program g), a ∈ Cat.letters := by
    intro a ha
    simp only [PlusCatalogue.flatW, List.mem_flatMap] at ha
    obtain ⟨b, -, hb⟩ := ha
    exact Cat.wl_listed b a hb
  refine ⟨hn, by rw [hp]; exact hN, fun a b h => by
    simp only [List.mem_map] at h; obtain ⟨a', ha', he⟩ := h; cases he; exact hgN a ha',
    Cat.wrapOcc r.program (Cat.legTag r.program (r.exprs.length + 1) 0) k [] (Cat.flatW (legWord r.program g)),
    by rw [e1, e2, EL_push_mid, nodePlus_box K L _ _ t g k hk]; rfl, ?_, fun q hq hL => .inl ?_⟩
  · rw [hp]; exact leavesInN_wrapOcc _ k _ hlet
  · rw [hp] at hq hL ⊢
    refine ChNone.tgt (fun Bk hBk => ?_) _
    exact wrapOcc_noOcc (by rw [qLen_flatAddr hq]; exact hL) (Cat.flatAddr_lt r.program q hq) _ _ k [] _
      (by simp) hlet Bk hBk

theorem scalarStep_ch (c : ℕ) {rf : Record × BVForm} {items : List Item} {N S : ℕ → Prop}
    (hn : ChIs Cat K L rf.1 rf.2.node items N S) :
    ChIs Cat K L (scalarStep c rf).1 (scalarStep c rf).2.node items N S := by
  obtain ⟨hni, hN, hI, x, hx, hl, hs⟩ := hn
  have e1 : (scalarStep c rf).1 = rf.1.pushExprs ([.scalar c rf.2.map] ++ ENode.scalar c rf.2.node :: []) := rfl
  have e2 : (scalarStep c rf).2.node = rf.1.exprs.length + [ENode.scalar c rf.2.map].length := rfl
  have hp : (scalarStep c rf).1.program = rf.1.program := Record.pushExprs_program _ _
  refine ⟨scalarStep_is c hni, by rw [hp]; exact hN, hI, x, ?_, by rw [hp]; exact hl, by rw [hp]; exact hs⟩
  rw [e1, e2, EL_push_mid, nodePlus_scalar, EL_push_lt _ _ hni.1, hx]

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem rotExpr_eq (ws : WordProgram) (x : CExpr P.R.signature) (p : ℕ) (b : Bool) (rest : List Item) :
    rotExpr (Cat := Cat) (ws := ws) x p b rest = Cat.rotE ws x [(Cat.flatAddr ws p, b)] (Cat.ports ws rest) := rfl

theorem rotStep_ch (p : ℕ) {rf : Record × BVForm} {q : ℕ} {b : Bool} {rest : List Item} {N S : ℕ → Prop}
    (hn : ChIs Cat K L rf.1 rf.2.node (Item.node q b :: rest) N S) (hA : Agree K L (rotStep ops p 1 rf).1)
    (hP : ProgramOfLeaves rf.1.program) (hFR : Cat.FlatReach)
    (hS : ∀ q', S q' → ∀ a c, Item.node a c ∈ Item.node q b :: rest → ¬ ProgReach rf.1.program a q') :
    ChIs Cat K L (rotStep ops p 1 rf).1 (rotStep ops p 1 rf).2.node (rest ++ [Item.node q b]) N S := by
  have hn0 := hn
  obtain ⟨hni, hN, hI, x, hx, hl, hs⟩ := hn
  have hni' := rotStep_is ops p hni hA
  set ws := rf.1.program
  set a : List ENode := [rotSideNode ops true (rf.1.program.word p) p rf.2.right,
    rotSideNode ops false (rf.1.program.word p) p rf.2.left, .rotMap rf.1.exprs.length (rf.1.exprs.length + 1) rf.2.map 1,
    .scalar (ops.rotConst rf.2.right rf.2.left (rf.1.program.word p)) (rf.1.exprs.length + 2)]
  have e1 : (rotStep ops p 1 rf).1 = rf.1.pushExprs (a ++ ENode.rotate rf.2.node 1 :: []) := rfl
  have e2 : (rotStep ops p 1 rf).2.node = rf.1.exprs.length + a.length := rfl
  have hp : (rotStep ops p 1 rf).1.program = ws := by rw [e1]; exact Record.pushExprs_program _ _
  obtain ⟨hi, hlg, ho, -⟩ := hni
  have hw : (ws.word q).length = 1 := by
    have := ho (Item.node q b) (by simp); cases b <;> simpa [Item.word, WordNode.dualWord] using this
  have hq : q < ws.length := (ho.inProgram) (Item.node q b) (by simp)
  have hrest : ∀ it ∈ rest, it.InProgram ws := fun it h => ho.inProgram it (by simp [h])
  have hL : L rf.2.node = some ([], Item.node q b :: rest) := by
    rw [hA _ (by rw [e1]; simp [Record.pushExprs_length]; omega), e1, exprLegs_pushExprs_lt K _ _ hi, hlg]
  have hEL : EL Cat K L (rotStep ops p 1 rf).1 (rotStep ops p 1 rf).2.node =
      some (rotExpr (Cat := Cat) (ws := ws) x q b rest) := by
    rw [e1, e2, EL_push_mid]
    exact nodePlus_rotate K L _ _ rf.2.node (by rw [EL_push_lt _ _ hi]; exact hx) hL hw
  obtain ⟨hsrc, hm⟩ := hn0.state hx
  have hports : Cat.ports ws (Item.node q b :: rest) = [(Cat.flatAddr ws q, b)] ++ Cat.ports ws rest := by
    simp [PlusCatalogue.ports, PlusCatalogue.itemPorts]
  have hports' : Cat.ports ws (rest ++ [Item.node q b]) = Cat.ports ws rest ++ [(Cat.flatAddr ws q, b)] := by
    simp [PlusCatalogue.ports, PlusCatalogue.itemPorts]
  refine ⟨hni', by rw [hp]; exact hN, fun a' b' h => hI a' b' (by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_cons_of_mem _ h
    · simp only [List.mem_singleton] at h; rw [h]; simp), _, hEL, ?_, fun q' hq' hL' => ?_⟩
  · rw [hp, rotExpr_eq]
    exact leavesInN_rotE hl (portInN_node (hI q b (by simp)) b)
      (portInN_ports (fun i b' h => hI i b' (List.mem_cons_of_mem _ h)))
  · rw [hp] at hq' hL' ⊢
    have hQ : 0 < Cat.qLen ws (Cat.flatAddr ws q') := by rw [qLen_flatAddr hq']; exact hL'
    rw [rotExpr_eq, hports']
    rcases hs q' hq' hL' with h | ⟨h1, h2⟩
    · left
      rw [hports] at h hm
      exact chTgt_rot hQ hsrc (by rw [hm, pLen_append]) h
    · right
      refine ⟨h1, chOne_rot1 hQ ?_ ?_ h2⟩
      · intro c
        exact portOccs_noReach hP hFR hq hq' (hS q' h1 q b (by simp)) c
      · exact ports_noReach hP hFR hrest hq' (fun a c h => hS q' h1 a c (List.mem_cons_of_mem _ h))

theorem juxtStep_ch (f₁ : BVForm) {rf : Record × BVForm} {l₁ l₂ : List Item} {N₁ N₂ S₁ S₂ : ℕ → Prop}
    (h₁ : ChIs Cat K L rf.1 f₁.node l₁ N₁ S₁) (h₂ : ChIs Cat K L rf.1 rf.2.node l₂ N₂ S₂)
    (hP : ProgramOfLeaves rf.1.program) (hFR : Cat.FlatReach)
    (h12 : ∀ q, S₁ q → ∀ a, N₂ a → ¬ ProgReach rf.1.program a q)
    (h21 : ∀ q, S₂ q → ∀ a, N₁ a → ¬ ProgReach rf.1.program a q) :
    ChIs Cat K L (juxtStep banks base₀ ops f₁ rf).1 (juxtStep banks base₀ ops f₁ rf).2.node (l₁ ++ l₂)
      (fun a => N₁ a ∨ N₂ a) (fun q => S₁ q ∨ S₂ q) := by
  have hc₁ := h₁
  obtain ⟨hn₁, hN₁, hI₁, x₁, hx₁, hl₁, hs₁⟩ := h₁
  obtain ⟨hn₂, hN₂, hI₂, x₂, hx₂, hl₂, hs₂⟩ := h₂
  obtain ⟨e1, e2⟩ := juxtStep_eq banks base₀ ops f₁ rf
  set ws := rf.1.program
  have hp : (juxtStep banks base₀ ops f₁ rf).1.program = ws := by rw [e1]; exact Record.pushExprs_program _ _
  have hEL : EL Cat K L (juxtStep banks base₀ ops f₁ rf).1 (juxtStep banks base₀ ops f₁ rf).2.node =
      some (.tensor x₁ x₂) := by
    rw [e1, e2, EL_push_mid]
    exact nodePlus_juxt K L _ _ _ _ (by rw [EL_push_lt _ _ hn₁.1]; exact hx₁) (by rw [EL_push_lt _ _ hn₂.1]; exact hx₂)
  refine ⟨juxtStep_is banks base₀ ops f₁ hn₁ hn₂, by rw [hp]; rintro a (h | h); exacts [hN₁ a h, hN₂ a h],
    fun a b h => (List.mem_append.mp h).elim (fun h => .inl (hI₁ a b h)) (fun h => .inr (hI₂ a b h)),
    _, hEL, ?_, fun q hq hL => ?_⟩
  · rw [hp]; exact (hl₁.mono fun a h => .inl h).tensor (hl₂.mono fun a h => .inr h)
  · rw [hp] at hq hL ⊢
    have hlen := (hc₁.state hx₁).2
    rw [chPorts_append]
    rcases hs₁ q hq hL with t₁ | ⟨s₁, o₁⟩
    · rcases hs₂ q hq hL with t₂ | ⟨s₂, o₂⟩
      · exact .inl (chTgt_tensor hlen t₁ t₂)
      · exact .inr ⟨.inr s₂, chOne_tensor_right (chNone_of_noReach hP hFR hl₁ hN₁ hq hL (h21 q s₂)) o₂⟩
    · exact .inr ⟨.inl s₁, chOne_tensor_left o₁ (chNone_of_noReach hP hFR hl₂ hN₂ hq hL (h12 q s₁))⟩

/-- Two ports: the first or the second. -/
theorem two_split {α : Type} {u v w : α} {L' R' : List α} (h : [u, v] = L' ++ w :: R') :
    (L' = [] ∧ w = u) ∨ (L' = [u] ∧ w = v) := by
  match L', h with
  | [], h => simp only [List.nil_append, List.cons.injEq] at h; exact .inl ⟨rfl, h.1.symm⟩
  | [a], h => simp only [List.singleton_append, List.cons.injEq] at h; exact .inr ⟨by rw [h.1], h.2.1.symm⟩
  | a :: b :: c, h => simp at h

theorem plen_flatAddr {ws : WordProgram} {p : ℕ} (hp : p < ws.length) (b : Bool) :
    Cat.plen ws (Cat.flatAddr ws p, b) = Cat.flatLen ws p := by
  unfold PlusCatalogue.plen; rw [length_portWordAt_flatAddr hp]; rfl

theorem flatLen_of_dual {ws : WordProgram} {p v : ℕ} (h : ws.word v = WordNode.dualWord (ws.word p)) :
    Cat.flatLen ws v = Cat.flatLen ws p := by
  unfold PlusCatalogue.flatLen; rw [h, length_flatW_dualWord]

/-- **A closing of a leaf against a dual of it.** -/
theorem closeStep_ch (i p v : ℕ) {rf : Record × BVForm} {c1 d2 : List Item} {N S : ℕ → Prop}
    (hn : ChIs Cat K L rf.1 rf.2.node (c1 ++ [Item.node p false, Item.node v false] ++ d2) N S)
    (hA : Agree K L (closeStep i p rf).1) (hi : i = c1.length) (hp : p < rf.1.program.length)
    (hP : ProgramOfLeaves rf.1.program) (hFC : Cat.FlatCat) (hFR : Cat.FlatReach)
    (hpl : ∃ c o, rf.1.program.getD p .empty = .letter c o) (hv : rf.1.program.getD v .empty = .dual p)
    (hvw : rf.1.program.word v = WordNode.dualWord (rf.1.program.word p))
    (hd1 : itemsWord rf.1.program [Item.node p false, Item.node v false] =
      rf.1.program.word p ++ WordNode.dualWord (rf.1.program.word p))
    (hS : ∀ q, S q → (∀ a c, Item.node a c ∈ c1 ++ d2 → ¬ ProgReach rf.1.program a q) ∧
      ¬ ProgReach rf.1.program p q)
    (hseal : ∀ q, (ProgReach rf.1.program p q ∨ ProgReach rf.1.program v q) →
      ∀ a c, Item.node a c ∈ c1 ++ d2 → ¬ ProgReach rf.1.program a q) :
    ChIs Cat K L (closeStep i p rf).1 (closeStep i p rf).2.node (c1 ++ d2) N
      (fun q => S q ∨ ProgReach rf.1.program p q ∨ ProgReach rf.1.program v q) := by
  obtain ⟨hni, hN, hI, x, hx, hl, hs⟩ := hn
  have hni' := closeStep_is i p (c1 := c1) (d1 := [Item.node p false, Item.node v false]) (d2 := d2) hni hA hi hp hd1
  obtain ⟨hj, hlg, ho, -⟩ := hni
  have e1 : (closeStep i p rf).1 = rf.1.pushExprs ([.close rf.2.map i p] ++ ENode.close rf.2.node i p :: []) := rfl
  have e2 : (closeStep i p rf).2.node = rf.1.exprs.length + [ENode.close rf.2.map i p].length := rfl
  have hL : L rf.2.node = some ([], c1 ++ [Item.node p false, Item.node v false] ++ d2) := by
    rw [hA _ (by rw [e1]; simp [Record.pushExprs_length]; omega), e1, exprLegs_pushExprs_lt K _ _ hj, hlg]
  set ws := rf.1.program
  have hB := backward_of_leaves ws hP
  have hpr : (closeStep i p rf).1.program = ws := by rw [e1]; exact Record.pushExprs_program _ _
  have hod : OneLetter ws ([Item.node p false, Item.node v false] ++ d2) := fun it h => ho it (by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr h)))
    · exact List.mem_append.mpr (.inr h))
  have hod1 : OneLetter ws [Item.node p false, Item.node v false] := fun it h => ho it (by simp at h ⊢; tauto)
  have hld1 : [Item.node p false, Item.node v false].length = 2 * (ws.word p).length := by
    rw [← length_itemsWord_ones _ _ hod1, hd1, List.length_append, length_dualWord']; ring
  have hc : splitItems ws i (c1 ++ [Item.node p false, Item.node v false] ++ d2) =
      some (c1, [Item.node p false, Item.node v false] ++ d2) := by
    rw [splitItems_ones _ i _ ho (by simp; omega), hi, List.append_assoc, List.take_left, List.drop_left]
  have hd : splitItems ws (2 * (ws.word p).length) ([Item.node p false, Item.node v false] ++ d2) =
      some ([Item.node p false, Item.node v false], d2) := by
    rw [splitItems_ones _ _ _ hod (by simp only [List.length_append, List.length_cons, List.length_nil] at hld1 ⊢; omega),
      ← hld1, List.take_left, List.drop_left]
  have hEL : EL Cat K L (closeStep i p rf).1 (closeStep i p rf).2.node =
      some (closeExpr (Cat := Cat) (ws := ws) x p c1 d2) := by
    rw [e1, e2, EL_push_mid]
    exact nodePlus_close K L _ _ rf.2.node i p (by rw [EL_push_lt _ _ hj]; exact hx) hL hc hd
  have hvl : v < ws.length := ho.inProgram (Item.node v false) (by simp)
  have hin1 : ∀ it ∈ c1, it.InProgram ws := fun it h => ho.inProgram it (by simp [h])
  have hin2 : ∀ it ∈ d2, it.InProgram ws := fun it h => ho.inProgram it (by simp [h])
  set A := Cat.ports ws c1
  set B := Cat.ports ws d2
  set u : ℕ × Bool := (Cat.flatAddr ws p, false)
  set v' : ℕ × Bool := (Cat.flatAddr ws v, false)
  set y : ℕ × Bool := (Cat.flatAddr ws p, true)
  have hW : Cat.ports ws (c1 ++ [Item.node p false, Item.node v false] ++ d2) = A ++ [u, v'] ++ B := by
    simp [PlusCatalogue.ports, PlusCatalogue.itemPorts, A, B, u, v']
  have hcl : closeExpr (Cat := Cat) (ws := ws) x p c1 d2 = .comp x (Cat.capStepM ws A y B) := rfl
  have hu : Cat.plen ws u = Cat.plen ws y := by simp only [u, y, plen_flatAddr hp]
  have hvy : Cat.plen ws v' = Cat.plen ws y := by
    simp only [v', y, plen_flatAddr hp, plen_flatAddr hvl, flatLen_of_dual hvw]
  have hM : Cat.pLen ws [u, v'] = 2 * Cat.plen ws y := by
    simp only [PlusCatalogue.pLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  refine ⟨hni', by rw [hpr]; exact hN, fun a b h => hI a b (by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl h)))
    · exact List.mem_append.mpr (.inr h)), _, hEL, ?_, fun q hq hL' => ?_⟩
  · rw [hpr, hcl]
    exact hl.comp (leavesInN_capStepM
      (portInN_ports fun i b h => hI i b (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl h)))))
      (portInN_node (hI p false (by simp)) true)
      (portInN_ports fun i b h => hI i b (List.mem_append.mpr (.inr h))))
  rw [hpr] at hq hL' ⊢
  rw [hcl, chPorts_append]
  have hQ : 0 < Cat.qLen ws (Cat.flatAddr ws q) := by rw [qLen_flatAddr hq]; exact hL'
  set Q := Cat.flatAddr ws q
  have hxs := hs q hq hL'
  rw [hW] at hxs
  rcases hxs with h | ⟨h1, h2⟩
  · by_cases hcase : ProgReach ws p q ∨ ProgReach ws v q
    · right
      refine ⟨.inr hcase, ?_⟩
      have hAB : ∀ w ∈ A ++ B, portOccs (Cat.plusProgram ws) Q w = [] := by
        rw [← chPorts_append]
        exact ports_noReach hP hFR (fun it h => (List.mem_append.mp h).elim (hin1 it) (hin2 it)) hq
          (hseal q hcase)
      by_cases hpq : ProgReach ws p q
      · -- the bend carries the occurrence: everything meets it
        have hqp : q = p := by
          obtain ⟨c0, o0, hc0⟩ := hpl
          exact (progReach_leaf_iff (fun a b h => by rw [hc0] at h; cases h)
            (fun a h => by rw [hc0] at h; cases h)).mp hpq
        subst hqp
        have h00 : ((0 : ℕ), false) ∈ portOccs (Cat.plusProgram ws) Q u := by simp [portOccs, subOcc, Q, u]
        have hk0 := flipK_mem Cat ws h00
        have hdu : dualP u = y := rfl
        rw [hdu] at hk0
        set kd0 := Cat.flipK ws Q u (0, false)
        have huniq : ∀ kd ∈ portOccs (Cat.plusProgram ws) Q y, kd = kd0 :=
          fun kd hk => portOccs_flat_eq hB hP hFC hFR hq hL' q hq true kd kd0 hk hk0
        have hvq : v ≠ q := by intro e; obtain ⟨c0, o0, hc0⟩ := hpl; rw [e] at hv; rw [hv] at hc0; cases hc0
        have hvy' : ∀ kd ∈ portOccs (Cat.plusProgram ws) Q v', kd ∈ portOccs (Cat.plusProgram ws) Q y := by
          intro kd hk
          have e := (hFC ws hB v hvl q hq).2.1 q hv
          rw [e, if_neg hvq, List.nil_append] at hk
          exact hk
        refine chOne_close hQ h hAB (capBlock (Cat := Cat) (ws := ws) x A kd0) ?_ ?_
        · rintro L w R kd TB ht ⟨L', R', hLe, hMe⟩
          rcases two_split hMe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp only [List.append_nil] at hLe
            subst hLe
            have hk := ht.2.1
            have hk' := flipK_mem Cat ws hk
            rw [hdu] at hk'
            have st := close_cap_first (B := B) (M := [u, v']) (R' := [v']) hu rfl hM ht hk' (by
              intro p' hp'
              have hle := occ_le Cat ws hk
              rw [← hu]
              obtain ⟨k1, k2⟩ := kd
              simp only [PlusCatalogue.occPos, PlusCatalogue.flipK] at hle ⊢
              cases k2 <;> simp <;> omega)
            rw [huniq _ hk'] at st
            exact Relation.EqvGen.rel _ _ ⟨ht.2.2.1.comp_left, occAtO_capBlock' hk0, st⟩
          · subst hLe
            have hk' := hvy' kd ht.2.1
            have st := close_cap_second (B := B) hu hvy rfl ht hk'
            rw [huniq _ hk'] at st
            exact Relation.EqvGen.rel _ _ ⟨ht.2.2.1.comp_left, occAtO_capBlock' hk0, st⟩
        · intro kd hk
          rw [huniq kd hk]
          exact Relation.EqvGen.refl _
      · -- only the dual carries the node: the one occurrence at its place
        have hy0 : portOccs (Cat.plusProgram ws) Q y = [] := portOccs_noReach hP hFR hp hq hpq true
        have hu0 : portOccs (Cat.plusProgram ws) Q u = [] := portOccs_noReach hP hFR hp hq hpq false
        by_cases hex : ∃ L w R kd TB, TgtBlockAt (Cat := Cat) (ws := ws) x (A ++ [u, v'] ++ B) Q TB L w R kd ∧
            (∃ L' R', L = A ++ L' ∧ [u, v'] = L' ++ w :: R')
        · obtain ⟨L₀, w₀, R₀, kd₀, TB₀, ht₀, L₀', R₀', hL₀, hM₀⟩ := hex
          have pos : ∀ {L w R kd TB}, TgtBlockAt (Cat := Cat) (ws := ws) x (A ++ [u, v'] ++ B) Q TB L w R kd →
              (∃ L' R', L = A ++ L' ∧ [u, v'] = L' ++ w :: R') → L = A ++ [u] ∧ w = v' := by
            rintro L w R kd TB ht ⟨L', R', hLe, hMe⟩
            rcases two_split hMe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have := ht.2.1; rw [hu0] at this; simp at this
            · exact ⟨hLe, rfl⟩
          obtain ⟨hL0, hw0⟩ := pos ht₀ ⟨L₀', R₀', hL₀, hM₀⟩
          refine chOne_close hQ h hAB TB₀ ?_ (fun kd hk => by rw [hy0] at hk; simp at hk)
          intro L w R kd TB ht hm
          obtain ⟨hL1, hw1⟩ := pos ht hm
          subst hL1 hw1
          subst hL0 hw0
          have hkk : kd = kd₀ := portOccs_flat_eq hB hP hFC hFR hq hL' v hvl false kd kd₀ ht.2.1 ht₀.2.1
          subst hkk
          have e0 := ht.2.2.2 0 hQ
          have e0' := ht₀.2.2.2 0 hQ
          rw [e0] at e0'
          have hleaf : TB.leaf = TB₀.leaf := by
            have := congrArg Prod.fst (Option.some.inj e0')
            simpa [blockLetter] using this
          have := hl.occ_eq hB hP hFC hFR hN hq hL' ht.2.2.1 ht₀.2.2.1 hleaf
          rw [this]
          exact Relation.EqvGen.refl _
        · refine chOne_close hQ h hAB ⟨0, 0, 0, false⟩ (fun L w R kd TB ht hm => absurd ⟨L, w, R, kd, TB, ht, hm⟩ hex)
            (fun kd hk => by rw [hy0] at hk; simp at hk)
    · left
      push_neg at hcase
      have hu0 : ∀ b, portOccs (Cat.plusProgram ws) Q (Cat.flatAddr ws p, b) = [] :=
        portOccs_noReach hP hFR hp hq hcase.1
      have hv0 : portOccs (Cat.plusProgram ws) Q v' = [] := portOccs_noReach hP hFR hvl hq hcase.2 false
      refine chTgt_close hQ hM h (noTgt_closed fun w hw => ?_) (hu0 true)
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hu0 false
      · exact hv0
  · right
    refine ⟨.inl h1, chOne_close_keep hQ h2 ?_ (portOccs_noReach hP hFR hp hq (hS q h1).2 true)⟩
    rw [← chPorts_append]
    exact ports_noReach hP hFR (fun it h => (List.mem_append.mp h).elim (hin1 it) (hin2 it)) hq (hS q h1).1

/-- **The closing of a juxtaposition with the cup of a dual `p'` of the leaf `p`, at the junction.** -/
theorem closeCup_ch (f₁ : BVForm) (i p : ℕ) {rf : Record × BVForm} {l₀ : List Item} {p' : ℕ} {N₁ S₁ : ℕ → Prop}
    (h₁ : ChIs Cat K L rf.1 f₁.node (l₀ ++ [Item.node p false]) N₁ S₁) (h₂ : CupIs Cat K L rf.1 rf.2.node p')
    (hA : Agree K L (closeStep i p (juxtStep banks base₀ ops f₁ rf)).1) (hi : i = l₀.length)
    (hp : p < rf.1.program.length)
    (hP : ProgramOfLeaves rf.1.program) (hFC : Cat.FlatCat) (hFR : Cat.FlatReach)
    (hv : rf.1.program.getD p' .empty = .dual p)
    (hvw : rf.1.program.word p' = WordNode.dualWord (rf.1.program.word p))
    (hd1 : itemsWord rf.1.program [Item.node p false, Item.node p' false] =
      rf.1.program.word p ++ WordNode.dualWord (rf.1.program.word p))
    (hS : ∀ q, S₁ q → (∀ a c, Item.node a c ∈ l₀ → ¬ ProgReach rf.1.program a q) ∧
      ¬ ProgReach rf.1.program p q ∧ ¬ ProgReach rf.1.program p' q) :
    ChIs Cat K L (closeStep i p (juxtStep banks base₀ ops f₁ rf)).1
      (closeStep i p (juxtStep banks base₀ ops f₁ rf)).2.node (l₀ ++ [Item.node p' true])
      (fun a => N₁ a ∨ a = p') S₁ := by
  have hc₁ := h₁
  obtain ⟨hn₁, hN₁, hI₁, x, hx, hl, hs⟩ := h₁
  have hj := juxtCup_is banks base₀ ops f₁ hn₁ h₂
  have hni' := closeCup_is i p hj hA hi (by
    rw [(juxtStep_eq banks base₀ ops f₁ rf).1, Record.pushExprs_program]; exact hp) (by
    rw [(juxtStep_eq banks base₀ ops f₁ rf).1, Record.pushExprs_program]; exact hd1)
  set ws := rf.1.program
  have hB := backward_of_leaves ws hP
  set J := juxtStep banks base₀ ops f₁ rf
  have hpw₁ : J.1.program = ws := by
    rw [(juxtStep_eq banks base₀ ops f₁ rf).1]; exact Record.pushExprs_program _ _
  have hEw : EL Cat K L J.1 J.2.node = some (.tensor x (.cup (Cat.flatAddr ws p', false))) := by
    obtain ⟨e1, e2⟩ := juxtStep_eq banks base₀ ops f₁ rf
    rw [e1, e2, EL_push_mid]
    exact nodePlus_juxt K L _ _ _ _ (by rw [EL_push_lt _ _ hn₁.1]; exact hx)
      (by rw [EL_push_lt _ _ h₂.1]; exact h₂.2.2.2.2)
  obtain ⟨hj', hlj, ho, hp', hw', -⟩ := hj
  have e1 : (closeStep i p J).1 = J.1.pushExprs ([.close J.2.map i p] ++ ENode.close J.2.node i p :: []) := rfl
  have e2 : (closeStep i p J).2.node = J.1.exprs.length + [ENode.close J.2.map i p].length := rfl
  have hpr : (closeStep i p J).1.program = ws := by rw [e1, Record.pushExprs_program]; exact hpw₁
  rw [hpw₁] at ho hp' hw'
  have hall : OneLetter ws (l₀ ++ [Item.node p false] ++ [Item.node p' false, Item.node p' true]) := by
    intro j hjm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hjm
    rcases hjm with (hjm | hjm) | hjm | hjm
    · exact ho j (by simp [hjm])
    · subst hjm; exact ho _ (by simp)
    · subst hjm; simpa [Item.word] using hw'
    · subst hjm; simpa [Item.word, WordNode.dualWord] using hw'
  have hwp : (ws.word p).length = 1 := by
    have := ho (Item.node p false) (by simp); simpa [Item.word] using this
  have hcs : splitItems ws i (l₀ ++ [Item.node p false] ++ [Item.node p' false, Item.node p' true]) =
      some (l₀, [Item.node p false, Item.node p' false, Item.node p' true]) := by
    rw [splitItems_ones _ i _ hall (by simp; omega), hi]; simp
  have hds : splitItems ws (2 * (ws.word p).length) [Item.node p false, Item.node p' false, Item.node p' true] =
      some ([Item.node p false, Item.node p' false], [Item.node p' true]) := by
    rw [splitItems_ones _ _ _ (fun j hj => hall j (by simp at hj ⊢; tauto)) (by simp; omega), hwp]; rfl
  have hL : L J.2.node = some ([], l₀ ++ [Item.node p false] ++ [Item.node p' false, Item.node p' true]) := by
    rw [hA _ (by rw [e1]; simp [Record.pushExprs_length]; omega), e1, exprLegs_pushExprs_lt K _ _ hj', hlj]
  have hEL : EL Cat K L (closeStep i p J).1 (closeStep i p J).2.node =
      some (closeExpr (Cat := Cat) (ws := ws) (.tensor x (.cup (Cat.flatAddr ws p', false))) p l₀
        [Item.node p' true]) := by
    rw [e1, e2, EL_push_mid, hpw₁]
    exact nodePlus_close K L _ _ J.2.node i p (by rw [EL_push_lt _ _ hj']; exact hEw) hL hcs hds
  have hin0 : ∀ it ∈ l₀, it.InProgram ws := fun it h => ho.inProgram it (by simp [h])
  have hp'l : p' < ws.length := hp'
  set A := Cat.ports ws l₀
  set w' : ℕ × Bool := (Cat.flatAddr ws p', false)
  set u : ℕ × Bool := (Cat.flatAddr ws p, false)
  have hcl : closeExpr (Cat := Cat) (ws := ws) (.tensor x (.cup w')) p l₀ [Item.node p' true] =
      .comp (.tensor x (.cup w')) (Cat.capStepM ws A (u.1, true) [dualP w']) := rfl
  have hports : Cat.ports ws (l₀ ++ [Item.node p' true]) = A ++ [dualP w'] := by
    simp [PlusCatalogue.ports, PlusCatalogue.itemPorts, A, w', dualP]
  have hportsx : Cat.ports ws (l₀ ++ [Item.node p false]) = A ++ [u] := by
    simp [PlusCatalogue.ports, PlusCatalogue.itemPorts, A, u]
  refine ⟨hni', by rw [hpr]; rintro a (h | rfl); exacts [hN₁ a h, hp'l], fun a b h => by
    rcases List.mem_append.mp h with h | h
    · exact .inl (hI₁ a b (List.mem_append.mpr (.inl h)))
    · simp only [List.mem_singleton, Item.node.injEq] at h; exact .inr h.1, _, hEL, ?_, fun q hq hL' => ?_⟩
  · rw [hpr, hcl]
    refine ((hl.mono fun a h => .inl h).tensor (leavesInN_cup (portInN_node (Or.inr rfl) false))).comp
      (leavesInN_capStepM (portInN_ports fun i b h => .inl (hI₁ i b (by simp [h])))
        (portInN_node (.inl (hI₁ p false (by simp))) true) ?_)
    intro w hw
    simp only [List.mem_singleton] at hw
    subst hw
    exact portInN_node (Or.inr rfl) true
  rw [hpr] at hq hL' ⊢
  rw [hcl, hports]
  have hQ : 0 < Cat.qLen ws (Cat.flatAddr ws q) := by rw [qLen_flatAddr hq]; exact hL'
  have hxs := hs q hq hL'
  rw [hportsx] at hxs
  rcases hxs with h | ⟨h1, h2⟩
  · left
    have hlen := (hc₁.state hx).2
    rw [hportsx] at hlen
    refine chTgt_closeCup hQ hlen (by simp only [u, plen_flatAddr hp]) (by
      simp only [w', u, plen_flatAddr hp, plen_flatAddr hp'l, flatLen_of_dual hvw]) rfl ?_ h
    intro kd hk
    have hpq : p' ≠ q := by
      intro e
      have hr : ProgReach ws p q := by
        by_contra hr
        rw [portOccs_noReach hP hFR hp hq hr true] at hk; simp at hk
      have h1 := progReach_le hB hr hp
      have h2 : p < p' := by
        have := hB p' hp'l
        rw [List.getD_eq_getElem _ _ hp'l] at hv
        rw [hv] at this; exact this
      omega
    have e := (hFC ws hB p' hp'l q hq).2.1 p hv
    show kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p', false)
    rw [e, if_neg hpq, List.nil_append]
    exact hk
  · right
    refine ⟨h1, chOne_close_keep hQ (chOne_tensor_left h2 ?_) ?_
      (portOccs_noReach hP hFR hp hq (hS q h1).2.1 true)⟩
    · exact fun Bk hBk => noOcc_leaf (d := .cup w') rfl rfl
        (portOccs_noReach hP hFR hp'l hq (hS q h1).2.2 false) Bk hBk
    · intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact ports_noReach hP hFR hin0 hq (hS q h1).1 w hw
      · simp only [List.mem_singleton] at hw
        subst hw
        exact portOccs_noReach hP hFR hp'l hq (hS q h1).2.2 true

end Steps

end SymPlGH.Paper.Section14Record

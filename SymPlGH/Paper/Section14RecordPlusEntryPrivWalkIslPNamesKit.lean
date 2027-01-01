module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslPNamed
public import SymPlGH.Paper.Section14RecordPlusEvalKit
public import SymPlGH.Paper.Section14RecordPlusCloseNodes
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsLocals

/-!
# The island premises of the walk of an entry of `D⁺` at the kit (Lemma 14.43)

The ports of the port lists of an island core are the ports of the letters of the strand and of its dual, of the
letters of the words of its listed readouts, and the nodes of the ports of its strips
(`islandPortLists_islPortOf`); at the kit the ports of the strips of a detached tree are ports of flattened nodes of
the program of the record, or the empty word (`detachedP_ports_nodePort`). So at the kit, the record having old flattened words, every port of every island
core of the evaluation carries a word on the names of the route (`kitIsland_named`), and the island premises of the
walk hold at the evaluation expression on every program extending its program (`kit_evalWithG_islandForms`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

section Lists

variable (leafP : Letter → ℕ × Bool) (A : Letter) (Zw : ℕ → Word)

/-- A port of a port list of the recursion of a tree. -/
def IslPortOf (g : GPTree) (p : ℕ × Bool) : Prop :=
  (∃ a, p = leafP a ∧ (a = (A.1, !A.2) ∨ a = A ∨ ∃ d ∈ g.decs, a ∈ Zw d)) ∨ ∃ y ∈ g.ports, p.1 = y.1

variable {leafP A Zw}

theorem IslPortOf.mono {g g' : GPTree} {p : ℕ × Bool} (h : IslPortOf leafP A Zw g p)
    (hd : ∀ d ∈ g.decs, d ∈ g'.decs) (hp : ∀ y ∈ g.ports, y ∈ g'.ports) : IslPortOf leafP A Zw g' p := by
  rcases h with ⟨a, rfl, ha⟩ | ⟨y, hy, hpy⟩
  · refine Or.inl ⟨a, rfl, ?_⟩
    rcases ha with ha | ha | ⟨d, hd', ha⟩
    · exact Or.inl ha
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr ⟨d, hd d hd', ha⟩)
  · exact Or.inr ⟨y, hp y hy, hpy⟩

theorem islPortOf_leg {g : GPTree} {p : ℕ × Bool} (h : p ∈ legPorts leafP A) : IslPortOf leafP A Zw g p := by
  simp only [legPorts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact Or.inl ⟨_, rfl, Or.inl rfl⟩
  · exact Or.inl ⟨_, rfl, Or.inl rfl⟩
  · exact Or.inl ⟨_, rfl, Or.inr (Or.inl rfl)⟩

/-- **The ports of the port lists of the recursion of a tree.** -/
theorem islandLists_islPortOf : ∀ (g : GPTree) (ξ : List (ℕ × Bool)), ξ ∈ islandLists leafP A Zw g →
    ∀ p ∈ ξ, IslPortOf leafP A Zw g p
  | .unit, _, h, _, _ => by simp [islandLists] at h
  | .prod a b, ξ, h, p, hp => by
      simp only [islandLists, List.mem_append] at h
      rcases h with h | h
      · exact (islandLists_islPortOf a ξ h p hp).mono (fun d hd => by simp [GPTree.decs, hd])
          (fun y hy => by simp [GPTree.ports, hy])
      · exact (islandLists_islPortOf b ξ h p hp).mono (fun d hd => by simp [GPTree.decs, hd])
          (fun y hy => by simp [GPTree.ports, hy])
  | .strip y c, ξ, h, p, hp => by
      simp only [islandLists, List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at h
      rcases h with rfl | rfl | rfl | h
      · simp only [List.mem_singleton] at hp
        exact Or.inr ⟨y, by simp [GPTree.ports], by rw [hp]⟩
      · simp only [List.mem_singleton] at hp
        exact Or.inr ⟨y, by simp [GPTree.ports], by rw [hp]⟩
      · simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | hp | rfl
        · exact Or.inr ⟨p, by simp [GPTree.ports], rfl⟩
        · exact islPortOf_leg hp
        · exact Or.inr ⟨y, by simp [GPTree.ports], rfl⟩
      · exact (islandLists_islPortOf c ξ h p hp).mono (fun d hd => by simpa [GPTree.decs] using hd)
          (fun y' hy => by simp [GPTree.ports, hy])
  | .dec k, ξ, h, p, hp => by
      simp only [islandLists, List.mem_cons, List.not_mem_nil, or_false] at h
      have hw : ∀ p ∈ wordPorts leafP (Zw k), IslPortOf leafP A Zw (.dec k) p := by
        intro p hp
        simp only [wordPorts, List.mem_map] at hp
        obtain ⟨a, ha, rfl⟩ := hp
        exact Or.inl ⟨a, rfl, Or.inr (Or.inr ⟨k, by simp [GPTree.decs], ha⟩)⟩
      rcases h with rfl | rfl
      · exact hw p hp
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | hp | rfl
        · exact Or.inl ⟨_, rfl, Or.inl rfl⟩
        · exact hw p hp
        · exact Or.inl ⟨_, rfl, Or.inr (Or.inl rfl)⟩

/-- **The ports of the port lists of an island core.** -/
theorem islandPortLists_islPortOf (g : GPTree) (ξ : List (ℕ × Bool)) (h : ξ ∈ islandPortLists leafP A Zw g) :
    ∀ p ∈ ξ, IslPortOf leafP A Zw g p := by
  simp only [islandPortLists, List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at h
  rcases h with rfl | rfl | rfl | h
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inl ⟨_, rfl, Or.inl rfl⟩
    · exact Or.inl ⟨_, rfl, Or.inr (Or.inl rfl)⟩
  · exact fun p hp => islPortOf_leg hp
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp <;> exact islPortOf_leg hp
  · exact islandLists_islPortOf g ξ h

end Lists

section Ports

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

mutual
/-- **The ports of the strips of a detached tree are ports of flattened nodes or the empty word.** -/
theorem detachedP_ports_nodePort : ∀ (t : RTree), ∀ y ∈ (Cat.detachedP ws t).ports, ∃ p b, y = Cat.nodePort ws p b
  | .equality cs, y, hy => detachedPF_ports_nodePort cs .unit (by simp [GPTree.ports]) y hy
  | .crossing _ p inv c, y, hy => by
      simp only [PlusCatalogue.detachedP, GPTree.ports, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨p, !inv, rfl⟩
      · exact detachedP_ports_nodePort c y hy
  | .readout _ k p d, y, hy => by
      simp only [PlusCatalogue.detachedP, PlusCatalogue.readoutP, ports_foldr_strip, List.mem_map] at hy
      obtain ⟨x, -, rfl⟩ := hy
      exact ⟨x, true, rfl⟩
  | .corner _, y, hy => by simp [PlusCatalogue.detachedP, GPTree.ports] at hy

theorem detachedPF_ports_nodePort : ∀ (cs : RForest) (acc : GPTree),
    (∀ y ∈ acc.ports, ∃ p b, y = Cat.nodePort ws p b) →
    ∀ y ∈ (Cat.detachedPF ws cs acc).ports, ∃ p b, y = Cat.nodePort ws p b
  | .nil, acc, h, y, hy => h y hy
  | .cons t rest, acc, h, y, hy => by
      refine detachedPF_ports_nodePort rest _ ?_ y hy
      intro z hz
      simp only [GPTree.ports, List.mem_append] at hz
      rcases hz with hz | hz
      · exact detachedP_ports_nodePort t z hz
      · exact h z hz
end

end Ports

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B) (K : RecordKit)

set_option hygiene false in
local notation "𝐂𝐚𝐭" => plusCatalogue X B V
set_option hygiene false in
local notation "𝐄𝐯" => kitEvalData X B V
set_option hygiene false in
local notation "𝐍" => (routeKeyData X (routeTyping X)).names

/-- A letter of the catalogue has a name of the route. -/
theorem kitLetter_name {a : Letter} (ha : a ∈ (𝐂𝐚𝐭).letters) : a.1 ∈ 𝐍 := mem_nameLetters.mp ha

/-- A letter of the strings of the wires has a name of the route. -/
theorem kitWire_name (c : ℕ) {a : Letter} (ha : a ∈ B.wl c) : a.1 ∈ 𝐍 :=
  routeNames_old X (routeTyping X) _ (B.old c a ha)

/-- A leaf of a letter of the catalogue is a node of the program of `D⁺` reading the letter. -/
theorem kitLeaf_named (ws : WordProgram) {a : Letter} (ha : a ∈ (𝐂𝐚𝐭).letters) :
    ((𝐄𝐯).leafP ws a).1 < ((𝐂𝐚𝐭).plusProgram ws).length ∧
      ∀ x ∈ ((𝐂𝐚𝐭).plusProgram ws).word ((𝐄𝐯).leafP ws a).1, x.1 ∈ 𝐍 := by
  have h1 := (𝐂𝐚𝐭).leafAddr_lt ws a ha
  have h2 := (𝐂𝐚𝐭).le_length_plusProgram ws
  refine ⟨by show (𝐂𝐚𝐭).leafAddr ws a < _; omega, fun x hx => ?_⟩
  change x ∈ ((𝐂𝐚𝐭).plusProgram ws).word ((𝐂𝐚𝐭).leafAddr ws a) at hx
  rw [(𝐂𝐚𝐭).word_leafAddr ws a ha, List.mem_singleton] at hx
  subst hx
  exact kitLetter_name X B V ha

/-- A port of a node of the program of the record carries a word on the names, the record having old flattened
words. -/
theorem kitNodePort_named (ws : WordProgram) (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 ws) (p : ℕ) (b : Bool) :
    ((𝐂𝐚𝐭).nodePort ws p b).1 < ((𝐂𝐚𝐭).plusProgram ws).length ∧
      ∀ x ∈ ((𝐂𝐚𝐭).plusProgram ws).word ((𝐂𝐚𝐭).nodePort ws p b).1, x.1 ∈ 𝐍 := by
  refine ⟨(𝐂𝐚𝐭).nodePort_lt ws p b, fun x hx => ?_⟩
  unfold PlusCatalogue.nodePort at hx
  split_ifs at hx with hp
  · have hok := (PlusCatalogue.portOK_flatAddr hold p hp false).2
    simp only [portWordAt, Bool.false_eq_true, ite_false] at hok
    exact routeNames_old X (routeTyping X) _ (hok x hx)
  · rw [(𝐂𝐚𝐭).word_emptyAddr ws] at hx
    cases hx

/-- **Every port of the island core of a detached node of the evaluation at the kit carries a word on the names of
the route**, on a program extending the program of the evaluation, the record having old flattened
words. -/
theorem kitIsland_named (r : Record) (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program) (ws : WordProgram)
    (hws : ∃ m, ws = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m) :
    ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree) (core : CExpr (plusDataKit X B V).R.signature),
      r.exprs[i]? = some (.detached t w) → evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg →
      islandCore (islandPortsAt ((𝐄𝐯).leafP r.program) ((𝐂𝐚𝐭).colourLetter sg.1 false) ((𝐄𝐯).decZ sg.1)
        (evalBase 𝐂𝐚𝐭 𝐄𝐯 K r i) sg.2.2 ((𝐂𝐚𝐭).emptyAddr r.program, false) ((𝐄𝐯).labCl sg.1 sg.2.1)
        ((𝐄𝐯).labCu sg.1) ((𝐄𝐯).labDp sg.1) ((𝐄𝐯).labSl sg.1) ((𝐄𝐯).labDl sg.1) ((𝐄𝐯).decs sg.1))
        ((𝐄𝐯).bankP r.program sg.2.1)
        (sg.2.2.toG ((𝐂𝐚𝐭).plusProgram r.program).word ((𝐄𝐯).decL sg.1) ((𝐄𝐯).decZ sg.1)) =
          some core → core.AddrsIn (NamedW 𝐍 ws) := by
  intro i t w sg core hi hsg hcr
  have hg : sg.2.2 = (𝐂𝐚𝐭).detachedP r.program t := by
    unfold evalDetached at hsg
    split at hsg
    · cases hsg; rfl
    · cases hsg
  have hcol : (𝐂𝐚𝐭).colourLetter sg.1 false = (𝐂𝐚𝐭).colour sg.1 := by
    simp [PlusCatalogue.colourLetter]
  refine evalIsland_named 𝐂𝐚𝐭 𝐄𝐯 K r 𝐍 ws hws hi hsg ?_ ?_ ?_ hcr
  · intro ξ hξ p hp
    rcases islandPortLists_islPortOf _ ξ hξ p hp with ⟨a, rfl, ha⟩ | ⟨y, hy, hpy⟩
    · refine kitLeaf_named X B V r.program ?_
      rcases ha with rfl | rfl | ⟨d, -, ha⟩
      · rw [hcol]; exact ((𝐂𝐚𝐭).colour_mem sg.1).2
      · rw [hcol]; exact ((𝐂𝐚𝐭).colour_mem sg.1).1
      · exact mem_nameLetters.mpr (kitWire_name X B _ ha)
    · rw [hg] at hy
      obtain ⟨p', b, rfl⟩ := detachedP_ports_nodePort 𝐂𝐚𝐭 r.program t y hy
      rw [hpy]
      exact kitNodePort_named X B V r.program hold p' b
  · refine kitLeaf_named X B V r.program (mem_nameLetters.mpr ?_)
    cases hw : B.wl sg.2.1 with
    | nil =>
        show (0 : ℕ) ∈ 𝐍
        exact routeNames_old X (routeTyping X) _ (List.mem_range.mpr (routeOldLetters_pos X))
    | cons a rest =>
        show a.1 ∈ 𝐍
        exact kitWire_name X B sg.2.1 (by rw [hw]; exact List.mem_cons_self ..)
  · have h1 := (𝐂𝐚𝐭).n0_lt_n1' r.program
    have h2 := (𝐂𝐚𝐭).le_length_plusProgram r.program
    refine ⟨by simp only [PlusCatalogue.emptyAddr, PlusCatalogue.n0] at h1 ⊢; omega, fun x hx => ?_⟩
    rw [(𝐂𝐚𝐭).word_emptyAddr r.program] at hx
    cases hx

set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel

/-- **The island premises of the walk of an entry of `D⁺` at the evaluation expression at the kit** (Lemma 14.43): `evalWithG_islandForms` at the catalogue and the data of the evaluation of the kit, the classes
of the labels of the island cores of the route, on a program extending the program of the evaluation, the record
covered with old flattened words. -/
theorem kit_evalWithG_islandForms (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (sel starts : ℕ → ℕ → ℕ → Bool) (ws : WordProgram) (hws : ∃ m, ws = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m) :
    (∀ f g q v, EvenProg.SubAt (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r).2 0 0
        (.comp f g) q v → isLocalC (coreCloseL 𝐤) (coreLocalL 𝐤) f = true → ∀ t ∈ f.tokens, TokNamed 𝐍 ws t) ∧
      (∀ s q v, EvenProg.SubAt (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r).2 0 0 s q v →
        isLeafC (coreLeafL 𝐤) s = true → ∀ t ∈ s.tokens, TokNamed 𝐍 ws t) ∧
      (∀ s q v, EvenProg.SubAt (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r).2 0 0 s q v →
        isLeafC (coreLeafL 𝐤) s = true → LeafTie ws s) ∧
      (∀ f w₁ C w₂ q v, EvenProg.SubAt (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r).2 0 0
          (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v →
        isStripC (coreStripL 𝐤) (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
        ∀ t ∈ f.tokens, TokNamed 𝐍 ws t) ∧
      (∀ f g q v, EvenProg.SubAt (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r).2 0 0
          (.comp f g) q v → isIslandC (coreCloseL 𝐤) (.comp f g) = true →
        ProbeForm (isLocalC (coreCloseL 𝐤) (coreLocalL 𝐤)) (isStripC (coreStripL 𝐤)) (isLeafC (coreLeafL 𝐤))
          (.comp f g)) := by
  have htr : (𝐤) (𝐂𝐚𝐭).transLabel = none := plusTrLabel_coreOf X
  have hbanks : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → sg.2.1 ∈ V.banks sg.1 := by
    intro i t w sg hi hsg
    obtain ⟨m, hm, hinc, -⟩ := hcov _ (List.mem_of_getElem? hi)
    simp only [evalDetached, hm, Option.some.injEq] at hsg
    subst hsg
    change m.1 ∈ V.banks ((𝐂𝐚𝐭).side m)
    obtain ⟨kincl, hk⟩ := Option.isSome_iff_exists.mp hinc
    by_contra hb
    have h0 : (if m.1 ∈ V.banks ((𝐂𝐚𝐭).side m) then keyAt X (routeTyping X) (kitExtra X B V)
        (if m.2 then closureKeyU X B V ((𝐂𝐚𝐭).side m) m.1 false else closureKey X B V ((𝐂𝐚𝐭).side m) m.1 false)
        (flatLetter B.wl m) [colourAt X (routeTyping X) ((𝐂𝐚𝐭).side m) true, kitColour X ((𝐂𝐚𝐭).side m)]
        else none) = some kincl := hk
    rw [if_neg hb] at h0
    cases h0
  refine evalWithG_islandForms 𝐂𝐚𝐭 𝐄𝐯 K r hcov sel starts 𝐍 ws (coreCloseL 𝐤) (coreLocalL 𝐤) (coreStripL 𝐤)
    (coreLeafL 𝐤) (coreStrip_disj _)
    (fun i t w sg hi hsg => kitCloseLabel_closeL X B V sg.1 (hbanks i t w sg hi hsg))
    (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s => ?_) ?_ (kitIsland_named X B V K r hold ws hws)
  · show coreLocalL (𝐤) (coreLabel (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel (.cu s))
      = true
    unfold coreLocalL
    rw [routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])]
  · show coreLocalL (𝐤) (coreLabel (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel (.dp s))
      = true
    unfold coreLocalL
    rw [routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])]
  · show coreStripL (𝐤) (coreLabel (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel (.sl s))
      = true
    unfold coreStripL
    rw [routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])]
  · show coreLeafL (𝐤) (coreLabel (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel (.dl s))
      = true
    unfold coreLeafL
    rw [routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])]
  · simp only [coreCloseL, coreLocalL, coreStripL, coreLeafL, htr, and_self]

end Kit

end SymPlGH.Paper.Section14Record

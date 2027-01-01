module

public import SymPlGH.Paper.Section14PlusDiscLeavesKeyed
public import SymPlGH.Paper.Section14DiscLinkedRot
public import SymPlGH.Paper.Section14RecordPlusRotLettersKit
public import SymPlGH.Paper.Section14RecordPlusEntryLive
public import SymPlGH.Paper.Section14MovingNamesRun

/-!
# The readers and selections of the disc of the root read no colour (Lemma 14.36, with Lemma 14.43)

Every local tensor of a record has on its legs letters of the wire types and colour letters
(`legWords_letters`), and the targets of a local tensor that carries no wire across are letters of the wire types
(`fwdNode_tgt_wl`). At the legs of the discs a reader stands only at the start of a run, an auxiliary leg, and a
selection only at such a target; at a map of a rotated form a reader stands at the source of an inclusion, a letter of
a wire type. So through the keys of the variables of the term of the disc of the root (`discLeavesKeyed`), every reader
and every letter of a selection of that term is a letter of a wire type (`keyed_reads_wl`), and at the route no
colour of `D⁺` (`plusDiscText_reads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

section Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-! ## The letters of the local tensors -/

mutual
/-- **The local tensors of a tree**: an equality tensor of three legs on the colour, or a listed readout from the
colour to the string of its readout wire. -/
theorem localWords_shape (s : Bool) : ∀ (t : RTree) (j : ℕ), ∀ e ∈ (RTree.localWords Cat s t j).1,
    e.2.1 = [Cat.colourLetter s false] ∧
      (e.2.2 = [Cat.colourLetter s false, Cat.colourLetter s false] ∨ ∃ k, e.2.2 = Cat.wl (Cat.readoutWire s k))
  | .equality cs, j => by rw [RTree.localWords]; exact forest_localWords_shape s cs j
  | .crossing _ _ _ c, j => by rw [RTree.localWords]; exact localWords_shape s c j
  | .readout _ k _ d, j => by
      rw [RTree.localWords]
      intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨rfl, Or.inr ⟨k, rfl⟩⟩
  | .corner _, j => by simp [RTree.localWords]

theorem forest_localWords_shape (s : Bool) : ∀ (cs : RForest) (j : ℕ), ∀ e ∈ (RForest.localWords Cat s cs j).1,
    e.2.1 = [Cat.colourLetter s false] ∧
      (e.2.2 = [Cat.colourLetter s false, Cat.colourLetter s false] ∨ ∃ k, e.2.2 = Cat.wl (Cat.readoutWire s k))
  | .nil, j => by simp [RForest.localWords]
  | .cons t .nil, j => by rw [RForest.localWords]; exact localWords_shape s t j
  | .cons t (.cons t' rest), j => by
      rw [RForest.localWords]
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨rfl, Or.inl rfl⟩
      · rcases List.mem_append.mp he with he | he
        · exact localWords_shape s t _ e he
        · exact forest_localWords_shape s (.cons t' rest) _ e he
end

theorem mem_of_find?_map {β : Type} {L : List (ℕ × β)} {p : ℕ × β → Bool} {b : β}
    (h : (L.find? p).map Prod.snd = some b) : ∃ e ∈ L, e.2 = b := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨e, List.mem_of_find?_eq_some he, rfl⟩

/-- **The letters of a local tensor are letters of the wire types or colour letters.** -/
theorem legWords_letters {i j : ℕ} {u v : Word} (h : Record.legWords Cat K r i j = some (u, v)) :
    ∀ b ∈ u ++ v, (∃ a, b ∈ Cat.wl a) ∨ ∃ s c, b = Cat.colourLetter s c := by
  have hflat : ∀ w : List ℕ, ∀ b ∈ Cat.flatW (legWord r.program w), ∃ a, b ∈ Cat.wl a := fun w b hb => by
    obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp hb
    exact ⟨a, ha⟩
  unfold Record.legWords at h
  split at h
  · split_ifs at h
    cases h
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact Or.inl (hflat _ b hb)
    · exact Or.inl (hflat _ b hb)
  · split_ifs at h
    cases h
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact Or.inl (hflat _ b hb)
    · exact Or.inl (hflat _ b hb)
  · rename_i t w _
    split at h
    · rename_i m hm
      have hcol : ∀ b ∈ [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false],
          (∃ a, b ∈ Cat.wl a) ∨ ∃ s c, b = Cat.colourLetter s c := by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact Or.inr ⟨_, _, rfl⟩
        · exact Or.inr ⟨_, _, rfl⟩
      split_ifs at h
      · cases h
        intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact Or.inl ⟨m, hb⟩
        · exact hcol b hb
      · cases h
        intro b hb
        simp only [List.nil_append, List.mem_singleton] at hb
        exact Or.inr ⟨_, _, hb⟩
      · cases h
        intro b hb
        simp only [List.append_nil] at hb
        exact hcol b hb
      · obtain ⟨e, he, hee⟩ := mem_of_find?_map h
        obtain ⟨h1, h2⟩ := localWords_shape Cat (Cat.side m) t 2 e he
        rw [hee] at h1 h2
        simp only at h1 h2
        subst h1
        intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · simp only [List.mem_singleton] at hb
          exact Or.inr ⟨_, _, hb⟩
        · rcases h2 with rfl | ⟨k, rfl⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl <;> exact Or.inr ⟨_, _, rfl⟩
          · exact Or.inl ⟨_, hb⟩
    · cases h
  · cases h

/-- **The targets of a local tensor that carries no wire across are letters of the wire types.** -/
theorem fwdNode_tgt_wl {i j : ℕ} {u v : Word} (h : Record.legWords Cat K r i j = some (u, v))
    (hf : Record.fwdNode r i j = true) : ∀ b ∈ v, ∃ a, b ∈ Cat.wl a := by
  have hflat : ∀ w : List ℕ, ∀ b ∈ Cat.flatW (legWord r.program w), ∃ a, b ∈ Cat.wl a := fun w b hb => by
    obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp hb
    exact ⟨a, ha⟩
  cases hi : r.exprs.getD i (.cup 0) with
  | detached t w =>
      simp only [Record.fwdNode, hi] at hf
      have hw := h
      unfold Record.legWords at hw
      simp only [hi] at hw
      split at hw
      · rename_i m hm
        obtain ⟨jp, hjp, hjj⟩ := List.any_eq_true.mp hf
        simp only [beq_iff_eq] at hjj
        obtain ⟨k, hk⟩ := mem_localWords_of_readoutLegs Cat [] (Cat.side m) t 2 jp hjp
        have hw' := legWords_of_mem_localWords Cat K r hi hm hk
        simp only [hjj] at hw'
        rw [h] at hw'
        cases hw'
        intro b hb
        exact ⟨_, hb⟩
      · cases hw
  | fixed t s g =>
      unfold Record.legWords at h
      simp only [hi] at h
      split_ifs at h
      cases h
      exact hflat _
  | fixedMap t s g =>
      unfold Record.legWords at h
      simp only [hi] at h
      split_ifs at h
      cases h
      exact hflat _
  | _ => unfold Record.fwdNode at hf; rw [hi] at hf; exact absurd hf (by simp)

/-! ## The variable leaves of the legs of the discs -/

theorem mem_plusVarLeaves_stdLegS {ws : WordProgram} {sel starts : ℕ → ℕ → ℕ → Bool} {i j o : ℕ} {b : Letter}
    {x : CExpr P.R.signature} (hx : x ∈ plusVarLeaves (Cat.stdLegS ws sel starts i j o b)) :
    (sel i j o = true ∧ x = .select [P.X.letterOf b]) ∨
      (sel i j o = false ∧ starts i j o = true ∧ x = .read (P.X.letterOf b)) := by
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg at hx
  split_ifs at hx with h1 h2
  · simp only [plusVarLeaves, List.map_cons, List.map_nil, List.mem_singleton] at hx
    exact Or.inl ⟨h1, hx⟩
  · simp only [plusVarLeaves, List.mem_singleton] at hx
    exact Or.inr ⟨by simpa using h1, h2, hx⟩
  · simp [plusVarLeaves] at hx

/-- **A reader or a selection on a leg of the discs at a local tensor with its words reads a letter of a wire
type.** -/
theorem discLeg_leaf_wl {i j o : ℕ} {u v : Word} {b : Letter} (hw : Record.legWords Cat K r i j = some (u, v))
    (hb : (u ++ v)[o]? = some b) {x : CExpr P.R.signature}
    (hx : x ∈ plusVarLeaves (Record.discLeg Cat K r i j o b)) :
    (x = .select [P.X.letterOf b] ∨ x = .read (P.X.letterOf b)) ∧ ∃ a, b ∈ Cat.wl a := by
  rcases mem_plusVarLeaves_stdLegS Cat hx with ⟨hs, rfl⟩ | ⟨-, hst, rfl⟩
  · refine ⟨Or.inl rfl, ?_⟩
    unfold Record.fwdOut at hs
    rw [hw] at hs
    simp only [Bool.and_eq_true] at hs
    obtain ⟨hf, ho⟩ := hs
    simp only [fwdOutLeg, Bool.and_eq_true, decide_eq_true_eq] at ho
    obtain ⟨⟨hlo, hhi⟩, -⟩ := ho
    have hbv : b ∈ v := by
      rw [List.getElem?_append_right hlo] at hb
      exact List.mem_of_getElem? hb
    exact fwdNode_tgt_wl Cat K r hw hf b hbv
  · refine ⟨Or.inr rfl, ?_⟩
    rw [discStarts_of_legWords Cat K hw o] at hst
    simp only [Record.runStarts, Bool.and_eq_true] at hst
    have haux := hst.2
    unfold Record.legAux Record.legLetter at haux
    rw [hw] at haux
    simp only [Option.bind_some, hb, Bool.not_eq_true'] at haux
    rcases legWords_letters Cat K r hw b (List.mem_of_getElem? hb) with h | ⟨s, c, rfl⟩
    · exact h
    · rw [isColour_colourLetter Cat s c] at haux
      cases haux

/-! ## The readers and selections of a keyed term -/

/-- **A leaf keyed at the legs of the discs reads a letter of a wire type**, at a reader and at a selection of one
letter. -/
theorem keyLeaf_wl {key : PlusVarKey} {x : CExpr P.R.signature}
    (hkl : KeyLeaf Cat K r (Record.discLeg Cat K r) key x) :
    ∀ a, (x = .read a ∨ x = .select [a]) → ∃ b, a = P.X.letterOf b ∧ ∃ a', b ∈ Cat.wl a' := by
  cases key with
  | leg i j o t =>
      obtain ⟨u, v, b, hw, hb, hxb⟩ := hkl
      obtain ⟨hshape, hwl⟩ := discLeg_leaf_wl Cat K r hw hb hxb
      intro a ha
      refine ⟨b, ?_, hwl⟩
      rcases ha with rfl | rfl <;> rcases hshape with h | h <;> cases h <;> rfl
  | occ i j =>
      obtain ⟨k, rfl⟩ := hkl
      intro a ha
      rcases ha with h | h <;> cases h
  | trans i s m' =>
      obtain ⟨b, rfl, hwl⟩ := hkl
      intro a ha
      refine ⟨b, ?_, hwl⟩
      rcases ha with h | h <;> cases h
      rfl
  | transport i =>
      obtain ⟨b, rfl, hwl⟩ := hkl
      intro a ha
      refine ⟨b, ?_, hwl⟩
      rcases ha with h | h <;> cases h
      rfl
  | rot i j o =>
      rcases o with _ | ⟨o, t⟩
      · obtain ⟨k, rfl⟩ := hkl
        intro a ha
        rcases ha with h | h <;> cases h
      · obtain ⟨b, hxb, hwl⟩ := hkl
        intro a ha
        refine ⟨b, ?_, hwl⟩
        rcases mem_plusVarLeaves_stdLegS Cat hxb with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ <;>
          rcases ha with h | h <;> cases h <;> rfl

/-- **The readers and the letters of the selections of a term keyed at the legs of the discs are letters of the wire
types.** -/
theorem keyed_reads_wl {c : CExpr P.R.signature} {ks : List PlusVarKey}
    (hk : Keyed Cat K r (Record.discLeg Cat K r) c ks) :
    (∀ o a, (o, CExpr.read a) ∈ leavesFrom c 0 → ∃ b, a = P.X.letterOf b ∧ ∃ a', b ∈ Cat.wl a') ∧
      (∀ o ls, (o, CExpr.select ls) ∈ leavesFrom c 0 → ∀ a ∈ ls, ∃ b, a = P.X.letterOf b ∧ ∃ a', b ∈ Cat.wl a') := by
  have hleaf : ∀ x ∈ plusVarLeaves c, ∀ a, (x = .read a ∨ x = .select [a]) →
      ∃ b, a = P.X.letterOf b ∧ ∃ a', b ∈ Cat.wl a' := by
    intro x hx
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp hx
    have hlt : m < ks.length := by
      rw [← hk.1]
      exact (List.getElem?_eq_some_iff.mp hm).1
    obtain ⟨key, hkey⟩ : ∃ key, ks[m]? = some key := ⟨ks[m], List.getElem?_eq_getElem hlt⟩
    exact keyLeaf_wl Cat K r (hk.2 m key x hkey hm)
  exact ⟨fun o a h => hleaf _ (read_mem_plusVarLeaves c 0 o a h) a (Or.inl rfl),
    fun o ls h a ha => hleaf _ (select_mem_plusVarLeaves c 0 o ls h a ha) a (Or.inr rfl)⟩

end Generic

/-! ## At the route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Decorations

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The expansion along the disc of the root. -/
local notation "𝐜𝐜" => (flatten 𝐂 r.program (Disc.term (plusKinds 𝐂 r.program) Δ) :)

/-- **The readers and the selections of the expansion along the disc of the root read no colour of `D⁺`** (Lemma 14.36,
with Lemma 14.43): at every record, where the maps of rotated forms are keyed (`RotDiscLeavesOK`). -/
theorem plusDiscText_reads (r : Record) (root : ℕ) {Δ : Disc Letter (Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))}
    (hΔ : Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
    (hrot : RotDiscLeavesOK 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) rotD) :
    (∀ o a, (o, CExpr.read a) ∈ leavesFrom 𝐜𝐜 0 → plusSm X 𝐑 𝐞𝐱 a = false) ∧
      (∀ o ls, (o, CExpr.select ls) ∈ leavesFrom 𝐜𝐜 0 → ∀ a ∈ ls, plusSm X 𝐑 𝐞𝐱 a = false) := by
  obtain ⟨h1, h2⟩ := keyed_reads_wl 𝐂 𝐊 r (discLeavesKeyed 𝐂 𝐊 r rotD root hrot Δ hΔ)
  refine ⟨fun o a h => ?_, fun o ls h a ha => ?_⟩
  · obtain ⟨b, rfl, a', hb⟩ := h1 o a h
    exact plusSm_old X 𝐑 𝐞𝐱 (plusCatalogue_wiresOld X (routeBlocks X) (routeBanks X) a' b hb)
  · obtain ⟨b, rfl, a', hb⟩ := h2 o ls h a ha
    exact plusSm_old X 𝐑 𝐞𝐱 (plusCatalogue_wiresOld X (routeBlocks X) (routeBanks X) a' b hb)

end Route

end SymPlGH.Paper.Section14Record

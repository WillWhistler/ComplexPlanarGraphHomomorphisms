module

public import SymPlGH.Paper.Section14RecordPlusEntryBridgeRecord
public import SymPlGH.Paper.Section14RecordPlusEntryBridgeIslandRoot
public import SymPlGH.Paper.Section14RecordPlusEntryIslandSitesBank
public import SymPlGH.Paper.Section14RecordPlusEntryIslandLive
public import SymPlGH.Paper.Section14RecordPlusEntryDetachedExpands
public import SymPlGH.Paper.Section14RecordPlusEntryDetachedLegs
public import SymPlGH.Paper.Section14RecordPlusEntryPropagationTransfer
public import SymPlGH.Paper.Section14RecordPlusEntryInclusionKit
public import SymPlGH.Paper.Section14RecordPlusEvalLayout
public import SymPlGH.Paper.Section14RecordPlusEntryKitFacts
public import SymPlGH.Paper.Section14RecordPlusEntryKitForced
public import SymPlGH.Paper.Section14RecordPlusEvalTreeProgramKit

/-!
# The detached trees of a record against their island cores at the kit (Section 14.10; Lemma 14.37)

At the kit every covered detached node of a record and its evaluation, the island core after the legs of the bank
wire beside the identity of the empty word, are related entries: both exist, and they match on the island sites with
the bank start at the forced coupons of the kit (`entryGood_detached_kit`), given the match of the rest of the tree
against the rest of its island core.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation
open scoped BigOperators

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

section Generic

variable {n : ℕ} {S : CouponSignature n}

theorem sigma_castST {a a' b b' : List (Fin n)} (h₁ : a = a') (h₂ : b = b') (e : OExpr S a b) :
    (⟨a', b', castTarget h₂ (castSource h₁ e)⟩ : Σ u v, OExpr S u v) = ⟨a, b, e⟩ := by
  subst h₁
  subst h₂
  rfl

/-- **A table whose entry is a coupon expands to the coupon.** -/
theorem expandVars_table_coupon {Xe : CompressedExpansion S} {ws : WordProgram} {l : ℕ} {p q : ℕ × Bool}
    {u v : Word} (hp : portWordAt ws p = u) (hq : portWordAt ws q = v) {k : Fin S.coupons}
    (h₁ : S.input k = u.map Xe.letterOf) (h₂ : S.output k = v.map Xe.letterOf)
    (ht : Xe.table l u v = some (castTarget h₂ (castSource h₁ (Expr.coupon k)))) :
    CExpr.expandVars Xe ws (.table l p q) = some (⟨S.input k, S.output k, Expr.coupon k⟩, []) := by
  subst hp hq
  simp only [CExpr.expandVars, ht, Option.map_some]
  rw [sigma_castST h₁ h₂]

variable {𝕜 : Type} [CommRing 𝕜] (dim : Fin n → ℕ)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)

/-- **An occurrence with identity legs on its target has the value of its coupon**, as a table expanding to the
coupon has. -/
theorem table_value_of_coupon {X Xe : CompressedExpansion S} {ws ws' : WordProgram} {r₂ : CExpr S}
    (h₂ : isIdChain r₂ = true) {k : Fin S.coupons} {l : ℕ} {a b : ℕ × Bool}
    (hT : CExpr.expandVars Xe ws' (.table l a b) = some (⟨S.input k, S.output k, Expr.coupon k⟩, [])) :
    ∀ {u w : List (Fin n)} (E : OExpr S u w) (ps : List ℕ),
      CExpr.expandVars X ws (.comp (.occ k) r₂) = some (⟨u, w, E⟩, ps) →
      ∃ E' : OExpr S u w, CExpr.expandVars Xe ws' (.table l a b) = some (⟨u, w, E'⟩, []) ∧
        Expr.value dim mat E' = Expr.value dim mat E := by
  intro u w E ps hE
  obtain ⟨v₁, v₂, w₁, eo, e₂, po, p₂, heo, he₂, hEq, rfl⟩ := expandVars_comp_inv hE
  obtain ⟨rfl, rfl, hv⟩ := idChain_expand dim mat X ws r₂ h₂ e₂ p₂ he₂
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at heo
  obtain ⟨hh, rfl⟩ := heo
  cases hh
  cases hEq
  refine ⟨Expr.coupon k, hT, ?_⟩
  simp only [Expr.value, eq_of_heq hv, Matrix.one_mul]

end Generic

section PairGen

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (σ : Fin n → H)
  (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
  (Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)
  (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (X Xe : CompressedExpansion S) (ws ws' : WordProgram)
  (isSpecial : CExpr S → CExpr S → Prop)
  (special : CExpr S → CExpr S → List (Option ℕ) × List (Option (Fin d)))

/-- **A composite against a tensor product is good when it matches on its special sites**, the pair not special. -/
theorem pairGood_comp_tensor {f g a b : CExpr S} (hs : ¬ isSpecial (.comp f g) (.tensor a b))
    (h : MatchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' (.comp f g) (.tensor a b)
      (special (.comp f g) (.tensor a b)).1 (special (.comp f g) (.tensor a b)).2) :
    PairGood A dim σ P mat Pi readers Θ code hr X Xe ws ws' isSpecial special (.comp f g) (.tensor a b) := by
  unfold PairGood
  rw [if_neg (by intro h; cases h), if_neg hs]
  exact h

end PairGen

section Ports

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem notBad_tensor (L : ℕ → Prop) (a b : CExpr P.R.signature) : NotBad L (.tensor a b) :=
  fun _ _ _ h => by cases h

theorem leafAddr_lt_plusProgram (a : Letter) : Cat.leafAddr ws a < (Cat.plusProgram ws).length := by
  have h1 : Cat.letters.idxOf a ≤ Cat.letters.length := List.idxOf_le_length
  have h2 := Cat.le_length_plusProgram ws
  unfold PlusCatalogue.leafAddr
  unfold PlusCatalogue.n1 at h2
  omega

theorem portWordAt_append_lt (ws more : WordProgram) (p : ℕ × Bool) (hp : p.1 < ws.length) :
    portWordAt (ws ++ more) p = portWordAt ws p := by
  unfold portWordAt
  rw [word_prefix _ _ _ hp]

theorem emptyAddr_lt_plusProgram : Cat.emptyAddr ws < (Cat.plusProgram ws).length := by
  have h2 := Cat.le_length_plusProgram ws
  unfold PlusCatalogue.emptyAddr
  unfold PlusCatalogue.n1 at h2
  omega

/-- **Every port of an island core of the evaluation is the leaf port of a letter or reads a node of a strip of its
tree.** -/
theorem mem_islandPortLists (A : Letter) (Zw : ℕ → Word) (g : GPTree) :
    ∀ ξ ∈ islandPortLists (fun a => (Cat.leafAddr ws a, false)) A Zw g, ∀ p ∈ ξ,
      (∃ a, p = (Cat.leafAddr ws a, false)) ∨ ∃ y ∈ g.ports, p.1 = y.1 := by
  have hlists : ∀ (g : GPTree), ∀ ξ ∈ islandLists (fun a => (Cat.leafAddr ws a, false)) A Zw g, ∀ p ∈ ξ,
      (∃ a, p = (Cat.leafAddr ws a, false)) ∨ ∃ y ∈ g.ports, p.1 = y.1 := by
    intro g
    induction g with
    | unit => simp [islandLists]
    | prod a b iha ihb =>
        intro ξ hξ p hp
        rcases List.mem_append.mp hξ with h | h
        · rcases iha ξ h p hp with h' | ⟨y, hy, he⟩
          · exact Or.inl h'
          · exact Or.inr ⟨y, by simp [GPTree.ports, hy], he⟩
        · rcases ihb ξ h p hp with h' | ⟨y, hy, he⟩
          · exact Or.inl h'
          · exact Or.inr ⟨y, by simp [GPTree.ports, hy], he⟩
    | strip y c ih =>
        intro ξ hξ p hp
        simp only [islandLists, List.cons_append, List.nil_append, List.mem_cons] at hξ
        rcases hξ with rfl | rfl | rfl | h
        · simp only [List.mem_singleton] at hp
          exact Or.inr ⟨y, by simp [GPTree.ports], by rw [hp]⟩
        · simp only [List.mem_singleton] at hp
          exact Or.inr ⟨y, by simp [GPTree.ports], by rw [hp]⟩
        · simp only [legPorts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | (rfl | rfl | rfl) | rfl
          · exact Or.inr ⟨_, by simp [GPTree.ports], rfl⟩
          · exact Or.inl ⟨_, rfl⟩
          · exact Or.inl ⟨_, rfl⟩
          · exact Or.inl ⟨_, rfl⟩
          · exact Or.inr ⟨y, by simp [GPTree.ports], rfl⟩
        · rcases ih ξ h p hp with h' | ⟨y', hy, he⟩
          · exact Or.inl h'
          · exact Or.inr ⟨y', by simp [GPTree.ports, hy], he⟩
    | dec k =>
        intro ξ hξ p hp
        simp only [islandLists, List.mem_cons, List.not_mem_nil, or_false] at hξ
        rcases hξ with rfl | rfl
        · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp; exact Or.inl ⟨a, rfl⟩
        · simp only [wordPorts, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
            or_false] at hp
          rcases hp with rfl | ⟨a, -, rfl⟩ | rfl <;> exact Or.inl ⟨_, rfl⟩
  intro ξ hξ p hp
  simp only [islandPortLists, List.cons_append, List.nil_append, List.mem_cons] at hξ
  rcases hξ with rfl | rfl | rfl | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact Or.inl ⟨_, rfl⟩
  · simp only [legPorts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact Or.inl ⟨_, rfl⟩
  · simp only [legPorts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> exact Or.inl ⟨_, rfl⟩
  · exact hlists g ξ h p hp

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

set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐁" => routeBlocks X
set_option hygiene false in
local notation "𝐕" => routeBanks X
set_option hygiene false in
local notation "𝐱" => kitExtra X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐑𝐋" => routeLifted (plusTD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)
set_option hygiene false in
local notation "𝐭𝐛𝐥" => plusEvalTableT X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
  (kitIslandTable X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐀" => (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).regAlgebra
  (plusTD_laws X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
set_option hygiene false in
local notation "𝐏" => (routeLifted (plusTD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)).passage
  (plusTD_laws X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
set_option hygiene false in
local notation "𝐌" => routeMat (plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))) 𝐟 𝐜
set_option hygiene false in
local notation "𝚷" => twistedResolution (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  (plusTwist X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))

/-- **A covered detached node of a record and its evaluation are related entries at the kit** (Lemma 14.37): both
exist, and they match on the island sites with the bank start at the forced coupons of the kit, given the match of
the rest of the tree against the rest of its island core. -/
theorem entryGood_detached_kit (K : RecordKit) (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (r : Record) (hb : Backward r.program) (more : WordProgram) (hmore : Record.evalProgram 𝐂 𝐄 K r = 𝐂.plusProgram r.program ++ more)
    (starts : ℕ → ℕ → ℕ → Bool)
    (hS : ∀ i t w o, r.exprs.getD i (.cup 0) = .detached t w → Record.legAux 𝐂 K r i 0 o = false → starts i 0 o = false)
    (Θ : Equiv.Perm (ClassVariant D DL DR C) → ∀ a, Fin (𝐐.readers a) →
      Matrix ((plusTDatum X 𝐑 𝐱).Reg × WordIdx (𝐑𝐋).dim [a]) ((plusTDatum X 𝐑 𝐱).Reg × WordIdx (𝐑𝐋).dim [a])
        (routeLetters X).K.K)
    (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (hrest : ∀ (env : ℕ → Option (CExpr 𝐐.R.signature)) (i : ℕ) (t : RTree) (w : ℕ)
      (incl rest r₁ tcl core : CExpr 𝐐.R.signature),
      r.exprs.getD i (.cup 0) = .detached t w → 𝐂.NodeCovered r.program K (.detached t w) →
      𝐂.nodePlus r.program (𝐂.stdLegS r.program (Record.fwdOut 𝐂 K r) starts) K (r.exprLegs K)
        env i (.detached t w) = some (.comp incl rest) →
      evalIsland 𝐂 𝐄 K (𝐂.stdLegS r.program (Record.fwdOut 𝐂 K r) starts) r i t w =
        some (.tensor (.identity (𝐂.emptyAddr r.program, false)) (.comp r₁ (.comp tcl core))) →
      MatchAt 𝐀 (𝐑𝐋).dim (𝐑𝐋).σ 𝐏 𝐌 𝚷 𝐐.readers Θ 𝐐.code 𝐐.readers_le 𝐐.X { 𝐐.X with table := 𝐭𝐛𝐥 }
        (𝐂.plusProgram r.program) (𝐂.plusProgram r.program ++ more) rest core
        (islandSites (kitForced X 𝐁 𝐕) (𝐐.code (1 : (plusTDatum X 𝐑 𝐱).Perms)) rest core).1 (islandSites (kitForced X 𝐁 𝐕) (𝐐.code (1 : (plusTDatum X 𝐑 𝐱).Perms)) rest core).2)
    (env : ℕ → Option (CExpr 𝐐.R.signature)) (i : ℕ) (t : RTree) (w : ℕ)
    (hi : r.exprs.getD i (.cup 0) = .detached t w) (hcov : 𝐂.NodeCovered r.program K (.detached t w))
    (hpb : ∀ c, 𝐂.nodePlus r.program (𝐂.stdLegS r.program (Record.fwdOut 𝐂 K r) starts) K
      (r.exprLegs K) env i (.detached t w) = some c → 𝐂.PB r.program c) :
    OptRel (EntryGood 𝐂 r (· = plusTrLabel X 𝐑) (islandSitesB (kitForced X 𝐁 𝐕) (𝐐.code (1 : (plusTDatum X 𝐑 𝐱).Perms))) 𝐀 (𝐑𝐋).dim (𝐑𝐋).σ 𝐏 𝐌
        𝚷 Θ 𝐭𝐛𝐥 more)
      (𝐂.nodePlus r.program (𝐂.stdLegS r.program (Record.fwdOut 𝐂 K r) starts) K (r.exprLegs K)
        env i (.detached t w))
      (evalIsland 𝐂 𝐄 K (𝐂.stdLegS r.program (Record.fwdOut 𝐂 K r) starts) r i t w) := by
  set lg := 𝐂.stdLegS r.program (Record.fwdOut 𝐂 K r) starts with hlg
  have hcov₀ := hcov
  obtain ⟨m, hm, hinc, hone, htwo, htree⟩ := hcov
  obtain ⟨b, mb⟩ := m
  have hmb : mb = false := hK t r.program w (b, mb) hm
  subst hmb
  set s := 𝐂.side (b, false) with hs
  obtain ⟨kincl, hk⟩ := Option.isSome_iff_exists.mp hinc
  have hbank : b ∈ 𝐕.banks s := by
    by_contra hb
    have h0 : (if b ∈ 𝐕.banks s then keyAt X 𝐑 𝐱 (closureKey X 𝐁 𝐕 s b false)
        (flatLetter 𝐁.wl (b, false)) [colourAt X 𝐑 s true, kitColour X s] else none) = some kincl := hk
    rw [if_neg hb] at h0
    cases h0
  have hwl : 𝐂.wl (b, false) = [((routeExtraction X).vacLetter (𝐕.vacOf b), true)] :=
    𝐕.bankWord s b hbank
  -- the public node
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp
    (isSome_nodePlus_detached 𝐂 r.program lg K (r.exprLegs K) env i t w hcov₀)
  -- the private node
  have hdet : evalDetached 𝐂 𝐄 K r.program t w = some (s, b, 𝐂.detachedP r.program t) := by
    simp only [evalDetached, hm]
    rfl
  have htoG : (𝐂.detachedP r.program t).toG (𝐂.plusProgram r.program).word (𝐄.decL s) (𝐄.decZ s) =
      detachedG X s t r.program := toG_detachedP_route X s t r.program hb
  obtain ⟨body, hbody⟩ := Option.isSome_iff_exists.mp
    (isSome_islandBody_detachedG X (islandPortsAt (𝐄.leafP r.program) (𝐂.colourLetter s false)
      (𝐄.decZ s) (evalBase 𝐂 𝐄 K r i) (𝐂.detachedP r.program t) (𝐂.emptyAddr r.program, false) (𝐄.labCl s b)
      (𝐄.labCu s) (𝐄.labDp s) (𝐄.labSl s) (𝐄.labDl s) (𝐄.decs s)) s t r.program (fun _ => rfl) htree 0)
  have hbw : evalBankWord 𝐂 K r.program t w = 𝐂.wl (b, false) := by simp only [evalBankWord, hm]
  have hpriv : evalIsland 𝐂 𝐄 K lg r i t w = some (.tensor (.identity (𝐂.emptyAddr r.program, false))
      (.comp (𝐂.readsAt r.program (lg i 0) 0 (𝐂.wl (b, false)))
        (.comp (.table (𝐄.labCl s b) (𝐄.bankP r.program b) (islandPortsAt (𝐄.leafP r.program) (𝐂.colourLetter s false)
          (𝐄.decZ s) (evalBase 𝐂 𝐄 K r i) (𝐂.detachedP r.program t) (𝐂.emptyAddr r.program, false) (𝐄.labCl s b)
          (𝐄.labCu s) (𝐄.labDp s) (𝐄.labSl s) (𝐄.labDl s) (𝐄.decs s)).root)
          (.comp (.table (𝐄.labCu s) (islandPortsAt (𝐄.leafP r.program) (𝐂.colourLetter s false)
            (𝐄.decZ s) (evalBase 𝐂 𝐄 K r i) (𝐂.detachedP r.program t) (𝐂.emptyAddr r.program, false) (𝐄.labCl s b)
            (𝐄.labCu s) (𝐄.labDp s) (𝐄.labSl s) (𝐄.labDl s) (𝐄.decs s)).root
            (islandPortsAt (𝐄.leafP r.program) (𝐂.colourLetter s false)
            (𝐄.decZ s) (evalBase 𝐂 𝐄 K r i) (𝐂.detachedP r.program t) (𝐂.emptyAddr r.program, false) (𝐄.labCl s b)
            (𝐄.labCu s) (𝐄.labDp s) (𝐄.labSl s) (𝐄.labDl s) (𝐄.decs s)).leg) body)))) := by
    unfold evalIsland
    rw [hdet, Option.bind_some, hbw]
    dsimp only
    rw [htoG]
    unfold islandCore
    rw [hbody]
    rfl
  have hc₀ := hc
  simp only [PlusCatalogue.nodePlus, hm, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    PlusCatalogue.occAt] at hc
  obtain ⟨incl, ⟨kk, hkk, rfl⟩, one, hone', tm, htm, two, htwo', l, hl, rfl⟩ := hc
  rw [← hs] at hkk
  rw [hk] at hkk
  cases hkk
  rw [hc₀, hpriv]
  refine ⟨?_, notBad_tensor _ _ _, hpb _ hc₀⟩
  refine pairGood_comp_tensor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by rintro ⟨l, s, t, e, h, -⟩; cases h) ?_
  simp only [chainOrIsland]
  rw [hwl]
  have hsel : Record.fwdOut 𝐂 K r i 0 0 = false := by
    unfold Record.fwdOut
    rw [fwdNode_detached_zero r hi, Bool.false_and]
  have hx : IsBankLeg (lg i 0 0 ((routeExtraction X).vacLetter (𝐕.vacOf b), true)) := by
    unfold IsBankLeg
    simp only [hlg, PlusCatalogue.stdLegS, hsel, Bool.false_eq_true, ↓reduceIte, PlusCatalogue.stdLeg]
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  have hcolEq : ∀ (c : Bool) a, lg i 0 ((𝐂.wl (b, false)).length + (if c then 0 else 1)) a =
      𝐂.stdLegS r.program (Record.fwdOut 𝐂 K r) (Record.runStarts 𝐂 K r) i 0
        ((𝐂.wl (b, false)).length + (if c then 0 else 1)) a := by
    intro c a
    have hw : Record.legWords 𝐂 K r i 0 = some (𝐂.wl (b, false), [𝐂.colourLetter s true, 𝐂.colourLetter s false]) := by
      unfold Record.legWords
      rw [hi]
      simp only [hm, ↓reduceIte, hs]
    have haux : Record.legAux 𝐂 K r i 0 ((𝐂.wl (b, false)).length + (if c then 0 else 1)) = false := by
      unfold Record.legAux Record.legLetter
      rw [hw]
      have hl : ((𝐂.wl (b, false) ++ [𝐂.colourLetter s true, 𝐂.colourLetter s false])[
          (𝐂.wl (b, false)).length + (if c then 0 else 1)]?) = some (𝐂.colourLetter s c) := by
        rw [List.getElem?_append_right (by omega)]
        cases c <;> simp
      simp only [Option.bind_some, hl]
      clear_value s
      unfold PlusCatalogue.isColour PlusCatalogue.colourLetter
      cases c <;> cases s <;> simp
    simp only [hlg, PlusCatalogue.stdLegS, PlusCatalogue.stdLeg]
    rw [hS i t w _ hi haux]
    unfold Record.runStarts
    rw [haux, Bool.and_false]
  have hT := (hcolEq true _).trans (stdLegS_detached_colour 𝐂 K r hi hm true)
  have hF := (hcolEq false _).trans (stdLegS_detached_colour 𝐂 K r hi hm false)
  have hR : 𝐂.readsAt r.program (lg i 0) (𝐂.wl (b, false)).length
      [𝐂.colourLetter (𝐂.side (b, false)) true, 𝐂.colourLetter (𝐂.side (b, false)) false] =
      𝐂.readsAt r.program (𝐂.stdLegS r.program (Record.fwdOut 𝐂 K r) (Record.runStarts 𝐂 K r) i 0)
        (𝐂.wl (b, false)).length
        [𝐂.colourLetter (𝐂.side (b, false)) true, 𝐂.colourLetter (𝐂.side (b, false)) false] :=
    readsAt_congr 𝐂 r.program _ _ fun o a h1 h2 => by
      simp only [List.length_cons, List.length_nil] at h2
      rcases (show o = (𝐂.wl (b, false)).length + (if true then 0 else 1) ∨
          o = (𝐂.wl (b, false)).length + (if false then 0 else 1) by simp; omega) with rfl | rfl
      · exact hcolEq true a
      · exact hcolEq false a
  rw [hwl] at hT hF
  simp only [↓reduceIte, Nat.add_zero, Bool.false_eq_true, List.length_singleton] at hT hF
  rw [islandSitesB_detached 𝐂 r.program 𝐐.X (𝐂.plusProgram r.program) (kitForced X 𝐁 𝐕) _ (lg i 0)
    (legPiece_stdLegS 𝐂 r.program _ _ i 0) kincl (kitForced_inclusion X 𝐁 𝐕 s b hk) _ _ _ hx ⟨_, hT⟩ ⟨_, hF⟩]
  -- the facts of the root
  have he : portWordAt (𝐂.plusProgram r.program ++ more) (𝐂.emptyAddr r.program, false) = [] := by
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte]
    rw [word_prefix _ _ _ (emptyAddr_lt_plusProgram 𝐂 r.program)]
    exact 𝐂.word_emptyAddr r.program
  have hpb₁ : 𝐂.PB r.program (𝐂.readsAt r.program (lg i 0) 0 [((routeExtraction X).vacLetter (𝐕.vacOf b), true)]) :=
    𝐂.pb_readsAt _ (fun o a => 𝐂.pb_stdLegS (ws := r.program) _ _ i 0 o a) 0 _
  have hr₁ : CExpr.expandVars { 𝐐.X with table := 𝐭𝐛𝐥 } (𝐂.plusProgram r.program ++ more)
      (𝐂.readsAt r.program (lg i 0) 0 [((routeExtraction X).vacLetter (𝐕.vacOf b), true)]) =
      CExpr.expandVars 𝐐.X (𝐂.plusProgram r.program)
        (𝐂.readsAt r.program (lg i 0) 0 [((routeExtraction X).vacLetter (𝐕.vacOf b), true)]) := by
    rw [expandVars_append (X := { 𝐐.X with table := 𝐭𝐛𝐥 }) _ more _ hpb₁]
    exact expandVars_withTable (X := 𝐐.X) (ws := 𝐂.plusProgram r.program) 𝐭𝐛𝐥 (· = plusTrLabel X 𝐑)
      (kitEvalTable_tr X 𝐁 𝐕) _
      (tablesIn_readsAt 𝐂 r.program _ _ (fun o a => tablesIn_stdLegS 𝐂 r.program _ _ _ i 0 o a) 0 _)
  have h₂ : isIdChain (𝐂.readsAt r.program (lg i 0) [((routeExtraction X).vacLetter (𝐕.vacOf b), true)].length
      [𝐂.colourLetter (𝐂.side (b, false)) true, 𝐂.colourLetter (𝐂.side (b, false)) false]) = true := by
    have h := isIdChain_inclusionTarget 𝐂 K r hi hm
    rw [← hR, hwl] at h
    exact h
  have hzero : ∀ ρ g, g ≠ 1 → Expr.liftTerm 𝐀 (𝐑𝐋).dim (𝐑𝐋).σ 𝐏 𝐌 𝚷 𝐐.readers Θ ρ (Expr.coupon kincl) g = 0 :=
    fun ρ g hg => plusInclusion_liftTerm_eq_zero X 𝐁 𝐕 s b hk 𝐐.readers Θ ρ g hg
  -- the closure entry
  have hkey : keyAt X 𝐑 𝐱 (closureKey X 𝐁 𝐕 s b false) (𝐁.wl b)
      [colourAt X 𝐑 s true, colourAt X 𝐑 s false] = some kincl := by
    have h0 : (if b ∈ 𝐕.banks s then keyAt X 𝐑 𝐱 (closureKey X 𝐁 𝐕 s b false)
        (flatLetter 𝐁.wl (b, false)) [colourAt X 𝐑 s true, kitColour X s] else none) = some kincl := hk
    rwa [if_pos hbank] at h0
  have hcl := (kitCloseTable_bank X 𝐁 𝐕 s hbank).trans (plusCouponAt_keyAt X 𝐑 𝐱 hkey)
  have ht : 𝐭𝐛𝐥 (𝐄.labCl s b) (𝐁.wl b) [colourAt X 𝐑 s true, colourAt X 𝐑 s false] =
      some (castTarget (keyAt_words X 𝐑 𝐱 hkey).2 (castSource (keyAt_words X 𝐑 𝐱 hkey).1 (Expr.coupon kincl))) := by
    show plusEvalTableT X 𝐑 𝐱 (kitIslandTable X 𝐁 𝐕) (kitCloseLabel X 𝐁 𝐕 s b) _ _ = _
    rw [plusEvalTableT_ne X 𝐑 𝐱 _ (kitCloseLabel_ne X 𝐁 𝐕 s b)]
    exact (kitIslandTable_closure X 𝐁 𝐕 hcl).1
  -- the ports of the closure
  have hlt : i < r.exprs.length := by
    by_contra h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hi
    cases hi
  obtain ⟨m', hm'⟩ := evalWords_prefix 𝐂 𝐄 K r.program (𝐂.plusProgram r.program) (r.exprs.take i)
  have good : ∀ ξ ∈ islandPortLists (𝐄.leafP r.program) (𝐂.colourLetter s false) (𝐄.decZ s)
      (𝐂.detachedP r.program t), ∀ e ∈ ξ.map Prod.fst, e < evalBase 𝐂 𝐄 K r i := by
    intro ξ hξ e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    have hlt : p.1 < (𝐂.plusProgram r.program).length := by
      rcases mem_islandPortLists 𝐂 r.program _ _ _ ξ hξ p hp with ⟨a, rfl⟩ | ⟨y, hy, he⟩
      · exact leafAddr_lt_plusProgram 𝐂 r.program a
      · rw [he]; exact 𝐂.detachedP_ports_lt r.program t y hy
    unfold evalBase
    rw [hm', List.length_append]
    omega
  have hp : portWordAt (𝐂.plusProgram r.program ++ more) (𝐄.bankP r.program b) = 𝐁.wl b :=
    (portWordAt_append_lt _ more _ (leafAddr_lt_plusProgram 𝐂 r.program _)).trans
      (kitEvalData_bankP_word X 𝐁 𝐕 r.program hbank)
  have hleaf : ∀ c : Bool, (evalWords 𝐂 𝐄 K r.program (𝐂.plusProgram r.program) (r.exprs.take i)).word
      (𝐂.leafAddr r.program (𝐂.colourLetter s c)) = [𝐂.colourLetter s c] := by
    intro c
    rw [hm', word_prefix _ _ _ (leafAddr_lt_plusProgram 𝐂 r.program _)]
    exact 𝐂.word_leafAddr r.program _ (𝐂.colourLetter_mem s c)
  have hq : portWordAt (𝐂.plusProgram r.program ++ more) (islandPortsAt (𝐄.leafP r.program)
      (𝐂.colourLetter s false) (𝐄.decZ s) (evalBase 𝐂 𝐄 K r i) (𝐂.detachedP r.program t) (𝐂.emptyAddr r.program, false)
      (𝐄.labCl s b) (𝐄.labCu s) (𝐄.labDp s) (𝐄.labSl s) (𝐄.labDl s) (𝐄.decs s)).root =
      [colourAt X 𝐑 s true, colourAt X 𝐑 s false] := by
    rw [← hmore]
    show (Record.evalProgram 𝐂 𝐄 K r).word (islandAddr (𝐄.leafP r.program) (𝐂.colourLetter s false) (𝐄.decZ s)
      (evalBase 𝐂 𝐄 K r i) (𝐂.detachedP r.program t) 0) = _
    rw [word_evalProgram_island 𝐂 𝐄 K r hlt hi hdet good 0 _ rfl]
    have h1 := hleaf true
    have h0 := hleaf false
    unfold SymPlGH.Record.Direct.crossWord
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SymPlGH.Record.Direct.portWord,
      Bool.false_eq_true, ↓reduceIte]
    rw [show (𝐄.leafP r.program (𝐂.colourLetter s false)).1 = 𝐂.leafAddr r.program (𝐂.colourLetter s false) from rfl,
      show (𝐄.leafP r.program ((𝐂.colourLetter s false).1, !(𝐂.colourLetter s false).2)).1 =
        𝐂.leafAddr r.program (𝐂.colourLetter s true) from rfl, h1, h0]
    rfl
  have hT := expandVars_table_coupon (Xe := { 𝐐.X with table := 𝐭𝐛𝐥 }) hp hq (keyAt_words X 𝐑 𝐱 hkey).1
    (keyAt_words X 𝐑 𝐱 hkey).2 ht
  unfold PlusCatalogue.wrapOcc
  intro u v E ps hE
  refine (matchAt_islandRoot (G := 𝐐.lists) 𝐀 (𝐑𝐋).dim (𝐑𝐋).σ 𝐏 𝐌 𝚷 𝐐.readers Θ 𝐐.code 𝐐.readers_le 𝐐.X { 𝐐.X with table := 𝐭𝐛𝐥 }
    (𝐂.plusProgram r.program) (𝐂.plusProgram r.program ++ more)
    (fun t => twistedResolution_complete (plusTD_laws X 𝐑 𝐱) (plusTwist_laws X 𝐑 𝐱) t) readers_complete he hr₁ h₂
    ?_ kincl (1 : (plusTDatum X 𝐑 𝐱).Perms) hzero _ _ _
    (fun E ps h => table_value_of_coupon (X := 𝐐.X) (ws := 𝐂.plusProgram r.program) (𝐑𝐋).dim 𝐌 h₂ hT E ps h)
    (hrest env i t w _ _ _ _ _ hi hcov₀ hc₀ hpriv)) E ps hE
  rfl

set_option hygiene false in
local notation "𝚯" => (routeLifted (plusTD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)).liftedReader
  (fun a => (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).readerCount a)
  (fun l a => plusTD_readerCount_lifted X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) _ _ _ l a)
set_option hygiene false in
local notation "𝐢𝐬𝐥" => islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
  ((plusDataKit X (routeBlocks X) (routeBanks X)).code
    (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms))
set_option hygiene false in
local notation "𝐋𝐭" => (fun l : ℕ => l = plusTrLabel X (routeTyping X))

/-- **The alternatives of the conversion at the evaluation expression of a record at the kit** (Lemma 14.37): the
public expression `Record.plus` (the readers at the starts of the runs), the private expression `Record.evalWith`
expanded with the evaluation table, at the typed datum of `D⁺` at the root lift; given the match of the rest of
every detached tree against the rest of its island core, the conversion `φL` on the sites, and the vanishing of the
private expression off the propagated values. -/
theorem privateAlternatives_evalWith_kit (K : RecordKit)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false) (r : Record) (hb : Backward r.program)
    {Ctx : Type} {cb : BitEncoding Ctx} {wsOf : Ctx → WordProgram} {cOf : Ctx → CExpr 𝐐.R.signature} (x : Ctx)
    (hws : wsOf x = (Record.evalWith 𝐂 𝐄 K (Record.runStarts 𝐂 K r) r).1)
    (hc : cOf x = (Record.evalWith 𝐂 𝐄 K (Record.runStarts 𝐂 K r) r).2)
    (φL : Program (RecordEntryQuery Ctx 𝐐.labels) (Option (List (Fin 𝐐.labels))) (recordEntryQueryBits cb)
      (optionBitEncoding (listBitEncoding (finBitEncoding 𝐐.labels))))
    (more : WordProgram) (hmore : Record.evalProgram 𝐂 𝐄 K r = 𝐂.plusProgram r.program ++ more)
    {E : OExpr 𝐐.R.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars 𝐐.X (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).1
      (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).2 = some (⟨[], [], E⟩, ps))
    {E' : OExpr 𝐐.R.signature [] []} {ps' : List ℕ}
    (hE' : CExpr.expandVars { 𝐐.X with table := 𝐭𝐛𝐥 } (wsOf x) (cOf x) = some (⟨[], [], E'⟩, ps'))
    (hwt : r.WellTyped K) (hcov : r.Covered 𝐂 K)
    (hrest : ∀ (env : ℕ → Option (CExpr 𝐐.R.signature)) (i : ℕ) (t : RTree) (w : ℕ)
      (incl rest r₁ tcl core : CExpr 𝐐.R.signature),
      r.exprs.getD i (.cup 0) = .detached t w → 𝐂.NodeCovered r.program K (.detached t w) →
      𝐂.nodePlus r.program (𝐂.stdLegS r.program (Record.fwdOut 𝐂 K r) (Record.runStarts 𝐂 K r)) K (r.exprLegs K)
        env i (.detached t w) = some (.comp incl rest) →
      evalIsland 𝐂 𝐄 K (𝐂.stdLegS r.program (Record.fwdOut 𝐂 K r) (Record.runStarts 𝐂 K r)) r i t w =
        some (.tensor (.identity (𝐂.emptyAddr r.program, false)) (.comp r₁ (.comp tcl core))) →
      MatchAt 𝐀 (𝐑𝐋).dim (𝐑𝐋).σ 𝐏 𝐌 𝚷 𝐐.readers 𝚯 𝐐.code 𝐐.readers_le 𝐐.X { 𝐐.X with table := 𝐭𝐛𝐥 }
        (𝐂.plusProgram r.program) (𝐂.plusProgram r.program ++ more) rest core
        (islandSites (kitForced X 𝐁 𝐕) (𝐐.code (1 : (plusTDatum X 𝐑 𝐱).Perms)) rest core).1
        (islandSites (kitForced X 𝐁 𝐕) (𝐐.code (1 : (plusTDatum X 𝐑 𝐱).Perms)) rest core).2)
    (prop : (Fin ps.length → Fin 𝐐.labels) → Option (Fin ps'.length → Fin 𝐐.labels))
    (hφ : ∀ z : Fin ps.length → Fin 𝐐.labels, φL.run (x, List.ofFn z) =
      if ∀ i c, forcedFin (siteFrom 𝐐.X (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).1 𝐋𝐭 𝐢𝐬𝐥
          (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).2
          (Record.evalWith 𝐂 𝐄 K (Record.runStarts 𝐂 K r) r).2).2 i = some c → z i = c then
        (prop z).map fun w => List.ofFn (siteTuple (srcFin (siteFrom 𝐐.X
          (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).1 𝐋𝐭 𝐢𝐬𝐥
          (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).2
          (Record.evalWith 𝐂 𝐄 K (Record.runStarts 𝐂 K r) r).2).1) z w)
      else none)
    (hUnone : ∀ z : Fin ps.length → Fin 𝐐.labels,
      (∀ i c, forcedFin (siteFrom 𝐐.X (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).1 𝐋𝐭 𝐢𝐬𝐥
          (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).2
          (Record.evalWith 𝐂 𝐄 K (Record.runStarts 𝐂 K r) r).2).2 i = some c → z i = c) → prop z = none →
      liftSum 𝐀 (𝐑𝐋).dim (𝐑𝐋).σ 𝐏 𝐌 𝚷 𝐐.readers 𝚯 𝐐.code 𝐐.readers_le 1 E'
        ((keptIdx (srcFin (N := ps.length) (siteFrom 𝐐.X (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).1 𝐋𝐭 𝐢𝐬𝐥
          (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).2
          (Record.evalWith 𝐂 𝐄 K (Record.runStarts 𝐂 K r) r).2).1 :
            Fin ps'.length → Option (Fin ps.length))).map fun j => ps'[j.val])
        (keptVal (srcFin (N := ps.length) (siteFrom 𝐐.X (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).1 𝐋𝐭 𝐢𝐬𝐥
          (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).2
          (Record.evalWith 𝐂 𝐄 K (Record.runStarts 𝐂 K r) r).2).1 :
            Fin ps'.length → Option (Fin ps.length)) z) = 0)
    (hUsome : ∀ (z : Fin ps.length → Fin 𝐐.labels) w,
      (∀ i c, forcedFin (siteFrom 𝐐.X (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).1 𝐋𝐭 𝐢𝐬𝐥
          (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).2
          (Record.evalWith 𝐂 𝐄 K (Record.runStarts 𝐂 K r) r).2).2 i = some c → z i = c) →
      prop z = some w → ∀ t : Fin ps'.length → Fin 𝐐.labels,
        (∀ j i, srcFin (siteFrom 𝐐.X (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).1 𝐋𝐭 𝐢𝐬𝐥
          (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).2
          (Record.evalWith 𝐂 𝐄 K (Record.runStarts 𝐂 K r) r).2).1 j = some i → t j = z i) →
        (∃ j, srcFin (N := ps.length) (siteFrom 𝐐.X (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).1 𝐋𝐭 𝐢𝐬𝐥
          (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).2
          (Record.evalWith 𝐂 𝐄 K (Record.runStarts 𝐂 K r) r).2).1 j = none ∧ t j ≠ w j) →
        liftSum 𝐀 (𝐑𝐋).dim (𝐑𝐋).σ 𝐏 𝐌 𝚷 𝐐.readers 𝚯 𝐐.code 𝐐.readers_le 1 E' ps' (List.ofFn t) = 0) :
    PrivateAlternatives (wsOf := wsOf) (cOf := cOf) { 𝐐.X with table := 𝐭𝐛𝐥 }
      (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).1 (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).2 x φL hE :=
  privateAlternatives_evalWith 𝐂 𝐄 K r 𝐋𝐭 𝐢𝐬𝐥 (Record.runStarts 𝐂 K r) x hws hc φL 𝐭𝐛𝐥 more hmore hE hE'
    𝐀 (𝐑𝐋).dim (𝐑𝐋).σ 𝐏 𝐌 𝚷 𝚯 ((plusTDatum X 𝐑 𝐱).comul) ((plusTDatum X 𝐑 𝐱).root) ((plusTDatum X 𝐑 𝐱).reading) 1
    (fun t => twistedResolution_complete (plusTD_laws X 𝐑 𝐱) (plusTwist_laws X 𝐑 𝐱) t)
    (fun l a => (𝐑𝐋).liftedReader_sum (plusTD_laws X 𝐑 𝐱) _ _ l a) (fun _ _ => rfl)
    (kitEvalTable_tr X 𝐁 𝐕) rfl hwt hcov (fun _ _ _ g _ _ => flatW_mem_letters 𝐂 (legWord r.program g))
    (fun env i t w hi hcovd hpb => entryGood_detached_kit X K hK r hb more hmore (Record.runStarts 𝐂 K r)
      (fun _ _ _ _ _ h => by unfold Record.runStarts; rw [h, Bool.and_false]) 𝚯
      (fun l a => (𝐑𝐋).liftedReader_sum (plusTD_laws X 𝐑 𝐱) _ _ l a) hrest env i t w hi hcovd hpb)
    prop hφ hUnone hUsome

end Kit

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14PlusDiscTextReads
public import SymPlGH.Paper.Section14PlusTextDiscWith

/-!
# The keyed leaves of a family of discs with a given rule at the maps of rotated forms (Lemma 14.36)

A family of parts that agrees with `nodeParts` except at the maps of rotated forms, where it takes the disc given by a
rule `rmd` from the disc of the map of the form (`partsFromBy`), has the term of the disc of every node keyed by its
keys (`discLeavesKeyedWith`), where the maps of rotated forms are keyed by the rule (`RotDiscLeavesOKWith`). Through the
keys, with legs that are the legs of the discs at the local tensors with words and readers or selections of their
letters elsewhere, every reader and every letter of a selection of the term of such a disc is a letter of a wire type
(`keyed_reads_wl_of`), and at the route no colour of `D⁺` (`plusDiscTextWith_reads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **The parts of the nodes of a family**, given by a function of the parts of the earlier nodes, along the
expressions. -/
def partsFromBy (parts : (ℕ → NodeParts P) → ℕ → ENode → NodeParts P) :
    ℕ → List (NodeParts P) → List ENode → List (NodeParts P)
  | _, acc, [] => acc
  | i, acc, e :: rest => partsFromBy parts (i + 1) (acc ++ [parts (fun j => acc.getD j ⟨none, none, none⟩) i e]) rest

variable {Cat K r leg}

theorem partsFromBy_prefix (parts : (ℕ → NodeParts P) → ℕ → ENode → NodeParts P) :
    ∀ (rest : List ENode) (i : ℕ) (acc : List (NodeParts P)), acc <+: partsFromBy parts i acc rest
  | [], _, _ => List.prefix_refl _
  | e :: rest, i, acc => by
      rw [partsFromBy]
      exact (List.prefix_append acc _).trans (partsFromBy_prefix parts rest (i + 1) _)

section Family

variable (G : List ℕ) (parts : (ℕ → NodeParts P) → ℕ → ENode → NodeParts P)
  (rmd : Option (Disc Letter (Section14Composite.Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ →
    Option (Disc Letter (Section14Composite.Piece P)))
  (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
  (hnr : ∀ env i e, (∀ tR tL j k, e ≠ .rotMap tR tL j k) →
    parts env i e = nodeParts Cat r.program leg K (r.exprLegs K) G env i e)
  (hrt : ∀ env i tR tL j k, parts env i (.rotMap tR tL j k) =
    ((rmd (env j).disc i tR tL j k).map discParts).getD ⟨none, none, none⟩)
  (hnone : ∀ i tR tL j k, rmd none i tR tL j k = none)


include hnr hrt hnone in
/-- **The parts of a node of the family are keyed by its keys** when those of the earlier nodes are and the maps of
rotated forms are keyed by the rule. -/
theorem partsKeyed_nodeWith (hrot : RotDiscLeavesOKWith Cat K r leg rmd rotD) (env : ℕ → NodeParts P)
    (envK : ℕ → KeyParts) (penv : ℕ → NodeParts P) (henv : ∀ j, PartsKeyed Cat K r leg (env j) (envK j)) {i : ℕ}
    (hpenv : ∀ j < i, penv j = env j) (hnil : ∀ j, i ≤ j → env j = ⟨none, none, none⟩) {e : ENode}
    (he : r.exprs[i]? = some e) :
    PartsKeyed Cat K r leg (parts env i e) (nodeDiscKeys Cat r.program leg K (r.exprLegs K) rotD penv envK i e) := by
  have hget : r.exprs.getD i (.cup 0) = e := by rw [List.getD_eq_getElem?_getD, he]; rfl
  by_cases hrm : ∃ tR tL j k, e = .rotMap tR tL j k
  · obtain ⟨tR, tL, j, k, rfl⟩ := hrm
    rw [hrt]
    simp only [nodeDiscKeys]
    cases hΔ : rmd (env j).disc i tR tL j k with
    | none => exact partsKeyed_none _
    | some Δ =>
      refine partsKeyed_discParts ?_
      cases hdj : (env j).disc with
      | none =>
          rw [hdj, hnone] at hΔ
          cases hΔ
      | some Δj =>
          rw [hdj] at hΔ
          have hk := (henv j).1 Δj hdj
          have h := hrot i tR tL j k Δj Δ (envK j).disc hget ((keyed_iff_forall₂ Cat K r leg _ _).mpr hk) hΔ
          exact (keyed_iff_forall₂ Cat K r leg _ _).mp h
  · have hne : ∀ tR tL j k, e ≠ .rotMap tR tL j k := fun tR tL j k h => hrm ⟨tR, tL, j, k, h⟩
    rw [hnr env i e hne]
    exact partsKeyed_node rotD G env envK penv henv hpenv hnil he (fun tR tL j k h => absurd h (hne tR tL j k))

include hnr hrt hnone in
/-- **The parts of the nodes of the family written along the expressions are keyed by their keys**, the parts read
for the choice of a regrouping being those of the finished list `F`. -/
theorem partsKeyed_partsFromBy (hrot : RotDiscLeavesOKWith Cat K r leg rmd rotD) (F : List (NodeParts P)) :
    ∀ (rest : List ENode) (i : ℕ) (acc : List (NodeParts P)) (accK : List KeyParts), acc.length = i →
      accK.length = i → r.exprs.drop i = rest → partsFromBy parts i acc rest = F →
      (∀ j, PartsKeyed Cat K r leg (acc.getD j ⟨none, none, none⟩) (accK.getD j ⟨[], [], []⟩)) →
      ∀ j, PartsKeyed Cat K r leg ((partsFromBy parts i acc rest).getD j ⟨none, none, none⟩)
        ((discKeysFrom Cat r.program leg K (r.exprLegs K) rotD (fun j => F.getD j ⟨none, none, none⟩) i accK
          rest).getD j ⟨[], [], []⟩)
  | [], i, acc, accK, _, _, _, _, h => by simpa [partsFromBy, discKeysFrom] using h
  | e :: rest, i, acc, accK, hi, hk, hd, hF, h => by
      have he : r.exprs[i]? = some e := by
        have := congrArg (fun l => l[0]?) hd
        simpa [List.getElem?_drop] using this
      have hpre := partsFromBy_prefix parts (e :: rest) i acc
      rw [hF] at hpre
      have hpenv : ∀ j < i, F.getD j ⟨none, none, none⟩ = acc.getD j ⟨none, none, none⟩ := by
        intro j hj
        obtain ⟨l, hl⟩ := hpre
        rw [← hl, List.getD_append _ _ _ _ (hi ▸ hj)]
      have hnil : ∀ j, i ≤ j → acc.getD j ⟨none, none, none⟩ = ⟨none, none, none⟩ := fun j hj =>
        List.getD_eq_default _ _ (by omega)
      have hn := partsKeyed_nodeWith G parts rmd rotD hnr hrt hnone hrot (fun j => acc.getD j ⟨none, none, none⟩)
        (fun j => accK.getD j ⟨[], [], []⟩) (fun j => F.getD j ⟨none, none, none⟩) h hpenv hnil he
      rw [partsFromBy, discKeysFrom]
      rw [partsFromBy] at hF
      refine partsKeyed_partsFromBy hrot F rest (i + 1) _ _ (by simp [hi]) (by simp [hk]) ?_ hF
        (partsKeyed_append (hk.trans hi.symm) h hn)
      rw [← List.drop_drop, hd]
      rfl

include hnr hrt hnone in
/-- **The term of the disc of the node `root` of the family is keyed by its keys** (Lemma 14.36): for the disc
`discAtF` and the parts `penv` of the family, where the maps of rotated forms are keyed by the rule. -/
theorem discLeavesKeyedWith (penv : ℕ → NodeParts P)
    (discAtF : ℕ → Option (Disc Letter (Section14Composite.Piece P)))
    (hpenv : ∀ j, penv j = (partsFromBy parts 0 [] r.exprs).getD j ⟨none, none, none⟩)
    (hdisc : ∀ root, discAtF root = ((partsFromBy parts 0 [] r.exprs).getD root ⟨none, none, none⟩).disc)
    (root : ℕ) : DiscLeavesKeyedWith Cat K r leg rmd rotD penv discAtF root := by
  intro hrot Δ hΔ
  have hpe : penv = fun j => (partsFromBy parts 0 [] r.exprs).getD j ⟨none, none, none⟩ := funext hpenv
  have h := partsKeyed_partsFromBy G parts rmd rotD hnr hrt hnone hrot _ r.exprs 0 [] [] rfl rfl rfl rfl
    (fun j => by simpa using partsKeyed_none _) root
  rw [hdisc] at hΔ
  unfold Record.discKeysWith
  rw [hpe]
  exact (keyed_iff_forall₂ Cat K r _ _ _).mpr (h.1 Δ hΔ)

end Family

/-! ## The readers and selections of a keyed disc -/

section Reads

variable (hleg : ∀ i j u v, Record.legWords Cat K r i j = some (u, v) →
    ∀ o a, leg i j o a = Record.discLeg Cat K r i j o a)
  (hform : ∀ i j o a x, x ∈ plusVarLeaves (leg i j o a) → x = .read (P.X.letterOf a) ∨ x = .select [P.X.letterOf a])

include hleg hform

/-- **A leaf keyed at legs that are the legs of the discs at the local tensors with words, and readers or selections
of their letters elsewhere, reads a letter of a wire type.** -/
theorem keyLeaf_wl_of {key : PlusVarKey} {x : CExpr P.R.signature} (hkl : KeyLeaf Cat K r leg key x) :
    ∀ a, (x = .read a ∨ x = .select [a]) → ∃ b, a = P.X.letterOf b ∧ ∃ a', b ∈ Cat.wl a' := by
  cases key with
  | leg i j o t =>
      obtain ⟨u, v, b, hw, hb, hxb⟩ := hkl
      rw [hleg i j u v hw o b] at hxb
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
        rcases hform i j o b x hxb with rfl | rfl <;> rcases ha with h | h <;> cases h <;> rfl

/-- **The readers and the letters of the selections of a keyed term are letters of the wire types**, at such legs. -/
theorem keyed_reads_wl_of {c : CExpr P.R.signature} {ks : List PlusVarKey} (hk : Keyed Cat K r leg c ks) :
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
    exact keyLeaf_wl_of hleg hform (hk.2 m key x hkey hm)
  exact ⟨fun o a h => hleaf _ (read_mem_plusVarLeaves c 0 o a h) a (Or.inl rfl),
    fun o ls h a ha => hleaf _ (select_mem_plusVarLeaves c 0 o ls h a ha) a (Or.inr rfl)⟩

end Reads

/-- **The legs of the discs are readers or selections of their letters.** -/
theorem discLeg_form (i j o : ℕ) (a : Letter) (x : CExpr P.R.signature)
    (hx : x ∈ plusVarLeaves (Record.discLeg Cat K r i j o a)) :
    x = .read (P.X.letterOf a) ∨ x = .select [P.X.letterOf a] := by
  rcases mem_plusVarLeaves_stdLegS Cat hx with ⟨-, rfl⟩ | ⟨-, -, rfl⟩
  · exact Or.inr rfl
  · exact Or.inl rfl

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

/-- **The readers and the selections of the term of the disc of the node `root` of a family read no colour of `D⁺`**
(Lemma 14.36): for a family whose terms are keyed (`DiscLeavesKeyedWith`), where the maps of rotated forms are keyed by
its rule, with legs that are the legs of the discs at the local tensors with words and readers or selections of their
letters elsewhere. -/
theorem plusDiscTextWith_reads (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr (plusRD X 𝐑 𝐞𝐱).signature)
    (hleg : ∀ i j u v, Record.legWords 𝐂 𝐊 r i j = some (u, v) → ∀ o a, leg i j o a = Record.discLeg 𝐂 𝐊 r i j o a)
    (hform : ∀ i j o a x, x ∈ plusVarLeaves (leg i j o a) →
      x = .read ((plusX X 𝐑 𝐞𝐱).letterOf a) ∨ x = .select [(plusX X 𝐑 𝐞𝐱).letterOf a])
    (rmd : Option (Disc Letter (Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))) → ℕ → ℕ → ℕ → ℕ → ℕ →
      Option (Disc Letter (Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))))
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
    (penv : ℕ → NodeParts (plusDataAt X 𝐑 𝐞𝐱))
    (discAtF : ℕ → Option (Disc Letter (Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱)))) (root : ℕ)
    (hkeyed : DiscLeavesKeyedWith 𝐂 𝐊 r leg rmd rotD penv discAtF root)
    (hrot : RotDiscLeavesOKWith 𝐂 𝐊 r leg rmd rotD) {Δ : Disc Letter (Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))}
    (hΔ : discAtF root = some Δ) :
    (∀ o a, (o, CExpr.read a) ∈ leavesFrom (flatten 𝐂 r.program (Disc.term (plusKinds 𝐂 r.program) Δ)) 0 →
        plusSm X 𝐑 𝐞𝐱 a = false) ∧
      (∀ o ls, (o, CExpr.select ls) ∈ leavesFrom (flatten 𝐂 r.program (Disc.term (plusKinds 𝐂 r.program) Δ)) 0 →
        ∀ a ∈ ls, plusSm X 𝐑 𝐞𝐱 a = false) := by
  obtain ⟨h1, h2⟩ := keyed_reads_wl_of hleg hform (hkeyed hrot Δ hΔ)
  refine ⟨fun o a h => ?_, fun o ls h a ha => ?_⟩
  · obtain ⟨b, rfl, a', hb⟩ := h1 o a h
    exact plusSm_old X 𝐑 𝐞𝐱 (plusCatalogue_wiresOld X (routeBlocks X) (routeBanks X) a' b hb)
  · obtain ⟨b, rfl, a', hb⟩ := h2 o ls h a ha
    exact plusSm_old X 𝐑 𝐞𝐱 (plusCatalogue_wiresOld X (routeBlocks X) (routeBanks X) a' b hb)

end Route

end SymPlGH.Paper.Section14Record

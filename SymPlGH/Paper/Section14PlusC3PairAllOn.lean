module

public import SymPlGH.Paper.Section14PlusC3BendRootOn
public import SymPlGH.Paper.Section14PlusC3FrontLookPlus
public import SymPlGH.Paper.Section14PlusC3PairAll
public import SymPlGH.Paper.Section14PlusC3KeyLegs

/-!
# The value of the key of a pairing at the closed text of the disc of the root (Lemma 14.52, proof of Lemma 14.36)

As `Section14PlusC3PairAll`, at the closed text of the flattened term of the disc `Δ` of the fold, at the names of the
runs: every premise of `plusKeyDiscSum_close_pair_on`, `plusKeyDiscSum_rotate_pair_on` is discharged, the constant not
vanishing since the legs of the cap agree (`plusClose_keyLegsAgree_on`, `plusRotate_keyLegsAgree_on`): the value of the
key of a pairing not marked by the readout marker is a nonzero multiple of the value of the key of the paired disc
(`plusKeyDiscSum_close_pair_root_on`, `plusKeyDiscSum_rotate_pair_root_on`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth

/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The datum letters of the duals of the letters. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The coordinates of the colour turns of the closed expression of a record. -/
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  (((concreteCat X).plusProgram r₀.program)) (c)

/-- The program of the expansion of a record. -/
local notation "𝐰𝐬" r₀ => (concreteCat X).plusProgram (Record.program r₀)
/-- The readout marker of the pairings. -/
local notation "𝐋𝐟" => readCapLeaf (fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
/-- The kit of loops of the expansion. -/
local notation "𝐊𝐋" => plusLoopCaps X (routeTyping X) (concExtra X)

set_option maxHeartbeats 4000000 in
/-- **The front variables of the key of the disc paired by a closing** that is not capped, at a closed text: those of the key with the
coordinates of the readers of the cap inserted after the letters of `Lw`, up to the length of the front. -/
theorem plusKeyFrontVars_close_inner_on (r₀ : Record) {c : CExpr (𝐔).signature} (t : ClosedTextOn X (𝐰𝐬 r₀) c)
    (leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool)
    (Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) {k : PlusDiscKey X}
    (hm : (k.1, k.2.1) ∈ discPrunedFamily leaf Δ)
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))} {qp : ℕ × Bool}
    (hk : k.1 = .pairing da Lw Y Rw pp) (hl : leaf (.pairing da Lw Y Rw pp) = false) (hpp : pp.expr = .cap qp)
    {hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)} {d : PlusDiscAtDataOn X r₀ t} (hd : d.Valid hidt k)
    {u : List (Fin (𝐔).letters)}
    (eD : Expr (𝐔).signature u (Lw.map 𝐥𝐨 ++ ((WordNode.dualWord (portWordAt (𝐰𝐬 r₀) qp) ++
      portWordAt (𝐰𝐬 r₀) qp).map 𝐥𝐨 ++ Rw.map 𝐥𝐨)))
    (hE : (⟨d.u, d.v, d.e⟩ : Σ u v, Expr (𝐔).signature u v) =
      ⟨u, _, closeTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (portWordAt (𝐰𝐬 r₀) qp) eD⟩) :
    ∃ m, plusKeyFrontVars X r₀ t.E leaf Δ (k.2.1 ++ [Step.compL]) =
      (pairFront (Lw.map 𝐥𝐨).length (plusKeyFrontVars X r₀ t.E leaf Δ k.2.1)
        (closeCoords (𝐔) 𝐥𝐨 (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (portWordAt (𝐰𝐬 r₀) qp) eD d.o)).take m := by
  refine ⟨dFrontLen List.length da, ?_⟩
  rw [hk] at hm
  unfold plusKeyFrontVars
  rw [frontVarsAt_pairing_inner leaf _ Δ hm hl, List.length_map]
  congr 2
  obtain ⟨ho, -⟩ := hd.2.offAt_append []
  obtain ⟨-, hs⟩ := hd.2.offAt_append [Step.compL]
  rw [List.append_nil, offAt_nil] at ho
  have hs' : subArity d.e [Step.compL] = Expr.arity eD := (subArity_sigma_compL X hE).trans (subArity_nil eD)
  simp only [plusCapV, hpp]
  unfold closeCoords
  congr 1
  funext j
  show j + (subArity t.E (k.2.1 ++ [Step.compL]) + Expr.arity (leafIdent (𝐔).signature (Lw.map 𝐥𝐨)) + 4 +
    offAt t.E k.2.1) = j + (Expr.arity eD + Expr.arity (leafIdent (𝐔).signature (Lw.map 𝐥𝐨)) + 4 + d.o)
  rw [ho, hs, hs']
  omega

set_option maxHeartbeats 4000000 in
/-- **The front variables of the key of the disc paired by a rotation** that is not capped, at a closed text: those of the key with the
coordinates of the readers of the expanded pairing inserted after the letters of `Lw`, up to the length of the front. -/
theorem plusKeyFrontVars_rotate_inner_on (r₀ : Record) {c : CExpr (𝐔).signature} (t : ClosedTextOn X (𝐰𝐬 r₀) c)
    (leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool)
    (Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) {k : PlusDiscKey X}
    (hm : (k.1, k.2.1) ∈ discPrunedFamily leaf Δ)
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))}
    (hk : k.1 = .pairing da Lw Y Rw pp) (hl : leaf (.pairing da Lw Y Rw pp) = false)
    (hnc : ∀ q, pp.expr ≠ CExpr.cap q)
    {hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)} {d : PlusDiscAtDataOn X r₀ t} (hd : d.Valid hidt k)
    {u : List (Fin (𝐔).letters)}
    (eD : Expr (𝐔).signature u (Lw.map 𝐥𝐨 ++ (rotWord (𝐔) 𝐥𝐨 (WordNode.dualWord Y) ++ Rw.map 𝐥𝐨)))
    (hE : (⟨d.u, d.v, d.e⟩ : Σ u v, Expr (𝐔).signature u v) =
      ⟨u, _, rotTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (WordNode.dualWord Y) eD⟩) :
    ∃ m, plusKeyFrontVars X r₀ t.E leaf Δ (k.2.1 ++ [Step.compL]) =
      (pairFront (Lw.map 𝐥𝐨).length (plusKeyFrontVars X r₀ t.E leaf Δ k.2.1)
        (rotTermCoords (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (WordNode.dualWord Y) eD d.o)).take m := by
  refine ⟨dFrontLen List.length da, ?_⟩
  rw [hk] at hm
  unfold plusKeyFrontVars
  rw [frontVarsAt_pairing_inner leaf _ Δ hm hl, List.length_map]
  congr 2
  obtain ⟨ho, -⟩ := hd.2.offAt_append []
  obtain ⟨-, hs⟩ := hd.2.offAt_append [Step.compL]
  rw [List.append_nil, offAt_nil] at ho
  have hs' : subArity d.e [Step.compL] = Expr.arity eD := (subArity_sigma_compL X hE).trans (subArity_nil eD)
  simp only [plusCapV]
  unfold rotTermCoords
  congr 1
  funext j
  show j + (subArity t.E (k.2.1 ++ [Step.compL]) + Expr.arity (leafIdent (𝐔).signature (Lw.map 𝐥𝐨)) + 3 +
    offAt t.E k.2.1) = j + (Expr.arity eD + Expr.arity (leafIdent (𝐔).signature (Lw.map 𝐥𝐨)) + 3 + d.o)
  rw [ho, hs, hs']
  omega


variable {words : List GroupWordNode}
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))

set_option maxHeartbeats 16000000 in
/-- **The value of the key of a pairing of a closing at the closed text of the disc of the root** (Lemma 14.52, Rule 3 of
the fold of Lemma 14.36): at the closed text of the flattened term of a valid disc `Δ` with empty front, its parts
denoting values, its pairings closings or rotations and safe for the readout marker, at the names of the runs, with the
front numbers of every key read at its front variables, with one start per run and the turn letters off the colour
turns linked to variables, a key of the list of the fold whose disc is a pairing of a closing not marked by the readout
marker has, at the labels of a tuple of `Inv`, as its value a nonzero multiple of the value of the key of the paired
disc. -/
theorem plusKeyDiscSum_close_pair_root_on (r₀ : Record)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (t : ClosedTextOn X (𝐰𝐬 r₀) (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE) (hvΔ : Δ.Valid (𝐊 r₀)) (hfront : Δ.front (𝐊 r₀) = [])
    (hdΔ : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) (hp : PlusPairings (concreteCat X) r₀.program Δ)
    (hsafe : Δ.SafePairs (𝐊 r₀) (fun a : Letter => a.1 ∈ (concreteCat X).oldNames))
    (hfr : ∀ k' z, frZ r₀ t k' z =
      plusFrontVarNumsOn X r₀ t (plusHidOn X r₀ t) (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ k'.2.1) z)
    (hone : PlusOneStart X (𝐰𝐬 r₀) (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))))
    (hP2 : ∀ x₁ m, (x₁, m) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
        (letterCupOf (R := plusRD X (routeTyping X) (concExtra X)) 𝐥𝐨 (𝐡𝐝)) plusTabTurns
        (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) 0 0 →
      ¬ ColourTurnC (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X))) r₀.program
          (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) x₁ →
        VarLinked (P := plusDataAt X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
          (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) x₁)
    {k : PlusDiscKey X}
    (hkl : k ∈ plusDiscList Δ 𝐋𝐟 (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))} {qp : ℕ × Bool}
    (hk : k.1 = .pairing da Lw Y Rw pp) (hl : 𝐋𝐟 (.pairing da Lw Y Rw pp) = false) (hpp : pp.expr = .cap qp)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (plusHidOn X r₀ t) k)
    (hex' : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (plusHidOn X r₀ t) (da, k.2.1 ++ [Step.compL], k.2.2))
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab (𝐰𝐬 r₀) t.hE z = some ℓ)
    (hinv : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀) t.hE words z) :
    ∃ c : (routeLetters X).K.K, c ≠ 0 ∧
      (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCqOn X) r₀ t k (words := words)).val ℓ =
        c • (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCqOn X) r₀ t (da, k.2.1 ++ [Step.compL], k.2.2)
          (words := words)).val ℓ := by
  obtain ⟨k1, k2, k3⟩ := k
  simp only at hk hex hex' hkl hfr ⊢
  subst hk
  have hmem := mem_plusDiscList.mp hkl
  obtain ⟨hsub, hvk⟩ := Disc.family_sub (𝐊 r₀) Δ hvΔ _ (mem_family_of_mem_plusDiscList hkl)
  have hdk := partsDen_at_sub hdΔ hsub
  have hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames :=
    (readCapLeaf_pairing (fun a : Letter => a.1 ∈ (concreteCat X).oldNames)).mp (by rw [hl]; simp)
  have hm' : (da, k2 ++ [Step.compL]) ∈ discPrunedFamily 𝐋𝐟 Δ :=
    discPrunedFamily_pairing_inner 𝐋𝐟 Δ hmem.1 hl
  have hkl' : (da, k2 ++ [Step.compL], k3) ∈
      plusDiscList Δ 𝐋𝐟 (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))) := by
    rw [mem_plusDiscList, plusStations_compL X r₀ _ da (.pairing da Lw Y Rw pp) k2]
    exact ⟨hm', hmem.2⟩
  obtain ⟨hsub', hvk'⟩ := Disc.family_sub (𝐊 r₀) Δ hvΔ _ (mem_family_of_mem_discPruned 𝐋𝐟 Δ _ hm')
  have hdk' := partsDen_at_sub hdΔ hsub'
  have hfk : ∀ a ∈ (Disc.pairing da Lw Y Rw pp).front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames :=
    front_of_mem_readCapPlus (𝐊 r₀) _ (fun _ h => h) hvΔ hsafe (by rw [hfront]; simp) hkl
  have hfda := plusPair_inner_front_old X (k := (Disc.pairing da Lw Y Rw pp, k2, k3)) rfl hvk hfk hold
  have hR : TSelReadAt (valsAt t.E (plusRootLab (𝐰𝐬 r₀) t.hE (plusHidOn X r₀ t) z))
      (frontOfNums hex.choose.v (frZ r₀ t (Disc.pairing da Lw Y Rw pp, k2, k3) z))
      (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ k2) := by
    rw [hfr]
    exact plusKey_frontVarNumsOn_readAt_keys X r₀ t h 𝐋𝐟 hvΔ hfront hdΔ hp t.hE hkl (plusHidOn X r₀ t) hex z
  have hR' : TSelReadAt (valsAt t.E (plusRootLab (𝐰𝐬 r₀) t.hE (plusHidOn X r₀ t) z))
      (frontOfNums hex'.choose.v (frZ r₀ t (da, k2 ++ [Step.compL], k3) z))
      (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ (k2 ++ [Step.compL])) := by
    rw [hfr]
    exact plusKey_frontVarNumsOn_readAt_keys X r₀ t h 𝐋𝐟 hvΔ hfront hdΔ hp t.hE hkl' (plusHidOn X r₀ t) hex' z
  have hlook : ∀ {u : List (Fin (𝐔).letters)}
      (eD : Expr (𝐔).signature u (Lw.map 𝐥𝐨 ++ ((WordNode.dualWord (portWordAt (𝐰𝐬 r₀) qp) ++
        portWordAt (𝐰𝐬 r₀) qp).map 𝐥𝐨 ++ Rw.map 𝐥𝐨))) (pD : List ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨u, _, eD⟩, pD) →
        ∃ m, plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ (k2 ++ [Step.compL]) =
          (pairFront (Lw.map 𝐥𝐨).length (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ k2)
            (closeCoords (𝐔) 𝐥𝐨 (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (portWordAt (𝐰𝐬 r₀) qp) eD hex.choose.o)).take m := by
    intro u eD pD hD
    obtain ⟨u₀, eD₀, pD₀, hD₀, hE₀, -, -⟩ :=
      plusKey_close_colourFree_on X (plusHidOn X r₀ t) h hdk hvk rfl hpp hold hex.choose hex.choose_spec
    have e := Option.some.inj (hD.symm.trans hD₀)
    have e1 := congrArg (fun x : (Σ u v, Expr (𝐔).signature u v) × List ℕ => x.1) e
    simp only at e1
    have g1 := congrArg Sigma.fst e1
    simp only at g1
    subst g1
    obtain ⟨-, g2⟩ := Sigma.mk.inj_iff.mp e1
    have g2' := eq_of_heq g2
    obtain ⟨-, g3⟩ := Sigma.mk.inj_iff.mp g2'
    have g3' := eq_of_heq g3
    subst g3'
    exact plusKeyFrontVars_close_inner_on X r₀ t 𝐋𝐟 Δ hmem.1 rfl hl hpp hex.choose_spec eD hE₀
  have hcons := plusKey_colour_drop_consistent_on X (plusHidOn X r₀ t) h hvΔ hdΔ t.hE hkl hex hinv
    (plusColourCqOn X r₀ t)
  have hline := plusKey_front_lines_on X (plusHidOn X r₀ t) (k := (da, k2 ++ [Step.compL], k3)) h hdk' hvk' hfda
    hex'.choose hex'.choose_spec
  obtain ⟨c, hval, hne⟩ := plusKeyDiscSum_close_pair_on X (plusHidOn X) frZ dfl hex h hdk hvk rfl hpp hold hex' hz
    (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ) hR hR' hlook hcons hline
  refine ⟨c, hne ?_, hval⟩
  exact plusClose_keyLegsAgree_on X hsub hex h hdk hvk rfl hpp hold hex' z _ _ (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ) hR hR'
    hlook hone hP2 (𝐊𝐋) _ _ _

set_option maxHeartbeats 16000000 in
/-- **The value of the key of a pairing of a rotation at the closed text of the disc of the root** (Lemma 14.52, Rule 3 of
the fold of Lemma 14.36): at the closed text of the flattened term of a valid disc `Δ` with empty front, its parts
denoting values, its pairings closings or rotations and safe for the readout marker, at the names of the runs, with the
front numbers of every key read at its front variables, with one start per run and the turn letters off the colour
turns linked to variables, a key of the list of the fold whose disc is a pairing of a rotation not marked by the readout
marker has, at the labels of a tuple of `Inv`, as its value a nonzero multiple of the value of the key of the paired
disc. -/
theorem plusKeyDiscSum_rotate_pair_root_on (r₀ : Record)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (t : ClosedTextOn X (𝐰𝐬 r₀) (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE) (hvΔ : Δ.Valid (𝐊 r₀)) (hfront : Δ.front (𝐊 r₀) = [])
    (hdΔ : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) (hp : PlusPairings (concreteCat X) r₀.program Δ)
    (hsafe : Δ.SafePairs (𝐊 r₀) (fun a : Letter => a.1 ∈ (concreteCat X).oldNames))
    (hfr : ∀ k' z, frZ r₀ t k' z =
      plusFrontVarNumsOn X r₀ t (plusHidOn X r₀ t) (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ k'.2.1) z)
    (hone : PlusOneStart X (𝐰𝐬 r₀) (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))))
    (hP2 : ∀ x₁ m, (x₁, m) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
        (letterCupOf (R := plusRD X (routeTyping X) (concExtra X)) 𝐥𝐨 (𝐡𝐝)) plusTabTurns
        (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) 0 0 →
      ¬ ColourTurnC (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X))) r₀.program
          (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) x₁ →
        VarLinked (P := plusDataAt X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
          (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) x₁)
    {k : PlusDiscKey X}
    (hkl : k ∈ plusDiscList Δ 𝐋𝐟 (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))}
    (hk : k.1 = .pairing da Lw Y Rw pp) (hl : 𝐋𝐟 (.pairing da Lw Y Rw pp) = false)
    (hnc : ∀ q, pp.expr ≠ CExpr.cap q)
    (hpp : pp.expr = (concreteCat X).capPorts r₀.program
      (Section14Composite.leafPorts (concreteCat X) r₀.program (WordNode.dualWord Y)))
    (hYr : (concreteCat X).Listed (WordNode.dualWord Y))
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (plusHidOn X r₀ t) k)
    (hex' : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (plusHidOn X r₀ t) (da, k.2.1 ++ [Step.compL], k.2.2))
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab (𝐰𝐬 r₀) t.hE z = some ℓ)
    (hinv : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀) t.hE words z) :
    ∃ c : (routeLetters X).K.K, c ≠ 0 ∧
      (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCqOn X) r₀ t k (words := words)).val ℓ =
        c • (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCqOn X) r₀ t (da, k.2.1 ++ [Step.compL], k.2.2)
          (words := words)).val ℓ := by
  obtain ⟨k1, k2, k3⟩ := k
  simp only at hk hex hex' hkl hfr ⊢
  subst hk
  have hmem := mem_plusDiscList.mp hkl
  obtain ⟨hsub, hvk⟩ := Disc.family_sub (𝐊 r₀) Δ hvΔ _ (mem_family_of_mem_plusDiscList hkl)
  have hdk := partsDen_at_sub hdΔ hsub
  have hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames :=
    (readCapLeaf_pairing (fun a : Letter => a.1 ∈ (concreteCat X).oldNames)).mp (by rw [hl]; simp)
  have hm' : (da, k2 ++ [Step.compL]) ∈ discPrunedFamily 𝐋𝐟 Δ :=
    discPrunedFamily_pairing_inner 𝐋𝐟 Δ hmem.1 hl
  have hkl' : (da, k2 ++ [Step.compL], k3) ∈
      plusDiscList Δ 𝐋𝐟 (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))) := by
    rw [mem_plusDiscList, plusStations_compL X r₀ _ da (.pairing da Lw Y Rw pp) k2]
    exact ⟨hm', hmem.2⟩
  obtain ⟨hsub', hvk'⟩ := Disc.family_sub (𝐊 r₀) Δ hvΔ _ (mem_family_of_mem_discPruned 𝐋𝐟 Δ _ hm')
  have hdk' := partsDen_at_sub hdΔ hsub'
  have hfk : ∀ a ∈ (Disc.pairing da Lw Y Rw pp).front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames :=
    front_of_mem_readCapPlus (𝐊 r₀) _ (fun _ h => h) hvΔ hsafe (by rw [hfront]; simp) hkl
  have hfda := plusPair_inner_front_old X (k := (Disc.pairing da Lw Y Rw pp, k2, k3)) rfl hvk hfk hold
  have hR : TSelReadAt (valsAt t.E (plusRootLab (𝐰𝐬 r₀) t.hE (plusHidOn X r₀ t) z))
      (frontOfNums hex.choose.v (frZ r₀ t (Disc.pairing da Lw Y Rw pp, k2, k3) z))
      (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ k2) := by
    rw [hfr]
    exact plusKey_frontVarNumsOn_readAt_keys X r₀ t h 𝐋𝐟 hvΔ hfront hdΔ hp t.hE hkl (plusHidOn X r₀ t) hex z
  have hR' : TSelReadAt (valsAt t.E (plusRootLab (𝐰𝐬 r₀) t.hE (plusHidOn X r₀ t) z))
      (frontOfNums hex'.choose.v (frZ r₀ t (da, k2 ++ [Step.compL], k3) z))
      (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ (k2 ++ [Step.compL])) := by
    rw [hfr]
    exact plusKey_frontVarNumsOn_readAt_keys X r₀ t h 𝐋𝐟 hvΔ hfront hdΔ hp t.hE hkl' (plusHidOn X r₀ t) hex' z
  have hlook : ∀ {u : List (Fin (𝐔).letters)}
      (eD : Expr (𝐔).signature u (Lw.map 𝐥𝐨 ++ (rotWord (𝐔) 𝐥𝐨 (WordNode.dualWord Y) ++ Rw.map 𝐥𝐨)))
      (pD : List ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨u, _, eD⟩, pD) →
        ∃ m, plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ (k2 ++ [Step.compL]) =
          (pairFront (Lw.map 𝐥𝐨).length (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ k2)
            (rotTermCoords (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (WordNode.dualWord Y) eD hex.choose.o)).take m := by
    intro u eD pD hD
    obtain ⟨u₀, eD₀, pD₀, hD₀, hE₀, -, -⟩ :=
      plusKey_rotate_colourFree_on X (plusHidOn X r₀ t) h hdk hvk rfl hpp hYr hold hex.choose hex.choose_spec
    have e := Option.some.inj (hD.symm.trans hD₀)
    have e1 := congrArg (fun x : (Σ u v, Expr (𝐔).signature u v) × List ℕ => x.1) e
    simp only at e1
    have g1 := congrArg Sigma.fst e1
    simp only at g1
    subst g1
    obtain ⟨-, g2⟩ := Sigma.mk.inj_iff.mp e1
    have g2' := eq_of_heq g2
    obtain ⟨-, g3⟩ := Sigma.mk.inj_iff.mp g2'
    have g3' := eq_of_heq g3
    subst g3'
    exact plusKeyFrontVars_rotate_inner_on X r₀ t 𝐋𝐟 Δ hmem.1 rfl hl hnc hex.choose_spec eD hE₀
  have hcons := plusKey_colour_drop_consistent_on X (plusHidOn X r₀ t) h hvΔ hdΔ t.hE hkl hex hinv
    (plusColourCqOn X r₀ t)
  have hline := plusKey_front_lines_on X (plusHidOn X r₀ t) (k := (da, k2 ++ [Step.compL], k3)) h hdk' hvk' hfda
    hex'.choose hex'.choose_spec
  obtain ⟨c, hval, hne⟩ := plusKeyDiscSum_rotate_pair_on X (plusHidOn X) frZ dfl hex h hdk hvk rfl hpp hYr hold hex' hz
    (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ) hR hR' hlook hcons hline
  refine ⟨c, hne ?_, hval⟩
  exact plusRotate_keyLegsAgree_on X hsub hex h hdk hvk rfl hpp hYr hold hex' z _ _ (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ) hR hR'
    hlook hone hP2 (𝐊𝐋) _ _ _

end SymPlGH.Paper.Section14Record

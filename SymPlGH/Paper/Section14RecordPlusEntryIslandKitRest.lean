module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitLeaf
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitStrip
public import SymPlGH.Paper.Section14RecordPlusEntryIslandRestMatch
public import SymPlGH.Paper.Section14RecordPlusEntryIslandBodyUnit

/-!
# The rest of a detached tree against the rest of its island core at the kit (Lemma 14.37, Section 14.10)

At the kit of the route, after its inclusion, the rest of a detached tree of `D⁺` (the equality tensor of one leg
followed by its tree between the identities of the two colour wires, then its rail) matches the rest of its island core
(the unit of the enlarged COPY followed by the enlarged recursion of its tree of the strand) on their island sites
(`kit_islandRest_match`): the tree matches the enlarged tree by the induction on the tree, with the product, bracketing,
strip and leaf steps at the kit; the equality tensors of one and two legs are forced; the rail of the root is the
passage block of the strand through the string of the dual items.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation
open scoped BigOperators

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

theorem sum_pairing_one {𝕜 : Type} [CommRing 𝕜] {n : ℕ} {dim : Fin n → ℕ} {a b : Fin n} (h : dim a = dim b)
    (c : WordIdx dim [a]) :
    ∑ c' : WordIdx dim [b], (if c.1.val = c'.1.val then (1 : 𝕜) else 0) * 1 = 1 := by
  obtain ⟨c1, ⟨⟩⟩ := c
  rw [Fintype.sum_eq_single ((⟨c1.val, h ▸ c1.isLt⟩ : Fin (dim b)), ())]
  · simp
  · rintro ⟨c2, ⟨⟩⟩ hne
    have : c1.val ≠ c2.val := fun heq => hne (Prod.ext (Fin.ext heq.symm) rfl)
    simp [this]

section KitRest

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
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
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐋" => routeLifted (plusTD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)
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
set_option hygiene false in
local notation "𝐭𝐛𝐥" => plusEvalTableT X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
  (kitIslandTable X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐀𝐕" => 𝐐.X.letterOf ((𝐂).colourLetter s true)
set_option hygiene false in
local notation "𝐀𝐚" => 𝐐.X.letterOf ((𝐂).colourLetter s false)
set_option hygiene false in
local notation "𝐑𝐬" => railFn (𝐋).dim (𝕋).q ((𝕋).pass s) (RouteCoupons.nameLetterOf (κ := routeKeyData X (routeTyping X)))
  (𝐐.X.letterOf ((𝐂).colourLetter s true)) (𝐐.X.letterOf ((𝐂).colourLetter s false))

variable (Θ : Equiv.Perm (ClassVariant D DL DR C) → ∀ a, Fin (𝐐.readers a) →
    Matrix ((plusTDatum X (routeTyping X) 𝐱).Reg × WordIdx (𝐋).dim [a])
      ((plusTDatum X (routeTyping X) 𝐱).Reg × WordIdx (𝐋).dim [a]) (routeLetters X).K.K)

set_option maxHeartbeats 8000000 in
/-- **The rest of a detached tree matches the rest of its island core at the kit** (Lemma 14.37): after
the inclusion of a covered detached node of a record, its rest matches the rest of the core of its island on their
island sites. -/
theorem kit_islandRest_match (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (K : RecordKit) (r : Record)
    (hb : Backward r.program) (more : WordProgram)
    (hmore : Record.evalProgram (𝐂) 𝐄 K r = (𝐂).plusProgram r.program ++ more) (starts : ℕ → ℕ → ℕ → Bool)
    (hS : StartsAux (𝐂) K r starts) :
    ∀ (env : ℕ → Option (CExpr 𝐐.R.signature)) (i : ℕ) (t : RTree) (w : ℕ)
      (incl rest r₁ tcl core : CExpr 𝐐.R.signature),
      r.exprs.getD i (.cup 0) = .detached t w → (𝐂).NodeCovered r.program K (.detached t w) →
      (𝐂).nodePlus r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) starts) K
        (r.exprLegs K) env i (.detached t w) = some (.comp incl rest) →
      evalIsland (𝐂) 𝐄 K ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) starts) r i t w =
        some (.tensor (.identity ((𝐂).emptyAddr r.program, false)) (.comp r₁ (.comp tcl core))) →
      MatchAt 𝐀 (𝐋).dim (𝐋).σ 𝐏 𝐌 𝚷 𝐐.readers Θ 𝐐.code 𝐐.readers_le 𝐐.X { 𝐐.X with table := 𝐭𝐛𝐥 }
        ((𝐂).plusProgram r.program) ((𝐂).plusProgram r.program ++ more) rest core
        (islandSites (kitForced X 𝐁 𝐕) (𝐐.code (1 : (plusTDatum X (routeTyping X) 𝐱).Perms)) rest core).1
        (islandSites (kitForced X 𝐁 𝐕) (𝐐.code (1 : (plusTDatum X (routeTyping X) 𝐱).Perms)) rest core).2 := by
  intro env i t w incl rest r₁ tcl core hi hcovd hnode heval
  set lg := (𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) starts with hlg
  obtain ⟨m, hm, -, -, -, htree⟩ := hcovd
  obtain ⟨one, two, tm, j', l, hone, htm, htwo, hl, rfl⟩ := nodePlus_detached_rest (𝐂) r.program lg K _ env hnode hm
  have hdet : evalDetached (𝐂) 𝐄 K r.program t w = some ((𝐂).side m, m.1, (𝐂).detachedP r.program t) := by
    simp only [evalDetached, hm]
    rfl
  obtain ⟨body, hbody, rfl⟩ := evalIsland_core (𝐂) 𝐄 K lg r heval hdet
  obtain ⟨ko, hko⟩ := Option.isSome_iff_exists.mp (plusCatalogue_eqOne_isSome X 𝐁 𝐕 ((𝐂).side m))
  obtain ⟨kd, hkd⟩ := Option.isSome_iff_exists.mp (plusCatalogue_eqDup_isSome X 𝐁 𝐕 ((𝐂).side m))
  obtain ⟨kt, hkt⟩ := Option.isSome_iff_exists.mp (plusCatalogue_eqTwo_isSome X 𝐁 𝐕 ((𝐂).side m))
  have hone' := occAt_eqOne_detached (𝐂) K r hS hi hm one hone
  rw [hko] at hone'
  simp only [Option.map_some, Option.getD_some] at hone'
  have hj' := treeMap_snd_eq_localWords (𝐂) r.program lg i ((𝐂).side m) t 2 tm j' htm
  rw [hj'] at htwo
  have htwo' := occAt_eqTwo_detached (𝐂) K r hS hi hm two htwo
  rw [hkt] at htwo'
  simp only [Option.map_some, Option.getD_some] at htwo'
  subst hone' htwo'
  obtain ⟨cp, hcpv, hcpP⟩ := kit_cp X 𝐁 𝐕 ((𝐂).side m) r.program hko hkd hkt
  have hcp : ∀ o i, Expr.value (𝐋).dim 𝐌 cp o i = if o.1.val = i.1.val then 1 else 0 := hcpv
  -- the letters
  have hAmem := leaf_colourLetter_mem (𝐂) ((𝐂).side m) false
  have hVmem := leaf_colourLetter_mem (𝐂) ((𝐂).side m) true
  have hct := kitCatalogue_colourLetter X 𝐁 𝐕 ((𝐂).side m) true
  have hcf := kitCatalogue_colourLetter X 𝐁 𝐕 ((𝐂).side m) false
  have hAbar : (((𝐂).colourLetter ((𝐂).side m) false).1, !((𝐂).colourLetter ((𝐂).side m) false).2) =
      (𝐂).colourLetter ((𝐂).side m) true := by
    rw [hct, hcf]; rfl
  -- the program
  have hlt : i < r.exprs.length := by
    by_contra h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hi
    cases hi
  obtain ⟨m', hm'⟩ := evalWords_prefix (𝐂) 𝐄 K r.program ((𝐂).plusProgram r.program) (r.exprs.take i)
  have good : ∀ ξ ∈ islandPortLists (𝐄.leafP r.program) ((𝐂).colourLetter ((𝐂).side m) false)
      (𝐄.decZ ((𝐂).side m)) ((𝐂).detachedP r.program t), ∀ e ∈ ξ.map Prod.fst, e < evalBase (𝐂) 𝐄 K r i := by
    intro ξ hξ e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    have hlt : p.1 < ((𝐂).plusProgram r.program).length := by
      rcases mem_islandPortLists (𝐂) r.program _ _ _ ξ hξ p hp with ⟨a, rfl⟩ | ⟨y, hy, he⟩
      · exact leafAddr_lt_plusProgram (𝐂) r.program a
      · rw [he]; exact (𝐂).detachedP_ports_lt r.program t y hy
    unfold evalBase
    rw [hm', List.length_append]
    omega
  have hpl₀ := islandPlaced_evalIsland (𝐂) 𝐄 K r hlt hi hdet good ((𝐂).emptyAddr r.program, false)
    (𝐄.labCl ((𝐂).side m) m.1) (𝐄.labCu ((𝐂).side m)) (𝐄.labDp ((𝐂).side m)) (𝐄.labSl ((𝐂).side m))
    (𝐄.labDl ((𝐂).side m)) (𝐄.decs ((𝐂).side m))
  rw [hmore] at hpl₀
  set I := islandPortsAt (𝐄.leafP r.program) ((𝐂).colourLetter ((𝐂).side m) false) (𝐄.decZ ((𝐂).side m))
    (evalBase (𝐂) 𝐄 K r i) ((𝐂).detachedP r.program t) ((𝐂).emptyAddr r.program, false)
    (𝐄.labCl ((𝐂).side m) m.1) (𝐄.labCu ((𝐂).side m)) (𝐄.labDp ((𝐂).side m)) (𝐄.labSl ((𝐂).side m))
    (𝐄.labDl ((𝐂).side m)) (𝐄.decs ((𝐂).side m)) with hI
  set W := (evalWords (𝐂) 𝐄 K r.program ((𝐂).plusProgram r.program) (r.exprs.take i)).word with hWdef
  have hW : ∀ j < ((𝐂).plusProgram r.program).length, W j = ((𝐂).plusProgram r.program).word j := fun j hj => by
    rw [hWdef, hm', word_prefix _ _ _ hj]
  have hws₂ : ∀ p : ℕ × Bool, p.1 < ((𝐂).plusProgram r.program).length →
      portWordAt ((𝐂).plusProgram r.program ++ more) p = portWordAt ((𝐂).plusProgram r.program) p :=
    fun p hp => portWordAt_append_lt _ more p hp
  have hcw1 : ∀ a ∈ (𝐂).letters, SymPlGH.Record.Direct.portWord W (𝐄.leafP r.program a) = [a] := fun a ha => by
    unfold SymPlGH.Record.Direct.portWord
    show W ((𝐂).leafAddr r.program a) = [a]
    rw [hW _ (leafAddr_lt_plusProgram (𝐂) r.program _), (𝐂).word_leafAddr r.program _ ha]
  have hisl : ∀ (k : ℕ) (ξ : List (ℕ × Bool)), (islandPortLists (𝐄.leafP r.program)
      ((𝐂).colourLetter ((𝐂).side m) false) (𝐄.decZ ((𝐂).side m)) ((𝐂).detachedP r.program t))[k]? = some ξ →
      portWordAt ((𝐂).plusProgram r.program ++ more) (islandAddr (𝐄.leafP r.program)
        ((𝐂).colourLetter ((𝐂).side m) false) (𝐄.decZ ((𝐂).side m)) (evalBase (𝐂) 𝐄 K r i)
        ((𝐂).detachedP r.program t) k, false) = SymPlGH.Record.Direct.crossWord W ξ := fun k ξ hk => by
    rw [← hmore]
    exact word_evalProgram_island (𝐂) 𝐄 K r hlt hi hdet good k ξ hk
  have hpr : portWordAt ((𝐂).plusProgram r.program ++ more) I.root =
      [((𝕋).L.strand ((𝐂).side m), true), ((𝕋).L.strand ((𝐂).side m), false)] := by
    refine (hisl 0 _ rfl).trans ?_
    simp only [SymPlGH.Record.Direct.crossWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hAbar, hcw1 _ hVmem, hcw1 _ hAmem, hct, hcf]
    rfl
  have hleg : portWordAt ((𝐂).plusProgram r.program ++ more) I.leg = enlargedLegWord ((𝕋).L.strand ((𝐂).side m)) := by
    refine (hisl 1 _ rfl).trans ?_
    simp only [legPorts, SymPlGH.Record.Direct.crossWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hAbar, hcw1 _ hVmem, hcw1 _ hAmem, hct, hcf]
    rfl
  have hleg2 : portWordAt ((𝐂).plusProgram r.program ++ more) I.leg2 =
      enlargedLegWord ((𝕋).L.strand ((𝐂).side m)) ++ enlargedLegWord ((𝕋).L.strand ((𝐂).side m)) := by
    refine (hisl 2 _ rfl).trans ?_
    simp only [legPorts, SymPlGH.Record.Direct.crossWord, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append]
    rw [hAbar, hcw1 _ hVmem, hcw1 _ hAmem, hct, hcf]
    rfl
  -- the tables
  have htbl_dp := plusEvalTableT_ne X (routeTyping X) 𝐱 (kitIslandTable X 𝐁 𝐕) (coreLabel_ne X (.dp ((𝐂).side m)))
    (enlargedLegWord ((𝕋).L.strand ((𝐂).side m)))
    (enlargedLegWord ((𝕋).L.strand ((𝐂).side m)) ++ enlargedLegWord ((𝕋).L.strand ((𝐂).side m)))
  have htbl_cu := plusEvalTableT_ne X (routeTyping X) 𝐱 (kitIslandTable X 𝐁 𝐕) (coreLabel_ne X (.cu ((𝐂).side m)))
    [((𝕋).L.strand ((𝐂).side m), true), ((𝕋).L.strand ((𝐂).side m), false)]
    (enlargedLegWord ((𝕋).L.strand ((𝐂).side m)))
  -- the tree
  have hwire : ∀ k, (𝐂).wl ((𝐂).readoutWire ((𝐂).side m) k) ≠
      [(𝐂).colourLetter ((𝐂).side m) false, (𝐂).colourLetter ((𝐂).side m) false] := by
    intro k hk
    have hmem : (𝐂).colourLetter ((𝐂).side m) false ∈ (𝐂).wl ((𝐂).readoutWire ((𝐂).side m) k) := by
      rw [hk]; exact List.mem_cons_self
    have hold := flatLetter_old X 𝐁 ((𝐂).readoutWire ((𝐂).side m) k) _ hmem
    exact (routeStrand_names X (routeTyping X) ((𝐂).side m)).2 hold
  have hdup : ∀ (j : ℕ) (c : CExpr 𝐐.R.signature),
      (j, [(𝐂).colourLetter ((𝐂).side m) false], [(𝐂).colourLetter ((𝐂).side m) false,
        (𝐂).colourLetter ((𝐂).side m) false]) ∈ (RTree.localWords (𝐂) ((𝐂).side m) t 2).1 →
      (𝐂).occAt r.program lg i j ((𝐂).eqDup ((𝐂).side m)) [(𝐂).colourLetter ((𝐂).side m) false]
        [(𝐂).colourLetter ((𝐂).side m) false, (𝐂).colourLetter ((𝐂).side m) false] = some c →
      c = (𝐂).wrapOcc r.program ((𝐂).idLegs r.program) kd [(𝐂).colourLetter ((𝐂).side m) false]
        [(𝐂).colourLetter ((𝐂).side m) false, (𝐂).colourLetter ((𝐂).side m) false] := by
    intro j c hj hc
    have := occAt_eqDup_detached (𝐂) K r hS hi hm hwire hj c hc
    rw [hkd] at this
    exact this
  obtain ⟨e, he, hT⟩ := treeMatch_treeMap (𝐂) r.program lg i ((𝐂).side m) I ((𝐂).plusProgram r.program).word
    (𝐄.decL ((𝐂).side m)) (𝐄.decZ ((𝐂).side m)) (𝐄.leafP r.program) W
    (A := 𝐀) (dim := (𝐋).dim) (σ := (𝐋).σ) (Pa := 𝐏) (mat := 𝐌) (Pi := 𝚷) (readers := 𝐐.readers) (Θ := Θ)
    (code := 𝐐.code) (hr := 𝐐.readers_le) (X := 𝐐.X) (Xe := { 𝐐.X with table := 𝐭𝐛𝐥 })
    (ws₁ := (𝐂).plusProgram r.program) (ws₂ := (𝐂).plusProgram r.program ++ more) (fc := kitForced X 𝐁 𝐕)
    (c₁ := 𝐐.code (1 : (plusTDatum X (routeTyping X) 𝐱).Perms))
    (aV := 𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) true)) (a := 𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) false))
    (R := railFn (𝐋).dim (𝕋).q ((𝕋).pass ((𝐂).side m))
      (RouteCoupons.nameLetterOf (κ := routeKeyData X (routeTyping X)))
      (𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) true)) (𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) false)))
    (cp := cp) hb (RTree.localWords (𝐂) ((𝐂).side m) t 2).1
    ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) kd [(𝐂).colourLetter ((𝐂).side m) false]
      [(𝐂).colourLetter ((𝐂).side m) false, (𝐂).colourLetter ((𝐂).side m) false]) hdup
    (fun {Fa Fb ea eb} hA hB => by
      intro u v E ps hE
      exact kit_treeMatch_prod X 𝐁 𝐕 Θ readers_complete ((𝐂).side m) hkd r.program ((𝐂).plusProgram r.program ++ more)
        𝐭𝐛𝐥 htbl_dp I.leg I.leg2 hleg hleg2 cp hcp (fun {u v} E ps hE => hA (u := u) (v := v) E ps hE)
        (fun {u v} E ps hE => hB (u := u) (v := v) E ps hE) E ps hE)
    (fun {FA FB FC e} hA hB hC h => by
      intro u v E ps hE
      exact kit_treeMatch_reassoc X 𝐁 𝐕 Θ readers_complete ((𝐂).side m) hkd r.program
        ((𝐂).plusProgram r.program ++ more) 𝐭𝐛𝐥 cp hA hB hC (fun {u v} E ps hE => h (u := u) (v := v) E ps hE) E ps hE)
    (fun {FA FB} hA hB => kit_varsAcc_dup X 𝐁 𝐕 Θ readers_complete ((𝐂).side m) hkd r.program hA hB)
    (fun p b c kk cj e hp hplc hA => by
      intro u v E ps hE
      exact kit_treeMatch_strip X 𝐁 𝐕 Θ readers_complete ((𝐂).side m) r.program ((𝐂).plusProgram r.program ++ more)
        𝐭𝐛𝐥 (fun Y _ => plusEvalTableT_ne X (routeTyping X) 𝐱 (kitIslandTable X 𝐁 𝐕) (coreLabel_ne X (.sl ((𝐂).side m)))
          _ _) cp hcp I W (𝐄.leafP r.program) (𝐄.decZ ((𝐂).side m)) ((𝐂).plusProgram r.program).word (fun _ => rfl)
        hleg (fun _ => rfl) hW p b c kk cj e hp hplc (fun {u v} E ps hE => hA (u := u) (v := v) E ps hE) E ps hE)
    (fun k p j kk F hmem hF hcov hplc => kit_treeMatch_leaf X Θ readers_complete K r _ hS hi hm ((𝐂).side m) rfl hkt
      ((𝐂).plusProgram r.program ++ more) hws₂ W hW (evalBase (𝐂) 𝐄 K r i) ((𝐂).detachedP r.program t)
      (𝐄.labCl ((𝐂).side m) m.1) (𝐄.labCu ((𝐂).side m)) (𝐄.labDp ((𝐂).side m)) (𝐄.labSl ((𝐂).side m)) cp hcp hcpP
      k p j kk F hmem hF hcov hplc)
    t 2 0 tm j' htm (fun x hx => hx) htree hpl₀
  obtain rfl : e = body := Option.some.inj (he.symm.trans hbody)
  -- the equality tensors of one and two legs
  have hcomplete : ∀ t, ∑ g, 𝚷 t g = 1 := fun t =>
    twistedResolution_complete (plusTD_laws X (routeTyping X) 𝐱) (plusTwist_laws X (routeTyping X) 𝐱) t
  have hwo := (𝐂).eqOne_words _ ko hko
  obtain ⟨Eone, po, hoX, hoV, hoZ, hoE, hoU, hon⟩ := kit_forcedWrap X 𝐁 𝐕 Θ readers_complete r.program
    (kitEqOne_liftNatural X 𝐁 𝐕 _ hko) [] [(𝐂).colourLetter ((𝐂).side m) false] (fun a ha => by cases ha)
    (fun a ha => by rw [List.mem_singleton.mp ha]; exact hAmem) (by rw [hwo.1]; rfl) (by rw [hwo.2]; rfl)
    (kit_eqOne_value X 𝐁 𝐕 _ hko)
  have hwt := (𝐂).eqTwo_words _ kt hkt
  obtain ⟨Etwo, ptw, htX, -, htZ0, htE0, htU, htn⟩ := kit_forcedWrap X 𝐁 𝐕 Θ readers_complete r.program
    (kitEqTwo_liftNatural X 𝐁 𝐕 _ hkt) [(𝐂).colourLetter ((𝐂).side m) true, (𝐂).colourLetter ((𝐂).side m) false] []
    (fun a ha => by rcases List.mem_pair.mp ha with rfl | rfl <;> assumption) (fun a ha => by cases ha)
    (by rw [hwt.1]; rfl) (by rw [hwt.2]; rfl) (kit_eqTwo_value X 𝐁 𝐕 _ hkt)
  -- the rail
  have hYok := kit_portOK_dualItems X 𝐁 𝐕 r.program _ t l htree hl
  have hold := kit_old_portsWord X 𝐁 𝐕 r.program _ hYok
  obtain ⟨WL, ERL, ERR, ps, hRL, hRR, hRv, hJ⟩ := kit_root_rail X 𝐁 𝐕 _ r.program _ hYok hold hkt
  obtain ⟨pt, rfl, htZ, htE⟩ := forcedTensor_lift hcomplete (𝐐.code (1 : (plusTDatum X (routeTyping X) 𝐱).Perms))
    htX htZ0 htE0 (fun e ps h => expandVars_noVars _ _ _ (cexprNoVars_idPorts (𝐂) r.program _) h) ERR ps hRR
  -- the head of the tree and the units
  have hTe := endsInTensor_treeMap (𝐂) r.program lg i _ (fun k kk h => kit_readoutWire_ne X 𝐁 𝐕 h) t 2 _ j' htm
  obtain ⟨f, g, rfl, hf⟩ := treeMap_head (𝐂) r.program lg i _ t 2 _ j' htm
  have hWU := wrapUnits_rest_detached (𝐂) r.program ((𝐂).idLegs r.program) ((𝐂).idLegs r.program) ko kt ((𝐂).side m)
    ((𝐂).colourPort r.program ((𝐂).side m) true) ((𝐂).colourPort r.program ((𝐂).side m) false) []
    [(𝐂).colourLetter ((𝐂).side m) false] [(𝐂).colourLetter ((𝐂).side m) true, (𝐂).colourLetter ((𝐂).side m) false] []
    f g hf ((𝐂).ports r.program (dualItems l))
  rw [hoU, htU] at hWU
  -- the unit of the enlarged COPY
  obtain ⟨Ecu, hcuX, hcu⟩ := kit_unit X 𝐁 𝐕 _ ((𝐂).plusProgram r.program ++ more) 𝐭𝐛𝐥 htbl_cu I.root I.leg hpr hleg
  have hJ' : PlainAt (𝐋).dim (𝐋).σ 𝐏 𝐌 (Expr.comp ERL ERR) := hJ
  have hRv' : ∀ o x, Expr.value (𝐋).dim 𝐌 (Expr.comp ERL ERR) o x =
      railFn (𝐋).dim (𝕋).q ((𝕋).pass ((𝐂).side m)) (RouteCoupons.nameLetterOf (κ := routeKeyData X (routeTyping X)))
        (𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) true)) (𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) false))
        ((((𝐂).ports r.program (dualItems l)).map (portWordAt ((𝐂).plusProgram r.program))).flatten.map 𝐐.X.letterOf)
        o x := hRv
  have hoV1 : ∀ c, Expr.value (𝐋).dim 𝐌 Eone c () = 1 := fun c => hoV c ()
  have hdimq : (𝐋).dim (𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) false)) =
      (𝐋).dim (𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) true)) :=
    (kit_dim_colour X 𝐁 𝐕 _ false).trans (kit_dim_colour X 𝐁 𝐕 _ true).symm
  have hCv : (portWordAt ((𝐂).plusProgram r.program) ((𝐂).colourPort r.program ((𝐂).side m) true)).map 𝐐.X.letterOf =
      [𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) true)] := by
    simp only [PlusCatalogue.colourPort, portWordAt, Bool.false_eq_true, ↓reduceIte,
      (𝐂).word_leafAddr r.program _ hVmem, List.map_cons, List.map_nil]
  have hC : (portWordAt ((𝐂).plusProgram r.program) ((𝐂).colourPort r.program ((𝐂).side m) false)).map 𝐐.X.letterOf =
      [𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) false)] := by
    simp only [PlusCatalogue.colourPort, portWordAt, Bool.false_eq_true, ↓reduceIte,
      (𝐂).word_leafAddr r.program _ hAmem, List.map_cons, List.map_nil]
  intro u v E ps hE
  exact matchAt_islandRest_of_tree (cp := cp) hcomplete readers_complete
    ((𝐂).colourPort r.program ((𝐂).side m) true) ((𝐂).colourPort r.program ((𝐂).side m) false) hCv hC
    Eone po hoX hoZ hoE ERL hRL ERR pt hRR htZ htE hJ' hRv' _ _ (kitForced_eqOne X 𝐁 𝐕 _ hko) hon
    (kitForced_eqTwo X 𝐁 𝐕 _ hkt) htn hWU (𝐄.labCu ((𝐂).side m)) I.root I.leg Ecu hcuX
    (fun _ : WordIdx (𝐋).dim [𝐐.X.letterOf ((𝐂).colourLetter ((𝐂).side m) true)] => (1 : (routeLetters X).K.K)) hcu
    (fun c => (Finset.sum_congr rfl fun c' _ => congrArg (fun z => z * (1 : (routeLetters X).K.K)) (hcp c c')).trans ((sum_pairing_one hdimq c).trans (hoV1 c).symm))
    (fun {u v} E ps hE => hT (u := u) (v := v) E ps hE) hTe rfl
    (fun {v} E' ps' h src y hl hb => unitForm_islandBody 𝐀 (𝐋).dim (𝐋).σ 𝐏 𝐌 𝚷 𝐐.readers Θ 𝐐.code 𝐐.readers_le
      hcomplete readers_complete I { 𝐐.X with table := 𝐭𝐛𝐥 }
      ((𝐂).plusProgram r.program ++ more) _ 0 _ hbody E' ps' h src y hl hb) E ps hE

set_option hygiene false in
local notation "𝐑" => routeTyping X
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

set_option maxHeartbeats 1600000 in
/-- **The alternatives of the conversion at the evaluation expression of a record at the kit** (Lemma 14.37), with the
match of the rest of every detached tree against the rest of its island core discharged at the kit
(`kit_islandRest_match`). -/
theorem privateAlternatives_evalWith_kit_closed (K : RecordKit)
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
      liftSum 𝐀 (𝐋).dim (𝐋).σ 𝐏 𝐌 𝚷 𝐐.readers 𝚯 𝐐.code 𝐐.readers_le 1 E'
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
        liftSum 𝐀 (𝐋).dim (𝐋).σ 𝐏 𝐌 𝚷 𝐐.readers 𝚯 𝐐.code 𝐐.readers_le 1 E' ps' (List.ofFn t) = 0) :
    PrivateAlternatives (wsOf := wsOf) (cOf := cOf) { 𝐐.X with table := 𝐭𝐛𝐥 }
      (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).1 (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).2 x φL hE :=
  privateAlternatives_evalWith_kit X K hK r hb x hws hc φL more hmore hE hE' hwt hcov
    (kit_islandRest_match X 𝚯 (fun l a => (𝐋).liftedReader_sum (plusTD_laws X 𝐑 𝐱) _ _ l a) K r hb more hmore
      (Record.runStarts 𝐂 K r) (startsAux_runStarts 𝐂 K r))
    prop hφ hUnone hUsome

end KitRest

end SymPlGH.Paper.Section14Record

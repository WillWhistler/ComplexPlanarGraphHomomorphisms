module

public import SymPlGH.Paper.Section14PlusRotRegroupInWord
public import SymPlGH.Paper.Section14PlusRotSeamDLeaves
public import SymPlGH.Paper.Section14PlusRotSideCounts

/-!
# The regrouping at a map of a rotated form of a record, for all keys of the disc of its map (Lemma 14.36, with Lemma 14.43)

The summed term at the unit of a compressed expression with keys reads only the values of the keys at the positions of
its variables (`denC_congr_keys`). The keys of the disc of the map come last, both in the disc with the seams and in its
regrouping, and both count the variables of the disc of the map after those of their own pieces (`rotDiscKeysS_rel`,
`rotChainKeys_count`). So a list of keys of the disc of the map of any length may be cut or filled up to the number of
its variables with a key that the valuation leaves unset (`denC_pad`), and the regrouping for the keys of the right
length gives it for all keys (`rotRegroup_core`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

section Codes

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} (Dt : PTData S d) (X : CompressedExpansion S) (ws : WordProgram)

/-- **The summed term at the unit reads the keys only at the variables**: two valuations and lists of keys giving the
same values at the positions below the number of variables give the same summed term. -/
theorem denC_congr_keys (ρ : Dt.H) (c : CExpr S) (α α' : PlusVarKey → Option (Fin d)) (ks ks' : List PlusVarKey)
    (h : ∀ m, m < plusVarCount c → (ks[m]?).bind α = (ks'[m]?).bind α') :
    Dt.denC X ws ρ c α ks = Dt.denC X ws ρ c α' ks' := by
  unfold PTData.denC
  rcases he : CExpr.expandVars X ws c with _ | ⟨⟨u, v, e⟩, ps⟩
  · rfl
  · have hl := plusVarCount_expandVars X ws c he
    have hk : Dt.keyCodesL ρ e α ks ps = Dt.keyCodesL ρ e α' ks' ps := by
      funext j
      unfold PTData.keyCodesL
      by_cases hj : ∃ m : ℕ, ps[m]? = some j
      · rw [dif_pos hj, dif_pos hj]
        have hs := Classical.choose_spec hj
        have hlt : Classical.choose hj < ps.length := (List.getElem?_eq_some_iff.mp hs).1
        rw [h _ (hl ▸ hlt)]
      · rw [dif_neg hj, dif_neg hj]
    simp only [hk]

/-- The positions of the keys `pre ++ dk` and of `dk` cut or filled with the unset key `κ` up to `N`. -/
theorem pad_codes (pre dk : List PlusVarKey) (N : ℕ) (κ : PlusVarKey) (α : PlusVarKey → Option (Fin d))
    (hpre : κ ∉ pre) (hdk : κ ∉ dk) (m : ℕ) (hm : m < pre.length + N) :
    ((pre ++ dk)[m]?).bind α =
      ((pre ++ (dk ++ List.replicate N κ).take N)[m]?).bind (fun x => if x = κ then none else α x) := by
  by_cases h1 : m < pre.length
  · rw [List.getElem?_append_left h1, List.getElem?_append_left h1, List.getElem?_eq_getElem h1]
    have hne : pre[m] ≠ κ := fun e => hpre (e ▸ List.getElem_mem h1)
    simp [hne]
  · push_neg at h1
    rw [List.getElem?_append_right h1, List.getElem?_append_right h1]
    have ht : m - pre.length < N := by omega
    rw [List.getElem?_take_of_lt ht]
    by_cases h2 : m - pre.length < dk.length
    · rw [List.getElem?_append_left h2, List.getElem?_eq_getElem h2]
      have hne : dk[m - pre.length] ≠ κ := fun e => hdk (e ▸ List.getElem_mem h2)
      simp [hne]
    · push_neg at h2
      rw [List.getElem?_eq_none h2, List.getElem?_append_right h2, List.getElem?_replicate]
      simp only [Option.bind_none]
      rw [if_pos (by omega)]
      simp

theorem length_pad (dk : List PlusVarKey) (N : ℕ) (κ : PlusVarKey) :
    ((dk ++ List.replicate N κ).take N).length = N := by
  simp only [List.length_take, List.length_append, List.length_replicate]
  omega

/-- **The keys after a prefix may be cut or filled up to the number of the remaining variables** with a key that the
valuation leaves unset. -/
theorem denC_pad (ρ : Dt.H) (c : CExpr S) (α : PlusVarKey → Option (Fin d)) (pre dk : List PlusVarKey) (N : ℕ)
    (κ : PlusVarKey) (hc : plusVarCount c = pre.length + N) (hpre : κ ∉ pre) (hdk : κ ∉ dk) :
    Dt.denC X ws ρ c α (pre ++ dk) =
      Dt.denC X ws ρ c (fun x => if x = κ then none else α x) (pre ++ (dk ++ List.replicate N κ).take N) :=
  denC_congr_keys Dt X ws ρ c _ _ _ _ fun m hm => pad_codes pre dk N κ α hpre hdk m (hc ▸ hm)

end Codes

/-- There is a key outside any list of keys. -/
theorem exists_fresh_key (l : List PlusVarKey) : ∃ κ, κ ∉ l := by
  haveI : Infinite PlusVarKey :=
    Infinite.of_injective (fun i : ℕ => PlusVarKey.occ i 0) (fun a b h => by cases h; rfl)
  obtain ⟨κ, hκ⟩ := Infinite.exists_notMem_finset l.toFinset
  exact ⟨κ, fun h => hκ (List.mem_toFinset.mpr h)⟩

theorem forall₂_true_of_length {α β : Type} : ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length →
    List.Forall₂ (fun _ _ => True) l₁ l₂
  | [], [], _ => .nil
  | _ :: l₁, _ :: l₂, h => .cons trivial (forall₂_true_of_length l₁ l₂ (by simpa using h))
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) {d : ℕ}

/-- **The words round the disc of the map of a rotated form** with its sides `oR`, `oL`, its seams `ss`, the items
`c₁` of the target of its map and `cLt` of the target of its left side: the colour wires of the right side and the
target of the left side are listed, the adjoints of the inclusions end at their targets, two identity sides have no
seams and listed ports, the regrouped right side ends at the ports and its target, and the items `cLt` spell the target
of the left side. -/
structure RotInFacts (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (c₁ : List Item) (cLt : List Item × List Item) : Prop where
  listAR : Cat.Listed (rotSideColours Cat oR)
  listTL : Cat.Listed (sideTgt oL)
  outR : ∀ sp, oR = some sp → OutWord Cat r.program sp.adj.expr (lw sp.adj.tgt)
  outL : ∀ sp, oL = some sp → OutWord Cat r.program sp.adj.expr (lw sp.adj.tgt)
  noneNN : oR = none → oL = none →
    (∀ x ∈ ss, x = (none, none)) ∧ ∀ q ∈ rotPorts Cat r.program c₁, Cat.Listed (Cat.pws r.program [q])
  sideR : OutWord Cat r.program (rotSideRegrouped Cat r.program c₁ oR (ss.map Prod.fst))
    (lw (Cat.pws r.program (dualPorts (Cat.ports r.program c₁))) ++ lw (sideTgt oR))
  wordML : lw (P := P) (Cat.pws r.program (Cat.ports r.program cLt.2)) = lw (sideTgt oL)

/-- **The regrouping at the map of a rotated form of a record** (Lemma 14.43, the disc of the map of a form), at the
legs of the discs: from the conditions `RotRegroupHyps` at every choice of the legs, the items, the sides and the seams
that define the disc with the seams, with keys `dk` of the disc of the map as many as its variables, the summed terms at
the unit of the disc with the seams and of its regrouping agree for all keys `dk`. -/
theorem rotRegroup_core (Dt : PTData P.R.signature d) (cands : Bool → List Letter) (jA jI : Bool → ℕ → ℕ)
    {i tR tL j k : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k)
    (h : ∀ (dJ : Disc Letter (Section14Composite.Piece P)) (dk : List PlusVarKey)
      (lR lL lJ cJ cR cL cLt cRt : List Item × List Item) (oR oL : Option (RotSide P))
      (ss : List (Option (RotSide P) × Option (RotSide P))),
      dk.length = plusVarCount (flatten Cat r.program (dJ.term (plusKinds Cat r.program))) →
      InWord (Cat := Cat) (ws := r.program) (flatten Cat r.program (dJ.term (plusKinds Cat r.program)))
        (lw (sideTgt oR ++ sideTgt oL)) →
      r.exprLegs K tR = some lR → r.exprLegs K tL = some lL → r.exprLegs K j = some lJ →
      splitItems r.program k lJ.2 = some cJ →
      splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 = some cR →
      splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 = some cL →
      splitItems r.program k lL.2 = some cLt → splitItems r.program k lR.2 = some cRt →
      cJ.1.all (itemIsNode r.program) = true →
      rotSidePieces Cat r.program (Record.discLeg Cat K r) K i 0 3
        (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1))) (itemsWord r.program cR.1)
        (itemsWord r.program cRt.2) = some oR →
      rotSidePieces Cat r.program (Record.discLeg Cat K r) K i 1 2
        (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1))) (itemsWord r.program cL.1)
        (itemsWord r.program cLt.2) = some oL →
      seamsOf Cat r.program (Record.discLeg Cat K r) cands i oR oL (rotPorts Cat r.program cJ.1) 1
        ((rotPorts Cat r.program cJ.1).length - 1) = some ss →
      RotRegroupHyps Cat r.program Dt oR oL ss cJ.1 cJ.2 cR cL cLt dJ
        (rotSideInclKeys (Record.discLeg Cat K r) i 0 true (Cat.ports r.program cJ.1).length oR)
        (rotSideInclKeys (Record.discLeg Cat K r) i 1 false (Cat.ports r.program cJ.1).length oL)
        (rotSideAdjKeys (Record.discLeg Cat K r) i 2 oL) (rotSideAdjKeys (Record.discLeg Cat K r) i 3 oR) dk
        (seamKA i jA true) (seamKI i jI true) (seamKA i jA false) (seamKI i jI false))
    (hF : ∀ (lR lL lJ cJ cR cL cLt cRt : List Item × List Item) (oR oL : Option (RotSide P))
      (ss : List (Option (RotSide P) × Option (RotSide P))),
      r.exprLegs K tR = some lR → r.exprLegs K tL = some lL → r.exprLegs K j = some lJ →
      splitItems r.program k lJ.2 = some cJ →
      splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 = some cR →
      splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 = some cL →
      splitItems r.program k lL.2 = some cLt → splitItems r.program k lR.2 = some cRt →
      cJ.1.all (itemIsNode r.program) = true →
      rotSidePieces Cat r.program (Record.discLeg Cat K r) K i 0 3
        (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1))) (itemsWord r.program cR.1)
        (itemsWord r.program cRt.2) = some oR →
      rotSidePieces Cat r.program (Record.discLeg Cat K r) K i 1 2
        (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1))) (itemsWord r.program cL.1)
        (itemsWord r.program cLt.2) = some oL →
      seamsOf Cat r.program (Record.discLeg Cat K r) cands i oR oL (rotPorts Cat r.program cJ.1) 1
        ((rotPorts Cat r.program cJ.1).length - 1) = some ss →
      RotInFacts Cat r oR oL ss cJ.1 cLt) :
    ∀ (dJ Δ' : Disc Letter (Section14Composite.Piece P)) (dk : List PlusVarKey) (c : CExpr P.R.signature),
      rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K) (some dJ) i tR tL j k = some Δ' →
      rotMapRegrouped Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K) (some dJ) i tR tL j k = some c →
      ∀ ρ α,
        Dt.denC P.X (Cat.plusProgram r.program) ρ (flatten Cat r.program (Δ'.term (plusKinds Cat r.program))) α
            (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) jA jI i tR tL j k dk) =
          Dt.denC P.X (Cat.plusProgram r.program) ρ c α
            (rotRegroupedKeys Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) jA jI i tR tL j k dk) := by
  intro dJ Δ' dk c hΔ hc ρ α
  obtain ⟨κ, hκ⟩ := exists_fresh_key
    (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) jA jI i tR tL j k dk ++
      rotRegroupedKeys Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) jA jI i tR tL j k dk)
  have cntD := (rotDiscKeysS_rel Cat K r cands (fun _ _ => True) (fun _ _ _ => trivial) i tR tL j k dJ Δ'
    (List.replicate (plusVarCount (flatten Cat r.program (dJ.term (plusKinds Cat r.program)))) κ) hi
    (forall₂_true_of_length _ _ (by rw [List.length_replicate, plusVarCount_eq_length])) hΔ).length_eq
  rw [← plusVarCount_eq_length] at cntD
  rcases hlR : (r.exprLegs K) tR with _ | lR
  · simp [rotMapDisc', hlR] at hΔ
  rcases hlL : (r.exprLegs K) tL with _ | lL
  · simp [rotMapDisc', hlR, hlL] at hΔ
  rcases hlJ : (r.exprLegs K) j with _ | lJ
  · simp [rotMapDisc', hlR, hlL, hlJ] at hΔ
  rcases hcJ : splitItems r.program k lJ.2 with _ | cJ
  · simp [rotMapDisc', hlR, hlL, hlJ, hcJ] at hΔ
  rcases hcR : splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 with _ | cR
  · simp [rotMapDisc', hlR, hlL, hlJ, hcJ, hcR] at hΔ
  rcases hcL : splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 with _ | cL
  · simp [rotMapDisc', hlR, hlL, hlJ, hcJ, hcR, hcL] at hΔ
  rcases hcLt : splitItems r.program k lL.2 with _ | cLt
  · simp [rotMapDisc', hlR, hlL, hlJ, hcJ, hcR, hcL, hcLt] at hΔ
  rcases hcRt : splitItems r.program k lR.2 with _ | cRt
  · simp [rotMapDisc', hlR, hlL, hlJ, hcJ, hcR, hcL, hcLt, hcRt] at hΔ
  by_cases hall : cJ.1.all (itemIsNode r.program) = true
  swap
  · simp [rotMapDisc', hlR, hlL, hlJ, hcJ, hcR, hcL, hcLt, hcRt, hall] at hΔ
  rcases hoR : rotSidePieces Cat r.program (Record.discLeg Cat K r) K i 0 3 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
      (itemsWord r.program cR.1) (itemsWord r.program cRt.2) with _ | oR
  · simp [rotMapDisc', hlR, hlL, hlJ, hcJ, hcR, hcL, hcLt, hcRt, hall, hoR] at hΔ
  rcases hoL : rotSidePieces Cat r.program (Record.discLeg Cat K r) K i 1 2 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
      (itemsWord r.program cL.1) (itemsWord r.program cLt.2) with _ | oL
  · simp [rotMapDisc', hlR, hlL, hlJ, hcJ, hcR, hcL, hcLt, hcRt, hall, hoR, hoL] at hΔ
  rcases hss : seamsOf Cat r.program (Record.discLeg Cat K r) cands i oR oL (rotPorts Cat r.program cJ.1) 1 ((rotPorts Cat r.program cJ.1).length - 1) with _ | ss
  · simp [rotMapDisc', hlR, hlL, hlJ, hcJ, hcR, hcL, hcLt, hcRt, hall, hoR, hoL, hss] at hΔ
  simp only [rotMapDisc', hlR, hlL, hlJ, hcJ, hcR, hcL, hcLt, hcRt, hall, hoR, hoL, hss, if_true, Option.map_some,
    Option.some.injEq] at hΔ
  simp only [rotMapRegrouped, hlR, hlL, hlJ, hcJ, hcR, hcL, hcLt, hcRt, hall, hoR, hoL, hss, if_true, Option.map_some,
    Option.some.injEq] at hc
  subst hΔ hc
  simp only [rotDiscKeysS, rotRegroupedKeys, hlR, hlL, hlJ, hcJ, hcR, hcL, hcLt, hcRt, hall, hoR, hoL, if_true]
    at hκ cntD ⊢
  -- a disc of the map starting elsewhere: neither side expands
  by_cases hin : InWord (Cat := Cat) (ws := r.program) (flatten Cat r.program (dJ.term (plusKinds Cat r.program)))
      (lw (sideTgt oR ++ sideTgt oL))
  swap
  · have F := hF lR lL lJ cJ cR cL cLt cRt oR oL ss hlR hlL hlJ hcJ hcR hcL hcLt hcRt hall hoR hoL hss
    have eL : ∀ ks, Dt.denC P.X (Cat.plusProgram r.program) ρ
        (flatten Cat r.program ((rotDisc' Cat r.program oR oL ss cJ.1 cJ.2 dJ).term (plusKinds Cat r.program))) α ks =
          none := by
      intro ks
      unfold PTData.denC
      split
      · rename_i heq
        exact absurd (inWord_of_rotDisc' oR oL ss cJ.1 cJ.2 dJ F.listAR F.listTL F.outR F.outL F.noneNN
          (by simp [Exp, heq])) hin
      · rfl
    have eR : ∀ ks, Dt.denC P.X (Cat.plusProgram r.program) ρ
        (rotRegroupedE Cat r.program oR oL (ss.map Prod.fst) (ss.map Prod.snd) cJ cR cL cLt
          (flatten Cat r.program (dJ.term (plusKinds Cat r.program)))) α ks = none := by
      intro ks
      unfold PTData.denC
      split
      · rename_i heq
        exact absurd (inWord_of_rotRegroupedE oR oL (ss.map Prod.fst) (ss.map Prod.snd) cJ cR cL cLt _ F.sideR F.wordML (by simp [Exp, heq])) hin
      · rfl
    rw [eL, eR]
  -- the counts of the two sides
  set N := plusVarCount (flatten Cat r.program (dJ.term (plusKinds Cat r.program))) with hN
  have sR := rotSidePieces_spec Cat r.program (Record.discLeg Cat K r) hoR
  have sL := rotSidePieces_spec Cat r.program (Record.discLeg Cat K r) hoL
  have cntL := rotChainKeys_count Cat cands hi false (c₁ := cJ.1) (o := oL) (oO := oR) sL hss jA jI
  have cntR := rotChainKeys_count Cat cands hi true (c₁ := cJ.1) (o := oR) (oO := oL) sR hss jA jI
  simp only [Bool.false_eq_true, if_false, if_true] at cntL cntR
  rw [denC_pad Dt _ _ ρ _ α _ dk N κ ?hD ?pD ?kD, denC_pad Dt _ _ ρ _ α _ dk N κ ?hR ?pR ?kR]
  case pD => exact fun hm => hκ (List.mem_append_left _ (List.mem_append_left _ hm))
  case kD => exact fun hm => hκ (List.mem_append_left _ (List.mem_append_right _ hm))
  case pR => exact fun hm => hκ (List.mem_append_right _ (List.mem_append_left _ hm))
  case kR => exact fun hm => hκ (List.mem_append_left _ (List.mem_append_right _ hm))
  case hD =>
    rw [← cntD]
    simp only [List.length_append, List.length_replicate, List.length_flatMap, seamKeys, List.length_cons,
      List.length_nil]
  case hR =>
    simp only [rotRegroupedE, plusVarCount, plusVarCount_idPorts, plusVarCount_cupPorts, plusVarCount_capPorts,
      List.length_append, cntL, cntR]
    omega
  -- the regrouping at the keys of the right length
  set dk' := (dk ++ List.replicate N κ).take N
  set α' : PlusVarKey → Option (Fin d) := fun x => if x = κ then none else α x
  have H := h dJ dk' lR lL lJ cJ cR cL cLt cRt oR oL ss (length_pad dk N κ) hin hlR hlL hlJ hcJ hcR hcL hcLt hcRt hall
    hoR hoL hss
  have D := deq_rotDisc_regrouped Cat r.program Dt oR oL ss cJ.1 cJ.2 cR cL cLt dJ _ _ _ _ dk' _ _ _ _ H ρ α'
  obtain ⟨hlen, hcons⟩ := seamsOf_length_sides Cat r.program (Record.discLeg Cat K r) cands i oR oL
    (rotPorts Cat r.program cJ.1) _ 1 ss hss
  have hQne := rotPorts_ne_nil Cat r.program cJ.1
  rw [optK_inclKeys, optK_inclKeys, optK_adjKeys, optK_adjKeys,
    wrapsK_eq i jA jI oR oL ss _ 1 hQne hlen hcons,
    sideChainK_eq i jA jI false oL Prod.snd ss _ 1 hQne hlen (fun x hx => (hcons x hx).2),
    sideChainK_eq i jA jI true oR Prod.fst ss _ 1 hQne hlen (fun x hx => (hcons x hx).1)] at D
  convert D using 2
  · simp only [seamOrder, filter_range_ne_zero, List.flatMap_append, List.append_assoc]
  · rcases oR with _ | sR <;> rcases oL with _ | sL <;>
      simp only [rotChainKeys, filter_range_ne_zero, rotSideInclKeys, rotSideAdjKeys, Option.isSome_none,
        Option.isSome_some, if_true, if_false, Bool.false_eq_true, List.nil_append, List.append_nil, List.append_assoc]

end SymPlGH.Paper.Section14Record

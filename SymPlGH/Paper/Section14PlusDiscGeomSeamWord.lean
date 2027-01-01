module

public import SymPlGH.Paper.Section14PlusDiscGeomSeamSound

/-!
# The strings of the keys of the wraps of the discs with seams (Lemma 14.36)

In a closed run, the string of every entry of `Record.wrapEs'` that is not empty is the port word of the node of its
key, read along the side of its occurrence (`Record.GoodW`): the side is the orientation `rev` of the occurrence of
`D⁺` of the key (`Record.occOf`). At the own occurrence of a cup it is the side of the cup; at a block of a cut
string it is the side of the block, which differs from that of the cup at every dual passed by the cut.

* `Record.wrapEs'_soundW`: the keys of every node standing in `D⁺` carry the strings of their entries;
* `Record.wrapKeys'_soundW`: every entry of `Record.wrapKeys'` has a key whose port word is a string of an entry at its
  position.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- **The side of the occurrence of a key**: the orientation of its occurrence of `D⁺`. -/
def Record.keySide (k : OccKey) : Bool := (Record.occOf Cat K r k.2).rev

/-- **An entry whose key carries its string**: if its string is not empty, it is the port word of the node of its key,
read along the side of the occurrence of the key. -/
def Record.GoodW (x : GeomEntry) : Prop :=
  x.2.1 ≠ [] → x.2.1 = portWordAt (Record.tws Cat K r) (x.2.2.1, Record.keySide Cat K r x.2.2)

theorem goodW_prefE {es : List GeomEntry} (h : ∀ x ∈ es, Record.GoodW Cat K r x) (pre : List Step) :
    ∀ x ∈ prefE pre es, Record.GoodW Cat K r x := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact h y hy

/-- The side of the own occurrence of a cup is the side of the cup. -/
theorem keySide_ownKey (q : ℕ × Bool) (o : ℕ) : Record.keySide Cat K r (ownKey q o) = q.2 := by
  simp only [Record.keySide, ownKey, Record.occOf, Record.occB, decB_encB]

/-- **The own occurrence at a cup** carries the port word of the cup. -/
theorem goodW_ownKey {q : ℕ × Bool} {o : ℕ} (pos : List Step) {X : Word}
    (hX : X ≠ [] → X = portWordAt (Record.tws Cat K r) q) : Record.GoodW Cat K r (pos, X, ownKey q o) := by
  intro hne
  show X = portWordAt (Record.tws Cat K r) ((ownKey q o).1, Record.keySide Cat K r (ownKey q o))
  rw [keySide_ownKey]
  exact hX hne

section Closed

variable (wl : ℕ → Word) (hf : Cat.flat r.program = flatD wl r.program)
  (ha : Cat.flatAddr r.program = flatAddrD wl r.program) (hb : Backward r.program)
  (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root)
  (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program)

include hf ha hb htr hcov hc hinv hflat in
/-- **The blocks of a cut string at a cup** carry their strings, read along the sides of the blocks. -/
theorem goodW_crossWrapsE {o i : ℕ} {b : Bool} (hi : i < r.program.length)
    (hcup : (o, CExpr.cup (Cat.flatAddr r.program i, b)) ∈ leavesFrom (Record.plusD Cat K r) 0) (cuts : List ℕ) :
    ∀ x ∈ crossWrapsE Cat r o i b cuts, Record.GoodW Cat K r x := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  have ht' := List.mem_range.mp ht
  set q := (refsCut Cat r.program (i + 1) i b cuts).getD t (0, false) with hqdef
  have hq : (refsCut Cat r.program (i + 1) i b cuts)[t]? = some q := by
    rw [hqdef, List.getD_eq_getElem _ _ ht', List.getElem?_eq_getElem ht']
  have hqi := p36_refsCut_bound Cat r.program hb (i + 1) i b cuts hi q (List.mem_of_getElem? hq)
  have hX : Cat.pws r.program [(Cat.flatAddr r.program q.1, q.2)] =
      portWordAt (Record.tws Cat K r) (Cat.flatAddr r.program q.1, q.2) := by
    rw [wrap_pws_flat_single Cat r hqi]; exact wrap_oflat_word (K := K) hqi q.2
  intro hne
  simp only at hne
  rw [wrap_pws_flat_single Cat r hqi] at hne
  obtain ⟨a, hz', -, -, -, -, -, -, hrev, -⟩ :=
    wrapRefs_get wl hf ha hb htr hcov hc hinv hflat hi hcup cuts hq hne
  have hg' : (wrapRefs Cat r o i b cuts).getD t ((0, false), ([], 0)) = (q, a) := by
    rw [List.getD_eq_getElem?_getD, hz', Option.getD_some]
  show Cat.pws r.program [(Cat.flatAddr r.program q.1, q.2)] = portWordAt (Record.tws Cat K r)
    ((wrapBlockKey Cat r o i b cuts t).1, Record.keySide Cat K r (wrapBlockKey Cat r o i b cuts t))
  simp only [wrapBlockKey, hg', Record.keySide]
  rw [hrev, hX]

include hf ha hb htr hcov hc hinv hflat in
theorem goodW_detReadE (i : ℕ) (s : Bool) (k : ℕ) : ∀ (d p j o : ℕ) (G : List ℕ), p < r.program.length →
    WrapReadAt Cat K r i s k d p j o → ∀ x ∈ Record.detReadE Cat K r k d p o G, Record.GoodW Cat K r x
  | 0, p, j, o, G, _, _ => by simp [Record.detReadE]
  | d + 1, p, j, o, G, hp, h => by
      intro x hx
      rcases hs : readoutSplit r.program p with _ | ⟨a, b⟩
      · simp [Record.detReadE, hs] at hx
      simp only [Record.detReadE, hs, List.mem_append] at hx
      obtain ⟨hcup, hnext⟩ := h.step hs
      obtain ⟨hap, hbp⟩ := PlusCatalogue.readoutSplit_kids_lt hb p hp hs
      rcases hx with hx | hx
      · exact goodW_crossWrapsE Cat K r wl hf ha hb htr hcov hc hinv hflat (by omega) hcup _ x hx
      · exact goodW_prefE Cat K r (goodW_detReadE i s k d b j (o + 16) _ (by omega) hnext) _ x hx

include hf ha hb htr hcov hc hinv hflat in
mutual
theorem goodW_detTreeE (i : ℕ) (s : Bool) : ∀ (t : RTree) (j o : ℕ) (G : List ℕ), TreeNodesIn r.program t →
    WrapTreeAt Cat K r i s t j o → ∀ x ∈ Record.detTreeE Cat K r i s t j o G, Record.GoodW Cat K r x
  | .equality cs, j, o, G, hn, h => by
      simp only [Record.detTreeE]
      exact goodW_detForestE i s cs j o G hn h.equality
  | .crossing _ p inv c, j, o, G, hn, h => by
      obtain ⟨hcup, hnext⟩ := h.crossing
      intro x hx
      simp only [Record.detTreeE, List.mem_append] at hx
      rcases hx with hx | hx
      · exact goodW_crossWrapsE Cat K r wl hf ha hb htr hcov hc hinv hflat hn.1 hcup _ x hx
      · exact goodW_prefE Cat K r (goodW_detTreeE i s c j (o + 16) _ hn.2 hnext) _ x hx
  | .readout _ k p d, j, o, G, hn, h => by
      simp only [Record.detTreeE]
      exact goodW_detReadE Cat K r wl hf ha hb htr hcov hc hinv hflat i s k d p j o G hn h.readout
  | .corner _, j, o, G, _, _ => by simp [Record.detTreeE]

theorem goodW_detForestE (i : ℕ) (s : Bool) : ∀ (ts : RForest) (j o : ℕ) (G : List ℕ), ForestNodesIn r.program ts →
    WrapForestAt Cat K r i s ts j o → ∀ x ∈ Record.detForestE Cat K r i s ts j o G, Record.GoodW Cat K r x
  | .nil, j, o, G, _, _ => by simp [Record.detForestE]
  | .cons t .nil, j, o, G, hn, h => by
      simp only [Record.detForestE]
      exact goodW_detTreeE i s t j o G hn.1 h.single
  | .cons t (.cons t' ts), j, o, G, hn, h => by
      obtain ⟨tj, rj, htj, hrj, hR, hT⟩ := h.cons
      intro x hx
      simp only [Record.detForestE, htj, hrj, Option.map_some, Option.getD_some, List.mem_append] at hx
      rcases hx with hx | hx
      · exact goodW_prefE Cat K r (goodW_detForestE i s (.cons t' ts) tj.2 (o + 6) G hn.2 hR) _ x hx
      · exact goodW_prefE Cat K r (goodW_detTreeE i s t (j + 1) _ _ hn.1 hT) _ x hx
end

end Closed

/-- **The keys of the node `i` carry the strings of their entries in the family with seams**, where its disc and its
construction (C1) exist. -/
def Record.SoundAtW (i o : ℕ) : Prop :=
  (∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ → ∀ x ∈ (Record.wrapEs' Cat K r leg cands i o).1,
      Record.GoodW Cat K r x) ∧
    (∀ b, (Record.partsAt' Cat leg cands K r i).body = some b → ∀ x ∈ (Record.wrapEs' Cat K r leg cands i o).2,
      Record.GoodW Cat K r x)

section ClosedNodes

variable (wl : ℕ → Word) (hf : Cat.flat r.program = flatD wl r.program)
  (ha : Cat.flatAddr r.program = flatAddrD wl r.program) (hb : Backward r.program)
  (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root)
  (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program)
  (hwt : r.WellTyped K) (hlin : r.ExprsLinear) (hs : ExprsTgtShape r.exprs)

include hf ha hb htr hcov hc hinv hflat hwt hlin hs in
/-- **In a closed run the keys of every node standing in `D⁺` carry the strings of their entries** in the family with
seams. -/
theorem Record.wrapEs'_soundW : ∀ i o, WrapNodeAt Cat K r i o → Record.SoundAtW Cat K r leg cands i o := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro o hw
  by_cases hi : i < r.exprs.length
  swap
  · rw [Record.SoundAtW, partsAt'_of_ge Cat leg cands K r (Nat.le_of_not_lt hi)]
    exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  have hsub : ∀ (E : ENode) (a : ℕ) (p : List Step), r.exprs[i]? = some E → WrapChild E a p →
      (∀ Δ, (Record.envParts' Cat leg cands K r i a).disc = some Δ → ∀ x ∈
        (if a < i then Record.wrapEs' Cat K r leg cands a (Record.childOff Cat K r i p o) else ([], [])).1,
          Record.GoodW Cat K r x) ∧
      (∀ b, (Record.envParts' Cat leg cands K r i a).body = some b → ∀ x ∈
        (if a < i then Record.wrapEs' Cat K r leg cands a (Record.childOff Cat K r i p o) else ([], [])).2,
          Record.GoodW Cat K r x) := by
    intro E a p hE hch
    obtain ⟨hai, hwa⟩ := Record.childAt Cat K r hw hE hch
    simp only [Record.envParts', hai, ↓reduceIte]
    exact ih a hai _ hwa
  have hE0 : r.exprs[i]? = some r.exprs[i] := List.getElem?_eq_getElem hi
  rw [Record.SoundAtW, partsAt'_eq_env Cat leg cands K r i hi, Record.wrapEs']
  simp only [hi, ↓reduceDIte, dite_eq_ite]
  generalize r.exprs[i] = E at hE0 ⊢
  by_cases hrm : ∃ tR tL j k, E = .rotMap tR tL j k
  · obtain ⟨tR, tL, j, k, rfl⟩ := hrm
    rw [nodePartsWith_rotMap]
    split
    · rename_i Δ hΔ
      unfold rotMapDisc' at hΔ
      rcases hdJ : (Record.envParts' Cat leg cands K r i j).disc with _ | dJ
      · simp [hdJ] at hΔ
      rcases hR : r.exprLegs K tR with _ | lR
      · simp [hdJ, hR] at hΔ
      rcases hL : r.exprLegs K tL with _ | lL
      · simp [hdJ, hR, hL] at hΔ
      rcases hJ : r.exprLegs K j with _ | lJ
      · simp [hdJ, hR, hL, hJ] at hΔ
      simp only [hdJ, hR, hL, hJ] at hΔ ⊢
      rcases hcJ : splitItems r.program k lJ.2 with _ | cJ
      · simp [hcJ] at hΔ
      rcases hcR : splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 with _ | cR
      · simp [hcJ, hcR] at hΔ
      rcases hcL : splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 with _ | cL
      · simp [hcJ, hcR, hcL] at hΔ
      rcases hcLt : splitItems r.program k lL.2 with _ | cLt
      · simp [hcJ, hcR, hcL, hcLt] at hΔ
      rcases hcRt : splitItems r.program k lR.2 with _ | cRt
      · simp [hcJ, hcR, hcL, hcLt, hcRt] at hΔ
      simp only [hcJ, hcR, hcL, hcLt, hcRt] at hΔ ⊢
      split_ifs at hΔ with hall
      rcases hoR : rotSidePieces Cat r.program leg K i 0 3
          (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
          (itemsWord r.program cR.1) (itemsWord r.program cRt.2) with _ | oR
      · simp [hoR] at hΔ
      rcases hoL : rotSidePieces Cat r.program leg K i 1 2
          (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
          (itemsWord r.program cL.1) (itemsWord r.program cLt.2) with _ | oL
      · simp [hoR, hoL] at hΔ
      rcases hss : seamsOf Cat r.program leg cands i oR oL (rotPorts Cat r.program cJ.1) 1
          ((rotPorts Cat r.program cJ.1).length - 1) with _ | ss
      · simp [hoR, hoL, hss] at hΔ
      simp only [hss]
      have hin := (hsub _ j [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] hE0 .rotMap).1 dJ hdJ
      have hE : ∀ x ∈ rotMapE' Cat r.program oR oL ss cJ.1 (o + max 1 (Cat.ports r.program (cR.1 ++ cL.1)).length)
          (if j < i then Record.wrapEs' Cat K r leg cands j
            (Record.childOff Cat K r i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)
            else ([], [])).1, Record.GoodW Cat K r x := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
          have ht' := List.mem_range.mp ht
          refine goodW_ownKey Cat K r _ fun hne => ?_
          have hq : (rotPorts Cat r.program cJ.1)[t]? =
              some ((rotPorts Cat r.program cJ.1).getD t (0, false)) := by
            rw [List.getD_eq_getElem _ _ ht', List.getElem?_eq_getElem ht']
          exact (hw.rotMap_cup hE0 hR hL hJ hcJ hcR hcL hall hq hne).word
        · exact goodW_prefE Cat K r hin _ x hx
      exact ⟨fun _ _ => hE, fun _ _ => goodW_prefE Cat K r hE _⟩
    · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  have hne : ∀ tR tL j k, E ≠ .rotMap tR tL j k := fun a b c d h => hrm ⟨a, b, c, d, h⟩
  rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ hne]
  cases E with
  | cup p =>
      have hp : p < r.program.length := by
        obtain ⟨src, tgt, hl, -, -, hin⟩ := hwt i hi
        obtain ⟨env, henv⟩ := exprLegs_eq_legs K r i hi
        obtain ⟨hi', he⟩ := List.getElem?_eq_some_iff.mp hE0
        rw [henv, he] at hl
        simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨-, rfl⟩ := hl
        simpa [Item.InProgram] using hin (Item.node p false) (by simp)
      have hgood : Record.GoodW Cat K r ([], Cat.flatW (r.program.word p), ownKey (Cat.flatAddr r.program p, false) o) :=
        goodW_ownKey Cat K r [] fun _ => by
          show Cat.flatW (r.program.word p) = portWordAt (Cat.plusProgram r.program) (Cat.flatAddr r.program p, false)
          rw [port_flat (Cat := Cat) hp]; rfl
      refine ⟨fun _ _ x hx => ?_, fun _ _ x hx => ?_⟩
      · simp only [List.mem_singleton] at hx; subst hx; exact hgood
      · simp only [prefE, List.map_cons, List.map_nil, List.mem_singleton] at hx; subst hx; exact hgood
  | ident p =>
      simp only [nodeParts]
      exact ⟨fun _ _ x hx => by simp at hx, fun _ _ x hx => by simp at hx⟩
  | fixed t sr tg =>
      simp only [nodeParts]
      exact ⟨fun _ _ x hx => by simp at hx, fun _ _ x hx => by simp at hx⟩
  | fixedMap t sr tg =>
      simp only [nodeParts]
      exact ⟨fun _ _ x hx => by simp at hx, fun _ _ x hx => by simp at hx⟩
  | transport p w inv =>
      simp only [nodeParts]
      exact ⟨fun _ _ x hx => by simp at hx, fun _ _ x hx => by simp at hx⟩
  | juxt a b =>
      simp only [nodeParts]
      refine ⟨fun Δ hΔ x hx => ?_, fun bd hbd x hx => ?_⟩
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
        obtain ⟨da, hda, db, hdb, -⟩ := hΔ
        rcases List.mem_append.mp hx with hx | hx
        · exact goodW_prefE Cat K r ((hsub _ a [Step.tens_l] hE0 .juxtL).1 da hda) _ x hx
        · exact goodW_prefE Cat K r ((hsub _ b [Step.tens_r] hE0 .juxtR).1 db hdb) _ x hx
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
        obtain ⟨ba, hba, bb, hbb, -⟩ := hbd
        rcases List.mem_append.mp hx with hx | hx
        · exact (hsub _ a [Step.tens_l] hE0 .juxtL).2 ba hba x hx
        · exact goodW_prefE Cat K r ((hsub _ b [Step.tens_r] hE0 .juxtR).2 bb hbb) _ x hx
  | mtensor a b =>
      simp only [nodeParts]
      refine ⟨fun Δ hΔ x hx => ?_, fun bd hbd x hx => ?_⟩
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
        obtain ⟨da, hda, db, hdb, -⟩ := hΔ
        rcases List.mem_append.mp hx with hx | hx
        · exact goodW_prefE Cat K r ((hsub _ a [Step.tens_l] hE0 .mtensorL).1 da hda) _ x hx
        · exact goodW_prefE Cat K r ((hsub _ b [Step.tens_r] hE0 .mtensorR).1 db hdb) _ x hx
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
        obtain ⟨ba, hba, bb, hbb, -⟩ := hbd
        rcases List.mem_append.mp hx with hx | hx
        · exact (hsub _ a [Step.tens_l] hE0 .mtensorL).2 ba hba x hx
        · exact goodW_prefE Cat K r ((hsub _ b [Step.tens_r] hE0 .mtensorR).2 bb hbb) _ x hx
  | close a n p =>
      simp only [nodeParts]
      split
      · rename_i da cd hda hcd
        have h := goodW_prefE Cat K r ((hsub _ a [Step.compL] hE0 .close).1 da hda) [Step.compL]
        exact ⟨fun _ _ => h, fun _ _ => goodW_prefE Cat K r h _⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | scalar c a =>
      simp only [nodeParts]
      simpa using hsub _ a [] hE0 .scalar
  | apply m a =>
      simp only [nodeParts]
      obtain ⟨h1, h2⟩ := compParts_body Cat r (Record.envParts' Cat leg cands K r i a) (Record.envParts' Cat leg cands K r i m)
      have hm := hsub _ m [Step.compR] hE0 .applyR
      refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
      · obtain ⟨bb, hbb⟩ := h1 Δ hΔ
        exact goodW_prefE Cat K r (hm.2 bb hbb) _
      · obtain ⟨bb, hbb⟩ := h2 bd hbd
        exact goodW_prefE Cat K r (goodW_prefE Cat K r (hm.2 bb hbb) _) _
  | mcomp a b =>
      simp only [nodeParts, regroupParts]
      have hbm := hsub _ b [Step.compR] hE0 .mcompR
      have ham := hsub _ a [Step.compL] hE0 .mcompL
      obtain ⟨h1, h2⟩ := compParts_body Cat r (Record.envParts' Cat leg cands K r i a) (Record.envParts' Cat leg cands K r i b)
      have hcomp : (∀ Δ, (compParts Cat r.program (Record.envParts' Cat leg cands K r i a)
            (Record.envParts' Cat leg cands K r i b)).disc = some Δ →
          ∀ x ∈ prefE [Step.compR] (if b < i then Record.wrapEs' Cat K r leg cands b (Record.childOff Cat K r i [Step.compR] o)
            else ([], [])).2, Record.GoodW Cat K r x) ∧
        (∀ bd, (compParts Cat r.program (Record.envParts' Cat leg cands K r i a)
            (Record.envParts' Cat leg cands K r i b)).body = some bd →
          ∀ x ∈ prefE [Step.tens_l] (prefE [Step.compR] (if b < i then Record.wrapEs' Cat K r leg cands b
            (Record.childOff Cat K r i [Step.compR] o) else ([], [])).2), Record.GoodW Cat K r x) := by
        refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
        · obtain ⟨bb, hbb⟩ := h1 Δ hΔ
          exact goodW_prefE Cat K r (hbm.2 bb hbb) _
        · obtain ⟨bb, hbb⟩ := h2 bd hbd
          exact goodW_prefE Cat K r (goodW_prefE Cat K r (hbm.2 bb hbb) _) _
      rcases hA : (Record.envParts' Cat leg cands K r i a).disc with _ | Δa <;>
        rcases hB : (Record.envParts' Cat leg cands K r i b).port with _ | tb <;>
        rcases hT : (r.exprLegs K b).map Prod.snd with _ | T <;> simp only [] <;>
        first
        | (by_cases hc : tb.atoms = 0 ∧ GapsOK Cat r.program Δa T
           · simp only [hc, and_self, ↓reduceIte]
             have h := ham.1 Δa hA
             exact ⟨fun _ _ => h, fun _ _ => goodW_prefE Cat K r h _⟩
           · simp only [hc, ↓reduceIte]
             exact hcomp)
        | exact hcomp
  | bend a n =>
      simp only [nodeParts]
      split
      · rename_i da c hda hc
        have h := goodW_prefE Cat K r ((hsub _ a [Step.compR, Step.tens_r] hE0 .bend).1 da hda)
          [Step.compR, Step.tens_r, Step.tens_l]
        exact ⟨fun _ _ => h, fun _ _ => goodW_prefE Cat K r h _⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | rotate a k =>
      simp only [nodeParts]
      rcases hA : (Record.envParts' Cat leg cands K r i a).disc with _ | da <;>
        rcases hC : (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) with _ | c <;> simp only []
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      obtain ⟨hai, hda⟩ := envParts'_disc Cat leg cands K r hA
      obtain ⟨la, hla, hc'⟩ := Option.bind_eq_some_iff.mp hC
      have hall := rotMap_cut_nodes' hwt hlin hs hda hla hc'
      have hE : ∀ x ∈ prefE ([Step.compL] ++ p36WrapSteps c.1.length)
          (if a < i then Record.wrapEs' Cat K r leg cands a
            (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o) else ([], [])).1 ++
          rotateE Cat r.program c.1 o, Record.GoodW Cat K r x := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact goodW_prefE Cat K r
            ((hsub _ a [Step.compR, Step.compL, Step.tens_r, Step.tens_l] hE0 .rotate).1 da hA) _ x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        have hj' := List.mem_range.mp hj
        obtain ⟨pre, post, hdec, hpost⟩ := rev_decomp c.1 (Item.node 0 false) hj'
        have hmem : c.1.reverse.getD j (.node 0 false) ∈ c.1 := by
          rw [List.getD_eq_getElem _ _ (by simpa using hj')]; exact List.mem_reverse.mp (List.getElem_mem _)
        obtain ⟨p, b, hit⟩ := all_nodes_mem hall hmem
        have hp : p < r.program.length := by
          have := List.all_eq_true.mp hall _ hmem
          rw [hit] at this
          simpa [itemIsNode] using this
        rw [hit] at hdec
        have hallp : post.all (itemIsNode r.program) = true :=
          List.all_eq_true.mpr fun it h => List.all_eq_true.mp hall it (by rw [hdec]; simp [h])
        have hpl : (Cat.ports r.program post).length = j := by
          rw [ports_length_of_nodes Cat r.program post hallp, hpost]
        have hq := p36_wrapNode_index Cat r.program pre p b post
        rw [← hdec, hpl] at hq
        have hg : (dualPorts (Cat.ports r.program c.1)).getD j (0, false) = (Cat.flatAddr r.program p, !b) := by
          rw [List.getD_eq_getElem?_getD, hq, Option.getD_some]
        obtain ⟨-, -, hXw, -⟩ := p36_wrapNode_bounds Cat K r hp b
        refine goodW_ownKey Cat K r _ fun _ => ?_
        rw [hg, hit]
        exact hXw
      exact ⟨fun _ _ => hE, fun _ _ => goodW_prefE Cat K r hE _⟩
  | placeCup p a n =>
      simp only [nodeParts]
      rcases hC : (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) with _ | c <;>
        rcases hA : (Record.envParts' Cat leg cands K r i a).disc with _ | da <;> simp only [Option.map_none,
          Option.map_some]
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      obtain ⟨hai, hda⟩ := envParts'_disc Cat leg cands K r hA
      obtain ⟨la, hla, hc'⟩ := Option.bind_eq_some_iff.mp hC
      have hes := (hsub _ a [Step.compL] hE0 .placeCup).1 da hA
      obtain ⟨-, x, hx, hcup⟩ := hw.placeCup hE0 hla hc'
      have hoff : Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o =
          o + leafCount x + max 1 (Cat.ports r.program c.1).length := by
        obtain ⟨cc, hcc, -⟩ := hw
        obtain ⟨hi', he⟩ := List.getElem?_eq_some_iff.mp hE0
        have hcc' := hcc
        rw [plusAt_eq _ _ _ _ _ hi', he] at hcc'
        simp only [PlusCatalogue.nodePlus, hla, hc', hai, ↓reduceIte, hx, Option.bind_some, Option.map_some,
          Option.some.injEq] at hcc'
        have hxa : Record.xAt Cat K r i = cc := by simp [Record.xAt, hcc]
        rw [Record.childOff, hxa, ← hcc']
        simp only [compressedBase, wrap_id_count]
      rw [hoff]
      have hE : ∀ y ∈ insCupsE (plusKinds Cat r.program) da (discLetters Cat r.program c.1).length
          (cupBlocks Cat r.program p (Record.gapPlan Cat K r))
          (wrapBlockKey Cat r (o + leafCount x + max 1 (Cat.ports r.program c.1).length) p false
            (p36InsertCuts Cat r p (Record.gapPlan Cat K r)))
          (if a < i then Record.wrapEs' Cat K r leg cands a (Record.childOff Cat K r i [Step.compL] o) else ([], [])).1,
          Record.GoodW Cat K r y := by
        have hp : p < r.program.length := by
          obtain ⟨c₁, c₂, -, hlj⟩ := exprLegs_placeCup_of hwt hE0 hai (sa := la.1) (ta := la.2) hla
          obtain ⟨src, tgt, hl, -, -, hin⟩ := hwt i hi
          rw [hlj] at hl
          simp only [Option.some.injEq, Prod.mk.injEq] at hl
          obtain ⟨-, rfl⟩ := hl
          simpa [Item.InProgram] using hin (Item.node p false) (by simp)
        intro y hy hne
        rcases p36_insertCups_keys wl hf ha hb htr hcov hc hinv hflat hp hcup (Record.gapPlan Cat K r) _
            (fun _ => rfl) hy hne with ⟨z, hz, hyz⟩ | hins
        · have := hes z hz
          unfold Record.GoodW at this
          rw [hyz] at hne ⊢
          exact this hne
        · obtain ⟨j, q, -, -, -, -, -, -, -, -, -, hocc, hXw⟩ := hins
          show y.2.1 = portWordAt (Record.tws Cat K r) (y.2.2.1, (Record.occOf Cat K r y.2.2.2).rev)
          rw [hocc]
          exact hXw
      exact ⟨fun _ hΔ => by simp only [Option.some.injEq] at hΔ; subst hΔ; exact hE,
        fun _ hb => goodW_prefE Cat K r hE _⟩
  | detached t w =>
      simp only [nodeParts]
      split
      · rename_i m hm
        simp only [hm]
        split
        · rename_i Δ hΔ
          have hnodes : TreeNodesIn r.program t := by
            obtain ⟨src, tgt, hl, -, -, hin⟩ := hwt i hi
            obtain ⟨env, henv⟩ := exprLegs_eq_legs K r i hi
            obtain ⟨hi', he⟩ := List.getElem?_eq_some_iff.mp hE0
            rw [henv, he] at hl
            simp only [ENode.legs, Option.map_eq_some_iff, Prod.mk.injEq] at hl
            obtain ⟨l, hl, -, rfl⟩ := hl
            refine treeNodesIn_of_items r.program t l hl fun it hit => ?_
            have hd := hin it.dual (List.mem_append_right _ (by
              simp only [dualItems, List.mem_map, List.mem_reverse]; exact ⟨it, hit, rfl⟩))
            cases it <;> simp [Item.dual, Item.InProgram] at hd ⊢
            exact hd
          have hT := goodW_detTreeE Cat K r wl hf ha hb htr hcov hc hinv hflat i (Cat.side m) t 2
            (o + (Cat.wl m).length + 10) (Record.gapPlan Cat K r) hnodes (hw.detached hE0 hm)
          have h := goodW_prefE Cat K r hT [Step.compR, Step.tens_l]
          exact ⟨fun _ _ => h, fun _ _ => goodW_prefE Cat K r h _⟩
        · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | rotMap tR tL j k => exact absurd rfl (hne tR tL j k)

end ClosedNodes

/-! ## The slots of an occurrence on a path -/

/-- A slot of the model is a slot of `D⁺`. -/
theorem slotOf_isSome_of_slotChild {i c X : ℕ} (hi : i < Cat.n0 r.program)
    (h : (Record.ribbonDiagram Cat K r).slotChild i c = some X) : (Record.slotOf Cat K r i c).isSome := by
  unfold RibbonDiagram.slotChild at h
  rw [progNode_rd hi] at h
  unfold Record.slotOf
  cases hn : (Record.tws Cat K r).getD i .empty with
  | empty => rw [hn] at h; simp [convNode] at h
  | letter a o => rw [hn] at h; simp [convNode] at h
  | cat a b' =>
      rcases c with _ | _ | c
      · rfl
      · rfl
      · rw [hn] at h; simp [convNode] at h
  | dual a =>
      rcases c with _ | c
      · rfl
      · rw [hn] at h; simp [convNode] at h

theorem path_slots_aux (hw : (Record.ribbonDiagram Cat K r).PathsWF) :
    ∀ n Y, (Record.ribbonDiagram Cat K r).nNodes - Y = n → ∀ x ∈ (Record.ribbonDiagram Cat K r).path Y,
      ∀ e ∈ x.1, e.1 < Cat.n0 r.program ∧ (Record.slotOf Cat K r e.1 e.2).isSome := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Y hn x hx e he
  rw [RibbonDiagram.path_eq] at hx
  obtain ⟨sg, hsg, hx⟩ := List.mem_flatMap.mp hx
  cases sg with
  | own o =>
      simp only [RibbonDiagram.segPath, List.mem_singleton] at hx
      subst hx
      simp at he
  | portion P c rv =>
      obtain ⟨hlt, hP, -, hsc⟩ := hw.portion Y P c rv hsg
      have hg : (Record.ribbonDiagram Cat K r).gp Y P = (Record.ribbonDiagram Cat K r).path P :=
        RibbonDiagram.gp_of hlt hP
      have hx' : ∃ y ∈ (Record.ribbonDiagram Cat K r).path P, x = partOcc P c y := by
        cases rv <;> simp only [RibbonDiagram.segPath, hg, Bool.false_eq_true, ↓reduceIte, List.mem_reverse,
          List.mem_map] at hx <;> obtain ⟨y, hy, rfl⟩ := hx <;> exact ⟨y, hy, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hx'
      simp only [partOcc, List.mem_cons] at he
      have hP' : P < Cat.n0 r.program := by rw [nNodes_rd] at hP; exact hP
      rcases he with rfl | he
      · exact ⟨hP', slotOf_isSome_of_slotChild Cat K r hP' hsc⟩
      · exact ih _ (by omega) P rfl y hy e he

/-- **Every parent on the path of an occurrence is a node of `D⁺` with its slot.** -/
theorem path_slots (hw : (Record.ribbonDiagram Cat K r).PathsWF) {Y : ℕ} {x : Occ}
    (hx : x ∈ (Record.ribbonDiagram Cat K r).path Y) :
    ∀ e ∈ x.1, e.1 < Cat.n0 r.program ∧ (Record.slotOf Cat K r e.1 e.2).isSome :=
  path_slots_aux Cat K r hw _ Y rfl x hx

end SymPlGH.Paper.Section14Composite

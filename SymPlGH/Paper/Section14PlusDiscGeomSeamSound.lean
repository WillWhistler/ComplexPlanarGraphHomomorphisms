module

public import SymPlGH.Paper.Section14PlusDiscTextGeometrySound
public import SymPlGH.Paper.Section14PlusDiscGeomSeamCover

/-!
# The keys of the wraps of the discs with seams are occurrences on the paths (Lemma 14.36)

In a closed run, every key of an entry of `Record.wrapEs'` whose string is not empty is an occurrence of its node on the
path of the node in the ribbon diagram (`Record.GoodE`). The strings and the keys of the entries are those of the
family without seams; the seams move positions only.

* `Record.wrapEs'_sound`: the keys of every node standing in `D⁺` are good;
* `Record.wrapKeys'`: the positions and keys of the entries of the disc with seams of a node with a string that is
  not empty;
* `Record.wrapKeys'_find_sound`: **the key of a wrap** of the pruned family of the disc with seams is found at its
  position and is an occurrence of its node on the path of the node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- **The keys of the node `i` are good in the family with seams**, where its disc and its construction (C1) exist. -/
def Record.SoundAt' (i o : ℕ) : Prop :=
  (∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ → ∀ x ∈ (Record.wrapEs' Cat K r leg cands i o).1,
      Record.GoodE Cat K r x) ∧
    (∀ b, (Record.partsAt' Cat leg cands K r i).body = some b → ∀ x ∈ (Record.wrapEs' Cat K r leg cands i o).2,
      Record.GoodE Cat K r x)

/-- **The keys of the entries of the disc with seams of a node** with a string that is not empty. -/
def Record.wrapKeys' (i o : ℕ) : List (List Step × OccKey) :=
  (Record.wrapEs' Cat K r leg cands i o).1.filterMap fun e => if e.2.1 = [] then none else some (e.1, e.2.2)

theorem Record.mem_wrapKeys' {i o : ℕ} {y : List Step × OccKey} :
    y ∈ Record.wrapKeys' Cat K r leg cands i o ↔ ∃ x ∈ (Record.wrapEs' Cat K r leg cands i o).1, x.2.1 ≠ [] ∧ (x.1, x.2.2) = y := by
  unfold Record.wrapKeys'
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    by_cases h0 : x.2.1 = []
    · simp [h0] at h
    · simp only [h0, ↓reduceIte, Option.some.injEq] at h
      exact ⟨x, hx, h0, h⟩
  · rintro ⟨x, hx, h0, h⟩
    exact ⟨x, hx, by simp [h0, h]⟩

/-- **Every wrap of the pruned family of the disc with seams of a node by a string that is not empty has a key at its
position**: the first key at its position is found. -/
theorem Record.wrapKeys'_find {i o : ℕ} {Δ : Disc Letter (Piece P)} (hΔ : Record.discAt' Cat leg cands K r i = some Δ)
    (leaf : Disc Letter (Piece P) → Bool) {e : Disc Letter (Piece P) × List Step} (he : e ∈ discPrunedFamily leaf Δ)
    {S : Word} (hS : e.1.str = some S) (hne : S ≠ []) :
    ∃ k, (Record.wrapKeys' Cat K r leg cands i o).find? (fun x => decide (x.1 = e.2)) = some (e.2, k) := by
  obtain ⟨k, hk⟩ := Record.wrapEs'_pruned_cover Cat K r leg cands hΔ leaf he hS
  have hm : (e.2, k) ∈ Record.wrapKeys' Cat K r leg cands i o :=
    (Record.mem_wrapKeys' Cat K r leg cands).mpr ⟨_, hk, hne, rfl⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome (p := fun x : List Step × OccKey => decide (x.1 = e.2)).mpr ⟨_, hm, decide_eq_true rfl⟩)
  have h1 : y.1 = e.2 := by simpa using List.find?_some hy
  exact ⟨y.2, by rw [hy, ← h1]⟩

section ClosedNodes

variable (wl : ℕ → Word) (hf : Cat.flat r.program = flatD wl r.program)
  (ha : Cat.flatAddr r.program = flatAddrD wl r.program) (hb : Backward r.program)
  (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root)
  (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program)
  (hwt : r.WellTyped K) (hlin : r.ExprsLinear) (hs : ExprsTgtShape r.exprs)

include hf ha hb htr hcov hc hinv hflat hwt hlin hs in
/-- **In a closed run the keys of every node standing in `D⁺` are good in the family with seams** (the wire items at a
rotation being excluded by `rotMap_cut_nodes'`). -/
theorem Record.wrapEs'_sound : ∀ i o, WrapNodeAt Cat K r i o → Record.SoundAt' Cat K r leg cands i o := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro o hw
  by_cases hi : i < r.exprs.length
  swap
  · rw [Record.SoundAt', partsAt'_of_ge Cat leg cands K r (Nat.le_of_not_lt hi)]
    exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  have hsub : ∀ (E : ENode) (a : ℕ) (p : List Step), r.exprs[i]? = some E → WrapChild E a p →
      (∀ Δ, (Record.envParts' Cat leg cands K r i a).disc = some Δ → ∀ x ∈
        (if a < i then Record.wrapEs' Cat K r leg cands a (Record.childOff Cat K r i p o) else ([], [])).1,
          Record.GoodE Cat K r x) ∧
      (∀ b, (Record.envParts' Cat leg cands K r i a).body = some b → ∀ x ∈
        (if a < i then Record.wrapEs' Cat K r leg cands a (Record.childOff Cat K r i p o) else ([], [])).2,
          Record.GoodE Cat K r x) := by
    intro E a p hE hch
    obtain ⟨hai, hwa⟩ := Record.childAt Cat K r hw hE hch
    simp only [Record.envParts', hai, ↓reduceIte]
    exact ih a hai _ hwa
  have hE0 : r.exprs[i]? = some r.exprs[i] := List.getElem?_eq_getElem hi
  rw [Record.SoundAt', partsAt'_eq_env Cat leg cands K r i hi, Record.wrapEs']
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
            else ([], [])).1, Record.GoodE Cat K r x := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
          have ht' := List.mem_range.mp ht
          refine ⟨?_, fun hne => ?_⟩
          · show (Cat.pws r.program [(rotPorts Cat r.program cJ.1).getD t (0, false)]).length =
              ((Cat.plusProgram r.program).word ((rotPorts Cat r.program cJ.1).getD t (0, false)).1).length
            simp [PlusCatalogue.pws, length_portWordAt]
          have hq : (rotPorts Cat r.program cJ.1)[t]? =
              some ((rotPorts Cat r.program cJ.1).getD t (0, false)) := by
            rw [List.getD_eq_getElem _ _ ht', List.getElem?_eq_getElem ht']
          have hW := hw.rotMap_cup hE0 hR hL hJ hcJ hcR hcL hall hq hne
          obtain ⟨h1, h2, -⟩ := hW.occurrence htr hcov hc hinv hflat Unit
          exact ⟨h1, h2⟩
        · exact good_prefE Cat K r hin _ x hx
      exact ⟨fun _ _ => hE, fun _ _ => good_prefE Cat K r hE _⟩
    · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  have hne : ∀ tR tL j k, E ≠ .rotMap tR tL j k := fun a b c d h => hrm ⟨a, b, c, d, h⟩
  rw [nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ hne]
  cases E with
  | cup p =>
      have hleaf := hw.cup hE0
      have hp : p < r.program.length := by
        obtain ⟨src, tgt, hl, -, -, hin⟩ := hwt i hi
        obtain ⟨env, henv⟩ := exprLegs_eq_legs K r i hi
        obtain ⟨hi', he⟩ := List.getElem?_eq_some_iff.mp hE0
        rw [henv, he] at hl
        simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨-, rfl⟩ := hl
        simpa [Item.InProgram] using hin (Item.node p false) (by simp)
      have hgood : Record.GoodE Cat K r ([], Cat.flatW (r.program.word p), ownKey (Cat.flatAddr r.program p, false) o) :=
        good_ownKey Cat K r htr hcov hc hinv hflat hleaf (Cat.flatAddr_lt r.program p hp) []
          (by
            show Cat.flatW (r.program.word p) = portWordAt (Cat.plusProgram r.program) (Cat.flatAddr r.program p, false)
            rw [port_flat (Cat := Cat) hp]; rfl)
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
        · exact good_prefE Cat K r ((hsub _ a [Step.tens_l] hE0 .juxtL).1 da hda) _ x hx
        · exact good_prefE Cat K r ((hsub _ b [Step.tens_r] hE0 .juxtR).1 db hdb) _ x hx
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
        obtain ⟨ba, hba, bb, hbb, -⟩ := hbd
        rcases List.mem_append.mp hx with hx | hx
        · exact (hsub _ a [Step.tens_l] hE0 .juxtL).2 ba hba x hx
        · exact good_prefE Cat K r ((hsub _ b [Step.tens_r] hE0 .juxtR).2 bb hbb) _ x hx
  | mtensor a b =>
      simp only [nodeParts]
      refine ⟨fun Δ hΔ x hx => ?_, fun bd hbd x hx => ?_⟩
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
        obtain ⟨da, hda, db, hdb, -⟩ := hΔ
        rcases List.mem_append.mp hx with hx | hx
        · exact good_prefE Cat K r ((hsub _ a [Step.tens_l] hE0 .mtensorL).1 da hda) _ x hx
        · exact good_prefE Cat K r ((hsub _ b [Step.tens_r] hE0 .mtensorR).1 db hdb) _ x hx
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
        obtain ⟨ba, hba, bb, hbb, -⟩ := hbd
        rcases List.mem_append.mp hx with hx | hx
        · exact (hsub _ a [Step.tens_l] hE0 .mtensorL).2 ba hba x hx
        · exact good_prefE Cat K r ((hsub _ b [Step.tens_r] hE0 .mtensorR).2 bb hbb) _ x hx
  | close a n p =>
      simp only [nodeParts]
      split
      · rename_i da cd hda hcd
        have h := good_prefE Cat K r ((hsub _ a [Step.compL] hE0 .close).1 da hda) [Step.compL]
        exact ⟨fun _ _ => h, fun _ _ => good_prefE Cat K r h _⟩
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
        exact good_prefE Cat K r (hm.2 bb hbb) _
      · obtain ⟨bb, hbb⟩ := h2 bd hbd
        exact good_prefE Cat K r (good_prefE Cat K r (hm.2 bb hbb) _) _
  | mcomp a b =>
      simp only [nodeParts, regroupParts]
      have hbm := hsub _ b [Step.compR] hE0 .mcompR
      have ham := hsub _ a [Step.compL] hE0 .mcompL
      obtain ⟨h1, h2⟩ := compParts_body Cat r (Record.envParts' Cat leg cands K r i a) (Record.envParts' Cat leg cands K r i b)
      have hcomp : (∀ Δ, (compParts Cat r.program (Record.envParts' Cat leg cands K r i a)
            (Record.envParts' Cat leg cands K r i b)).disc = some Δ →
          ∀ x ∈ prefE [Step.compR] (if b < i then Record.wrapEs' Cat K r leg cands b (Record.childOff Cat K r i [Step.compR] o)
            else ([], [])).2, Record.GoodE Cat K r x) ∧
        (∀ bd, (compParts Cat r.program (Record.envParts' Cat leg cands K r i a)
            (Record.envParts' Cat leg cands K r i b)).body = some bd →
          ∀ x ∈ prefE [Step.tens_l] (prefE [Step.compR] (if b < i then Record.wrapEs' Cat K r leg cands b
            (Record.childOff Cat K r i [Step.compR] o) else ([], [])).2), Record.GoodE Cat K r x) := by
        refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
        · obtain ⟨bb, hbb⟩ := h1 Δ hΔ
          exact good_prefE Cat K r (hbm.2 bb hbb) _
        · obtain ⟨bb, hbb⟩ := h2 bd hbd
          exact good_prefE Cat K r (good_prefE Cat K r (hbm.2 bb hbb) _) _
      rcases hA : (Record.envParts' Cat leg cands K r i a).disc with _ | Δa <;>
        rcases hB : (Record.envParts' Cat leg cands K r i b).port with _ | tb <;>
        rcases hT : (r.exprLegs K b).map Prod.snd with _ | T <;> simp only [] <;>
        first
        | (by_cases hc : tb.atoms = 0 ∧ GapsOK Cat r.program Δa T
           · simp only [hc, and_self, ↓reduceIte]
             have h := ham.1 Δa hA
             exact ⟨fun _ _ => h, fun _ _ => good_prefE Cat K r h _⟩
           · simp only [hc, ↓reduceIte]
             exact hcomp)
        | exact hcomp
  | bend a n =>
      simp only [nodeParts]
      split
      · rename_i da c hda hc
        have h := good_prefE Cat K r ((hsub _ a [Step.compR, Step.tens_r] hE0 .bend).1 da hda)
          [Step.compR, Step.tens_r, Step.tens_l]
        exact ⟨fun _ _ => h, fun _ _ => good_prefE Cat K r h _⟩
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
          rotateE Cat r.program c.1 o, Record.GoodE Cat K r x := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact good_prefE Cat K r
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
        obtain ⟨-, -, -, hXl⟩ := p36_wrapNode_bounds Cat K r hp b
        refine ⟨?_, fun hne => ?_⟩
        · simp only [hit, hg, ownKey]
          exact hXl
        simp only [hit] at hne
        have hW := hw.rotate_cup hwt hE0 hla hc' hdec hne
        rw [hpl] at hW
        obtain ⟨h1, h2, -⟩ := hW.occurrence htr hcov hc hinv hflat Unit
        simp only [hit, hg, ownKey]
        exact ⟨h1, h2⟩
      exact ⟨fun _ _ => hE, fun _ _ => good_prefE Cat K r hE _⟩
  | placeCup p a n =>
      simp only [nodeParts]
      rcases hC : (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) with _ | c <;>
        rcases hA : (Record.envParts' Cat leg cands K r i a).disc with _ | da <;> simp only [hA, Option.map_none,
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
          Record.GoodE Cat K r y := by
        have hp : p < r.program.length := by
          obtain ⟨c₁, c₂, -, hlj⟩ := exprLegs_placeCup_of hwt hE0 hai (sa := la.1) (ta := la.2) hla
          obtain ⟨src, tgt, hl, -, -, hin⟩ := hwt i hi
          rw [hlj] at hl
          simp only [Option.some.injEq, Prod.mk.injEq] at hl
          obtain ⟨-, rfl⟩ := hl
          simpa [Item.InProgram] using hin (Item.node p false) (by simp)
        intro y hy
        refine ⟨?_, fun hne => ?_⟩
        · rcases insCupsE_keys (K := plusKinds Cat r.program) _ _ _ _ _ y hy with ⟨z, hz, hyz⟩ | ⟨j, hj, hyz⟩
          · have := (hes z hz).1
            simp only [hyz]
            exact this
          · rw [hyz]
            have hj2 : j < (refsCut Cat r.program (p + 1) p false (p36InsertCuts Cat r p (Record.gapPlan Cat K r))).length := by
              simpa [cupBlocks] using hj
            have := block_len Cat K r (o := o + leafCount x + max 1 (Cat.ports r.program c.1).length) hp hb
              (p36InsertCuts Cat r p (Record.gapPlan Cat K r)) hj2
            simp only [cupBlocks, List.getElem_map]
            rw [← this, List.getD_eq_getElem _ _ hj2]
        · rcases p36_insertCups_keys wl hf ha hb htr hcov hc hinv hflat hp hcup (Record.gapPlan Cat K r) _
            (fun _ => rfl) hy hne with ⟨z, hz, hyz⟩ | hins
          · have := (hes z hz).2
            simp only [hyz] at this hne ⊢
            exact this hne
          · obtain ⟨j, q, -, -, -, -, -, h1, h2, -⟩ := hins
            exact ⟨h1, h2⟩
      exact ⟨fun _ hΔ => by simp only [Option.some.injEq] at hΔ; subst hΔ; exact hE,
        fun _ hb => good_prefE Cat K r hE _⟩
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
            cases it <;> simpa [Item.dual, Item.InProgram] using hd
          have hT := good_detTreeE Cat K r wl hf ha hb htr hcov hc hinv hflat i (Cat.side m) t 2
            (o + (Cat.wl m).length + 10) (Record.gapPlan Cat K r) hnodes (hw.detached hE0 hm)
          have h := good_prefE Cat K r hT [Step.compR, Step.tens_l]
          exact ⟨fun _ _ => h, fun _ _ => good_prefE Cat K r h _⟩
        · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | rotMap tR tL j k => exact absurd rfl (hne tR tL j k)

include hf ha hb htr hcov hc hinv hflat hwt hlin hs in
/-- **Every key of the disc with seams of a node standing in `D⁺` is an occurrence on the path of its node.** -/
theorem Record.wrapKeys'_sound {i o : ℕ} (hn : WrapNodeAt Cat K r i o) {Δ : Disc Letter (Piece P)}
    (hΔ : Record.discAt' Cat leg cands K r i = some Δ) :
    ∀ y ∈ Record.wrapKeys' Cat K r leg cands i o, y.2.1 < (Record.ribbonDiagram Cat K r).nNodes ∧
      y.2.2 ∈ (Record.ribbonDiagram Cat K r).path y.2.1 := by
  intro y hy
  obtain ⟨x, hx, hne, rfl⟩ := (Record.mem_wrapKeys' Cat K r leg cands).mp hy
  exact ((Record.wrapEs'_sound Cat K r leg cands wl hf ha hb htr hcov hc hinv hflat hwt hlin hs i o hn).1 Δ hΔ x hx).2 hne

include hf ha hb htr hcov hc hinv hflat hwt hlin hs in
/-- **The key of a wrap** of the disc with seams (Rule 2 of Lemma 14.36, the occurrence half): at every wrap or bend of
the pruned family of the disc with seams of a node standing in `D⁺`, by a string that is not empty, the first key at
its position is found, and it is an occurrence of its node on the path of the node. -/
theorem Record.wrapKeys'_find_sound {i o : ℕ} (hn : WrapNodeAt Cat K r i o) {Δ : Disc Letter (Piece P)}
    (hΔ : Record.discAt' Cat leg cands K r i = some Δ) (leaf : Disc Letter (Piece P) → Bool)
    {e : Disc Letter (Piece P) × List Step} (he : e ∈ discPrunedFamily leaf Δ) {S : Word} (hS : e.1.str = some S)
    (hne : S ≠ []) :
    ∃ k, (Record.wrapKeys' Cat K r leg cands i o).find? (fun x => decide (x.1 = e.2)) = some (e.2, k) ∧
      k.1 < (Record.ribbonDiagram Cat K r).nNodes ∧ k.2 ∈ (Record.ribbonDiagram Cat K r).path k.1 := by
  obtain ⟨k, hk⟩ := Record.wrapKeys'_find Cat K r leg cands hΔ leaf he hS hne
  exact ⟨k, hk, Record.wrapKeys'_sound Cat K r leg cands wl hf ha hb htr hcov hc hinv hflat hwt hlin hs hn hΔ _
    (List.mem_of_find?_eq_some hk)⟩

end ClosedNodes

end SymPlGH.Paper.Section14Composite

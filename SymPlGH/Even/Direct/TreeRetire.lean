module

public import SymPlGH.Even.Direct.IslandEnlargedProgram
public import SymPlGH.Even.Direct.IslandEnlargedValue

/-!
# The owner of a pure closed root tree and its retirement

Lemma 14.22 (the tree is replaced by the owner `J_M` fed by the vacuum
`ω_N`), Lemma 14.37 (the enlarged recipe of an island owner), with Lemma 14.23. The owner of a pure
closed root tree of the shore `s` is the recipe `J ∘ (ω ⊗ 1)` (shore R)
or `J ∘ (1 ⊗ ω)` (shore L), `ω` a vacuum of the bank of the shore and `J` the enlarged recipe of the island owner
(`RootTree.ownerMap`, `islandJE`): the closure of the chart of the current of `ω`, the unit and the splits of the
enlarged COPY and the enlarged branches of the grafts, with the labels `lab` of the five kinds of coupon (the island
labels of the table, `ReplayTable.islandLabel`, at the replay). Its words are written after the word program of the
drawing (`islandProgramE`): the words of the plain recipe of the island owner, then those of the enlarged ports. The
retirement (`RootTree.retire`) appends them and replaces the nodes of the tree by one owner node on the contour ports
of the tree.

When the individual range of the island state `ψ` lies in the current of `ω`, the owner reads `ψ`: on valid colourings
the enlarged recipe has the value of the plain recipe `islandJ` (`islandJE_eval`, by the five laws of the labels of
Lemma 14.37), and the plain recipe on the island state reads `ψ`. So the drawing keeps its value
(`RootTree.macroDenote_retire`).

* `RootTree.ownerFits`: the words of the owner in the retired drawing, those of the plain recipe keeping their
  addresses (`IslandAddrs.Fits.of_agree`, `treeAddrs_graftsFit_of_agree`).
* `islandAt_lt`, `enlargedAt_lt`: the words of the owner lie in the new word program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-! ## The words of the plain recipe in a longer program -/

/-- The address of a written word past the end of the list is the first address. -/
theorem crossSeqAddress_of_ge (addr : ℕ → ℕ) :
    ∀ (n : ℕ) (ξs : List (List (ℕ × Bool))) (k : ℕ), ξs.length ≤ k → crossSeqAddress addr n ξs k = 0
  | _, [], k, _ => by cases k <;> rfl
  | _, _ :: _, 0, h => absurd h (by simp)
  | n, ξ :: ξs, k + 1, h => crossSeqAddress_of_ge addr _ ξs k (by simpa using h)

/-- **The words of the owner lie in the new word program.** -/
theorem islandAt_lt (ws : WordProgram) (addr : ℕ → ℕ) (N ℓ : ℕ) (t : RootTree) (i : ℕ) :
    islandAt addr ws.length ℓ t i < (ws ++ islandProgram addr ws.length N ℓ t).length := by
  have len : (ws ++ islandProgram addr ws.length N ℓ t).length =
      ws.length + 2 + (crossNodesSeq addr (ws.length + 2) (islandLists ℓ t)).length + 1 := by
    simp only [islandProgram,List.length_append,List.length_cons,List.length_nil]
    omega
  rw [len]
  unfold islandAt
  by_cases hi : i < (islandLists ℓ t).length
  · have := (crossSeqAddress_lt addr (ws.length + 2) (islandLists ℓ t) i hi).2
    omega
  · rw [crossSeqAddress_of_ge addr _ _ i (by omega)]
    omega

/-- **The words of the enlarged ports lie in the new word program.** -/
theorem enlargedAt_lt (ws : WordProgram) (addr : ℕ → ℕ) (N ℓ : ℕ) (t : RootTree) (i : ℕ) :
    enlargedAt addr ws.length N ℓ t i < (ws ++ islandProgramE addr ws.length N ℓ t).length := by
  have len : (ws ++ islandProgramE addr ws.length N ℓ t).length = ws.length +
      (islandProgram addr ws.length N ℓ t).length + (crossNodesSeq addr (ws.length +
        (islandProgram addr ws.length N ℓ t).length) (enlargedLists ℓ t)).length := by
    simp only [islandProgramE,List.length_append]
    omega
  have pos : 0 < (islandProgram addr ws.length N ℓ t).length := by simp [islandProgram]
  rw [len]
  unfold enlargedAt
  by_cases hi : i < (enlargedLists ℓ t).length
  · have := (crossSeqAddress_lt addr (ws.length + (islandProgram addr ws.length N ℓ t).length) (enlargedLists ℓ t) i
      hi).2
    omega
  · rw [crossSeqAddress_of_ge addr _ _ i (by omega)]
    omega

section Agree

variable {ws ws' : WordProgram}

/-- The words of the recipe of an island owner at its addresses, in a program agreeing at those addresses. -/
theorem IslandAddrs.Fits.of_agree {ad : IslandAddrs} {N A : ℕ} {W : Word} (h : ad.Fits ws N A W)
    (agree : ∀ w ∈ [ad.input,ad.letter,ad.chart,ad.empty,ad.strand,ad.dualStrand,ad.pair,ad.port,ad.strip,
      ad.portStrand,ad.pairPort,ad.pairPortDual], ws'.word w = ws.word w) : ad.Fits ws' N A W :=
  ⟨(agree _ (by simp)).trans h.input,(agree _ (by simp)).trans h.letter,(agree _ (by simp)).trans h.chart,
    (agree _ (by simp)).trans h.empty,(agree _ (by simp)).trans h.strand,(agree _ (by simp)).trans h.dualStrand,
    (agree _ (by simp)).trans h.pair,(agree _ (by simp)).trans h.port,(agree _ (by simp)).trans h.strip,
    (agree _ (by simp)).trans h.portStrand,(agree _ (by simp)).trans h.pairPort,
    (agree _ (by simp)).trans h.pairPortDual⟩

/-- The words of a chain at their addresses, in a program agreeing at those addresses. -/
theorem TreeAddrs.chainFits_of_agree {ta : TreeAddrs} {A : ℕ} {word : ℕ → Word} {j : ℕ}
    (agree : ∀ k, ws'.word (ta.stripWord j k) = ws.word (ta.stripWord j k) ∧
      ws'.word (ta.stripRest j k) = ws.word (ta.stripRest j k) ∧
      ws'.word (ta.yFirst j k) = ws.word (ta.yFirst j k) ∧ ws'.word (ta.yLast j k) = ws.word (ta.yLast j k))
    (hdec : ws'.word (ta.decWord j) = ws.word (ta.decWord j)) (hin : ws'.word (ta.input j) = ws.word (ta.input j)) :
    ∀ (k : ℕ) (links : List StripLink) (input : ℕ), ta.ChainFits ws A word j k links input →
      ta.ChainFits ws' A word j k links input
  | _, [], _, h => ⟨hdec.trans h.1,hin.trans h.2⟩
  | k, _ :: rest, input, h => ⟨(agree k).1.trans h.1,(agree k).2.1.trans h.2.1,(agree k).2.2.1.trans h.2.2.1,
      (agree k).2.2.2.trans h.2.2.2.1,TreeAddrs.chainFits_of_agree agree hdec hin (k + 1) rest input h.2.2.2.2⟩

/-- The words of the branches of the island state at their addresses, in a program agreeing at the addresses of the
words of the plain owner. -/
theorem treeAddrs_graftsFit_of_agree {addr : ℕ → ℕ} {n ℓ : ℕ} {t : RootTree} {A : ℕ} {word : ℕ → Word}
    (agree : ∀ i, ws'.word (islandAt addr n ℓ t i) = ws.word (islandAt addr n ℓ t i)) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), (treeAddrs addr n ℓ t).GraftsFit ws A word j gs →
      (treeAddrs addr n ℓ t).GraftsFit ws' A word j gs
  | _, [], _ => trivial
  | j, _ :: gs, h => ⟨TreeAddrs.chainFits_of_agree (ta := treeAddrs addr n ℓ t) (j := j)
      (fun _ => ⟨agree _,agree _,agree _,agree _⟩) (agree _) (agree _) 0 _ _ h.1,
      treeAddrs_graftsFit_of_agree agree (j + 1) gs h.2⟩

end Agree

/-! ## The owner and the retirement -/

section Retire

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (lab : IslandShape → ℕ)

/-- **The map part of the owner of a root tree** (Lemmas 14.22 and 14.37): the enlarged recipe of the island owner on
the words written by `islandProgramE` after `m`, with the labels `lab` of its coupons, the closure current `N` and the
chart coupon `chartL`, the strand read on the leg ribbon `ℓ`. -/
def RootTree.ownerMap (m : Macro) (N chartL ℓ : ℕ) (t : RootTree) : Expr :=
  islandJE (treeAddrs m.address m.1.length ℓ t) (enlargedAddrs m.address m.1.length N ℓ t)
    (m.1 ++ islandProgramE m.address m.1.length N ℓ t) lab (T.L.strand t.shore)
    (islandAddrs m.address m.1.length ℓ t) N chartL t.grafts

/-- **The owner of a root tree** (Lemma 14.22) in the drawing `m`, on the vacuum `ω` with the current `N`: the recipe
`J ∘ (ω ⊗ 1)` (shore R) or `J ∘ (1 ⊗ ω)` (shore L), `J` its map part, on the contour ports of the tree. -/
def RootTree.owner (m : Macro) (N chartL ω ℓ : ℕ) (t : RootTree) : MacroVertex :=
  (.inr (.comp (islandVacua t.shore (islandAt m.address m.1.length ℓ t 0)
      (.coupon ω (islandAt m.address m.1.length ℓ t 0) (m.1.length + 1))) (t.ownerMap T lab m N chartL ℓ)),t.ports)

/-- **The retirement of a root tree** (Lemmas 14.22 and 14.23): the words of its owner appended to the word program,
the
nodes of the tree replaced by its owner, the leg ribbons of the tree removed. -/
def RootTree.retire (m : Macro) (N chartL ω ℓ : ℕ) (t : RootTree) : Macro :=
  (m.extendWords (islandProgramE m.address m.1.length N ℓ t)).replaceRegion (t.nodes T)
    [t.owner T lab m N chartL ω ℓ] t.inner []

/-- **The words of the owner of a root tree in the retired drawing** (Lemmas 14.23 and 14.37): the words of the plain
recipe of the island owner, of the strand and of the legs, the words of the branches, and the words of the enlarged
ports, written after the word program of the drawing. -/
theorem RootTree.ownerFits (t : RootTree) (m : Macro) (wf : m.WellFormed) (good : t.Good T (macroWord m))
    (sub : (t.nodes T).Subperm m.2.2) {ℓ : ℕ} (hℓ : ℓ ∈ t.legs) (N : ℕ) :
    (islandAddrs m.address m.1.length ℓ t).Fits (m.1 ++ islandProgramE m.address m.1.length N ℓ t) N
        (T.L.strand t.shore) (t.portWord (macroWord m)) ∧
      (treeAddrs m.address m.1.length ℓ t).StrandFits (m.1 ++ islandProgramE m.address m.1.length N ℓ t)
        (T.L.strand t.shore) ∧
      (m.1 ++ islandProgramE m.address m.1.length N ℓ t).word (treeAddrs m.address m.1.length ℓ t).legs =
        List.replicate t.grafts.length (T.L.strand t.shore,true) ∧
      (treeAddrs m.address m.1.length ℓ t).GraftsFit (m.1 ++ islandProgramE m.address m.1.length N ℓ t)
        (T.L.strand t.shore) (macroWord m) 0 t.grafts ∧
      (enlargedAddrs m.address m.1.length N ℓ t).Fits (treeAddrs m.address m.1.length ℓ t)
        (m.1 ++ islandProgramE m.address m.1.length N ℓ t) (T.L.strand t.shore) t.grafts := by
  have legsEq : t.legs = t.grafts.map GraftedDecoder.root := good.roots.symm
  have legWord : ∀ e ∈ t.legs, macroWord m e = [(T.L.strand t.shore,false)] := by
    intro e he
    rw [legsEq] at he
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp he
    exact good.legWord T hg (ReplayTable.head_mem_linkLegs g.root g.links)
  have ℓP : ℓ ∈ portList (t.nodes T) :=
    List.count_pos_iff.mp (by rw [good.count_inner T (List.mem_append_left _ hℓ)]; omega)
  obtain ⟨r₀,hr₀,-⟩ := List.mem_map.mp (Macro.portList_mem m wf sub ℓP)
  have goodW : ∀ ξ : List (ℕ × Bool), ∀ e ∈ ξ.map Prod.fst,
      m.address e < m.1.length ∧ m.1.word (m.address e) = macroWord m e :=
    fun _ e _ => ⟨Macro.address_lt_of_mem m wf hr₀ e,rfl⟩
  have goodP : ∀ ξ ∈ islandLists ℓ t, ∀ e ∈ ξ.map Prod.fst,
      m.address e < m.1.length ∧ m.1.word (m.address e) = macroWord m e := fun ξ _ => goodW ξ
  have goodE : ∀ ξ ∈ enlargedLists ℓ t, ∀ e ∈ ξ.map Prod.fst,
      m.address e < m.1.length ∧ m.1.word (m.address e) = macroWord m e := fun ξ _ => goodW ξ
  have hlen : (m.1 ++ islandProgram m.address m.1.length N ℓ t).length =
      m.1.length + 2 + (crossNodesSeq m.address (m.1.length + 2) (islandLists ℓ t)).length + 1 := by
    simp only [islandProgram,List.length_append,List.length_cons,List.length_nil]
    omega
  have agree : ∀ w, w < (m.1 ++ islandProgram m.address m.1.length N ℓ t).length →
      (m.1 ++ islandProgramE m.address m.1.length N ℓ t).word w =
        (m.1 ++ islandProgram m.address m.1.length N ℓ t).word w :=
    fun w hw => islandProgramE_word_plain m.1 m.address N ℓ t hw
  have hI : ∀ i, (m.1 ++ islandProgramE m.address m.1.length N ℓ t).word (islandAt m.address m.1.length ℓ t i) =
      (m.1 ++ islandProgram m.address m.1.length N ℓ t).word (islandAt m.address m.1.length ℓ t i) :=
    fun i => agree _ (islandAt_lt m.1 m.address N ℓ t i)
  have fits := islandAddrs_fits m.1 (macroWord m) m.address N ℓ t goodP (T.L.strand t.shore) (legWord ℓ hℓ)
  have sf := treeAddrs_strandFits m.1 (macroWord m) m.address N ℓ t goodP (T.L.strand t.shore) (legWord ℓ hℓ)
  have hlegs := treeAddrs_legs m.1 (macroWord m) m.address N ℓ t goodP (T.L.strand t.shore) legWord
    (by rw [legsEq,List.length_map])
  have gfits := treeAddrs_graftsFit m.1 (macroWord m) m.address N ℓ t goodP (T.L.strand t.shore) (legWord ℓ hℓ)
    0 t.grafts (by simp)
  refine ⟨fits.of_agree fun w hw => ?_,⟨(hI 1).trans sf.strand,(hI 2).trans sf.dualStrand,(hI 0).trans sf.empty⟩,
    (hI 9).trans hlegs,treeAddrs_graftsFit_of_agree hI 0 t.grafts gfits,
    enlargedAddrs_fits m.1 (macroWord m) m.address N ℓ t goodP goodE (T.L.strand t.shore) (legWord ℓ hℓ)⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact agree _ (by show m.1.length + 1 < _; omega)
  · exact agree _ (by show m.1.length < _; omega)
  · exact agree _ (by
      show m.1.length + 2 + (crossNodesSeq m.address (m.1.length + 2) (islandLists ℓ t)).length < _
      omega)
  all_goals exact hI _

/-- **The retirement keeps the value** (Lemmas 14.22 and 14.34): when the individual range of the island state of a
pure closed root tree lies in the current of the vacuum `ω` of the bank of its shore, the owner of the tree reads the
island state, and the drawing with the owner has the value of the drawing with the tree. -/
theorem RootTree.macroDenote_retire {X : T.FoldedExtraction} (t : RootTree) (I : T.IslandCompletion X t.shore)
    (hcl : T.EnlargedClosureLaw lab t.shore) (hcu : T.EnlargedUnitLaw lab t.shore)
    (hdp : T.EnlargedSplitLaw lab t.shore) (hsl : T.EnlargedStripLaw lab t.shore) (hdl : T.EnlargedLeafLaw lab t.shore)
    (m : Macro) (wf : m.WellFormed) (good : t.Good T (macroWord m)) (sub : (t.nodes T).Subperm m.2.2)
    {ℓ : ℕ} (hℓ : ℓ ∈ t.legs) {ω : ℕ} (hω : ω ∈ T.vacua t.shore)
    (range : IslandRangeConj T X t.shore I.chart ω (t.portWord (macroWord m)) (t.state T (macroWord m))) :
    macroDenote T.alphabet m = macroDenote T.alphabet (t.retire T lab m (X.vacLetter ω) (I.chartRaw ω) ω ℓ) := by
  set more := islandProgramE m.address m.1.length (X.vacLetter ω) ℓ t with hmore
  set m' := m.extendWords more with hm'
  have wf' : m'.WellFormed := Macro.wellFormed_extendWords m wf more
  set owner := t.owner T lab m (X.vacLetter ω) (I.chartRaw ω) ω ℓ with howner
  set word := macroWord m with hword
  have legWord : ∀ e ∈ t.legs, word e = [(T.L.strand t.shore,false)] := by
    intro e he
    rw [good.roots.symm] at he
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp he
    exact good.legWord T hg (ReplayTable.head_mem_linkLegs g.root g.links)
  obtain ⟨fits,sf,hlegs,gfits,ef⟩ := t.ownerFits T m wf good sub hℓ (X.vacLetter ω)
  set ta := treeAddrs m.address m.1.length ℓ t with hta
  set ad := islandAddrs m.address m.1.length ℓ t with had
  have goodG : ∀ g ∈ t.grafts, g.decoder ∈ T.decoders t.shore ∧
      ∀ l ∈ g.links, word l.2.1 = word l.1 ∧ ∀ a ∈ word l.1, a.1 ∈ T.oldLetters :=
    fun g hg => ⟨good.decoders g hg,fun l hl => ⟨((good.chains g hg).2 l hl).1,((good.chains g hg).2 l hl).2.1⟩⟩
  have same : ∀ g ∈ t.grafts, ∀ l ∈ g.links, word l.2.1 = word l.1 :=
    fun g hg l hl => ((good.chains g hg).2 l hl).1
  have hΨ : ∀ u, Valid T.alphabet.dim (graftsWord word t.grafts) u →
      (ta.treeExpr T.L.copy (T.strip t.shore) t.grafts).eval T.alphabet m'.1 u [] = t.state T word u :=
    fun u vu => ta.treeExpr_eval T m'.1 t sf hlegs gfits goodG good.nonempty u vu
  have gW := graftsWord_eq_portWord word t
  -- the region of the tree
  have count := fun e (he : e ∈ t.inner) => good.count_inner T he
  have innerP : ∀ e ∈ t.inner, e ∈ portList (t.nodes T) :=
    fun e he => List.count_pos_iff.mp (by rw [count e he]; omega)
  have names : (m'.2.1.map Prod.fst).Nodup := wf.names
  have inI : ∀ e ∈ t.inner, e ∈ m'.2.1.map Prod.fst := fun e he => Macro.portList_mem m wf sub (innerP e he)
  have restPorts : ∀ v ∈ eraseAll m'.2.2 (t.nodes T), ∀ p ∈ v.2, p.1 ∈ m'.2.1.map Prod.fst ∧ p.1 ∉ t.inner := by
    intro v hv p hp
    have vm : v ∈ m.2.2 := ((eraseAll_append_perm m.2.2 (t.nodes T) sub).subset (List.mem_append_left _ hv))
    refine ⟨wf.ports v vm p hp,fun hI => ?_⟩
    exact eraseAll_away m wf (t.nodes T) sub p.1 (count p.1 hI) v hv (List.mem_map_of_mem hp)
  have restInside : ∀ v ∈ eraseAll m'.2.2 (t.nodes T), ∀ recipe, v.1 = .inr recipe → recipe.Within m'.1.length := by
    intro v hv recipe hr
    have vm : v ∈ m'.2.2 := ((eraseAll_append_perm m.2.2 (t.nodes T) sub).subset (List.mem_append_left _ hv))
    exact wf'.recipes v vm recipe hr
  have local_ : ∀ c : ℕ → List ℕ, (∀ e ∈ (m'.2.1.map Prod.fst).filter (fun e => decide (e ∉ t.inner)),
      Valid T.alphabet.dim (macroWord m' e) (c e)) →
      regionValue T.alphabet m'.1 (macroWord m') t.inner (t.nodes T) c =
        1 * regionValue T.alphabet m'.1 (macroWord (m'.replaceRegion (t.nodes T) [owner] t.inner []))
          (([] : List (ℕ × ℕ)).map Prod.fst) [owner] c := by
    intro c valid
    have sameW : ∀ e ∈ m.2.1.map Prod.fst, macroWord m' e = word e :=
      fun e he => macroWord_extendWords m wf more e he
    have outer : ∀ e ∈ portList (t.nodes T), (∀ a ∈ word e, a.1 ∈ T.oldLetters) →
        Valid T.alphabet.dim (word e) (c e) := by
      intro e he old
      have hn := Macro.portList_mem m wf sub he
      have hI : e ∉ t.inner := by
        intro hI
        rcases List.mem_append.mp hI with h | h
        · exact T.old_ne_strand t.shore old (legWord e h) rfl
        · obtain ⟨g,hg,hgt⟩ := List.mem_flatMap.mp h
          exact T.old_ne_strand t.shore old (good.legWord T hg (List.mem_of_mem_tail hgt)) rfl
      rw [← sameW e hn]
      exact valid e (List.mem_filter.mpr ⟨hn,by simpa using hI⟩)
    have inProgram := fun g => (mem_portList_graft T g).1
    have yP := fun g => (mem_portList_graft T g).2
    rw [regionValue_congr_word T.alphabet m'.1 word (macroWord m') t.inner (t.nodes T) (fun e h => by
      have hp : e ∈ portList (t.nodes T) := by
        rcases h with h | h
        · exact innerP e h
        · exact h
      exact sameW e (Macro.portList_mem m wf sub hp)) c]
    rw [RootTree.region_state T t good m'.1 c (fun g hg l hl => ?_) (fun g hg => ?_)]
    · have vr : Valid T.alphabet.dim (graftsWord word t.grafts) (t.ports.flatMap (portColour c)) := by
        rw [gW]
        exact valid_crossColour T.alphabet.dim word c t.ports fun e he => by
          obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
          obtain ⟨old,inP'⟩ := good.port_old T hp
          exact outer p.1 inP' old
      simp only [List.map_nil,regionValue,sumCol,List.map_cons,List.prod_cons,List.prod_nil,mul_one,one_mul]
      show t.state T word (t.ports.flatMap (portColour c)) =
        (Expr.comp (islandVacua t.shore ad.empty (.coupon ω ad.empty (m.1.length + 1)))
          (islandJE ta (enlargedAddrs m.address m.1.length (X.vacLetter ω) ℓ t) m'.1 lab (T.L.strand t.shore)
            ad (X.vacLetter ω) (I.chartRaw ω) t.grafts)).eval T.alphabet m'.1 (t.ports.flatMap (portColour c)) []
      rw [islandOwnerJE_eval T m'.1 ta (enlargedAddrs m.address m.1.length (X.vacLetter ω) ℓ t) lab I ω hω
        (by rw [gW]; exact good.portWord_old T) (t.state T word) (by rw [gW]; exact range) hΨ ad
        (by rw [gW]; exact fits) sf ef gfits same good.nonempty hlegs hcl hcu hdp hsl hdl
        ad.empty ad.empty (m.1.length + 1) fits.empty fits.empty fits.input _ vr]
    · have yl := yP g l hl
      exact ⟨outer l.1 (RootTree.portList_graft T hg yl.1) (good.y_old T hg hl).1,
        by rw [← ((good.chains g hg).2 l hl).1]
           exact outer l.2.1 (RootTree.portList_graft T hg yl.2) (good.y_old T hg hl).2⟩
    · exact outer g.input (RootTree.portList_graft T hg (inProgram g)) (good.inputsOld g hg)
  rw [← macroDenote_extendWords T.alphabet m wf more]
  have key := macroDenote_replaceRegion T.alphabet m' (t.nodes T) [owner] t.inner [] 1 sub names inI
    (good.inner_nodup T) (by simp) (by simp) restPorts restInside local_
  rw [one_mul] at key
  exact key

end Retire

end SymPlGH.Record.Direct

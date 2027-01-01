module

public import SymPlGH.Even.Direct.White.WhitePetalState
public import SymPlGH.Even.Direct.GatherFuseRecord

/-!
# The old nodes of the move of a white petal are nodes the gather writes

Lemmas 14.11 and 14.34. A node
the gather writes stays one when it is renamed with the same words at its ports and the program is extended
(`GatherNode.keepRename`). The nodes of the bundled front that are not physical are nodes the gather writes: the old
nodes of the state renamed, and the grouping junctions of the move on old words (`tag4Loop_gatherNodes`). The owner of
the gathered interior, the fused owner with its factor on the bank of the shore unglued, is one too
(`gatherOwner_facts`): a node of the record (the owner with its first factor unglued, `unglueFirst_recordNode`, as
`unglueLast_recordNode` for the last), in the owner form, reading the word of the loop and the current letter of the
vacuum, both old.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- A letter of the word read at a port is, up to orientation, a letter of the word of its ribbon. -/
alias mem_of_mem_portWord := SymPlGH.Record.Direct.mem_portWord_fst

/-- **A node the gather writes stays one when it is renamed** with the same words at its ports, read in order, and the
program is extended. -/
theorem GatherNode.keepRename {m m' : Macro} {v : MacroVertex} (σ : ℕ → ℕ) (h : T.GatherNode m v)
    (ext : ∃ more : WordProgram, m'.1 = m.1 ++ more)
    (within : ∀ recipe, v.1 = .inr recipe → recipe.Within m.1.length)
    (pwf : (renameNode σ v).2.flatMap (portWord (macroWord m')) = v.2.flatMap (portWord (macroWord m))) :
    T.GatherNode m' (renameNode σ v) := by
  obtain ⟨rec,nat,own,ports⟩ := h
  obtain ⟨more,hm⟩ := ext
  have rec' : T.RecordNode m' v := T.recordNode_of_extends ⟨more,hm⟩ within rec
  refine ⟨?_,fun hl => ?_,fun recipe hr => ?_,fun p hp a ha => ?_⟩
  · rcases rec' with ⟨l,hl,e⟩ | ⟨recipe,e,labs,adds⟩
    · exact Or.inl ⟨l,hl,e⟩
    · exact Or.inr ⟨recipe,e,labs,adds⟩
  · obtain ⟨l,el⟩ := hl
    have el' : v.1 = .inl l := el
    refine (nat ⟨l,el'⟩).imp (fun hN s' => ?_) (fun vac => vac)
    have := hN s'
    unfold nodeState at this ⊢
    have er : (renameNode σ v).1 = .inl l := el'
    rw [el'] at this
    rw [er]
    simp only at this ⊢
    rw [pwf]
    exact this
  · rw [hm]; exact ownerForm_append T _ _ recipe (within recipe hr) (own recipe hr)
  · obtain ⟨b,hb,hba⟩ := mem_portWord_of_mem (macroWord m') p ha
    have hb' : b ∈ (renameNode σ v).2.flatMap (portWord (macroWord m')) := List.mem_flatMap.mpr ⟨p,hp,hb⟩
    rw [pwf] at hb'
    obtain ⟨q,hq,hbq⟩ := List.mem_flatMap.mp hb'
    obtain ⟨c,hc,hcb⟩ := mem_of_mem_portWord (macroWord m) q hbq
    rw [← hba,← hcb]
    exact ports q hq c hc

/-- The owner with its first factor unglued reads labels of the owner it splits, and its current cup. -/
theorem unglueFirst_labels {κ e₀ w : ℕ} {va J : Expr} {ω x y z l : ℕ}
    (hl : l ∈ (unglueFirst κ e₀ w va J z).labels) :
    l ∈ (Expr.comp (.tensor (.coupon ω x y) va) J).labels ∨ l = κ := by
  simp only [unglueFirst,cupSnake,Expr.labels,List.append_nil,List.nil_append,List.mem_append,
    List.mem_singleton] at hl
  simp only [Expr.labels,List.mem_append,List.mem_singleton]
  tauto

/-- **The owner with its first factor unglued stays a node of the record** (for Lemma 14.13): the cup of the dual
word of its vacuum and the words written after the program read the letters of that word, and the current cup is old.
-/
theorem unglueFirst_recordNode (m : Macro) (v : MacroVertex) {va J : Expr} {κ ω x y : ℕ}
    (hv : v.1 = .inr (.comp (.tensor (.coupon ω x y) va) J)) (rec : T.RecordNode m v)
    (within : (Expr.comp (.tensor (.coupon ω x y) va) J).Within m.1.length) (hκ : κ ∈ T.oldLabels) (r : ℕ) :
    T.RecordNode (unglueWriteFirst m v va J κ ω x y r)
      (.inr (unglueFirst κ x (m.1.length + 1) va J m.1.length),(r,true) :: v.2) := by
  rcases rec with ⟨l,-,hl⟩ | ⟨recipe,hr,labs,adds⟩
  · rw [hv] at hl; cases hl
  rw [hv] at hr
  cases hr
  have prog : (unglueWriteFirst m v va J κ ω x y r).1 = m.1 ++ unglueWords m y := rfl
  have wIn := (Expr.addrsIn_iff _).mp (Expr.within_addrsIn _ within)
  have iy : y < m.1.length := wIn y (by simp [Expr.addresses])
  obtain ⟨-,oldW,wz,ww,-⟩ := unglueWords_spec m iy
  have yLetters : ∀ a ∈ m.1.word y, T.RecordLetter a.1 := adds y (by simp [Expr.addresses])
  have dualLetters : ∀ a ∈ WordNode.dualWord (m.1.word y), T.RecordLetter a.1 := by
    intro a ha
    simp only [WordNode.dualWord,List.mem_reverse,List.mem_map] at ha
    obtain ⟨b,hb,rfl⟩ := ha
    exact yLetters b hb
  have old : ∀ w', w' ∈ (Expr.comp (.tensor (.coupon ω x y) va) J).addresses →
      ∀ a ∈ (m.1 ++ unglueWords m y).word w', T.RecordLetter a.1 := by
    intro w' hw' a' ha'
    rw [oldW w' (wIn w' hw')] at ha'
    exact adds w' hw' a' ha'
  refine Or.inr ⟨_,rfl,fun l hl => ?_,fun w hw a ha => ?_⟩
  · rcases unglueFirst_labels (ω := ω) (x := x) (y := y) hl with hl | rfl
    · exact labs l hl
    · exact T.mem_recordLabels_of_old hκ
  · rw [prog] at ha
    have hw' : w ∈ va.addresses ∨ w ∈ J.addresses ∨ w = x ∨ w = m.1.length ∨ w = m.1.length + 1 := by
      simp only [unglueFirst,cupSnake,Expr.addresses,List.mem_append,List.mem_cons,List.not_mem_nil,
        or_false] at hw
      tauto
    rcases hw' with hw' | hw' | rfl | rfl | rfl
    · exact old w (by simp [Expr.addresses,hw']) a ha
    · exact old w (by simp [Expr.addresses,hw']) a ha
    · exact old w (by simp [Expr.addresses]) a ha
    · rw [wz] at ha
      exact dualLetters a ha
    · rw [ww] at ha
      rcases List.mem_append.mp ha with ha | ha
      · exact dualLetters a ha
      · exact yLetters a ha

section Loop

variable (T)

/-- **The nodes of the bundled front that are not physical are nodes the gather writes** (for
Lemma 14.13): the old nodes of the state renamed keep their kind and the words at their ports, and
the junctions of the move
are grouping junctions on old words. -/
theorem tag4Loop_gatherNodes (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (oldNP : ∀ v ∈ old, T.physNode v = false) (gOld : ∀ v ∈ old, T.GatherNode m v) :
    ∀ v ∈ T.nonPhys (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2,
      T.GatherNode (T.tag4WriteLoop M hostIn legs root stem fringe d base m) v := by
  obtain ⟨-,-,-,-,-,-,-,-,⟨moreL,hmoreL⟩⟩ := T.tag4WriteLoop_spec R Pone M m hostIn legs physical old root stem fringe
    W d w hub mates base hbase Ob₁ order nb
  have pmM := T.nonPhys_written W oldNP
  obtain ⟨⟨J,eJ,hJ⟩,more,hmore,-⟩ := T.tag4WriteLoop_oldSteps R Pone M m hostIn legs physical old root stem fringe W
    d w hub mates base hbase Ob₁ order nb
  have empty : (T.tag4WriteLoop M hostIn legs root stem fringe d base m).1.word m.1.length = [] := by
    rw [hmoreL,WordProgram.word_append (m.1 ++ [WordNode.empty]) moreL (by simp),word_snoc]
    rfl
  have oldL := T.tag4Loop_oldPorts R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
    order nb oldNP fun v hv => (gOld v hv).2.2.2
  intro v hv
  have hvL := (List.mem_filter.mp hv).1
  have hv₀ := hv
  rw [eJ] at hv
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    have um := (List.mem_filter.mp hu).1
    exact (gOld u (pmM.subset hu)).keepRename _ ⟨more,hmore⟩ (W.wf.recipes u um)
      (T.tag4WriteLoop_portWords R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
        order nb u um (gOld u (pmM.subset hu)).2.2.2 hvL)
  · exact GatherNode.junction (hJ v hv) empty (oldL v hv₀)

end Loop

end ReplayTable

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- **The owner of the gathered interior is a node the gather writes** (for Lemma 14.13): the
fused owner of the interior, a node of the record in the owner form, with its factor on the bank of the shore unglued
onto the born wire; it reads the word of the loop and the current letter of the vacuum, both old. -/
theorem gatherOwner_facts (R : RouteTyping) (FR : X.FuseRouteTyped R) {mL : Macro} {s : Bool}
    {ℓ₁ ℓ₂ la u vo a b : ℕ} {X₁ IO : List ℕ} {Oold Z : List MacroVertex} {base : ℕ}
    (H : T.PetalFuseHyps R X mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base)
    (recNodes : ∀ v ∈ Oold, T.RecordNode mL v) {ω : ℕ}
    (hω : (X.fusedNode mL Oold IO [(u,false)]).2.bankFactor s = some ω) :
    T.GatherNode (X.gatherWrite mL Oold IO u s ω (sweepName base 6 0))
        (X.gatherOwner mL Oold IO u s ω (sweepName base 6 0)) ∧ ω ∈ T.vacua s ∧
      (∀ e, e ∈ (X.gatherWrite mL Oold IO u s ω (sweepName base 6 0)).2.1.map Prod.fst ↔
        e ∈ (X.fuseWrite mL Oold IO [(u,false)]).2.1.map Prod.fst ∨ e = sweepName base 6 0) ∧
      (∀ e ∈ (X.fuseWrite mL Oold IO [(u,false)]).2.1.map Prod.fst,
        macroWord (X.gatherWrite mL Oold IO u s ω (sweepName base 6 0)) e =
          macroWord (X.fuseWrite mL Oold IO [(u,false)]) e) ∧
      macroWord (X.gatherWrite mL Oold IO u s ω (sweepName base 6 0)) (sweepName base 6 0) =
        [(X.vacLetter ω,true)] ∧
      (X.gatherWrite mL Oold IO u s ω (sweepName base 6 0)).1 = (X.fuseWrite mL Oold IO [(u,false)]).1 ++
        unglueWords (X.fuseWrite mL Oold IO [(u,false)])
          ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true) ∧
      (X.fuseWrite mL Oold IO [(u,false)]).1.word ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true) =
        [(X.vacLetter ω,true)] := by
  have P := petalFused R FR H
  obtain ⟨-,-,wf₁,nodes₁,rowEq,nf,-,-,-,-,-,-⟩ := X.fuseWrite_spec mL Oold IO [(u,false)] H.wf H.hn H.kinds
    H.ports H.nodup H.bd_out (by simp) H.in_names H.oldBased H.plane H.joined
  have hrec := X.fusedOwner_recordNode mL Oold IO [(u,false)] H.wf H.hn H.kinds H.ports H.nodup H.bd_out (by simp)
    H.in_names H.oldBased H.plane H.joined recNodes
  have ownIn : X.fusedOwner mL Oold IO [(u,false)] ∈ (X.fuseWrite mL Oold IO [(u,false)]).2.2 :=
    P.nodes.symm.subset List.mem_cons_self
  have form₀ : T.OwnerForm (X.fuseWrite mL Oold IO [(u,false)]).1
      (X.ownerRecipe (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2) := nf.ownerForm
  cases s with
  | false =>
    have hfa : (X.fusedNode mL Oold IO [(u,false)]).2.fa = some ω := hω
    have hωv : ω ∈ T.vacua false := by
      have hva := P.factorA
      rw [hfa] at hva
      rcases hva with ⟨w,hw,-⟩ | ⟨l,hl,x,y,hxy⟩
      · cases hw
      · simp only [vexprE,Expr.coupon.injEq] at hxy
        rw [hxy.1]; exact hl
    have letterWord := P.letter false ω hωv true
    have hv : (X.fusedOwner mL Oold IO [(u,false)]).1 = .inr (.comp
        (.tensor (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fb)
          (.coupon ω (X.fuseF mL Oold IO [(u,false)]).e₀
            ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true)))
        (X.fusedNode mL Oold IO [(u,false)]).2.map) := by
      show Sum.inr (X.ownerRecipe _ _) = _
      rw [ownerRecipe,hfa]
      rfl
    have within := wf₁.recipes _ ownIn _ hv
    have ix := within.1.2.1
    have iy := within.1.2.2
    have hκ : ∀ u' t, Valid T.alphabet.dim (WordNode.dualWord ((X.fuseWrite mL Oold IO [(u,false)]).1.word
          ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true))) u' →
        Valid T.alphabet.dim ((X.fuseWrite mL Oold IO [(u,false)]).1.word
          ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true)) t →
        T.alphabet.coupon (X.currentCup ω) [] (WordNode.dualWord ((X.fuseWrite mL Oold IO [(u,false)]).1.word
            ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true)) ++
            (X.fuseWrite mL Oold IO [(u,false)]).1.word ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true))
          (u' ++ t) [] = if t = u'.reverse then 1 else 0 := by
      rw [letterWord]; exact X.cup_entries hωv
    have hcup := cupCoupon_unglue T.alphabet (X.fuseWrite mL Oold IO [(u,false)]) iy ix P.empty hκ
    have form₁ := ownerForm_append T (X.fuseWrite mL Oold IO [(u,false)]).1
      (unglueWords (X.fuseWrite mL Oold IO [(u,false)])
        ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true)) _ within (by
          have e : X.ownerRecipe (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2 =
              .comp (.tensor (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fb)
                (.coupon ω (X.fuseF mL Oold IO [(u,false)]).e₀
                  ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true)))
                (X.fusedNode mL Oold IO [(u,false)]).2.map := by
            have := hv
            simp only [fusedOwner,Sum.inr.injEq] at this
            exact this
          rw [← e]; exact form₀)
    obtain ⟨vb',va',J',eR,hb',-,nat⟩ := form₁
    simp only [Expr.comp.injEq,Expr.tensor.injEq] at eR
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eR
    obtain ⟨-,-,-,progG,wrG,namesG,wordsG⟩ := unglueWriteLast_spec T.alphabet _ wf₁ P.nodes hv P.empty P.srcB (by
        rw [P.mapSrc,hfa]; rfl) (by rw [P.mapTgt,P.row]; simp [portWord,P.wordU]) P.fresh hκ
        (by rw [letterWord]; rfl)
    refine ⟨⟨?_,?_,fun recipe hr => ?_,fun p hp c hc => ?_⟩,hωv,namesG,wordsG,wrG.trans letterWord,progG,
      letterWord⟩
    · have := unglueLast_recordNode (X.fuseWrite mL Oold IO [(u,false)]) (X.fusedOwner mL Oold IO [(u,false)]) hv hrec
        within (X.cupOld false ω hωv).1 (sweepName base 6 0)
      rw [P.row] at this
      exact this
    · rintro ⟨l,el⟩
      cases el
    · simp only [gatherOwner,Sum.inr.injEq] at hr
      subst hr
      show T.OwnerForm (unglueWriteLast _ _ _ _ _ _ _ _ _).1 _
      rw [progG]
      exact ownerForm_unglueLast hcup hb' nat
    · simp only [gatherOwner,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl
      · have hu : u ∈ (X.fuseWrite mL Oold IO [(u,false)]).2.1.map Prod.fst :=
          wf₁.ports _ ownIn (u,false) (by rw [P.row]; exact List.mem_singleton_self _)
        change c ∈ macroWord (unglueWriteLast _ _ _ _ _ _ _ _ _) u at hc
        rw [wordsG u hu,P.wordU] at hc
        exact P.oldU c hc
      · change c ∈ macroWord (unglueWriteLast _ _ _ _ _ _ _ _ _) (sweepName base 6 0) at hc
        rw [wrG,letterWord] at hc
        rw [List.mem_singleton.mp hc]
        exact X.letterOld false ω hωv
  | true =>
    have hfb : (X.fusedNode mL Oold IO [(u,false)]).2.fb = some ω := hω
    have hωv : ω ∈ T.vacua true := by
      have hvb := P.factorB
      rw [hfb] at hvb
      rcases hvb with ⟨w,hw,-⟩ | ⟨l,hl,x,y,hxy⟩
      · cases hw
      · simp only [vexprE,Expr.coupon.injEq] at hxy
        rw [hxy.1]; exact hl
    have letterWord := P.letter true ω hωv true
    have hv : (X.fusedOwner mL Oold IO [(u,false)]).1 = .inr (.comp
        (.tensor (.coupon ω (X.fuseF mL Oold IO [(u,false)]).e₀
            ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true))
          (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fa))
        (X.fusedNode mL Oold IO [(u,false)]).2.map) := by
      show Sum.inr (X.ownerRecipe _ _) = _
      rw [ownerRecipe,hfb]
      rfl
    have within := wf₁.recipes _ ownIn _ hv
    have ix := within.1.1.1
    have iy := within.1.1.2
    have hκ : ∀ u' t, Valid T.alphabet.dim (WordNode.dualWord ((X.fuseWrite mL Oold IO [(u,false)]).1.word
          ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true))) u' →
        Valid T.alphabet.dim ((X.fuseWrite mL Oold IO [(u,false)]).1.word
          ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true)) t →
        T.alphabet.coupon (X.currentCup ω) [] (WordNode.dualWord ((X.fuseWrite mL Oold IO [(u,false)]).1.word
            ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true)) ++
            (X.fuseWrite mL Oold IO [(u,false)]).1.word ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true))
          (u' ++ t) [] = if t = u'.reverse then 1 else 0 := by
      rw [letterWord]; exact X.cup_entries hωv
    have hcup := cupCoupon_unglue T.alphabet (X.fuseWrite mL Oold IO [(u,false)]) iy ix P.empty hκ
    have form₁ := ownerForm_append T (X.fuseWrite mL Oold IO [(u,false)]).1
      (unglueWords (X.fuseWrite mL Oold IO [(u,false)])
        ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true)) _ within (by
          have e : X.ownerRecipe (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2 =
              .comp (.tensor (.coupon ω (X.fuseF mL Oold IO [(u,false)]).e₀
                  ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true))
                (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fa))
                (X.fusedNode mL Oold IO [(u,false)]).2.map := by
            have := hv
            simp only [fusedOwner,Sum.inr.injEq] at this
            exact this
          rw [← e]; exact form₀)
    obtain ⟨vb',va',J',eR,-,ha',nat⟩ := form₁
    simp only [Expr.comp.injEq,Expr.tensor.injEq] at eR
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eR
    obtain ⟨-,-,-,progG,wrG,namesG,wordsG⟩ := unglueWriteFirst_spec T.alphabet _ wf₁ P.nodes hv P.empty (by
        rw [P.mapSrc,hfb]; rfl) P.fresh hκ (by rw [letterWord]; rfl)
    refine ⟨⟨?_,?_,fun recipe hr => ?_,fun p hp c hc => ?_⟩,hωv,namesG,wordsG,wrG.trans letterWord,progG,
      letterWord⟩
    · have := unglueFirst_recordNode (X.fuseWrite mL Oold IO [(u,false)]) (X.fusedOwner mL Oold IO [(u,false)]) hv
        hrec within (X.cupOld true ω hωv).1 (sweepName base 6 0)
      rw [P.row] at this
      exact this
    · rintro ⟨l,el⟩
      cases el
    · simp only [gatherOwner,Sum.inr.injEq] at hr
      subst hr
      show T.OwnerForm (unglueWriteFirst _ _ _ _ _ _ _ _ _).1 _
      rw [progG]
      exact ownerForm_unglueFirst hcup ha' nat
    · simp only [gatherOwner,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl
      · change c ∈ macroWord (unglueWriteFirst _ _ _ _ _ _ _ _ _) (sweepName base 6 0) at hc
        rw [wrG,letterWord] at hc
        rw [List.mem_singleton.mp hc]
        exact X.letterOld true ω hωv
      · have hu : u ∈ (X.fuseWrite mL Oold IO [(u,false)]).2.1.map Prod.fst :=
          wf₁.ports _ ownIn (u,false) (by rw [P.row]; exact List.mem_singleton_self _)
        change c ∈ macroWord (unglueWriteFirst _ _ _ _ _ _ _ _ _) u at hc
        rw [wordsG u hu,P.wordU] at hc
        exact P.oldU c hc

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct

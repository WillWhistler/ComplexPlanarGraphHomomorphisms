module

public import SymPlGH.Even.Direct.White.WhitePetalFuseTyped
public import SymPlGH.Even.Direct.White.WhitePetalFuseDisk
public import SymPlGH.Even.Direct.White.WhitePetalUngluePlanar

/-!
# The owner of the petal after the fusion and the ungluing

Lemma 14.11. An owner whose factors are each
the identity of the empty word, a genuine cup of an old word or a vacuum of the other bank is a natural state for the
passage of the strand (`ReplayTable.ownerState_natural`, by Lemma 14.20 and the naturality of the vacua for the other
strand).
The ungluing writers are typed steps (`ReplayTable.unglueWriteLast_typed`, `ReplayTable.unglueWriteFirst_typed`): the
coupons of the unglued owner are those of the owner it comes from and the current cup of the vacuum, an old coupon typed
at its word. The words the fusion reads are those of its
addresses (`ReplayTable.FoldedExtraction.fuseWrite_fits`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A factor natural for the strand of a shore** (Lemma 14.20): the identity of the empty word,
the genuine cup of an old
word, or the coupon of a vacuum of the other bank on an old word. -/
def FactorNatural (ws : WordProgram) (s : Bool) (e : Expr) : Prop :=
  (∃ w, e = .identity w ∧ ws.word w = []) ∨ (∃ w, e = .cup w ∧ MagicBlocks.OnWord T.oldLetters (ws.word w)) ∨
    ∃ l ∈ T.vacua (!s), ∃ x y, e = .coupon l x y ∧ ws.word x = [] ∧ ∀ a ∈ ws.word y, a.1 ∈ T.oldLetters

variable {T}

/-- The passage of one strand as a list of passages. -/
theorem strandPass_mates (s : Bool) : ∀ p ∈ [(T.q,T.pass s)], PassageMates T.alphabet.dim T.oldLetters p := by
  intro p hp
  rw [List.mem_singleton] at hp
  subst hp
  exact ⟨T.magic_alphabet s,fun x hx => T.mate s x hx⟩

/-- **A natural factor denotes a natural state** for the strand of the shore. -/
theorem FactorNatural.ndn {ws : WordProgram} {s : Bool} {e : Expr} (h : T.FactorNatural ws s e) :
    e.NDen T.alphabet ws [(T.q,T.pass s)] [] (e.tgt ws) (e.eval T.alphabet ws) := by
  rcases h with ⟨w,rfl,hw⟩ | ⟨w,rfl,old⟩ | ⟨l,hl,x,y,rfl,hx,old⟩
  · refine ⟨⟨hw,rfl,fun _ _ _ _ => rfl,trivial⟩,fun p hp => ?_⟩
    rw [List.mem_singleton] at hp
    subst hp
    show IsNaturalMap T.alphabet.dim T.q (T.pass s) [] (ws.word w) (Expr.eval T.alphabet ws (.identity w))
    rw [hw]
    exact isNaturalMap_identity (dim := T.alphabet.dim) (n := T.q) (h := T.pass s) []
  · exact (ndn_cup (strandPass_mates s) w old).congr fun o i _ vi => by cases vi; simp [Expr.eval]
  · refine ⟨⟨hx,rfl,fun _ _ _ _ => rfl,trivial⟩,fun p hp => ?_⟩
    rw [List.mem_singleton] at hp
    subst hp
    have nat := T.vacuumNatural (!s) l hl (ws.word y) old
    rw [Bool.not_not] at nat
    have nat' := T.isNaturalState_alphabet old nat
    rw [← T.alphabet_coupon_old (T.vacuaOld _ l hl)] at nat'
    have := isNaturalMap_ofState (f := fun o i => T.alphabet.coupon l (ws.word x) (ws.word y) o i)
      (by rw [hx]; exact nat')
    simpa [Expr.tgt,Expr.eval,hx] using this

/-- **An owner whose factors are natural for a strand is a natural state for it** (Section 14). -/
theorem ownerState_natural {ws : WordProgram} {s : Bool} {vb va J : Expr} (hb : T.FactorNatural ws s vb)
    (ha : T.FactorNatural ws s va) (typed : J.Typed ws) (src : J.src ws = vb.tgt ws ++ va.tgt ws)
    (nat : IsNaturalMap T.alphabet.dim T.q (T.pass s) (J.src ws) (J.tgt ws) (J.eval T.alphabet ws)) :
    IsNaturalState T.alphabet.dim T.q (T.pass s) (J.tgt ws)
      (fun y => (Expr.comp (.tensor vb va) J).eval T.alphabet ws y []) := by
  have nJ : J.NDen T.alphabet ws [(T.q,T.pass s)] (vb.tgt ws ++ va.tgt ws) (J.tgt ws) (J.eval T.alphabet ws) := by
    refine ⟨⟨src,rfl,fun _ _ _ _ => rfl,typed⟩,fun p hp => ?_⟩
    rw [List.mem_singleton] at hp
    subst hp
    rw [← src]
    exact nat
  have N := Expr.ndn_comp ((Expr.ndn_tensor hb.ndn ha.ndn).cast (U' := []) (List.nil_append _) rfl) nJ
  exact isNaturalState_of_map (fuseNatural_congr (N.2 _ List.mem_cons_self)
    fun o i vo vi => (N.1.2.2.1 o i vo vi).symm)

/-- **The ungluing of the last factor is a typed step** (Lemma 14.34): the owner it comes from being typed, the
unglued owner carries its coupons but the vacuum and the current cup at its type, and the vacuum node reads the word of
its current. -/
theorem unglueWriteLast_typed (R : RouteTyping) (m : Macro) (wf : m.WellFormed) {v : MacroVertex}
    {Z : List MacroVertex} (hn : m.2.2.Perm (v :: Z)) {vb J : Expr} {κ ω x y r : ℕ}
    (hv : v.1 = .inr (.comp (.tensor vb (.coupon ω x y)) J)) (hsrc : J.src m.1 = vb.tgt m.1 ++ m.1.word y)
    (fresh : r ∉ m.2.1.map Prod.fst) (typedV : NodeTypedAt T R m v)
    (vacTyped : R.listOne ω = false → (([] : Word),m.1.word y) ∈ R.types ω) (vacOld : ω ∈ T.oldLabels)
    (hx : m.1.word x = []) (cupOld : κ ∈ T.oldLabels)
    (cupTyped : R.listOne κ = false →
      (([] : Word), WordNode.dualWord (m.1.word y) ++ m.1.word y) ∈ R.types κ)
    (hone : (m.1.word y).length = 1) :
    TypedStep T R m (unglueWriteLast m v vb J κ ω x y r) := by
  have wf₁ : (m.extendWords (unglueWords m y)).WellFormed := m.wellFormed_extendWords wf _
  have vIn : v ∈ m.2.2 := hn.symm.subset List.mem_cons_self
  have inside := wf.recipes v vIn _ hv
  obtain ⟨⟨ib,⟨ix,iy⟩⟩,iJ⟩ := inside
  have sub : [v].Subperm (m.extendWords (unglueWords m y)).2.2 :=
    (List.sublist_append_left [v] Z).subperm.trans hn.symm.subperm
  have portName : ∀ q ∈ v.2, q.1 ∈ m.2.1.map Prod.fst := fun q hq => wf.ports v vIn q hq
  have avoid : ∀ q ∈ v.2, q.1 ≠ r := fun q hq e => fresh (e ▸ portName q hq)
  obtain ⟨len₁, oldW, wz₀, ww, -⟩ := unglueWords_spec m iy
  have wy : (m.1 ++ unglueWords m y).word y = m.1.word y := oldW y iy
  have wx : (m.1 ++ unglueWords m y).word x = m.1.word x := oldW x ix
  have wz : (m.1 ++ unglueWords m y).word m.1.length = WordNode.dualWord ((m.1 ++ unglueWords m y).word y) := by
    rw [wy]; exact wz₀
  have hz₀ : (m.1 ++ unglueWords m y).word x = [] := by rw [wx, hx]
  have hw' : (m.1 ++ unglueWords m y).word (m.1.length + 1) =
      (m.1 ++ unglueWords m y).word m.1.length ++ WordNode.dualWord ((m.1 ++ unglueWords m y).word m.1.length) := by
    rw [ww, wz₀, dualWord_dualWord]
  have wb := Expr.words_append m.1 (unglueWords m y) vb ib
  have wJ := Expr.words_append m.1 (unglueWords m y) J iJ
  obtain ⟨⟨⟨⟨tb,-⟩,tJ,-⟩,src0,tgt0⟩,trip⟩ := typedV.2 _ hv
  have hb : vb.src m.1 = [] := by
    have : (Expr.comp (.tensor vb (.coupon ω x y)) J).src m.1 = [] := src0
    simp only [Expr.src,List.append_eq_nil_iff] at this
    exact this.1
  have rWord : macroWord (unglueWriteLast m v vb J κ ω x y r) r = m.1.word y := by
    rw [unglueWriteLast,macroWord_replaceRegion_fresh (m.extendWords (unglueWords m y)) [v]
      [(.inr (unglueLast κ x (m.1.length + 1) vb J y m.1.length),v.2 ++ [(r,true)]),(.inl ω,[(r,false)])] []
      [(r,m.1.length + 2)] (by simp) r (m.1.length + 2) List.mem_cons_self (fun h => absurd h fresh)]
    exact word_unglueLetter m iy hone
  have keepW : ∀ q ∈ v.2, macroWord (unglueWriteLast m v vb J κ ω x y r) q.1 = macroWord m q.1 := by
    intro q hq
    show macroWord ((m.extendWords (unglueWords m y)).replaceRegion [v] _ [] [(r,m.1.length + 2)]) q.1 = _
    rw [macroWord_replaceRegion _ _ _ _ _ q.1 (by simp) (by simpa using avoid q hq)]
    exact macroWord_extendWords m wf _ q.1 (portName q hq)
  have carried : ∀ c ∈ recipeTriples (Expr.comp (.tensor vb (.coupon ω x y)) J),
      T.TripleTyped R (m.1 ++ unglueWords m y) c := by
    intro c hc
    have within : (Expr.comp (.tensor vb (.coupon ω x y)) J).Within m.1.length := ⟨⟨ib,⟨ix,iy⟩⟩,iJ⟩
    have addr := recipeTriples_addresses _ c hc
    have w1 : (m.1 ++ unglueWords m y).word c.2.1 = m.1.word c.2.1 := oldW _ (addresses_lt _ _ within _ addr.1)
    have w2 : (m.1 ++ unglueWords m y).word c.2.2 = m.1.word c.2.2 := oldW _ (addresses_lt _ _ within _ addr.2)
    obtain ⟨t1,t2,t3,t4,t5,t6,t7⟩ := trip c hc
    exact ⟨fun h => by rw [w1,w2]; exact t1 h,fun h => by rw [w1,w2]; exact t2 h,fun h => by rw [w1,w2]; exact t3 h,
      fun s h => by rw [w1,w2]; exact t4 s h,fun s h => by rw [w1,w2]; exact t5 s h,fun h => (t6 h).append _,t7⟩
  have cupT : T.TripleTyped R (m.1 ++ unglueWords m y) (κ, x, m.1.length + 1) :=
    tripleTyped_of_old cupOld (fun h => by rw [hz₀, ww]; exact cupTyped h)
  refine TypedStep.trans T (typedStep_extendWords T R m wf _)
    (typedStep_replaceRegion T R _ wf₁ [v] _ [] [(r,m.1.length + 2)] sub (by simp) (fun e he hm => by
      simp only [List.map_cons,List.map_nil,List.mem_singleton] at he
      subst he
      exact absurd hm fresh) fun w hw => ?_)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · refine ⟨⟨fun l h => by simp at h,fun recipe hr => ?_⟩,fun recipe hr => ?_⟩
    · simp only [Sum.inr.injEq] at hr
      subst hr
      refine ⟨⟨⟨⟨typed_append m.1 (unglueWords m y) vb ib tb,trivial⟩,
        ⟨typed_append m.1 (unglueWords m y) J iJ tJ,cupSnake_typed _ hw'⟩,?_⟩,?_,?_⟩,
        fun c hc => ?_⟩
      · show vb.tgt (m.1 ++ unglueWords m y) ++ ((m.1 ++ unglueWords m y).word y ++
          WordNode.dualWord ((m.1 ++ unglueWords m y).word y)) =
          J.src (m.1 ++ unglueWords m y) ++ (cupSnake κ x (m.1.length + 1) m.1.length).src (m.1 ++ unglueWords m y)
        rw [cupSnake_src _ hz₀,wJ.1,wb.2,hsrc,wz,wy,List.append_assoc]
      · show vb.src (m.1 ++ unglueWords m y) ++ [] = []
        rw [wb.1,hb]; rfl
      · show J.tgt (m.1 ++ unglueWords m y) ++ (cupSnake κ x (m.1.length + 1) m.1.length).tgt (m.1 ++ unglueWords m y) =
          (v.2 ++ [(r,true)]).flatMap (portWord (macroWord (unglueWriteLast m v vb J κ ω x y r)))
        have tgtJ : J.tgt m.1 = v.2.flatMap (portWord (macroWord m)) := tgt0
        rw [cupSnake_tgt,wJ.2,tgtJ,wz,wy,List.flatMap_append]
        congr 1
        · exact List.flatMap_congr fun q hq => by simp only [portWord,keepW q hq]
        · simp [portWord,rWord]
      · have hc' : c ∈ recipeTriples (Expr.comp (.tensor vb (.coupon ω x y)) J) ∨ c = (κ, x, m.1.length + 1) := by
          simp only [unglueLast,cupSnake,recipeTriples,List.mem_append,List.not_mem_nil,List.mem_singleton,
            or_false] at hc ⊢
          tauto
        rcases hc' with hc' | rfl
        · exact carried c hc'
        · exact cupT
    · simp only [Sum.inr.injEq] at hr
      subst hr
      have len : m.1.length ≤ (m.1 ++ unglueWords m y).length := by rw [len₁]; omega
      have len' : m.1.length < (m.1 ++ unglueWords m y).length := by rw [len₁]; omega
      have len₂ : m.1.length + 1 < (m.1 ++ unglueWords m y).length := by rw [len₁]; omega
      exact ⟨⟨ib.mono len,lt_of_lt_of_le iy len⟩,⟨iJ.mono len,⟨⟨⟨lt_of_lt_of_le ix len,len₂⟩,len'⟩,⟨len',len'⟩⟩⟩⟩
  · refine ⟨⟨fun l h hl => ?_,fun recipe hr => by simp at hr⟩,fun recipe hr => by simp at hr⟩
    simp only [Sum.inl.injEq] at h
    subst h
    have e : [(r,false)].flatMap (portWord (macroWord (unglueWriteLast m v vb J κ ω x y r))) = m.1.word y := by
      simp [portWord,rWord]
    refine ⟨?_,Or.inl vacOld⟩
    show (([] : Word),[(r,false)].flatMap (portWord (macroWord (unglueWriteLast m v vb J κ ω x y r)))) ∈ R.types ω
    rw [e]
    exact vacTyped hl

/-- **The ungluing of the first factor is a typed step** (Lemma 14.34): the owner it comes from being typed, the
unglued owner carries its coupons but the vacuum and the current cup at its type, and the vacuum node reads the word of
its current. -/
theorem unglueWriteFirst_typed (R : RouteTyping) (m : Macro) (wf : m.WellFormed) {v : MacroVertex}
    {Z : List MacroVertex} (hn : m.2.2.Perm (v :: Z)) {va J : Expr} {κ ω x y r : ℕ}
    (hv : v.1 = .inr (.comp (.tensor (.coupon ω x y) va) J)) (hsrc : J.src m.1 = m.1.word y ++ va.tgt m.1)
    (fresh : r ∉ m.2.1.map Prod.fst) (typedV : NodeTypedAt T R m v)
    (vacTyped : R.listOne ω = false → (([] : Word),m.1.word y) ∈ R.types ω) (vacOld : ω ∈ T.oldLabels)
    (hx : m.1.word x = []) (cupOld : κ ∈ T.oldLabels)
    (cupTyped : R.listOne κ = false →
      (([] : Word), WordNode.dualWord (m.1.word y) ++ m.1.word y) ∈ R.types κ)
    (hone : (m.1.word y).length = 1) :
    TypedStep T R m (unglueWriteFirst m v va J κ ω x y r) := by
  have wf₁ : (m.extendWords (unglueWords m y)).WellFormed := m.wellFormed_extendWords wf _
  have vIn : v ∈ m.2.2 := hn.symm.subset List.mem_cons_self
  have inside := wf.recipes v vIn _ hv
  obtain ⟨⟨⟨ix,iy⟩,ia⟩,iJ⟩ := inside
  have sub : [v].Subperm (m.extendWords (unglueWords m y)).2.2 :=
    (List.sublist_append_left [v] Z).subperm.trans hn.symm.subperm
  have portName : ∀ q ∈ v.2, q.1 ∈ m.2.1.map Prod.fst := fun q hq => wf.ports v vIn q hq
  have avoid : ∀ q ∈ v.2, q.1 ≠ r := fun q hq e => fresh (e ▸ portName q hq)
  obtain ⟨len₁, oldW, wz₀, ww, -⟩ := unglueWords_spec m iy
  have wy : (m.1 ++ unglueWords m y).word y = m.1.word y := oldW y iy
  have wx : (m.1 ++ unglueWords m y).word x = m.1.word x := oldW x ix
  have wz : (m.1 ++ unglueWords m y).word m.1.length = WordNode.dualWord ((m.1 ++ unglueWords m y).word y) := by
    rw [wy]; exact wz₀
  have hz₀ : (m.1 ++ unglueWords m y).word x = [] := by rw [wx, hx]
  have hw' : (m.1 ++ unglueWords m y).word (m.1.length + 1) =
      (m.1 ++ unglueWords m y).word m.1.length ++ WordNode.dualWord ((m.1 ++ unglueWords m y).word m.1.length) := by
    rw [ww, wz₀, dualWord_dualWord]
  have wa := Expr.words_append m.1 (unglueWords m y) va ia
  have wJ := Expr.words_append m.1 (unglueWords m y) J iJ
  obtain ⟨⟨⟨⟨-,ta⟩,tJ,-⟩,src0,tgt0⟩,trip⟩ := typedV.2 _ hv
  have ha : va.src m.1 = [] := by
    have : (Expr.comp (.tensor (.coupon ω x y) va) J).src m.1 = [] := src0
    simp only [Expr.src,List.append_eq_nil_iff] at this
    exact this.2
  have rWord : macroWord (unglueWriteFirst m v va J κ ω x y r) r = m.1.word y := by
    rw [unglueWriteFirst,macroWord_replaceRegion_fresh (m.extendWords (unglueWords m y)) [v]
      [(.inr (unglueFirst κ x (m.1.length + 1) va J m.1.length),(r,true) :: v.2),(.inl ω,[(r,false)])] []
      [(r,m.1.length + 2)] (by simp) r (m.1.length + 2) List.mem_cons_self (fun h => absurd h fresh)]
    exact word_unglueLetter m iy hone
  have keepW : ∀ q ∈ v.2, macroWord (unglueWriteFirst m v va J κ ω x y r) q.1 = macroWord m q.1 := by
    intro q hq
    show macroWord ((m.extendWords (unglueWords m y)).replaceRegion [v] _ [] [(r,m.1.length + 2)]) q.1 = _
    rw [macroWord_replaceRegion _ _ _ _ _ q.1 (by simp) (by simpa using avoid q hq)]
    exact macroWord_extendWords m wf _ q.1 (portName q hq)
  have carried : ∀ c ∈ recipeTriples (Expr.comp (.tensor (.coupon ω x y) va) J),
      T.TripleTyped R (m.1 ++ unglueWords m y) c := by
    intro c hc
    have within : (Expr.comp (.tensor (.coupon ω x y) va) J).Within m.1.length := ⟨⟨⟨ix,iy⟩,ia⟩,iJ⟩
    have addr := recipeTriples_addresses _ c hc
    have w1 : (m.1 ++ unglueWords m y).word c.2.1 = m.1.word c.2.1 := oldW _ (addresses_lt _ _ within _ addr.1)
    have w2 : (m.1 ++ unglueWords m y).word c.2.2 = m.1.word c.2.2 := oldW _ (addresses_lt _ _ within _ addr.2)
    obtain ⟨t1,t2,t3,t4,t5,t6,t7⟩ := trip c hc
    exact ⟨fun h => by rw [w1,w2]; exact t1 h,fun h => by rw [w1,w2]; exact t2 h,fun h => by rw [w1,w2]; exact t3 h,
      fun s h => by rw [w1,w2]; exact t4 s h,fun s h => by rw [w1,w2]; exact t5 s h,fun h => (t6 h).append _,t7⟩
  have cupT : T.TripleTyped R (m.1 ++ unglueWords m y) (κ, x, m.1.length + 1) :=
    tripleTyped_of_old cupOld (fun h => by rw [hz₀, ww]; exact cupTyped h)
  refine TypedStep.trans T (typedStep_extendWords T R m wf _)
    (typedStep_replaceRegion T R _ wf₁ [v] _ [] [(r,m.1.length + 2)] sub (by simp) (fun e he hm => by
      simp only [List.map_cons,List.map_nil,List.mem_singleton] at he
      subst he
      exact absurd hm fresh) fun w hw => ?_)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · refine ⟨⟨fun l h => by simp at h,fun recipe hr => ?_⟩,fun recipe hr => ?_⟩
    · simp only [Sum.inr.injEq] at hr
      subst hr
      refine ⟨⟨⟨⟨trivial,typed_append m.1 (unglueWords m y) va ia ta⟩,
        ⟨cupSnake_typed _ hw',typed_append m.1 (unglueWords m y) J iJ tJ⟩,?_⟩,?_,?_⟩,fun c hc => ?_⟩
      · show ((m.1 ++ unglueWords m y).word m.1.length ++
          WordNode.dualWord ((m.1 ++ unglueWords m y).word m.1.length)) ++ va.tgt (m.1 ++ unglueWords m y) =
          (cupSnake κ x (m.1.length + 1) m.1.length).src (m.1 ++ unglueWords m y) ++ J.src (m.1 ++ unglueWords m y)
        rw [cupSnake_src _ hz₀,wJ.1,wa.2,hsrc,wz,dualWord_dualWord,wy,List.append_assoc]
      · show ([] : Word) ++ va.src (m.1 ++ unglueWords m y) = []
        rw [wa.1,ha]; rfl
      · show (cupSnake κ x (m.1.length + 1) m.1.length).tgt (m.1 ++ unglueWords m y) ++
          J.tgt (m.1 ++ unglueWords m y) =
          ((r,true) :: v.2).flatMap (portWord (macroWord (unglueWriteFirst m v va J κ ω x y r)))
        have tgtJ : J.tgt m.1 = v.2.flatMap (portWord (macroWord m)) := tgt0
        rw [cupSnake_tgt,wJ.2,tgtJ,wz,wy,List.flatMap_cons]
        congr 1
        · simp [portWord,rWord]
        · exact List.flatMap_congr fun q hq => by simp only [portWord,keepW q hq]
      · have hc' : c ∈ recipeTriples (Expr.comp (.tensor (.coupon ω x y) va) J) ∨ c = (κ, x, m.1.length + 1) := by
          simp only [unglueFirst,cupSnake,recipeTriples,List.mem_append,List.not_mem_nil,List.mem_singleton,
            or_false] at hc ⊢
          tauto
        rcases hc' with hc' | rfl
        · exact carried c hc'
        · exact cupT
    · simp only [Sum.inr.injEq] at hr
      subst hr
      have len : m.1.length ≤ (m.1 ++ unglueWords m y).length := by rw [len₁]; omega
      have len' : m.1.length < (m.1 ++ unglueWords m y).length := by rw [len₁]; omega
      have len₂ : m.1.length + 1 < (m.1 ++ unglueWords m y).length := by rw [len₁]; omega
      exact ⟨⟨len',ia.mono len⟩,⟨⟨⟨⟨lt_of_lt_of_le ix len,len₂⟩,len'⟩,⟨len',len'⟩⟩,iJ.mono len⟩⟩
  · refine ⟨⟨fun l h hl => ?_,fun recipe hr => by simp at hr⟩,fun recipe hr => by simp at hr⟩
    simp only [Sum.inl.injEq] at h
    subst h
    have e : [(r,false)].flatMap (portWord (macroWord (unglueWriteFirst m v va J κ ω x y r))) = m.1.word y := by
      simp [portWord,rWord]
    refine ⟨?_,Or.inl vacOld⟩
    show (([] : Word),[(r,false)].flatMap (portWord (macroWord (unglueWriteFirst m v va J κ ω x y r)))) ∈ R.types ω
    rw [e]
    exact vacTyped hl

end ReplayTable

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- **The words the fusion reads are those of its addresses** (Section 14). -/
theorem fuseWrite_fits (m : Macro) (O : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) (wf : m.WellFormed) {Z : List MacroVertex} (hn : m.2.2.Perm (O ++ Z))
    (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord m e)) :
    T.FuseFits X (X.fuseF m O IO Bd) (X.fuseWrite m O IO Bd).1
      (X.fuseCross m.1 X.vacLetters (fuseRibs m IO Bd) (fuseRows m O)) :=
  (X.fuseWrite_reads m O IO Bd wf hn in_names oldBased).1

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct

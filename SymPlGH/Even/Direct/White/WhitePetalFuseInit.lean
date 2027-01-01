module

public import SymPlGH.Even.Direct.White.WhitePetalFuseClose
public import SymPlGH.Even.Direct.White.WhitePetalFuseWords

/-!
# The nodes of a disk at the start of its fusion

Section 14. The fusion takes the nodes of a disk
of three kinds (`ReplayTable.FoldedExtraction.FuseNode`): a coupon natural as a state for both strands, a vacuum
reading its current, and a typed recipe in the owner form. Each starts as a node in the normal form
(`ReplayTable.FoldedExtraction.initPay`, `ReplayTable.FoldedExtraction.nfRep_init`), and the nodes of the disk start the
fusion with the value of the disk (`ReplayTable.FoldedExtraction.fuseNet_init`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- **A node of a disk the fusion takes** (for Lemma 14.13): a coupon natural as a state for both strands
and no vacuum; a vacuum reading its current unflagged; or a recipe in the owner form, its vacuum coupons typed by their
currents and its cups on old words. -/
def FuseNode (ws : WordProgram) (word : ℕ → Word) (v : MacroVertex) : Prop :=
  (∃ l, v.1 = .inl l ∧ l ∉ T.vacua true ∧ l ∉ T.vacua false ∧
    ∀ s, IsNaturalState T.alphabet.dim T.q (T.pass s) (v.2.flatMap (portWord word))
      (fun y => T.alphabet.coupon l [] (v.2.flatMap (portWord word)) y [])) ∨
  (∃ s ω r, v = (.inl ω,[(r,false)]) ∧ ω ∈ T.vacua s ∧ word r = [(X.vacLetter ω,true)]) ∨
  (∃ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) ∧ T.OpenFactor ws true vb ∧ T.OpenFactor ws false va ∧
    (∀ l x y, vb = .coupon l x y → ws.word x = [] ∧ ws.word y = [(X.vacLetter l,true)]) ∧
    (∀ l x y, va = .coupon l x y → ws.word x = [] ∧ ws.word y = [(X.vacLetter l,true)]) ∧
    (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (ws.word w)) ∧
    (∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (ws.word w)) ∧
    J₀.src ws = vb.tgt ws ++ va.tgt ws ∧ J₀.tgt ws = v.2.flatMap (portWord word) ∧ J₀.Typed ws ∧
    ∀ s, IsNaturalMap T.alphabet.dim T.q (T.pass s) (J₀.src ws) (J₀.tgt ws) (J₀.eval T.alphabet ws))

variable (F : FuseAddrs) (pa : ℕ × Bool → ℕ) (rowAddr : ℕ → ℕ)

variable (T) in
/-- **The payload of a node of a disk at the start of the fusion**: a vacuum is the identity of its current, its vacuum
the factor of its shore; another coupon is its state on the row word; an owner is its map with its vacuum coupons
replaced by the identities of their words, the vacua its factors. -/
def initPay (i : ℕ) (v : MacroVertex) : NFPay K :=
  match v.1 with
  | .inl l =>
    if l ∈ T.vacua true then ⟨.identity (pa (v.2.headD (0,false))),some l,none,1⟩
    else if l ∈ T.vacua false then ⟨.identity (pa (v.2.headD (0,false))),none,some l,1⟩
    else ⟨.coupon l F.e₀ (rowAddr i),none,none,1⟩
  | .inr (.comp (.tensor vb va) J₀) =>
    ⟨.comp (.tensor (factorSplit vb).2 (factorSplit va).2) J₀,(factorSplit vb).1,(factorSplit va).1,1⟩
  | .inr r => ⟨r,none,none,1⟩

variable {X F pa rowAddr}

/-- **A node of a disk starts the fusion in the normal form**, representing its tensor. -/
theorem nfRep_init {ws : WordProgram} {cross : List ℕ} (fits : T.FuseFits X F ws cross) {word : ℕ → Word}
    {S : ℕ × ℕ × ℕ → Prop} {es : List ℕ} (pf : PortsFit ws cross pa word es) {v : MacroVertex} {i : ℕ}
    (hv : X.FuseNode ws word v) (hports : ∀ q ∈ v.2, q.1 ∈ es) (hrow : ws.word (rowAddr i) = v.2.flatMap (portWord word))
    (hS : (∀ l, v.1 = .inl l → S (l,F.e₀,rowAddr i)) ∧ ∀ recipe, v.1 = .inr recipe → ∀ c ∈ recipeTriples recipe, S c) :
    T.NFRep X ws pa word S v.2 (initPay T F pa rowAddr i v) (fun col => vertexTensor T.alphabet ws word col v) := by
  obtain ⟨kind,ports⟩ := v
  rcases hv with ⟨l,hl,hnt,hnf,nat⟩ | ⟨s,ω,r,hvr,hω,wr⟩ | ⟨vb,va,J₀,hr,hb,ha,tb,ta,cb,ca,hsrc,htgt,tJ,nat⟩
  · simp only at hl
    subst hl
    have e : initPay T F pa rowAddr i (.inl l,ports) = ⟨.coupon l F.e₀ (rowAddr i),none,none,1⟩ := by
      simp [initPay,hnt,hnf]
    rw [e]
    exact NFRep.coupon X fits pf hports hrow nat (hS.1 l rfl)
  · simp only [Prod.mk.injEq] at hvr
    obtain ⟨rfl,rfl⟩ := hvr
    have hr : r ∈ es := hports (r,false) List.mem_cons_self
    by_cases ht : ω ∈ T.vacua true
    · have e : initPay T F pa rowAddr i (.inl ω,[(r,false)]) = ⟨.identity (pa (r,false)),some ω,none,1⟩ := by
        simp [initPay,ht]
      rw [e]
      exact NFRep.vacuum X pf ht hr wr
    · have hf : ω ∈ T.vacua false := by
        cases s
        · exact hω
        · exact absurd hω ht
      have e : initPay T F pa rowAddr i (.inl ω,[(r,false)]) = ⟨.identity (pa (r,false)),none,some ω,1⟩ := by
        simp [initPay,ht,hf]
      rw [e]
      exact NFRep.vacuum X pf hf hr wr
  · simp only at hr
    subst hr
    exact NFRep.owner X pf hports hb ha tb ta cb ca hsrc htgt tJ
      (fun c hc => hS.2 _ rfl c (by simp [recipeTriples,hc])) nat

omit [Field K] [StarRing K] in
/-- The tensor of a node reads only the ribbons of its ports. -/
theorem local_vertexTensor {K' : Type} [CommRing K'] (A : Alphabet K') (ws : WordProgram) (word : ℕ → Word)
    (v : MacroVertex) : Local v.2 (fun col => vertexTensor A ws word col v) := by
  intro col col' agree
  have : v.2.flatMap (portColour col) = v.2.flatMap (portColour col') :=
    List.flatMap_congr fun q hq => by simp only [portColour,agree q hq]
  show vertexTensor A ws word col v = vertexTensor A ws word col' v
  unfold vertexTensor
  rw [this]

/-- **The nodes of a disk start its fusion** with the value of the disk, the internal ribbons remaining and the
boundary ports. -/
theorem fuseNet_init {ws : WordProgram} {cross : List ℕ} (fits : T.FuseFits X F ws cross) {word : ℕ → Word}
    {S : ℕ × ℕ × ℕ → Prop} {es : List ℕ} (pf : PortsFit ws cross pa word es) {O : List MacroVertex} {IO : List ℕ}
    {Bd : List (ℕ × Bool)}
    (kinds : ∀ v ∈ O, X.FuseNode ws word v)
    (rows : ∀ (i : ℕ) (h : i < O.length), ws.word (rowAddr i) = O[i].2.flatMap (portWord word))
    (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd)) (nd : IO.Nodup) (bd_out : ∀ q ∈ Bd, q.1 ∉ IO)
    (bdNd : (Bd.map Prod.fst).Nodup) (inEs : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ es)
    (hS : ∀ (i : ℕ) (h : i < O.length), (∀ l, O[i].1 = .inl l → S (l,F.e₀,rowAddr i)) ∧
      ∀ recipe, O[i].1 = .inr recipe → ∀ c ∈ recipeTriples recipe, S c) :
    T.FuseNet X ws pa word S es (O.mapIdx fun i v => (v.2,initPay T F pa rowAddr i v)) IO Bd
      (fun col => regionValue T.alphabet ws word IO O col) := by
  have hflat : (O.mapIdx fun i v => (v.2,initPay T F pa rowAddr i v)).flatMap Prod.fst = O.flatMap Prod.snd := by
    have : (O.mapIdx fun i v => (v.2,initPay T F pa rowAddr i v)).map Prod.fst = O.map Prod.snd := by
      refine List.ext_getElem (by simp) fun n h1 h2 => ?_
      simp
    simp only [List.flatMap,this]
  refine ⟨nd,by rw [hflat]; exact ports,bd_out,bdNd,fun q hq => ?_,?_⟩
  · rw [hflat] at hq
    obtain ⟨v,hv,hqv⟩ := List.mem_flatMap.mp hq
    exact inEs v hv q hqv
  · refine ⟨O.mapIdx fun i v => (v.2,(initPay T F pa rowAddr i v,fun col => vertexTensor T.alphabet ws word col v)),
      ?_,?_,?_⟩
    · refine List.ext_getElem (by simp) fun n h1 h2 => ?_
      simp [mapSnd]
    · intro a ha
      obtain ⟨n,hn,rfl⟩ := List.mem_mapIdx.mp ha
      exact ⟨nfRep_init fits pf (kinds _ (List.getElem_mem hn)) (inEs _ (List.getElem_mem hn)) (rows n hn) (hS n hn),
        local_vertexTensor _ _ _ _⟩
    · intro col
      unfold regionValue
      congr 1
      funext c
      congr 1
      refine List.ext_getElem (by simp) fun n h1 h2 => ?_
      simp

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct

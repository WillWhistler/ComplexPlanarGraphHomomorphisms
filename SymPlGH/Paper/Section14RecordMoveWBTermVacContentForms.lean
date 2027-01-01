module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacContentRecord
public import SymPlGH.Paper.Section14RecordMoveM2InvExprs
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitRot

/-!
# The unshaded bigon on records: the forms of the new contents (proof of Lemma 14.23, `Boxes`; Theorem 14.10)

The steps of the vacuum step on records append nodes to the program and to the expressions. With a program referring
backwards and expressions referring below it (`VacProg`), and a kit reading detached trees locally, the old nodes keep
their values (`nodeValue_vacPushWords`) and their forms stay sound (`FormSoundAt.vacPushWords`). The base vector `β_N`
on the node of its letter is a box whose form is the identity on its letter applied to it (`vacBetaForm_sound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **A program referring backwards, and expressions referring below it.** -/
def VacProg (r : Record) : Prop := Backward r.program ∧ ∀ e ∈ r.exprs, e.NodesBelow r.program.length

theorem vacPushWords_extends (r : Record) (ns : List (WordNode ℕ ℕ)) : r.Extends (r.vacPushWords ns) :=
  ⟨⟨ns, rfl⟩, ⟨[], by simp [Record.vacPushWords]⟩⟩

theorem pushExprs_extends (r : Record) (es : List ENode) : r.Extends (r.pushExprs es) :=
  ⟨⟨[], by rw [Record.pushExprs_program]; simp⟩, ⟨es, Record.pushExprs_exprs r es⟩⟩

variable {K : RecordKit} {Kt : OpenKit}

/-- **The old nodes keep their values** when nodes are appended to the program. -/
theorem nodeValue_vacPushWords (hK : K.DetachedLocal) {r : Record} (hP : VacProg r) (ns : List (WordNode ℕ ℕ))
    {i : ℕ} (hi : i < r.exprs.length) : nodeValue K (r.vacPushWords ns) i = nodeValue K r i :=
  nodeValue_extend hK (vacPushWords_extends r ns) hP.1 hP.2 i hi

/-- **A sound form stays sound** when nodes are appended to the program. -/
theorem Record.FormSoundAt.vacPushWords (hK : K.DetachedLocal) {r : Record} (hP : VacProg r) {f : BVForm}
    (h : r.FormSoundAt K Kt f) (ns : List (WordNode ℕ ℕ)) : (r.vacPushWords ns).FormSoundAt K Kt f := by
  obtain ⟨hn, hm, hb, hf⟩ := h
  refine ⟨hn, hm, ?_⟩
  rw [nodeValue_vacPushWords hK hP ns hn, nodeValue_vacPushWords hK hP ns hm]
  exact ⟨hb, hf⟩

/-- The base vectors of two optional bank wires: on no input, on the letters of the wires. -/
theorem vacBaseOf_shape {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) {R L : Option ℕ} (hR : OptBank bank true R)
    (hL : OptBank bank false L) : (K.baseOf R L).src = [] ∧ (K.baseOf R L).tgt = K.baseWordOf R L := by
  obtain ⟨a1, a2⟩ := optBase_shape ops hR
  obtain ⟨b1, b2⟩ := optBase_shape ops hL
  rw [optBase_baseOf]
  refine ⟨?_, ?_⟩
  · show (optBase K R).src ++ (optBase K L).src = []
    rw [a1, b1]; rfl
  · show (optBase K R).tgt ++ (optBase K L).tgt = _
    rw [a2, b2]; rfl

section Beta

variable {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The base vector `β_N` with its form**: the box at `baseTag N` on the node `pA` of its letter, and the gathering map
of `N` alone on the letter; the form `⟨n, none, some N, n + 1⟩` is sound. -/
theorem vacBetaForm_sound (ops : KitFormOps K Kt letters bank Gen) {r : Record} {N pA : ℕ} (hN : bank false N)
    (hpA : r.program.word pA = [K.wire N]) :
    (r.pushExprs [.fixed (ops.baseTag N) [] [pA], .fixedMap (ops.holdTag false N) [pA] [pA]]).FormSoundAt K Kt
        ⟨r.exprs.length, none, some N, r.exprs.length + 1⟩ ∧
      nodeValue K (r.pushExprs [.fixed (ops.baseTag N) [] [pA], .fixedMap (ops.holdTag false N) [pA] [pA]])
        r.exprs.length = K.fixedVal (ops.baseTag N) [] [K.wire N] ∧
      nodeValue K (r.pushExprs [.fixed (ops.baseTag N) [] [pA], .fixedMap (ops.holdTag false N) [pA] [pA]])
        (r.exprs.length + 1) = K.fixedVal (ops.holdTag false N) [K.wire N] [K.wire N] := by
  have v₀ : nodeValue K (r.pushExprs [.fixed (ops.baseTag N) [] [pA], .fixedMap (ops.holdTag false N) [pA] [pA]])
      r.exprs.length = K.fixedVal (ops.baseTag N) [] [K.wire N] := by
    have := nodeValue_pushExprs_mid K r [] (.fixed (ops.baseTag N) [] [pA]) [.fixedMap (ops.holdTag false N) [pA] [pA]]
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at this
    rw [this]
    simp [ENode.value, legWord, hpA, RecordKit.fixedVal]
  have v₁ : nodeValue K (r.pushExprs [.fixed (ops.baseTag N) [] [pA], .fixedMap (ops.holdTag false N) [pA] [pA]])
      (r.exprs.length + 1) = K.fixedVal (ops.holdTag false N) [K.wire N] [K.wire N] := by
    have := nodeValue_pushExprs_mid K r [.fixed (ops.baseTag N) [] [pA]] (.fixedMap (ops.holdTag false N) [pA] [pA]) []
    simp only [List.singleton_append, List.length_singleton] at this
    rw [this]
    simp [ENode.value, legWord, hpA, RecordKit.fixedVal]
  have hb : (K.baseOf none (some N)).tgt = [K.wire N] := by
    simp [RecordKit.baseOf, NVal.tensor, NVal.unit, ops.base_tgt false N hN]
  refine ⟨⟨by simp [Record.pushExprs_length], by simp [Record.pushExprs_length], ?_, ?_⟩, v₀, v₁⟩
  · show (nodeValue K _ (r.exprs.length + 1)).src = (K.baseOf none (some N)).tgt
    rw [v₁, hb]; rfl
  · show FormOf K.A.dim Kt (nodeValue K _ r.exprs.length) (K.baseOf none (some N)) (nodeValue K _ (r.exprs.length + 1))
    rw [v₀, v₁]
    refine ⟨fun o ho => ?_, ops.hold_natural hN⟩
    simp only [RecordKit.fixedVal] at ho
    have hs := ops.hold_sends_fixed hN o [] ho List.Forall₂.nil
    rw [NVal.comp_f (by rw [hb]; rfl), hb]
    rw [← hs]
    refine sumOver_congr _ _ fun m vm => ?_
    congr 1
    rw [ops.base_fixed false N hN m [] vm List.Forall₂.nil]
    have lm : m.length = 1 := valid_length vm
    obtain ⟨x, rfl⟩ : ∃ x, m = [x] := by
      match m, lm with
      | [x], _ => exact ⟨x, rfl⟩
    simp [RecordKit.baseOf, NVal.tensor, NVal.unit, ops.base_src false N hN, ops.base_tgt false N hN]

end Beta

/-! ## The letter nodes of wires -/

theorem length_wireAddrs (base : ℕ) : ∀ os : List (Option ℕ), (wireAddrs base os).length = (os.flatMap Option.toList).length
  | [] => rfl
  | none :: os => by simp [wireAddrs, length_wireAddrs base os]
  | some _ :: os => by simp [wireAddrs, length_wireAddrs (base + 1) os]

theorem mem_wireAddrs : ∀ (base : ℕ) (os : List (Option ℕ)), ∀ p ∈ wireAddrs base os,
    base ≤ p ∧ p < base + (os.flatMap Option.toList).length
  | _, [], p, hp => by simp [wireAddrs] at hp
  | base, none :: os, p, hp => by simpa [wireAddrs] using mem_wireAddrs base os p hp
  | base, some _ :: os, p, hp => by
    simp only [wireAddrs, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp
    · have := mem_wireAddrs (base + 1) os p hp
      simp only [List.flatMap_cons, Option.toList_some, List.length_append, List.length_singleton]
      omega

theorem wireAddrs_append : ∀ (base : ℕ) (os os' : List (Option ℕ)),
    wireAddrs base (os ++ os') = wireAddrs base os ++ wireAddrs (base + (os.flatMap Option.toList).length) os'
  | base, [], os' => by simp [wireAddrs]
  | base, none :: os, os' => by simp [wireAddrs, wireAddrs_append base os os']
  | base, some _ :: os, os' => by
    simp only [List.cons_append, wireAddrs, List.flatMap_cons, Option.toList_some, List.nil_append,
      List.length_cons, wireAddrs_append (base + 1) os os']
    rw [show base + ((os.flatMap Option.toList).length + 1) = base + 1 + (os.flatMap Option.toList).length by omega]

/-- **The letter nodes of wires read the letters of the wires.** -/
theorem legWord_wireAddrs (K : RecordKit) :
    ∀ (os : List (Option ℕ)) (ws more : WordProgram),
      legWord (ws ++ wireNodes K os ++ more) (wireAddrs ws.length os) = (os.flatMap Option.toList).map K.wire
  | [], _, _ => rfl
  | none :: os, ws, more => by
    simpa [wireAddrs, wireNodes] using legWord_wireAddrs K os ws more
  | some b :: os, ws, more => by
    have e : ws ++ wireNodes K (some b :: os) ++ more =
        (ws ++ [WordNode.letter (K.wire b).1 (K.wire b).2]) ++ wireNodes K os ++ more := by
      simp [wireNodes]
    have ih := legWord_wireAddrs K os (ws ++ [WordNode.letter (K.wire b).1 (K.wire b).2]) more
    simp only [List.length_append, List.length_singleton] at ih
    rw [e]
    simp only [wireAddrs, legWord, List.flatMap_cons, List.cons_append, Option.toList_some, List.map_cons] at ih ⊢
    rw [ih]
    rw [show ws ++ [WordNode.letter (K.wire b).1 (K.wire b).2] ++ wireNodes K os ++ more =
      (ws ++ [WordNode.letter (K.wire b).1 (K.wire b).2]) ++ (wireNodes K os ++ more) by simp,
      WordProgram.word_append _ _ (by simp), word_snoc]
    simp [WordNode.read]

theorem legWord_append_left (ws : WordProgram) (a b : List ℕ) : legWord ws (a ++ b) = legWord ws a ++ legWord ws b := by
  simp [legWord]

theorem baseWordOf_eq (K : RecordKit) (R L : Option ℕ) : K.baseWordOf R L = ([R, L].flatMap Option.toList).map K.wire := by
  simp [RecordKit.baseWordOf]

/-! ## Programs and expressions referring backwards -/

theorem vacNodesBelow_mono {b b' : ℕ} (hb : b ≤ b') : ∀ e : ENode, e.NodesBelow b → e.NodesBelow b'
  | .fixed _ s g, h => ⟨fun p hp => by have := h.1 p hp; omega, fun p hp => by have := h.2 p hp; omega⟩
  | .cup p, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .placeCup p _ _, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .close _ _ p, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .ident p, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .fixedMap _ s g, h => ⟨fun p hp => by have := h.1 p hp; omega, fun p hp => by have := h.2 p hp; omega⟩
  | .transport p _ _, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .detached t _, h => RTree.nodesBelow_mono hb t h
  | .juxt _ _, _ => trivial
  | .rotate _ _, _ => trivial
  | .apply _ _, _ => trivial
  | .scalar _ _, _ => trivial
  | .mtensor _ _, _ => trivial
  | .mcomp _ _, _ => trivial
  | .bend _ _, _ => trivial
  | .rotMap _ _ _ _, _ => trivial

/-- A node of a program refers below an address. -/
def vacRefsBelow (b : ℕ) : WordNode ℕ ℕ → Prop
  | .cat x y => x < b ∧ y < b
  | .dual x => x < b
  | _ => True

theorem backward_append {ws more : WordProgram} (h : Backward ws)
    (hm : ∀ k (hk : k < more.length), vacRefsBelow (ws.length + k) more[k]) : Backward (ws ++ more) := by
  intro i hi
  by_cases h₁ : i < ws.length
  · have := h i h₁
    rw [List.getElem_append_left h₁]
    exact this
  · have hk : i - ws.length < more.length := by simp at hi; omega
    rw [List.getElem_append_right (by omega)]
    have := hm (i - ws.length) hk
    rw [show ws.length + (i - ws.length) = i by omega] at this
    revert this
    cases more[i - ws.length] <;> simp [vacRefsBelow]

theorem vacProg_pushWords {r : Record} (hP : VacProg r) {ns : List (WordNode ℕ ℕ)}
    (hm : ∀ k (hk : k < ns.length), vacRefsBelow (r.program.length + k) ns[k]) : VacProg (r.vacPushWords ns) := by
  refine ⟨backward_append hP.1 hm, fun e he => ?_⟩
  have := hP.2 e he
  show e.NodesBelow (r.program ++ ns).length
  exact vacNodesBelow_mono (by simp) e this

/-! ## The juxtaposition with the base vector -/

section Juxt

variable {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The juxtaposition of a content with `β_N`** (`vacJuxtStep`): the new form is sound, the new node is the old node
beside the box `β_N`, the wires of the new form are in the banks, its node and map have one target, its map is
generated, and the program and expressions still refer backwards. -/
theorem vacJuxtStep_sound (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (ops : KitFormOps K Kt letters bank Gen)
    (M : MapClosure K.A.dim letters Gen) (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {rf : Record × BVForm}
    {N pA : ℕ} (hP : VacProg rf.1) (hf : rf.1.FormSoundAt K Kt rf.2) (hR : OptBank bank true rf.2.right)
    (hL : OptBank bank false rf.2.left) (hN : bank false N) (hpA : pA < rf.1.program.length)
    (hpw : rf.1.program.word pA = [K.wire N])
    (hv : (nodeValue K rf.1 rf.2.node).tgt = (nodeValue K rf.1 rf.2.map).tgt) (hg : Gen (nodeValue K rf.1 rf.2.map)) :
    (vacJuxtStep ops N pA rf).1.FormSoundAt K Kt (vacJuxtStep ops N pA rf).2 ∧
      nodeValue K (vacJuxtStep ops N pA rf).1 (vacJuxtStep ops N pA rf).2.node =
        (nodeValue K rf.1 rf.2.node).tensor (K.fixedVal (ops.baseTag N) [] [K.wire N]) ∧
      OptBank bank true (vacJuxtStep ops N pA rf).2.right ∧ OptBank bank false (vacJuxtStep ops N pA rf).2.left ∧
      (nodeValue K (vacJuxtStep ops N pA rf).1 (vacJuxtStep ops N pA rf).2.node).tgt =
        (nodeValue K (vacJuxtStep ops N pA rf).1 (vacJuxtStep ops N pA rf).2.map).tgt ∧
      Gen (nodeValue K (vacJuxtStep ops N pA rf).1 (vacJuxtStep ops N pA rf).2.map) ∧
      VacProg (vacJuxtStep ops N pA rf).1 ∧ rf.1.Extends (vacJuxtStep ops N pA rf).1 := by
  obtain ⟨r, f₁⟩ := rf
  simp only at hP hf hR hL hpA hpw hv hg ⊢
  set n := r.exprs.length with hn
  set fβ : BVForm := ⟨n, none, some N, n + 1⟩ with hfβ
  set gR := ops.gatherR f₁.right f₁.left none (some N) with hgR
  set gL := ops.gatherL f₁.right f₁.left none (some N) with hgL
  set tag := ops.gatherTag f₁.right f₁.left none (some N) with htag
  set ci := ops.gatherConst f₁.right f₁.left none (some N) with hci
  set r₀ := r.pushExprs [.fixed (ops.baseTag N) [] [pA], .fixedMap (ops.holdTag false N) [pA] [pA]] with hr₀
  set r₁ := r₀.vacPushWords (wireNodes K [gR, gL, f₁.right, f₁.left]) with hr₁
  set b := r.program.length with hb
  set src := wireAddrs b [gR, gL] with hsrc
  set tgt := wireAddrs (b + src.length) [f₁.right, f₁.left] ++ [pA] with htgt
  set r₂ := r₁.pushExpr (.fixedMap tag src tgt) with hr₂
  have hout : vacJuxtStep ops N pA (r, f₁) =
      (r₂.pushExprs (juxtNodes r₂.exprs.length f₁ fβ (n + 2) ci), ⟨r₂.exprs.length + 3, gR, gL, r₂.exprs.length + 2⟩) :=
    rfl
  rw [hout]
  have hNo : OptBank bank false (some N) := fun x hx => by cases hx; exact hN
  have hNone : OptBank bank true (none : Option ℕ) := fun x hx => by cases hx
  have bR := ops.gather_bankR _ _ _ _ hR hL hNone hNo
  have bL := ops.gather_bankL _ _ _ _ hR hL hNone hNo
  -- lengths
  have l₀ : r₀.exprs.length = n + 2 := by rw [hr₀, Record.pushExprs_length]; rfl
  have l₁ : r₁.exprs.length = n + 2 := l₀
  have l₂ : r₂.exprs.length = n + 3 := by simp [hr₂, l₁]
  have pl₀ : r₀.program = r.program := Record.pushExprs_program r _
  -- the program and expressions refer backwards
  have hP₀ : VacProg r₀ := by
    refine ⟨by rw [pl₀]; exact hP.1, fun e he => ?_⟩
    rw [hr₀, Record.pushExprs_exprs] at he
    rw [pl₀]
    rcases List.mem_append.mp he with h | h
    · exact hP.2 e h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨fun p hp => by simp at hp, fun p hp => by simp at hp; omega⟩
      · exact ⟨fun p hp => by simp at hp; subst hp; exact hpA, fun p hp => by simp at hp; subst hp; exact hpA⟩
  have hP₁ : VacProg r₁ := vacProg_pushWords hP₀ fun k hk => by
    simp only [wireNodes, List.getElem_map]; trivial
  have pl₁ : r₁.program = r.program ++ wireNodes K [gR, gL, f₁.right, f₁.left] := by rw [hr₁, ← pl₀]; rfl
  -- the words of the gathering map
  have hsplit : wireAddrs b [gR, gL, f₁.right, f₁.left] =
      src ++ wireAddrs (b + src.length) [f₁.right, f₁.left] := by
    rw [show [gR, gL, f₁.right, f₁.left] = [gR, gL] ++ [f₁.right, f₁.left] from rfl, wireAddrs_append, hsrc,
      length_wireAddrs]
  have hw := legWord_wireAddrs K [gR, gL, f₁.right, f₁.left] r.program []
  rw [List.append_nil, hsplit, legWord_append_left] at hw
  have hsw : legWord r₁.program src = K.baseWordOf gR gL := by
    have h1 := legWord_wireAddrs K [gR, gL] r.program (wireNodes K [f₁.right, f₁.left])
    rw [pl₁, show wireNodes K [gR, gL, f₁.right, f₁.left] = wireNodes K [gR, gL] ++ wireNodes K [f₁.right, f₁.left] by
      simp [wireNodes], ← List.append_assoc, h1, baseWordOf_eq]
  have hlenw : legWord r₁.program src ++ legWord r₁.program (wireAddrs (b + src.length) [f₁.right, f₁.left]) =
      ([gR, gL, f₁.right, f₁.left].flatMap Option.toList).map K.wire := by rw [pl₁]; exact hw
  have htw : legWord r₁.program tgt = K.baseWordOf f₁.right f₁.left ++ K.baseWordOf none (some N) := by
    rw [htgt, legWord_append_left]
    have e₁ : legWord r₁.program (wireAddrs (b + src.length) [f₁.right, f₁.left]) = K.baseWordOf f₁.right f₁.left := by
      rw [hsw] at hlenw
      rw [baseWordOf_eq] at hlenw ⊢
      have := hlenw
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append] at this ⊢
      simpa [List.append_assoc] using this
    rw [e₁]
    have e₂ : legWord r₁.program [pA] = [K.wire N] := by
      simp only [legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [pl₁, WordProgram.word_append _ _ hpA, hpw]
    rw [e₂]; simp [RecordKit.baseWordOf]
  -- the values in `r₂`
  have vg : nodeValue K r₂ (n + 2) = K.fixedVal tag (K.baseWordOf gR gL)
      (K.baseWordOf f₁.right f₁.left ++ K.baseWordOf none (some N)) := by
    rw [show n + 2 = r₁.exprs.length from l₁.symm, hr₂, nodeValue_pushExpr_last]
    simp only [ENode.value, hsw, htw, RecordKit.fixedVal]
  obtain ⟨hβs, vβ, vβm⟩ := vacBetaForm_sound ops (r := r) hN hpw
  have hn₁ : f₁.node < n := hf.1
  have hm₁ : f₁.map < n := hf.2.1
  have keep₁ : ∀ i, i < n → nodeValue K r₂ i = nodeValue K r i := by
    intro i hi
    rw [hr₂, nodeValue_pushExpr_lt K r₁ _ (by rw [l₁]; omega), hr₁, nodeValue_vacPushWords hK hP₀ _ (by rw [l₀]; omega),
      hr₀, nodeValue_pushExprs_lt K r _ hi]
  have keepβ : ∀ i, i < n + 2 → nodeValue K r₂ i = nodeValue K r₀ i := by
    intro i hi
    rw [hr₂, nodeValue_pushExpr_lt K r₁ _ (by rw [l₁]; omega), hr₁, nodeValue_vacPushWords hK hP₀ _ (by rw [l₀]; omega)]
  have vβ' : nodeValue K r₂ fβ.node = K.fixedVal (ops.baseTag N) [] [K.wire N] := by
    rw [keepβ fβ.node (by simp [hfβ])]; exact vβ
  have vβm' : nodeValue K r₂ fβ.map = K.fixedVal (ops.holdTag false N) [K.wire N] [K.wire N] := by
    rw [keepβ fβ.map (by simp [hfβ])]; exact vβm
  have hf₁' : r₂.FormSoundAt K Kt f₁ := by
    refine ⟨by rw [l₂]; omega, by rw [l₂]; omega, ?_⟩
    rw [keep₁ _ hn₁, keep₁ _ hm₁]; exact hf.2.2
  have hfβ' : r₂.FormSoundAt K Kt fβ := by
    refine ⟨by rw [l₂]; simp [hfβ], by rw [l₂]; simp [hfβ], ?_⟩
    rw [keepβ _ (by simp [hfβ]), keepβ _ (by simp [hfβ])]; exact hβs.2.2
  have bshape := vacBaseOf_shape ops bR bL
  have b₁shape := vacBaseOf_shape ops hR hL
  have bβshape := vacBaseOf_shape ops hNone hNo
  have key := formSound_juxt hdim hf₁' hfβ' (g := n + 2) (ci := ci) (by rw [l₂]; omega) (R := gR) (L := gL)
    (ops.gatherC_ne _ _ _ _ hR hL hNone hNo) (ops.gather_const _ _ _ _ hR hL hNone hNo)
    (by rw [keep₁ _ hn₁, keep₁ _ hm₁]; exact hv) (by rw [vβ', vβm']; rfl)
    (by rw [vg, keep₁ _ hm₁, vβm', hf.2.2.1, b₁shape.2]; simp [RecordKit.fixedVal, identVal,
      RecordKit.baseWordOf])
    (by rw [vg, bshape.2]; rfl) bshape.1
    (by rw [vg]; exact ops.gather_sends _ _ _ _ hR hL hNone hNo)
    (by rw [vg]; exact ops.gather_natural _ _ _ _ hR hL hNone hNo)
  rw [l₂] at key ⊢
  set es := juxtNodes (n + 3) f₁ fβ (n + 2) ci with hes
  have hesl : es.length = 4 := rfl
  have vnode : nodeValue K (r₂.pushExprs es) (n + 3 + 3) =
      (nodeValue K r f₁.node).tensor (K.fixedVal (ops.baseTag N) [] [K.wire N]) := by
    have := nodeValue_pushExprs_get K r₂ es 3 (by rw [hesl]; omega)
    rw [l₂] at this
    rw [this]
    show ENode.value K r₂.program (nodeValue K (r₂.pushExprs (es.take 3))) (ENode.juxt f₁.node fβ.node) = _
    simp only [ENode.value]
    rw [nodeValue_pushExprs_lt K r₂ _ (by rw [l₂]; omega), nodeValue_pushExprs_lt K r₂ _ (by rw [l₂]; simp [hfβ]),
      keep₁ _ hn₁, vβ']
  have vmap : nodeValue K (r₂.pushExprs es) (n + 3 + 2) = NVal.smul (K.const ci)
      (NVal.comp K.A.dim (nodeValue K r₂ (n + 2)) ((nodeValue K r f₁.map).tensor
        (K.fixedVal (ops.holdTag false N) [K.wire N] [K.wire N]))) := by
    have h₂ := nodeValue_pushExprs_get K r₂ es 2 (by rw [hesl]; omega)
    have h₁ := nodeValue_pushExprs_get K r₂ es 1 (by rw [hesl]; omega)
    have h₀ := nodeValue_pushExprs_get K r₂ es 0 (by rw [hesl]; omega)
    rw [l₂] at h₀ h₁ h₂
    rw [h₂]
    show ENode.value K r₂.program (nodeValue K (r₂.pushExprs (es.take 2))) (ENode.scalar ci (n + 3 + 1)) = _
    simp only [ENode.value]
    rw [← nodeValue_pushExprs_prefix K r₂ (es.take 2) (es.drop 2) (by rw [l₂, List.length_take, hesl]; omega), List.take_append_drop,
      h₁]
    show NVal.smul (K.const ci) (ENode.value K r₂.program (nodeValue K (r₂.pushExprs (es.take 1)))
      (ENode.mcomp (n + 2) (n + 3))) = _
    simp only [ENode.value]
    rw [nodeValue_pushExprs_lt K r₂ _ (by rw [l₂]; omega),
      ← nodeValue_pushExprs_prefix K r₂ (es.take 1) (es.drop 1) (by rw [l₂, List.length_take, hesl]; omega), List.take_append_drop,
      show n + 3 = n + 3 + 0 from rfl, h₀]
    show NVal.smul (K.const ci) (NVal.comp K.A.dim (nodeValue K r₂ (n + 2))
      (ENode.value K r₂.program (nodeValue K (r₂.pushExprs (es.take 0))) (ENode.mtensor f₁.map fβ.map))) = _
    simp only [ENode.value]
    rw [nodeValue_pushExprs_lt K r₂ _ (by rw [l₂]; omega), nodeValue_pushExprs_lt K r₂ _ (by rw [l₂]; simp [hfβ]),
      keep₁ _ hm₁, vβm']
  refine ⟨key, vnode, bR, bL, ?_, ?_, ?_, ?_⟩
  · rw [vnode, vmap]
    simp only [NVal.tensor, NVal.smul, NVal.comp, RecordKit.fixedVal, identVal, ← hv]
  · rw [vmap]
    refine M.juxt _ ?_ ?_ hg (ops.hold_gen hN)
    · rw [vg]
      show _ = (nodeValue K r f₁.map).src ++ [K.wire N]
      rw [hf.2.2.1, b₁shape.2]; simp [RecordKit.fixedVal, RecordKit.baseWordOf]
    · rw [vg]; exact ops.gather_gen _ _ _ _ hR hL hNone hNo
  · refine ⟨?_, fun e he => ?_⟩
    · rw [Record.pushExprs_program]; show Backward r₁.program; exact hP₁.1
    · rw [Record.pushExprs_exprs] at he
      rw [Record.pushExprs_program]
      rcases List.mem_append.mp he with h | h
      · rw [hr₂] at h
        simp only [Record.pushExpr, List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact hP₁.2 e h
        · have hl₁ : r₁.program.length = b + ([gR, gL, f₁.right, f₁.left].flatMap Option.toList).length := by
            rw [pl₁]; simp [wireNodes, hb]
          have hsl : src.length = ([gR, gL].flatMap Option.toList).length := length_wireAddrs _ _
          have hl₂ : r₂.program.length = r₁.program.length := rfl
          rw [hl₂]
          refine ⟨fun p hp => ?_, fun p hp => ?_⟩
          · have := mem_wireAddrs b [gR, gL] p hp
            rw [hl₁]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append] at this ⊢
            omega
          · rw [htgt, List.mem_append] at hp
            rcases hp with hp | hp
            · have := mem_wireAddrs _ [f₁.right, f₁.left] p hp
              rw [hsl] at this
              rw [hl₁]
              simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append] at this ⊢
              omega
            · rw [List.mem_singleton] at hp; subst hp; rw [hl₁]; omega
      · simp only [hes, juxtNodes, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl <;> trivial
  · refine ⟨⟨wireNodes K [gR, gL, f₁.right, f₁.left], by rw [Record.pushExprs_program]; exact pl₁⟩,
      ⟨[.fixed (ops.baseTag N) [] [pA], .fixedMap (ops.holdTag false N) [pA] [pA], .fixedMap tag src tgt] ++ es, ?_⟩⟩
    rw [Record.pushExprs_exprs]
    simp [hr₂, hr₁, hr₀, Record.pushExpr, Record.vacPushWords, Record.pushExprs_exprs]

end Juxt

/-! ## The rotations -/

theorem dualItemNode_refs (r : Record) (base : ℕ) (it : RItem) (hn : it.node < base) :
    (∀ k (hk : k < (dualItemNode r base it).1.length), vacRefsBelow (base + k) (dualItemNode r base it).1[k]) ∧
      (dualItemNode r base it).2 < base + (dualItemNode r base it).1.length ∧ (dualItemNode r base it).1.length ≤ 1 := by
  unfold dualItemNode
  split
  · refine ⟨fun k hk => by simp at hk, by simp; omega, by simp⟩
  · refine ⟨fun k hk => ?_, by simp, by simp⟩
    simp only [List.length_singleton] at hk
    have : k = 0 := by omega
    subst this
    simp only [List.getElem_singleton, vacRefsBelow]; omega

/-- **The nodes of a dual chain refer backwards**, its node lies on them, and there are at most two for each item. -/
theorem dualChain_refs (r : Record) :
    ∀ (Y : List RItem) (base : ℕ), (∀ it ∈ Y, it.node < base) →
      (∀ k (hk : k < (dualChain r base Y).1.length), vacRefsBelow (base + k) (dualChain r base Y).1[k]) ∧
        (Y ≠ [] → (dualChain r base Y).2 < base + (dualChain r base Y).1.length) ∧
        (dualChain r base Y).1.length ≤ 2 * Y.length
  | [], _, _ => ⟨fun k hk => by simp [dualChain] at hk, fun h => absurd rfl h, by simp [dualChain]⟩
  | [it], base, h => by
    obtain ⟨h₁, h₂, h₃⟩ := dualItemNode_refs r base it (h it List.mem_cons_self)
    exact ⟨h₁, fun _ => h₂, by simp [dualChain]; omega⟩
  | it :: it' :: rest, base, h => by
    obtain ⟨ha, ha2, hal⟩ := dualChain_refs r (it' :: rest) base fun x hx => h x (List.mem_cons_of_mem _ hx)
    set a := dualChain r base (it' :: rest) with hadef
    have ha2' := ha2 (List.cons_ne_nil _ _)
    obtain ⟨hb, hb2, hbl⟩ := dualItemNode_refs r (base + a.1.length) it (by have := h it List.mem_cons_self; omega)
    set b := dualItemNode r (base + a.1.length) it with hbdef
    have hd : dualChain r base (it :: it' :: rest) = (a.1 ++ b.1 ++ [.cat a.2 b.2], base + a.1.length + b.1.length) :=
      rfl
    rw [hd]
    refine ⟨fun k hk => ?_, fun _ => by simp; omega, by simp; simp at hal; omega⟩
    simp only [List.length_append, List.length_singleton] at hk
    by_cases k₁ : k < a.1.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left k₁]; exact ha k k₁
    · by_cases k₂ : k < a.1.length + b.1.length
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        have := hb (k - a.1.length) (by omega)
        rw [show base + a.1.length + (k - a.1.length) = base + k by omega] at this
        exact this
      · rw [List.getElem_append_right (by simp; omega)]
        have hk' : k - (a.1 ++ b.1).length = 0 := by simp; omega
        simp only [hk', List.getElem_singleton, vacRefsBelow]
        constructor <;> omega

section Rot

variable {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **A rotation of a content with its form by the letters of the items `Y`** (`vacRotStep`, `Y` nonempty): the new
form is sound, the new node is the old node rotated, the wires stay in the banks, the node and the map have one
target, the map is generated, and the program and expressions still refer backwards. -/
theorem vacRotStep_sound (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (r₀ : Record) {Y : List RItem} (hY : Y ≠ [])
    {rf : Record × BVForm} (hP : VacProg rf.1) (hf : rf.1.FormSoundAt K Kt rf.2) (hR : OptBank bank true rf.2.right)
    (hL : OptBank bank false rf.2.left)
    (hYn : ∀ it ∈ Y, it.node < rf.1.program.length ∧ rf.1.program.word it.node = r₀.program.word it.node)
    (hon : MagicBlocks.OnWord letters (Y.flatMap r₀.itemWord)) {R : Word}
    (hv : (nodeValue K rf.1 rf.2.node).tgt = Y.flatMap r₀.itemWord ++ R)
    (hJ : (nodeValue K rf.1 rf.2.map).tgt = Y.flatMap r₀.itemWord ++ R) (hg : Gen (nodeValue K rf.1 rf.2.map)) :
    (vacRotStep ops r₀ Y rf).1.FormSoundAt K Kt (vacRotStep ops r₀ Y rf).2 ∧
      nodeValue K (vacRotStep ops r₀ Y rf).1 (vacRotStep ops r₀ Y rf).2.node =
        NVal.rotateOut (Y.flatMap r₀.itemWord).length (nodeValue K rf.1 rf.2.node) ∧
      OptBank bank true (vacRotStep ops r₀ Y rf).2.right ∧ OptBank bank false (vacRotStep ops r₀ Y rf).2.left ∧
      (nodeValue K (vacRotStep ops r₀ Y rf).1 (vacRotStep ops r₀ Y rf).2.node).tgt =
        R ++ Y.flatMap r₀.itemWord ∧
      (nodeValue K (vacRotStep ops r₀ Y rf).1 (vacRotStep ops r₀ Y rf).2.map).tgt =
        R ++ Y.flatMap r₀.itemWord ∧
      Gen (nodeValue K (vacRotStep ops r₀ Y rf).1 (vacRotStep ops r₀ Y rf).2.map) ∧
      VacProg (vacRotStep ops r₀ Y rf).1 ∧ rf.1.Extends (vacRotStep ops r₀ Y rf).1 ∧
      (vacRotStep ops r₀ Y rf).1.program.length ≤ rf.1.program.length + 2 * Y.length := by
  obtain ⟨r, f⟩ := rf
  simp only at hP hf hR hL hYn hv hJ hg ⊢
  set P := Y.flatMap r₀.itemWord with hPdef
  set ch := dualChain r₀ r.program.length Y with hch
  set r₁ := r.vacPushWords ch.1 with hr₁
  have hout : vacRotStep ops r₀ Y (r, f) =
      (r₁.pushExprs (rotateNodes ops r₁ f ch.2 (itemsLetters' r₀ Y)), rotateForm ops r₁ f ch.2) := by
    unfold vacRotStep
    rw [ite_eq_right hY]
  rw [hout]
  dsimp only
  obtain ⟨hch₂, hw⟩ := word_dualChain r₀ Y r.program hY hYn
  obtain ⟨hrefs, hch₂', hchl⟩ := dualChain_refs r₀ Y r.program.length fun it hit => (hYn it hit).1
  have hp : r₁.program.word ch.2 = WordNode.dualWord P := hw
  have hk : itemsLetters' r₀ Y = (r₁.program.word ch.2).length := by
    rw [hp, length_dualWord']; rfl
  have hP₁ : VacProg r₁ := vacProg_pushWords hP hrefs
  have hf₁ : r₁.FormSoundAt K Kt f := hf.vacPushWords hK hP ch.1
  have kn : nodeValue K r₁ f.node = nodeValue K r f.node := nodeValue_vacPushWords hK hP ch.1 hf.1
  have km : nodeValue K r₁ f.map = nodeValue K r f.map := nodeValue_vacPushWords hK hP ch.1 hf.2.1
  have hQ : MagicBlocks.OnWord letters (r₁.program.word ch.2) := by rw [hp]; exact MapClosure.onWord_dual hon
  obtain ⟨key, vnode, genimp⟩ := formSound_rotateNodes (P := P) (R := R) hdim PL ops M hf₁ hR hL hp hQ
    (by rw [kn]; exact hv) (by rw [km]; exact hJ)
  have hkP : itemsLetters' r₀ Y = P.length := rfl
  rw [hkP]
  have hmt := rotateNodes_map_tgt (K := K) ops M (r := r₁) (fm := f) (by show f.map < r₁.exprs.length; exact hf.2.1) hR hQ
  rw [hp, length_dualWord'] at hmt
  refine ⟨key, by show nodeValue K _ (r₁.exprs.length + 4) = _; rw [vnode, kn], optBank_rotWire ops hQ hR, optBank_rotWire ops hQ hL, ?_, ?_,
    genimp hbl (by rw [km]; exact hg), ?_, ?_, ?_⟩
  · rw [show (rotateForm ops r₁ f ch.2).node = r₁.exprs.length + 4 from rfl, vnode, kn]
    simp [NVal.rotateOut, hv]
  · rw [show (rotateForm ops r₁ f ch.2).map = r₁.exprs.length + 3 from rfl, hmt, km, hJ, List.drop_left,
      vac_dualWord_dualWord]
  · refine ⟨by rw [Record.pushExprs_program]; exact hP₁.1, fun e he => ?_⟩
    rw [Record.pushExprs_exprs] at he
    rw [Record.pushExprs_program]
    rcases List.mem_append.mp he with h | h
    · exact hP₁.2 e h
    · exact rotateNodes_below ops r₁ f (show ch.2 < r₁.program.length by simp [hr₁, Record.vacPushWords]; omega) e h
  · exact ⟨⟨ch.1, by rw [Record.pushExprs_program]; rfl⟩, ⟨rotateNodes ops r₁ f ch.2 P.length, by
      rw [Record.pushExprs_exprs]; rfl⟩⟩
  · rw [Record.pushExprs_program]; simp [hr₁, Record.vacPushWords]; omega

end Rot

/-! ## The emitted vector of the disk -/

theorem vac_natural_cupOf {letters : List ℕ} (PL : PassLaws Kt letters) {Y : Word}
    (hY : MagicBlocks.OnWord letters Y) : NaturalVal Kt (NVal.cupOf Y) := fun s =>
  isNaturalMap_ofState (by
    refine (isNaturalState_cup (PL.magic s) Y hY fun x hx => PL.mate s x (hY x hx)).congr_valid ?_
    intro l _
    simp [NVal.cupOf])

theorem vac_gen_cupOf {dim : ℕ → ℕ} {letters : List ℕ} {Gen : NVal → Prop} (M : MapClosure dim letters Gen) {Y : Word}
    (hY : MagicBlocks.OnWord letters Y) : Gen (NVal.cupOf Y) := by
  have h := M.cup (A := identVal []) (Y₁ := []) (Y₂ := []) hY rfl (M.ident [] (fun x hx => by simp at hx))
  refine M.congr (A := NVal.insertOut ([] : Word).length (NVal.cupOf Y) (identVal [])) rfl (by simp [NVal.insertOut, identVal]) ?_ h
  intro o i vo vi
  have hi : i = [] := valid_nil_iff.mp vi
  subst hi
  have lo : o.length = (NVal.cupOf Y).tgt.length := by
    have := valid_length vo
    simpa [NVal.insertOut, identVal] using this
  show (NVal.cupOf Y).f ((o.drop 0).take (NVal.cupOf Y).tgt.length) [] *
    (identVal []).f (o.take 0 ++ o.drop (0 + (NVal.cupOf Y).tgt.length)) [] = (NVal.cupOf Y).f o []
  rw [List.drop_zero, List.take_of_length_le (le_of_eq lo), Nat.zero_add, List.drop_of_length_le (le_of_eq lo)]
  simp [identVal]

/-- The identity on one letter with a cup placed after it is natural: it agrees with the identity beside the cup. -/
theorem natural_placeCup_ident {letters : List ℕ} (PL : PassLaws Kt letters) {wb M : Letter}
    (hM : MagicBlocks.OnWord letters [M]) :
    NaturalVal Kt (NVal.insertOut 1 (NVal.cupOf [M]) (identVal [wb])) := by
  have T := natural_tensor (natural_ident (Kt := Kt) [wb]) (vac_natural_cupOf PL hM)
  intro s
  have h := T s
  have hs : ((identVal [wb]).tensor (NVal.cupOf [M])).src = (NVal.insertOut 1 (NVal.cupOf [M]) (identVal [wb])).src := by
    simp [NVal.tensor, NVal.insertOut, identVal, NVal.cupOf]
  have ht : ((identVal [wb]).tensor (NVal.cupOf [M])).tgt = (NVal.insertOut 1 (NVal.cupOf [M]) (identVal [wb])).tgt := by
    simp [NVal.tensor, NVal.insertOut, identVal, NVal.cupOf]
  rw [hs, ht] at h
  refine IsNaturalMap.congr_valid (fun y x vy vx => ?_) h
  have ly : y.length = 3 := by
    have := valid_length vy; simpa [NVal.insertOut, identVal, NVal.cupOf, WordNode.dualWord] using this
  have lx : x.length = 1 := by
    have := valid_length vx; simpa [NVal.insertOut, identVal] using this
  simp only [NVal.tensor, NVal.insertOut, identVal, NVal.cupOf, List.length_cons, List.length_nil,
    Nat.reduceAdd, List.length_append, WordNode.dualWord, List.reverse_cons, List.reverse_nil,
    List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.length_singleton]
  match y, x, ly, lx with
  | [a, b, c], [d], _, _ => simp; split_ifs <;> rfl

section Disk

variable {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The emitted vector of the disk with its form**, with a right wire `b`: its form, the node itself read as the map
`G` applied to the base vector, is sound; `G` is generated; the program and expressions still refer backwards. -/
theorem vacDisk_sound_some (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (uTag : ℕ) {r : Record} (hP : VacProg r) {fm : BVForm}
    (hf : r.FormSoundAt K Kt fm) {b N : ℕ} (hR : fm.right = some b) (hbB : bank true b) (hL : fm.left = some N)
    (hN : bank false N) {pA : ℕ} (hpA : pA < r.program.length) (hpw : r.program.word pA = [K.wire N])
    (hg : Gen (nodeValue K r fm.map)) :
    let r₂ := (r.vacPushWords ([WordNode.dual pA] ++ [WordNode.letter (K.wire b).1 (K.wire b).2])).pushExprs
      (vacDiskNodes ops uTag r.exprs.length fm.map pA r.program.length (r.program.length + 1) (some b))
    let G := NVal.comp K.A.dim ((K.fixedVal (ops.holdTag true b) [K.wire b] [K.wire b]).tensor (NVal.cupOf [K.wire N]))
      ((nodeValue K r fm.map).tensor (identVal (WordNode.dualWord [K.wire N])))
    r₂.FormSoundAt K Kt ⟨vacDiskNode r.exprs.length (some b), some b, none, vacDiskMap r.exprs.length (some b)⟩ ∧
      nodeValue K r₂ (vacDiskMap r.exprs.length (some b)) = G ∧
      nodeValue K r₂ (vacDiskNode r.exprs.length (some b)) =
        NVal.comp K.A.dim (K.fixedVal (ops.baseTag b) [] [K.wire b]) G ∧
      Gen G ∧ VacProg r₂ ∧ r.Extends r₂ ∧
      r₂.program.length = r.program.length + 2 ∧ r₂.exprs.length = r.exprs.length + 8 := by
  intro r₂ G
  set r₁ := r.vacPushWords ([WordNode.dual pA] ++ [WordNode.letter (K.wire b).1 (K.wire b).2]) with hr₁
  obtain ⟨vG, vV⟩ := vacDiskNodes_value_some (K := K) ops uTag fm.map pA r hf.2.1 hpA hpw (b := b)
  have km : nodeValue K r₁ fm.map = nodeValue K r fm.map := nodeValue_vacPushWords hK hP _ hf.2.1
  rw [km] at vG vV
  have hJs : (nodeValue K r fm.map).src = [K.wire b, K.wire N] := by
    rw [hf.2.2.1, (vacBaseOf_shape ops (R := fm.right) (L := fm.left) (by rw [hR]; intro x hx; cases hx; exact hbB)
      (by rw [hL]; intro x hx; cases hx; exact hN)).2, hR, hL]; rfl
  have hAB : ((K.fixedVal (ops.holdTag true b) [K.wire b] [K.wire b]).tensor (NVal.cupOf [K.wire N])).tgt =
      ((nodeValue K r fm.map).tensor (identVal (WordNode.dualWord [K.wire N]))).src := by
    simp [NVal.insertOut, NVal.cupOf, identVal, RecordKit.fixedVal, NVal.tensor, hJs, WordNode.dualWord]
  have hMl : MagicBlocks.OnWord letters [K.wire N] := by
    intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hbl false N hN
  have hBl : MagicBlocks.OnWord letters [K.wire b] := by
    intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hbl true b hbB
  have hMd : MagicBlocks.OnWord letters (WordNode.dualWord [K.wire N]) := MapClosure.onWord_dual hMl
  have hbase : K.baseOf (some b) none = (K.base b).tensor NVal.unit := rfl
  have hGs : G.src = [K.wire b] := rfl
  have l₂ : r₂.exprs.length = r.exprs.length + 8 := by
    show (r₁.pushExprs _).exprs.length = _; rw [Record.pushExprs_length]; rfl
  refine ⟨⟨by rw [l₂]; simp [vacDiskNode], by rw [l₂]; simp [vacDiskMap], ?_, ?_⟩, vG, vV, ?_, ?_, ?_, ?_, l₂⟩
  · rw [vG, hGs, hbase]; simp [NVal.tensor, NVal.unit, ops.base_tgt true b hbB]
  · rw [vV, vG]
    refine ⟨fun o _ => ?_, ?_⟩
    · have h₁ : (K.fixedVal (ops.baseTag b) [] [K.wire b]).tgt = G.src := rfl
      have h₂ : (K.baseOf (some b) none).tgt = G.src := by
        rw [hbase, hGs]; simp [NVal.tensor, NVal.unit, ops.base_tgt true b hbB]
      rw [NVal.comp_f h₁, NVal.comp_f h₂]
      show sumOver K.A.dim [K.wire b] _ = sumOver K.A.dim (K.baseOf (some b) none).tgt _
      rw [show (K.baseOf (some b) none).tgt = [K.wire b] by rw [← hGs, ← h₂]]
      refine sumOver_congr _ _ fun m vm => ?_
      rw [ops.base_fixed true b hbB m [] vm List.Forall₂.nil, hbase]
      have lm : m.length = 1 := valid_length vm
      obtain ⟨x, rfl⟩ : ∃ x, m = [x] := by
        match m, lm with
        | [x], _ => exact ⟨x, rfl⟩
      simp [NVal.tensor, NVal.unit, ops.base_src true b hbB, ops.base_tgt true b hbB]
    · rw [hdim]
      exact natural_comp hAB (natural_tensor (ops.hold_natural hbB) (vac_natural_cupOf PL hMl)) (natural_tensor hf.2.2.2.2 (natural_ident _))
  · exact M.comp hAB (M.tensor (ops.hold_gen hbB) (vac_gen_cupOf M hMl)) (M.tensor hg (M.ident _ hMd))
  · refine ⟨?_, fun e he => ?_⟩
    · rw [show r₂.program = r₁.program from Record.pushExprs_program _ _]
      exact (vacProg_pushWords hP fun k hk => by
        simp only [List.length_append, List.length_singleton] at hk
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · show pA < r.program.length + 0; omega
        · trivial).1
    · rw [show r₂.program = r₁.program from Record.pushExprs_program _ _]
      rw [show r₂.exprs = r₁.exprs ++ _ from Record.pushExprs_exprs _ _] at he
      have hl : r₁.program.length = r.program.length + 2 := by simp [hr₁, Record.vacPushWords]
      rcases List.mem_append.mp he with h | h
      · exact vacNodesBelow_mono (by rw [hl]; omega) e (hP.2 e h)
      · simp only [vacDiskNodes, List.mem_cons, List.not_mem_nil, or_false] at h
        rw [hl]
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨fun p hp => by simp at hp; omega, fun p hp => by simp at hp; omega⟩
        · show pA < r.program.length + 2; omega
        · trivial
        · show r.program.length < r.program.length + 2; omega
        · trivial
        · trivial
        · exact ⟨fun p hp => by simp at hp, fun p hp => by simp at hp; omega⟩
        · trivial
  · exact ⟨⟨_, by rw [show r₂.program = r₁.program from Record.pushExprs_program _ _]; rfl⟩,
      ⟨_, by rw [show r₂.exprs = r₁.exprs ++ _ from Record.pushExprs_exprs _ _]; rfl⟩⟩
  · rw [show r₂.program = r₁.program from Record.pushExprs_program _ _]; simp [hr₁, Record.vacPushWords]

/-- **The emitted vector of the disk with its form**, without a right wire: `G` applied to the box `1`. -/
theorem vacDisk_sound_none (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {r : Record} (hP : VacProg r) {fm : BVForm}
    (hf : r.FormSoundAt K Kt fm) {N : ℕ} (hR : fm.right = none) (hL : fm.left = some N)
    (hN : bank false N) {pA : ℕ} (hpA : pA < r.program.length) (hpw : r.program.word pA = [K.wire N])
    (hg : Gen (nodeValue K r fm.map)) :
    let r₂ := (r.vacPushWords [WordNode.dual pA]).pushExprs
      (vacDiskNodes ops ops.unitTag r.exprs.length fm.map pA r.program.length (r.program.length + 1) none)
    let G := NVal.comp K.A.dim (NVal.cupOf [K.wire N])
      ((nodeValue K r fm.map).tensor (identVal (WordNode.dualWord [K.wire N])))
    r₂.FormSoundAt K Kt ⟨vacDiskNode r.exprs.length none, none, none, vacDiskMap r.exprs.length none⟩ ∧
      nodeValue K r₂ (vacDiskMap r.exprs.length none) = G ∧
      nodeValue K r₂ (vacDiskNode r.exprs.length none) = NVal.comp K.A.dim (K.fixedVal ops.unitTag [] []) G ∧
      Gen G ∧ VacProg r₂ ∧ r.Extends r₂ ∧
      r₂.program.length = r.program.length + 1 ∧ r₂.exprs.length = r.exprs.length + 6 := by
  intro r₂ G
  set r₁ := r.vacPushWords [WordNode.dual pA] with hr₁
  obtain ⟨vG, vV⟩ := vacDiskNodes_value_none (K := K) ops ops.unitTag fm.map pA r hf.2.1 hpA hpw
  have km : nodeValue K r₁ fm.map = nodeValue K r fm.map := nodeValue_vacPushWords hK hP _ hf.2.1
  rw [km] at vG vV
  have hNo : OptBank bank false fm.left := by rw [hL]; intro x hx; cases hx; exact hN
  have hRo : OptBank bank true fm.right := by rw [hR]; intro x hx; cases hx
  have hJs : (nodeValue K r fm.map).src = [K.wire N] := by
    rw [hf.2.2.1, (vacBaseOf_shape ops hRo hNo).2, hR, hL]; rfl
  have hAB : (NVal.cupOf [K.wire N]).tgt =
      ((nodeValue K r fm.map).tensor (identVal (WordNode.dualWord [K.wire N]))).src := by
    simp [NVal.cupOf, identVal, NVal.tensor, hJs, WordNode.dualWord]
  have hMl : MagicBlocks.OnWord letters [K.wire N] := by
    intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hbl false N hN
  have hMd : MagicBlocks.OnWord letters (WordNode.dualWord [K.wire N]) := MapClosure.onWord_dual hMl
  have hGs : G.src = [] := rfl
  have l₂ : r₂.exprs.length = r.exprs.length + 6 := by
    show (r₁.pushExprs _).exprs.length = _; rw [Record.pushExprs_length]; rfl
  refine ⟨⟨by rw [l₂]; simp [vacDiskNode], by rw [l₂]; simp [vacDiskMap], ?_, ?_⟩, vG, vV, ?_, ?_, ?_, ?_, l₂⟩
  · rw [vG, hGs]; rfl
  · rw [vV, vG]
    refine ⟨fun o _ => ?_, ?_⟩
    · rw [NVal.comp_f (by rfl), NVal.comp_f (by rfl)]
      rw [show (K.fixedVal ops.unitTag [] []).tgt = [] from rfl,
        show (K.baseOf none none).tgt = [] from rfl]
      simp only [sumOver]
      rw [ops.unit_fixed]
      simp [RecordKit.baseOf, NVal.tensor, NVal.unit]
    · rw [hdim]
      exact natural_comp hAB (vac_natural_cupOf PL hMl) (natural_tensor hf.2.2.2.2 (natural_ident _))
  · exact M.comp hAB (vac_gen_cupOf M hMl) (M.tensor hg (M.ident _ hMd))
  · refine ⟨?_, fun e he => ?_⟩
    · rw [show r₂.program = r₁.program from Record.pushExprs_program _ _]
      exact (vacProg_pushWords hP fun k hk => by
        simp only [List.length_singleton] at hk
        rcases (by omega : k = 0) with rfl
        show pA < r.program.length + 0; omega).1
    · rw [show r₂.program = r₁.program from Record.pushExprs_program _ _]
      rw [show r₂.exprs = r₁.exprs ++ _ from Record.pushExprs_exprs _ _] at he
      have hl : r₁.program.length = r.program.length + 1 := by simp [hr₁, Record.vacPushWords]
      rcases List.mem_append.mp he with h | h
      · exact vacNodesBelow_mono (by rw [hl]; omega) e (hP.2 e h)
      · simp only [vacDiskNodes, List.mem_cons, List.not_mem_nil, or_false] at h
        rw [hl]
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl
        · show pA < r.program.length + 1; omega
        · show r.program.length < r.program.length + 1; omega
        · trivial
        · trivial
        · exact ⟨fun p hp => by simp at hp, fun p hp => by simp at hp⟩
        · trivial
  · exact ⟨⟨_, by rw [show r₂.program = r₁.program from Record.pushExprs_program _ _]; rfl⟩,
      ⟨_, by rw [show r₂.exprs = r₁.exprs ++ _ from Record.pushExprs_exprs _ _]; rfl⟩⟩
  · rw [show r₂.program = r₁.program from Record.pushExprs_program _ _]; simp [hr₁, Record.vacPushWords]

end Disk

end SymPlGH.Paper.Section14Record

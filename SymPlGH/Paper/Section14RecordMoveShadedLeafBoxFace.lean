module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafScratch
public import SymPlGH.Paper.Section14RecordContentFaceWords

/-!
# The box of a closed tree as a face (proof of Lemma 14.23, `Boxes`)

The box of a closed tree (`slBoxStep`), put as a new first face of a record whose expressions and forms keep their
invariants (`Record.GState`), with its form added, keeps them; its content spells, item by item, the dual items of the
tree (`Record.GState.boxFace`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- The record with the box of a closed tree as its first face. -/
def Record.slBoxFace (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (σ : Bool) (t : RTree) (N : ℕ)
    (s : Record) : Record :=
  let rb := slBoxStep ops scale σ t N s
  { rb.1 with faces := ([], [], rb.2.node) :: s.faces, forms := s.forms ++ [rb.2] }

theorem count_append_new {l₁ l₂ : List ℕ} {n j : ℕ} (h₁ : ∀ x ∈ l₁, x < n) (h₂ : ∀ x ∈ l₂, n ≤ x) :
    (l₁ ++ l₂).count j = l₁.count j + l₂.count j ∧ (j < n → l₂.count j = 0) ∧ (n ≤ j → l₁.count j = 0) := by
  refine ⟨List.count_append, fun hj => List.count_eq_zero.mpr fun h => ?_, fun hj => List.count_eq_zero.mpr fun h => ?_⟩
  · have := h₂ j h; omega
  · have := h₁ j h; omega

theorem below_getD_sl {r : Record} {F i : ℕ} {e : ENode} (h : r.exprs[i]? = some e) :
    r.below (F + 1) i = i :: e.refs.flatMap (r.below F) := by
  show i :: ((r.exprs.getD i (.cup 0)).refs.flatMap (r.below F)) = _
  rw [List.getD_eq_getElem?_getD, h]; rfl

theorem flatten_map_single_sl {α : Type} (L : List α) : (L.map fun x => [x]).flatten = L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

theorem ENode.argRefs_sub_sl : ∀ e : ENode, ∀ x ∈ e.argRefs, x ∈ e.refs := by
  intro e x hx; cases e <;> simp_all [ENode.argRefs, ENode.refs]

theorem ENode.mapRefs_sub_sl : ∀ e : ENode, ∀ x ∈ e.mapRefs, x ∈ e.refs := by
  intro e x hx; cases e <;> simp_all [ENode.mapRefs, ENode.refs]

/-- **The box of a closed tree as a new first face keeps the invariants of the expressions and forms**, and its
content spells, item by item, the dual items `dualItems l` of the tree. -/
theorem Record.GState.boxFace {s : Record} (hg : s.GState K Kt letters bank Gen)
    (ops : KitFormOps K Kt letters bank Gen) (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (scale : ℕ → ℕ)
    (σ : Bool) (t : RTree) (N : ℕ) (ht : t.NodesBelow s.program.length) (hN : bank σ N)
    (hsrc : (K.detached t s.program N).src = [K.wire N])
    (hnat : NaturalVal Kt (NVal.smul (K.const (scale N)) (K.detached t s.program N)))
    (hgen : Gen (NVal.smul (K.const (scale N)) (K.detached t s.program N))) {l : List Item}
    (hitems : t.items = some l) (htgt : (K.detached t s.program N).tgt = itemsWord s.program (dualItems l))
    (hl : ∀ x ∈ dualItems l, x.InProgram s.program ∧ x.word s.program ≠ []) :
    (Record.slBoxFace ops scale σ t N s).GState K Kt letters bank Gen ∧
      (Record.slBoxFace ops scale σ t N s).FaceW K 0 ((dualItems l).map fun x => x.word s.program) := by
  set n := s.exprs.length with hn
  set pw := s.program.length with hpw
  set rb := slBoxStep ops scale σ t N s with hrb
  set s' := Record.slBoxFace ops scale σ t N s with hs'
  obtain ⟨hP, hext, hv, hvt⟩ := slBoxStep_spec hg.old.detached ops hbl scale σ t N hg.old.backward hg.old.below hg.on
    hg.ne ht hN hsrc hnat hgen
  set e₀ : ENode := .fixed (ops.baseTag N) [] [pw]
  set e₁ : ENode := .detached t N
  set e₂ : ENode := .scalar (scale N) (n + 1)
  set e₃ : ENode := .apply (n + 2) n
  have hprog : s'.program = s.program ++ [.letter (K.wire N).1 (K.wire N).2] := by
    show (slBoxStep ops scale σ t N s).1.program = _
    simp [slBoxStep, Record.pushExprs_program]
  have hexprs : s'.exprs = s.exprs ++ [e₀, e₁, e₂, e₃] := by
    show (slBoxStep ops scale σ t N s).1.exprs = _
    simp only [slBoxStep, Record.pushExprs_exprs]; rfl
  have hfaces : s'.faces = ([], [], n + 3) :: s.faces := rfl
  have hforms : s'.forms = s.forms ++ [⟨n + 3, if σ then some N else none, if σ then none else some N, n + 2⟩] := rfl
  have hrbf : rb.2 = ⟨n + 3, if σ then some N else none, if σ then none else some N, n + 2⟩ := rfl
  have hE : s.Extends s' := ⟨⟨_, hprog⟩, ⟨_, hexprs⟩⟩
  have hlen : s'.exprs.length = n + 4 := by rw [hexprs]; simp [hn]
  have hval : ∀ i, nodeValue K s' i = nodeValue K rb.1 i := fun i => nodeValue_eq_of K rfl rfl i
  have hkeep : ∀ i < n, nodeValue K s' i = nodeValue K s i := keep_of_extends hg.old.detached hE hg.old.backward
    hg.old.below
  -- the items of the new nodes
  set r₁ : Record := { s with program := s.program ++ [.letter (K.wire N).1 (K.wire N).2] } with hr₁
  have hrb1 : rb.1 = r₁.pushExprs [e₀, e₁, e₂, e₃] := rfl
  have hl₁ : r₁.exprs.length = n := rfl
  have hL : ∀ i, s'.exprLegs K i = rb.1.exprLegs K i := fun i => exprLegs_eq_of K rfl rfl i
  have hwN : r₁.program.word pw = [K.wire N] := by
    show (s.program ++ [_]).word s.program.length = _
    rw [word_snoc]; rfl
  have hdet : K.detached t r₁.program N = K.detached t s.program N := hg.old.detached t s.program _ N hg.old.backward ht
  have L₀ : rb.1.exprLegs K n = some ([], [Item.node pw false]) := by
    have := exprLegs_pushExprs_mid K r₁ [] e₀ [e₁, e₂, e₃]
    simp only [List.nil_append, List.length_nil, Nat.add_zero, hl₁] at this
    rw [hrb1, this]; rfl
  have L₁ : rb.1.exprLegs K (n + 1) = some ((K.detached t s.program N).src.map Item.wire, dualItems l) := by
    have := exprLegs_pushExprs_mid K r₁ [e₀] e₁ [e₂, e₃]
    simp only [List.singleton_append, List.length_singleton, hl₁] at this
    rw [hrb1, this]
    simp only [e₁, ENode.legs, hitems, Option.map_some, hdet]
  have L₂ : rb.1.exprLegs K (n + 2) = some ((K.detached t s.program N).src.map Item.wire, dualItems l) := by
    have := exprLegs_pushExprs_mid K r₁ [e₀, e₁] e₂ [e₃]
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, hl₁] at this
    rw [hrb1, show n + 2 = n + (0 + 1 + 1) by omega, this]
    simp only [e₂, ENode.legs]
    rw [← exprLegs_pushExprs_prefix K r₁ [e₀, e₁] [e₂, e₃] (by simp [hl₁])]
    exact L₁
  have L₃ : rb.1.exprLegs K (n + 3) = some ([], dualItems l) := by
    have := exprLegs_pushExprs_mid K r₁ [e₀, e₁, e₂] e₃ []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, hl₁] at this
    rw [hrb1, show n + 3 = n + (0 + 1 + 1 + 1) by omega, this]
    simp only [e₃, ENode.legs]
    rw [← exprLegs_pushExprs_prefix K r₁ [e₀, e₁, e₂] [e₃] (i := n) (by simp [hl₁]),
      ← exprLegs_pushExprs_prefix K r₁ [e₀, e₁, e₂] [e₃] (i := n + 2) (by simp [hl₁]),
      show r₁.pushExprs ([e₀, e₁, e₂] ++ [e₃]) = rb.1 from rfl, L₀, L₂]
    simp [hsrc, itemsWord, Item.word, hwN]
  -- the values of the new nodes
  have V₀ : nodeValue K rb.1 n = K.fixedVal (ops.baseTag N) [] [K.wire N] := by
    have := nodeValue_pushExprs_mid K r₁ [] e₀ [e₁, e₂, e₃]
    simp only [List.nil_append, List.length_nil, Nat.add_zero, hl₁] at this
    rw [hrb1, this]
    simp [e₀, ENode.value, legWord, hwN, RecordKit.fixedVal]
  have V₁ : nodeValue K rb.1 (n + 1) = K.detached t s.program N := by
    have := nodeValue_pushExprs_mid K r₁ [e₀] e₁ [e₂, e₃]
    simp only [List.singleton_append, List.length_singleton, hl₁] at this
    rw [hrb1, this]
    simp only [e₁, ENode.value]; exact hdet
  have V₂ : nodeValue K rb.1 (n + 2) = NVal.smul (K.const (scale N)) (K.detached t s.program N) := by
    have := nodeValue_pushExprs_mid K r₁ [e₀, e₁] e₂ [e₃]
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, hl₁] at this
    rw [hrb1, show n + 2 = n + (0 + 1 + 1) by omega, this]
    simp only [e₂, ENode.value]
    congr 1
    exact (nodeValue_pushExprs_prefix K r₁ [e₀, e₁] [e₂, e₃] (i := n + 1) (by simp [hl₁])).symm.trans V₁
  have V₃ : nodeValue K rb.1 (n + 3) = slBoxVal K ops scale t s.program N := hv
  have hprog' : s'.program = r₁.program := hprog
  have hgrow : ∀ x ∈ dualItems l, x.InProgram s'.program ∧ x.word s'.program = x.word s.program := by
    intro x hx
    obtain ⟨h₁, -⟩ := hl x hx
    refine ⟨?_, ?_⟩
    · rw [hprog]; cases x with
      | node i b => show i < _; simp; have : i < s.program.length := h₁; omega
      | wire a => trivial
    · rw [hprog]; exact Item.word_append _ _ x h₁
  have hIW : itemsWord s'.program (dualItems l) = itemsWord s.program (dualItems l) := by
    rw [hprog]; exact itemsWord_append_prog _ _ _ fun x hx => (hl x hx).1
  -- well typed
  have hT : s'.WellTyped K := by
    refine wellTyped_extend hg.old hE fun i hi₁ hi₂ => ?_
    rw [hlen] at hi₂
    have : i = n ∨ i = n + 1 ∨ i = n + 2 ∨ i = n + 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · refine ⟨[], [Item.node pw false], by rw [hL]; exact L₀, by rw [hval, V₀]; rfl, ?_, ?_⟩
      · rw [hval, V₀, hprog']; simp [itemsWord, Item.word, hwN, RecordKit.fixedVal]
      · intro it hit; simp at hit; subst hit; show pw < s'.program.length; rw [hprog]; simp [hpw]
    · refine ⟨_, _, by rw [hL]; exact L₁, by rw [hval, V₁, itemsWord_wires], by rw [hval, V₁, hIW, htgt], ?_⟩
      intro it hit
      rcases List.mem_append.mp hit with hit | hit
      · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hit; trivial
      · exact (hgrow it hit).1
    · refine ⟨_, _, by rw [hL]; exact L₂, by rw [hval, V₂, itemsWord_wires]; rfl, by rw [hval, V₂, hIW]; exact htgt.symm, ?_⟩
      intro it hit
      rcases List.mem_append.mp hit with hit | hit
      · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hit; trivial
      · exact (hgrow it hit).1
    · refine ⟨[], _, by rw [hL]; exact L₃, by rw [hval, V₃]; rfl, ?_, fun it hit => (hgrow it (by simpa using hit)).1⟩
      rw [hval, V₃, hIW, ← htgt]; rfl
  -- the new nodes
  have hget : ∀ j (hj : j < 4), s'.exprs[n + j]'(by rw [hlen]; omega) = [e₀, e₁, e₂, e₃][j] := by
    intro j hj
    simp only [hexprs]
    rw [List.getElem_append_right (by simp [hn])]
    congr 1; simp [hn]
  have hold : ∀ i (hi : i < n), s'.exprs[i]'(by rw [hlen]; omega) = s.exprs[i] := fun i hi => hE.getElem i hi
  have oldRefs : ∀ x ∈ s.exprs.flatMap ENode.refs, x < n := by
    intro x hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact lt_trans (hg.exprBackward i hi x hx) hi
  have argSub := ENode.argRefs_sub_sl
  have mapSub := ENode.mapRefs_sub_sl
  have oldArg : ∀ x ∈ s.exprs.flatMap ENode.argRefs, x < n := fun x hx => by
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    exact oldRefs x (List.mem_flatMap.mpr ⟨e, he, argSub e x hx⟩)
  have oldMap : ∀ x ∈ s.exprs.flatMap ENode.mapRefs, x < n := fun x hx => by
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    exact oldRefs x (List.mem_flatMap.mpr ⟨e, he, mapSub e x hx⟩)
  have newRefs : [e₀, e₁, e₂, e₃].flatMap ENode.refs = [n + 1, n, n + 2] := rfl
  have newArg : [e₀, e₁, e₂, e₃].flatMap ENode.argRefs = [n + 1, n] := rfl
  have newMap : [e₀, e₁, e₂, e₃].flatMap ENode.mapRefs = [n + 2] := rfl
  have hRefs : s'.exprs.flatMap ENode.refs = s.exprs.flatMap ENode.refs ++ [n + 1, n, n + 2] := by
    rw [hexprs, List.flatMap_append, newRefs]
  have hArg : s'.exprs.flatMap ENode.argRefs = s.exprs.flatMap ENode.argRefs ++ [n + 1, n] := by
    rw [hexprs, List.flatMap_append, newArg]
  have hMap : s'.exprs.flatMap ENode.mapRefs = s.exprs.flatMap ENode.mapRefs ++ [n + 2] := by
    rw [hexprs, List.flatMap_append, newMap]
  have hBk : s'.ExprsBackward := by
    intro i hi c hc
    rw [hlen] at hi
    by_cases hi' : i < n
    · rw [hold i hi'] at hc; exact hg.exprBackward i hi' c hc
    · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
      have hj : j < 4 := by omega
      rw [hget j hj] at hc
      interval_cases j <;> simp [e₀, e₁, e₂, e₃, ENode.refs] at hc <;> omega
  have hFc : ∀ f ∈ s.faces, f.2.2 < n := hg.below.faces
  have hFm : ∀ h ∈ s.forms, h.node < n ∧ h.map < n := hg.below.forms
  have hlv : s'.exprs.length + 1 = n + 5 := by rw [hlen]
  have hbo : ∀ u < n, s'.below (n + 5) u = s.below (s.exprs.length + 1) u := fun u hu => by
    rw [below_append_eq hexprs hg.exprBackward (n + 5) u hu]
    exact below_fuel_eq hg.exprBackward u (n + 5) _ (by omega) (by omega)
  have hblt : ∀ u < n, ∀ x ∈ s.below (s.exprs.length + 1) u, x < n := fun u hu =>
    below_lt hg.exprBackward _ u hu
  have hb₁ : s'.below (n + 2) (n + 1) = [n + 1] := by
    have hx1 : s'.exprs[n + 1]? = some e₁ := by
      rw [List.getElem?_eq_getElem (by rw [hlen]; omega), hget 1 (by omega)]; rfl
    rw [below_getD_sl hx1]
    rfl
  have hb₀ : ∀ F, s'.below (F + 1) n = [n] := fun F => by
    have hx0 : s'.exprs[n]? = some e₀ := by
      rw [List.getElem?_eq_getElem (by rw [hlen]; omega)]
      have := hget 0 (by omega)
      simp only [Nat.add_zero] at this
      rw [this]; rfl
    rw [below_getD_sl hx0]
    rfl
  have hbm : s'.below (n + 4) (n + 2) = [n + 2, n + 1] := by
    have hx2 : s'.exprs[n + 2]? = some e₂ := by
      rw [List.getElem?_eq_getElem (by rw [hlen]; omega), hget 2 (by omega)]; rfl
    rw [below_getD_sl hx2]
    show (n + 2) :: [n + 1].flatMap (s'.below (n + 3)) = _
    rw [List.flatMap_singleton, below_fuel_eq hBk (n + 1) (n + 3) (n + 2) (by omega) (by omega), hb₁]
  have hbm' : s'.below (n + 5) (n + 2) = [n + 2, n + 1] := by
    rw [below_fuel_eq hBk (n + 2) (n + 5) (n + 4) (by omega) (by omega), hbm]
  have hbn : s'.below (n + 5) (n + 3) = [n + 3, n, n + 2, n + 1] := by
    have hx3 : s'.exprs[n + 3]? = some e₃ := by
      rw [List.getElem?_eq_getElem (by rw [hlen]; omega), hget 3 (by omega)]; rfl
    rw [below_getD_sl hx3]
    show (n + 3) :: [n, n + 2].flatMap (s'.below (n + 4)) = _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hb₀, hbm]
    rfl
  have hfn : ∀ h ∈ s.forms, h.node ≠ n + 3 := fun h hh => by have := (hFm h hh).1; omega
  have hcs : ∀ f ∈ s'.faces, f.2.2 = n + 3 ∨ (f ∈ s.faces) := by
    intro f hf; rw [hfaces] at hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact .inl rfl
    · exact .inr hf
  have hfs : ∀ h ∈ s'.forms, h = rb.2 ∨ h ∈ s.forms := by
    intro h hh; rw [hforms] at hh
    rcases List.mem_append.mp hh with hh | hh
    · exact .inr hh
    · simp at hh; exact .inl (by rw [hrbf]; exact hh)
  have hsoundNew : s'.FormSoundAt K Kt rb.2 := by
    obtain ⟨a, b, c⟩ := hP.sound
    exact ⟨a, b, by rw [hval, hval]; exact c⟩
  have hgetq : s'.exprs[n + 3]? = some e₃ := by
    rw [List.getElem?_eq_getElem (by rw [hlen]; omega), hget 3 (by omega)]; rfl
  have hO' : OldExprs K s' := ⟨by rw [hprog']; exact hP.backward, by rw [hprog']; exact hP.below, hT, hg.old.detached⟩
  have hne' : ∀ p < s'.program.length, s'.program.word p ≠ [] := by rw [hprog']; exact hP.ne
  have hon' : ∀ p < s'.program.length, MagicBlocks.OnWord letters (s'.program.word p) := by rw [hprog']; exact hP.on
  refine ⟨Record.GState.mk hO' ?_ hBk hne' hon' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
  · refine exprTyped_extend_of hg.old hE hg.exprTyped hg.exprBackward fun i hi hge => ?_
    rw [hlen] at hi
    obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
    have hj : j < 4 := by omega
    rw [hget j hj]
    interval_cases j
    · trivial
    · trivial
    · trivial
    · show (nodeValue K s' n).tgt = (nodeValue K s' (n + 2)).src
      rw [hval, hval, V₀, V₂]; exact hsrc.symm
  · intro j
    rw [hArg, hMap]
    refine ⟨?_, ?_⟩
    · rw [List.count_append]
      by_cases hj : j < n
      · have : [n + 1, n].count j = 0 := List.count_eq_zero.mpr (by simp; omega)
        rw [this]; exact (hg.linear j).1
      · have : (s.exprs.flatMap ENode.argRefs).count j = 0 :=
          List.count_eq_zero.mpr fun h => by have := oldArg j h; omega
        rw [this]; simp [List.count_cons]; split <;> split <;> omega
    · rw [List.count_append]
      by_cases hj : j < n
      · have : [n + 2].count j = 0 := List.count_eq_zero.mpr (by simp; omega)
        rw [this]; exact (hg.linear j).2
      · have : (s.exprs.flatMap ENode.mapRefs).count j = 0 :=
          List.count_eq_zero.mpr fun h => by have := oldMap j h; omega
        rw [this]; simp [List.count_cons]; split <;> omega
  · refine ⟨?_, fun f hf => ?_⟩
    · rw [hfaces, List.map_cons, List.nodup_cons]
      refine ⟨fun h => ?_, hg.contentsFree.1⟩
      obtain ⟨f, hf, he⟩ := List.mem_map.mp h
      have := hFc f hf; ((try simp only at *) <;> omega)
    · rw [hRefs]
      rcases hcs f hf with he | hf'
      · rw [he]; intro h
        rcases List.mem_append.mp h with h | h
        · have := oldRefs _ h; omega
        · simp at h <;> omega
      · intro h
        rcases List.mem_append.mp h with h | h
        · exact hg.contentsFree.2 f hf' h
        · have := hFc f hf'; simp at h <;> omega
  · intro fm hfm
    rcases hfs fm hfm with rfl | hfm'
    · refine ⟨?_, fun _ => ⟨n, ?_⟩, fun f hf => ?_⟩
      · rw [hArg, hrbf]; intro h
        rcases List.mem_append.mp h with h | h
        · have := oldArg _ h; ((try simp only at *) <;> omega)
        · simp at h
      · rw [hrbf]; exact hgetq
      · rw [hrbf]; rcases hcs f hf with he | hf'
        · rw [he]; ((try simp only at *) <;> omega)
        · have := hFc f hf'; ((try simp only at *) <;> omega)
    · obtain ⟨a, b, c⟩ := hg.mapsFree fm hfm'
      have hm := (hFm fm hfm').2
      have hnd := (hFm fm hfm').1
      refine ⟨?_, fun h => ?_, fun f hf => ?_⟩
      · rw [hArg]; intro h
        rcases List.mem_append.mp h with h | h
        · exact a h
        · simp at h <;> omega
      · rw [hMap] at h
        rcases List.mem_append.mp h with h | h
        · obtain ⟨bb, hb⟩ := b h
          refine ⟨bb, ?_⟩
          rw [List.getElem?_eq_getElem (by rw [hlen]; omega), hold _ hnd, ← List.getElem?_eq_getElem]
          exact hb
        · simp at h <;> omega
      · rcases hcs f hf with he | hf'
        · rw [he]; omega
        · exact c f hf'
  · rw [hforms]
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine ⟨List.nodup_append.mpr ⟨hg.formsNodup.1, by simp, ?_⟩, List.nodup_append.mpr ⟨hg.formsNodup.2, by simp, ?_⟩⟩
    · intro a ha b hb; simp at hb; subst hb
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp ha; have := (hFm h hh).1; omega
    · intro a ha b hb; simp at hb; subst hb
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp ha; have := (hFm h hh).2; omega
  · refine ⟨fun h hh => ?_, fun f hf => ?_⟩
    · rw [hlen]; rcases hfs h hh with rfl | hh'
      · rw [hrbf]; exact ⟨by ((try simp only at *) <;> omega), by ((try simp only at *) <;> omega)⟩
      · have := hFm h hh'; omega
    · rw [hlen]; rcases hcs f hf with he | hf'
      · rw [he]; omega
      · have := hFc f hf'; omega
  · intro fm hfm
    rcases hfs fm hfm with rfl | hfm'
    · exact ⟨(K.detached t s.program N).src.map Item.wire, dualItems l, by rw [hrbf, hL]; exact L₃,
        by rw [hrbf, hL]; exact L₂⟩
    · obtain ⟨a, b, h1, h2⟩ := hg.formItems fm hfm'
      exact ⟨a, b, by rw [exprLegs_extend hg.old.detached hE hg.old.backward hg.old.below
        (itemsOn_of_wellTyped hg.old.typed) _ (hFm fm hfm').1, h1], by rw [exprLegs_extend hg.old.detached hE
        hg.old.backward hg.old.below (itemsOn_of_wellTyped hg.old.typed) _ (hFm fm hfm').2, h2]⟩
  · intro fm hfm
    rcases hfs fm hfm with rfl | hfm'
    · exact hsoundNew
    · exact formSoundAt_extend hg.old hE (hg.sound fm hfm')
  · intro fm hfm
    rcases hfs fm hfm with rfl | hfm'
    · exact ⟨hP.right, hP.left⟩
    · exact hg.banks fm hfm'
  · intro fm hfm
    rcases hfs fm hfm with rfl | hfm'
    · rw [hval]; exact hP.gen
    · rw [hkeep _ (hFm fm hfm').2]; exact hg.gen fm hfm'
  · intro f hf
    rcases hcs f hf with he | hf'
    · exact ⟨rb.2, by rw [hforms, hrbf]; simp, by rw [he, hrbf]⟩
    · obtain ⟨h, hh, hn'⟩ := hg.hasForm f hf'
      exact ⟨h, by rw [hforms]; exact List.mem_append_left _ hh, hn'⟩
  · obtain ⟨b1, b2, b3⟩ := hg.belowSep
    have hof : ∀ L : List ℕ, (∀ u ∈ L, u < n) → L.flatMap (s'.below (s'.exprs.length + 1)) =
        L.flatMap (s.below (s.exprs.length + 1)) := fun L hL =>
      List.flatMap_congr fun u hu => by rw [hlv]; exact hbo u (hL u hu)
    have hofl : ∀ L : List ℕ, (∀ u ∈ L, u < n) → ∀ x ∈ L.flatMap (s.below (s.exprs.length + 1)), x < n := by
      intro L hL x hx
      obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hx
      exact hblt u (hL u hu) x hx
    have hcl : ∀ u ∈ s.faces.map (fun f => f.2.2), u < n := fun u hu => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu; exact hFc f hf
    have hml : ∀ u ∈ s.forms.map BVForm.map, u < n := fun u hu => by
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hu; exact (hFm h hh).2
    refine ⟨?_, ?_, fun f hf fm hfm hne x hx hx' => ?_⟩
    · rw [hfaces, List.map_cons, List.flatMap_cons, hof _ hcl, hlv, hbn]
      refine List.nodup_append.mpr ⟨by simp, b1, fun a ha b hb => ?_⟩
      have := hofl _ hcl b hb
      simp at ha; omega
    · rw [hforms, List.map_append, List.flatMap_append, hof _ hml]
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hlv, hbm']
      refine List.nodup_append.mpr ⟨b2, by simp, fun a ha b hb => ?_⟩
      have := hofl _ hml a ha
      simp at hb; omega
    · rw [hlv] at hx hx'
      rcases hcs f hf with he | hf'
      · rw [he, hbn] at hx
        rcases hfs fm hfm with rfl | hfm'
        · rw [hrbf] at hne; exact hne he.symm
        · rw [hbo _ (hFm fm hfm').2] at hx'
          have := hblt _ (hFm fm hfm').2 x hx'
          simp at hx; omega
      · rw [hbo _ (hFc f hf')] at hx
        have hxl := hblt _ (hFc f hf') x hx
        rcases hfs fm hfm with rfl | hfm'
        · rw [show (rb.2).map = n + 2 from by rw [hrbf], hbm'] at hx'
          simp at hx'; omega
        · rw [hbo _ (hFm fm hfm').2] at hx'
          exact b3 f hf' fm hfm' hne x hx hx'
  · exact fixedArity_extend hE hg.old.below hg.fixedArity hexprs fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · show (legWord s'.program []).length + (legWord s'.program [pw]).length ≤ K.arity
        simp [legWord, hprog', hwN]; exact ops.arity_pos
      all_goals trivial
  · refine ⟨rb.2, ?_, (K.detached t s.program N).src.map Item.wire, (dualItems l).map fun x => [x], ?_, ?_, ?_, ?_⟩
    · show s'.formOfNode (s'.contentOf 0) = some rb.2
      unfold Record.formOfNode Record.contentOf
      rw [hfaces, hforms]
      simp only [List.getD_cons_zero, List.find?_append]
      rw [List.find?_eq_none.mpr fun h hh => by simpa using hfn h hh]
      simp only [List.find?_cons, List.find?_nil, Option.none_or]
      rw [hrbf]; simp
    · rw [hrbf, hL, L₃, flatten_map_single_sl]
    · rw [hrbf, hL, L₂, flatten_map_single_sl]
    · rw [List.map_map]
      refine List.map_congr_left fun x hx => ?_
      simp only [Function.comp_apply, itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact ((hgrow x hx).2).symm
    · intro g hg' x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hg'
      simp only [List.mem_singleton] at hx
      rw [hx]
      exact ⟨(hgrow y hy).1, by rw [(hgrow y hy).2]; exact (hl y hy).2⟩

/-- **The juxtaposition with the box is the juxtaposition of the first two faces of the scratch record**, the box
face dropped: on the scratch record whose first face is the box and whose second face, the first of `F`, holds the
content. -/
theorem slJuxtStep_scratch (ops : KitFormOps K Kt letters bank Gen) {F : List (List ℕ × List (List RItem) × ℕ)}
    (hF : 0 < F.length) {forms₀ : List BVForm} {R : Record} {f₁ f₂ : BVForm}
    (hn₁ : ∀ g ∈ forms₀, g.node ≠ f₁.node) (hn₂ : ∀ g ∈ forms₀, g.node ≠ f₂.node) (h12 : f₁.node ≠ f₂.node) :
    Record.slScratch F 0 forms₀ (slJuxtStep ops f₂ (R, f₁)) =
      ((Record.slScratch (([], [], 0) :: F.modify 0 (fun f => (f.1, f.2.1, f₁.node))) 0 (forms₀ ++ [f₁])
        (R, f₂)).mgJuxt ops 1 0).dropFace 0 := by
  set X := Record.slScratch (([], [], 0) :: F.modify 0 (fun f => (f.1, f.2.1, f₁.node))) 0 (forms₀ ++ [f₁]) (R, f₂)
    with hX
  have hc1 : X.contentOf 1 = f₁.node := by
    unfold Record.contentOf
    simp only [hX, Record.slScratch, List.modify_zero_cons, List.getD_cons_succ]
    rw [List.getD_eq_getElem _ _ (by simpa using hF), List.getElem_modify]
    simp
  have hc0 : X.contentOf 0 = f₂.node := by
    unfold Record.contentOf; simp [hX, Record.slScratch]
  have hfo1 : X.formOfNode (X.contentOf 1) = some f₁ := by
    rw [hc1]; unfold Record.formOfNode
    simp only [hX, Record.slScratch, List.append_assoc, List.find?_append]
    rw [List.find?_eq_none.mpr fun g hg => by simpa using hn₁ g hg]
    simp
  have hfo0 : X.formOfNode (X.contentOf 0) = some f₂ := by
    rw [hc0]; unfold Record.formOfNode
    simp only [hX, Record.slScratch, List.append_assoc, List.find?_append]
    rw [List.find?_eq_none.mpr fun g hg => by simpa using hn₂ g hg]
    simp [h12]
  unfold Record.mgJuxt
  rw [hfo1, hfo0]
  unfold Record.slScratch slJuxtStep Record.dropFace
  simp only [hX, Record.slScratch, pushExprs_eq_with, List.modify_zero_cons, List.modify_succ_cons,
    List.eraseIdx_cons_zero, modify_modify_content_sl]
  congr 1
  · rw [List.filter_append, List.filter_append]
    rw [List.filter_eq_self.mpr fun g hg => by simpa using hn₂ g hg]
    simp only [List.filter_cons, List.filter_nil, ne_eq, h12, not_false_eq_true, decide_true, ↓reduceIte,
      not_true_eq_false, decide_false, Bool.false_eq_true, List.append_nil, List.map_append, List.map_cons,
      List.map_nil]
    congr 1
    conv_lhs => rw [← List.map_id forms₀]
    exact List.map_congr_left fun g hg => by simp [hn₁ g hg]

/-- The record with the box as its first face is the scratch record of the box over the faces with a new first face. -/
theorem slBoxFace_eq_scratch (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (σ : Bool) (t : RTree) (N : ℕ)
    (s : Record) (x : List ℕ × List (List RItem) × ℕ) (hx : x.1 = [] ∧ x.2.1 = []) :
    Record.slBoxFace ops scale σ t N s = Record.slScratch (x :: s.faces) 0 s.forms (slBoxStep ops scale σ t N s) := by
  obtain ⟨a, b, c⟩ := x
  simp only at hx
  obtain ⟨rfl, rfl⟩ := hx
  unfold Record.slBoxFace Record.slScratch
  simp only [List.modify_zero_cons]

end SymPlGH.Paper.Section14Record

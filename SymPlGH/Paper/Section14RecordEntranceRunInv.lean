module

public import SymPlGH.Paper.Section14RecordEntranceRunInvNodes
public import SymPlGH.Paper.Section14RecordEntranceRunInvWords
public import SymPlGH.Paper.Section14RecordEntranceFormsSoundPairs
public import SymPlGH.Paper.Section14RecordEntranceFormsSoundRefsFaces
public import SymPlGH.Paper.Section14RecordExprsRefs

/-!
# The invariants of the run at the record of `D₀` with forms (Lemma 14.21, proof of Lemma 14.23)

The record `entranceWithForms` of `D₀`, with a leaf of the program for each bank wire of its contents, keeps the
invariants of the run (`RunInv`, `entranceWithForms_runInv`): the invariants that do not read the expressions
(`entranceWithForms_static`); the forms and the items of the nodes (`entranceWithForms_forms`,
`entranceWithForms_typed`); the references of the nodes (`entranceWithForms_live`, `entranceWithForms_exprsOK`); and
the words of the contents of the faces (`face_word`, `dartItems_words`). The kit allows fixed tensors and maps of six
legs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

/-! ## Records whose nodes are written by the steps -/

theorem exprLegs_eq_legs (K : RecordKit) (r : Record) (i : ℕ) (hi : i < r.exprs.length) :
    ∃ env, r.exprLegs K i = r.exprs[i].legs K r.program env := by
  refine ⟨fun j => (scanFrom (fun e env => e.legs K r.program env) none [] (r.exprs.take i)).getD j none, ?_⟩
  unfold Record.exprLegs; rw [legsFrom_eq_scan]; exact scanFrom_nil_getD _ _ _ i hi

theorem length_legWord_ones (ws : WordProgram) (h : ProgramOfLeaves ws) :
    ∀ l : List ℕ, (∀ p ∈ l, p < ws.length) → (legWord ws l).length = l.length
  | [], _ => rfl
  | p :: l, hl => by
    have h1 := length_word_of_leaves ws h p (hl p (by simp))
    have h2 := length_legWord_ones ws h l fun q hq => hl q (by simp [hq])
    simp only [legWord, List.flatMap_cons, List.length_append, List.length_cons] at h2 ⊢
    rw [h1, h2]; omega

theorem mem_kitItems (ws : WordProgram) (p : ℕ) (first : Bool) (w : Word) :
    Item.node p false ∈ kitItems ws p first w := by
  unfold kitItems; cases first <;> simp

theorem length_itemsWord_of_mem (ws : WordProgram) {l : List Item} {it : Item} (h : it ∈ l) :
    (it.word ws).length ≤ (itemsWord ws l).length := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [itemsWord, List.flatMap_cons, List.length_append] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem forall₂_exists_right {α β : Type} {Rel : α → β → Prop} : ∀ {l₁ : List α} {l₂ : List β},
    List.Forall₂ Rel l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, Rel a b
  | [], [], .nil, a, h => by simp at h
  | _ :: _, _ :: _, .cons h₁ h₂, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, h₁⟩
    · obtain ⟨b, hb, e⟩ := forall₂_exists_right h₂ a h
      exact ⟨b, List.mem_cons_of_mem _ hb, e⟩

theorem flatMap_flatten_map {α β γ : Type} (g : α → List β) (h : β → List γ) :
    ∀ l : List α, (l.map g).flatten.flatMap h = l.flatMap fun a => (g a).flatMap h
  | [] => rfl
  | a :: l => by simp [List.flatMap_append, flatMap_flatten_map g h l]

section Expr

variable (K : RecordKit) (r : Record) (N : ℕ) (hok : ExprsOK N r.exprs) (hw : r.WellTyped K)
  (hN : N ≤ r.program.length)
include hok hw hN

theorem exprsBelow_of_ok : ∀ e ∈ r.exprs, e.NodesBelow r.program.length := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  obtain ⟨s, t, hl, -, -, hin⟩ := hw i hi
  obtain ⟨env, he'⟩ := exprLegs_eq_legs K r i hi
  have hE := (hok i hi).2
  rw [he'] at hl
  generalize r.exprs[i] = e at hl hE ⊢
  cases e with
  | fixed c s' g =>
    simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact ⟨fun p hp => hin (.node p false) (by simp [hp]), fun p hp => hin (.node p false) (by simp [hp])⟩
  | fixedMap c s' g =>
    simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact ⟨fun p hp => hin (.node p false) (by simp [hp]), fun p hp => hin (.node p false) (by simp [hp])⟩
  | cup p =>
    simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact hin (.node p false) (by simp)
  | ident p =>
    simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact hin (.node p false) (by simp)
  | transport p w inv =>
    simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact hin (.node p false) (List.mem_append_right _ (mem_kitItems _ _ _ _))
  | close a j p => exact lt_of_lt_of_le hE hN
  | placeCup p a j => exact hE.elim
  | detached t w => exact hE.elim
  | _ => trivial

variable (hP : ProgramOfLeaves r.program)
include hP

theorem fixedArity_of_ok (hA : 6 ≤ K.arity) : ∀ e ∈ r.exprs, match e with
    | .fixed _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ K.arity
    | .fixedMap _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ K.arity
    | _ => True := by
  intro e he
  have hb := exprsBelow_of_ok K r N hok hw hN e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hE := (hok i hi).2
  generalize r.exprs[i] = e at hb hE ⊢
  cases e with
  | fixed c s g =>
    show (legWord r.program s).length + (legWord r.program g).length ≤ K.arity
    rw [length_legWord_ones _ hP s hb.1, length_legWord_ones _ hP g hb.2]
    exact le_trans hE hA
  | fixedMap c s g =>
    show (legWord r.program s).length + (legWord r.program g).length ≤ K.arity
    rw [length_legWord_ones _ hP s hb.1, length_legWord_ones _ hP g hb.2]
    exact le_trans hE hA
  | _ => trivial

theorem exprTyped_of_ok : r.ExprTyped K := by
  refine exprTyped_of_wellTyped K r hw (fun i hi c hc => (hok i hi).1 c hc) ?_
  intro i hi tR tL j k he
  have hE := hok i hi
  rw [he] at hE
  obtain ⟨href, hk, p, hp, hq⟩ := hE
  have htR : tR < r.exprs.length := by have := href tR (by simp [ENode.refs]); omega
  obtain ⟨s, t, hl, -, ht, -⟩ := hw tR htR
  obtain ⟨env, he'⟩ := exprLegs_eq_legs K r tR htR
  rw [he'] at hl
  have hp1 : (r.program.word p).length = 1 := length_word_of_leaves _ hP p (lt_of_lt_of_le hp hN)
  subst hk
  rw [← ht]
  rcases hq with hq | ⟨w, inv, hq⟩
  · rw [List.getElem?_eq_getElem htR, Option.some.injEq] at hq
    rw [hq] at hl
    simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨-, rfl⟩ := hl
    simp [itemsWord, Item.word, hp1]
  · rw [List.getElem?_eq_getElem htR, Option.some.injEq] at hq
    rw [hq] at hl
    simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨-, rfl⟩ := hl
    have := length_itemsWord_of_mem r.program (mem_kitItems r.program p inv
      (K.transport (r.program.word p) w inv).tgt)
    simp only [Item.word, hp1] at this
    exact this

end Expr

/-! ## The record of `D₀` with forms -/

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable {C : EntranceCodes} {x : Input D} {wt : PublicExteriorSite (seedGraph x) → ℕ}
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  {ops : KitFormOps K Kt letters bank Gen} {B : EntranceBoxData} {banks : List ℕ}

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

set_option quotPrecheck false in
local notation "𝒲" => (entranceAt C x wt).program

set_option quotPrecheck false in
local notation "𝐑" => entranceWithForms C x wt ops B banks

/-- **The contents of the faces of the record of `D₀` with forms**: each face is listed along the walk of a face
start, and its content has the value of the content of that face. -/
theorem entranceWithForms_faceTrees : ∀ f ∈ 𝐑.faces, ∃ d ∈ faceStarts x, f.1 = (faceWalk x d).map Fin.val ∧
    f.2.1 = (faceWalk x d).map (dartItems x) ∧
    (nodeValue K 𝐑 f.2.2).tgt = ((faceTree C x wt d).efVal K 𝒲).tgt := by
  intro f hf
  obtain ⟨d₀, ds, hS⟩ := faceStarts_cons x
  obtain ⟨-, root, rest₀, hF, -, hv, hR⟩ :=
    facesStep_first_val C x wt K ops B banks d₀ ds (entranceBase C x wt K banks)
  have hW : 𝐑.faces = ((faceWalk x d₀).map Fin.val, (faceWalk x d₀).map (dartItems x), root) :: rest₀ := by
    unfold entranceWithForms; rw [hS]; exact hF
  have hval : ∀ i, nodeValue K 𝐑 i =
      nodeValue K (facesStep C x wt ops B banks true (d₀ :: ds) (entranceBase C x wt K banks)).1 i := by
    intro i; unfold entranceWithForms; rw [hS]; rfl
  rw [hW] at hf
  rcases List.mem_cons.mp hf with rfl | hf
  · have h₀ := start_props (show d₀ ∈ faceStarts x by rw [hS]; simp)
    refine ⟨d₀, by rw [hS]; simp, rfl, rfl, ?_⟩
    rw [hval, hv, tgt_withScalars, efVal_base C x wt K banks _ (below_faceTree C x wt d₀ h₀.1)]
  · obtain ⟨d, hd, h⟩ : ∃ d ∈ ds, f.1 = (faceWalk x d).map Fin.val ∧ f.2.1 = (faceWalk x d).map (dartItems x) ∧
        nodeValue K (facesStep C x wt ops B banks true (d₀ :: ds) (entranceBase C x wt K banks)).1 f.2.2 =
          (faceTree C x wt d).efVal K (entranceBase C x wt K banks).program := by
      obtain ⟨d, hd, e⟩ := forall₂_exists_right hR f hf
      exact ⟨d, hd, e.1, e.2.1, e.2.2.2⟩
    have hd' : d ∈ faceStarts x := by rw [hS]; exact List.mem_cons_of_mem _ hd
    refine ⟨d, hd', h.1, h.2.1, ?_⟩
    rw [hval, h.2.2, efVal_base C x wt K banks _ (below_faceTree C x wt d (start_props hd').1)]

theorem entranceWithForms_word_lt {p : ℕ} (hp : p < (entranceAt C x wt).program.length) :
    𝐑.program.word p = (entranceAt C x wt).program.word p := by
  rw [entranceWithForms_program C x wt K ops B banks]
  exact WordProgram.word_append _ _ hp

/-- **The output of the content of every face is the word of its reading.** -/
theorem entranceWithForms_contentWord (hC : EntranceClassWires C) :
    ∀ f ∈ 𝐑.faces, (nodeValue K 𝐑 f.2.2).tgt = (Record.faceReading f).flatMap 𝐑.itemWord := by
  intro f hf
  obtain ⟨d, hd, -, h2, h3⟩ := entranceWithForms_faceTrees (K := K) f hf
  obtain ⟨hc, -⟩ := start_props hd
  rw [h3, face_word C x wt hC d hd]
  unfold Record.faceReading
  rw [h2, ← List.map_reverse, flatMap_flatten_map]
  refine List.flatMap_congr fun e he => ?_
  exact (dartItems_words C x wt hC 𝐑 (entranceWithForms_rtrees C x wt K ops B banks)
    (fun p hp => entranceWithForms_word_lt hp) e
    (icol_faceWalk x d hc e (List.mem_reverse.mp he))).symm

theorem entranceWithForms_reading_lt : ∀ f ∈ 𝐑.faces, ∀ it ∈ Record.faceReading f,
    it.node < (entranceAt C x wt).program.length := by
  intro f hf it hit
  obtain ⟨d, hd, -, h2, -⟩ := entranceWithForms_faceTrees (K := K) f hf
  unfold Record.faceReading at hit
  rw [h2, ← List.map_reverse] at hit
  obtain ⟨l, hl, hit⟩ := List.mem_flatten.mp hit
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
  rw [entrance_program_length x C wt]
  exact walk_item_node_lt x e (List.mem_flatMap.mpr ⟨d, hd, List.mem_reverse.mp he⟩) it hit

theorem length_itemWord (r : Record) (it : RItem) : (r.itemWord it).length = (r.program.word it.node).length := by
  unfold Record.itemWord
  rcases it.side with _ | _ | _ <;> cases ((r.rtrees.map (RTree.invOf it.key)).reduceOption.headD false) <;>
    simp [crossWord, WordNode.dualWord]

theorem flatten_map_singleton {α : Type} : ∀ T : List α, (T.map fun i => [i]).flatten = T
  | [] => rfl
  | a :: T => by simp [flatten_map_singleton T]

theorem length_flatMap_itemWord (r : Record) : ∀ rd : List RItem,
    (∀ it ∈ rd, (r.program.word it.node).length = 1) → (rd.flatMap r.itemWord).length = rd.length
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [length_itemWord, h a (by simp), length_flatMap_itemWord r l fun it hit => h it (by simp [hit])]
    omega

theorem forall₂_singletons (ws : WordProgram) : ∀ (rd : List RItem) (T : List Item), T.length = rd.length →
    (∀ i ∈ T, (i.word ws).length = 1) → (∀ it ∈ rd, (ws.word it.node).length = 1) →
    List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord ws l).length = (ws.word it.node).length) rd
      (T.map fun i => [i])
  | [], [], _, _, _ => .nil
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | a :: rd, i :: T, h, h1, h2 => by
    refine .cons ?_ (forall₂_singletons ws rd T (by simpa using h) (fun j hj => h1 j (by simp [hj]))
      (fun it hit => h2 it (by simp [hit])))
    simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [h1 i (by simp), h2 a (by simp)]

theorem entranceWithForms_faces_nodes :
    𝐑.faces.map (fun f => f.2.2) = 𝐑.forms.map BVForm.node :=
  (facesStep_forms C x wt K ops B banks true (faceStarts x) (entranceBase C x wt K banks)).symm

variable (hk : EntranceFormsKit C x wt ops B) (hcov : ∀ b ∈ entranceBanks C x wt ops B, b ∈ banks)
include hk hcov

/-- **The record of `D₀` with forms keeps the invariants of the run** (Lemma 14.21, proof of Lemma 14.23), when the
kit allows fixed tensors and maps of six legs and every bank wire of the contents of its faces has a leaf. -/
theorem entranceWithForms_runInv (hA : 6 ≤ K.arity) : RunInv K 𝐑 := by
  obtain ⟨hg, hv, hs, -⟩ := entranceWithForms_shape C x wt K ops B banks
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := entranceWithForms_static C x wt K ops B banks
  have hP := entranceWithForms_programOfLeaves C x wt K ops B banks
  have hlen := entranceWithForms_program_length C x wt K ops B banks
  have hw := entranceWithForms_typed hk hcov
  have hok := entranceWithForms_exprsOK C x wt ops B banks (K := K)
  obtain ⟨hF, hI, hB, hG⟩ := entranceWithForms_forms hk hcov
  have hlive := entranceWithForms_live C x wt ops B banks (K := K)
  have hmf := entranceWithForms_mapsFree C x wt ops B banks (K := K)
  have hnd := entranceWithForms_formsNodup C x wt ops B banks (K := K)
  have hback : 𝐑.ExprsBackward := fun i hi c hc => (hok i hi).1 c hc
  have hL : 𝐑.RefsLinear := fun j => List.nodup_iff_count_le_one.mp hlive.1.1 j
  have hcf : 𝐑.ContentsFree := by
    refine ⟨by rw [entranceWithForms_faces_nodes]; exact hnd.1, fun f hf => ?_⟩
    have hm : f.2.2 ∈ 𝐑.forms.map BVForm.node := by
      rw [← entranceWithForms_faces_nodes]; exact List.mem_map_of_mem hf
    exact (hlive.1.2.2 _ (List.mem_append_right _ hm)).2
  have hword := entranceWithForms_contentWord (x := x) (wt := wt) (K := K) (ops := ops) (B := B) (banks := banks)
    hk.classWires
  have hone : ∀ p < 𝐑.program.length, (𝐑.program.word p).length = 1 := fun p hp =>
    length_word_of_leaves _ hP p hp
  refine
    { backward := s1
      normal := ?_
      treesBelow := s2
      fit := s3
      keyed := s4
      typed := hw
      exprsBelow := exprsBelow_of_ok K 𝐑 _ hok hw hlen
      exprLinear := hlive.1.linear
      exprBackward := hback
      contentsFree := hcf
      contentItems := ?_
      stretchesKeyed := s5
      facesNodup := s6
      keysNodup := s7
      wordsNonempty := s8
      formItems := hI
      mapsFree := fun fm hfm => ⟨(mapsFree_of_refs (node := fm.node) (hmf fm hfm).1).1,
        (mapsFree_of_refs (hmf fm hfm).1).2, (hmf fm hfm).2⟩
      formsNodup := hnd
      formsInBanks := hB
      formsGen := hG
      exprTyped := exprTyped_of_ok K 𝐑 _ hok hw hlen hP
      entriesStart := s9
      itemsOfTrees := s10
      fixedArity := fixedArity_of_ok K 𝐑 _ hok hw hlen hP hA
      stretchesShaded := s11
      contentLetters := fun f hf => by rw [hword f hf, List.map_flatMap]
      belowSep := Record.belowSep_of_refs hL hback hcf hmf hnd.2
      contentWord := hword }
  · refine ⟨fun v hvt => ?_, fun s hst => by rw [hs] at hst; simp at hst⟩
    rw [hv] at hvt
    exact (entrance_treesNormal C x wt).1 v hvt
  · intro f hf
    have hm : f.2.2 ∈ 𝐑.forms.map BVForm.node := by
      rw [← entranceWithForms_faces_nodes]; exact List.mem_map_of_mem hf
    obtain ⟨fm, hfm, hn⟩ := List.mem_map.mp hm
    obtain ⟨S, T, hl1, -⟩ := hI fm hfm
    rw [hn] at hl1
    have hflt : f.2.2 < 𝐑.exprs.length := by
      rw [← hn]; exact (hlive.1.2.2 _ (List.mem_append_right _ (List.mem_map_of_mem hfm))).1
    obtain ⟨s', t', hl2, -, ht, hin⟩ := hw f.2.2 hflt
    rw [hl1, Option.some.injEq, Prod.mk.injEq] at hl2
    obtain ⟨-, rfl⟩ := hl2
    have hT1 : ∀ it ∈ T, (it.word 𝐑.program).length = 1 := fun it hit => by
      have := hin it (List.mem_append_right _ hit)
      cases it with
      | node p b => cases b <;> simp [Item.word, WordNode.dualWord, hone p this]
      | wire a => rfl
    have hlenT : (itemsWord 𝐑.program T).length = T.length := by
      clear hl1 ht hin
      induction T with
      | nil => rfl
      | cons a l ih =>
        simp only [itemsWord, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
        rw [hT1 a (by simp), ih fun it hit => hT1 it (by simp [hit])]; omega
    have hrd := entranceWithForms_reading_lt (K := K) f hf
    have hrd1 : ∀ it ∈ Record.faceReading f, (𝐑.program.word it.node).length = 1 := fun it hit =>
      hone _ (lt_of_lt_of_le (hrd it hit) hlen)
    refine ⟨T.map fun i => [i], by rw [flatten_map_singleton]; exact hl1, ?_⟩
    have hTR : T.length = (Record.faceReading f).length := by
      rw [← hlenT, ht, hword f hf, length_flatMap_itemWord _ _ hrd1]
    exact forall₂_singletons _ _ _ hTR hT1 hrd1

end Instance

end SymPlGH.Paper.Section14Record

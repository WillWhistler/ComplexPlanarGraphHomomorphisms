module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceLegCount
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceMarkerCodes

/-!
# No leaf letter of the entrance is carried by three ends

An end of the diagram of the entrance with forms is a marker of a content, carrying the leaf letter of the leg of a
box (`boxPairs`: the codes of the legs of the boxes with their leaf letters), or a letter of the string of a readout,
carrying its own leaf letter. Distinct markers carry distinct codes, and a leaf letter is carried by at most two legs
of boxes, by at most one when it is a letter of a readout (`ewf_leg_census`); so no three distinct ends carry one
label (`entrance_count`, `RunLabels.count`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

variable {P : PlusData} {Cat : PlusCatalogue P}

variable (Cat) in
/-- **The codes of the legs of the boxes of a list of nodes**, numbered from `i`, with their leaf letters. -/
def boxPairs (ws : WordProgram) : List ENode → ℕ → List (ℕ × Option (ℕ × ℕ))
  | [], _ => []
  | e :: es, i => (match fixedG e with
      | some g => (List.range (Cat.flatW (legWord ws g)).length).map fun j => (legCode i 0 j, Cat.traceList ws g j)
      | none => []) ++ boxPairs ws es (i + 1)

theorem boxPairs_snd (ws : WordProgram) : ∀ (es : List ENode) (i : ℕ),
    (boxPairs Cat ws es i).map Prod.snd = (boxGs es).flatMap (blockLabels Cat ws)
  | [], _ => rfl
  | e :: es, i => by
    simp only [boxPairs, List.map_append, boxPairs_snd ws es (i + 1), boxGs, List.filterMap_cons]
    cases fixedG e with
    | none => simp
    | some g => simp [blockLabels, List.map_map, Function.comp_def]

theorem boxPairs_fst (ws : WordProgram) : ∀ (es : List ENode) (i : ℕ), ∀ p ∈ boxPairs Cat ws es i,
    ∃ i' j, i ≤ i' ∧ p.1 = legCode i' 0 j
  | [], _, p, h => by simp [boxPairs] at h
  | e :: es, i, p, h => by
    simp only [boxPairs, List.mem_append] at h
    rcases h with h | h
    · cases hg : fixedG e with
      | none => rw [hg] at h; simp at h
      | some g =>
        rw [hg] at h
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp h
        exact ⟨i, j, le_rfl, rfl⟩
    · obtain ⟨i', j, h1, h2⟩ := boxPairs_fst ws es (i + 1) p h
      exact ⟨i', j, by omega, h2⟩

theorem boxPairs_nodup (ws : WordProgram) : ∀ (es : List ENode) (i : ℕ), ((boxPairs Cat ws es i).map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | e :: es, i => by
    simp only [boxPairs, List.map_append]
    refine List.nodup_append.mpr ⟨?_, boxPairs_nodup ws es (i + 1), ?_⟩
    · cases fixedG e with
      | none => simp
      | some g =>
        simp only [List.map_map, Function.comp_def]
        exact List.Nodup.map (fun a b h => (legCode_inj h).2.2) List.nodup_range
    · intro a ha b hb hab
      subst hab
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      obtain ⟨i', j', h1, h2⟩ := boxPairs_fst ws es (i + 1) p hp
      cases hg : fixedG e with
      | none => rw [hg] at ha; simp at ha
      | some g =>
        rw [hg] at ha
        obtain ⟨q, hq, hqe⟩ := List.mem_map.mp ha
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
        have := (legCode_inj (hqe.trans h2)).1
        omega

theorem mem_boxPairs (ws : WordProgram) : ∀ (es : List ENode) (i0 i : ℕ) {t : ℕ} {g : List ℕ} {j : ℕ},
    es[i]? = some (ENode.fixed t [] g) → j < (Cat.flatW (legWord ws g)).length →
    (legCode (i0 + i) 0 j, Cat.traceList ws g j) ∈ boxPairs Cat ws es i0
  | [], _, _, _, _, _, h, _ => by simp at h
  | e :: es, i0, 0, t, g, j, h, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [boxPairs, fixedG, Nat.add_zero, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl ⟨j, hj, rfl⟩
  | e :: es, i0, i + 1, t, g, j, h, hj => by
    simp only [List.getElem?_cons_succ] at h
    have := mem_boxPairs ws es (i0 + 1) i h hj
    simp only [boxPairs, List.mem_append]
    right
    rwa [show i0 + (i + 1) = i0 + 1 + i by omega]

/-- Two distinct elements of a list without repeats with one image make that image occur twice. -/
theorem two_le_count {α β : Type} [DecidableEq α] [BEq β] [LawfulBEq β] {l : List α} (hl : l.Nodup) (f : α → β) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) (h : f a = f b) : 2 ≤ (l.map f).count (f a) := by
  rw [List.count, List.countP_map]
  have hsub : [a, b] ⊆ l.filter fun x => f x == f a := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · simp [ha]
    · simp [hb, h]
  have hnd : [a, b].Nodup := by simp [hab]
  have := (hnd.subperm hsub).length_le
  simp only [List.length_cons, List.length_nil] at this
  rw [List.countP_eq_length_filter]
  simpa [Function.comp_def] using this

theorem three_le_count {α β : Type} [DecidableEq α] [BEq β] [LawfulBEq β] {l : List α} (hl : l.Nodup) (f : α → β)
    {a b c : α} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h1 : f a = f b)
    (h2 : f a = f c) : 3 ≤ (l.map f).count (f a) := by
  rw [List.count, List.countP_map]
  have hsub : [a, b, c] ⊆ l.filter fun x => f x == f a := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · simp [ha]
    · simp [hb, h1]
    · simp [hc, h2]
  have hnd : [a, b, c].Nodup := by simp [hab, hac, hbc]
  have := (hnd.subperm hsub).length_le
  simp only [List.length_cons, List.length_nil] at this
  rw [List.countP_eq_length_filter]
  simpa [Function.comp_def] using this

section Instance

variable {K : RecordKit}
variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {D : FramedProductData Pr R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

variable (hC : EntranceClassWires C)
include hC

/-- **The census of the legs of the boxes of the entrance.** -/
theorem ewf_leg_census (L : ℕ × ℕ) :
    ((boxPairs Cat (entranceWithForms C x wt ops B banks).program (entranceWithForms C x wt ops B banks).exprs 0).map
      Prod.snd).count (some L) + (if ∃ v, L.1 = siteOffset x v then 1 else 0) ≤ 2 := by
  have hP := entranceWithForms_programOfLeaves C x wt K ops B banks
  have hws : (entranceWithForms C x wt ops B banks).program = (entranceBase C x wt K banks).program :=
    ewf_program C x wt ops B banks (K := K)
  rw [boxPairs_snd, List.count_flatMap]
  have h1 : (((boxGs (entranceWithForms C x wt ops B banks).exprs).map
      (List.count (some L) ∘ blockLabels Cat (entranceWithForms C x wt ops B banks).program))).sum ≤
      ((boxGs (entranceWithForms C x wt ops B banks).exprs).flatMap
        (List.map (rootN (entranceBase C x wt K banks).program))).count L.1 := by
    rw [List.count_flatMap]
    apply List.sum_le_sum
    intro g _
    have := count_blockLabels (Cat := Cat) hP L g
    rw [← hws]
    simpa [Function.comp_def] using this
  have h2 := count_ewf_bases C x wt ops B banks (K := K) L.1
  have h3 := count_darts_le C x wt banks (K := K) hC L.1
  omega

variable (hcov : Record.Covered Cat K (entranceWithForms C x wt ops B banks)) (hF : Cat.FlatCat)
include hcov hF

/-- **The ends of the diagram of the entrance with their labels.** -/
theorem ewf_end_cases (a : WPos) (ha : Record.WEnd Cat K (entranceWithForms C x wt ops B banks) a) :
    (∃ f e, a = .content f (e.1, 0) ∧ f < (entranceWithForms C x wt ops B banks).faces.length ∧
      e ∈ markers (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks)
        (Record.faceContent (entranceWithForms C x wt ops B banks) f)) ∧
      (e.2.1, ewfLab C x wt ops B banks Cat K a) ∈
        boxPairs Cat (entranceWithForms C x wt ops B banks).program (entranceWithForms C x wt ops B banks).exprs 0) ∨
    (∃ κ k, a = .side κ 2 k ∧ (∃ v, κ = siteOffset x v) ∧ ewfLab C x wt ops B banks Cat K a = some (κ, k)) := by
  have hP := entranceWithForms_programOfLeaves C x wt K ops B banks
  have hb : Backward (entranceWithForms C x wt ops B banks).program := backward_of_leaves _ hP
  have hinj := flatAddr_inj hF hb
  cases a with
  | content f y =>
    obtain ⟨hf, e, he, rfl⟩ := ha
    left
    refine ⟨f, e, rfl, hf, he, ?_⟩
    obtain ⟨lf, hc, -⟩ := ewf_face_codes C x wt ops B banks hC hcov hf
    have hm : e.2.1 ∈ codesAt (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks) (Record.faceContent (entranceWithForms C x wt ops B banks) f)) 0 := by
      rw [← markers_codes]; exact List.mem_map_of_mem he
    obtain ⟨i, t, g, j, -, -, hi, hj, hcode⟩ := hc.2 _ hm
    -- the label of the marker is the leaf letter of its leg
    have hlab : ewfLab C x wt ops B banks Cat K (.content f (e.1, 0)) = legMk Cat (entranceWithForms C x wt ops B banks) e.2.1 := by
      obtain ⟨o, l, s⟩ := e
      have hmm : (o, CExpr.table l s s) ∈ leavesFrom (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks) (Record.faceContent (entranceWithForms C x wt ops B banks) f)) 0 := by
        unfold markers at he
        obtain ⟨⟨o', d⟩, hd, he'⟩ := List.mem_filterMap.mp he
        cases d with
        | table l' s' t' =>
          simp only at he'
          split_ifs at he' with hc'
          simp only [Option.some.injEq, Prod.mk.injEq] at he'
          obtain ⟨rfl, rfl, rfl⟩ := he'
          have hst : s' = t' := by simp only [Bool.and_eq_true, beq_iff_eq] at hc'; exact hc'.2
          rw [← hst] at hd; exact hd
        | _ => simp at he'
      have hlf : lfOf (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks) (Record.faceContent (entranceWithForms C x wt ops B banks) f)) o = some (CExpr.table l s s) :=
        agreeLf_lfOf _ _ hmm
      show leafLab (lfOf (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks) (Record.faceContent (entranceWithForms C x wt ops B banks) f))) (tracePL Cat (entranceWithForms C x wt ops B banks).program) (legMk Cat (entranceWithForms C x wt ops B banks))
        none (o, 0) = _
      simp only [leafLab, hlf]
    have hmk : legMk Cat (entranceWithForms C x wt ops B banks) (legCode i 0 j) = Cat.traceList (entranceWithForms C x wt ops B banks).program g j := by
      simp [legMk, legOfCode_legCode, Record.legLeaf, hi, legWord, PlusCatalogue.flatW]
    rw [hlab, hcode, hmk]
    have := mem_boxPairs (Cat := Cat) (entranceWithForms C x wt ops B banks).program (entranceWithForms C x wt ops B banks).exprs 0 i hi hj
    rwa [Nat.zero_add] at this
  | side κ c k =>
    obtain ⟨p, d, hp, rfl, hk, -⟩ := ha
    right
    obtain ⟨v, rfl, rfl, rfl⟩ := entranceWithForms_readout C x wt ops B banks hp
    refine ⟨siteOffset x v, k, rfl, ⟨v, rfl⟩, ?_⟩
    have hlenB : (entranceAt C x wt).program.length ≤ (entranceWithForms C x wt ops B banks).program.length := by
      rw [ewf_program C x wt ops B banks (K := K)]; simp [entranceBase]
    have h0 : 0 < nodesPerSite (halfDegree x v) := by unfold nodesPerSite; have := halfDegree_pos x v; omega
    have hs0 := siteNode_lt (C := C) (wt := wt) v h0
    have hol : siteOffset x v < (entranceWithForms C x wt ops B banks).program.length := by
      simp only [Nat.add_zero] at hs0; omega
    have hg : (entranceWithForms C x wt ops B banks).program.getD (siteOffset x v) .empty = .letter (C.readoutWire (wt v)) true := by
      rw [ewf_program C x wt ops B banks (K := K)]
      simpa [siteNode] using baseGetD_site (K := K) C x wt banks v 0
        (by unfold nodesPerSite; have := halfDegree_pos x v; omega)
    show tracePL Cat (entranceWithForms C x wt ops B banks).program (Cat.flatAddr (entranceWithForms C x wt ops B banks).program (siteOffset x v), Record.sideDual (entranceWithForms C x wt ops B banks) (siteOffset x v) 2) k = _
    simp only [tracePL, symPortLab, Record.sideDual, Bool.false_eq_true, if_false]
    rw [traceN_flatAddr hinj hol, PlusCatalogue.traceLeaf, hg]

/-- **No three distinct ends of the diagram of the entrance carry one label** (`RunLabels.count`). -/
theorem entrance_count : ∀ a b c, Record.WEnd Cat K (entranceWithForms C x wt ops B banks) a →
    Record.WEnd Cat K (entranceWithForms C x wt ops B banks) b → Record.WEnd Cat K (entranceWithForms C x wt ops B banks) c →
    ewfLab C x wt ops B banks Cat K a = ewfLab C x wt ops B banks Cat K b →
    ewfLab C x wt ops B banks Cat K a = ewfLab C x wt ops B banks Cat K c → a = b ∨ a = c ∨ b = c := by
  intro a b c ha hb hc hab hac
  by_contra hne
  push_neg at hne
  obtain ⟨nab, nac, nbc⟩ := hne
  have hnd : (boxPairs Cat (entranceWithForms C x wt ops B banks).program (entranceWithForms C x wt ops B banks).exprs 0).Nodup := List.Nodup.of_map _ (boxPairs_nodup (entranceWithForms C x wt ops B banks).program (entranceWithForms C x wt ops B banks).exprs 0)
  -- two content ends of one label have distinct codes
  have dc : ∀ f e f' e', f < (entranceWithForms C x wt ops B banks).faces.length → f' < (entranceWithForms C x wt ops B banks).faces.length →
      e ∈ markers (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks) (Record.faceContent (entranceWithForms C x wt ops B banks) f)) →
      e' ∈ markers (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks) (Record.faceContent (entranceWithForms C x wt ops B banks) f')) →
      (WPos.content f (e.1, 0) : WPos) ≠ .content f' (e'.1, 0) → e.2.1 ≠ e'.2.1 := by
    intro f e f' e' hf hf' he he' hne hcd
    obtain ⟨rfl, rfl⟩ := entrance_codes C x wt ops B banks hC hcov f f' e e' he he' hf hf' hcd
    exact hne rfl
  have census := fun L => ewf_leg_census C x wt ops B banks (Cat := Cat) hC L
  rcases ewf_end_cases C x wt ops B banks hC hcov hF a ha with ⟨fa, ea, rfl, hfa, hea, hpa⟩ | ⟨κa, ka, rfl, hva, hla⟩ <;>
  rcases ewf_end_cases C x wt ops B banks hC hcov hF b hb with ⟨fb, eb, rfl, hfb, heb, hpb⟩ | ⟨κb, kb, rfl, hvb, hlb⟩ <;>
  rcases ewf_end_cases C x wt ops B banks hC hcov hF c hc with ⟨fc, ec, rfl, hfc, hec, hpc⟩ | ⟨κc, kc, rfl, hvc, hlc⟩
  · -- three markers
    have h3 := three_le_count hnd Prod.snd hpa hpb hpc
      (fun h => dc _ _ _ _ hfa hfb hea heb nab (by have := congrArg Prod.fst h; exact this))
      (fun h => dc _ _ _ _ hfa hfc hea hec nac (by have := congrArg Prod.fst h; exact this))
      (fun h => dc _ _ _ _ hfb hfc heb hec nbc (by have := congrArg Prod.fst h; exact this)) hab hac
    dsimp only at h3
    cases hL : ewfLab C x wt ops B banks Cat K (.content fa (ea.1, 0)) with
    | none =>
      rw [hL] at h3
      have hz : ((boxPairs Cat (entranceWithForms C x wt ops B banks).program (entranceWithForms C x wt ops B banks).exprs 0).map Prod.snd).count none = 0 := by
        rw [List.count_eq_zero]
        intro hm
        rw [boxPairs_snd] at hm
        obtain ⟨g, -, hg⟩ := List.mem_flatMap.mp hm
        obtain ⟨j, hj, hj'⟩ := List.mem_map.mp hg
        exact traceList_ne_none (entranceWithForms_programOfLeaves C x wt K ops B banks) g j
          (List.mem_range.mp hj) hj'
      omega
    | some L =>
      rw [hL] at h3
      have := census L
      omega
  -- two markers of the label of a readout letter
  all_goals first
    | (exfalso
       first
         | (have h2 := two_le_count hnd Prod.snd hpa hpb
              (fun h => dc _ _ _ _ hfa hfb hea heb nab (by have := congrArg Prod.fst h; exact this)) hab
            dsimp only at h2
            rw [show ewfLab C x wt ops B banks Cat K (.content fa (ea.1, 0)) = some (κc, kc) by rw [hac, hlc]] at h2
            have := census (κc, kc)
            rw [if_pos (by obtain ⟨v, hv⟩ := hvc; exact ⟨v, hv⟩)] at this
            omega)
         | (have h2 := two_le_count hnd Prod.snd hpa hpc
              (fun h => dc _ _ _ _ hfa hfc hea hec nac (by have := congrArg Prod.fst h; exact this)) hac
            dsimp only at h2
            rw [show ewfLab C x wt ops B banks Cat K (.content fa (ea.1, 0)) = some (κb, kb) by rw [hab, hlb]] at h2
            have := census (κb, kb)
            rw [if_pos (by obtain ⟨v, hv⟩ := hvb; exact ⟨v, hv⟩)] at this
            omega)
         | (have h2 := two_le_count hnd Prod.snd hpb hpc
              (fun h => dc _ _ _ _ hfb hfc heb hec nbc (by have := congrArg Prod.fst h; exact this)) (hab.symm.trans hac)
            dsimp only at h2
            rw [show ewfLab C x wt ops B banks Cat K (.content fb (eb.1, 0)) = some (κa, ka) by rw [← hab, hla]] at h2
            have := census (κa, ka)
            rw [if_pos (by obtain ⟨v, hv⟩ := hva; exact ⟨v, hv⟩)] at this
            omega))
    | (exfalso
       first
         | (have e := hab.symm.trans hac
            rw [hlb, hlc] at e
            simp only [Option.some.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            exact nbc rfl)
         | (have e := hac
            rw [hla, hlc] at e
            simp only [Option.some.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            exact nac rfl)
         | (have e := hab
            rw [hla, hlb] at e
            simp only [Option.some.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            exact nab rfl))

end Instance

end SymPlGH.Paper.Section14Record

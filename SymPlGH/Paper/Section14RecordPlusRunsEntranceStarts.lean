module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceSignedCount
public import SymPlGH.Paper.Section14RecordPlusRunsStarts

/-!
# Every auxiliary run of the entrance starts once

An end of the diagram of the entrance with forms is a leg of a box, carrying the letter of its leaf read with the
orientation of the leg towards the leaf (`parList`), or a letter of the string of a readout, read as its dual. The
wire leaves the box at a leg whose letter is read forwards, and leaves the readout at a letter read as a dual: so an
end is a start exactly when its letter, with its orientation, is read forwards (`ewf_end_data`). Two ends of one run
carry one leaf letter and have opposite orientations (`ewf_end_sign_ne`, from `count_ewf_sbases_le`): of the two ends
of an auxiliary run exactly one is a start (`entrance_starts`, the field `starts` of `PlusRunInvW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

variable (Cat) in
/-- **The codes of the legs of the boxes of a list of nodes**, numbered from `i`, with their leaf letters and their
orientations towards the leaves. -/
def boxSPairs (ws : WordProgram) : List ENode → ℕ → List (ℕ × Option (ℕ × ℕ) × Bool)
  | [], _ => []
  | e :: es, i => (match fixedG e with
      | some g => (List.range (Cat.flatW (legWord ws g)).length).map fun j =>
          (legCode i 0 j, Cat.traceList ws g j, parList Cat ws g j)
      | none => []) ++ boxSPairs ws es (i + 1)

theorem boxSPairs_fst (ws : WordProgram) : ∀ (es : List ENode) (i : ℕ),
    (boxSPairs Cat ws es i).map Prod.fst = (boxPairs Cat ws es i).map Prod.fst
  | [], _ => rfl
  | e :: es, i => by
    simp only [boxSPairs, boxPairs, List.map_append, boxSPairs_fst ws es (i + 1)]
    cases fixedG e with
    | none => rfl
    | some g => simp [List.map_map, Function.comp_def]

theorem boxSPairs_snd (ws : WordProgram) : ∀ (es : List ENode) (i : ℕ),
    (boxSPairs Cat ws es i).map Prod.snd = (boxGs es).flatMap fun g =>
      (List.range (Cat.flatW (legWord ws g)).length).map fun j => (Cat.traceList ws g j, parList Cat ws g j)
  | [], _ => rfl
  | e :: es, i => by
    simp only [boxSPairs, List.map_append, boxSPairs_snd ws es (i + 1), boxGs, List.filterMap_cons]
    cases fixedG e with
    | none => simp
    | some g => simp [List.map_map, Function.comp_def]

theorem mem_boxSPairs (ws : WordProgram) : ∀ (es : List ENode) (i0 i : ℕ) {t : ℕ} {g : List ℕ} {j : ℕ},
    es[i]? = some (ENode.fixed t [] g) → j < (Cat.flatW (legWord ws g)).length →
    (legCode (i0 + i) 0 j, Cat.traceList ws g j, parList Cat ws g j) ∈ boxSPairs Cat ws es i0
  | [], _, _, _, _, _, h, _ => by simp at h
  | e :: es, i0, 0, t, g, j, h, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [boxSPairs, fixedG, Nat.add_zero, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl ⟨j, hj, rfl⟩
  | e :: es, i0, i + 1, t, g, j, h, hj => by
    simp only [List.getElem?_cons_succ] at h
    have := mem_boxSPairs ws es (i0 + 1) i h hj
    simp only [boxSPairs, List.mem_append]
    right
    rwa [show i0 + (i + 1) = i0 + 1 + i by omega]

theorem snd_eq_of_nodup_fst {α β : Type} {l : List (α × β)} (hl : (l.map Prod.fst).Nodup) {a : α} {b b' : β}
    (h : (a, b) ∈ l) (h' : (a, b') ∈ l) : b = b' := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hl
    rcases List.mem_cons.mp h with rfl | h1 <;> rcases List.mem_cons.mp h' with e | h2
    · exact (Prod.mk.inj e).2.symm
    · exact absurd ⟨_, h2, rfl⟩ hl.1
    · subst e; exact absurd ⟨_, h1, rfl⟩ hl.1
    · exact ih hl.2 h1 h2

/-- **An auxiliary end of the diagram of a record**: an auxiliary marker of a content or an auxiliary letter of the
string of a readout. -/
def EAux (r : Record) : WPos → Prop
  | .content f y => f < r.faces.length ∧ Record.WAuxEnd Cat K r f y
  | .side κ c k => c = 2 ∧ Record.WSideAux Cat r κ k

/-- **A start of a run of the diagram of a record**: at a marker of a content or at the string of a readout. -/
def EStart (r : Record) : WPos → Prop
  | .content f y => f < r.faces.length ∧ Record.WStart Cat K r f y
  | .side κ c k => c = 2 ∧ Record.WSideStart Cat r κ k

/-- **The orientation of an end** towards the leaf of its label: of the leg of a box with the label of its leaf, or
the dual orientation at a readout `Ro` with the label of its letter. -/
def ESign (r : Record) (Λ : WPos → Option (ℕ × ℕ)) (Ro : ℕ → Prop) : WPos → Bool → Prop
  | .content f y, s => f < r.faces.length ∧ ∃ e i t g j, y = (e.1, 0) ∧
      e ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r f)) ∧ e.2.1 = legCode i 0 j ∧
      r.exprs[i]? = some (.fixed t [] g) ∧ j < (Cat.flatW (legWord r.program g)).length ∧
      parList Cat r.program g j = s ∧ Λ (.content f y) = Cat.traceList r.program g j
  | .side κ c k, s => c = 2 ∧ s = true ∧ Ro κ ∧ Λ (.side κ c k) = some (κ, k)

section Instance

variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {D : FramedProductData Pr R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

/-- **The leaf letters with orientations of the legs of the boxes of the entrance**: each at most once, and the
letter of a readout never through a dual. -/
theorem ewf_sign_census (L : ℕ × ℕ) (b : Bool) :
    ((boxSPairs Cat (entranceWithForms C x wt ops B banks).program (entranceWithForms C x wt ops B banks).exprs 0).map
      Prod.snd).count (some L, b) + (if b ∧ ∃ v, L.1 = siteOffset x v then 1 else 0) ≤ 1 := by
  have hP := entranceWithForms_programOfLeaves C x wt K ops B banks
  have hws : (entranceWithForms C x wt ops B banks).program = (entranceBase C x wt K banks).program :=
    ewf_program C x wt ops B banks (K := K)
  rw [boxSPairs_snd, List.count_flatMap]
  have h2 := count_ewf_sbases_le C x wt ops B banks (K := K) L.1 b
  rw [List.count_flatMap] at h2
  refine le_trans (Nat.add_le_add_right (List.sum_le_sum ?_) _) h2
  intro g _
  simp only [Function.comp_apply]
  rw [← hws]
  exact count_blockSLabels (Cat := Cat) hP L b g


variable (hC : EntranceClassWires C) (hcov : Record.Covered Cat K (entranceWithForms C x wt ops B banks))
  (hF : Cat.FlatCat)
include hC hcov hF

/-- **The data of an end of the diagram of the entrance**: its label, the letter of its leaf, and its orientation;
it is auxiliary when the letter is no colour letter, and a start when moreover the letter, with its orientation, is
read forwards. -/
theorem ewf_end_data (a : WPos) (ha : Record.WEnd Cat K (entranceWithForms C x wt ops B banks) a) :
    ∃ q p ℓ s, ewfLab C x wt ops B banks Cat K a = some (q, p) ∧
      (Cat.flatW ((entranceWithForms C x wt ops B banks).program.word q))[p]? = some ℓ ∧
      (EAux (Cat := Cat) (K := K) (entranceWithForms C x wt ops B banks) a ↔ Cat.isColour ℓ = false) ∧
      (EStart (Cat := Cat) (K := K) (entranceWithForms C x wt ops B banks) a ↔
        Cat.isColour ℓ = false ∧ (ℓ.2 ^^ s) = false) ∧
      ESign (Cat := Cat) (K := K) (entranceWithForms C x wt ops B banks) (ewfLab C x wt ops B banks Cat K)
        (fun κ => ∃ v, κ = siteOffset x v) a s := by
  set rF := entranceWithForms C x wt ops B banks
  have hP := entranceWithForms_programOfLeaves C x wt K ops B banks
  cases a with
  | content f y =>
    obtain ⟨hf, e, he, rfl⟩ := ha
    obtain ⟨lf, hc, -⟩ := ewf_face_codes C x wt ops B banks hC hcov hf
    have hm : e.2.1 ∈ codesAt (Record.nodeTagged Cat K rF (Record.faceContent rF f)) 0 := by
      rw [← markers_codes]; exact List.mem_map_of_mem he
    obtain ⟨i, t, g, j, -, -, hi, hj, hcode⟩ := hc.2 _ hm
    -- the label of the end
    have hlab : ewfLab C x wt ops B banks Cat K (.content f (e.1, 0)) = Cat.traceList rF.program g j := by
      rcases ewf_end_cases C x wt ops B banks hC hcov hF (.content f (e.1, 0)) ⟨hf, e, he, rfl⟩ with
        ⟨f', e', heq, -, he', hpair⟩ | ⟨κ, k, heq, -, -⟩
      · simp only [WPos.content.injEq, Prod.mk.injEq, and_true] at heq
        obtain ⟨rfl, h1⟩ := heq
        have hee : e = e' := markers_eq_of_fst he he' h1
        subst hee
        have hq := mem_boxPairs (Cat := Cat) rF.program rF.exprs 0 i hi hj
        rw [Nat.zero_add, ← hcode] at hq
        exact snd_eq_of_nodup_fst (boxPairs_nodup rF.program rF.exprs 0) hpair hq
      · cases heq
    obtain ⟨L, hL⟩ := Option.ne_none_iff_exists'.mp (traceList_ne_none hP g j hj)
    have hsign := traceList_sign hP g j hL
    obtain ⟨a₀, ha₀⟩ : ∃ a₀, (Cat.flatW (legWord rF.program g))[j]? = some a₀ :=
      ⟨_, List.getElem?_eq_getElem hj⟩
    rw [ha₀] at hsign
    obtain ⟨ℓ, hℓ, hfl⟩ : ∃ ℓ, (Cat.flatW (rF.program.word L.1))[L.2]? = some ℓ ∧
        flipL (parList Cat rF.program g j) ℓ = a₀ := by
      cases h : (Cat.flatW (rF.program.word L.1))[L.2]? with
      | none => rw [h] at hsign; cases hsign
      | some ℓ => rw [h] at hsign; exact ⟨ℓ, rfl, (Option.some.inj hsign).symm⟩
    -- the words of the box
    have hcovi : (Cat.fixed t (legWord rF.program []) (legWord rF.program g)).isSome :=
      hcov _ (List.mem_of_getElem? hi)
    have hgi : rF.exprs.getD i (.cup 0) = .fixed t [] g := by
      rw [List.getD_eq_getElem?_getD, hi]; rfl
    have hlw : Record.legWords Cat K rF i 0 = some ([], Cat.flatW (legWord rF.program g)) := by
      unfold Record.legWords
      rw [hgi]
      simp only [true_and, hcovi, if_true]
      rfl
    have hst : Record.runStarts Cat K rF i 0 j = (!a₀.2 && !Cat.isColour a₀) := by
      unfold Record.runStarts Record.legLeaving Record.legAux Record.legLetter
      rw [hlw]
      simp only [List.length_nil, Nat.not_lt_zero, if_false, List.nil_append, Option.bind_some, ha₀]
      rw [List.getD_eq_getElem?_getD, ha₀]
      rfl
    have hax : Record.legAux Cat K rF i 0 j = !Cat.isColour a₀ := by
      unfold Record.legAux Record.legLetter
      rw [hlw]
      simp only [List.nil_append, Option.bind_some, ha₀]
    have hcol : Cat.isColour a₀ = Cat.isColour ℓ := by rw [← hfl]; rfl
    have hlc : legOfCode e.2.1 = (i, 0, j) := by rw [hcode, legOfCode_legCode]
    refine ⟨L.1, L.2, ℓ, parList Cat rF.program g j, by rw [hlab, hL], hℓ, ?_, ?_, ?_⟩
    · constructor
      · rintro ⟨-, e', he', hy, hx⟩
        have hee : e = e' := markers_eq_of_fst he he' (Prod.mk.inj hy).1
        subst hee
        unfold Record.markerAux at hx
        rw [hlc, hax, hcol] at hx
        simpa using hx
      · intro hx
        refine ⟨hf, e, he, rfl, ?_⟩
        unfold Record.markerAux
        rw [hlc, hax, hcol, hx]; rfl
    · constructor
      · rintro ⟨-, e', he', hy, hx⟩
        have hee : e = e' := markers_eq_of_fst he he' (Prod.mk.inj hy).1
        subst hee
        rw [hlc, hst, ← hfl] at hx
        simp only [flipL, Bool.and_eq_true, Bool.not_eq_true'] at hx
        exact ⟨by rw [← hcol, ← hfl]; exact hx.2, hx.1⟩
      · rintro ⟨h1, h2⟩
        refine ⟨hf, e, he, rfl, ?_⟩
        rw [hlc, hst, ← hfl]
        simp only [flipL, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨h2, by rw [← h1]; rfl⟩
    · exact ⟨hf, e, i, t, g, j, rfl, he, hcode, hi, hj, rfl, hlab⟩
  | side κ c k =>
    obtain ⟨p, d, hp, rfl, hk, hpairs⟩ := ha
    obtain ⟨v, rfl, rfl, rfl⟩ := entranceWithForms_readout C x wt ops B banks hp
    have hlab : ewfLab C x wt ops B banks Cat K (.side (siteOffset x v) 2 k) = some (siteOffset x v, k) := by
      rcases ewf_end_cases C x wt ops B banks hC hcov hF (.side (siteOffset x v) 2 k) ⟨_, 0, hp, rfl, hk, hpairs⟩ with
        ⟨f', e', heq, -⟩ | ⟨κ, k', heq, -, hl⟩
      · cases heq
      · simp only [WPos.side.injEq] at heq
        obtain ⟨rfl, -, rfl⟩ := heq
        exact hl
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, (Cat.flatW (rF.program.word (siteOffset x v)))[k]? = some ℓ :=
      ⟨_, List.getElem?_eq_getElem hk⟩
    have hro : ∀ p' d', (siteOffset x v, p', d') ∈ Record.readoutItems rF → p' = siteOffset x v := by
      intro p' d' h
      obtain ⟨w, hw, rfl, -⟩ := entranceWithForms_readout C x wt ops B banks h
      exact hw.symm
    refine ⟨siteOffset x v, k, ℓ, true, hlab, hℓ, ?_, ?_, ⟨rfl, rfl, ⟨v, rfl⟩, hlab⟩⟩
    · constructor
      · rintro ⟨-, p', d', hp', -, -, a', ha', hc'⟩
        rw [hro p' d' hp', hℓ] at ha'
        cases ha'
        exact hc'
      · intro h
        exact ⟨rfl, _, 0, hp, hk, hpairs, ℓ, hℓ, h⟩
    · constructor
      · rintro ⟨-, p', d', hp', -, -, a', ha', hc', h2⟩
        rw [hro p' d' hp', hℓ] at ha'
        cases ha'
        exact ⟨hc', by rw [h2]; rfl⟩
      · rintro ⟨h1, h2⟩
        refine ⟨rfl, _, 0, hp, hk, hpairs, ℓ, hℓ, h1, ?_⟩
        revert h2; cases ℓ.2 <;> simp

omit hF in
/-- **Two ends of one label have opposite orientations.** -/
theorem ewf_end_sign_ne {a b : WPos} (hab : a ≠ b)
    (hl : ewfLab C x wt ops B banks Cat K a = ewfLab C x wt ops B banks Cat K b) {sa sb : Bool}
    (hsa : ESign (Cat := Cat) (K := K) (entranceWithForms C x wt ops B banks) (ewfLab C x wt ops B banks Cat K)
      (fun κ => ∃ v, κ = siteOffset x v) a sa)
    (hsb : ESign (Cat := Cat) (K := K) (entranceWithForms C x wt ops B banks) (ewfLab C x wt ops B banks Cat K)
      (fun κ => ∃ v, κ = siteOffset x v) b sb) : sa ≠ sb := by
  set rF := entranceWithForms C x wt ops B banks with hrF
  have hP : ProgramOfLeaves rF.program := entranceWithForms_programOfLeaves C x wt K ops B banks
  have hnd : (boxSPairs Cat rF.program rF.exprs 0).Nodup := by
    apply List.Nodup.of_map Prod.fst
    rw [boxSPairs_fst]
    exact boxPairs_nodup rF.program rF.exprs 0
  intro hs
  subst hs
  cases a with
  | content f y =>
    obtain ⟨hf, e, i, t, g, j, rfl, he, hcode, hi, hj, hpar, hla⟩ := hsa
    have hma := mem_boxSPairs (Cat := Cat) rF.program rF.exprs 0 i hi hj
    rw [Nat.zero_add] at hma
    obtain ⟨L, hL⟩ := Option.ne_none_iff_exists'.mp (traceList_ne_none hP g j hj)
    cases b with
    | content f' y' =>
      obtain ⟨hf', e', i', t', g', j', rfl, he', hcode', hi', hj', hpar', hlb⟩ := hsb
      have hmb := mem_boxSPairs (Cat := Cat) rF.program rF.exprs 0 i' hi' hj'
      rw [Nat.zero_add] at hmb
      have hne : legCode i 0 j ≠ legCode i' 0 j' := by
        intro h
        obtain ⟨rfl, rfl⟩ := entrance_codes C x wt ops B banks hC hcov f f' e e' he he' hf hf'
          (hcode.trans (h.trans hcode'.symm))
        exact hab rfl
      have hL' : Cat.traceList rF.program g' j' = some L := by rw [← hlb, ← hl, hla, hL]
      have h2 := two_le_count hnd Prod.snd hma hmb (fun h => hne (congrArg Prod.fst h))
        (by simp only [hL, hL', hpar, hpar'])
      have h1 := ewf_sign_census C x wt ops B banks (Cat := Cat) L sa
      rw [← hrF] at h1
      simp only [hL, hpar] at h2
      omega
    | side κ c k =>
      obtain ⟨-, rfl, ⟨v, rfl⟩, hlb⟩ := hsb
      have hL' : L = (siteOffset x v, k) := by
        rw [← Option.some.injEq, ← hL, ← hla, hl, hlb]
      have h1 := ewf_sign_census C x wt ops B banks (Cat := Cat) L true
      rw [← hrF] at h1
      have h2 : 0 < ((boxSPairs Cat rF.program rF.exprs 0).map Prod.snd).count (some L, true) :=
        List.count_pos_iff.mpr (List.mem_map.mpr ⟨_, hma, by simp [hL, hpar]⟩)
      have h3 : (if true = true ∧ ∃ w, L.1 = siteOffset x w then 1 else 0) = 1 := by
        rw [if_pos ⟨rfl, v, by rw [hL']⟩]
      omega
  | side κ c k =>
    obtain ⟨rfl, rfl, ⟨v, rfl⟩, hla⟩ := hsa
    cases b with
    | content f' y' =>
      obtain ⟨hf', e', i', t', g', j', rfl, he', hcode', hi', hj', hpar', hlb⟩ := hsb
      have hmb := mem_boxSPairs (Cat := Cat) rF.program rF.exprs 0 i' hi' hj'
      rw [Nat.zero_add] at hmb
      have hL' : Cat.traceList rF.program g' j' = some (siteOffset x v, k) := by rw [← hlb, ← hl, hla]
      have h1 := ewf_sign_census C x wt ops B banks (Cat := Cat) (siteOffset x v, k) true
      rw [← hrF] at h1
      have h2 : 0 < ((boxSPairs Cat rF.program rF.exprs 0).map Prod.snd).count (some (siteOffset x v, k), true) :=
        List.count_pos_iff.mpr (List.mem_map.mpr ⟨_, hmb, by simp [hL', hpar']⟩)
      have h3 : (if true = true ∧ ∃ w, (siteOffset x v, k).1 = siteOffset x w then 1 else 0) = 1 :=
        if_pos ⟨rfl, v, rfl⟩
      omega
    | side κ' c' k' =>
      obtain ⟨rfl, -, -, hlb⟩ := hsb
      rw [hla, hlb] at hl
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact hab rfl

/-- **Every auxiliary run of the diagram of the entrance starts once** (the field `starts` of `PlusRunInvW`). -/
theorem entrance_starts : ∀ y, Record.WLetter Cat K (entranceWithForms C x wt ops B banks) y →
    ((∃ f z, f < (entranceWithForms C x wt ops B banks).faces.length ∧
        Record.WAuxEnd Cat K (entranceWithForms C x wt ops B banks) f z ∧
        Record.WLinked Cat K (entranceWithForms C x wt ops B banks) y (.content f z)) ∨
     (∃ κ k, Record.WSideAux Cat (entranceWithForms C x wt ops B banks) κ k ∧
        Record.WLinked Cat K (entranceWithForms C x wt ops B banks) y (.side κ 2 k))) →
    ∃! a, ((∃ f z, a = .content f z ∧ f < (entranceWithForms C x wt ops B banks).faces.length ∧
              Record.WStart Cat K (entranceWithForms C x wt ops B banks) f z) ∨
           (∃ κ k, a = .side κ 2 k ∧ Record.WSideStart Cat (entranceWithForms C x wt ops B banks) κ k)) ∧
      Record.WLinked Cat K (entranceWithForms C x wt ops B banks) y a := by
  set rF := entranceWithForms C x wt ops B banks
  intro y hy haux
  have hRL := entrance_runLabels C x wt ops B banks hC hcov hF
  obtain ⟨a, b, hab, ha, hb, hya, hyb, honly⟩ := hRL.ends hy
  -- the starts are the ends `EStart`
  have hS : ∀ c, (((∃ f z, c = .content f z ∧ f < rF.faces.length ∧ Record.WStart Cat K rF f z) ∨
      (∃ κ k, c = .side κ 2 k ∧ Record.WSideStart Cat rF κ k)) ↔ EStart (Cat := Cat) (K := K) rF c) := by
    intro c
    cases c with
    | content f z =>
      constructor
      · rintro (⟨f', z', h, hf, hs⟩ | ⟨κ, k, h, -⟩)
        · cases h; exact ⟨hf, hs⟩
        · cases h
      · rintro ⟨hf, hs⟩; exact Or.inl ⟨f, z, rfl, hf, hs⟩
    | side κ c k =>
      constructor
      · rintro (⟨f', z', h, -⟩ | ⟨κ', k', h, hs⟩)
        · cases h
        · cases h; exact ⟨rfl, hs⟩
      · rintro ⟨rfl, hs⟩; exact Or.inr ⟨κ, k, rfl, hs⟩
  have hSE : ∀ c, EStart (Cat := Cat) (K := K) rF c → Record.WEnd Cat K rF c := by
    intro c hc
    cases c with
    | content f z =>
      obtain ⟨hf, e, he, rfl, -⟩ := hc
      exact ⟨hf, e, he, rfl⟩
    | side κ c k =>
      obtain ⟨rfl, p, d, hp, hk, hpairs, -⟩ := hc
      exact ⟨p, d, hp, rfl, hk, hpairs⟩
  -- the auxiliary end of the run
  obtain ⟨c, hcE, hcA, hyc⟩ : ∃ c, Record.WEnd Cat K rF c ∧ EAux (Cat := Cat) (K := K) rF c ∧
      Record.WLinked Cat K rF y c := by
    rcases haux with ⟨f, z, hf, hz, hl⟩ | ⟨κ, k, hz, hl⟩
    · obtain ⟨e, he, rfl, hx⟩ := hz
      exact ⟨.content f (e.1, 0), ⟨hf, e, he, rfl⟩, ⟨hf, e, he, rfl, hx⟩, hl⟩
    · have hz' := hz
      obtain ⟨p, d, hp, hk, hpairs, -⟩ := hz'
      exact ⟨.side κ 2 k, ⟨p, d, hp, rfl, hk, hpairs⟩, ⟨rfl, hz⟩, hl⟩
  obtain ⟨qa, pa, ℓa, sa, hla, hℓa, hAa, hSa, hsa⟩ := ewf_end_data C x wt ops B banks hC hcov hF a ha
  obtain ⟨qb, pb, ℓb, sb, hlb, hℓb, hAb, hSb, hsb⟩ := ewf_end_data C x wt ops B banks hC hcov hF b hb
  have hlab : ewfLab C x wt ops B banks Cat K a = ewfLab C x wt ops B banks Cat K b :=
    (hRL.linked hya).symm.trans (hRL.linked hyb)
  have hne := ewf_end_sign_ne C x wt ops B banks hC hcov hab hlab hsa hsb
  rw [hla, hlb] at hlab
  simp only [Option.some.injEq, Prod.mk.injEq] at hlab
  obtain ⟨rfl, rfl⟩ := hlab
  rw [hℓa] at hℓb
  cases hℓb
  have hcol : Cat.isColour ℓa = false := by
    rcases honly c hcE hyc with rfl | rfl
    · exact hAa.mp hcA
    · exact hAb.mp hcA
  -- exactly one of the two ends is a start
  have hone : (EStart (Cat := Cat) (K := K) rF a ∧ ¬ EStart (Cat := Cat) (K := K) rF b) ∨
      (EStart (Cat := Cat) (K := K) rF b ∧ ¬ EStart (Cat := Cat) (K := K) rF a) := by
    rw [hSa, hSb]
    cases sa <;> cases sb <;> cases ℓa.2 <;> simp_all
  have huniq : ∀ s, EStart (Cat := Cat) (K := K) rF s → Record.WLinked Cat K rF y s → s = a ∨ s = b :=
    fun s hs hl => honly s (hSE s hs) hl
  rcases hone with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨a, ⟨(hS a).mpr h1, hya⟩, fun s ⟨hs, hl⟩ => ?_⟩
    rcases huniq s ((hS s).mp hs) hl with rfl | rfl
    · rfl
    · exact absurd ((hS s).mp hs) h2
  · refine ⟨b, ⟨(hS b).mpr h1, hyb⟩, fun s ⟨hs, hl⟩ => ?_⟩
    rcases huniq s ((hS s).mp hs) hl with rfl | rfl
    · exact absurd ((hS s).mp hs) h2
    · rfl

end Instance

end SymPlGH.Paper.Section14Record

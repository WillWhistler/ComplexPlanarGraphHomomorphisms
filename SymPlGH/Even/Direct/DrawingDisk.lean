module

public import SymPlGH.Even.Direct.DiskRows
public import SymPlGH.Even.Direct.White.WhitePetalPlanar
public import SymPlGH.Even.Direct.White.WhiteBigonShape

/-!
# The old nodes attached to the leads of a face form a disk on them

See Theorem 14.10 (a strip has two old sides, and only its inner side is a lead of the disk) and
Lemmas 14.11 and 14.23. Nodes `O` of a plane drawing whose ribbons are internal to `O` but for one or two
leads, every node joined to the first lead through the ribbons of `O` (`NamesLinked`), and a second lead joined to the
first through the other nodes, form a disk on the leads (`Macro.diskOn_of_isPlanar`): a labelling of the ports of `O`
extends to the other nodes (their canonical labels, the leads with the other end of their label in `O`), with these
labels the drawing is plane, and plane rows of a disk reduce to the row of its leads
(`LabelSteps.disk_of_rowsPlanar`). Closed components are joined to no lead and stay outside `O`.

* `NamesLinked`, `mate_of_name_count_two`, `rowLink_of_namesLinked`, `Macro.diskOn_of_isPlanar`,
  `NamesLinked.symm`, `NamesLinked.restrict`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode

/-- Ribbon names joined through the nodes `O`: consecutive names are read at one node. -/
def NamesLinked (O : List MacroVertex) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen fun n n' => ∃ v ∈ O, n ∈ v.2.map Prod.fst ∧ n' ∈ v.2.map Prod.fst

/-- The other label of a name read twice by distinct labels is its mate. -/
theorem mate_of_name_count_two {l : List (ℕ × Bool)} (nd : l.Nodup) {n : ℕ} (h : (l.map Prod.fst).count n = 2)
    {b : Bool} (hx : (n, b) ∈ l) : (n, !b) ∈ l := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  have split : ((l₁ ++ (n, b) :: l₂).map Prod.fst).count n = ((l₁ ++ l₂).map Prod.fst).count n + 1 := by
    simp [List.count_cons, Nat.add_assoc]
  obtain ⟨y, hy, ey⟩ := List.mem_map.mp (List.count_pos_iff.mp (by omega : 0 < ((l₁ ++ l₂).map Prod.fst).count n))
  have notin : (n, b) ∉ l₁ ++ l₂ := (List.nodup_cons.mp (List.nodup_middle.mp nd)).1
  obtain ⟨y₁, y₂⟩ := y
  simp only at ey
  subst ey
  have hy₂ : y₂ = !b := by
    cases b <;> cases y₂
    · exact absurd hy notin
    · rfl
    · rfl
    · exact absurd hy notin
  rw [hy₂] at hy
  rcases List.mem_append.mp hy with h₁ | h₂
  · exact List.mem_append_left _ h₁
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h₂)

/-- **Names joined through nodes join the rows of their labels**, in any labelling of the ports by distinct labels:
two rows with labels of one name are joined by its ribbon. -/
theorem rowLink_of_namesLinked {O : List MacroVertex} {lab : List (List (ℕ × Bool))}
    (names : lab.map (List.map Prod.fst) = O.map fun v => v.2.map Prod.fst) (nd : lab.flatten.Nodup)
    {n n' : ℕ} (h : NamesLinked O n n') :
    ∀ r ∈ lab, ∀ b, (n, b) ∈ r → ∀ s ∈ lab, ∀ b', (n', b') ∈ s →
      Relation.ReflTransGen (RowLink flipEnd' lab) r s := by
  have same : ∀ e, ∀ r ∈ lab, ∀ b, (e, b) ∈ r → ∀ s ∈ lab, ∀ b', (e, b') ∈ s →
      Relation.ReflTransGen (RowLink flipEnd' lab) r s := by
    intro e r hr b hb s hs b' hb'
    by_cases ers : r = s
    · exact reflTransGen_of_eq ers
    · have hbb : b' = !b := by
        by_contra hne
        have e' : b' = b := by
          cases b <;> cases b'
          · rfl
          · exact absurd rfl hne
          · exact absurd rfl hne
          · rfl
        exact ers (row_unique nd hr hs hb (e' ▸ hb'))
      refine .single ⟨hr, hs, (e, b), hb, ?_⟩
      show (e, !b) ∈ s
      rw [← hbb]; exact hb'
  induction h with
  | refl => exact same n
  | @tail n₁ n₂ _ step ih =>
      intro r hr b hb s hs b' hb'
      obtain ⟨v, hv, h₁, h₂⟩ := step
      have hv' : v.2.map Prod.fst ∈ lab.map (List.map Prod.fst) := names ▸ List.mem_map_of_mem hv
      obtain ⟨t, ht, et⟩ := List.mem_map.mp hv'
      obtain ⟨q₁, hq₁, eq₁⟩ := List.mem_map.mp (et ▸ h₁ : n₁ ∈ t.map Prod.fst)
      obtain ⟨q₂, hq₂, eq₂⟩ := List.mem_map.mp (et ▸ h₂ : n₂ ∈ t.map Prod.fst)
      have hq₁' : (n₁, q₁.2) ∈ t := by rw [← eq₁]; exact hq₁
      have hq₂' : (n₂, q₂.2) ∈ t := by rw [← eq₂]; exact hq₂
      exact (ih r hr b hb t ht q₁.2 hq₁').trans (same n₂ t ht q₂.2 hq₂' s hs b' hb')

/-- **The old nodes attached to the leads of a face form a disk on them** (Theorem 14.10 and
Lemmas 14.11 and 14.23). Nodes `O`
of a plane drawing whose ribbons are the internal ribbons `IO` (each read twice) and the leads `a :: bs` (each read
once, at most two leads), every node joined to the lead `a` through the ribbons of `O`, and a second lead joined to
`a` through the other nodes `C`: `O` is a disk on its leads. -/
theorem Macro.diskOn_of_isPlanar (m : Macro) (wf : m.WellFormed) (planar : m.toMap.IsPlanar)
    {O C : List MacroVertex} (hn : m.2.2.Perm (O ++ C)) {IO : List ℕ} {a : ℕ} {bs : List ℕ}
    (ports : (Direct.portList O).Perm (IO ++ (IO ++ a :: bs))) (nd : (IO ++ a :: bs).Nodup) (hbs : bs.length ≤ 1)
    (linked : ∀ v ∈ O, ∃ q ∈ v.2, NamesLinked O a q.1) (outside : ∀ b ∈ bs, NamesLinked C a b) :
    DiskOn O (a :: bs) := by
  classical
  intro labO hO ndO
  -- the names read in `O` and in the other nodes
  have hm : (Direct.portList m.2.2).Perm (Direct.portList O ++ Direct.portList C) := by
    unfold Direct.portList; rw [← List.flatMap_append]; exact hn.flatMap_right _
  have cnt : ∀ e, (Direct.portList O).count e = 2 * IO.count e + (a :: bs).count e := by
    intro e; rw [ports.count_eq]; simp only [List.count_append]; omega
  have twice : ∀ e, e ∈ Direct.portList m.2.2 → (Direct.portList m.2.2).count e = 2 := by
    intro e he
    obtain ⟨v, hv, hev⟩ := List.mem_flatMap.mp he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hev
    exact wf.twice _ (wf.ports v hv q hq)
  have cntC : ∀ e, (Direct.portList C).count e = (Direct.portList m.2.2).count e - (Direct.portList O).count e := by
    intro e; rw [hm.count_eq, List.count_append]; omega
  have ndIO := (List.nodup_append.mp nd).1
  have ndL := (List.nodup_append.mp nd).2.1
  have disIO : ∀ e ∈ IO, e ∉ a :: bs := fun e h h' => (List.nodup_append.mp nd).2.2 e h e h' rfl
  have inM : ∀ e, 0 < (Direct.portList O).count e → e ∈ Direct.portList m.2.2 := fun e h =>
    hm.symm.subset (List.mem_append_left _ (List.count_pos_iff.mp h))
  have leadO : ∀ e ∈ a :: bs, (Direct.portList O).count e = 1 := by
    intro e he
    rw [cnt, List.count_eq_zero.mpr (fun h => disIO e h he), List.count_eq_one_of_mem ndL he]
  have leadC : ∀ e ∈ a :: bs, (Direct.portList C).count e = 1 := by
    intro e he
    have h₁ := leadO e he
    rw [cntC, twice e (inM e (by omega)), h₁]
  have intC : ∀ e ∈ IO, (Direct.portList C).count e = 0 := by
    intro e he
    have h₂ : (Direct.portList O).count e = 2 := by
      rw [cnt, List.count_eq_one_of_mem ndIO he, List.count_eq_zero.mpr (disIO e he)]
    rw [cntC, twice e (inM e (by omega)), h₂]
  have restO : ∀ e, e ∉ IO → e ∉ a :: bs → (Direct.portList O).count e = 0 := by
    intro e h₁ h₂; rw [cnt, List.count_eq_zero.mpr h₁, List.count_eq_zero.mpr h₂]
  have leC : ∀ e, (Direct.portList C).count e ≤ 2 := by
    intro e
    by_cases h : e ∈ Direct.portList m.2.2
    · rw [cntC, twice e h]; omega
    · have : (Direct.portList C).count e = 0 :=
        List.count_eq_zero.mpr fun h' => h (hm.symm.subset (List.mem_append_right _ h'))
      omega
  have twoC : ∀ e, e ∉ a :: bs → 0 < (Direct.portList C).count e → (Direct.portList C).count e = 2 := by
    intro e h₁ h₂
    by_cases h₃ : e ∈ IO
    · rw [intC e h₃] at h₂; omega
    · have hin : e ∈ Direct.portList m.2.2 := hm.symm.subset (List.mem_append_right _ (List.count_pos_iff.mp h₂))
      rw [cntC, twice e hin, restO e h₃ h₁]
  -- a name read in `O` and in `C` is a lead
  have bothLead : ∀ e, e ∈ Direct.portList O → e ∈ Direct.portList C → e ∈ a :: bs := by
    intro e hO' hC'
    by_contra hl
    by_cases hI : e ∈ IO
    · have := intC e hI; rw [List.count_eq_zero] at this; exact this hC'
    · have := restO e hI hl; rw [List.count_eq_zero] at this; exact this hO'
  -- the labels of `O`
  have fstO : labO.flatten.map Prod.fst = Direct.portList O := ReplayTable.names_flatten hO
  let lab : ℕ → ℕ × Bool := fun n => (n, decide ((n, true) ∈ labO.flatten))
  have hp : Function.Involutive flipEnd' := fun x => by simp [flipEnd']
  have labMem : ∀ e ∈ a :: bs, lab e ∈ labO.flatten ∧ ∀ x ∈ labO.flatten, x.1 = e → x = lab e := by
    intro e he
    have c₁ : (labO.flatten.map Prod.fst).count e = 1 := by rw [fstO]; exact leadO e he
    obtain ⟨x, hx, ex⟩ : ∃ x ∈ labO.flatten, x.1 = e := by
      have : e ∈ labO.flatten.map Prod.fst := by
        rw [fstO]; exact List.count_pos_iff.mp (by rw [leadO e he]; omega)
      obtain ⟨x, hx, ex⟩ := List.mem_map.mp this
      exact ⟨x, hx, ex⟩
    have hlab : lab e = x := by
      obtain ⟨n', β⟩ := x
      simp only at ex
      subst ex
      cases β
      · have : (n', true) ∉ labO.flatten := fun h =>
          absurd (eq_of_name_once ndO h hx rfl c₁) (by simp)
        simp only [lab]; rw [decide_eq_false this]
      · simp only [lab]; rw [decide_eq_true hx]
    exact ⟨hlab ▸ hx, fun y hy ey => (eq_of_name_once ndO hy hx (ey.trans ex.symm) (by rw [ey]; exact c₁)).trans
      hlab.symm⟩
  -- the labels of the other nodes: canonical, the leads read with the other end
  let g : ℕ × Bool → ℕ × Bool := fun x => if x.1 ∈ a :: bs then flipEnd' (lab x.1) else x
  have gfst : ∀ x, (g x).1 = x.1 := fun x => by
    by_cases h : x.1 ∈ a :: bs
    · simp only [g, h, ↓reduceIte, flipEnd', lab]
    · simp only [g, h, ↓reduceIte]
  have glead : ∀ x, x.1 ∈ a :: bs → g x = flipEnd' (lab x.1) := fun x h => by simp only [g, h, ↓reduceIte]
  have gother : ∀ x, x.1 ∉ a :: bs → g x = x := fun x h => by simp only [g, h, ↓reduceIte]
  set C₀ := labelRows [] C with hC₀
  let labC := C₀.map (List.map g)
  have fstC : (C.flatMap Prod.snd).map Prod.fst = Direct.portList C := by
    simp [Direct.portList, List.map_flatMap]
  have flatC₀ : C₀.flatten = labelPorts [] (C.flatMap Prod.snd) := labelRows_flatten [] C
  have fstC₀ : C₀.flatten.map Prod.fst = Direct.portList C := by rw [flatC₀, labelPorts_fst, fstC]
  have cnt₀ : ∀ e, C₀.flatten.count (e, false) = min 1 ((Direct.portList C).count e) ∧
      C₀.flatten.count (e, true) = (Direct.portList C).count e - min 1 ((Direct.portList C).count e) := by
    intro e
    rw [flatC₀, ← fstC]
    simpa using count_labelPorts e [] (C.flatMap Prod.snd)
  have nd₀ : C₀.flatten.Nodup := by
    refine List.nodup_iff_count_le_one.mpr fun x => ?_
    obtain ⟨e, b⟩ := x
    have := leC e
    cases b
    · rw [(cnt₀ e).1]; omega
    · rw [(cnt₀ e).2]; omega
  have memF : ∀ e, 0 < (Direct.portList C).count e → (e, false) ∈ C₀.flatten := fun e h =>
    List.count_pos_iff.mp (by rw [(cnt₀ e).1]; omega)
  have memT : ∀ e, (Direct.portList C).count e = 2 → (e, true) ∈ C₀.flatten := fun e h =>
    List.count_pos_iff.mp (by rw [(cnt₀ e).2, h]; omega)
  have inC₀ : ∀ y ∈ C₀.flatten, y.1 ∈ Direct.portList C := fun y hy => by
    rw [← fstC₀]; exact List.mem_map_of_mem hy
  have flatC : labC.flatten = C₀.flatten.map g := by simp [labC, List.map_flatten]
  have namesC : labC.map (List.map Prod.fst) = C.map fun v => v.2.map Prod.fst := by
    rw [← labelRows_names [] C]
    simp only [labC, List.map_map]
    refine List.map_congr_left fun row _ => ?_
    simp only [Function.comp_def, List.map_map]
    exact List.map_congr_left fun x _ => gfst x
  have ndC : labC.flatten.Nodup := by
    rw [flatC]
    refine nd₀.map_on fun x hx y hy e => ?_
    have e₁ : x.1 = y.1 := by rw [← gfst x, ← gfst y, e]
    by_cases hl : x.1 ∈ a :: bs
    · have c₁ : (C₀.flatten.map Prod.fst).count x.1 = 1 := by rw [fstC₀]; exact leadC x.1 hl
      exact eq_of_name_once nd₀ hx hy e₁ c₁
    · have hl' : y.1 ∉ a :: bs := by rw [← e₁]; exact hl
      rwa [gother x hl, gother y hl'] at e
  have flipLab : ∀ e ∈ a :: bs, flipEnd' (lab e) ∈ labC.flatten := by
    intro e he
    rw [flatC]
    exact List.mem_map.mpr ⟨(e, false), memF e (by have := leadC e he; omega), glead (e, false) he⟩
  have labNe : ∀ e, flipEnd' (lab e) ≠ lab e := fun e h => by simp [flipEnd', lab] at h
  -- the labels of the drawing with the nodes of `O` first
  have pl₀ : Macro.PortLabels (m.1, (m.2.1, O ++ C)) (labO ++ labC) := by
    refine ⟨?_, ?_, ?_⟩
    · show (labO ++ labC).map (List.map Prod.fst) = (O ++ C).map fun v => v.2.map Prod.fst
      rw [List.map_append, List.map_append, hO, namesC]
    · rw [List.flatten_append]
      refine List.nodup_append.mpr ⟨ndO, ndC, fun x hx y hy exy => ?_⟩
      subst exy
      rw [flatC] at hy
      obtain ⟨y₀, hy₀, ey⟩ := List.mem_map.mp hy
      have e₀ : y₀.1 = x.1 := (gfst y₀).symm.trans (congrArg Prod.fst ey)
      have hxO : x.1 ∈ Direct.portList O := by rw [← fstO]; exact List.mem_map_of_mem hx
      have hxC : x.1 ∈ Direct.portList C := by rw [← e₀]; exact inC₀ y₀ hy₀
      have hl := bothLead x.1 hxO hxC
      have hl₀ : y₀.1 ∈ a :: bs := by rw [e₀]; exact hl
      have ex : x = lab x.1 := (labMem x.1 hl).2 x hx rfl
      have ey' : x = flipEnd' (lab x.1) := by rw [← e₀, ← glead y₀ hl₀, ey]
      exact labNe x.1 (ey'.symm.trans ex)
    · intro r b hrb
      rw [List.flatten_append] at hrb ⊢
      rcases List.mem_append.mp hrb with hO' | hC'
      · have hrO : r ∈ Direct.portList O := by rw [← fstO]; exact List.mem_map_of_mem (f := Prod.fst) hO'
        by_cases hl : r ∈ a :: bs
        · have e : (r, b) = lab r := (labMem r hl).2 _ hO' rfl
          refine List.mem_append_right _ ?_
          have := flipLab r hl
          rw [← e] at this
          exact this
        · by_cases hI : r ∈ IO
          · refine List.mem_append_left _ (mate_of_name_count_two ndO ?_ hO')
            rw [fstO, cnt, List.count_eq_one_of_mem ndIO hI, List.count_eq_zero.mpr hl]
          · have := restO r hI hl
            rw [List.count_eq_zero] at this
            exact absurd hrO this
      · rw [flatC] at hC'
        obtain ⟨y₀, hy₀, ey⟩ := List.mem_map.mp hC'
        have er : y₀.1 = r := (gfst y₀).symm.trans (congrArg Prod.fst ey)
        by_cases hl : r ∈ a :: bs
        · have hl₀ : y₀.1 ∈ a :: bs := by rw [er]; exact hl
          have e : (r, b) = flipEnd' (lab r) := by rw [← ey, glead y₀ hl₀, er]
          refine List.mem_append_left _ ?_
          have : (r, !b) = lab r := by
            rw [show (r, !b) = flipEnd' (r, b) from rfl, e]
            exact hp (lab r)
          rw [this]; exact (labMem r hl).1
        · have hl₀ : y₀.1 ∉ a :: bs := by rw [er]; exact hl
          have e : (r, b) = y₀ := by rw [← ey, gother y₀ hl₀]
          have h₂ : (Direct.portList C).count r = 2 :=
            twoC r hl (List.count_pos_iff.mpr (er ▸ inC₀ y₀ hy₀))
          refine List.mem_append_right _ ?_
          rw [flatC]
          refine List.mem_map.mpr ⟨(r, !b), ?_, gother (r, !b) hl⟩
          cases b
          · exact memT r h₂
          · exact memF r (by omega)
  -- the drawing with the nodes of `O` first is plane
  obtain ⟨-, -, -, planar₀⟩ := Macro.isPlanar_of_perm (m.portLabels_canon wf)
    (m' := (m.1, (m.2.1, O ++ C))) hn.symm planar
  have rows := (Macro.isPlanar_iff_rowsPlanar (m.1, (m.2.1, O ++ C)) pl₀).mp planar₀
  -- the disk reduces to the row of its leads
  have hfree : ∀ x, flipEnd' x ≠ x := fun x h => by
    obtain ⟨n, c⟩ := x
    cases c <;> simp [flipEnd'] at h
  have ha := (labMem a List.mem_cons_self).1
  have steps := LabelSteps.disk_of_rowsPlanar hp hfree pl₀.nodup
    (fun x hx => by obtain ⟨r, b⟩ := x; exact pl₀.mate r b hx) rows ha (flipLab a List.mem_cons_self)
    (xs := bs.map lab) (by simpa using hbs)
    (by
      intro h
      obtain ⟨b, hb, eb⟩ := List.mem_map.mp h
      have : b = a := congrArg Prod.fst eb
      exact (List.nodup_cons.mp ndL).1 (this ▸ hb))
    (fun x hx => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact ⟨(labMem b (List.mem_cons_of_mem _ hb)).1, flipLab b (List.mem_cons_of_mem _ hb)⟩)
    (fun x hx hpx => by
      have hxO : x.1 ∈ Direct.portList O := by rw [← fstO]; exact List.mem_map_of_mem hx
      have hxC : x.1 ∈ Direct.portList C := by
        rw [flatC] at hpx
        obtain ⟨y₀, hy₀, ey⟩ := List.mem_map.mp hpx
        have e₀ : y₀.1 = x.1 := by simpa [flipEnd', gfst] using congrArg Prod.fst ey
        rw [← e₀]; exact inC₀ y₀ hy₀
      have hl := bothLead x.1 hxO hxC
      have ex := (labMem x.1 hl).2 x hx rfl
      rcases List.mem_cons.mp hl with e | hb
      · left; rw [ex, e]
      · right; exact List.mem_map.mpr ⟨x.1, hb, ex.symm⟩)
    (by
      intro r₀ hr₀ har₀ s hs
      have hsn : s.map Prod.fst ∈ O.map fun v => v.2.map Prod.fst := hO ▸ List.mem_map_of_mem hs
      obtain ⟨v, hv, ev⟩ := List.mem_map.mp hsn
      obtain ⟨q, hq, hlink⟩ := linked v hv
      have hqs : q.1 ∈ s.map Prod.fst := by rw [← ev]; exact List.mem_map_of_mem hq
      obtain ⟨y, hy, ey⟩ := List.mem_map.mp hqs
      have hy' : (q.1, y.2) ∈ s := by rw [← ey]; exact hy
      exact rowLink_of_namesLinked hO ndO hlink r₀ hr₀ (lab a).2 har₀ s hs y.2 hy')
    (by
      intro x hx r hr har s hs hxs
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact rowLink_of_namesLinked namesC ndC (outside b hb) r hr _ har s hs _ hxs)
  refine ⟨lab a :: bs.map lab, ?_, fun x hx => ?_, steps⟩
  · simp [lab, List.map_map, Function.comp_def]
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact (labMem b (List.mem_cons_of_mem _ hb)).1

/-- Linking of names is symmetric. -/
theorem NamesLinked.symm {O : List MacroVertex} {a b : ℕ} (h : NamesLinked O a b) : NamesLinked O b a := by
  induction h with
  | refl => exact .refl
  | @tail n₁ n₂ _ step ih =>
      obtain ⟨v, hv, h₁, h₂⟩ := step
      exact Relation.ReflTransGen.head ⟨v, hv, h₂, h₁⟩ ih

/-- A chain of names along nodes whose names share a property, all of them nodes of `O'`, is a chain along `O'`. -/
theorem NamesLinked.restrict {O O' : List MacroVertex} (P : ℕ → Prop) {a b : ℕ} (hP : P a)
    (closed : ∀ v ∈ O, ∀ q ∈ v.2, ∀ q' ∈ v.2, P q.1 → P q'.1) (sub : ∀ v ∈ O, (∃ q ∈ v.2, P q.1) → v ∈ O')
    (h : NamesLinked O a b) : NamesLinked O' a b ∧ P b := by
  induction h with
  | refl => exact ⟨.refl, hP⟩
  | @tail n₁ n₂ _ step ih =>
      obtain ⟨v, hv, h₁, h₂⟩ := step
      obtain ⟨q₁, hq₁, e₁⟩ := List.mem_map.mp h₁
      obtain ⟨q₂, hq₂, e₂⟩ := List.mem_map.mp h₂
      have P₂ : P n₂ := e₂ ▸ closed v hv q₁ hq₁ q₂ hq₂ (e₁ ▸ ih.2)
      exact ⟨ih.1.tail ⟨v, sub v hv ⟨q₁, hq₁, e₁ ▸ ih.2⟩, h₁, h₂⟩, P₂⟩

end SymPlGH.Record.Direct

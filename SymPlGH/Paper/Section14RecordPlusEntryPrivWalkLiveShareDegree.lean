module

public import SymPlGH.Paper.Section14RecordPlusEntryLiveChainsShareWalks
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveShareSorts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveMatch

/-!
# The letters of the private expression meet at most two darts (Section 14.10, Lemma 14.47; Lemma 14.37)

The ports of an expression are the letters of the two ends of its bands together with the letters of its source and
of its target (`bandPortList`); a letter has as many ports as it has at its own leaf (`count_portList_leaf`): at most
two, and at most one at a table, a reader, a selection and an occurrence (`count_leafPorts_le`). Every band at a
letter uses one of its ports (`bandTags`), so a letter has at most two darts to other letters up to darts with the same
ends and moves when its darts inside its leaf (crossings, readers, share steps) agree and exist only where it has one
port (`dart_degree_two`, `dart_degree_one`). In the private expression at the kit a crossing continues one letter at
one place, a reader reads one letter, and a letter shares its turn slot with at most one other letter, its mate in a
strip, where nothing crosses (`privDegree_kit`, `privBase_kit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.WalkTransport

/-! ## Ports -/

section Ports

variable {L : ExactFieldPresentation} {R : RecordDatum L} (ws : WordProgram)

/-- **The ports of an expression**: the letters of the two ends of its bands, of its source and of its target. -/
def bandPortList (c : CExpr R.signature) (o : ℕ) : List (ℕ × ℕ) :=
  (compPairs ws c o).flatMap (fun p => p.1 ++ p.2) ++ (runSrc ws c o).map Prod.fst ++ (runTgt ws c o).map Prod.fst

/-- The ports of a leaf. -/
def leafPortLetters (d : CExpr R.signature) (p : ℕ) : List (ℕ × ℕ) :=
  (runSrc ws d p).map Prod.fst ++ (runTgt ws d p).map Prod.fst

variable {ws}

theorem mem_portList_range {c : CExpr R.signature} {o : ℕ} {x : ℕ × ℕ} (hx : x ∈ bandPortList ws c o) :
    o ≤ x.1 ∧ x.1 < o + leafCount c := by
  simp only [bandPortList, List.mem_append, List.mem_flatMap, List.mem_map] at hx
  rcases hx with (⟨p, hp, hx⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
  · exact compPairs_range c o p hp x (List.mem_append.mpr hx)
  · exact runSrc_range ws c o y hy
  · exact runTgt_range ws c o y hy

theorem count_portList_out {c : CExpr R.signature} {o : ℕ} {x : ℕ × ℕ} (hx : x.1 < o ∨ o + leafCount c ≤ x.1) :
    (bandPortList ws c o).count x = 0 :=
  List.count_eq_zero.mpr fun h => by have := mem_portList_range h; omega

/-- **A letter has as many ports as it has at its own leaf.** -/
theorem count_portList_leaf : ∀ (c : CExpr R.signature) (o : ℕ) {p : ℕ} {d : CExpr R.signature},
    (p, d) ∈ leavesFrom c o → ∀ x : ℕ × ℕ, x.1 = p → (bandPortList ws c o).count x = (leafPortLetters ws d p).count x
  | .comp f g, o, p, d, hm, x, hx => by
      have e : (bandPortList ws (.comp f g) o).count x = (bandPortList ws f o).count x +
          (bandPortList ws g (o + leafCount f)).count x := by
        simp only [bandPortList, compPairs, runSrc, runTgt, List.flatMap_cons, List.flatMap_append, List.count_append]
        omega
      rw [e]
      rcases List.mem_append.mp hm with hm | hm
      · have := (leavesFrom_fst_bounds f _ hm)
        rw [count_portList_leaf f o hm x hx, count_portList_out (by simp only at this; omega), Nat.add_zero]
      · have := (leavesFrom_fst_bounds g _ hm)
        rw [count_portList_leaf g _ hm x hx, count_portList_out (by simp only at this; omega), Nat.zero_add]
  | .tensor f g, o, p, d, hm, x, hx => by
      have e : (bandPortList ws (.tensor f g) o).count x = (bandPortList ws f o).count x +
          (bandPortList ws g (o + leafCount f)).count x := by
        simp only [bandPortList, compPairs, runSrc, runTgt, List.flatMap_append, List.map_append, List.count_append]
        omega
      rw [e]
      rcases List.mem_append.mp hm with hm | hm
      · have := (leavesFrom_fst_bounds f _ hm)
        rw [count_portList_leaf f o hm x hx, count_portList_out (by simp only at this; omega), Nat.add_zero]
      · have := (leavesFrom_fst_bounds g _ hm)
        rw [count_portList_leaf g _ hm x hx, count_portList_out (by simp only at this; omega), Nat.zero_add]
  | .occ _, o, p, d, hm, x, _ | .read _, o, p, d, hm, x, _ | .select _, o, p, d, hm, x, _
  | .table _ _ _, o, p, d, hm, x, _ | .identity _, o, p, d, hm, x, _ | .cup _, o, p, d, hm, x, _
  | .cap _, o, p, d, hm, x, _ => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      simp [bandPortList, leafPortLetters, compPairs]

theorem portCount_le_one_of_nodup {l : List (ℕ × ℕ)} (h : l.Nodup) (x : ℕ × ℕ) : l.count x ≤ 1 :=
  List.nodup_iff_count_le_one.mp h x

theorem nodup_map_pair (p : ℕ) (f : ℕ → ℕ) (hf : Function.Injective f) (n : ℕ) :
    ((List.range n).map fun j => (p, f j)).Nodup :=
  (List.nodup_range).map fun a b h => hf (Prod.mk.inj h).2

/-- **A letter has at most one port at a table, a reader, a selection or an occurrence.** -/
theorem count_leafPorts_le_one {d : CExpr R.signature} (hd : (∃ l s t, d = .table l s t) ∨ (∃ a, d = .read a) ∨
    (∃ ls, d = .select ls) ∨ ∃ k, d = .occ k) (p : ℕ) (x : ℕ × ℕ) : (leafPortLetters ws d p).count x ≤ 1 := by
  apply portCount_le_one_of_nodup
  have key : ∀ a b : ℕ, ((List.range a).map fun j => (p, j)) ++ ((List.range b).map fun j => (p, a + j)) =
      (List.range (a + b)).map fun j => (p, j) := by
    intro a b
    rw [List.range_add, List.map_append, List.map_map]
    rfl
  rcases hd with ⟨l, s, t, rfl⟩ | ⟨a, rfl⟩ | ⟨ls, rfl⟩ | ⟨k, rfl⟩
  · simp only [leafPortLetters, runSrc, runTgt, lettersAt, List.map_map]
    erw [key]
    exact nodup_map_pair p id (fun _ _ h => h) _
  · simp only [leafPortLetters, runSrc, runTgt, lettersAt]
    simp
  · simp only [leafPortLetters, runSrc, runTgt, lettersAt, List.map_map]
    erw [key]
    exact nodup_map_pair p id (fun _ _ h => h) _
  · simp only [leafPortLetters, runSrc, runTgt, lettersAt, List.map_map]
    erw [key]
    exact nodup_map_pair p id (fun _ _ h => h) _

/-- **A letter has at most two ports at a leaf.** -/
theorem count_leafPorts_le_two {d : CExpr R.signature} (hd : (∀ f g, d ≠ .comp f g) ∧ (∀ f g, d ≠ .tensor f g))
    (p : ℕ) (x : ℕ × ℕ) : (leafPortLetters ws d p).count x ≤ 2 := by
  have hl : ∀ (n : ℕ) (b : Bool), ((lettersAt p n b).map Prod.fst).count x ≤ 1 := by
    intro n b
    have e : (lettersAt p n b).map Prod.fst = (List.range n).map fun j => (p, id j) := by
      simp [lettersAt, Function.comp_def]
    rw [e]
    exact portCount_le_one_of_nodup (nodup_map_pair p id (fun _ _ h => h) n) x
  cases d with
  | comp f g => exact absurd rfl (hd.1 f g)
  | tensor f g => exact absurd rfl (hd.2 f g)
  | occ k => exact le_trans (count_leafPorts_le_one (Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))) p x) (by omega)
  | read a => exact le_trans (count_leafPorts_le_one (Or.inr (Or.inl ⟨a, rfl⟩)) p x) (by omega)
  | select ls => exact le_trans (count_leafPorts_le_one (Or.inr (Or.inr (Or.inl ⟨ls, rfl⟩))) p x) (by omega)
  | table l s t => exact le_trans (count_leafPorts_le_one (Or.inl ⟨l, s, t, rfl⟩) p x) (by omega)
  | identity q =>
      simp only [leafPortLetters, runSrc, runTgt, List.count_append]
      have := hl (portWordAt ws q).length false
      omega
  | cup q =>
      simp only [leafPortLetters, runSrc, runTgt, List.map_nil, List.map_append, List.map_reverse, List.count_append,
        List.count_reverse, List.nil_append]
      have := hl (portWordAt ws q).length false
      have := hl (portWordAt ws q).length true
      omega
  | cap q =>
      simp only [leafPortLetters, runSrc, runTgt, List.map_nil, List.map_append, List.map_reverse, List.count_append,
        List.count_reverse, List.append_nil]
      have := hl (portWordAt ws q).length false
      have := hl (portWordAt ws q).length true
      omega

/-- **A letter has at most two ports in an expression.** -/
theorem count_portList_le_two (c : CExpr R.signature) (v : ℕ × ℕ) : (bandPortList ws c 0).count v ≤ 2 := by
  by_cases hv : v.1 < leafCount c
  · have hm : v.1 ∈ (leavesFrom c 0).map Prod.fst := by
      rw [leavesFrom_map_fst]; simp; omega
    obtain ⟨⟨p, d⟩, he, hp⟩ := List.mem_map.mp hm
    simp only at hp
    rw [count_portList_leaf c 0 he v hp.symm]
    exact count_leafPorts_le_two (not_comp_of_mem_leavesFrom c 0 he) p v
  · rw [count_portList_out (by omega)]
    omega

end Ports

/-! ## The bands at a letter -/

section Tags

/-- The places of a letter in a list. -/
def idxsOf (x : ℕ × ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => []
  | a :: A => (if a = x then [0] else []) ++ (idxsOf x A).map (· + 1)

theorem mem_idxsOf (x : ℕ × ℕ) : ∀ (A : List (ℕ × ℕ)) (k : ℕ), k ∈ idxsOf x A ↔ A[k]? = some x
  | [], k => by simp [idxsOf]
  | a :: A, k => by
      cases k with
      | zero =>
          simp only [idxsOf, List.mem_append, List.mem_map, List.getElem?_cons_zero, Option.some.injEq]
          constructor
          · rintro (h | ⟨j, -, hj⟩)
            · split at h
              · assumption
              · simp at h
            · omega
          · intro h; left; simp [h]
      | succ k =>
          simp only [idxsOf, List.mem_append, List.mem_map, List.getElem?_cons_succ, ← mem_idxsOf x A k]
          constructor
          · rintro (h | ⟨j, hj, e⟩)
            · split at h <;> simp at h
            · obtain rfl : j = k := by omega
              exact hj
          · intro h; exact Or.inr ⟨k, h, rfl⟩

theorem length_idxsOf (x : ℕ × ℕ) : ∀ A : List (ℕ × ℕ), (idxsOf x A).length = A.count x
  | [] => rfl
  | a :: A => by
      simp only [idxsOf, List.length_append, List.length_map, length_idxsOf x A, List.count_cons]
      split <;> simp_all <;> omega

/-- **The bands at a letter**, by band, side and place: `(i, true, k)` when the letter is the place `k` of the first
end of the band `i`, `(i, false, k)` of its second end. -/
def bandTags (x : ℕ × ℕ) : List (List (ℕ × ℕ) × List (ℕ × ℕ)) → ℕ → List (ℕ × Bool × ℕ)
  | [], _ => []
  | (A, B) :: P, i => (idxsOf x A).map (fun k => (i, true, k)) ++ (idxsOf x B).map (fun k => (i, false, k)) ++
      bandTags x P (i + 1)

theorem length_bandTags (x : ℕ × ℕ) : ∀ (P : List (List (ℕ × ℕ) × List (ℕ × ℕ))) (i : ℕ),
    (bandTags x P i).length = (P.flatMap fun p => p.1 ++ p.2).count x
  | [], _ => rfl
  | (A, B) :: P, i => by
      simp only [bandTags, List.length_append, List.length_map, length_idxsOf, length_bandTags x P,
        List.flatMap_cons, List.count_append]

theorem mem_bandTags (x : ℕ × ℕ) : ∀ (P : List (List (ℕ × ℕ) × List (ℕ × ℕ))) (i₀ i k : ℕ) (b : Bool)
    (A B : List (ℕ × ℕ)), P[i]? = some (A, B) → (if b then A else B)[k]? = some x →
    (i₀ + i, b, k) ∈ bandTags x P i₀
  | [], _, _, _, _, _, _, h, _ => by simp at h
  | (A', B') :: P, i₀, i, k, b, A, B, h, hk => by
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [bandTags, List.mem_append, List.mem_map, Nat.add_zero]
          cases b with
          | true => exact Or.inl (Or.inl ⟨k, (mem_idxsOf x _ k).mpr hk, rfl⟩)
          | false => exact Or.inl (Or.inr ⟨k, (mem_idxsOf x _ k).mpr hk, rfl⟩)
      | succ i =>
          rw [List.getElem?_cons_succ] at h
          have := mem_bandTags x P (i₀ + 1) i k b A B h hk
          simp only [bandTags, List.mem_append]
          right
          rwa [show i₀ + (i + 1) = i₀ + 1 + i by omega]

/-- Three members of a list of at most two are not all different. -/
theorem two_of_three_eq {β : Type} {l : List β} (hl : l.length ≤ 2) {a b c : β} (ha : a ∈ l) (hb : b ∈ l)
    (hc : c ∈ l) : a = b ∨ a = c ∨ b = c := by
  match l, hl with
  | [], _ => simp at ha
  | [u], _ =>
      simp only [List.mem_singleton] at ha hb hc
      subst ha hb; exact Or.inl rfl
  | [u, u'], _ =>
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha hb hc
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp

end Tags

/-! ## The degree of a letter -/

section Degree

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {sm : Fin R₀.letters → Bool} {d : ℕ} {code : RT.Perms ↪ Fin d}
  {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature}
  {ws : WordProgram} {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {ρ : H} {c : CExpr R₀.signature} {y : List (Fin d)}

/-- Whether a dart is a band. -/
def chainDartBand (dt : ChainDart) : Bool :=
  match dt.2.1.1 with
  | some (.band _ _) => true
  | _ => false

/-- The band, side and place of a dart along a band. -/
def chainDartTag (dt : ChainDart) : Option (ℕ × Bool × ℕ) :=
  match dt.2.1 with
  | (some (.band i k), b) => some (i, b, k)
  | _ => none

theorem chainDartTag_mem {v : ℕ × ℕ} {dt : ChainDart} (h : chainDartOK sm X ws letterCup passes tabTurns c dt)
    (hv : dt.1 = v) (hb : chainDartBand dt = true) :
    ∃ t ∈ bandTags v (compPairs ws c 0) 0, chainDartTag dt = some t := by
  obtain ⟨x, ⟨_ | ⟨i, k⟩ | ⟨o, j⟩ | o, _ | _⟩, z⟩ := dt <;> simp [chainDartBand] at hb
  · obtain ⟨Tl, Sr, hi, hT, hS⟩ := h
    subst hv
    exact ⟨_, by simpa using mem_bandTags x _ 0 i k false Tl Sr hi (by simpa using hS), rfl⟩
  · obtain ⟨Tl, Sr, hi, hT, hS⟩ := h
    subst hv
    exact ⟨_, by simpa using mem_bandTags x _ 0 i k true Tl Sr hi (by simpa using hT), rfl⟩

theorem same_of_tag {dt dt' : ChainDart} (h : chainDartOK sm X ws letterCup passes tabTurns c dt)
    (h' : chainDartOK sm X ws letterCup passes tabTurns c dt') (hv : dt.1 = dt'.1) {t : ℕ × Bool × ℕ}
    (ht : chainDartTag dt = some t) (ht' : chainDartTag dt' = some t) :
    Same Prod.fst (fun dt => dt.2.2) (chainDartW T code act inProgram outP X ws ρ c y) dt dt' := by
  obtain ⟨x, ⟨st, b⟩, z⟩ := dt
  obtain ⟨x', ⟨st', b'⟩, z'⟩ := dt'
  simp only at hv
  subst hv
  rcases st with _ | ⟨i, k⟩ | ⟨o, j⟩ | o <;> simp [chainDartTag] at ht
  rcases st' with _ | ⟨i', k'⟩ | ⟨o', j'⟩ | o' <;> simp [chainDartTag] at ht'
  have e := ht.trans ht'.symm
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  refine ⟨rfl, ?_, rfl⟩
  cases b with
  | true =>
      obtain ⟨Tl, Sr, hi, hT, hS⟩ := h
      obtain ⟨Tl', Sr', hi', hT', hS'⟩ := h'
      rw [hi] at hi'
      simp only [Option.some.injEq, Prod.mk.injEq] at hi'
      obtain ⟨rfl, rfl⟩ := hi'
      rw [hS] at hS'
      exact Option.some.inj hS'
  | false =>
      obtain ⟨Tl, Sr, hi, hT, hS⟩ := h
      obtain ⟨Tl', Sr', hi', hT', hS'⟩ := h'
      rw [hi] at hi'
      simp only [Option.some.injEq, Prod.mk.injEq] at hi'
      obtain ⟨rfl, rfl⟩ := hi'
      rw [hT] at hT'
      exact Option.some.inj hT'

theorem chainDartTag_of_band {dt : ChainDart} (h : chainDartBand dt = false) : chainDartTag dt = none := by
  obtain ⟨x, ⟨_ | ⟨i, k⟩ | ⟨o, j⟩ | o, _ | _⟩, z⟩ := dt <;> first | rfl | simp [chainDartBand] at h

theorem chainDartBand_of_tag {dt : ChainDart} (h : chainDartTag dt = none) : chainDartBand dt = false := by
  obtain ⟨x, ⟨_ | ⟨i, k⟩ | ⟨o, j⟩ | o, _ | _⟩, z⟩ := dt <;> first | rfl | exact absurd h (by simp [chainDartTag])

/-- **A letter whose darts inside its leaf agree and exist only where it has one port has at most two darts to other
letters**, up to darts with the same ends and moves. -/
theorem dart_degree_two {v : ℕ × ℕ}
    (hint : ∀ d₁ d₂, chainDartOK sm X ws letterCup passes tabTurns c d₁ →
      chainDartOK sm X ws letterCup passes tabTurns c d₂ → chainDartBand d₁ = false → chainDartBand d₂ = false →
      d₁.1 = v → d₂.1 = v → d₁.2.2 ≠ v → d₂.2.2 ≠ v →
        Same Prod.fst (fun dt => dt.2.2) (chainDartW T code act inProgram outP X ws ρ c y) d₁ d₂)
    (hone : ∀ dt, chainDartOK sm X ws letterCup passes tabTurns c dt → chainDartBand dt = false → dt.1 = v →
      dt.2.2 ≠ v → (bandPortList ws c 0).count v ≤ 1)
    (htwo : (bandPortList ws c 0).count v ≤ 2) :
    ∀ d₁ d₂ d₃, chainDartOK sm X ws letterCup passes tabTurns c d₁ →
      chainDartOK sm X ws letterCup passes tabTurns c d₂ → chainDartOK sm X ws letterCup passes tabTurns c d₃ →
      d₁.1 = v → d₂.1 = v → d₃.1 = v → d₁.2.2 ≠ v → d₂.2.2 ≠ v → d₃.2.2 ≠ v →
        Same Prod.fst (fun dt => dt.2.2) (chainDartW T code act inProgram outP X ws ρ c y) d₁ d₂ ∨
        Same Prod.fst (fun dt => dt.2.2) (chainDartW T code act inProgram outP X ws ρ c y) d₁ d₃ ∨
        Same Prod.fst (fun dt => dt.2.2) (chainDartW T code act inProgram outP X ws ρ c y) d₂ d₃ := by
  intro d₁ d₂ d₃ h₁ h₂ h₃ s₁ s₂ s₃ t₁ t₂ t₃
  classical
  let I : Prop := ∃ dt, chainDartOK sm X ws letterCup passes tabTurns c dt ∧ chainDartBand dt = false ∧ dt.1 = v ∧
    dt.2.2 ≠ v
  let TL : List (Option (ℕ × Bool × ℕ)) := (bandTags v (compPairs ws c 0) 0).map some ++ (if I then [none] else [])
  have hF : ((compPairs ws c 0).flatMap fun p => p.1 ++ p.2).count v ≤ (bandPortList ws c 0).count v := by
    simp only [bandPortList, List.count_append]; omega
  have hlen : TL.length ≤ 2 := by
    simp only [TL, List.length_append, List.length_map, length_bandTags]
    split
    · rename_i hI
      obtain ⟨dt, h, hb, hv, ht⟩ := hI
      have := hone dt h hb hv ht
      simp; omega
    · simp; omega
  have hmem : ∀ dt, chainDartOK sm X ws letterCup passes tabTurns c dt → dt.1 = v → dt.2.2 ≠ v →
      chainDartTag dt ∈ TL := by
    intro dt h hv ht
    cases hb : chainDartBand dt with
    | true =>
        obtain ⟨t, htm, hte⟩ := chainDartTag_mem h hv hb
        rw [hte]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨t, htm, rfl⟩)
    | false =>
        rw [chainDartTag_of_band hb]
        exact List.mem_append_right _ (by rw [if_pos ⟨dt, h, hb, hv, ht⟩]; exact List.mem_singleton_self _)
  have key : ∀ dt dt', chainDartOK sm X ws letterCup passes tabTurns c dt →
      chainDartOK sm X ws letterCup passes tabTurns c dt' → dt.1 = v → dt'.1 = v → dt.2.2 ≠ v → dt'.2.2 ≠ v →
      chainDartTag dt = chainDartTag dt' →
        Same Prod.fst (fun dt => dt.2.2) (chainDartW T code act inProgram outP X ws ρ c y) dt dt' := by
    intro dt dt' h h' hv hv' ht ht' he
    cases hte : chainDartTag dt with
    | some t => exact same_of_tag h h' (hv.trans hv'.symm) hte (he ▸ hte)
    | none =>
        exact hint dt dt' h h' (chainDartBand_of_tag hte) (chainDartBand_of_tag (he ▸ hte)) hv hv' ht ht'
  rcases two_of_three_eq hlen (hmem d₁ h₁ s₁ t₁) (hmem d₂ h₂ s₂ t₂) (hmem d₃ h₃ s₃ t₃) with e | e | e
  · exact Or.inl (key d₁ d₂ h₁ h₂ s₁ s₂ t₁ t₂ e)
  · exact Or.inr (Or.inl (key d₁ d₃ h₁ h₃ s₁ s₃ t₁ t₃ e))
  · exact Or.inr (Or.inr (key d₂ d₃ h₂ h₃ s₂ s₃ t₂ t₃ e))

/-- **A letter with one port and no dart inside its leaf has at most one dart to other letters**, up to darts with
the same ends and moves. -/
theorem dart_degree_one {v : ℕ × ℕ}
    (hnone : ∀ dt, chainDartOK sm X ws letterCup passes tabTurns c dt → chainDartBand dt = false → dt.1 = v →
      dt.2.2 ≠ v → False)
    (hle : (bandPortList ws c 0).count v ≤ 1) :
    ∀ d₁ d₂, chainDartOK sm X ws letterCup passes tabTurns c d₁ → chainDartOK sm X ws letterCup passes tabTurns c d₂ →
      d₁.1 = v → d₂.1 = v → d₁.2.2 ≠ v → d₂.2.2 ≠ v →
        Same Prod.fst (fun dt => dt.2.2) (chainDartW T code act inProgram outP X ws ρ c y) d₁ d₂ := by
  intro d₁ d₂ h₁ h₂ s₁ s₂ t₁ t₂
  have hF : ((compPairs ws c 0).flatMap fun p => p.1 ++ p.2).count v ≤ (bandPortList ws c 0).count v := by
    simp only [bandPortList, List.count_append]; omega
  have hband : ∀ dt, chainDartOK sm X ws letterCup passes tabTurns c dt → dt.1 = v → dt.2.2 ≠ v →
      chainDartBand dt = true := by
    intro dt h hv ht
    cases hb : chainDartBand dt with
    | true => rfl
    | false => exact (hnone dt h hb hv ht).elim
  obtain ⟨u₁, hu₁, e₁⟩ := chainDartTag_mem h₁ s₁ (hband d₁ h₁ s₁ t₁)
  obtain ⟨u₂, hu₂, e₂⟩ := chainDartTag_mem h₂ s₂ (hband d₂ h₂ s₂ t₂)
  have hlen : (bandTags v (compPairs ws c 0) 0).length ≤ 1 := by rw [length_bandTags]; omega
  have : u₁ = u₂ := by
    match hl : bandTags v (compPairs ws c 0) 0, hlen with
    | [], _ => rw [hl] at hu₁; simp at hu₁
    | [w], _ =>
        rw [hl, List.mem_singleton] at hu₁ hu₂
        rw [hu₁, hu₂]
  subst this
  exact same_of_tag h₁ h₂ (s₁.trans s₂.symm) e₁ e₂

end Degree

/-- The kind of a dart: a band, a crossing, a reader or a share step. -/
def chainDartKind (dt : ChainDart) : ℕ :=
  match dt.2.1.1 with
  | some (.band _ _) => 0
  | some (.cross _ _) => 1
  | some (.read _) => 2
  | none => 3

theorem chainDartKind_of_band {dt : ChainDart} (h : chainDartBand dt = false) :
    chainDartKind dt = 1 ∨ chainDartKind dt = 2 ∨ chainDartKind dt = 3 := by
  obtain ⟨x, ⟨_ | ⟨i, k⟩ | ⟨o, j⟩ | o, _ | _⟩, z⟩ := dt <;> simp_all [chainDartBand, chainDartKind]

section Kit

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {B : KitBlocks X} {V : KitBanks B}

set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (𝐑) (𝐱)) ((plusCore X (𝐑) (𝐱)).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail (plusIslandTableI X B V)
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐭𝐭" => privTabTurns (plusTrLabel X (𝐑)) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐩𝐬" => privPasses X (𝐑) (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐨𝐤" => chainDartOK (plusSm X (𝐑) (𝐱)) (𝐗) ws (𝐜𝐮) (𝐩𝐬) (𝐭𝐭) c

variable (rail : Letter → Bool) (ws : WordProgram)

/-- **A table of the private expression continues each letter of its source at one place.** -/
theorem privPasses_inj {l : ℕ} {s t : ℕ × Bool} {j j' : ℕ} (h : privPasses X (𝐑) (coreLeafL (𝐤)) ws l s t j)
    (h' : privPasses X (𝐑) (coreLeafL (𝐤)) ws l s t j')
    (he : tableCont ws s (portWordAt ws s).length j = tableCont ws s (portWordAt ws s).length j') : j = j' := by
  rcases h with ⟨rfl, hj0, hc⟩ | ⟨hl, -, hc⟩ <;> rcases h' with ⟨hl', hj0', hc'⟩ | ⟨hl', -, hc'⟩
  · omega
  · rw [coreLeafL_trLabel] at hl'; exact absurd hl' Bool.false_ne_true
  · subst hl'; rw [coreLeafL_trLabel] at hl; exact absurd hl Bool.false_ne_true
  · omega

variable {rail ws}
variable (hrail : ∀ a, rail a = true → plusSm X (𝐑) (𝐱) (plusLo X (𝐑) (𝐱) a) = true)
  (c : CExpr (plusRD X (𝐑) (𝐱)).signature) {E : Σ u v, OExpr (plusRD X (𝐑) (𝐱)).signature u v} {ps : List ℕ}
  (hE : CExpr.expandVars (𝐗) ws c = some (E, ps))

include hE in
/-- A crossing out of a letter is at the table of its leaf. -/
theorem kind1_leaf {dt : ChainDart} (h : 𝐨𝐤 dt) (hk : chainDartKind dt = 1) :
    ∃ l s t, (dt.1.1, CExpr.table l s t) ∈ leavesFrom c 0 ∧ (l = plusTrLabel X (𝐑) ∨ coreLeafL (𝐤) l = true) := by
  obtain ⟨x, ⟨_ | ⟨i, k⟩ | ⟨o, j⟩ | o, _ | _⟩, z⟩ := dt <;> simp [chainDartKind] at hk
  · obtain ⟨l, s, t, hm, -, hp, rfl, rfl⟩ := h
    refine ⟨l, s, t, hm, ?_⟩
    rcases hp with ⟨hl, -⟩ | ⟨hl, -⟩
    · exact Or.inl hl
    · exact Or.inr hl
  · obtain ⟨l, s, t, hm, -, hp, rfl, rfl⟩ := h
    refine ⟨l, s, t, hm, ?_⟩
    rcases hp with ⟨hl, -⟩ | ⟨hl, -⟩
    · exact Or.inl hl
    · exact Or.inr hl

/-- A reader dart out of a letter is at the reader of its leaf. -/
theorem kind2_leaf {dt : ChainDart} (h : 𝐨𝐤 dt) (hk : chainDartKind dt = 2) :
    ∃ a, (dt.1.1, CExpr.read a) ∈ leavesFrom c 0 ∨ (dt.1.1, CExpr.select [a]) ∈ leavesFrom c 0 := by
  obtain ⟨x, ⟨_ | ⟨i, k⟩ | ⟨o, j⟩ | o, _ | _⟩, z⟩ := dt <;> simp [chainDartKind] at hk
  · obtain ⟨⟨a, ha⟩, rfl, rfl⟩ := h
    refine ⟨a, ?_⟩
    rcases ha with ha | ha
    · exact Or.inl ha
    · exact Or.inr (freeSelects_mem_leaves c 0 ha)
  · obtain ⟨⟨a, ha⟩, rfl, rfl⟩ := h
    refine ⟨a, ?_⟩
    rcases ha with ha | ha
    · exact Or.inl ha
    · exact Or.inr (freeSelects_mem_leaves c 0 ha)

include hrail hE in
/-- **A share step out of a letter to another letter is at a strip of its leaf**, to its mate. -/
theorem kind3_leaf {dt : ChainDart} (h : 𝐨𝐤 dt) (hk : chainDartKind dt = 3) (hne : dt.2.2 ≠ dt.1) :
    ∃ l s t p p', (dt.1.1, CExpr.table l s t) ∈ leavesFrom c 0 ∧ coreStripL (𝐤) l = true ∧
      dt.1 = (dt.1.1, (portWordAt ws s).length + p) ∧ dt.2.2 = (dt.1.1, (portWordAt ws s).length + p') ∧
      ((p < ((portWordAt ws t).length - (portWordAt ws s).length) / 2 ∧
        p' = ((portWordAt ws t).length - (portWordAt ws s).length) / 2 + (portWordAt ws s).length +
          (((portWordAt ws t).length - (portWordAt ws s).length) / 2 - 1 - p)) ∨
      (p' < ((portWordAt ws t).length - (portWordAt ws s).length) / 2 ∧
        p = ((portWordAt ws t).length - (portWordAt ws s).length) / 2 + (portWordAt ws s).length +
          (((portWordAt ws t).length - (portWordAt ws s).length) / 2 - 1 - p'))) := by
  obtain ⟨x, ⟨_ | ⟨i, k⟩ | ⟨o, j⟩ | o, b⟩, z⟩ := dt <;> simp [chainDartKind] at hk
  obtain ⟨k, h1, h2, hu1, hu2⟩ := h
  rcases turnLetters_share c 0 0 (privTurnsIn_kit rail ws hrail c c 0 0 hE fun _ h => h) x z k h1 h2 hu1 hu2 with
    e | ⟨o', l, s, t, p, p', q, hm, hp, hp', rfl, rfl⟩
  · exact absurd e.symm hne
  have hpp : p ≠ p' := fun e => hne (by rw [e])
  obtain ⟨hstr, hrel⟩ := privTabTurns_pair hp hp' hpp
  exact ⟨l, s, t, p, p', hm, hstr, rfl, rfl, hrel⟩

theorem crossDart_spec {x z : ℕ × ℕ} {o j : ℕ} {b : Bool} (h : 𝐨𝐤 (x, (some (.cross o j), b), z)) :
    ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom c 0 ∧ j < (portWordAt ws t).length ∧ 𝐩𝐬 l s t j ∧
      (b = true → x = (o, tableCont ws s (portWordAt ws s).length j) ∧ z = (o, (portWordAt ws s).length + j)) ∧
      (b = false → x = (o, (portWordAt ws s).length + j) ∧ z = (o, tableCont ws s (portWordAt ws s).length j)) := by
  cases b with
  | true =>
      obtain ⟨l, s, t, hm, hj, hp, hx, hz⟩ := h
      exact ⟨l, s, t, hm, hj, hp, fun _ => ⟨hx, hz⟩, fun h => absurd h (by decide)⟩
  | false =>
      obtain ⟨l, s, t, hm, hj, hp, hz, hx⟩ := h
      exact ⟨l, s, t, hm, hj, hp, fun h => absurd h (by decide), fun _ => ⟨hx, hz⟩⟩

theorem readDart_spec {x z : ℕ × ℕ} {o : ℕ} {b : Bool} (h : 𝐨𝐤 (x, (some (.read o), b), z)) :
    (b = true → x = (o, 1) ∧ z = (o, 0)) ∧ (b = false → x = (o, 0) ∧ z = (o, 1)) := by
  cases b with
  | true =>
      obtain ⟨-, hx, hz⟩ := h
      exact ⟨fun _ => ⟨hx, hz⟩, fun h => absurd h (by decide)⟩
  | false =>
      obtain ⟨-, hz, hx⟩ := h
      exact ⟨fun h => absurd h (by decide), fun _ => ⟨hx, hz⟩⟩

include hrail hE in
/-- **The darts of a letter inside its leaf agree.** -/
theorem privInternal_same {v : ℕ × ℕ} {d₁ d₂ : ChainDart} (h₁ : 𝐨𝐤 d₁) (h₂ : 𝐨𝐤 d₂) (b₁ : chainDartBand d₁ = false)
    (b₂ : chainDartBand d₂ = false) (s₁ : d₁.1 = v) (s₂ : d₂.1 = v) (t₁ : d₁.2.2 ≠ v) (t₂ : d₂.2.2 ≠ v) {Hh : Type}
    [Group Hh] {Tt : LiftedLetters (plusTDatum X (𝐑) (𝐱)) (plusRD X (𝐑) (𝐱)).letters Hh} {dd : ℕ}
    {code : (plusTDatum X (𝐑) (𝐱)).Perms ↪ Fin dd} {act : Hh → (plusTDatum X (𝐑) (𝐱)).Perms →
      (plusTDatum X (𝐑) (𝐱)).Perms} {inProgram outP : CExpr (plusRD X (𝐑) (𝐱)).signature → Hh} {ρ : Hh}
    {y : List (Fin dd)} :
    Same Prod.fst (fun dt => dt.2.2) (chainDartW Tt code act inProgram outP (𝐗) ws ρ c y) d₁ d₂ := by
  have hcl := privCross_kit rail ws c hE
  rcases chainDartKind_of_band b₁ with k₁ | k₁ | k₁ <;> rcases chainDartKind_of_band b₂ with k₂ | k₂ | k₂
  · -- two crossings
    obtain ⟨x, ⟨_ | ⟨i, k⟩ | ⟨o, j⟩ | o, b⟩, z⟩ := d₁ <;> simp [chainDartKind] at k₁
    obtain ⟨x', ⟨_ | ⟨i', k'⟩ | ⟨o', j'⟩ | o', b'⟩, z'⟩ := d₂ <;> simp [chainDartKind] at k₂
    simp only at s₁ s₂ t₁ t₂
    subst s₁ s₂
    obtain ⟨l, s, t, hm, hj, hp, H⟩ := crossDart_spec c h₁
    obtain ⟨l', s', t', hm', hj', hp', H'⟩ := crossDart_spec c h₂
    have hsame : ∀ {o₁ : ℕ}, o₁ = o → (o₁, CExpr.table l' s' t') ∈ leavesFrom c 0 → l' = l ∧ s' = s ∧ t' = t := by
      intro o₁ ho hm₁
      rw [ho] at hm₁
      have := leaf_unique hm₁ hm; simp only [CExpr.table.injEq] at this; exact this
    cases b <;> cases b'
    · obtain ⟨hx, hz⟩ := H.2 rfl
      obtain ⟨hx', hz'⟩ := H'.2 rfl
      rw [hx] at hx'
      simp only [Prod.mk.injEq] at hx'
      obtain ⟨rfl, e⟩ := hx'
      obtain ⟨rfl, rfl, rfl⟩ := hsame rfl hm'
      obtain rfl : j' = j := by omega
      exact ⟨rfl, hz.trans hz'.symm, rfl⟩
    · obtain ⟨hx, -⟩ := H.2 rfl
      obtain ⟨hx', -⟩ := H'.1 rfl
      rw [hx] at hx'
      simp only [Prod.mk.injEq] at hx'
      obtain ⟨rfl, e⟩ := hx'
      obtain ⟨rfl, rfl, rfl⟩ := hsame rfl hm'
      have := (hcl _ _ _ _ _ hm' hj' hp').1
      omega
    · obtain ⟨hx, -⟩ := H.1 rfl
      obtain ⟨hx', -⟩ := H'.2 rfl
      rw [hx] at hx'
      simp only [Prod.mk.injEq] at hx'
      obtain ⟨rfl, e⟩ := hx'
      obtain ⟨rfl, rfl, rfl⟩ := hsame rfl hm'
      have := (hcl _ _ _ _ _ hm hj hp).1
      omega
    · obtain ⟨hx, hz⟩ := H.1 rfl
      obtain ⟨hx', hz'⟩ := H'.1 rfl
      rw [hx] at hx'
      simp only [Prod.mk.injEq] at hx'
      obtain ⟨rfl, e⟩ := hx'
      obtain ⟨rfl, rfl, rfl⟩ := hsame rfl hm'
      obtain rfl := privPasses_inj ws hp' hp e.symm
      exact ⟨rfl, hz.trans hz'.symm, rfl⟩
  · -- a crossing and a reader
    obtain ⟨l, s, t, hm, -⟩ := kind1_leaf c hE h₁ k₁
    obtain ⟨a, ha | ha⟩ := kind2_leaf c h₂ k₂ <;> rw [s₂, ← s₁] at ha <;> cases leaf_unique hm ha
  · -- a crossing and a share step
    obtain ⟨l, s, t, hm, hl⟩ := kind1_leaf c hE h₁ k₁
    obtain ⟨l', s', t', p, p', hm', hstr, -⟩ := kind3_leaf hrail c hE h₂ k₂ (by rw [s₂]; exact t₂)
    rw [s₂, ← s₁] at hm'
    have := leaf_unique hm hm'
    simp only [CExpr.table.injEq] at this
    obtain ⟨rfl, -, -⟩ := this
    rcases hl with rfl | hl
    · exact absurd rfl (plusStripL_ne_trLabel X _ hstr)
    · rw [coreStrip_leaf_false hstr] at hl; exact absurd hl Bool.false_ne_true
  · -- a reader and a crossing
    obtain ⟨l, s, t, hm, -⟩ := kind1_leaf c hE h₂ k₂
    obtain ⟨a, ha | ha⟩ := kind2_leaf c h₁ k₁ <;> rw [s₁, ← s₂] at ha <;> cases leaf_unique hm ha
  · -- two readers
    obtain ⟨x, ⟨_ | ⟨i, k⟩ | ⟨o, j⟩ | o, b⟩, z⟩ := d₁ <;> simp [chainDartKind] at k₁
    obtain ⟨x', ⟨_ | ⟨i', k'⟩ | ⟨o', j'⟩ | o', b'⟩, z'⟩ := d₂ <;> simp [chainDartKind] at k₂
    simp only at s₁ s₂ t₁ t₂
    subst s₁ s₂
    have H := readDart_spec c h₁
    have H' := readDart_spec c h₂
    cases b <;> cases b'
    · obtain ⟨hx, hz⟩ := H.2 rfl
      obtain ⟨hx', hz'⟩ := H'.2 rfl
      rw [hx] at hx'
      simp only [Prod.mk.injEq] at hx'
      obtain ⟨rfl, -⟩ := hx'
      exact ⟨rfl, hz.trans hz'.symm, rfl⟩
    · obtain ⟨hx, -⟩ := H.2 rfl
      obtain ⟨hx', -⟩ := H'.1 rfl
      rw [hx] at hx'
      simp at hx'
    · obtain ⟨hx, -⟩ := H.1 rfl
      obtain ⟨hx', -⟩ := H'.2 rfl
      rw [hx] at hx'
      simp at hx'
    · obtain ⟨hx, hz⟩ := H.1 rfl
      obtain ⟨hx', hz'⟩ := H'.1 rfl
      rw [hx] at hx'
      simp only [Prod.mk.injEq] at hx'
      obtain ⟨rfl, -⟩ := hx'
      exact ⟨rfl, hz.trans hz'.symm, rfl⟩
  · -- a reader and a share step
    obtain ⟨l', s', t', p, p', hm', -⟩ := kind3_leaf hrail c hE h₂ k₂ (by rw [s₂]; exact t₂)
    obtain ⟨a, ha | ha⟩ := kind2_leaf c h₁ k₁ <;> rw [s₁, ← s₂] at ha <;> cases leaf_unique hm' ha
  · -- a share step and a crossing
    obtain ⟨l, s, t, hm, hl⟩ := kind1_leaf c hE h₂ k₂
    obtain ⟨l', s', t', p, p', hm', hstr, -⟩ := kind3_leaf hrail c hE h₁ k₁ (by rw [s₁]; exact t₁)
    rw [s₁, ← s₂] at hm'
    have := leaf_unique hm hm'
    simp only [CExpr.table.injEq] at this
    obtain ⟨rfl, -, -⟩ := this
    rcases hl with rfl | hl
    · exact absurd rfl (plusStripL_ne_trLabel X _ hstr)
    · rw [coreStrip_leaf_false hstr] at hl; exact absurd hl Bool.false_ne_true
  · -- a share step and a reader
    obtain ⟨l', s', t', p, p', hm', -⟩ := kind3_leaf hrail c hE h₁ k₁ (by rw [s₁]; exact t₁)
    obtain ⟨a, ha | ha⟩ := kind2_leaf c h₂ k₂ <;> rw [s₂, ← s₁] at ha <;> cases leaf_unique hm' ha
  · -- two share steps
    obtain ⟨l, s, t, p, p₁, hm, -, hv, hz, hrel⟩ := kind3_leaf hrail c hE h₁ k₁ (by rw [s₁]; exact t₁)
    obtain ⟨l', s', t', p', p₂, hm', -, hv', hz', hrel'⟩ := kind3_leaf hrail c hE h₂ k₂ (by rw [s₂]; exact t₂)
    rw [s₂, ← s₁] at hm' hv' hz'
    have := leaf_unique hm hm'
    simp only [CExpr.table.injEq] at this
    obtain ⟨rfl, rfl, rfl⟩ := this
    have hp : p' = p := by
      have := hv.symm.trans hv'
      simp only [Prod.mk.injEq] at this; omega
    subst hp
    have hpz : p₂ = p₁ := by omega
    subst hpz
    obtain ⟨x, ⟨_ | ⟨i, k⟩ | ⟨o, j⟩ | o, _ | _⟩, z⟩ := d₁ <;> simp [chainDartKind] at k₁ <;>
    obtain ⟨x', ⟨_ | ⟨i', k'⟩ | ⟨o', j'⟩ | o', _ | _⟩, z'⟩ := d₂ <;> simp [chainDartKind] at k₂ <;>
    exact ⟨s₁.trans s₂.symm, hz.trans hz'.symm, rfl⟩

include hrail hE in
/-- **A letter with a dart inside its leaf has one port.** -/
theorem privInternal_one {v : ℕ × ℕ} {dt : ChainDart} (h : 𝐨𝐤 dt) (b : chainDartBand dt = false) (hv : dt.1 = v)
    (ht : dt.2.2 ≠ v) : (bandPortList ws c 0).count v ≤ 1 := by
  rcases chainDartKind_of_band b with k | k | k
  · obtain ⟨l, s, t, hm, -⟩ := kind1_leaf c hE h k
    rw [hv] at hm
    rw [count_portList_leaf c 0 hm v rfl]
    exact count_leafPorts_le_one (Or.inl ⟨l, s, t, rfl⟩) _ v
  · obtain ⟨a, hm | hm⟩ := kind2_leaf c h k <;> rw [hv] at hm <;> rw [count_portList_leaf c 0 hm v rfl]
    · exact count_leafPorts_le_one (Or.inr (Or.inl ⟨a, rfl⟩)) _ v
    · exact count_leafPorts_le_one (Or.inr (Or.inr (Or.inl ⟨[a], rfl⟩))) _ v
  · obtain ⟨l, s, t, p, p', hm, -⟩ := kind3_leaf hrail c hE h k (by rw [hv]; exact ht)
    rw [hv] at hm
    rw [count_portList_leaf c 0 hm v rfl]
    exact count_leafPorts_le_one (Or.inl ⟨l, s, t, rfl⟩) _ v

include hrail hE in
/-- **Every letter of the private expression at the kit has at most two darts to other letters**, up to darts with the
same ends and moves (the hypothesis `hdeg` of `chainTransportS_eq`). -/
theorem privDegree_kit (v : ℕ × ℕ) {Hh : Type} [Group Hh]
    {Tt : LiftedLetters (plusTDatum X (𝐑) (𝐱)) (plusRD X (𝐑) (𝐱)).letters Hh} {dd : ℕ}
    {code : (plusTDatum X (𝐑) (𝐱)).Perms ↪ Fin dd} {act : Hh → (plusTDatum X (𝐑) (𝐱)).Perms →
      (plusTDatum X (𝐑) (𝐱)).Perms} {inProgram outP : CExpr (plusRD X (𝐑) (𝐱)).signature → Hh} {ρ : Hh}
    {y : List (Fin dd)} :
    ∀ d₁ d₂ d₃, 𝐨𝐤 d₁ → 𝐨𝐤 d₂ → 𝐨𝐤 d₃ → d₁.1 = v → d₂.1 = v → d₃.1 = v → d₁.2.2 ≠ v → d₂.2.2 ≠ v → d₃.2.2 ≠ v →
      Same Prod.fst (fun dt => dt.2.2) (chainDartW Tt code act inProgram outP (𝐗) ws ρ c y) d₁ d₂ ∨
      Same Prod.fst (fun dt => dt.2.2) (chainDartW Tt code act inProgram outP (𝐗) ws ρ c y) d₁ d₃ ∨
      Same Prod.fst (fun dt => dt.2.2) (chainDartW Tt code act inProgram outP (𝐗) ws ρ c y) d₂ d₃ :=
  dart_degree_two (fun _ _ h₁ h₂ b₁ b₂ s₁ s₂ t₁ t₂ => privInternal_same hrail c hE h₁ h₂ b₁ b₂ s₁ s₂ t₁ t₂)
    (fun _ h b hv ht => privInternal_one hrail c hE h b hv ht) (count_portList_le_two c v)

include hrail hE in
/-- **A letter of an occurrence of the private expression at the kit has at most one dart to other letters**, up to
darts with the same ends and moves (the hypothesis `hbase` of `chainTransportS_eq`). -/
theorem privBase_kit {e : ℕ × ℕ} {k : Fin (plusRD X (𝐑) (𝐱)).signature.coupons}
    (he : (e.1, CExpr.occ k) ∈ leavesFrom c 0) {Hh : Type} [Group Hh]
    {Tt : LiftedLetters (plusTDatum X (𝐑) (𝐱)) (plusRD X (𝐑) (𝐱)).letters Hh} {dd : ℕ}
    {code : (plusTDatum X (𝐑) (𝐱)).Perms ↪ Fin dd} {act : Hh → (plusTDatum X (𝐑) (𝐱)).Perms →
      (plusTDatum X (𝐑) (𝐱)).Perms} {inProgram outP : CExpr (plusRD X (𝐑) (𝐱)).signature → Hh} {ρ : Hh}
    {y : List (Fin dd)} :
    ∀ d₁ d₂, 𝐨𝐤 d₁ → 𝐨𝐤 d₂ → d₁.1 = e → d₂.1 = e → d₁.2.2 ≠ e → d₂.2.2 ≠ e →
      Same Prod.fst (fun dt => dt.2.2) (chainDartW Tt code act inProgram outP (𝐗) ws ρ c y) d₁ d₂ := by
  refine dart_degree_one (fun dt h b hv ht => ?_) ?_
  · rcases chainDartKind_of_band b with kk | kk | kk
    · obtain ⟨l, s, t, hm, -⟩ := kind1_leaf c hE h kk
      rw [hv] at hm
      cases leaf_unique hm he
    · obtain ⟨a, hm | hm⟩ := kind2_leaf c h kk <;> rw [hv] at hm <;> cases leaf_unique hm he
    · obtain ⟨l, s, t, p, p', hm, -⟩ := kind3_leaf hrail c hE h kk (by rw [hv]; exact ht)
      rw [hv] at hm
      cases leaf_unique hm he
  · rw [count_portList_leaf c 0 he e rfl]
    exact count_leafPorts_le_one (Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))) _ e

include hrail hE in
/-- **Chains with share steps of the private expression at the kit carry one move** (Lemma 14.47): two chains
with share steps from a letter reached from a letter of an occurrence to a letter `z` have the same move. -/
theorem privChainTransportS_eq {e : ℕ × ℕ} {k : Fin (plusRD X (𝐑) (𝐱)).signature.coupons}
    (he : (e.1, CExpr.occ k) ∈ leavesFrom c 0) {Hh : Type} [Group Hh]
    (Tt : LiftedLetters (plusTDatum X (𝐑) (𝐱)) (plusRD X (𝐑) (𝐱)).letters Hh) {dd : ℕ}
    (code : (plusTDatum X (𝐑) (𝐱)).Perms ↪ Fin dd) (act : Hh → (plusTDatum X (𝐑) (𝐱)).Perms →
      (plusTDatum X (𝐑) (𝐱)).Perms) (inProgram outP : CExpr (plusRD X (𝐑) (𝐱)).signature → Hh) (ρ : Hh)
    (y : List (Fin dd)) {x z : ℕ × ℕ} {s₀ : List (Option FlowStep × Bool)}
    (hx : LetterChainS (plusSm X (𝐑) (𝐱)) (𝐗) ws (𝐜𝐮) (𝐩𝐬) (𝐭𝐭) c e s₀ x) {s s' : List (Option FlowStep × Bool)}
    (hs : LetterChainS (plusSm X (𝐑) (𝐱)) (𝐗) ws (𝐜𝐮) (𝐩𝐬) (𝐭𝐭) c x s z)
    (hs' : LetterChainS (plusSm X (𝐑) (𝐱)) (𝐗) ws (𝐜𝐮) (𝐩𝐬) (𝐭𝐭) c x s' z) :
    chainTransportS Tt code act inProgram outP (𝐗) ws ρ c y s = chainTransportS Tt code act inProgram outP (𝐗) ws ρ c y s' :=
  chainTransportS_eq (fun o l s t j hm hj hp => (privCross_kit rail ws c hE o l s t j hm hj hp).1) e
    (fun v _ _ => privDegree_kit hrail c hE v) (privBase_kit hrail c hE he) hx hs hs'

end Kit

section PlusTables

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

/-- **Every table of `D⁺` is at the transport label** (the hypothesis `htr` of `crossCorr_append`). -/
theorem plusTables_trLabel (ws : WordProgram) (c : CExpr (plusRD X R ex).signature)
    {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (E, ps)) :
    ∀ o l s t, (o, CExpr.table l s t) ∈ leavesFrom c 0 → l = plusTrLabel X R := by
  intro o l s t hm
  obtain ⟨e, he⟩ := table_entry_of_leaf c 0 hE hm
  exact (plusTableT_cases X R ex (show plusTableT X R ex l _ _ = some e from he)).1

end PlusTables

end SymPlGH.Paper.Section14Record

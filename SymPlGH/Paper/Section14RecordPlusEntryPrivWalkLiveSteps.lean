module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveShare

/-!
# Chains of letters of two expressions matched off their sites (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

Two expressions match structurally (`SMatch`) when the second is the first with some subterms, its sites, replaced by
subterms with as many letters at their source and at their target, the words of the ports agreeing elsewhere
(`PortsEq`). A letter of a leaf off the sites corresponds to the letter at the same place of the corresponding leaf
(`SiteCorr`). Off the sites the letters of the targets and of the sources keep their places (`runTgt_corr`,
`runSrc_corr`), so the two ends of a band at a composite off the sites are the two ends of a band of the second
expression (`band_corr`), and a crossing and a reader off the sites are a crossing and a reader of the second
(`stepJoins_corr`). Hence a chain of letters of the first expression through letters off its sites is a chain of
letters of the second through the corresponding letters (`LetterChainIn`, `letterChainIn_corr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Match

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (ws ws' : WordProgram)

/-- **The words of the ports of an expression agree in two word programs.** -/
def PortsEq : CExpr R₀.signature → Prop
  | .table _ s t => portWordAt ws' s = portWordAt ws s ∧ portWordAt ws' t = portWordAt ws t
  | .identity q => portWordAt ws' q = portWordAt ws q
  | .cup q => portWordAt ws' q = portWordAt ws q
  | .cap q => portWordAt ws' q = portWordAt ws q
  | .comp f g => PortsEq f ∧ PortsEq g
  | .tensor f g => PortsEq f ∧ PortsEq g
  | _ => True

/-- **Two expressions matched off their sites**: the same subterm with the same words of its ports, a composite or a
tensor product of matched arms, or a site with as many letters at its source and at its target. -/
inductive SMatch : CExpr R₀.signature → CExpr R₀.signature → Prop
  | same {c : CExpr R₀.signature} : PortsEq ws ws' c → SMatch c c
  | comp {f g f' g' : CExpr R₀.signature} : SMatch f f' → SMatch g g' → SMatch (.comp f g) (.comp f' g')
  | tensor {f g f' g' : CExpr R₀.signature} : SMatch f f' → SMatch g g' → SMatch (.tensor f g) (.tensor f' g')
  | site {e e' : CExpr R₀.signature} : (runSrc ws' e' 0).length = (runSrc ws e 0).length →
      (runTgt ws' e' 0).length = (runTgt ws e 0).length → SMatch e e'

/-- **Corresponding letters off the sites**: the letter `(p, k)` of the leaf `p` of the first expression, numbered
from `o`, and the letter `(p', k)` of the leaf at the same place of the second, numbered from `o'`. -/
inductive SiteCorr : CExpr R₀.signature → CExpr R₀.signature → ℕ → ℕ → ℕ × ℕ → ℕ × ℕ → Prop
  | same {c : CExpr R₀.signature} {o o' p k : ℕ} : PortsEq ws ws' c → o ≤ p → p < o + leafCount c →
      SiteCorr c c o o' (p, k) (p - o + o', k)
  | compL {f g f' g' : CExpr R₀.signature} {o o' : ℕ} {x x' : ℕ × ℕ} : SMatch ws ws' f f' → SMatch ws ws' g g' →
      SiteCorr f f' o o' x x' → SiteCorr (.comp f g) (.comp f' g') o o' x x'
  | compR {f g f' g' : CExpr R₀.signature} {o o' : ℕ} {x x' : ℕ × ℕ} : SMatch ws ws' f f' → SMatch ws ws' g g' →
      SiteCorr g g' (o + leafCount f) (o' + leafCount f') x x' → SiteCorr (.comp f g) (.comp f' g') o o' x x'
  | tensorL {f g f' g' : CExpr R₀.signature} {o o' : ℕ} {x x' : ℕ × ℕ} : SMatch ws ws' f f' → SMatch ws ws' g g' →
      SiteCorr f f' o o' x x' → SiteCorr (.tensor f g) (.tensor f' g') o o' x x'
  | tensorR {f g f' g' : CExpr R₀.signature} {o o' : ℕ} {x x' : ℕ × ℕ} : SMatch ws ws' f f' → SMatch ws ws' g g' →
      SiteCorr g g' (o + leafCount f) (o' + leafCount f') x x' → SiteCorr (.tensor f g) (.tensor f' g') o o' x x'

variable {ws ws'}

theorem SiteCorr.range {c c' : CExpr R₀.signature} {o o' : ℕ} {x x' : ℕ × ℕ} (h : SiteCorr ws ws' c c' o o' x x') :
    o ≤ x.1 ∧ x.1 < o + leafCount c ∧ o' ≤ x'.1 ∧ x'.1 < o' + leafCount c' ∧ x'.2 = x.2 := by
  induction h with
  | same _ h1 h2 => exact ⟨h1, h2, by omega, by simp; omega, rfl⟩
  | compL _ _ _ ih => simp only [leafCount]; omega
  | compR _ _ _ ih => simp only [leafCount]; omega
  | tensorL _ _ _ ih => simp only [leafCount]; omega
  | tensorR _ _ _ ih => simp only [leafCount]; omega

/-- The shift of the letters of the leaves numbered from `o` to those numbered from `o'`. -/
def corrRun (o o' : ℕ) (x : (ℕ × ℕ) × Bool) : (ℕ × ℕ) × Bool := ((x.1.1 - o + o', x.1.2), x.2)

theorem map_shiftRun_congr {l : List ((ℕ × ℕ) × Bool)} {o o' a b : ℕ} (hab : o ≤ a)
    (h : ∀ x ∈ l, a ≤ x.1.1) : l.map (corrRun (a) (a - o + o')) = l.map (corrRun o o') := by
  refine List.map_congr_left fun x hx => ?_
  have := h x hx
  simp only [corrRun, Prod.mk.injEq, and_true]
  omega

theorem runTgt_portsShift : ∀ (c : CExpr R₀.signature) (o o' : ℕ), PortsEq ws ws' c →
    runTgt ws' c o' = (runTgt ws c o).map (corrRun o o')
  | .occ k, o, o', _ => by simp [runTgt, corrRun]
  | .read _, o, o', _ => by simp [runTgt, corrRun]
  | .select ls, o, o', _ => by simp [runTgt, corrRun]
  | .table l s t, o, o', h => by simp [runTgt, corrRun, h.1, h.2]
  | .identity q, o, o', h => by
      have h' : portWordAt ws' q = portWordAt ws q := h
      simp [runTgt, lettersAt, corrRun, h', Function.comp_def]
  | .cup q, o, o', h => by
      have h' : portWordAt ws' q = portWordAt ws q := h
      simp [runTgt, lettersAt, corrRun, h', List.map_reverse, List.map_map, Function.comp_def]
  | .cap q, o, o', _ => by simp [runTgt]
  | .comp f g, o, o', h => by
      simp only [runTgt]
      rw [runTgt_portsShift g (o + leafCount f) (o' + leafCount f) h.2]
      refine List.map_congr_left fun x hx => ?_
      have := (runTgt_range ws g _ x hx).1
      simp only [corrRun, Prod.mk.injEq, and_true]
      omega
  | .tensor f g, o, o', h => by
      simp only [runTgt, List.map_append]
      rw [runTgt_portsShift f o o' h.1, runTgt_portsShift g (o + leafCount f) (o' + leafCount f) h.2]
      congr 1
      refine List.map_congr_left fun x hx => ?_
      have := (runTgt_range ws g _ x hx).1
      simp only [corrRun, Prod.mk.injEq, and_true]
      omega

theorem runSrc_portsShift : ∀ (c : CExpr R₀.signature) (o o' : ℕ), PortsEq ws ws' c →
    runSrc ws' c o' = (runSrc ws c o).map (corrRun o o')
  | .occ k, o, o', _ => by simp [runSrc, lettersAt, corrRun]
  | .read _, o, o', _ => by simp [runSrc, lettersAt, corrRun]
  | .select ls, o, o', _ => by simp [runSrc, lettersAt, corrRun]
  | .table l s t, o, o', h => by simp [runSrc, lettersAt, corrRun, h.1]
  | .identity q, o, o', h => by
      have h' : portWordAt ws' q = portWordAt ws q := h
      simp [runSrc, lettersAt, corrRun, h', Function.comp_def]
  | .cup q, o, o', _ => by simp [runSrc]
  | .cap q, o, o', h => by
      have h' : portWordAt ws' q = portWordAt ws q := h
      simp [runSrc, lettersAt, corrRun, h', List.map_reverse, List.map_map, Function.comp_def]
  | .comp f g, o, o', h => runSrc_portsShift f o o' h.1
  | .tensor f g, o, o', h => by
      simp only [runSrc, List.map_append]
      rw [runSrc_portsShift f o o' h.1, runSrc_portsShift g (o + leafCount f) (o' + leafCount f) h.2]
      congr 1
      refine List.map_congr_left fun x hx => ?_
      have := (runSrc_range ws g _ x hx).1
      simp only [corrRun, Prod.mk.injEq, and_true]
      omega

theorem portsEq_refl : ∀ c : CExpr R₀.signature, PortsEq ws ws c
  | .table _ _ _ => ⟨rfl, rfl⟩
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .comp f g => ⟨portsEq_refl f, portsEq_refl g⟩
  | .tensor f g => ⟨portsEq_refl f, portsEq_refl g⟩
  | .occ _ => trivial
  | .read _ => trivial
  | .select _ => trivial

theorem length_runTgt_any (c : CExpr R₀.signature) (o o₂ : ℕ) : (runTgt ws c o).length = (runTgt ws c o₂).length := by
  rw [runTgt_portsShift (ws' := ws) c o₂ o (portsEq_refl c), List.length_map]

theorem length_runSrc_any (c : CExpr R₀.signature) (o o₂ : ℕ) : (runSrc ws c o).length = (runSrc ws c o₂).length := by
  rw [runSrc_portsShift (ws' := ws) c o₂ o (portsEq_refl c), List.length_map]

theorem length_runTgt_smatch {c c' : CExpr R₀.signature} (h : SMatch ws ws' c c') :
    ∀ o o', (runTgt ws' c' o').length = (runTgt ws c o).length ∧ (runSrc ws' c' o').length = (runSrc ws c o).length :=
        by
  induction h with
  | same hs =>
      intro o o'
      rw [runTgt_portsShift _ o o' hs, runSrc_portsShift _ o o' hs]
      simp
  | comp _ _ ihf ihg =>
      intro o o'
      exact ⟨(ihg _ _).1, (ihf _ _).2⟩
  | tensor _ _ ihf ihg =>
      intro o o'
      simp only [runTgt, runSrc, List.length_append]
      rw [(ihf o o').1, (ihg (o + leafCount _) (o' + leafCount _)).1, (ihf o o').2,
        (ihg (o + leafCount _) (o' + leafCount _)).2]
      exact ⟨rfl, rfl⟩
  | site h1 h2 =>
      intro o o'
      rw [length_runTgt_any _ o 0, length_runTgt_any _ o' 0, length_runSrc_any _ o 0, length_runSrc_any _ o' 0]
      exact ⟨h2, h1⟩

/-- The shift of a letter of the leaves numbered from `o` to those numbered from `o'`. -/
def corrShift (o o' : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := (x.1 - o + o', x.2)

theorem compPairs_range : ∀ (c : CExpr R₀.signature) (o : ℕ) (p : List (ℕ × ℕ) × List (ℕ × ℕ)),
    p ∈ compPairs ws c o → ∀ x ∈ p.1 ++ p.2, o ≤ x.1 ∧ x.1 < o + leafCount c
  | .comp f g, o, p, hp, x, hx => by
      simp only [compPairs, List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | hp | hp
      · simp only [List.mem_append, List.mem_map] at hx
        rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
        · have := runTgt_range ws f o y hy
          simp only [leafCount]; omega
        · have := runSrc_range ws g _ y hy
          simp only [leafCount]; omega
      · have := compPairs_range f o p hp x hx
        simp only [leafCount]; omega
      · have := compPairs_range g _ p hp x hx
        simp only [leafCount]; omega
  | .tensor f g, o, p, hp, x, hx => by
      simp only [compPairs, List.mem_append] at hp
      rcases hp with hp | hp
      · have := compPairs_range f o p hp x hx
        simp only [leafCount]; omega
      · have := compPairs_range g _ p hp x hx
        simp only [leafCount]; omega
  | .occ _, _, _, hp, _, _ | .read _, _, _, hp, _, _ | .select _, _, _, hp, _, _ | .table _ _ _, _, _, hp, _, _
  | .identity _, _, _, hp, _, _ | .cup _, _, _, hp, _, _ | .cap _, _, _, hp, _, _ => by simp [compPairs] at hp

theorem map_fst_shiftRun (o o' : ℕ) (l : List ((ℕ × ℕ) × Bool)) :
    (l.map (corrRun o o')).map Prod.fst = (l.map Prod.fst).map (corrShift o o') := by
  simp [List.map_map, Function.comp_def, corrRun, corrShift]

theorem compPairs_shift : ∀ (c : CExpr R₀.signature) (o o' : ℕ), PortsEq ws ws' c →
    compPairs ws' c o' = (compPairs ws c o).map fun p => (p.1.map (corrShift o o'), p.2.map (corrShift o o'))
  | .comp f g, o, o', h => by
      have hgs : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, o + leafCount f ≤ x.1) →
          l.map (corrShift (o + leafCount f) (o' + leafCount f)) = l.map (corrShift o o') := fun l hl =>
        List.map_congr_left fun x hx => by
          have := hl x hx
          simp only [corrShift, Prod.mk.injEq, and_true]
          omega
      simp only [compPairs, List.map_cons, List.map_append]
      rw [runTgt_portsShift f o o' h.1, runSrc_portsShift g (o + leafCount f) (o' + leafCount f) h.2,
        compPairs_shift f o o' h.1, compPairs_shift g (o + leafCount f) (o' + leafCount f) h.2,
        map_fst_shiftRun, map_fst_shiftRun, hgs _ (fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact (runSrc_range ws g _ y hy).1)]
      congr 2
      refine List.map_congr_left fun p hp => ?_
      rw [hgs _ (fun x hx => (compPairs_range g _ p hp x (List.mem_append_left _ hx)).1),
        hgs _ (fun x hx => (compPairs_range g _ p hp x (List.mem_append_right _ hx)).1)]
  | .tensor f g, o, o', h => by
      have hgs : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, o + leafCount f ≤ x.1) →
          l.map (corrShift (o + leafCount f) (o' + leafCount f)) = l.map (corrShift o o') := fun l hl =>
        List.map_congr_left fun x hx => by
          have := hl x hx
          simp only [corrShift, Prod.mk.injEq, and_true]
          omega
      simp only [compPairs, List.map_append]
      rw [compPairs_shift f o o' h.1, compPairs_shift g (o + leafCount f) (o' + leafCount f) h.2]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      rw [hgs _ (fun x hx => (compPairs_range g _ p hp x (List.mem_append_left _ hx)).1),
        hgs _ (fun x hx => (compPairs_range g _ p hp x (List.mem_append_right _ hx)).1)]
  | .occ _, _, _, _ | .read _, _, _, _ | .select _, _, _, _ | .table _ _ _, _, _, _
  | .identity _, _, _, _ | .cup _, _, _, _ | .cap _, _, _, _ => by simp [compPairs]

/-- **Off the sites the letters of the target keep their places.** -/
theorem runTgt_corr {c c' : CExpr R₀.signature} {o o' : ℕ} {x x' : ℕ × ℕ} (h : SiteCorr ws ws' c c' o o' x x') :
    ∀ k : ℕ, ((runTgt ws c o).map Prod.fst)[k]? = some x → ((runTgt ws' c' o').map Prod.fst)[k]? = some x' := by
  induction h with
  | same hs h1 h2 =>
      intro k hk
      rw [runTgt_portsShift _ _ _ hs, map_fst_shiftRun, List.getElem?_map, hk]
      rfl
  | @compL f g f' g' o o' x x' _ _ hx ih =>
      intro k hk
      simp only [runTgt] at hk
      have hm := List.mem_of_getElem? hk
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      have := (runTgt_range ws g _ y hy).1
      have := hx.range
      omega
  | compR _ _ _ ih => exact ih
  | @tensorL f g f' g' o o' x x' hf _ hx ih =>
      intro k hk
      simp only [runTgt, List.map_append] at hk ⊢
      by_cases hkl : k < ((runTgt ws f o).map Prod.fst).length
      · rw [List.getElem?_append_left hkl] at hk
        have hkl' : k < ((runTgt ws' f' o').map Prod.fst).length := by
          rw [List.length_map, (length_runTgt_smatch hf o o').1]; simpa using hkl
        rw [List.getElem?_append_left hkl']
        exact ih k hk
      · rw [List.getElem?_append_right (by omega)] at hk
        have hm := List.mem_of_getElem? hk
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
        have := (runTgt_range ws g _ y hy).1
        have := hx.range
        omega
  | @tensorR f g f' g' o o' x x' hf _ hx ih =>
      intro k hk
      simp only [runTgt, List.map_append] at hk ⊢
      by_cases hkl : k < ((runTgt ws f o).map Prod.fst).length
      · rw [List.getElem?_append_left hkl] at hk
        have hm := List.mem_of_getElem? hk
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
        have := (runTgt_range ws f o y hy).2
        have := hx.range
        omega
      · rw [List.getElem?_append_right (by omega)] at hk
        have hl : ((runTgt ws' f' o').map Prod.fst).length = ((runTgt ws f o).map Prod.fst).length := by
          rw [List.length_map, List.length_map, (length_runTgt_smatch hf o o').1]
        rw [List.getElem?_append_right (by omega), hl]
        exact ih _ hk

/-- **Off the sites the letters of the source keep their places.** -/
theorem runSrc_corr {c c' : CExpr R₀.signature} {o o' : ℕ} {x x' : ℕ × ℕ} (h : SiteCorr ws ws' c c' o o' x x') :
    ∀ k : ℕ, ((runSrc ws c o).map Prod.fst)[k]? = some x → ((runSrc ws' c' o').map Prod.fst)[k]? = some x' := by
  induction h with
  | same hs h1 h2 =>
      intro k hk
      rw [runSrc_portsShift _ _ _ hs, map_fst_shiftRun, List.getElem?_map, hk]
      rfl
  | compL _ _ _ ih => exact ih
  | @compR f g f' g' o o' x x' _ _ hx ih =>
      intro k hk
      simp only [runSrc] at hk
      have hm := List.mem_of_getElem? hk
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      have := (runSrc_range ws f _ y hy).2
      have := hx.range
      omega
  | @tensorL f g f' g' o o' x x' hf _ hx ih =>
      intro k hk
      simp only [runSrc, List.map_append] at hk ⊢
      by_cases hkl : k < ((runSrc ws f o).map Prod.fst).length
      · rw [List.getElem?_append_left hkl] at hk
        have hkl' : k < ((runSrc ws' f' o').map Prod.fst).length := by
          rw [List.length_map, (length_runTgt_smatch hf o o').2]; simpa using hkl
        rw [List.getElem?_append_left hkl']
        exact ih k hk
      · rw [List.getElem?_append_right (by omega)] at hk
        have hm := List.mem_of_getElem? hk
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
        have := (runSrc_range ws g _ y hy).1
        have := hx.range
        omega
  | @tensorR f g f' g' o o' x x' hf _ hx ih =>
      intro k hk
      simp only [runSrc, List.map_append] at hk ⊢
      by_cases hkl : k < ((runSrc ws f o).map Prod.fst).length
      · rw [List.getElem?_append_left hkl] at hk
        have hm := List.mem_of_getElem? hk
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
        have := (runSrc_range ws f o y hy).2
        have := hx.range
        omega
      · rw [List.getElem?_append_right (by omega)] at hk
        have hl : ((runSrc ws' f' o').map Prod.fst).length = ((runSrc ws f o).map Prod.fst).length := by
          rw [List.length_map, List.length_map, (length_runTgt_smatch hf o o').2]
        rw [List.getElem?_append_right (by omega), hl]
        exact ih _ hk

theorem SiteCorr.self_shift {c c' : CExpr R₀.signature} {o o' : ℕ} {y y' : ℕ × ℕ} (h : SiteCorr ws ws' c c' o o' y y') :
    c' = c → y' = corrShift o o' y := by
  induction h with
  | same _ _ _ => intro _; rfl
  | compL _ _ _ ih =>
      intro he
      injection he with e1 e2
      exact ih e1
  | @compR f g f' g' o o' x x' _ _ hx ih =>
      intro he
      injection he with e1 e2
      subst e1
      rw [ih e2]
      have := hx.range
      simp only [corrShift, Prod.mk.injEq, and_true]
      omega
  | tensorL _ _ _ ih =>
      intro he
      injection he with e1 e2
      exact ih e1
  | @tensorR f g f' g' o o' x x' _ _ hx ih =>
      intro he
      injection he with e1 e2
      subst e1
      rw [ih e2]
      have := hx.range
      simp only [corrShift, Prod.mk.injEq, and_true]
      omega

/-- A corresponding letter of the second arm of a composite corresponds in the second arms. -/
theorem SiteCorr.descendR {f g f' g' : CExpr R₀.signature} {o o' : ℕ} {y y' : ℕ × ℕ} (hf : SMatch ws ws' f f')
    (hcomp : (∀ c c' : CExpr R₀.signature, c = .comp f g → c' = .comp f' g' → SiteCorr ws ws' c c' o o' y y') ∨
      (∀ c c' : CExpr R₀.signature, c = .tensor f g → c' = .tensor f' g' → SiteCorr ws ws' c c' o o' y y'))
    (hy : o + leafCount f ≤ y.1) : SiteCorr ws ws' g g' (o + leafCount f) (o' + leafCount f') y y' := by
  have key : ∀ {c c' : CExpr R₀.signature}, SiteCorr ws ws' c c' o o' y y' →
      ((c = .comp f g ∧ c' = .comp f' g') ∨ (c = .tensor f g ∧ c' = .tensor f' g')) →
      SiteCorr ws ws' g g' (o + leafCount f) (o' + leafCount f') y y' := by
    intro c c' h hcc
    cases h with
    | @same _ _ _ p k hs h1 h2 =>
        rcases hcc with ⟨rfl, he⟩ | ⟨rfl, he⟩
        · injection he with e1 e2
          subst e1; subst e2
          have := SiteCorr.same (ws := ws) (ws' := ws') (o' := o' + leafCount f) (k := k) hs.2 hy
            (by simp only [leafCount] at h2; omega)
          convert this using 2
          omega
        · injection he with e1 e2
          subst e1; subst e2
          have := SiteCorr.same (ws := ws) (ws' := ws') (o' := o' + leafCount f) (k := k) hs.2 hy
            (by simp only [leafCount] at h2; omega)
          convert this using 2
          omega
    | compL _ _ hx =>
        rcases hcc with ⟨he, -⟩ | ⟨he, -⟩
        · injection he with e1 e2
          subst e1
          have := hx.range
          omega
        · cases he
    | compR _ _ hx =>
        rcases hcc with ⟨he, he'⟩ | ⟨he, -⟩
        · injection he with e1 e2
          injection he' with e3 e4
          subst e1; subst e2; subst e3; subst e4
          exact hx
        · cases he
    | tensorL _ _ hx =>
        rcases hcc with ⟨he, -⟩ | ⟨he, -⟩
        · cases he
        · injection he with e1 e2
          subst e1
          have := hx.range
          omega
    | tensorR _ _ hx =>
        rcases hcc with ⟨he, -⟩ | ⟨he, he'⟩
        · cases he
        · injection he with e1 e2
          injection he' with e3 e4
          subst e1; subst e2; subst e3; subst e4
          exact hx
  rcases hcomp with h | h
  · exact key (h _ _ rfl rfl) (Or.inl ⟨rfl, rfl⟩)
  · exact key (h _ _ rfl rfl) (Or.inr ⟨rfl, rfl⟩)

/-- A corresponding letter of the first arm of a composite corresponds in the first arms. -/
theorem SiteCorr.descendL {f g f' g' : CExpr R₀.signature} {o o' : ℕ} {y y' : ℕ × ℕ}
    (hcomp : (∀ c c' : CExpr R₀.signature, c = .comp f g → c' = .comp f' g' → SiteCorr ws ws' c c' o o' y y') ∨
      (∀ c c' : CExpr R₀.signature, c = .tensor f g → c' = .tensor f' g' → SiteCorr ws ws' c c' o o' y y'))
    (hy : y.1 < o + leafCount f) : SiteCorr ws ws' f f' o o' y y' := by
  have key : ∀ {c c' : CExpr R₀.signature}, SiteCorr ws ws' c c' o o' y y' →
      ((c = .comp f g ∧ c' = .comp f' g') ∨ (c = .tensor f g ∧ c' = .tensor f' g')) →
      SiteCorr ws ws' f f' o o' y y' := by
    intro c c' h hcc
    cases h with
    | @same _ _ _ p k hs h1 h2 =>
        rcases hcc with ⟨rfl, he⟩ | ⟨rfl, he⟩
        · injection he with e1 e2
          subst e1; subst e2
          exact SiteCorr.same hs.1 h1 hy
        · injection he with e1 e2
          subst e1; subst e2
          exact SiteCorr.same hs.1 h1 hy
    | compL _ _ hx =>
        rcases hcc with ⟨he, he'⟩ | ⟨he, -⟩
        · injection he with e1 e2
          injection he' with e3 e4
          subst e1; subst e2; subst e3; subst e4
          exact hx
        · cases he
    | compR _ _ hx =>
        rcases hcc with ⟨he, -⟩ | ⟨he, -⟩
        · injection he with e1 e2
          subst e1
          have := hx.range
          omega
        · cases he
    | tensorL _ _ hx =>
        rcases hcc with ⟨he, -⟩ | ⟨he, he'⟩
        · cases he
        · injection he with e1 e2
          injection he' with e3 e4
          subst e1; subst e2; subst e3; subst e4
          exact hx
    | tensorR _ _ hx =>
        rcases hcc with ⟨he, -⟩ | ⟨he, -⟩
        · cases he
        · injection he with e1 e2
          subst e1
          have := hx.range
          omega
  rcases hcomp with h | h
  · exact key (h _ _ rfl rfl) (Or.inl ⟨rfl, rfl⟩)
  · exact key (h _ _ rfl rfl) (Or.inr ⟨rfl, rfl⟩)

/-- **The two ends of a band off the sites are the two ends of a band of the second expression.** -/
theorem band_corr {c c' : CExpr R₀.signature} {o o' : ℕ} {x x' : ℕ × ℕ} (hx : SiteCorr ws ws' c c' o o' x x') :
    ∀ {y y' : ℕ × ℕ}, SiteCorr ws ws' c c' o o' y y' → ∀ (i : ℕ) (Tl Sr : List (ℕ × ℕ)) (k : ℕ),
      (compPairs ws c o)[i]? = some (Tl, Sr) → Tl[k]? = some x → Sr[k]? = some y →
      ∃ (i' : ℕ) (Tl' Sr' : List (ℕ × ℕ)), (compPairs ws' c' o')[i']? = some (Tl', Sr') ∧ Tl'[k]? = some x' ∧
        Sr'[k]? = some y' := by
  induction hx with
  | @same c o o' p k hs h1 h2 =>
      intro y y' hy i Tl Sr k' hi hT hS
      refine ⟨i, Tl.map (corrShift o o'), Sr.map (corrShift o o'), ?_, ?_, ?_⟩
      · rw [compPairs_shift c o o' hs, List.getElem?_map, hi]
        rfl
      · rw [List.getElem?_map, hT]
        rfl
      · rw [List.getElem?_map, hS, hy.self_shift rfl]
        rfl
  | @compL f g f' g' o o' x x' hf hg hxf ih =>
      intro y y' hy i Tl Sr k hi hT hS
      have hxr := hxf.range
      simp only [compPairs] at hi
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          have hym := List.mem_of_getElem? hS
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hym
          have hyr := (runSrc_range ws g _ z hz).1
          have hyg := SiteCorr.descendR hf (Or.inl fun _ _ h1 h2 => by subst h1; subst h2; exact hy) hyr
          exact ⟨0, _, _, rfl, runTgt_corr hxf k hT, runSrc_corr hyg k hS⟩
      | succ i =>
          rw [List.getElem?_cons_succ] at hi
          by_cases hil : i < (compPairs ws f o).length
          · rw [List.getElem?_append_left hil] at hi
            have hyr : y.1 < o + leafCount f :=
              (compPairs_range f o _ (List.mem_of_getElem? hi) y
                (List.mem_append_right _ (List.mem_of_getElem? hS))).2
            have hyf := SiteCorr.descendL (Or.inl fun _ _ h1 h2 => by subst h1; subst h2; exact hy) hyr
            obtain ⟨i', Tl', Sr', h1, h2, h3⟩ := ih hyf i Tl Sr k hi hT hS
            refine ⟨i' + 1, Tl', Sr', ?_, h2, h3⟩
            simp only [compPairs, List.getElem?_cons_succ]
            rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]
            exact h1
          · rw [List.getElem?_append_right (by omega)] at hi
            have := (compPairs_range g _ _ (List.mem_of_getElem? hi) x
              (List.mem_append_left _ (List.mem_of_getElem? hT))).1
            omega
  | @compR f g f' g' o o' x x' hf hg hxg ih =>
      intro y y' hy i Tl Sr k hi hT hS
      have hxr := hxg.range
      simp only [compPairs] at hi
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          have hxm := List.mem_of_getElem? hT
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hxm
          have := (runTgt_range ws f _ z hz).2
          omega
      | succ i =>
          rw [List.getElem?_cons_succ] at hi
          by_cases hil : i < (compPairs ws f o).length
          · rw [List.getElem?_append_left hil] at hi
            have := (compPairs_range f o _ (List.mem_of_getElem? hi) x
              (List.mem_append_left _ (List.mem_of_getElem? hT))).2
            omega
          · rw [List.getElem?_append_right (by omega)] at hi
            have hyr : o + leafCount f ≤ y.1 :=
              (compPairs_range g _ _ (List.mem_of_getElem? hi) y
                (List.mem_append_right _ (List.mem_of_getElem? hS))).1
            have hyg := SiteCorr.descendR hf (Or.inl fun _ _ h1 h2 => by subst h1; subst h2; exact hy) hyr
            obtain ⟨i', Tl', Sr', h1, h2, h3⟩ := ih hyg _ Tl Sr k hi hT hS
            refine ⟨i' + 1 + (compPairs ws' f' o').length, Tl', Sr', ?_, h2, h3⟩
            simp only [compPairs]
            rw [show i' + 1 + (compPairs ws' f' o').length = ((compPairs ws' f' o').length + i') + 1 by omega,
              List.getElem?_cons_succ, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
            exact h1
  | @tensorL f g f' g' o o' x x' hf hg hxf ih =>
      intro y y' hy i Tl Sr k hi hT hS
      have hxr := hxf.range
      simp only [compPairs] at hi
      by_cases hil : i < (compPairs ws f o).length
      · rw [List.getElem?_append_left hil] at hi
        have hyr : y.1 < o + leafCount f :=
          (compPairs_range f o _ (List.mem_of_getElem? hi) y
            (List.mem_append_right _ (List.mem_of_getElem? hS))).2
        have hyf := SiteCorr.descendL (Or.inr fun _ _ h1 h2 => by subst h1; subst h2; exact hy) hyr
        obtain ⟨i', Tl', Sr', h1, h2, h3⟩ := ih hyf i Tl Sr k hi hT hS
        refine ⟨i', Tl', Sr', ?_, h2, h3⟩
        simp only [compPairs]
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]
        exact h1
      · rw [List.getElem?_append_right (by omega)] at hi
        have := (compPairs_range g _ _ (List.mem_of_getElem? hi) x
          (List.mem_append_left _ (List.mem_of_getElem? hT))).1
        omega
  | @tensorR f g f' g' o o' x x' hf hg hxg ih =>
      intro y y' hy i Tl Sr k hi hT hS
      have hxr := hxg.range
      simp only [compPairs] at hi
      by_cases hil : i < (compPairs ws f o).length
      · rw [List.getElem?_append_left hil] at hi
        have := (compPairs_range f o _ (List.mem_of_getElem? hi) x
          (List.mem_append_left _ (List.mem_of_getElem? hT))).2
        omega
      · rw [List.getElem?_append_right (by omega)] at hi
        have hyr : o + leafCount f ≤ y.1 :=
          (compPairs_range g _ _ (List.mem_of_getElem? hi) y
            (List.mem_append_right _ (List.mem_of_getElem? hS))).1
        have hyg := SiteCorr.descendR hf (Or.inr fun _ _ h1 h2 => by subst h1; subst h2; exact hy) hyr
        obtain ⟨i', Tl', Sr', h1, h2, h3⟩ := ih hyg _ Tl Sr k hi hT hS
        refine ⟨(compPairs ws' f' o').length + i', Tl', Sr', ?_, h2, h3⟩
        simp only [compPairs]
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        exact h1

theorem leavesFrom_offShift : ∀ (c : CExpr R₀.signature) (o o' : ℕ),
    leavesFrom c o' = (leavesFrom c o).map fun e => (e.1 - o + o', e.2)
  | .comp f g, o, o' => by
      simp only [leavesFrom, List.map_append]
      rw [leavesFrom_offShift f o o', leavesFrom_offShift g (o + leafCount f) (o' + leafCount f)]
      congr 1
      refine List.map_congr_left fun e he => ?_
      have := (leavesFrom_fst_bounds g _ he).1
      simp only [Prod.mk.injEq, and_true]
      omega
  | .tensor f g, o, o' => by
      simp only [leavesFrom, List.map_append]
      rw [leavesFrom_offShift f o o', leavesFrom_offShift g (o + leafCount f) (o' + leafCount f)]
      congr 1
      refine List.map_congr_left fun e he => ?_
      have := (leavesFrom_fst_bounds g _ he).1
      simp only [Prod.mk.injEq, and_true]
      omega
  | .occ _, _, _ | .read _, _, _ | .select _, _, _ | .table _ _ _, _, _ | .identity _, _, _ | .cup _, _, _
  | .cap _, _, _ => by simp [leavesFrom]

theorem portsEq_of_mem_leaves : ∀ (c : CExpr R₀.signature) (o : ℕ) {e : ℕ × CExpr R₀.signature},
    PortsEq ws ws' c → e ∈ leavesFrom c o → PortsEq ws ws' e.2
  | .comp f g, o, e, h, he => by
      rcases List.mem_append.mp he with he | he
      · exact portsEq_of_mem_leaves f o h.1 he
      · exact portsEq_of_mem_leaves g _ h.2 he
  | .tensor f g, o, e, h, he => by
      rcases List.mem_append.mp he with he | he
      · exact portsEq_of_mem_leaves f o h.1 he
      · exact portsEq_of_mem_leaves g _ h.2 he
  | .occ _, _, e, h, he | .read _, _, e, h, he | .select _, _, e, h, he | .table _ _ _, _, e, h, he
  | .identity _, _, e, h, he | .cup _, _, e, h, he | .cap _, _, e, h, he => by
      simp only [leavesFrom, List.mem_singleton] at he
      subst he
      exact h

/-- **The leaf of a corresponding letter is the same leaf**, with the same words of its ports. -/
theorem SiteCorr.leaf {c c' : CExpr R₀.signature} {o o' : ℕ} {x x' : ℕ × ℕ} (h : SiteCorr ws ws' c c' o o' x x') :
    ∀ d : CExpr R₀.signature, (x.1, d) ∈ leavesFrom c o → (x'.1, d) ∈ leavesFrom c' o' ∧ PortsEq ws ws' d := by
  induction h with
  | @same c o o' p k hs h1 h2 =>
      intro d hd
      refine ⟨?_, portsEq_of_mem_leaves c o hs hd⟩
      rw [leavesFrom_offShift c o o']
      exact List.mem_map.mpr ⟨_, hd, rfl⟩
  | @compL f g f' g' o o' x x' _ _ hx ih =>
      intro d hd
      have hr := hx.range
      rcases List.mem_append.mp hd with hd | hd
      · obtain ⟨h1, h2⟩ := ih d hd
        exact ⟨List.mem_append_left _ h1, h2⟩
      · have := (leavesFrom_fst_bounds g _ hd).1
        omega
  | @compR f g f' g' o o' x x' _ _ hx ih =>
      intro d hd
      have hr := hx.range
      rcases List.mem_append.mp hd with hd | hd
      · have := (leavesFrom_fst_bounds f _ hd).2
        omega
      · obtain ⟨h1, h2⟩ := ih d hd
        exact ⟨List.mem_append_right _ h1, h2⟩
  | @tensorL f g f' g' o o' x x' _ _ hx ih =>
      intro d hd
      have hr := hx.range
      rcases List.mem_append.mp hd with hd | hd
      · obtain ⟨h1, h2⟩ := ih d hd
        exact ⟨List.mem_append_left _ h1, h2⟩
      · have := (leavesFrom_fst_bounds g _ hd).1
        omega
  | @tensorR f g f' g' o o' x x' _ _ hx ih =>
      intro d hd
      have hr := hx.range
      rcases List.mem_append.mp hd with hd | hd
      · have := (leavesFrom_fst_bounds f _ hd).2
        omega
      · obtain ⟨h1, h2⟩ := ih d hd
        exact ⟨List.mem_append_right _ h1, h2⟩

/-- **Corresponding letters of one leaf are letters of one leaf.** -/
theorem SiteCorr.fst_eq {c c' : CExpr R₀.signature} {o o' : ℕ} {x x' : ℕ × ℕ} (hx : SiteCorr ws ws' c c' o o' x x') :
    ∀ {y y' : ℕ × ℕ}, SiteCorr ws ws' c c' o o' y y' → x.1 = y.1 → x'.1 = y'.1 := by
  induction hx with
  | @same c o o' p k hs h1 h2 =>
      intro y y' hy he
      rw [hy.self_shift rfl]
      simp only [corrShift]
      omega
  | @compL f g f' g' o o' x x' hf hg hxf ih =>
      intro y y' hy he
      have := hxf.range
      exact ih (SiteCorr.descendL (Or.inl fun _ _ h1 h2 => by subst h1; subst h2; exact hy) (by omega)) he
  | @compR f g f' g' o o' x x' hf hg hxg ih =>
      intro y y' hy he
      have := hxg.range
      exact ih (SiteCorr.descendR hf (Or.inl fun _ _ h1 h2 => by subst h1; subst h2; exact hy) (by omega)) he
  | @tensorL f g f' g' o o' x x' hf hg hxf ih =>
      intro y y' hy he
      have := hxf.range
      exact ih (SiteCorr.descendL (Or.inr fun _ _ h1 h2 => by subst h1; subst h2; exact hy) (by omega)) he
  | @tensorR f g f' g' o o' x x' hf hg hxg ih =>
      intro y y' hy he
      have := hxg.range
      exact ih (SiteCorr.descendR hf (Or.inr fun _ _ h1 h2 => by subst h1; subst h2; exact hy) (by omega)) he

end Match

section Steps

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {ws ws' : WordProgram}
  {passes passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}

/-- **A step of the flow between corresponding letters is a step of the flow of the second expression**, when the
crossings off the sites pass the same letters and the free selections off the sites stay free. -/
theorem stepJoins_corr {c c' : CExpr R₀.signature}
    (hcross : ∀ (o : ℕ) (l : ℕ) (s t : ℕ × Bool) (j : ℕ), (o, CExpr.table l s t) ∈ leavesFrom c 0 →
      PortsEq ws ws' (CExpr.table l s t : CExpr R₀.signature) → passes l s t j →
      passes' l s t j ∧ tableCont ws' s (portWordAt ws' s).length j = tableCont ws s (portWordAt ws s).length j)
    (hfree : ∀ (x x' : ℕ × ℕ) (a : Fin R₀.letters), SiteCorr ws ws' c c' 0 0 x x' →
      (x.1, CExpr.select [a]) ∈ freeSelects c 0 → (x'.1, CExpr.select [a]) ∈ freeSelects c' 0)
    {st : FlowStep} {x y x' y' : ℕ × ℕ} (hs : StepJoins ws passes c st x y) (hx : SiteCorr ws ws' c c' 0 0 x x')
    (hy : SiteCorr ws ws' c c' 0 0 y y') : ∃ st', StepJoins ws' passes' c' st' x' y' := by
  cases st with
  | band i k =>
      obtain ⟨Tl, Sr, hi, hT, hS⟩ := hs
      obtain ⟨i', Tl', Sr', h1, h2, h3⟩ := band_corr hx hy i Tl Sr k hi hT hS
      exact ⟨.band i' k, Tl', Sr', h1, h2, h3⟩
  | cross o j =>
      obtain ⟨l, s, t, hm, hj, hp, rfl, rfl⟩ := hs
      obtain ⟨hm', hpe⟩ := hy.leaf _ hm
      have hpe' : portWordAt ws' s = portWordAt ws s ∧ portWordAt ws' t = portWordAt ws t := hpe
      obtain ⟨hp', hc⟩ := hcross o l s t j hm hpe hp
      have hf := hx.fst_eq hy rfl
      have hx2 := hx.range.2.2.2.2
      have hy2 := hy.range.2.2.2.2
      refine ⟨.cross y'.1 j, l, s, t, hm', by rw [hpe'.2]; exact hj, hp', ?_, ?_⟩
      · refine Prod.ext hf ?_
        simp only [hx2, hc]
      · refine Prod.ext rfl ?_
        simp only [hy2, hpe'.1]
  | read o =>
      obtain ⟨⟨a, ha⟩, rfl, rfl⟩ := hs
      have hf := hx.fst_eq hy rfl
      have hx2 := hx.range.2.2.2.2
      have hy2 := hy.range.2.2.2.2
      refine ⟨.read y'.1, ⟨a, ?_⟩, Prod.ext hf hx2, Prod.ext rfl hy2⟩
      rcases ha with ha | ha
      · exact Or.inl (hy.leaf _ ha).1
      · exact Or.inr (hfree _ _ a hy ha)

/-- **A chain of letters of the flow through letters off the sites**, each letter `z` sent to `μ z`. -/
def LetterChainIn (Off : ℕ × ℕ → Prop) (c : CExpr R₀.signature) : ℕ × ℕ → List (FlowStep × Bool) → ℕ × ℕ → Prop
  | x, [], x' => x = x'
  | x, (st, true) :: rest, x' => ∃ z, Off z ∧ StepJoins ws passes c st x z ∧ LetterChainIn Off c z rest x'
  | x, (st, false) :: rest, x' => ∃ z, Off z ∧ StepJoins ws passes c st z x ∧ LetterChainIn Off c z rest x'

/-- **A chain of letters through letters off the sites is a chain of letters of the second expression** through the
corresponding letters. -/
theorem letterChainIn_corr {c c' : CExpr R₀.signature} (Off : ℕ × ℕ → Prop) (μ : ℕ × ℕ → ℕ × ℕ)
    (hμ : ∀ z, Off z → SiteCorr ws ws' c c' 0 0 z (μ z))
    (hcross : ∀ (o : ℕ) (l : ℕ) (s t : ℕ × Bool) (j : ℕ), (o, CExpr.table l s t) ∈ leavesFrom c 0 →
      PortsEq ws ws' (CExpr.table l s t : CExpr R₀.signature) → passes l s t j →
      passes' l s t j ∧ tableCont ws' s (portWordAt ws' s).length j = tableCont ws s (portWordAt ws s).length j)
    (hfree : ∀ (x x' : ℕ × ℕ) (a : Fin R₀.letters), SiteCorr ws ws' c c' 0 0 x x' →
      (x.1, CExpr.select [a]) ∈ freeSelects c 0 → (x'.1, CExpr.select [a]) ∈ freeSelects c' 0) :
    ∀ (s : List (FlowStep × Bool)) (x y : ℕ × ℕ), Off x → LetterChainIn (ws := ws) (passes := passes) Off c x s y →
      ∃ s' : List (FlowStep × Bool), LetterChainOK ws' passes' c' (μ x) s' (μ y)
  | [], x, y, _, h => ⟨[], by
      have e : x = y := h
      subst e
      rfl⟩
  | (st, true) :: rest, x, y, hx, h => by
      obtain ⟨z, hz, hs, hr⟩ := h
      obtain ⟨st', hst'⟩ := stepJoins_corr hcross hfree hs (hμ x hx) (hμ z hz)
      obtain ⟨s', hs'⟩ := letterChainIn_corr Off μ hμ hcross hfree rest z y hz hr
      exact ⟨(st', true) :: s', μ z, hst', hs'⟩
  | (st, false) :: rest, x, y, hx, h => by
      obtain ⟨z, hz, hs, hr⟩ := h
      obtain ⟨st', hst'⟩ := stepJoins_corr hcross hfree hs (hμ z hz) (hμ x hx)
      obtain ⟨s', hs'⟩ := letterChainIn_corr Off μ hμ hcross hfree rest z y hz hr
      exact ⟨(st', false) :: s', μ z, hst', hs'⟩

end Steps


/-! ## Starts read unsummed -/

section Starts

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (sm : Fin R₀.letters → Bool)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- The letters of the target of a leaf are at the leaf. -/
theorem fst_runTgt_leaf {e : ℕ × CExpr R₀.signature} (he : ∀ f g, e.2 ≠ .comp f g ∧ e.2 ≠ .tensor f g) {k : ℕ}
    (hk : k < (runTgt ws e.2 e.1).length) : ((runTgt ws e.2 e.1).getD k letDflt).1.1 = e.1 := by
  have hm : (runTgt ws e.2 e.1).getD k letDflt ∈ runTgt ws e.2 e.1 := by
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  have hr := runTgt_range ws e.2 e.1 _ hm
  have hl : leafCount e.2 = 1 := by
    obtain ⟨p, d⟩ := e
    cases d <;> first | rfl | exact absurd rfl (he _ _).1 | exact absurd rfl (he _ _).2
  omega

/-- **The letter of the target of a reader of an unsummed letter is read unsummed.** -/
theorem tgtUnsummed_read {c : CExpr R₀.signature} {o : ℕ} {a : Fin R₀.letters}
    (h : (o, CExpr.read a) ∈ leavesFrom c 0) (hs : sm a = false) : TgtUnsummed sm X ws c 0 (o, 1) := by
  intro e he k hk hx
  have hnc := not_comp_of_mem_leavesFrom c 0 he
  have hkl : k < (runTgt ws e.2 e.1).length := by rw [length_runTgt_out X]; exact hk
  have h1 := fst_runTgt_leaf ws (fun f g => ⟨hnc.1 f g, hnc.2 f g⟩) hkl
  rw [hx] at h1
  have heq : e = (o, CExpr.read a) := by
    obtain ⟨p, d⟩ := e
    simp only at h1
    subst h1
    rw [leaf_unique he h]
  subst heq
  simp only [outLettersC, List.length_singleton, Nat.lt_one_iff] at hk ⊢
  subst hk
  exact hs

/-- **The letters of the target of a selection of unsummed letters are read unsummed.** -/
theorem tgtUnsummed_select {c : CExpr R₀.signature} {o : ℕ} {ls : List (Fin R₀.letters)}
    (h : (o, CExpr.select ls) ∈ leavesFrom c 0) (hs : ∀ a ∈ ls, sm a = false) (j : ℕ) :
    TgtUnsummed sm X ws c 0 (o, ls.length + j) := by
  intro e he k hk hx
  have hnc := not_comp_of_mem_leavesFrom c 0 he
  have hkl : k < (runTgt ws e.2 e.1).length := by rw [length_runTgt_out X]; exact hk
  have h1 := fst_runTgt_leaf ws (fun f g => ⟨hnc.1 f g, hnc.2 f g⟩) hkl
  rw [hx] at h1
  have heq : e = (o, CExpr.select ls) := by
    obtain ⟨p, d⟩ := e
    simp only at h1
    subst h1
    rw [leaf_unique he h]
  subst heq
  exact hs _ (List.getElem_mem _)

end Starts

end SymPlGH.Paper.Section14Record

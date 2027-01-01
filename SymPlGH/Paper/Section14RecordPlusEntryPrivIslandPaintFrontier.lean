module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintTree

/-!
# The crossing nodes on the frontier of the tree of a detached node (Section 14.10, Lemma 14.47; proof of
Lemma 14.23)

Two composites on the frontier of an expression at the same first leaf are the same subterm, read at the same right
lift, with the same first composite, first variable and place of the target (`TgtIn.unique_comp`): a composite
beginning at the first leaf of a composite is the whole composite, the arms of a composite after its first arm begin
after its first leaf, and the arms of a tensor product have disjoint leaves. The tree of a detached node has an even
number of cups, and every crossing node on its frontier has its second cup at an odd place `2n + 1` of the list of the
cups (`cupPair_treeMap`): the cups of a crossing node are its first two, the equality tensors and the listed readouts
have none.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Unique

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H] {ws : WordProgram}
  {outP : CExpr R₀.signature → H}

theorem leafCount_pos' : ∀ c : CExpr R₀.signature, 0 < leafCount c
  | .comp f g => by simp only [leafCount]; have := leafCount_pos' f; omega
  | .tensor f g => by simp only [leafCount]; have := leafCount_pos' f; omega
  | .occ _ | .read _ | .select _ | .table _ _ _ | .identity _ | .cup _ | .cap _ => by simp [leafCount]

/-- **Two composites on the frontier of an expression at the same first leaf are the same subterm**, at the same
right lift, first composite, first variable and place of the target. -/
theorem TgtIn.unique_comp {c : CExpr R₀.signature} {ρ : H} {d : CExpr R₀.signature} {o i vb : ℕ} {ρd : H} {p : ℕ}
    (h : TgtIn ws outP c ρ d o i vb ρd p) :
    ∀ {d' : CExpr R₀.signature} {o' i' vb' : ℕ} {ρd' : H} {p' : ℕ}, TgtIn ws outP c ρ d' o' i' vb' ρd' p' →
      o = o' → (∃ f g, d = .comp f g) → (∃ f g, d' = .comp f g) →
      d = d' ∧ i = i' ∧ vb = vb' ∧ ρd = ρd' ∧ p = p' := by
  induction h with
  | refl =>
      intro d' o' i' vb' ρd' p' h₂ ho hd hd'
      cases h₂ with
      | refl => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | @compR f g _ _ _ _ _ _ _ _ => have := leafCount_pos' f; omega
      | tens_l _ => obtain ⟨f, g, hfg⟩ := hd; cases hfg
      | @tens_r f g _ _ _ _ _ _ _ _ => have := leafCount_pos' f; omega
  | @compR f g d ρ' o i vb ρd p h₁ ih =>
      intro d' o' i' vb' ρd' p' h₂ ho hd hd'
      cases h₂ with
      | refl =>
          have := leafCount_pos' f
          omega
      | compR h₂ =>
          obtain ⟨e1, e2, e3, e4, e5⟩ := ih h₂ (by omega) hd hd'
          exact ⟨e1, by omega, by omega, e4, e5⟩
  | @tens_l f g d ρ' o i vb ρd p h₁ ih =>
      intro d' o' i' vb' ρd' p' h₂ ho hd hd'
      cases h₂ with
      | refl => obtain ⟨f', g', hfg⟩ := hd'; cases hfg
      | tens_l h₂ => exact ih h₂ ho hd hd'
      | tens_r h₂ =>
          have := h₁.leaf_le
          have := leafCount_pos' d
          omega
  | @tens_r f g d ρ' o i vb ρd p h₁ ih =>
      intro d' o' i' vb' ρd' p' h₂ ho hd hd'
      cases h₂ with
      | refl => obtain ⟨f', g', hfg⟩ := hd'; cases hfg
      | tens_l h₂ =>
          have := h₂.leaf_le
          have := leafCount_pos' d'
          omega
      | tens_r h₂ =>
          obtain ⟨e1, e2, e3, e4, e5⟩ := ih h₂ (by omega) hd hd'
          exact ⟨e1, by omega, by omega, e4, by omega⟩

/-- **A subterm on the frontier of a composite** is the composite or on the frontier of its second arm. -/
theorem TgtIn.inv_comp {f g d : CExpr R₀.signature} {ρ : H} {o i vb : ℕ} {ρd : H} {p : ℕ}
    (h : TgtIn ws outP (.comp f g) ρ d o i vb ρd p) :
    (d = .comp f g ∧ o = 0) ∨ ∃ o₁ i₁ vb₁, o = leafCount f + o₁ ∧ TgtIn ws outP g ρ d o₁ i₁ vb₁ ρd p := by
  cases h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | compR h => exact Or.inr ⟨_, _, _, rfl, h⟩

/-- **A subterm on the frontier of a tensor product** is the product or on the frontier of one of its arms. -/
theorem TgtIn.inv_tensor {f g d : CExpr R₀.signature} {ρ : H} {o i vb : ℕ} {ρd : H} {p : ℕ}
    (h : TgtIn ws outP (.tensor f g) ρ d o i vb ρd p) :
    (d = .tensor f g ∧ o = 0) ∨ (∃ p₁, TgtIn ws outP f (permLift (outP g) ρ) d o i vb ρd p₁) ∨
      ∃ o₁ i₁ vb₁ p₁, o = leafCount f + o₁ ∧ TgtIn ws outP g ρ d o₁ i₁ vb₁ ρd p₁ := by
  cases h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | tens_l h => exact Or.inr (Or.inl ⟨_, h⟩)
  | tens_r h => exact Or.inr (Or.inr ⟨_, _, _, _, rfl, h⟩)

/-- **The only subterm on the frontier of a leaf is the leaf.** -/
theorem TgtIn.inv_leaf {c d : CExpr R₀.signature} {ρ : H} {o i vb : ℕ} {ρd : H} {p : ℕ}
    (h : TgtIn ws outP c ρ d o i vb ρd p) (hc : (∀ f g, c ≠ .comp f g) ∧ ∀ f g, c ≠ .tensor f g) : d = c := by
  cases h with
  | refl => rfl
  | compR _ => exact absurd rfl (hc.1 _ _)
  | tens_l _ => exact absurd rfl (hc.2 _ _)
  | tens_r _ => exact absurd rfl (hc.2 _ _)

end Unique

section Pairs

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws₀ : WordProgram) {H : Type} [Group H] {ws : WordProgram}
  {outP : CExpr Q.R.signature → H} (s : Bool)

/-- **The cups of an expression come in pairs at its crossing nodes**: an even number of cups, and every crossing node
on its frontier has its second cup at an odd place of the list of the cups. -/
def CupPair (tm : CExpr Q.R.signature) : Prop :=
  Even (cupOffs tm 0).length ∧ ∀ (ρ : H) (Y Yd : ℕ × Bool) (cj : CExpr Q.R.signature) (oc ic vbc : ℕ) (ρc : H) (p : ℕ),
    TgtIn ws outP tm ρ (Cat.crossNodeC ws₀ s Y Yd cj) oc ic vbc ρc p → ∃ n, (cupOffs tm 0)[2 * n + 1]? = some (oc + 2)

variable {Cat ws₀ s}

theorem crossNodeC_ne_tensorLeft {Y Yd : ℕ × Bool} {cj f g : CExpr Q.R.signature}
    (h : ∀ w w', f ≠ .tensor (.identity w) (.cup w')) : Cat.crossNodeC ws₀ s Y Yd cj ≠ .comp f g := by
  intro e
  simp only [PlusCatalogue.crossNodeC, CExpr.comp.injEq] at e
  exact h _ _ e.1.symm

theorem not_crossNodeC_of_legs (lg : ℕ → Letter → CExpr Q.R.signature)
    (hleg : ∀ o a, (∀ f g, lg o a ≠ .comp f g) ∧ ∀ f g, lg o a ≠ .tensor f g) :
    ∀ (u : Word) (off : ℕ) {ρ : H} {d : CExpr Q.R.signature} {o i vb : ℕ} {ρd : H} {p : ℕ},
      TgtIn ws outP (Cat.readsAt ws₀ lg off u) ρ d o i vb ρd p → ∀ f g, d ≠ .comp f g
  | [], off, ρ, d, o, i, vb, ρd, p, h => by
      have := h.inv_leaf ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
      subst this
      intro f g e; cases e
  | a :: rest, off, ρ, d, o, i, vb, ρd, p, h => by
      simp only [PlusCatalogue.readsAt] at h
      rcases h.inv_tensor with ⟨rfl, -⟩ | ⟨p₁, h₁⟩ | ⟨o₁, i₁, vb₁, p₁, -, h₁⟩
      · intro f g e; cases e
      · have := h₁.inv_leaf (hleg off a)
        subst this
        exact (hleg off a).1
      · exact not_crossNodeC_of_legs lg hleg rest (off + 1) h₁

theorem cupOffs_readsAt_pass (lg : ℕ → Letter → CExpr Q.R.signature)
    (hleg : ∀ o a, ∀ w, lg o a ≠ .cup w) (hleaf : ∀ o a, (∀ f g, lg o a ≠ .comp f g) ∧ ∀ f g, lg o a ≠ .tensor f g) :
    ∀ (u : Word) (off o : ℕ), cupOffs (Cat.readsAt ws₀ lg off u) o = []
  | [], off, o => by simp [PlusCatalogue.readsAt, cupOffs, leavesFrom]
  | a :: rest, off, o => by
      simp only [PlusCatalogue.readsAt, cupOffs_tensor, cupOffs_readsAt_pass lg hleg hleaf rest (off + 1),
        List.append_nil]
      have h1 := hleg off a
      have h2 := hleaf off a
      generalize lg off a = c at h1 h2
      cases c with
      | comp f g => exact absurd rfl (h2.1 f g)
      | tensor f g => exact absurd rfl (h2.2 f g)
      | cup w => exact absurd rfl (h1 w)
      | _ => simp [cupOffs, leavesFrom]

/-- **A local tensor with its legs has no cup and no crossing node on its frontier.** -/
theorem cupPair_wrapOcc (lg : ℕ → Letter → CExpr Q.R.signature)
    (hleg : ∀ o a, ∀ w, lg o a ≠ .cup w) (hleaf : ∀ o a, (∀ f g, lg o a ≠ .comp f g) ∧ ∀ f g, lg o a ≠ .tensor f g)
    (k : Fin Q.R.signature.coupons) (u v : Word) :
    CupPair Cat ws₀ (ws := ws) (outP := outP) s (Cat.wrapOcc ws₀ lg k u v) := by
  have hc : cupOffs (Cat.wrapOcc ws₀ lg k u v) 0 = [] := by
    simp only [PlusCatalogue.wrapOcc, cupOffs_comp, cupOffs_readsAt_pass lg hleg hleaf]
    simp [cupOffs, leavesFrom]
  refine ⟨by rw [hc]; exact ⟨0, rfl⟩, fun ρ Y Yd cj oc ic vbc ρc p h => ?_⟩
  exfalso
  unfold PlusCatalogue.wrapOcc at h
  rcases h.inv_comp with ⟨e, -⟩ | ⟨o₁, i₁, vb₁, -, h₁⟩
  · refine crossNodeC_ne_tensorLeft (fun w w' e' => ?_) e
    cases u with
    | nil => simp [PlusCatalogue.readsAt] at e'
    | cons a rest =>
        simp only [PlusCatalogue.readsAt, CExpr.tensor.injEq] at e'
        cases rest <;> simp [PlusCatalogue.readsAt] at e'
  · rcases h₁.inv_comp with ⟨e, -⟩ | ⟨o₂, i₂, vb₂, -, h₂⟩
    · exact crossNodeC_ne_tensorLeft (fun w w' e' => by cases e') e
    · exact not_crossNodeC_of_legs lg hleaf v u.length h₂ _ _ rfl

theorem cupPair_occAt (lg : ℕ → ℕ → ℕ → Letter → CExpr Q.R.signature)
    (hleg : ∀ i j o a, ∀ w, lg i j o a ≠ .cup w)
    (hleaf : ∀ i j o a, (∀ f g, lg i j o a ≠ .comp f g) ∧ ∀ f g, lg i j o a ≠ .tensor f g)
    {i j : ℕ} {k : Option (Fin Q.R.signature.coupons)} {u v : Word} {e : CExpr Q.R.signature}
    (he : Cat.occAt ws₀ lg i j k u v = some e) : CupPair Cat ws₀ (ws := ws) (outP := outP) s e := by
  unfold PlusCatalogue.occAt at he
  obtain ⟨kk, -, rfl⟩ := Option.map_eq_some_iff.mp he
  exact cupPair_wrapOcc (lg i j) (hleg i j) (hleaf i j) kk u v

theorem getElem?_map_add (l : List ℕ) (a n : ℕ) : (l.map (· + a))[n]? = (l[n]?).map (· + a) := by
  simp [List.getElem?_map]

/-- **A crossing node keeps the cups in pairs**: its two cups first, then those of its subtree. -/
theorem cupPair_crossNodeC {Y Yd : ℕ × Bool} {cj : CExpr Q.R.signature}
    (hcj : CupPair Cat ws₀ (ws := ws) (outP := outP) s cj) :
    CupPair Cat ws₀ (ws := ws) (outP := outP) s (Cat.crossNodeC ws₀ s Y Yd cj) := by
  have hc := cupOffs_crossNodeC Cat ws₀ s cj Y Yd
  refine ⟨by
    rw [hc, List.length_append, List.length_map]
    obtain ⟨a, ha⟩ := hcj.1
    exact ⟨a + 1, by simp; omega⟩, fun ρ Y' Yd' cj' oc ic vbc ρc p h => ?_⟩
  unfold PlusCatalogue.crossNodeC at h
  rcases h.inv_comp with ⟨e, rfl⟩ | ⟨o₁, i₁, vb₁, ho₁, h₁⟩
  · exact ⟨0, by rw [hc]; rfl⟩
  · rcases h₁.inv_comp with ⟨e, -⟩ | ⟨o₂, i₂, vb₂, ho₂, h₂⟩
    · exact absurd e (crossNodeC_ne_tensorLeft (fun w w' e' => by
        simp only [PlusCatalogue.crossRight, CExpr.tensor.injEq] at e'
        exact absurd e'.1 (by intro h; cases h)))
    · rcases h₂.inv_tensor with ⟨e, -⟩ | ⟨p₁, h₃⟩ | ⟨o₃, i₃, vb₃, p₃, ho₃, h₃⟩
      · exact absurd e (fun h => by simp [PlusCatalogue.crossNodeC] at h)
      · have := h₃.inv_leaf ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
        exact absurd this (fun h => by simp [PlusCatalogue.crossNodeC] at h)
      · rcases h₃.inv_tensor with ⟨e, -⟩ | ⟨p₄, h₄⟩ | ⟨o₄, i₄, vb₄, p₄, ho₄, h₄⟩
        · exact absurd e (fun h => by simp [PlusCatalogue.crossNodeC] at h)
        · obtain ⟨n, hn⟩ := hcj.2 _ _ _ _ _ _ _ _ _ h₄
          refine ⟨n + 1, ?_⟩
          rw [hc, show 2 * (n + 1) + 1 = 2 + (2 * n + 1) by omega, List.getElem?_append_right (by simp),
            show 2 + (2 * n + 1) - [1, 2].length = 2 * n + 1 by simp, getElem?_map_add, hn]
          simp only [Option.map_some, Option.some.injEq]
          simp only [leafCount, leafCount_crossRightY] at ho₁ ho₂ ho₃
          omega
        · have := h₄.inv_leaf ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
          exact absurd this (fun h => by simp [PlusCatalogue.crossNodeC] at h)

/-- **An equality tensor keeps the cups in pairs**: none at its local tensor, then those of its two subtrees. -/
theorem cupPair_forest {dup rj tj : CExpr Q.R.signature} (hdup : CupPair Cat ws₀ (ws := ws) (outP := outP) s dup)
    (hdc : cupOffs dup 0 = [])
    (hdupC : ∀ w w', dup ≠ .tensor (.identity w) (.cup w'))
    (hr : CupPair Cat ws₀ (ws := ws) (outP := outP) s rj) (ht : CupPair Cat ws₀ (ws := ws) (outP := outP) s tj) :
    CupPair Cat ws₀ (ws := ws) (outP := outP) s (.comp dup (.tensor rj tj)) := by
  have hc : cupOffs (.comp dup (.tensor rj tj)) 0 =
      (cupOffs rj 0).map (· + leafCount dup) ++ (cupOffs tj 0).map (· + (leafCount dup + leafCount rj)) := by
    rw [cupOffs_comp, cupOffs_tensor, hdc, cupOffs_shift rj, cupOffs_shift tj, List.nil_append, Nat.zero_add]
  obtain ⟨a, ha⟩ := hr.1
  obtain ⟨b, hb⟩ := ht.1
  refine ⟨by rw [hc]; exact ⟨a + b, by simp; omega⟩, fun ρ Y Yd cj oc ic vbc ρc p h => ?_⟩
  rcases h.inv_comp with ⟨e, -⟩ | ⟨o₁, i₁, vb₁, ho₁, h₁⟩
  · exact absurd e (crossNodeC_ne_tensorLeft hdupC)
  · rcases h₁.inv_tensor with ⟨e, -⟩ | ⟨p₁, h₂⟩ | ⟨o₂, i₂, vb₂, p₂, ho₂, h₂⟩
    · exact absurd e (fun h => by simp [PlusCatalogue.crossNodeC] at h)
    · obtain ⟨n, hn⟩ := hr.2 _ _ _ _ _ _ _ _ _ h₂
      refine ⟨n, ?_⟩
      rw [hc, List.getElem?_append_left (by
        rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp hn).1), getElem?_map_add, hn]
      simp only [Option.map_some, Option.some.injEq]
      omega
    · obtain ⟨n, hn⟩ := ht.2 _ _ _ _ _ _ _ _ _ h₂
      refine ⟨a + n, ?_⟩
      rw [hc, List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map,
        show 2 * (a + n) + 1 - (cupOffs rj 0).length = 2 * n + 1 by omega, getElem?_map_add, hn]
      simp only [Option.map_some, Option.some.injEq]
      omega

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr Q.R.signature)
  (hleg : ∀ i j o a, ∀ w, leg i j o a ≠ .cup w)
  (hleaf : ∀ i j o a, (∀ f g, leg i j o a ≠ .comp f g) ∧ ∀ f g, leg i j o a ≠ .tensor f g)

include hleg hleaf in
theorem cupPair_readoutMap (i : ℕ) (k : ℕ) :
    ∀ (dd p j : ℕ) (e : CExpr Q.R.signature), Cat.readoutMap ws₀ leg i s k dd p j = some e →
      CupPair Cat ws₀ (ws := ws) (outP := outP) s e
  | 0, p, j, e, he => by
      simp only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt] at he
      exact cupPair_occAt leg hleg hleaf he
  | dd + 1, p, j, e, he => by
      cases hsp : readoutSplit ws₀ p with
      | none => simp [PlusCatalogue.readoutMap, hsp] at he
      | some xz =>
          obtain ⟨x, z⟩ := xz
          rw [readoutMap_succ Cat ws₀ leg i s k dd p j hsp] at he
          obtain ⟨inner, hinner, rfl⟩ := Option.map_eq_some_iff.mp he
          exact cupPair_crossNodeC (cupPair_readoutMap i k dd z j inner hinner)

theorem cupOffs_wrapOcc_pass (lg : ℕ → Letter → CExpr Q.R.signature)
    (hleg : ∀ o a, ∀ w, lg o a ≠ .cup w) (hleaf : ∀ o a, (∀ f g, lg o a ≠ .comp f g) ∧ ∀ f g, lg o a ≠ .tensor f g)
    (k : Fin Q.R.signature.coupons) (u v : Word) : cupOffs (Cat.wrapOcc ws₀ lg k u v) 0 = [] := by
  simp only [PlusCatalogue.wrapOcc, cupOffs_comp, cupOffs_readsAt_pass lg hleg hleaf]
  simp [cupOffs, leavesFrom]

include hleg hleaf

mutual
/-- **The tree of a detached node has its cups in pairs at its crossing nodes.** -/
theorem cupPair_treeMap (i : ℕ) : ∀ (t : RTree) (j : ℕ) (tm : CExpr Q.R.signature) (j' : ℕ),
    Cat.treeMap ws₀ leg i s t j = some (tm, j') → CupPair Cat ws₀ (ws := ws) (outP := outP) s tm
  | .equality cs, j, tm, j', h => by
      rw [PlusCatalogue.treeMap] at h
      exact cupPair_forestMap i cs j tm j' h
  | .crossing key p inv c, j, tm, j', h => by
      rw [treeMap_crossing] at h
      obtain ⟨cj, hcj, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact cupPair_crossNodeC (cupPair_treeMap i c j cj.1 cj.2 hcj)
  | .readout _ k p dd, j, tm, j', h => by
      rw [PlusCatalogue.treeMap] at h
      obtain ⟨e, he, he'⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he'
      obtain ⟨rfl, -⟩ := he'
      exact cupPair_readoutMap leg hleg hleaf i k dd p j e he
  | .corner _, j, tm, j', h => by
      rw [PlusCatalogue.treeMap] at h
      cases h

/-- **The further legs of an equality tensor have their cups in pairs at their crossing nodes.** -/
theorem cupPair_forestMap (i : ℕ) : ∀ (cs : RForest) (j : ℕ) (tm : CExpr Q.R.signature) (j' : ℕ),
    Cat.forestMap ws₀ leg i s cs j = some (tm, j') → CupPair Cat ws₀ (ws := ws) (outP := outP) s tm
  | .nil, j, tm, j', h => by
      rw [PlusCatalogue.forestMap] at h
      cases h
  | .cons t .nil, j, tm, j', h => by
      rw [PlusCatalogue.forestMap] at h
      exact cupPair_treeMap i t j tm j' h
  | .cons t (.cons t' rest), j, tm, j', h => by
      simp only [PlusCatalogue.forestMap] at h
      obtain ⟨dup, hdup, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tj, htj, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rj, hrj, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      unfold PlusCatalogue.occAt at hdup
      obtain ⟨kk, -, rfl⟩ := Option.map_eq_some_iff.mp hdup
      exact cupPair_forest (cupPair_wrapOcc (leg i j) (hleg i j) (hleaf i j) kk _ _)
        (cupOffs_wrapOcc_pass (leg i j) (hleg i j) (hleaf i j) kk _ _)
        (fun w w' e => by unfold PlusCatalogue.wrapOcc at e; cases e)
        (cupPair_forestMap i (.cons t' rest) tj.2 rj.1 rj.2 hrj) (cupPair_treeMap i t (j + 1) tj.1 tj.2 htj)
end

end Pairs

end SymPlGH.Paper.Section14Record

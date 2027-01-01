module

public import SymPlGH.Paper.Section14DecorationsNames

/-!
# The products are words in the lists of the leaves (Section 14.10, Lemma 14.47)

All products of Lemma 14.47 are computed in a group from the lists of the leaves of the tree only, by a recipe that
reads the diagram and not the labels. So they commute with every homomorphism of groups (`RibbonDiagram.aOcc_map` and the
lemmas before it), and in the free group on the leaves they are words: each product is the image of a word of the free
group, fixed by the diagram, under the lists of the leaves (`RibbonDiagram.aOcc_word`, `RibbonDiagram.bSlot_word`,
`RibbonDiagram.wLeaf_word`). This is the clause "a product of lists of leaves and of their inverses, in an order that does not
depend on the labels".
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Decorations

namespace RibbonDiagram

variable {D : RibbonDiagram}

section Map

variable {M M' : Type*} [Group M] [Group M'] (φ : M →* M') (lv : ℕ → M)

theorem fac_map (v : Atom → M) (x : Atom × Bool) : fac (fun a => φ (v a)) x = φ (fac v x) := by
  unfold fac; split <;> simp [map_inv]

theorem prodF_map (v : Atom → M) (l : List (Atom × Bool)) : prodF (fun a => φ (v a)) l = φ (prodF v l) := by
  unfold prodF
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.prod_cons, ih, map_mul, fac_map]

theorem discV_map (d : ℕ) : D.discV (fun ℓ => φ (lv ℓ)) d = φ (D.discV lv d) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  rw [discV, discV, ← prodF_map]
  dsimp only
  congr 1
  funext a
  cases a with
  | leaf ℓ => rfl
  | disc e => by_cases h : e < d <;> simp [h, ih]

theorem atomV_map (a : Atom) : D.atomV (fun ℓ => φ (lv ℓ)) a = φ (D.atomV lv a) := by
  cases a with
  | leaf ℓ => rfl
  | disc d => exact discV_map φ lv d

theorem atomV_map' : D.atomV (fun ℓ => φ (lv ℓ)) = fun a => φ (D.atomV lv a) := funext (atomV_map φ lv)

theorem trV_map (Y k : ℕ) : D.trV (fun ℓ => φ (lv ℓ)) Y k = φ (D.trV lv Y k) := by
  unfold trV; rw [atomV_map', prodF_map]

theorem stTrV_map (Y : ℕ) : D.stTrV (fun ℓ => φ (lv ℓ)) Y = φ (D.stTrV lv Y) := by
  unfold stTrV; rw [atomV_map', prodF_map]

theorem startV_map (I T : ℕ → M) (k : ℕ) :
    startV (fun j => φ (I j)) (fun j => φ (T j)) k = φ (startV I T k) := by
  induction k with
  | zero => simp [startV]
  | succ k ih => simp [startV, ih, map_mul]

theorem inner_map (rr : ℕ → M) (s : PathSeg) : innerV (fun P => φ (rr P)) s = φ (innerV rr s) := by
  cases s with
  | own o => simp [innerV]
  | portion P c rv => cases rv <;> simp [innerV, map_inv]

theorem corr_map (rr : ℕ → M) (s : PathSeg) : corr (fun P => φ (rr P)) s = φ (corr rr s) := by
  cases s with
  | own o => simp [corr]
  | portion P c rv => cases rv <;> simp [corr, map_inv]

section Node

variable {Y : ℕ} (hP : ∀ P, Y < P → P < D.nNodes → D.r (fun ℓ => φ (lv ℓ)) P = φ (D.r lv P))
include hP

theorem rG_map : D.rG (fun ℓ => φ (lv ℓ)) Y = fun P => φ (D.rG lv Y P) := by
  funext P
  unfold rG
  split_ifs with h
  · exact hP P h.1 h.2
  · simp

theorem IV_map (k : ℕ) : D.IV (fun ℓ => φ (lv ℓ)) Y k = φ (D.IV lv Y k) := by
  unfold IV; rw [rG_map φ lv hP, inner_map]

theorem AV_map (k : ℕ) : D.AV (fun ℓ => φ (lv ℓ)) Y k = φ (D.AV lv Y k) := by
  unfold AV
  have e1 : D.IV (fun ℓ => φ (lv ℓ)) Y = fun j => φ (D.IV lv Y j) := funext (IV_map φ lv hP)
  have e2 : D.trV (fun ℓ => φ (lv ℓ)) Y = fun j => φ (D.trV lv Y j) := funext (trV_map φ lv Y)
  rw [e1, e2, startV_map]

theorem EV_map (k : ℕ) : D.EV (fun ℓ => φ (lv ℓ)) Y k = φ (D.EV lv Y k) := by
  unfold EV; rw [IV_map φ lv hP, AV_map φ lv hP, map_mul]

theorem CV_map (k : ℕ) : D.CV (fun ℓ => φ (lv ℓ)) Y k = φ (D.CV lv Y k) := by
  unfold CV; rw [rG_map φ lv hP, corr_map, AV_map φ lv hP, map_mul]

end Node

theorem r_map_aux (m : ℕ) : ∀ Y, D.nNodes - Y = m → D.r (fun ℓ => φ (lv ℓ)) Y = φ (D.r lv Y) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro Y hm
  have hP : ∀ P, Y < P → P < D.nNodes → D.r (fun ℓ => φ (lv ℓ)) P = φ (D.r lv P) :=
    fun P h1 h2 => ih (D.nNodes - P) (by omega) P rfl
  rw [r_eq, r_eq]
  split_ifs
  · simp
  · exact EV_map φ lv hP _

/-- **The product along a path commutes with homomorphisms.** -/
theorem r_map (Y : ℕ) : D.r (fun ℓ => φ (lv ℓ)) Y = φ (D.r lv Y) := r_map_aux φ lv _ Y rfl

theorem r_map_all {Y : ℕ} : ∀ P, Y < P → P < D.nNodes → D.r (fun ℓ => φ (lv ℓ)) P = φ (D.r lv P) :=
  fun P _ _ => r_map φ lv P

/-- **The bijection of an occurrence commutes with homomorphisms.** -/
theorem aOcc_map (s : List (ℕ × ℕ)) : ∀ Y o, D.aOcc (fun ℓ => φ (lv ℓ)) Y s o = φ (D.aOcc lv Y s o) := by
  induction s with
  | nil => intro Y o; exact AV_map φ lv (r_map_all φ lv) _
  | cons pc s ih =>
    intro Y o
    obtain ⟨P, c⟩ := pc
    simp only [aOcc]
    rw [ih, CV_map φ lv (r_map_all φ lv), map_mul]

theorem bSlot_map (Y c ch : ℕ) : D.bSlot (fun ℓ => φ (lv ℓ)) Y c ch = φ (D.bSlot lv Y c ch) := by
  unfold bSlot; split_ifs
  · simp
  · exact CV_map φ lv (r_map_all φ lv) _
  · simp

theorem wLeaf_map (Y : ℕ) : D.wLeaf (fun ℓ => φ (lv ℓ)) Y = φ (D.wLeaf lv Y) := by
  unfold wLeaf; split_ifs
  · simp
  · rw [r_map, stTrV_map, map_mul, map_inv]
  · rw [stTrV_map]

end Map

/-! ## Words in the free group on the leaves -/

section Words

variable {H : Type*} [Group H] (lst : ℕ → H)

/-- The lists of the leaves as the images of the generators. -/
theorem lift_of_eq : (fun ℓ => FreeGroup.lift lst (FreeGroup.of ℓ)) = lst := by
  funext ℓ; simp

/-- **The bijection of an occurrence is a word in the lists of the leaves**: the image under the lists of the leaves
of the word `aOcc` computed in the free group, which the diagram fixes. -/
theorem aOcc_word (Y : ℕ) (s : List (ℕ × ℕ)) (o : ℕ) :
    D.aOcc lst Y s o = FreeGroup.lift lst (D.aOcc FreeGroup.of Y s o) := by
  rw [← aOcc_map, lift_of_eq]

/-- **The bijection of a slot is a word in the lists of the leaves.** -/
theorem bSlot_word (Y c ch : ℕ) : D.bSlot lst Y c ch = FreeGroup.lift lst (D.bSlot FreeGroup.of Y c ch) := by
  rw [← bSlot_map, lift_of_eq]

/-- **The bijection of a leaf of the program is a word in the lists of the leaves.** -/
theorem wLeaf_word (Y : ℕ) : D.wLeaf lst Y = FreeGroup.lift lst (D.wLeaf FreeGroup.of Y) := by
  rw [← wLeaf_map, lift_of_eq]

/-- **The product along a path is a word in the lists of the leaves.** -/
theorem r_word (Y : ℕ) : D.r lst Y = FreeGroup.lift lst (D.r FreeGroup.of Y) := by
  rw [← r_map, lift_of_eq]

end Words

end RibbonDiagram

end SymPlGH.Paper.Decorations

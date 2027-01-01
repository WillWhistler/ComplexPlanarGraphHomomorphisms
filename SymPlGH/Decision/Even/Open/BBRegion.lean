module

public import SymPlGH.Decision.Even.Open.M2Region
public import SymPlGH.Decision.Even.Open.BBLocal

/-!
# The white regions under a black bigon

Lemma 14.9 (the black bigon: the absorption recursion is used on `Tr(P_i I Q_j J)`. It uses
the corner law to pass a corner, `P_k j_L(f) = f_k P_k` and `Q_j j_R(g) = g_j Q_j` to graft at the two roots, and
`Tr(P_k Q_c) = q^{-1}` at the end) with Theorem 42.1: the two white faces `W₁` (across the edge `e₁` from `x`
to `y`) and `W₂` (across `e₂`) of a black bigon with distinct opposite faces merge into one white face. Listed as
`L₁ ++ [re₁]` and `L₂ ++ [re₂]` (each ending with the far dart of its bigon edge), the merged face is listed `L₁ ++ L₂`.

The merged corner of `y` reads the old white corner of `y` in `W₂`, the graft at `Q_y` (`ygTree`: the old legs of `J`,
then the new legs `zpy`, then the new legs `zLy` reversed), and the old white corner of `y` in `W₁`; the merged corner
of `x` likewise with the graft at `P_x` (the old legs of `I`, then `zLx`, then `zpx` reversed). `bb_readings`: the old
readings are `zJ ++ B₂ ++ A₂` and `zI ++ A₁`, the new reading is
`A₂ ++ zJ ++ (zpy ++ zLy.reverse) ++ A₁ ++ zI ++ (zLx ++ zpx.reverse) ++ B₂`: around the merged face the old content of
`W₂`, the cup joining `zpy` to `zpx`, the cup joining `zLy` to `zLx` around the old content of `W₁`. `bbMerge` is the
region map of the merged face and `bbMerge_value` its value: the two old maps times the two indicators.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable {D : Type}

/-- **The change of the decorations at a black bigon**: the right of the darts is kept, the fringes of the surviving
darts are kept, and the white corners `h₁ = left⁻¹ re₁` (of `y`, in `W₁`) and `h₂ = left⁻¹ re₂` (of `x`, in `W₂`)
become the merged corners. -/
structure BBChange (dc dc' : Deco D) where
  e₁ : D
  e₂ : D
  h₁ : D
  h₂ : D
  ygItems : List Item
  xgItems : List Item
  right' : dc'.right = dc.right
  fringes_keep : ∀ e, e ≠ e₁ → e ≠ e₂ → dc'.fringeLegs e = dc.fringeLegs e
  seg_keep : ∀ d, d ≠ h₁ → d ≠ h₂ → dc'.seg d = dc.seg d
  seg_h₁ : dc'.seg h₁ = dc.seg e₂ ++ ygItems ++ dc.seg h₁
  seg_h₂ : dc'.seg h₂ = dc.seg e₁ ++ xgItems ++ dc.seg h₂

namespace BBChange

variable {dc dc' : Deco D} (m : BBChange dc dc')

end BBChange

/-- **The readings at a black bigon** (for Lemma 14.9): with `w₁`, `w₂` the first darts of the two
runs, the old readings
of `W₁ = w₁ :: L₁ ++ [re₁]` and `W₂ = w₂ :: L₂ ++ [re₂]` and the new reading of the merged face `w₁ :: L₁ ++ w₂ :: L₂`. -/
theorem bb_readings {dc dc' : Deco D} (m : BBChange dc dc') {re₁ re₂ w₁ w₂ : D} (L₁ L₂ : List D)
    (hre₁ : dc.right re₁ = m.e₁) (hre₂ : dc.right re₂ = m.e₂)
    (hl₁ : dc.right ((w₁ :: L₁).getLast (List.cons_ne_nil _ _)) = m.h₁)
    (hl₂ : dc.right ((w₂ :: L₂).getLast (List.cons_ne_nil _ _)) = m.h₂)
    (hrun₁ : dc'.chain w₁ L₁ = dc.chain w₁ L₁) (hrun₂ : dc'.chain w₂ L₂ = dc.chain w₂ L₂)
    (hw₁ : dc'.fringeLegs (dc.right w₁) = dc.fringeLegs (dc.right w₁))
    (hw₂ : dc'.fringeLegs (dc.right w₂) = dc.fringeLegs (dc.right w₂)) :
    dc.reading (w₁ :: L₁ ++ [re₁]) =
        (dc.fringeLegs m.e₁).map Sum.inl ++
          (dc.seg m.h₁ ++ dc.chain w₁ L₁ ++ (dc.fringeLegs (dc.right w₁)).map Sum.inl ++ dc.seg m.e₁) ∧
      dc.reading (w₂ :: L₂ ++ [re₂]) =
        (dc.fringeLegs m.e₂).map Sum.inl ++ dc.seg m.h₂ ++
          (dc.chain w₂ L₂ ++ (dc.fringeLegs (dc.right w₂)).map Sum.inl ++ dc.seg m.e₂) ∧
      dc'.reading (w₁ :: L₁ ++ w₂ :: L₂) =
        (dc.chain w₂ L₂ ++ (dc.fringeLegs (dc.right w₂)).map Sum.inl ++ dc.seg m.e₂) ++
          m.ygItems ++ (dc.seg m.h₁ ++ dc.chain w₁ L₁ ++ (dc.fringeLegs (dc.right w₁)).map Sum.inl ++ dc.seg m.e₁) ++
          m.xgItems ++ dc.seg m.h₂ := by
  have hlast₁ : (w₁ :: L₁ ++ [re₁]).getLast? = some re₁ := List.getLast?_concat
  have hlast₂ : (w₂ :: L₂ ++ [re₂]).getLast? = some re₂ := List.getLast?_concat
  have hlastW : (w₁ :: L₁ ++ w₂ :: L₂).getLast? = some ((w₂ :: L₂).getLast (List.cons_ne_nil _ _)) := by
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_eq_some_getLast]
  have g₁ : (w₁ :: L₁).getLast?.getD re₁ = (w₁ :: L₁).getLast (List.cons_ne_nil _ _) := by
    rw [List.getLast?_eq_some_getLast]; rfl
  have g₂ : (w₂ :: L₂).getLast?.getD re₂ = (w₂ :: L₂).getLast (List.cons_ne_nil _ _) := by
    rw [List.getLast?_eq_some_getLast]; rfl
  have gW : (w₁ :: L₁).getLast?.getD ((w₂ :: L₂).getLast (List.cons_ne_nil _ _)) =
      (w₁ :: L₁).getLast (List.cons_ne_nil _ _) := by
    rw [List.getLast?_eq_some_getLast]; rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [Deco.reading, hlast₁]
    rw [Deco.chain_append, g₁, Deco.chain_cons, Deco.chain_nil, Deco.chain_cons]
    simp only [Deco.entry, hre₁, hl₁, List.nil_append, List.append_assoc]
  · simp only [Deco.reading, hlast₂]
    rw [Deco.chain_append, g₂, Deco.chain_cons, Deco.chain_nil, Deco.chain_cons]
    simp only [Deco.entry, hre₂, hl₂, List.nil_append, List.append_assoc]
  · simp only [Deco.reading, hlastW]
    rw [Deco.chain_append, gW, Deco.chain_cons, Deco.chain_cons, hrun₁, hrun₂]
    simp only [Deco.entry, m.right', hl₁, hl₂, hw₁, hw₂, m.seg_h₁, m.seg_h₂, List.append_assoc]

/-! ### The merged region map -/

/-- **The region map of the merged face of a black bigon**: on the legs `a₂ ++ zJ ++ zpy ++ zLy.reverse ++ a₁ ++ zI ++
zLx ++ zpx.reverse ++ b₂` of its reading, the map `R₂` of `W₂` on `zJ ++ b₂ ++ a₂`, the map `R₁` of `W₁` on `zI ++ a₁`,
the cup joining `zpy` to `zpx` and the cup joining `zLx` to `zLy` (the lengths of the slices given). -/
def bbMerge (R₁ R₂ : List ℕ → ℂ) (na₂ nJ np nL na₁ nI : ℕ) (l : List ℕ) : ℂ :=
  let r₁ := l.drop na₂
  let r₂ := r₁.drop nJ
  let r₃ := r₂.drop np
  let r₄ := r₃.drop nL
  let r₅ := r₄.drop na₁
  let r₆ := r₅.drop nI
  let r₇ := r₆.drop nL
  R₂ (r₁.take nJ ++ r₇.drop np ++ l.take na₂) * R₁ (r₅.take nI ++ r₄.take na₁) *
    ((if r₂.take np = (r₇.take np).reverse then 1 else 0) * (if r₆.take nL = (r₃.take nL).reverse then 1 else 0))

/-- **The value of the merged region map**: on the new legs it reads the two old maps on the old legs and the two
indicators joining the new legs. -/
theorem bbMerge_value (R₁ R₂ : List ℕ → ℂ) (a₂ zJ zpy zLy a₁ zI zLx zpx b₂ : List ℕ)
    (hp : zpy.length = zpx.length) (hL : zLy.length = zLx.length) (ℓ : ℕ → ℕ) :
    bbMerge R₁ R₂ a₂.length zJ.length zpx.length zLx.length a₁.length zI.length
        ((a₂ ++ zJ ++ zpy ++ zLy.reverse ++ a₁ ++ zI ++ zLx ++ zpx.reverse ++ b₂).map ℓ) =
      R₂ ((zJ ++ b₂ ++ a₂).map ℓ) * R₁ ((zI ++ a₁).map ℓ) * (joinVal zpx zpy ℓ * joinVal zLx zLy ℓ) := by
  simp only [bbMerge, List.map_append, List.append_assoc]
  have t : ∀ (u v : List ℕ) (n : ℕ), u.length = n → (u ++ v).take n = u ∧ (u ++ v).drop n = v :=
    fun u v n h => ⟨List.take_left' h, List.drop_left' h⟩
  rw [(t (a₂.map ℓ) _ _ (by simp)).2, (t (a₂.map ℓ) _ _ (by simp)).1,
    (t (zJ.map ℓ) _ _ (by simp)).2, (t (zJ.map ℓ) _ _ (by simp)).1,
    (t (zpy.map ℓ) _ _ (by simp [hp])).2, (t (zpy.map ℓ) _ _ (by simp [hp])).1,
    (t (zLy.reverse.map ℓ) _ _ (by simp [hL])).2, (t (zLy.reverse.map ℓ) _ _ (by simp [hL])).1,
    (t (a₁.map ℓ) _ _ (by simp)).2, (t (a₁.map ℓ) _ _ (by simp)).1,
    (t (zI.map ℓ) _ _ (by simp)).2, (t (zI.map ℓ) _ _ (by simp)).1,
    (t (zLx.map ℓ) _ _ (by simp)).2, (t (zLx.map ℓ) _ _ (by simp)).1,
    (t (zpx.reverse.map ℓ) _ _ (by simp)).2, (t (zpx.reverse.map ℓ) _ _ (by simp)).1]
  congr 1
  simp only [joinVal, List.map_reverse, List.reverse_reverse]
  congr 1
  · by_cases e : zpx.map ℓ = zpy.map ℓ
    · simp [e]
    · have e' : ¬ zpy.map ℓ = zpx.map ℓ := fun h => e h.symm
      simp [e, e']

end SymPlGH.Decision.Even.Open

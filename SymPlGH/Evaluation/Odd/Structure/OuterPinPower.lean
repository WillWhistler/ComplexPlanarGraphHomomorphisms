module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedTailRight
public import SymPlGH.Evaluation.Frames.CarrierPinCurry
public import SymPlGH.Evaluation.Frames.CarrierUnit

/-!
# The pins of several pairs as a carrier passed by the crossings with their codes (Lemmas 15.17 and 13.19)

Lemma 15.17 (`A` is presented by all the old slots, one old pair for every factor that is a bundle, the right
`K'`-action being the inverse passage of `K'`; after forgetting to `K'`, `A` is an actual supported object in a word of
`F_(K')(V)` and its dual), Lemma 13.19 (successive passages through a word; maps of carriers natural for the codes).

A carrier `Q` of labels `Z ≃ Tup t` is *passed by the crossings with its codes* when the conjugate of the passage of
every code `r` is the cable of the crossings of the codes `t j` with `r` (`CrossCarrier`, the premise `hQ` of
`rightActM_appendedConst_eq`). This holds for the line of a code, is kept by tensor products (with the sorts
appended) and by renumbering the slots, so it holds for the tensor power of the pin `line false ⊗ line true` at the
sorts `pairSorts p` of `p` pairs (`pinPow_cross`). With the power of a natural isometry from the pin into `V ⊗ Vd`
(`kronPow`, `kronPow_hom`, `kronPow_iso`) the pins of the pairs sit in the tensor power of `V ⊗ Vd`. The carrier
tensor is associative on frame passages (`framePassage_tensor_assoc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Opened SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **A carrier passed by the crossings with its codes**: the conjugate of the passage of every code `r` through `Q`
is the cable of the crossings of the codes of the labels with `r` (the premise `hQ` of
`rightActM_appendedConst_eq`). -/
def CrossCarrier {Z : Type} [Fintype Z] [DecidableEq Z] (Q : F.Carrier Z) {P : ℕ} (t : Fin P → σ)
    (ε : Z ≃ F.Tup t) : Prop :=
  ∀ r (x x' : F.X r) (A C : Z), star (Q.pass r (A, x) (x', C)) =
    cableBlocks (fun j => F.cross (t j) r) (ε C) (ε A) x' x

/-- **The line of a code is passed by its crossings**: at one slot of its own sort. -/
theorem crossCarrier_line (u : σ) :
    F.CrossCarrier (F.lineCarrier u) (fun _ : Fin 1 => u) (Equiv.funUnique (Fin 1) (F.X u)).symm := by
  intro r x x' A C
  rw [cableBlocks_succ]
  have e1 : cableBlocks (fun i : Fin 0 => F.cross u r) (fun i => (Equiv.funUnique (Fin 1) (F.X u)).symm C i.succ)
      (fun i => (Equiv.funUnique (Fin 1) (F.X u)).symm A i.succ) = 1 := by
    simp [cableBlocks]
  rw [e1, Matrix.mul_one, lineCarrier_pass, F.opposite u r, Matrix.conjTranspose_apply, star_star]
  rfl

/-- **Tensor products of carriers passed by their crossings are passed by their crossings**, at the appended
sorts. -/
theorem crossCarrier_tensor {Z₁ Z₂ : Type} [Fintype Z₁] [DecidableEq Z₁] [Fintype Z₂] [DecidableEq Z₂]
    {Q₁ : F.Carrier Z₁} {Q₂ : F.Carrier Z₂} {P₁ P₂ : ℕ} {t₁ : Fin P₁ → σ} {t₂ : Fin P₂ → σ}
    {ε₁ : Z₁ ≃ F.Tup t₁} {ε₂ : Z₂ ≃ F.Tup t₂} (h₁ : F.CrossCarrier Q₁ t₁ ε₁) (h₂ : F.CrossCarrier Q₂ t₂ ε₂) :
    F.CrossCarrier (Q₁.tensor Q₂) (appendSort t₂ t₁) ((ε₁.prodCongr ε₂).trans (F.tupJoinEquiv t₂ t₁)) := by
  intro r x x' A C
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, tupJoinEquiv_apply]
  rw [F.cableBlocks_appendSort (fun u => F.cross u r) t₂ t₁, Matrix.mul_apply, Carrier.tensor_pass,
    successiveCarrierPassage_apply, star_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [star_mul', h₁ r h x' A.1 C.1, h₂ r x h A.2 C.2]

/-- **Renumbering the slots keeps a carrier passed by its crossings.** -/
theorem crossCarrier_renumber {Z : Type} [Fintype Z] [DecidableEq Z] {Q : F.Carrier Z} {n n' : ℕ}
    {u : Fin n → σ} {u' : Fin n' → σ} {ε : Z ≃ F.Tup u} (hQ : F.CrossCarrier Q u ε) (h : n = n')
    (hu : ∀ i, u i = u' (Fin.cast h i)) : F.CrossCarrier Q u' (ε.trans (F.tupRenumber h hu)) := by
  intro r x x' A C
  rw [hQ r x x' A C, Equiv.trans_apply, Equiv.trans_apply,
    F.cableBlocks_tupRenumber (fun v => F.cross v r) h hu]

/-! ### Tensor powers -/

/-- The coordinates of a tensor power. -/
def powTy (W : Type) : ℕ → Type
  | 0 => Unit
  | p + 1 => W × powTy W p

/-- For every `p`, `powTy W p` is finite. -/
instance powTy.instFintype (W : Type) [Fintype W] : ∀ p, Fintype (powTy W p)
  | 0 => inferInstanceAs (Fintype Unit)
  | p + 1 => letI := powTy.instFintype W p; inferInstanceAs (Fintype (W × powTy W p))

/-- For every `p`, equality on `powTy W p` is decidable. -/
instance powTy.instDecidableEq (W : Type) [DecidableEq W] : ∀ p, DecidableEq (powTy W p)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | p + 1 => letI := powTy.instDecidableEq W p; inferInstanceAs (DecidableEq (W × powTy W p))

variable {F}

/-- **The tensor power of a carrier**: the unit carrier, then the carrier beside the power. -/
def Carrier.pow {W : Type} [Fintype W] [DecidableEq W] (P : F.Carrier W) : ∀ p, F.Carrier (powTy W p)
  | 0 => Carrier.unitC F
  | p + 1 => P.tensor (Carrier.pow P p)

/-- **The tensor power of a matrix**. -/
def kronPow {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] (M : Matrix W' W ℂ) :
    ∀ p, Matrix (powTy W' p) (powTy W p) ℂ
  | 0 => (1 : Matrix Unit Unit ℂ)
  | p + 1 => M ⊗ₖ kronPow M p

/-- **The tensor power of a natural map is natural.** -/
theorem kronPow_hom {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] {P : F.Carrier W}
    {P' : F.Carrier W'} {M : Matrix W' W ℂ} (h : Carrier.Hom P P' M) :
    ∀ p, Carrier.Hom (P.pow p) (P'.pow p) (kronPow M p)
  | 0 => Carrier.Hom.id _
  | p + 1 => h.kron (kronPow_hom h p)

/-- **The tensor power of an isometry is an isometry.** -/
theorem kronPow_iso {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] {M : Matrix W' W ℂ}
    (h : Mᴴ * M = 1) : ∀ p, (kronPow M p)ᴴ * kronPow M p = 1
  | 0 => by
    change ((1 : Matrix Unit Unit ℂ)ᴴ * (1 : Matrix Unit Unit ℂ) : Matrix Unit Unit ℂ) = (1 : Matrix Unit Unit ℂ)
    rw [Matrix.conjTranspose_one, Matrix.one_mul]
  | p + 1 => by
    change (M ⊗ₖ kronPow M p)ᴴ * (M ⊗ₖ kronPow M p) = 1
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, h, kronPow_iso h p, Matrix.one_kronecker_one]

/-! ### Associativity of the carrier tensor on frame passages -/

/-- **The passage of a code through `(Q ⊗ P₁) ⊗ P₂` is its passage through `Q ⊗ (P₁ ⊗ P₂)`, reassociated.** -/
theorem tensor_assoc_pass {Z Y₁ Y₂ : Type} [Fintype Z] [DecidableEq Z] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂]
    [DecidableEq Y₂] (Q : F.Carrier Z) (P₁ : F.Carrier Y₁) (P₂ : F.Carrier Y₂) (r : σ) :
    ((Q.tensor P₁).tensor P₂).pass r =
      ((Q.tensor (P₁.tensor P₂)).pass r).submatrix (fun a => ((a.1.1.1, (a.1.1.2, a.1.2)), a.2))
        (fun b => (b.1, (b.2.1.1, (b.2.1.2, b.2.2)))) := by
  ext ⟨⟨⟨z, y₁⟩, y₂⟩, x⟩ ⟨x', ⟨⟨z', y₁'⟩, y₂'⟩⟩
  simp only [Matrix.submatrix_apply, Carrier.tensor_pass, successiveCarrierPassage_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  ring

/-- **The frame passage through `(Q ⊗ P₁) ⊗ P₂` is the one through `Q ⊗ (P₁ ⊗ P₂)`, reassociated** (the cable of
reassociated passages is the reassociated cable). -/
theorem framePassage_tensor_assoc {Z Y₁ Y₂ : Type} [Fintype Z] [DecidableEq Z] [Fintype Y₁] [DecidableEq Y₁]
    [Fintype Y₂] [DecidableEq Y₂] (Q : F.Carrier Z) (P₁ : F.Carrier Y₁) (P₂ : F.Carrier Y₂) {N : ℕ}
    (s : Fin N → σ) :
    F.framePassage ((Q.tensor P₁).tensor P₂) s =
      (F.framePassage (Q.tensor (P₁.tensor P₂)) s).submatrix (fun a => ((a.1.1.1, (a.1.1.2, a.1.2)), a.2))
        (fun b => (b.1, (b.2.1.1, (b.2.1.2, b.2.2)))) := by
  let e : (Z × Y₁) × Y₂ ≃ Z × (Y₁ × Y₂) := Equiv.prodAssoc Z Y₁ Y₂
  have hb : ∀ (r : σ) (a c : F.X r), passageBlock (((Q.tensor P₁).tensor P₂).pass r) a c =
      (passageBlock ((Q.tensor (P₁.tensor P₂)).pass r) a c).submatrix e e := by
    intro r a c
    rw [tensor_assoc_pass]
    rfl
  have hl : ∀ l : List (Matrix (Z × (Y₁ × Y₂)) (Z × (Y₁ × Y₂)) ℂ),
      (l.map fun M => M.submatrix e e).prod = l.prod.submatrix e e := by
    intro l
    induction l with
    | nil => simp [Matrix.submatrix_one_equiv]
    | cons M l ih => rw [List.map_cons, List.prod_cons, List.prod_cons, ih, Matrix.submatrix_mul_equiv]
  have hc : ∀ (b w : F.Tup s), cableBlocks (fun i => ((Q.tensor P₁).tensor P₂).pass (s i)) b w =
      (cableBlocks (fun i => (Q.tensor (P₁.tensor P₂)).pass (s i)) b w).submatrix e e := by
    intro b w
    simp only [cableBlocks, hb]
    rw [← hl, List.map_ofFn]
    rfl
  ext ⟨y, a⟩ ⟨c, z⟩
  change cableBlocks _ a c y z = cableBlocks _ a c (e y) (e z)
  rw [hc]
  rfl

end SymPlGH.Evaluation.Frames.CodeFamily

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
  SymPlGH.Evaluation.Odd.Opened SymPlGH.Evaluation.Odd.Structure

variable (F : CodeFamily Bool)

/-- **The pin of one pair**: the lines of the two codes. -/
abbrev pinC : F.Carrier (F.X false × F.X true) := (F.lineCarrier false).tensor (F.lineCarrier true)

/-- The sorts of the pin of one pair followed by those of `p` pairs are those of `p + 1` pairs. -/
theorem pinSorts_succ (p : ℕ) (i : Fin (2 * p + (1 + 1))) :
    appendSort (pairSorts p) (appendSort (fun _ : Fin 1 => true) (fun _ : Fin 1 => false)) i =
      pairSorts (p + 1) (Fin.cast (by ring) i) := by
  rw [appendSort_apply]
  simp only [pairSorts, Fin.val_cast]
  by_cases h : i.val < 1 + 1
  · rw [dite_eq_left h, appendSort_apply]
    by_cases h1 : i.val < 1
    · rw [dite_eq_left h1]
      have : i.val = 0 := by omega
      simp [this]
    · rw [dite_eq_right h1]
      have : i.val = 1 := by omega
      simp [this]
  · rw [dite_eq_right h]
    simp only [decide_eq_decide]
    omega

/-- The labels of `p` pairs: the pin points of the pairs. -/
def pinPowEquiv : ∀ p, powTy (F.X false × F.X true) p ≃ F.Tup (pairSorts p)
  | 0 => { toFun := fun _ i => i.elim0, invFun := fun _ => (), left_inv := fun _ => rfl,
           right_inv := fun _ => funext fun i => i.elim0 }
  | p + 1 => ((((Equiv.funUnique (Fin 1) (F.X false)).symm.prodCongr (Equiv.funUnique (Fin 1) (F.X true)).symm).trans
      (F.tupJoinEquiv (fun _ : Fin 1 => true) (fun _ : Fin 1 => false))).prodCongr (pinPowEquiv p)).trans
      ((F.tupJoinEquiv (pairSorts p) (appendSort (fun _ : Fin 1 => true) (fun _ : Fin 1 => false))).trans
        (F.tupRenumber (by ring) (pinSorts_succ p)))

/-- **The pins of `p` pairs are passed by the crossings with their codes** (`hQ` of `rightActM_adjoinedTailConst`
at the carrier of the labels of the last `p` pairs). -/
theorem pinPow_cross : ∀ p, F.CrossCarrier ((pinC F).pow p) (pairSorts p) (pinPowEquiv F p)
  | 0 => by
    intro r x x' A C
    have e : cableBlocks (fun j => F.cross (pairSorts 0 j) r) (pinPowEquiv F 0 C) (pinPowEquiv F 0 A) = 1 := by
      simp [cableBlocks]
    rw [e]
    clear e
    change star (passageBlock ((Carrier.unitC F).pass r) x x' A C) = (1 : Matrix (F.X r) (F.X r) ℂ) x' x
    rw [Carrier.unitC_block]
    revert A C
    change ∀ A C : Unit, star ((if x = x' then (1 : Matrix Unit Unit ℂ) else 0) A C) =
      (1 : Matrix (F.X r) (F.X r) ℂ) x' x
    intro A C
    cases A
    cases C
    by_cases hx : x = x'
    · subst hx
      simp
    · rw [ite_eq_right hx, Matrix.one_apply_ne (Ne.symm hx)]
      simp
  | p + 1 => by
    have h1 := F.crossCarrier_tensor (F.crossCarrier_line false) (F.crossCarrier_line true)
    have h2 := F.crossCarrier_tensor h1 (pinPow_cross p)
    exact F.crossCarrier_renumber h2 (by ring) (pinSorts_succ p)

end SymPlGH.Evaluation.Odd
